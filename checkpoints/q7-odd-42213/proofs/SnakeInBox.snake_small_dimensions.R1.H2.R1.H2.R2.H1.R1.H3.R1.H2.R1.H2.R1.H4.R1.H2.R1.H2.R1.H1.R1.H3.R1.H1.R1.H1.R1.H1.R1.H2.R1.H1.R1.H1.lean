import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2728308 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 139648446742556) (lf 141838207991812) (lf 141838207991812)) (lf 10920940892388331929608) (lf 7315628109) (lf 7986798647)) (node (node (lf 927828394321764486) (lf 125359358771296) (lf 927828394321764486) (lf 927828394321764486)) (lf 106114751783057) (lf 1108007568553853078) (lf 3326211)) (node (lf 7895918115861830975622) (lf 106115288703145) (lf 6510321745) (lf 3522869)) (node (lf 35736342700049) (lf 106115691405471) (lf 1135037413527748780) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1376296) (lf 13221601413) (lf 13221601413)) (lf 163831125229612) (lf 7449862223) (lf 16712122600)) (node (lf 14161207443) (lf 12282405043) (lf 53332555816989) (lf 3522833)) (node (lf 828750302635278484) (lf 8254906427) (lf 107598678076773038304280612) (lf 3408193)) (node (lf 123705863905425) (lf 4362592305) (lf 16040960177) (lf 3539315))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14027448465) (lf 139105000063196)) (node (lf 99516071190661) (lf 103916265447573) (lf 16980353181) (lf 3359007)) (node (lf 33537050976269) (lf 95509714830349899919687724) (lf 131407277777095) (lf 3342667)) (node (lf 99517145063557) (lf 1613893) (lf 1007715) (lf 3342721))) (node (node (node (lf 9887797121270329483268) (lf 136352327729216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 14765670548) (lf 8523817057)) (node (lf 47832447049751) (lf 7010591510958326464662) (lf 123710025162959) (lf 3195179)) (node (lf 122608365592727) (lf 7084401006900703232156) (lf 16712016101) (lf 3342687)) (node (lf 100617059377319) (lf 126458200121478) (lf 1728691) (lf 125354526933016)))) (node (node (node (node (lf 9798992004) (lf 105563719991326) (lf 9798992004) (lf 9798992004)) (lf 128104447402149) (lf 15906513101) (lf 16712130775)) (node (node (lf 82209907356971112272592904) (lf 139653010145376) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686313) (lf 66526426882073) (lf 3547567)) (node (lf 1253401) (lf 136901614280873) (lf 123709958095056) (lf 3473719)) (node (lf 123705863954589) (lf 140200686117047) (lf 1648378493358686254) (lf 3309933))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 12483674284) (lf 16040730831) (lf 8389615707)) (node (lf 29138736029715) (lf 12282388627) (lf 68725718491165) (lf 3227927)) (node (lf 17044376608787) (lf 16845873339) (lf 130307766132901) (lf 3195205)) (node (lf 8264866511433774596240) (lf 106115691389105) (lf 130857723297968) (lf 3424633))) (node (node (node (lf 22541666164743) (lf 117659958689846) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 15101206673) (lf 2089087)) (node (lf 12147925125) (lf 846776247694688404) (lf 53332690034719) (lf 3522847)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 8781695141208057757862) (lf 3244369)) (node (lf 810742502202318980) (lf 15369543813) (lf 811059) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 1835104) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 1761367) (lf 8389599297)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 123710025097375) (lf 3326251)) (node (lf 1318945) (lf 35738356211743) (lf 1941613) (lf 3514795)) (node (lf 127005875314855) (lf 181425459019852) (lf 8121131061) (lf 86871887822876)))) (node (node (node (node (lf 4630585349) (lf 125354929586206) (lf 4630585349) (lf 4630585349)) (lf 128105521160329) (lf 15906611405) (lf 17114783927)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460905) (lf 8255168603) (lf 3326221)) (node (lf 10330320810210796666888) (lf 136902151184537) (lf 123709823778976) (lf 3506491)) (node (lf 123705863954577) (lf 140200551866551) (lf 17114718415) (lf 3244399))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 14966972559) (lf 16980598971)) (node (lf 29138736029701) (lf 11363464594523139899412) (lf 16980353243) (lf 3424537)) (node (lf 50031738740763) (lf 68723570860085) (lf 1062975421309026468) (lf 3162439)) (node (lf 29139809902597) (lf 106115557171361) (lf 974965) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 136351656640566) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 5839151123) (lf 1148555360443678942)) (node (lf 30238247673875) (lf 34638307581975) (lf 69825498701855) (lf 3162407)) (node (lf 52228882882575) (lf 106115557138589) (lf 66527500755045) (lf 3391835)) (node (lf 30239724216359) (lf 56630687883271) (lf 2023651) (lf 86871619387416))) (node (node (node (lf 9961593105863934074886) (lf 2064508) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416622121) (lf 103367511432038939215151126) (lf 3162371)) (node (lf 100615582834823) (lf 101717107974297) (lf 140202699579599) (lf 3244337)) (node (lf 53328528793629) (lf 34638307647519) (lf 16980484325) (lf 3457381)) (node (lf 1035927981128999046) (lf 14631420108) (lf 2023543) (lf 105563585773596)))) (node (node (node (node (lf 4630814725) (lf 139648580960286) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 5436465167) (lf 9372063017957162926262)) (node (node (lf 82814444134824463330082835) (lf 138555109113976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 14832853147) (lf 3260687)) (node (lf 10330573015638421438472) (lf 9150449853405433495704) (lf 15436906723) (lf 3244351)) (node (lf 106113677893777) (lf 140200551768223) (lf 140203773452463) (lf 3342703))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 53331750395921) (lf 8389615725)) (node (lf 10268876947) (lf 11363716799950764670996) (lf 15101304989) (lf 3244315)) (node (lf 837756402579759250) (lf 68723839311901) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 55528894275589) (lf 869299194305118368) (lf 1007735) (lf 3383707))) (node (node (node (lf 684626317392527492) (lf 117660629778496) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 1728659) (lf 1148553160883421374)) (node (lf 47830836387863) (lf 11437512780695877238806) (lf 105785658223678075989245982) (lf 3408169)) (node (lf 86441664369572614550798350) (lf 139101174472861) (lf 15638257893) (lf 3211615)) (node (lf 56627600613383) (lf 118211393151111) (lf 2056403) (lf 105563317338136))) (node (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 1108007568553951430) (lf 3252619)) (node (lf 118208171532423) (lf 136902151184567) (lf 1843297) (lf 3375413)) (node (lf 18143888220177) (lf 96114251527134608856891422) (lf 16980484269) (lf 3408231)) (node (lf 26940786663433) (lf 5436448781) (lf 8523800679) (lf 125354795368476))))) (node (node (node (node (node (lf 1106053) (lf 92369580261406) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 100344827939109294114897932) (lf 7986667575)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 12953460911) (lf 9076798001593970114710) (lf 3350935)) (node (lf 7896026205551489900690) (lf 106115288703129) (lf 106389051217826615441096736) (lf 3359031)) (node (lf 53328528744465) (lf 140200686117051) (lf 1957999) (lf 3195245))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 6375989263) (lf 136905708339384)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 68725718605853) (lf 3391763)) (node (lf 828746454143238280) (lf 94905178124558541550665754) (lf 107598678058756990325784612) (lf 3522881)) (node (lf 123708011454617) (lf 11806208975238779502624) (lf 15906709713) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 15101206733) (lf 139105000063164)) (node (lf 10268876933) (lf 846777897163571364) (lf 139103053652125) (lf 3408159)) (node (lf 85837127537679366701088780) (lf 95509714830349899516968988) (lf 128108608413863) (lf 3539277)) (node (lf 125906229469349) (lf 55530505150469) (lf 1007699) (lf 86871082516496))) (node (node (node (lf 9887797121271134789636) (lf 138551351017536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226791) (lf 14094467220) (lf 8523817025)) (node (lf 47832446984199) (lf 9076653869361651925158) (lf 140202833862871) (lf 3244331)) (node (lf 7010483411371519295630) (lf 9298023808194401632412) (lf 15638241449) (lf 3408225)) (node (lf 96218610196615) (lf 647245) (lf 1126035161941164210) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 14832738501) (lf 16712130743)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 66526963769369) (lf 3383707)) (node (lf 13745439023113) (lf 136901614280857) (lf 123709958095008) (lf 3506487)) (node (lf 106113677910169) (lf 106115691307167) (lf 1648386740299874350) (lf 3342701))) (node (node (node (lf 4764803079) (lf 136350717116456) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 14966972615) (lf 8255135803)) (node (lf 29139004465171) (lf 837769598330101906) (lf 12839492372788972978204) (lf 3277079)) (node (lf 32437673631771) (lf 9224227824150620029082) (lf 128108474179749) (lf 3227973)) (node (lf 1351717) (lf 106115691389089) (lf 130857723101360) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 123157516910646) (lf 22541129293829) (lf 22541129293829)) (lf 15906218125) (lf 1008921229322190992) (lf 8523735103)) (node (lf 6641530511650192507012) (lf 846777897163456660) (lf 69825498701911) (lf 3178789)) (node (lf 103914654638229) (lf 139100906021045) (lf 9076843046387410583718) (lf 3359063)) (node (lf 1026915284316102788) (lf 125358017388676) (lf 679987) (lf 126453501706256))) (node (node (node (lf 17043571204103) (lf 1867876) (lf 17043571204103) (lf 17043571204103)) (lf 16040452239) (lf 48934106587207) (lf 8389402689)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 140202833862815) (lf 3391789)) (node (lf 18144022470681) (lf 69823350956063) (lf 68726792429645) (lf 3539297)) (node (lf 127005875364007) (lf 1695949) (lf 8389566565) (lf 92369446043676)))) (node (node (node (node (lf 1409392645) (lf 126454441230366) (lf 1409392645) (lf 1409392645)) (lf 6789194545579406164104) (lf 15906480269) (lf 16577781975)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 6376087579) (lf 3162383)) (node (lf 10330573015638421454868) (lf 136901614182553) (lf 1859683) (lf 3244349)) (node (lf 123708011454623) (lf 140200551866527) (lf 17114718383) (lf 3260783))) (node (node (node (lf 4765048839) (lf 105565196386356) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 8781650092566125265038) (lf 17114816731)) (node (lf 29139004465157) (lf 11363716799950764785700) (lf 14832853149) (lf 3473689)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 1062977070777794724) (lf 3211591)) (node (lf 55528894308389) (lf 106115557105825) (lf 958563) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (lf 3288719375) (lf 6107586579) (lf 1148555360443678910)) (node (lf 47830433718291) (lf 11437260579116744491030) (lf 52232909938719) (lf 3211559)) (node (lf 86440483642843358226989070) (lf 139101174472885) (lf 57731273498665) (lf 3539291)) (node (lf 56628003282983) (lf 1468220762757849094) (lf 2023635) (lf 92369177608216))) (node (node (node (lf 9961593105864873598982) (lf 2080894) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941189333009) (lf 103367511405016791359471638) (lf 3187075)) (node (lf 118207768879239) (lf 136901614297269) (lf 140202699579551) (lf 3260721)) (node (lf 18144022437905) (lf 69823216672815) (lf 15906676941) (lf 3506533)) (node (lf 1384489) (lf 1679437) (lf 8121147495) (lf 1277980)))) (node (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 6375989319) (lf 2039929)) (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 14967070931) (lf 3293455)) (node (lf 88520954929289) (lf 4228358203) (lf 1876069) (lf 3277119)) (node (lf 123705863938193) (lf 7084410014100092207262) (lf 140203773255855) (lf 3482023))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307602444) (lf 1513254010252525584) (lf 8389500989)) (node (lf 10537312403) (lf 101716973740181) (lf 139103322218701) (lf 3391773)) (node (lf 981886983952629915) (lf 33538661785629) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 10773348923201055662084) (lf 869299194305052832) (lf 974947) (lf 3441023))) (node (node (node (lf 756683911430455428) (lf 123158187999296) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468943) (lf 14698602707) (lf 8523849849)) (node (lf 30238247673863) (lf 11437512784544503480342) (lf 123710025195735) (lf 3457321)) (node (lf 86441664369572614550765582) (lf 139100905971885) (lf 136904835916005) (lf 3244383)) (node (lf 56628540137479) (lf 127008023044231) (lf 2056371) (lf 1245208))) (node (node (node (lf 113810124972175) (lf 136353804124246) (lf 113810124972175) (lf 113810124972175)) (lf 11215908654132681342992) (lf 999917328870719638) (lf 3260675)) (node (lf 118209782210711) (lf 101717107875993) (lf 6510338141) (lf 3391797)) (node (lf 35736342732825) (lf 96114251527134608856825886) (lf 15906480301) (lf 3424615)) (node (lf 26940786647049) (lf 6241755205) (lf 8523800663) (lf 126454307012636))))) (node (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 14027432133) (lf 17114800375)) (node (node (lf 9346855575561) (lf 136354475212896) (lf 9346855575561) (lf 9346855575561)) (lf 11879702673) (lf 66526963769431) (lf 3416479)) (node (lf 7896026205551489900678) (lf 136902151184565) (lf 123710025212065) (lf 3408183)) (node (lf 53330676293657) (lf 106115691372719) (lf 69826438291535) (lf 3244397))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 14027448519) (lf 16712122552)) (node (lf 1220629) (lf 12148170899) (lf 53332555702301) (lf 3277077)) (node (lf 828750302635262088) (lf 12819341499) (lf 107598678076773038304034852) (lf 3547567)) (node (lf 123708011454609) (lf 106115691421881) (lf 15906709681) (lf 3375481))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 123709085556881) (lf 139104999932092)) (node (lf 12147957909) (lf 846777897163571348) (lf 9298167940976811278492) (lf 3440927)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 9076870068535266394310) (lf 3178833)) (node (lf 125906229502117) (lf 178125984538628) (lf 1007667) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 120960373522580) (lf 8523620417)) (node (lf 84023517546408279781031942) (lf 9076653869361651925142) (lf 123710025162911) (lf 3260715)) (node (lf 8191210140627843104918) (lf 9298010295745849426076) (lf 16712016041) (lf 3440993)) (node (lf 127005338443943) (lf 745549) (lf 8389599349) (lf 136349643374616)))) (node (node (node (node (lf 1409359877) (lf 117658348077086) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 15906480325) (lf 17114783975)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 8255152219) (lf 3178765)) (node (lf 48929945346057) (lf 106115288604825) (lf 1013431976714698912) (lf 3522871)) (node (lf 123705863954585) (lf 140200686117039) (lf 17114718439) (lf 3162479))) (node (node (node (lf 4764852231) (lf 138549740404776) (lf 4764852231) (lf 4764852231)) (lf 3288703013) (lf 16040714439) (lf 17114833147)) (node (lf 15944596496389) (lf 1482805) (lf 15101305051) (lf 3375385)) (node (lf 50029859676187) (lf 1548349) (lf 1062977070778040516) (lf 3293509)) (node (lf 29140078370853) (lf 106115691323553) (lf 130857454665904) (lf 3473785))) (node (node (node (lf 22541666164741) (lf 125356540198966) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 1728595) (lf 115457101795695841518534718)) (node (lf 1237015) (lf 1499191) (lf 53332690001951) (lf 3227941)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 9076870068535266164902) (lf 3490135)) (node (lf 1026919682631049348) (lf 1630279) (lf 111830139851395718072385586) (lf 139647641436176))) (node (node (node (lf 25840603766799) (lf 1884262) (lf 25840603766799) (lf 25840603766799)) (lf 8781505959783715618958) (lf 48934106488855) (lf 8120967233)) (node (lf 87421443301511) (lf 106115288719541) (lf 140202699612375) (lf 3178801)) (node (lf 18144022470673) (lf 34638576148511) (lf 68726792429613) (lf 3375461)) (node (lf 127005875298439) (lf 1794253) (lf 8389566517) (lf 98966515908636)))) (node (node (node (node (lf 2483200005) (lf 136350046027806) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 1695823) (lf 16577781943)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 104576584825608357357961242) (lf 3211535)) (node (lf 10330573011789929414664) (lf 7084382990303170461848) (lf 6913040483) (lf 3326269)) (node (lf 106113677893785) (lf 140200551833775) (lf 16040714415) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1474612) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 1712209) (lf 17114816699)) (node (lf 10182836931262867980292) (lf 11363716799950764785684) (lf 15101305037) (lf 3490073)) (node (lf 10404369013426501148690) (lf 68723839311925) (lf 1892455) (lf 3260743)) (node (lf 55528088969221) (lf 7121298999747529801888) (lf 958547) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 1761491) (lf 1148555360443547838)) (node (lf 17044108140551) (lf 11437512784544503578662) (lf 52232641437727) (lf 3309863)) (node (lf 86441664234464075638292494) (lf 106115557073053) (lf 66527500754985) (lf 3277149)) (node (lf 30239321546759) (lf 1468229558850871302) (lf 2023603) (lf 98966247473176))) (node (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605737) (lf 103367511432038939215052822) (lf 3195139)) (node (lf 118209782161559) (lf 106115288719529) (lf 140202699514015) (lf 3309873)) (node (lf 35736342749209) (lf 69823216672799) (lf 15906676909) (lf 3539301)) (node (lf 26940786663461) (lf 5436448837) (lf 8121147479) (lf 117658213859356)))) (node (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 7449731143) (lf 13872496543863466164312)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 9224371956933029675162) (lf 3326223)) (node (lf 101715631349911) (lf 4094124083) (lf 59930162274341) (lf 3350935)) (node (lf 123708011454621) (lf 9371806279240076607646) (lf 1144045712428351662) (lf 3359091))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 15101206735) (lf 8389369917)) (node (lf 12147925139) (lf 103915996995749) (lf 123709890863261) (lf 3490077)) (node (lf 981886983818403986) (lf 68723570810925) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 99517413531813) (lf 869299194036617376) (lf 974931) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 125357211287616) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 14430134419) (lf 8523849825)) (node (lf 47832447000599) (lf 93696104730988573316399126) (lf 140202833862875) (lf 3522857)) (node (lf 88521357615255) (lf 139100905971869) (lf 16712016103) (lf 3277151)) (node (lf 10847144907794660253702) (lf 117661570228358) (lf 1859795) (lf 117657945423896))) (node (node (node (lf 96217938911367) (lf 138552827412566) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783081) (lf 1108007568553951382) (lf 3285391)) (node (lf 118209782145159) (lf 136901614297257) (lf 6510338129) (lf 3473717)) (node (lf 53328528777241) (lf 96114251527134608588390430) (lf 139104127590605) (lf 3457383)) (node (lf 10920940892388331929636) (lf 7315497029) (lf 8523800631) (lf 136349911810076))))) (node (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 14832771277) (lf 16712130791)) (node (node (lf 44533509398543) (lf 138553498501216) (lf 44533509398543) (lf 44533509398543)) (lf 106114751766697) (lf 53332287348761) (lf 3514795)) (node (lf 7896026205551422750854) (lf 101716973658265) (lf 123710025113761) (lf 3424567)) (node (lf 106113677910173) (lf 106115691372703) (lf 69826438291503) (lf 3260781))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 14966989007) (lf 16712007864)) (node (lf 15944596496403) (lf 12550856883) (lf 68725987057693) (lf 3211543)) (node (lf 1269787) (lf 12685107379) (lf 130307766132933) (lf 3178821)) (node (lf 7084274890716363292816) (lf 106115691421857) (lf 130857723298000) (lf 3408249))) (node (node (node (lf 13745036271623) (lf 1490998) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 14027432081) (lf 139104060407996)) (node (lf 12147990677) (lf 828761849185206420) (lf 1826911) (lf 3490079)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 9076870068535266394278) (lf 3211601)) (node (lf 125906229436549) (lf 15369609413) (lf 811091) (lf 1179664))) (node (node (node (lf 918828892453707908) (lf 1753174) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 14765555860) (lf 8389599329)) (node (lf 87421443301523) (lf 9076626847213796245654) (lf 140202833862863) (lf 3309867)) (node (lf 8191210140627843072142) (lf 1564735) (lf 1117020816129425576) (lf 3490145)) (node (lf 100616656707719) (lf 745551) (lf 8121131109) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 123155906297886) (lf 2483101701) (lf 2483101701)) (lf 128104984289417) (lf 13758931085) (lf 17114783959)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 6241869851) (lf 3244301)) (node (lf 48929945329673) (lf 136902151184553) (lf 123709957996704) (lf 3440955)) (node (lf 106113677910161) (lf 140200686117023) (lf 16040911023) (lf 3211631))) (node (node (node (lf 2617434119) (lf 139649252048936) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 16040845519) (lf 16980599003)) (node (lf 29139004497941) (lf 33538661720085) (lf 139103322218715) (lf 3408153)) (node (lf 32437673615379) (lf 33539064504349) (lf 1062977070778040484) (lf 3342661)) (node (lf 55528357437477) (lf 106115557171377) (lf 129757943038128) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 6107619411) (lf 140204578824415)) (node (lf 17044108140563) (lf 30239992635415) (lf 53332689936415) (lf 3309861)) (node (lf 34636696870935) (lf 106115557138605) (lf 1908841) (lf 3359067)) (node (lf 1368103) (lf 56630687948871) (lf 2056439) (lf 85772107743256))) (node (node (node (lf 43432789811215) (lf 2031736) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 103366625961301253300994070) (lf 1729451534465105984)) (node (lf 118208171548823) (lf 101717107974313) (lf 140202699612319) (lf 3211569)) (node (lf 35736342749213) (lf 69823216705591) (lf 1639378441399271468) (lf 3391845)) (node (lf 1035923583082487942) (lf 1794255) (lf 7852564533) (lf 100066027552796)))) (node (node (node (node (lf 4630683653) (lf 138549069316126) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 7449747535) (lf 16577650871)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 3691421747) (lf 14967087323) (lf 3244303)) (node (lf 10330573015638421454856) (lf 9150418326558640242840) (lf 15504023779) (lf 3162431)) (node (lf 123705863938201) (lf 140200551833759) (lf 140203773452495) (lf 3309935))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 53331750412305) (lf 2072701)) (node (lf 99516071190675) (lf 11363716796102272647188) (lf 16980386013) (lf 3522841)) (node (lf 102815008792731) (lf 35738221912093) (lf 57731273252903) (lf 3342663)) (node (lf 55528894341157) (lf 869299194305118384) (lf 958515) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 1572928) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 1794259) (lf 1148555359906676926)) (node (lf 30238650343447) (lf 11437512784544503578646) (lf 69825364418591) (lf 3375401)) (node (lf 86441664369572614550798358) (lf 139101174472877) (lf 66527500738601) (lf 3162463)) (node (lf 56628540153895) (lf 127008023109831) (lf 2056419) (lf 100065759117336))) (node (node (node (lf 113809185431687) (lf 125358687682646) (lf 113809185431687) (lf 113809185431687)) (lf 26941055115281) (lf 122609976631447) (lf 3227907)) (node (lf 118209782145171) (lf 106115288719513) (lf 8265145767599913156766) (lf 3326257)) (node (lf 53328528793625) (lf 96114251527134608856891438) (lf 16980484301) (lf 3359079)) (node (lf 22542605918217) (lf 7315529805) (lf 8121147447) (lf 123155772080156)))) (node (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 5302181903) (lf 136905775456441)) (node (lf 10403111059) (lf 3691405331) (lf 1810525) (lf 3457297)) (node (lf 101715631349909) (lf 4228341787) (lf 107598678076773038304280644) (lf 3375425)) (node (lf 106113677861009) (lf 1581121) (lf 16040960233) (lf 3391859))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 123709085573265) (lf 139104127525053)) (node (lf 10537345173) (lf 103916265447589) (lf 16980353229) (lf 3522845)) (node (lf 33537051025429) (lf 68723570810909) (lf 108203214782563847118569510) (lf 3293515)) (node (lf 125905692598437) (lf 869298094524989600) (lf 974899) (lf 3211649))) (node (node (node (lf 42333143965709) (lf 126456722931776) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 14765670596) (lf 8523849793)) (node (lf 47832446984211) (lf 105015777091735) (lf 123710025195679) (lf 3162411)) (node (lf 105014166282391) (lf 139100905906333) (lf 15638257833) (lf 3318163)) (node (lf 10847144912193109417990) (lf 126457663250566) (lf 1859763) (lf 123155503644696))) (node (node (node (lf 113811198828687) (lf 139652339056726) (lf 113811198828687) (lf 113811198828687)) (lf 11879702697) (lf 1108003719927611542) (lf 3293443)) (node (lf 6715326495144419672198) (lf 136901614297241) (lf 6510338081) (lf 3506485)) (node (lf 53328528777233) (lf 106115691405495) (lf 139104127590573) (lf 3539303)) (node (lf 10920940888539839889416) (lf 5167947789) (lf 7986798679) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8617085d505d1 0x8a2174c2a105c9 0x1dba44fc383071a 0x16f4237476f8f6e) (w 0x1a2c3a5846f88ea 0x121c23744758d5a 0x13c423c48a1899a 0x1ee43a548a38c1e)) (q (w 0x22963dc87028e97 0x74416a48a78d5a 0x1b8c0dd822106e6 0x19dc33986790d96) (w 0x1b2e2fe80010ce2 0x22a62ea85df0a8d 0xfc403380770119 0x174c2ec865080ef))) (q (q (w 0x15c401283ca9157 0x18bc320845f08c2 0x1d2c35648ad88ae 0x172c23848af88e2) (w 0x176423048b18b7e 0xb5a45ac6411167 0x22e607088b7852e 0x11f245dc62d0c81)) (q (w 0x120245ec0ef0c1e 0xad223dc47b0ba6 0x3644504481815e 0x21042b8883a9143) (w 0x23062e78640917f 0x230e1838303103d 0xe061c0838b0451 0x231642088bb1085)))) (q (q (q (w 0x191235dc7b70d75 0x31423048c78c5a 0x20540c988609193 0x181443948cb910a) (w 0x15c445d48cd8c4a 0x20bc4168827119f 0x23463da873a905b 0x1d563aa87950f0d)) (q (w 0x1e1e0d1818b101d 0x1732469c353118d 0x1be23cec68b0f3a 0x163432948d5914a) (w 0x206430a862d0712 0x235e4038813102e 0x207e40f82fb1089 0x207c17b830d1039))) (q (q (w 0x1f4c17a87d8903f 0x1d9a40fc81f0fae 0xc043ec47678ed2 0x190a461c8c30fa6) (w 0x19f434c48d98c5a 0x1a66452871e8cfb 0x236e249848f0a05 0x8a246ec5d50589)) (q (w 0xa441df48df850e 0x238e38182d491c3 0xac2472c297056d 0x191a158c2b90b6e) (w 0x176c32142b98ae2 0x1a1e34386bc91cf 0x1af646283530c8d 0xfa4373875f0e7d))))) (q (q (q (q (w 0x164c11448c58442 0x1892474c34906ae 0x23b643388eb8c12 0x182c31248ef90de) (w 0x2f415282c491e3 0x23d614883b691e7 0x191247bc5930b51 0xe3c1de48f986a6)) (q (w 0x1a0c37448fb8316 0x115423046e98442 0x23fe30882e491fb 0x1912480c5c90a45) (w 0x15e4114435d86ba 0x24161c883951207 0x8a2483c5fb1135 0x13cc45e49098c62))) (q (q (w 0x1aa63d186a8917b 0x8a2485c4c108c1 0x1edc37d490d847a 0x130c2bb8646921f) (w 0x2084189886e8987 0x244e3b486fe9223 0x2456260862d06b9 0x8a248bc1e105c1)) (q (w 0x181431043918722 0x246e2b486469233 0x1dda3d4c7ab0f51 0x12ec284491d8f72) (w 0x24862b885a8923f 0x1892373c6e70441 0x1a1438249238c0a 0x239414b86fb05ae)))) (q (q (q (w 0xb9a342c5f70bd2 0x3a400448e58c2e 0x121423740f181e2 0x150c3038620924b) (w 0x1f5417987d68a87 0xbfc1858830924f 0x18b43284927924e 0x1c1e3d587069253)) (q (w 0x1b8c495c7a30ced 0xd6c114492d8002 0x24ac39e492f8696 0xaca495c3e90002) (w 0xa5c16a4931852e 0xd341af82289267 0x1a063418680869b 0x1c2c341c7690e99))) (q (q (w 0x24d60d981fc8e9b 0xee249bc2a70451 0x15ec1f8493986fe 0x24ee2d685a9084a) (w 0x22e249ec74d08dd 0x18d411448b98c06 0x1ade34486b6927f 0x19de33c86770001)) (q (w 0xeda33cc68b11c5 0x1602471c26304ba 0x25062d485ad0812 0xb924a1c04f022d) (w 0xb0a4a2c1eb126e 0x1a2436e49478542 0x1c36344870c8dbb 0x1c024a4c1e50451)))))) (q (q (q (q (q (w 0x24b411046898d12 0x1b8e37182208e03 0x8a239ec73d07d1 0x1edc357492d868a) (w 0x90c16246fb8df6 0x253614a82c89297 0xb6a4a7c57f0a5d 0x1fc24a8c5fd01ae)) (q (w 0x24a9c18502fa 0x2542338c6730ce2 0x1e6c36d467386ea 0x45a4a8c6b30db7) (w 0x1eac358495581b6 0x180c1b482da8d63 0x2566316865292af 0xb4e16d85bf05a5))) (q (q (w 0xfc216dc0d9100d 0x1184205895b8962 0x25761ee845508c6 0x1a2e345870305b1) (w 0x244c15a470381ae 0x202a2d8c5b10d6a 0x132c417491381b2 0x1ee436b495f9046)) (q (w 0x258e1b4893292c3 0x1d624b2c45508f9 0x234626c83e911a2 0xad2496c34f1259) (w 0xf04233496791aa 0x25ae22a846292d3 0x25b615b85c90a41 0x25be2d684090b51)))) (q (q (q (w 0xef41dc82811259 0x190c29482c292e3 0x189c31285cf0baa 0x176c11e82c292e7) (w 0x4024bac2410c86 0x11e24bbc0050006 0x136c23c497989c2 0x8f4165497b88b6)) (q (w 0x13c3e3497d877e 0xd1c1aa822892ff 0x1ca63da8728868f 0x89415181cb0585) (w 0x19342e282dc9303 0x1eac3cd87bb0e12 0xef23bdc77b0efa 0xe141a347ab8506))) (q (q (w 0x24e23ddc3bd077e 0xa341418229068e 0x1dec29d49398f76 0x1dce3b487728ef7) (w 0xe024c1c5690c85 0x26161dc83bf051a 0x143a3bec79b0ef9 0x13942874987887a)) (q (w 0x10f4270850e9313 0x1dde4b087769317 0x4a4035806d0e01 0x5b40ab815b0256) (w 0x1dc63cd877082db 0xef24b0c55d0c4d 0xd3c496838104ba 0xefc145838084bb))))) (q (q (q (q (w 0x1e4136498d8772 0x24b412e83810502 0xb1203cc98d069e 0xa34114425d8bb6) (w 0xee41df837f070a 0x26461bf8228931f 0x21b209bc1370655 0x15c432149938aaa)) (q (w 0x243612f890c932b 0x24324bec34f12f9 0xefc16282cb0546 0x26660628462932f) (w 0x984329499b88aa 0x104e2098066933b 0x16aa340c6810001 0x267e14183bd04d2))) (q (q (w 0xb9a4d0c2831259 0xe1449649a383da 0xe424d2c3bf077a 0x9941714391872a) (w 0x184431683950ca6 0x26a628a853a934f 0x41a4a5c94b058d 0x1c8a4d5c0050006)) (q (w 0x145429e47238e4a 0xe2430882e8935b 0xa844d3892e85d3 0x26c649f8652935f) (w 0x40a3b9c7730d69 0xef2081c105000e 0x1182082c1930702 0xd2411449b3896e)))) (q (q (q (w 0x89c1b249b586ae 0x7c23149b78446 0x174c06181251373 0x1b2639286c89377) (w 0x24fa483c5f5120d 0x26f632c86550b26 0xce643883390fe5 0x26964d289a1131d)) (q (w 0x26fe1a7828d077d 0x24fc11483930ca9 0xd4c4cb83b89383 0x195c2e78658932f) (w 0x204c070884e8caf 0xa8415281068cb3 0x271630486209387 0x255a174c2ed05d1))) (q (q (w 0xd6c4ba495781c2 0x251630a894492eb 0x1af24c6c18f1319 0x63c03c46bd8c6e) (w 0x1dee300877a80f3 0x233fc67f0001 0x19ec00046758cea 0x26635180988003)) (q (w 0x88233dc6df0441 0x1b9411046a38dc2 0x8ee375823a8443 0xc8a36fc70f0645) (w 0x1ce41f443238e22 0x1b9639d83e88dc3 0xfa2375c73f07d1 0x1d0c20143e98e82))))))) (q (q (q (q (q (q (w 0x1c3e3a784948807 0x1252388c7510929 0x1e7c2e644958ea6 0x17363d085cc8e73) (w 0x1c3a360c7b90d81 0x1edc04c470f8f72 0x8ee3db823a8133 0x1ce2388c7b70e21)) (q (w 0x1e6c34f47398f6e 0x1ad63b486b48d3f 0x1afa363c7690d8d 0x1c9435046bf8e4a) (w 0x1c5e3d987168d43 0x1b42349c7b30d25 0x1ecc39846d18f66 0x1cc63d987568e4b))) (q (q (w 0x19ea39dc7b30f19 0x1ecc370467b8f66 0x1cfe3da87828dc3 0x1a8a33ac7b50ce9) (w 0x1ed437246a38f6a 0x1b363d186cc8dcb 0x1e4a395c7a30e55 0x1e5437947418f2a)) (q (w 0x1cd63ca87348de7 0x882000c7950001 0x1d7c34d42218f2a 0x1cb63af872c8d37) (w 0x1baa33fc75f0cfd 0x1c7434e46eb8ebe 0x1c5638e87148d3b 0x1bda348c71d0d21)))) (q (q (q (w 0x251417046f78e3a 0x1d0e1f688ac8e3b 0x25b203bc00300ed 0x16441f8474f8366) (w 0xe8a3a9c8ab0ea3 0x1a661b488b90d32 0xaca3abc1b30a49 0xfc23afc1b31202)) (q (w 0x115c2bb875309ce 0x1d4e25b8461116a 0x17bc487876f0ebd 0xda407082d68ebf) (w 0x7a430a854a8ed3 0x1e0e12486448a97 0x1e360e182a5058d 0x1baa3c9c39111fd))) (q (q (w 0x215226ac4d509a6 0xb1a1b5c36b06d2 0x179c44746eb8382 0x10f428447958bca) (w 0x211a3cfc4e70f37 0x20ea3d0c80b06d2 0x1a623d1c5e70bd2 0x259c45c46998666)) (q (w 0xe341de47b3852e 0xa0414589908f6b 0xef23dbc3bf0772 0x26d414087b9870a) (w 0xf0423248ad8f6e 0x240601182c291ff 0x8a44a2c9810546 0xefc1dc897504be))))) (q (q (q (q (w 0x9044844967932e 0x1c02120c6470c8a 0x19520e9c1d303b2 0xd4c4b349098c5a) (w 0x8c12281ca92cf 0x19142ed82c3058a 0x2514162496d8c8e 0xa0411449458546)) (q (w 0x34433b42818516 0x25d60eb89a88517 0x1aaa4c0c0d11255 0x1a024c8c0e50002) (w 0xa7c16b499781b6 0xe1c17249c781a2 0x185c15082ed01f6 0x272e30789089393))) (q (q (w 0xdf24e6c56911b1 0x201a1bcc379043e 0x20621bec855071e 0xdf61be83870712) (w 0xfc24e7c2ed128d 0x18c432249d189da 0x275600086a493a7 0x45a4ebc40f00cd)) (q (w 0x6d41e249d981ae 0x276e2f3851f0a42 0x13044eec0c708c1 0x44a4f0c45513bf) (w 0x14f24f1c0d1014e 0x19124f2c51503ae 0x29c33f49e78822 0x27ae0ea82d893d3)))) (q (q (q (w 0xb924f6c38f0775 0x27243f749ef85da 0x45a4f8c17d12a6 0xa2a4f9c04901aa) (w 0x35c16b428b81b6 0x45c056899693eb 0x1fa24cbc11913c6 0x27c60be817713e2)) (q (w 0x11824fbc51503bd 0xd9c1dd49f9814a 0x11544ee87f093f7 0x27f62bc88d893bb) (w 0x272a4ffc0d51255 0x280646c8579113e 0x7fa501c0a50231 0x1adc0248117005e))) (q (q (w 0x15e444f4a058dba 0x28261cb89ca940f 0x27b2505c9c9102d 0x1cfc3774a0d830e) (w 0xfdc507c27b0ade 0x1e042b74a118466 0x8cc1fb8a138dc2 0x285e02681fe942b)) (q (w 0x1cb413d83c5049e 0x15bc3c587890dee 0x1476119851d07fa 0x15e437bc3810775) (w 0x286e1198a129433 0x287613d867b0dd9 0x1d1250fc0170a49 0xb52370c43b0dc2)))))) (q (q (q (q (q (w 0x147c29285c903ea 0x1e9c3b787b10e1a 0x2886119856e8e8b 0x288e1e286810e5d) (w 0xbb41624a25802e 0x277c4004a278542 0x1e2c4cb8a2988aa 0xd4c2b4856f11b2)) (q (w 0x184c2c68928932f 0xb62515c84f10aa 0x1adc386811703f2 0x28be00b8118945b) (w 0x19d40da804d0a4a 0x2152518c0d101b6 0x6ac4a64a339402 0x1dbc2908739146b))) (q (q (w 0x178c2c685188e73 0x18b430789290542 0x28de422886508aa 0x160c2c6897510bd) (w 0x28e6432860f1252 0xedc51dc34f1379 0x234251ec2ed0712 0x27b440349ff93fe)) (q (w 0xd441da82ed10aa 0x93c16943b586fa 0x63c4f64a3f84a2 0xf1439686f49483) (w 0x275405a46f584f6 0x225c309896493ab 0x7fc4fb85229487 0x2024279886493ef)))) (q (q (q (w 0x28ae5158852948b 0x14f2523c9c911ad 0x282443240318062 0x28ac52388631012) (w 0x95412789a89413 0x19d406d8a2c84ab 0x9ec50e86ef053a 0x195c2c688949493)) (q (w 0x28e44314a4b9396 0x29363b887ac9473 0x17cc28a861d0a42 0x24b41654a4f8bce) (w 0x7d45274a5185da 0x162c1f289a91442 0x1e9448e825509b2 0x26a62f985e70c3a))) (q (q (w 0x26a420d84210a71 0x1cfc398873b0837 0x95413d86ef0dda 0x145430e87a5123a) (w 0x148a398c5e70be6 0x234433b81b50786 0x1d12468c4d90eb6 0x17244684a539442)) (q (w 0x271c16982d501b6 0x1bcc13d8251049e 0x1ec438684d90eba 0x28c2379c7a70ede) (w 0xa7439f8a2d1442 0x1adc13d8a1d0dde 0x276a518c3e511a3 0x1a04397878b1442))))) (q (q (q (q (w 0x14742914a55836a 0x172452a851d8a42 0x271c16982d501b6 0x1b743868251049e) (w 0x18743d3876f0f62 0xf9451885e70bee 0x1e9c3b787b10de6 0x1bce2f385f70c3a)) (q (w 0x1a04512878b14a5 0x1adc0fd81b50232 0x14743d8870d138e 0xb4c16a80db0b92) (w 0xf8c4688251049e 0x1c3436e876f0de6 0x17dc30e87b10f4e 0x131c2f387311412))) (q (q (w 0x1cc60268a2e8de7 0x234639883e51445 0x234426c83e31445 0x34439886810ec2) (w 0x148429285c9145a 0x1e9c35b8a050ede 0x28242fb861d0f62 0x1bcc119822d149e)) (q (w 0x1a02379c4c70bce 0x6d408c81170126 0x1cc41e2476183f6 0x1cac3b0852511a3) (w 0x271e509873d07d2 0x28aa509ca3710c5 0x9ec126825514a2 0x29404986770de2)))) (q (q (q (w 0x7ec0da8119022e 0xd443ff4a2f8356 0xbb41db87ff86a6 0x54c29f83671456) (w 0x29c03883d30b16 0x1a4c392873b012a 0x9ec37786ed0cea 0xd4c513472584de)) (q (w 0x28c651e889c8e77 0x95451586170e76 0x29402681f90e4a 0x27cc1378113022e) (w 0x1341e189f68e4b 0x1bbc37686750da2 0xba452143c384f6 0x33c1e182551456))) (q (q (w 0x271c5178725019a 0x1b243b7891d13e6 0x1e9c3d286b70dba 0xf0e2f3861d0f62) (w 0x241f883d908f1 0x115405e84bf0962 0x8c0e582450d7a 0x28c41a9873b0586)) (q (w 0x17cc51582a105da 0x72a1ecc2ad0be2 0xd4c39d82c30046 0x185c15082ed1462) (w 0x8cc1168a4f1456 0x284c1ec83c30456 0x14721e1c26f03e6 0x1dbc08b85c903f6)))))))) (q (q (q (q (q (q (q (w 0x1e9c35b86dd145a 0x17dc06b861d0f62 0x1bcc26484cf0786 0x131c27f85e70916) (w 0xf0e33686670cc2 0x106a017c02f0061 0x1aa439f87410eb6 0xbc07286a70d56)) (q (w 0x247408b81190126 0x18743d887a50d6e 0x179c50485f30a2a 0x1cc044441b898e) (w 0x1d7433a867d0026 0x292c521451d8eb2 0x2240a086df06ce 0x1b8c03989a9053a))) (q (q (w 0x275434b87850f22 0x1ea413b84c70cee 0x147426c84910926 0x17dc30e87b10d42) (w 0x1e2a0a0c2730bce 0x2242b780730d3a 0x6d400b80130a4a 0x147426c83e50282)) (q (w 0x1ec4350827304ee 0x17dc30e87a70ede 0xd9c52540738bce 0x19dc3c28a210e8a) (w 0x2245128a430026 0xf8c210842312ea 0x33406d80d100e6 0x1a8448e81170232)))) (q (q (q (w 0x18743d887a50d6e 0x179c156841b0bee 0x27fa039c04f098e 0x22400989d500be) (w 0x45c08c8151019e 0x1ec435b86a113e6 0xab450983d90c3a 0x131c2f3826f03e6)) (q (w 0x1ec2009c073009e 0x187408b805f8d6e 0x4c2fb80d70283 0x13c03984c9099e) (w 0x122c27f84fd0786 0x1984333866d0bce 0x183c27986548027 0x2194422862d072e))) (q (q (w 0x27c2039c8631012 0x45a0a8c169076a 0x7ec0fa8a2f0062 0x140c5088521045a) (w 0x1dbc48e876704aa 0x1e9c3d287af0d6e 0x17cc28a861d0f62 0x5442f3848b1412)) (q (w 0x2152018c26f00e6 0xed652388d709e6 0x46401780931321 0x148439881fb022e) (w 0x9542818a110a3e 0x1adc3b7891d0ece 0x1ec43d387a50f5e 0xed42f985150c3a))))) (q (q (q (q (w 0x5442f3848b0062 0x148a018c26f00e6 0x24c4c881b5002e 0x247408b8119005e) (w 0x1e9c3d286b70ede 0x17cc28a861d0f62 0x14e21e1c5e71412 0x1d0439a858b07a6)) (q (w 0x24c21b80e50d56 0x45c08c8503005e 0x1ebc35b891d0ece 0x145430e87b10f4a) (w 0x9cc1e183b50be6 0x1cc0a88031009e 0xc62f3826f0916 0x39640b89e10fd1))) (q (q (w 0x3941c78a291139 0x2192072c7ff0776 0x3944318953122a 0x9bc072c17d02d2) (w 0x1724508852082a3 0x45c5168a3f03f6 0x25621dac6b70e1a 0x204c44f83c38b1a)) (q (w 0x106e279881687b3 0x2882211c3f50789 0x108c292849187ee 0x19dc34087850e5e) (w 0x133e02681fb0993 0x17dc30e87a70ede 0xd4c39c44fd8bce 0x13fe2e585c90b8a)))) (q (q (q (w 0xb5228ec66710e1 0x1bc413d8251129a 0x8b40fa81b50cee 0xfd451245398356) (w 0x7fc1278a110a4a 0x28e428e83530a72 0x1e9448e86dd0e1a 0x1dbc1da80d101b6)) (q (w 0x19b433386610f4e 0x1ec435b8119014a 0x179c24585f70c3a 0x106e20d889c8b8b) (w 0x1f3440c818f0ded 0x183c27983d88b97 0x1cc4524822b0b96 0x93c0eb8a110a4a))) (q (q (w 0x106c1a9853903fe 0x198413785c5148a 0x34406d86dd0e1a 0x199c3d3876f076a) (w 0x1adc08c80a50cda 0x122c2fb861d0f62 0x34406d84fd0bce 0x1dbc3308151076a)) (q (w 0x17dc30e87b10f4e 0x122c2f3866d0cce 0x13f650388d887b3 0x147a29cc58d0b59) (w 0x290c4cb85c58a2a 0x28e428e83531402 0x1dbc33086670cda 0x3343d2891d0f4e)))))) (q (q (q (q (q (w 0x34408c80db144a 0x18743d886b7022e 0x172e24585e70bee 0xfa4371831f0e21) (w 0x1d842e085c70cee 0x14943a2851f036a 0x172c522841b132e 0x46406d80d1144a)) (q (w 0x9cc21b8439022e 0x140c1ec804f04ee 0x1adc3b7876702a2 0x18743d887a70f5e) (w 0x179c24580310bee 0xc633086670cda 0x44c08c80cf099d 0x8b4264415193e6))) (q (q (w 0x179c33b86f104f6 0x10e60da8a1e87b3 0x17041fa870f0dc1 0x7ec20c85210a4a) (w 0x254067811702aa 0x10e44f983d9012e 0x25e2f38a1102a2 0x1e2c3388761142d)) (q (w 0x24bc16443d98f02 0x13261508a5110c6 0x42c0ff81ab108e 0x94c0ad8151014a) (w 0x25c1268251049e 0x1b243b787670a06 0x1e943d786b70dba 0x122c30e87b10f4e)))) (q (q (q (w 0x19d204bc1770bce 0x133e08b8151819e 0xff429181fb036a 0x9ec377873f1442) (w 0x27cc3b1876f0466 0x1bba2e0c76b0d6e 0x6d413d811702a2 0x1704290822d03f6)) (q (w 0x1adc4f987630ede 0xd4c46c41518ed6 0x1324429884510aa 0x6ac0fd8119014a) (w 0x15a451083fd0a46 0x1d8c3b7876b0d6e 0x236450389588b83 0x215442783530b1a))) (q (q (w 0x13222e3c853108a 0x6ac0fd85cb9406 0x33c1ec85c10a42 0x944127825302b6) (w 0x1b2436e8151049a 0x1adc4f987630ede 0x27cc26741518ed6 0x17063948422899f)) (q (w 0x1a761768353128d 0x6d413d85c10ddd 0x2844290851f045a 0x1a864f987608b83) (w 0x56c06780d50ced 0x6d435086ad0d82 0x19da350c7850f16 0x7fc06780d5009a))))) (q (q (q (q (w 0x1acc36086db02b6 0x1a8429188d10d5a 0x12443c487850e5a 0xba444e46a187ee) (w 0x27843f846a78d3a 0xd040a486a710c6 0x294347871300c2 0x33c06a84c90cee)) (q (w 0x1aec360815b019a 0xfd42e586af0d5a 0x147c0d581fb036a 0x93c12986a10a42) (w 0x93410f821b04a2 0x54428182ad0b82 0x1bbc13d43f582ee 0x6d42e584cf049a))) (q (q (w 0x133e0d5822d03f6 0x56c2e0c41900e1 0x1bc413d821d06ee 0xdda2e5c7190d2e) (w 0x1bb438d827b043a 0x106403886930cfa 0x19dc04a815702aa 0x45c089804d0b96)) (q (w 0xf9421d409593e6 0x17040ac441987ce 0x42c0a484190266 0x8c411781ff06ee) (w 0x1b5413d81df043a 0x1a5c35c86f10e92 0x33c33b867f0e32 0x219448a87f08463)))) (q (q (q (w 0x2b417382ed10c6 0x1340ff8119039e 0xa8404a80cd0462 0x18204ac9f30b8e) (w 0x1064099814907f2 0x1ae438987490682 0x42c06786770d1e 0x7fc0ad8159009a)) (q (w 0x86c128824f04a6 0xab42678095043e 0x1b2435f89f30b8e 0xfd43ba86b70dba) (w 0x171c0bb81510a06 0x25c2f885bb0be6 0x256204ac5e70916 0x218c4328593072a))) (q (q (w 0x1b5204bc4c90d4e 0x7fc39881df0cfe 0x171c04b81ab0a46 0x2942f885bb0be6) (w 0x46430e80cd019e 0x1dbc3d489f3022e 0x1d8c3b286b70dba 0xfc2099c5e70ed6)) (q (w 0x125c0a8c41109e2 0xd4c46388d91466 0x566429884510aa 0x218c432890511b1) (w 0xbac17382ed057e 0x53c24a421b8542 0x14840a7ca150d42 0x18742dc85bb0b7a))))))) (q (q (q (q (q (q (w 0x1b6c36e876f0f5a 0x86c0e781ff0db2 0x33405280970356 0x185c2f381170232) (w 0x1c6c1bb421b82b2 0x56c0aa831f0442 0x147c393842282ab 0x33c06a814f0ce2)) (q (w 0x33e0fa81b502aa 0x1e0424a81310cf5 0x33c2908491142a 0x18742dc85bb0b7a) (w 0x1adc3b786c10f5e 0x86c35786ad0d6a 0x4cc2818087086e 0x13c0bb85e70916))) (q (q (w 0x21e04a827304ee 0xed204ac389076d 0x45c28180cf809e 0x1ebc35b876f0ece) (w 0x35c30e87b10f4e 0xc40bb80870bee 0x19b433386610026 0x1492009c5e70916)) (q (w 0x283a018c3fb0802 0xbb440440878466 0x185c17582e301f6 0x260451640d58542) (w 0x148429285c90e62 0x1adc50280311436 0x4c650c864681f7 0x4ce16485db0c89)))) (q (q (q (w 0x1ba43c5414f86a6 0x128405a41f59442 0x86e2e4851e816b 0x1984137817701c9) (w 0xbb43ff82ca81cb 0x26405289dd043f 0x2241bc806b14aa 0x1a441a180630646)) (q (w 0x128424787170e2a 0x286c04387810f16 0x127c1568a2103ea 0x6d40fd822d0356) (w 0x1ca031c76f02b2 0x2312044c159148e 0x217a097c8db025e 0x87c43188650786))) (q (q (w 0x2641b380a5014e 0x1ac52a812f02ae 0x147c04481550dea 0x16ec2de85f300c6) (w 0x1ebc30e85bf0b72 0x1dbc360869f0eca 0x1ab435986b10d6a 0x179c24581170d5e)) (q (w 0x6d40fd822d0356 0x26ba031c1590c2e 0x219431686450582 0x185c04b86a710c6) (w 0x94c0ad409782b2 0x100428f409984a2 0x22404c806307f6 0x1ebc30e85bb0be6))))) (q (q (q (q (w 0x1ab435a876f0d82 0x25c06681170d5e 0x6ac24f85e70916 0x12944ea406383f6) (w 0x435280b507d2 0x46406880db0d02 0x18743d886b7022e 0x18a05ac48b0bee)) (q (w 0x179c15680b50a02 0x276a031c1b503f6 0x21c13d86ef0e52 0x22404c815500de) (w 0x1ebc30e85bb0be6 0x1ab435a876f0d82 0x25c06681170d5e 0xf8c24f85e70916))) (q (q (w 0x106c2c6865680df 0x28e204bc89d112a 0x160c4ba40db948a 0x106c1c780970cae) (w 0x53c097c89d102e 0x46406b80a501b6 0x1e9435b891d022e 0x1bc2fb861d0f62)) (q (w 0x6ac11681fb00c6 0x18e24f85e70916 0x13c03581df03fd 0x1e040aa80870da2) (w 0x2241198a210132 0x18742dd85f30a42 0x1b0436d87af0062 0x1ab435986b50ede)))) (q (q (q (w 0x282a035c5e70d5e 0x23f2037c0730e76 0x122c0358113014a 0xdf44f7406b893e) (w 0x21e150861700e6 0x33442b82e910e5 0x13ec031806b02b2 0xa7c512852280d7)) (q (w 0x1adc51681130b92 0xd0a04cc031140a 0x7d43c586df0e2a 0x123c24682331442) (w 0x2d407d8439015a 0x1adc08c80310f52 0x7fc16782d1049e 0x1e9c3b780990dba))) (q (q (w 0x179c2fb861d0f62 0x289429240b58916 0x281433b87851442 0x46404c80d10062) (w 0x1d5425540db8d6e 0x36c21c80ad1442 0xab408c80b507ce 0x1e9c3b780310d6e)) (q (w 0x179c245861d0f62 0x87452440b58bee 0x172416a825106f6 0xf6438d8a210a42) (w 0x13402781f90002 0x26406880d7016a 0x1b74502876f0062 0x1ec43d3870d0d6e)))))) (q (q (q (q (q (w 0x18c03585f70c3a 0x13ec2f3848b01ca 0x26b2000c0130cc2 0x19b400040138be6) (w 0xc615089ee8003 0x2031c0270011 0x15e40e540018cce 0x266024895480d7)) (q (w 0xfc205ac01503fd 0x227c4ac8909085e 0x231c2bb85790962 0x22441a9860f11b2) (w 0x3463338661111e 0x6000866d10ba 0x2192018c6170061 0x1b6c10040db8cc2))) (q (q (w 0x198443940e58d66 0x55643888c701f7 0x5540dac35310e1 0x127c333885702ab) (w 0xa4c09841df8cda 0x4c643887c71016 0x14920fac66d10ad 0x199c0aa41f98356)) (q (w 0x199c431415583ea 0xd4c50041fb8cda 0x25e4e58096843f 0x24a2110c0d705b1) (w 0x12fc258860f0ea2 0x19b40fd8a4510ca 0x242440c41fb8cc2 0xdf430b89c910e2)))) (q (q (q (w 0x87c514422d82b2 0x25c521423190e2 0xb6416a80cd06ce 0x6bc2b789db0b92) (w 0x1e0439385f703fa 0x8e409a8146812f 0x14942b7821d046e 0x1e0435c809703ee)) (q (w 0x1344f186710cee 0x1b7435b870d0092 0x1e9c3b787b10d7e 0x8762f385f70c3a) (w 0xf9c21083c512ea 0x1e9448e84c707c6 0x1adc4f186710e4e 0x179c2fb861d0f62))) (q (q (w 0x25a127c04d0092 0x8e40a340138026 0x7dc292856f046e 0xf9424983c50026) (w 0x1e0412783d309b2 0x19c439987590e4e 0x247411889e30cea 0x1adc36e86bf0ede)) (q (w 0x1ec43d387a50e1a 0x131c11685f70c3a 0x4e024804d0bce 0x1f0c1a98293076d) (w 0xdf417689c910e2 0x13043f4409782b2 0x21c41188a2909e6 0x50c18f8134828f))))) (q (q (q (q (w 0x172416c82d50216 0x1842b789db0217 0x13c02681fd035e 0x1861f383e30bee) (w 0x14942b488d910e5 0x106c1a9806103ee 0xf9c20b8975043a 0x1dbc35f870d07c6)) (q (w 0x1a343d2891d0f4e 0x108c33b86b90f02 0x1adc4f186710e4e 0x18743d886dd0092) (w 0x18602685e70bee 0x149428f81f70215 0x10ec20c83f707f2 0x1c9c35c842300c2))) (q (q (w 0x19d433886770e8e 0x1d9c281814713c6 0x1c3435b86bf0ede 0x18743d887a70f5e) (w 0x13c00980970bee 0x179c245804d0092 0x31c0d4898e8027 0x21c4037808306a6)) (q (w 0x56404b82ed1392 0x290c307896480c3 0x190c0a8887280df 0x106c1a982c90bb6) (w 0x6ac0eb806f092e 0x80c10080cd014a 0x1adc36e81170232 0x1842fb861d0f62)))) (q (q (q (w 0x13e408481fb0026 0x198433685e70916 0xe2443940138cce 0x8c0e5823d076e) (w 0xbb40da89cf144e 0x13fc16b406182b2 0x2364484856906ce 0x882037c3530c1e)) (q (w 0x21ca041c1fd146a 0x17dc2f3887100de 0x102c262406f81ae 0x54446c409788c6) (w 0xd4c439810b892e 0x44c052806f10e2 0x1ec43d3870d0d6e 0x1842fb80d70c3a))) (q (q (w 0x122c0f9801303ea 0x199c330866d0bce 0x1862c889288027 0x206407e89a703dd) (w 0x272404380d5102e 0xdf429a82a105da 0x4a037c08902b2 0x60aa81df0002)) (q (w 0x1874009c77d0f59 0x29142fb8a39010f 0x27f2039c5e700e6 0x42c10f408986b6) (w 0x198403940d586a6 0x5dc0c2848b0cce 0x35451440738002 0x18743d2891d025e))))))))) (q (q (q (q (q (q (q (q (w 0x7cc333806f0bee 0x5f40aa85e70916 0x1cc0008177030a 0x19b442e40018cc2) (w 0xeea039c00100df 0xe3c0c389bd051a 0x4068807281ab 0x42ab806e8003)) (q (w 0x6000855701a2 0x1be13882750dcd 0x1ce2c781eb0a8d 0x346000866d10b1) (w 0x212443c85f712e9 0x24a41c885830b1a 0x21f2085c5571212 0x4be24f88d30cce))) (q (q (w 0xe2451e828d1379 0x25d443c41358c22 0x42c32b860d0b06 0x45a085c5f70aae) (w 0x13d440680d7019e 0x131c24b850307e2 0x1dbc48e87670216 0x1e9c3d287af0d6e)) (q (w 0x21242fb861d0f62 0x122c13783b705da 0x4bc1cf85e70aae 0x23642088089113e) (w 0x33e43e88d306a6 0x21242f880870215 0x179c2ab8135137a 0x20a043c089113e)))) (q (q (q (w 0x1adc36e8113014a 0x1ec40eb80d70e1a 0x184430e88791092 0x203432985f10c1a) (w 0x125c1f884f50b22 0x227c20880cf010e 0x234c316808911b2 0x122c333887d06a6)) (q (w 0x20e43b85e70aae 0x21e1768385076d 0x20c067c66110fd 0x33a041c00101a2) (w 0x1f241a88293141a 0x60c3fa8859101a 0x20c0be818502ee 0x1c2000c86f0002))) (q (q (w 0x18044ba40838d2a 0x34644f89bc819f 0x26c2085c7770401 0x4be1468283113e) (w 0x154c4ba841d0a79 0x4d60eb86010a2a 0xa7414f83710e01 0x50e06b822105a6)) (q (w 0x6bc0fe82330a41 0x1dbc11081430b6e 0x1dfc3bc870d0dba 0x45c45386728287) (w 0x197444c414781ae 0x556094867482a3 0xf2a0acc2f311d5 0x6d623084630816))))) (q (q (q (q (w 0x190a0efc005017a 0x8a449781eb8c62 0x23414782850b4a 0x25744e2807b0882) (w 0x118c010866b10e2 0x77c07f80090192 0x115423e8479007e 0x4084807b8c12)) (q (w 0x19d20fac97f008a 0xf4c35a873313c6 0xb4c29e81350e16 0x145430081d70286) (w 0x1fcc2a7855d10da 0x19ac43889df138a 0x35c024804d08aa 0x7de423880b0f42))) (q (q (w 0x13cc0fdc66510e5 0x5640fa81f7043b 0x7d642b886b0002 0x1b1c399815502ad) (w 0x14f409a870b07a6 0x18040eb814305a6 0x153c2ae886d0a2a 0x21c44ef89c50fe6)) (q (w 0x13440587a10cd6 0x87442384550092 0x4340ac807b098e 0x25fc435885703ea) (w 0x4360008109008a 0x24bc0a1c5790c85 0xfc07f41558452 0x11540ef847d08f2)))) (q (q (q (w 0x102c1f841f58c12 0x151a0fbc46108c6 0x15742c686510bae 0x19442eb8544843b) (w 0x157410e858d0a86 0x87e386877e843b 0x229c169422d85aa 0x19e436b4231822e)) (q (w 0x1e8427988728473 0x21cc279880a849f 0x9ce2ae862084a7 0x9ee436855d1389) (w 0x7fa142c66b10e1 0x42c29e428f8db6 0x154c28a860103ae 0x1f1c13c827b0217))) (q (q (w 0x324231801f00f6 0x7d407c83cd0012 0x21ac304847d08f2 0x564423845503be) (w 0x3e635a811080f7 0x7dc16980a50e16 0x13b427880d703ae 0x21cc127825304f6)) (q (w 0x1ec332884708aa 0x424086885702b2 0x254408b407b8002 0x9a4496410d8402) (w 0x63c4c6807912e2 0x1ec18288ea80f3 0xa0c114407b8002 0x1c0c3564159851a)))))) (q (q (q (q (q (w 0x93e044889e83eb 0x215a13dc5db058d 0x1e43e342bf830a 0xafc18280799016) (w 0x403d81770306 0x1ee05e80088003 0x236215fc9010589 0xcb44c142cf93ce)) (q (w 0xba62c9865285a3 0xbae2bb84bf1175 0xc7e2c983990ca5 0x2032000c00110cd) (w 0x1ac161432381ae 0x173c2ea8643057e 0xd0620683ca80d7 0x19fc14581db05b1))) (q (q (w 0xb8a0edc6e70dc6 0x13b423c428b83c2 0x35c1b482d28687 0x76e30081da86ef) (w 0x15141bcc5430a8d 0xf7a1cac60506f7 0x19a1dac541085a 0x6e04780910036)) (q (w 0x2562033c97d113d 0x141432240918c22 0xf4e25b84668787 0x1ee21ecc5710c81) (w 0x263c1a489b502b2 0xf9630a89a287c7 0xf9e306858d025d 0x26d41db85a111b1)))) (q (q (q (w 0x5221f4c9590b26 0x154092414987fe 0xfd621583de80ab 0xee21fbc47f08fa) (w 0x72a1fcc9bf113e 0x4921fdc0270a56 0x72a1ffc121006a 0x145c29744019296)) (q (w 0x105e2b086228823 0xfa220cc45508fd 0x10d42d5441b849e 0x7be01e81ee883b) (w 0x10861ac84c1118d 0x2422211c5a5076d 0x252c1fd44378c0a 0x123625b86468877))) (q (q (w 0x2382247c1a51159 0x22943d244918602 0x117c01284608927 0xb141528062804b) (w 0x2bc08940638596 0x12860c28112892b 0x1872252c5930cad 0x293428f44ab8f4a)) (q (w 0x112428644c98c3a 0x18342c68650899f 0x13ee22a88bc89b3 0x164427fc4e70cad) (w 0x14160c581208a03 0x191a292c61308fd 0xc04165454186b2 0x15c446c45438386))))) (q (q (q (q (w 0x164427a86568a8f 0x18b41ab86428adf 0x18b418f457f8afe 0x16ee34487748b73) (w 0x10ae23e842b08fd 0xad22dec60908f9 0x27d22e0c79d0df2 0x102c23145c7852e)) (q (w 0x25c23045cb88c2 0x16f627885bc812f 0x171a139c60704e5 0xfc23e45c786ea) (w 0x182422a803f88f2 0x19e6363870a8ce7 0x142a33dc03d08fd 0x131c28441898312))) (q (q (w 0x15c42bb83ca8cfb 0xa5c2f682b48d1b 0x14c18682168d1f 0x1a4e05f890a8d23) (w 0x1a5646c85a10775 0x191234bc5910cad 0x176401f469f8bb2 0x19e416b46a18b9e)) (q (w 0x68c285467982ae 0x1a9e14b82b48d4b 0x28a354c4eb0a19 0x3ac05b82a508ba) (w 0x2de2ab861c8147 0xef2355c5f70c39 0x7aa131c21504c6 0x17dc05b41eb8ae2)))) (q (q (q (w 0x1374319849c816f 0x109c2148656893b 0x1ace22b849c8d63 0x190235cc03f0011) (w 0x102422f86bd8bb2 0x68c2874409880a 0x1b0622d803e8d7f 0x159a364c5950b51)) (q (w 0xf7c23c46d183e6 0x13141f784970dbf 0x1ac42d546e18b96 0x1bbe06288fc8ddb) (w 0x23c2378c38905c1 0x12dc22f46f385fe 0x1bde25b88ba8deb 0xb1a173c1e905cd))) (q (q (w 0x185c4b24703818a 0x1c4e17f86248e1f 0xb62030c4e700c1 0x9f446f47159162) (w 0x79413f82168e2f 0x1c6e30a82e28e33 0x90c392c0270391 0x1ca629782438a5a)) (q (w 0x1872048c3910121 0x22c416b472f8bd2 0x229406e86030e63 0xc9411447338e96) (w 0x1cd632286410492 0x27604e82bb0555 0xd0a15dc16b0929 0x118a1a1c60f08b6))))))) (q (q (q (q (q (q (w 0x6ea24ac5d30172 0x19fc36680e313d6 0x11ca366c6e70dc6 0x1c343a582d90066) (w 0x11ce07187b10f4a 0x17e089805f0c39 0x1baa145c3850515 0x27c08046eb8192)) (q (w 0x12dc377409f83ce 0x1c243be853a8203 0x1cee2f082c68e73 0x26ca39fc49305b1) (w 0x1d0623880a5089a 0x25623a2c5b508e1 0x1d262c687478c1a 0x23aa3a8c0030795))) (q (q (w 0x159431147558616 0x1d6e2ec847c8eb3 0x18923aec1a30779 0x16344a047618616) (w 0x1d960bc81188ec7 0x26fc496889f0f55 0x16341ca43f987f2 0x1dae196891a872b)) (q (w 0x26ca3bbc0a512d1 0x144234fc4b70d3e 0x68c3528781884e 0xe562ae83948f0b) (w 0xb823c4c3110c49 0x110c2d7478b870a 0x112428747918aee 0x1eae22a89b28f53)))) (q (q (q (w 0x2902261c3590985 0x183410e47ad8526 0xdee303837a843b 0x16f205bc5e7016d) (w 0x101c20445bd88aa 0x10263028654880f 0x1d0a38cc55f0e31 0x180c3b447438962)) (q (w 0x1d5e2f787568ed3 0x293a34cc16f0d31 0x18b416747c38aa2 0x1fc617689a4859f) (w 0x11ca131c27d04c5 0x17bc3a744738c06 0x1c5630187148e9f 0x15262a485d10a99))) (q (q (w 0x33a20bc605082d 0x11640ef40cf8aa6 0x15542ab888a83bf 0x15360de869c88b3) (w 0x14540d985ef0a45 0x202605689e88fff 0x130406388b306b9 0xd764c98820818f)) (q (w 0x1c02429c97f0fb5 0x94418d8093005e 0xb640fe82b70566 0x1c3436e86891266) (w 0x9460eb8601052e 0x9440fe822f0565 0x75c14b86dd0d12 0x96411c81fc845f))))) (q (q (q (q (w 0x75c300855304aa 0x24c33f4239819e 0x148c16c8017005e 0x243c3b788a5056e) (w 0xa5c2f786d90dae 0x154c0d986010a2a 0x3415b402f83ae 0x24e14b8689045e)) (q (w 0x148400883fd0789 0x7fc04987750a46 0x17bc373872d005e 0x8e428a81d70aa6) (w 0x1732017c1b3052e 0xf12117c62b08a6 0x8e61fe873d0e56 0xbc11c822f1445))) (q (q (w 0x148c29083fd0466 0x4d42f780930eea 0x14f40ff802b03fa 0x145430081d70aa6) (w 0x24e0dc82b68057 0x7660ec804903fd 0x8be30582fd0c45 0x23c211cc40d0c8d)) (q (w 0x10ec381425185e6 0x18942e985d51332 0x1c5212ac30b018a 0x8ba17ec8a50e96) (w 0x16ec291422f8aca 0xb521fec5ef056e 0xf2a18dc31b063a 0x26642e580270a56)))) (q (q (q (w 0x17fc449431d818a 0x135c408443b8bea 0x18b430885e288a7 0x15e41ad86468a47) (w 0x12bc25d83f086b7 0x92439a89bc8a57 0xfc426e89290b26 0x14ac46386410aee)) (q (w 0x20ba2e6c62d00c2 0x32403d462b8aae 0x37c14f82d880f7 0x1560608054853f) (w 0x2dc38ac2fd0f49 0x1c0a395c48901ba 0x492200c0c50802 0x794370472d8346))) (q (q (w 0xecc4d58213125a 0x49401281230316 0xa842ea80570006 0x704165835106a6) (w 0xc0c37585e1018a 0x1b8632e887280af 0x119239ec7170779 0xf2c232485d898a)) (q (w 0x1344266887e90c7 0x2034265881889a3 0x196c43944d189a2 0xfb424b8862901b) (w 0xf2c42e486389ee 0x17d42fb884890bb 0x2144301887a90fb 0xfbc42e487d90fa)))))) (q (q (q (q (q (w 0x166c27b485d87d6 0x178c329865508ae 0x217642e886290ff 0x21742ec85dd10fd) (w 0x24b41a883531476 0x21760f182128bbb 0x84c31285d30639 0x218e18183b3042e)) (q (w 0x21fe16285e10369 0x150e18180c50a86 0x834092886310dd 0x150c18180c50412) (w 0x1a44004420980ae 0x82c092486380ae 0x77c43148a78766 0x31418188a70386))) (q (q (w 0x229e0ef800890c7 0x218c1038123007a 0xc0c06281c30412 0x8a2104c0570a86) (w 0x24029871710ba 0x824163885d854a 0x3142a1834f068a 0x2172104c0570606)) (q (w 0xb2c163834f068a 0x150e02b8303018a 0xf40e18057114d 0x3142a182070246) (w 0x31443f403d8606 0x150c0e180570606 0x199c2ee889c840f 0x3cc18e85d30cc2)))) (q (q (q (w 0xd4c15e886900ae 0xe9c0c581c30412 0x218c1068123024a 0x3142a1803d040e) (w 0x150c0e188a70606 0x1e04285403d80ae 0x110c25e850c80af 0x2f43c681de8387)) (q (w 0xd401c847a840f 0xdd407082d28413 0xf5639b83d4863b 0x7722a1c49709ed) (w 0x213a2eec67f0daa 0x208a36ac84d0aa2 0x1b3a39bc8770366 0x24a20ddc1bb0cfe))) (q (q (w 0x181c44b46cf8c0a 0x172429d47818c0a 0x1c343c6c91d05b2 0x33a42ec7b10f4a) (w 0x22e43e840138026 0xd9c1c4838f0fae 0x185c07b847c90c7 0x102c11c445d88ba)) (q (w 0x21fe0d982b68473 0x852453c8e912b1 0x532456c217003a 0x1522459c24b0492) (w 0x3d438748bd9292 0xad400a81ba8e1f 0x89c1b041bb8566 0xbbc4a348c58446))))) (q (q (q (q (w 0x1e4c0f0893691a3 0x1854173479385c2 0x180c06e82d685cf 0xe41ee48d7852e) (w 0x237e0eb893291b7 0x75c470c0d705a5 0x24060b9811691e3 0x182433984550dbd)) (q (w 0x241630286528ce7 0xba395c1d70e55 0x237c159836f046e 0x229448785f9052e) (w 0x1dbc29086d7123a 0x154c28a81b30db2 0xb8c0f782e4922b 0x246e35a82ba83df))) (q (q (w 0x14420fec91503f9 0x18343294937834a 0x252606e846e928f 0x14b21eac68107a9) (w 0x11c2392c52f0e4a 0x2e409140df81be 0xbc420040b981d6 0x115437a44018542)) (q (w 0x12dc22a8024929b 0x8d411b852092a3 0x6cc2f781fc846b 0x19ea0fec55303ae) (w 0x1ba43cc40418082 0x19ee05f8120846f 0xaca374c8d50565 0x1ba23ccc1b30bde)))) (q (q (q (w 0x722374c1b30bde 0x132c4a440238046 0x252614c82b28393 0x9d60d782750405) (w 0x255637181d50ced 0x1b4a4aec2f50779 0x25720eec1dd0d46 0x11242d546d3870e)) (q (w 0x384458876892bb 0x96429d4769899a 0x65433d453b84ae 0x25a61a9896c8cf7) (w 0x25b60d983330561 0x35606a83551379 0xb92378c2f70de1 0x8a24bac2f70712))) (q (q (w 0xb941c2c37f070a 0x4cc2b481f892fb 0x3405a41338c8e 0xa5c0d686ca816b) (w 0x18444ba41f98366 0x1fbc1ac88448d97 0x2526198894892eb 0x1e7209fc13f0745)) (q (w 0x210216ac2d50642 0xc86421883b119e 0xac23cec3030595 0x251a420c1ad0676) (w 0xe2432a49818b1a 0x75c29f49838c22 0x14b62eb852c8a7f 0x1a0400c801103fd)))))))) (q (q (q (q (q (q (q (w 0x19c1dc4019853e 0xb52033c3030346 0xc0c3eb429d853a 0x39c00442d585da) (w 0x1f7c0c987d081cf 0x6943d446818f0e 0x11ce14b84728f0f 0xee41df8287113d)) (q (w 0x1f7e1a487168f53 0x1cf247ac24f11e9 0x1ea41ab8349113e 0x1ea61a988f48e7b) (w 0x1c5a248c3530921 0x23d61df83b906fe 0xd244da87170f71 0xc7c4e047b991ea))) (q (q (w 0xe661cc84a4863f 0x1454290498d925e 0xb8c0ae809e9323 0x1e4c11482a70656) (w 0x2634463409f8c22 0xcae26787c682bb 0x133e13f82890451 0x201a3c9c0d90575)) (q (w 0x5ac02f498d8326 0x26662fa899781b2 0x27a369c7df0da5 0xe241db827d050e) (w 0x256421784f6813f 0x13d41f842879212 0x18a438847df89de 0x1c4615482e68c53)))) (q (q (q (w 0x152e17385df0a95 0x212a4d1c5690a41 0x1b4c47a498d931a 0xd4c12e88f88da7) (w 0x1b4e0c986d284bb 0x14e0f180530425 0x84c10b85630399 0x269621e850c8427)) (q (w 0x14b22a5c55f0a95 0x14b61ec85630ae2 0x269e45681cd0429 0xd1a4d4c1590775) (w 0x1eee47a87bb04fa 0xa2e150828b1259 0x253a4d5c8db042d 0x374089494f837e))) (q (q (w 0x26be2248510935b 0x26924d8c4e907e1 0x15dc1f849c189d2 0x16aa4e4c62f138f) (w 0x13bc1f849cb8b2a 0x27562b28626939f 0x102210dc21b05ad 0x6743dd42d7871e)) (q (w 0x1eee30287588813 0xd1c1aa85931281 0x10b426789aa86ab 0xb9c2a582a71152) (w 0x3b407342e783d2 0x3b637d811281cf 0x10222a5c4430a21 0x180c427440985ea))))) (q (q (q (q (w 0x13ac0c448a98bfe 0x6541a383be8313 0xf441e7892a9283 0x1ee4316809e879f) (w 0x2474015492b85ea 0x6c60d881f89357 0x222a0fcc25f0481 0x26aa120c55d0ac2)) (q (w 0x14843ba876d0dba 0x148614b85150366 0xa723b6c57f113d 0x10bc484429d914a) (w 0x250a4d5c62d0ca6 0xd2414041838306 0xe1c0c787b7077a 0xc141a9806a8f6f))) (q (q (w 0xb8c47181ee9287 0x277634482b093b7 0x1d3e158876b0e9d 0xe020d8c1b1056d) (w 0x1dae32183b70af2 0x1c6a4efc4fd0e91 0x1c5c10b471b854e 0x18ae3158890842f)) (q (w 0x23da38bc5990e8d 0x26541a489b502b2 0x18b42a784590ae2 0x20ec2ab881a8e8f) (w 0x225c3a3882891ef 0xe2430883e893c3 0xd5c44f871693c7 0x1ce416c4717936a)))) (q (q (q (w 0x1b4a2d9c5b70b66 0x15341c245b785ea 0x1b4e1c089a88a9b 0x22b439cc03500b1) (w 0x211c49588729353 0xbd40f089a69257 0x1bec15849a7909a 0x27a62c789b493cf)) (q (w 0x8a20f5c1eb02b1 0x175c318837b0b1e 0x1574437437b8af2 0x27c62c9809093df) (w 0x26421afc34d06be 0x167c04849918aa6 0x1744394899493e7 0x17462b085710b9e))) (q (q (w 0x8f6392823d0a5d 0x1042297c57913e5 0xcb44ee44118ab2 0x1ca627485088e4b) (w 0xd823a6c74d08e1 0x6b415949dd864a 0x275e01089d693e7 0xa7a3ffc5530ffd)) (q (w 0x17a4355429f8c06 0x1ea618087a88d57 0x1ca353c5e90d4d 0x17bc04940738c2a) (w 0x185630088de8127 0x72229fc6010a7d 0xc0414541c9890e 0x237e17a88f48517)))))) (q (q (q (q (q (w 0xdea3dcc2f50f71 0x18042d9437b8aba 0x3561c780d48b67 0x148247ac0af1331) (w 0x157c17345218aa6 0x266611189a685cf 0x237a015c1b30055 0x180c366409f813e)) (q (w 0x149c01283ca8d9b 0x174c22f840d0c4e 0x18942e784b70c82 0x237e2f789148a4f) (w 0x148247ac48911e9 0x9f44cc45218bde 0xd561ac835484fb 0x248a04fc2f5013d))) (q (q (w 0x173c310491585e6 0x191c31889029333 0xd361a689038c8a 0xaa4d3c8d50c29) (w 0x18924fac91d0db6 0x14fa4fbc60b05f2 0x1c143bc82d908da 0x11b429e453f83ae)) (q (w 0x17fc382877905a6 0x14f626f89b088db 0x1ab23bcc4eb02b9 0xbdc1f1468b8d16) (w 0x24bc16787de93fb 0x18b440585b9063e 0x2512044c0890c0a 0x1d3418e42cf8696)))) (q (q (q (w 0xc7e30184d701c2 0x12ec295853d130d 0x142c221853c8697 0xd2e0c6834b0a22) (w 0x1b1c38f813f02ad 0x4fe0b7870b114a 0x5be0d1830312cd 0x20a2295c4dd07e1)) (q (w 0x116622c88270aa2 0x12be25784df0a15 0x90e28b82430821 0x104641d85511079) (w 0x14f649789d30451 0x21ac3a6c55110d9 0x1c6446d88bc9077 0x1f9238cc2270b1e))) (q (q (w 0x1dbc3a748bd8c42 0x44a3a7c1b3121e 0x114406988af915e 0x11d623a811281a7) (w 0xccc32284c10fe5 0x90c15c48db865a 0xfc2121c5590ae2 0x26aa2acc4b1097e)) (q (w 0xbe4293492f8712 0x274e260854092cf 0x1e0e31687831175 0xd641a682830775) (w 0xee40fc83be869b 0x22b412281cc83f3 0x97c11441cd842a 0xdee1bd8644915b))))) (q (q (q (q (w 0x27fe197833b0dcd 0x1772202c4050795 0xbf4238837308a2 0x374301874b0e66) (w 0x21fe2f7887e9403 0x11c42da84510361 0xb640ea84cb06de 0x24920d8c2970c06)) (q (w 0x180c07182d90066 0x144420383f083ab 0x1f4434084af00ae 0x21ba203c4b709f2) (w 0xf1c1f844af8912 0x24960ce81f8878f 0x1fda501c4b70a15 0x5a42638a031216))) (q (q (w 0x113408b81c908de 0x177423980290066 0x1d2c35b848903e6 0x3742fd82d90f4a) (w 0x1c3446b8373052e 0x6b436640298f62 0x280401981c8835b 0x132c06e874b05fa)) (q (w 0x7261ac89248067 0xd5c1a481590209 0xd641bd89d288e7 0x37416d437b8982) (w 0x13d627a86ce85b7 0x17761f583ed09ed 0x24ca06fc45101bd 0x1c421b9c37303a2)))) (q (q (q (w 0x27aa17dc2fb01d2 0x110c1f840e381c6 0x144402b87430d9b 0x29447f4711896e) (w 0xac2485c74f0ebe 0x1c723afc75f0eee 0x15e4369471d870a 0x1b4e32286470c62)) (q (w 0x2ae05580b30cfd 0x27fa33fc3cb0de9 0xa5c3cc40ab8156 0x1ba637488b88eef) (w 0x2496242827310dd 0x195a4f5c48510dd 0xe241f449ff8fbe 0x11b2500c61105ee))) (q (q (w 0x1e64487853f0c96 0x75c14b85530a2a 0x18fc1d989ca8a7f 0x1844497464b936a) (w 0xd9c38686149407 0xcb401783b70efe 0x14fc19d832f04de 0xe8449a453f83fa)) (q (w 0x1bf448786db08da 0x26421d0c51503ae 0x1fca3bfc5690ede 0x2084349886b0a7e) (w 0x275446685d30ba2 0x17fc15683110f12 0x1e6229fc6f3108e 0x153c2b0886b0742))))))) (q (q (q (q (q (q (w 0x18b448c891111b6 0x215c3328873119a 0x1bcc42382970a7e 0x24944f5886d0fb6) (w 0x189a1d0c485090e 0xc2c4ea825584aa 0x27ac3ed8485906a 0xbf21d0c4870742)) (q (w 0x1a2c089453f83ae 0x1a2e06e829703ae 0x1df443f80b30055 0x1c14384890f0db6) (w 0x1b6c00c48db852e 0x2cc04983fd0dfa 0x236c071829f0cea 0xa5c0d985530a2a))) (q (q (w 0x1c5c4ef401983ae 0x14dc450880a8e2f 0x1ab4452874b05b2 0x2bc0be811300be) (w 0xb6c14b85e90bea 0xabc02f48a1859a 0x1fe42b485510f86 0x18b4196899511b2)) (q (w 0x1bec35342af8bd2 0x16442d449118226 0x233c2b885630ab2 0xdb40db81da924b) (w 0x247439982b30a76 0x1ec43d2870d0d12 0x1fe42a885150e5e 0x244405880a9124a)))) (q (q (q (w 0x1fa42668177055e 0xa5c2f485f51142 0xa4416682db0842 0x7541b881dc855f) (w 0x1ccc17e833b065e 0x1ab448888a50e96 0x13340b88793015e 0xb6c14b88130ff6)) (q (w 0xabc3f541d5859a 0x75621081d51142 0x1fa439784930441 0x17d4450855503ae) (w 0x23d43fd41dd852e 0x7540ee87471026 0x1aaa0eac4210bd2 0xbf43d3846f0a6e))) (q (q (w 0x77637c890f0e96 0x15540eb87150c39 0x7560ea87da855f 0x15540eb873f0e5d) (w 0x12c44634371852e 0x16444da83f10927 0x7541c789ff0b26 0x14c04041d585d6)) (q (w 0x9b40d586570862 0xcb44da82b30b26 0x22e40e78367076e 0x1ec43d2870d05fa) (w 0x67c14880e1052e 0xeda029c30d0e7a 0x112a29bc8d9140e 0x164c29dc5ad0d62))))) (q (q (q (q (w 0x153c29b89b5074e 0x1cf40cf80530d56 0x17a4175830d0522 0xbf40eb882080a7) (w 0x17a42fa861d0f4a 0x774029835d01c2 0x202c27c84cd01c2 0x10c4348808083bb)) (q (w 0x1aac32b826d0a9e 0xbf43d38593039e 0x243c0cf89b5074e 0x14c39e85370df2) (w 0x222a029c30d0522 0xcb4055899510fe 0xacc05981ac8157 0xdb405587990d4e))) (q (q (w 0x22e407180df03a2 0x1c34344874b05fa 0x278430e87b10f4a 0x204c26680531052) (w 0x192427c81dd0cb2 0xa5c2f485f50c5a 0xabc3f540ab859a 0x1fa426680e100a6)) (q (w 0x17d427c80ab0ff6 0x195a029c4210bd2 0x156427788c711d2 0xe3c2b782eb07e2) (w 0x215c0ea80530157 0x1f5c05787ee80a7 0xcb445382b50c22 0x75647a87ee835b)))) (q (q (q (w 0x11a429b809f103e 0xa440f985e90c5a 0x22c406c87d6813f 0x227c2c981ad0122) (w 0x1d2c04f8357136a 0x18743d887a50d12 0x9f204fc5e90bea 0x24ac4da85931242)) (q (w 0xa44324854f0aa2 0x27e1568469013e 0x24445882db0fad 0x26d444f8593035a) (w 0x1d2c3d8868906ae 0x7543eb40918f4a 0x15e444f82870c22 0x24446388d90962))) (q (q (w 0x17a42fa84690c3a 0x24bc2ac40918842 0x154440e882d0c22 0x133404f80910aaa) (w 0x108432484f90c6e 0xa1c45384928123 0xdf44038611013f 0x192427c84690122)) (q (w 0x18fc20e85028123 0xf042e241ad893e 0x22ec22f884d0ad2 0x1dbc3b381ad119e) (w 0x6b630e87a70f5e 0x12c431f86ed09ed 0x941a041d58cae 0x22ec13ec45f03bb)))))) (q (q (q (q (w 0x164c2e981d5119e 0x14dc1d389b5114e 0xabe148830d0e7a 0x164c45385d30359) (w 0xd244da889f02b2 0x6cc3e141ad86ae 0x265446c884d0ad2 0xabc40e8555035a)) (q (w 0x201c3f784cd02e2 0x13e423480911402 0x10842f485f50c5a 0x18441c4809e8123) (w 0x13e42348091109e 0x14e42b80ab00a6 0x19b4029871710ad 0x1eca029c3a110de))) (q (q (w 0x11c42da844d13f2 0x38445c870b0d06 0x1d2c3a282b48123 0x44c35786ad121e) (w 0xa5c06e817d015e 0x22c42da82b4813f 0x1ab4487874b08e2 0x2bc15d81ad8d5e)) (q (w 0x6b4089436d81b2 0x1a8c0598840835b 0x96c2c4878f0cea 0x107c01685c30c9a) (w 0x1ef40ad846f08e2 0x4ac48786c70d06 0x1c14385870d0252 0xdd407088b90cf2)))) (q (q (w 0x38429f40b3852e 0x14c07d886e8253 0x226c332886080a7 0xdf433680da86fb) (w 0x235c48d870a81b7 0x5f4345437d81c2 0xa4429b441d815e 0x127e09488208927)) (q (w 0x22e21b8c0dd06e1 0x140e1ba80e1127a 0x2ce26581710165 0x14641b083270a45) (w 0x12c422b88cf0f06 0xb240d587c28a47 0x1754418884f109a 0xa6f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(9,13909340484167639949353),(12,67964752563663041946522715101067550749),(13,515044718053547161499015979150),(17,810742502202318997),(18,14765670533),(20,282128003923414937326745865160429166261684433114513412),(21,7261835529744121302002566739337220),(23,886396201694690895436865437737),(24,7932969250889076744342),(25,68623971400985033413164912004510720004),(30,1008912431551160473),(31,1108007568553951367),(32,1108003719927357575),(41,1139547051676852277),(42,6789217058628868120709),(43,123709823770784),(47,2454463750953809558968432324689940),(48,1148557009711014095),(49,7268863942938726662278),(51,77077322904563873509220500),(53,76473671809121789301661864),(55,1819489987478298665),(57,1044962122311065775),(59,4422080338314117699579800034803847),(60,869295895299211280),(61,12147925126),(65,14462598659849064669190),(67,7121289989799294664879),(68,1148557009911980062),(72,36556163441177744365660458447639322655),(73,11363649242107861958661),(74,9408708775686396371120),(75,9298167939327006572692),(76,84628054247701536751951879),(78,837771247731761301),(79,19608080564318390301049005588619698201),(81,968373436022988947),(85,140204712665247),(89,172883050577820533488189391463214068523037),(90,10920940888539839766533),(91,13872496534515737878569),(92,968375085223272584),(99,16980025501),(103,13208364209366676987945),(104,1148553159809441964),(105,292182262275129476396125159443),(106,9408947485158948462749),(109,139654621298785),(111,103367511432038939214929939),(113,93696104843578564000686087),(114,10367538570177045381128),(115,87421443301508),(118,11400484171913575448596),(120,100615582834820),(124,15827450544176243048456),(125,17046642785),(128,1139534415212748953),(129,963870386419859607),(130,8301904129064263057567),(133,31133566412661804285370376),(134,2109588490735310590562870363340808),(148,1022569605757963434224976732191),(151,1148553160883183793),(152,66498041368781755693383696),(153,59155777806808923694313832570239623236),(154,13208332683068297371689),(155,75564874335441879278280861),(159,6308062139110387334531966749032469),(160,2454463750953809558968432324689928),(161,139104999669933),(163,314463368375831114154378469384),(164,703177750449056501326776868884),(167,9335043399330074755220),(168,1135043454063018081),(170,1139548157161939118),(172,12953534641),(174,9408979010358152175775),(182,5801001898111737049873366395265028),(183,76472970819338938034225305),(193,84628386437713650757320721),(196,1148541614802854045),(214,19608019702233995647002548966812467220),(216,31243054532702801631831609159590046484056261181460),(218,125358419640452),(221,51177630844839428400516100105909190662),(225,1013431975707672733),(228,9335065932172424052893),(230,586853704731351957705168593062),(233,31131979875570177766735876),(234,42374274404601084021590294152946778270),(236,89464348038143194538647559),(237,51509674068472335329081600336944316420),(238,1067478470778044613),(239,15302303891),(245,1139536612759666865),(247,609136019573626447386241253544),(250,84931392507254564823752729),(251,119860861976724),(252,9335043399330544681120),(253,17046446145),(254,38387195256937462955900969),(259,101167217844371),(260,122060220211335),(265,455616342612931225477283119236),(267,70124818818631641123307656),(269,484613600473864605426766289019245269803030),(270,140204444541150),(271,2941239),(272,93696104699460626340372505),(278,13245293703768039637030),(279,16711606441),(280,217896187293743957622208512008),(282,107598678058756990325727277),(283,201764276387884),(284,139101979844796),(285,126034501461787381667758092),(286,71335183677961894102442152),(288,136904834859108),(289,9335092958719802507432),(295,1148557006153965749),(296,16711606453),(297,122609975935006),(298,1121497474433089689),(302,9335043399330276221076),(305,70124818809619494066225312),(313,2040039),(314,89464348029149190027550728),(317,1130504673687797908),(318,130307430514898),(320,106115355779217),(322,16912228417),(323,631425893670441575936614187166),(325,9076667382909313130665),(327,15680200859556904206344),(334,1022574140041488761575365337126),(335,1396163716931960851),(343,631425892858739786950204702873),(344,1387141674136010772),(348,139103590645948),(349,84628054238688839737745430),(351,846777897163571333),(359,9335079424828760301736),(360,139104999022653),(361,1396149973036613654),(362,869296445055221784),(363,9408965514402811355295),(365,819741999438700567),(368,855785096552431766),(371,8523359633541422194838),(372,1148555360443285679),(373,17114833101),(381,1040432130579177619),(382,124825059259460919339827222),(397,11437512783995016241190),(398,11437553330685045162015),(399,38386641791579700427276319),(400,8117378109642684268596),(401,7895918079571503816727),(405,1013431976714305552),(412,138548934615101),(416,130307430326404),(417,140202431144134),(419,106115557081245),(421,139103321710745),(422,9335043399330678702237),(426,77077581316609641717039261),(429,139102986346669),(430,126455112474729),(431,1148557005885464733),(437,1144014365272825887),(438,2393557092557860796753240773599257),(440,2454463747024210344919575436795929),(441,93696437024583479422476329),(443,11437274089914821238809),(444,75264709141079201391853767),(445,1139547610426122397),(446,217903743338447538825424248857),(448,106115691282591),(450,106115691372716),(456,140200551833772),(458,140204444541154),(460,140202632143007),(464,139094731202647),(474,131407277514886),(481,9335178524913900683425),(483,125908712800453),(487,31133160660864922755940356),(489,139103322013844),(490,3763487110841554223108),(492,139105000005852),(497,1139516820946346144),(498,8523224525002509566087),(499,140203236270257),(500,9408979023550479843512),(506,126458804101254),(507,9076834030390988685446),(508,1148524020201070752),(509,1049447026616762533),(510,257522057164172478927826354196),(511,828750302635262087),(512,8412539555860442194052),(513,130567973429475023482552332),(514,125358352932996),(515,9335065917326264352792),(516,1013416031312748701),(520,8486529193585601749044),(521,1067447680156934276),(523,140204444524728),(524,135254360244374),(525,9408979023550479794357),(526,19608202266203652446761311823068373017),(528,140204712665245),(529,8744806135767129096376),(533,1108003719927685270),(539,1148557009912316094),(540,881448370804924729784841445381),(541,136354877857879),(553,8412426936178380103767),(556,1035953269896061033),(558,122060220588179),(566,8437739917780722073242583626604582),(567,12617996333166656798742),(569,9335065917328748642463),(570,232759326963731751916120752148),(573,122060220711062),(576,93091568025196665124397081),(578,16711360564),(582,139104060448956),(583,9335065917328413089937),(584,1139516820744904864),(585,9408978994413086113961),(586,135802840621203),(590,9408852908469007302810),(591,1022589251134600587425505271839),(592,84628386437726844896854036),(594,140202632265903),(597,15200662117170553880664),(599,136345415245849),(609,139101979811997),(612,2454463750953957205016554089676868),(615,12483698857),(616,1144031963700273247),(618,1824010081726464031),(620,140204511650014),(634,9408979025202767323295),(637,140202162249881),(638,1148557006153965756),(639,1148548761964372158),(640,140202833731774),(641,314465182982266342237043859487),(642,7121271962204766388372),(654,16912425057),(656,32644797613767974375989252),(657,5172640916112369527066154950361244),(658,1040449725517054102),(659,139104932864184),(661,1148541615004565708),(662,1139536614571671721),(663,1148557009107099831),(667,336237198447620928332097829945285338906676),(668,1148545463832150192),(669,631421359682109179315149471888),(670,1139531664151920812),(672,1139540462862344349),(673,8265145769249180598430),(675,140204712960188),(676,1071984270166769830),(677,123709823754400),(678,9334921801040758481065),(684,16980353230),(695,140201625632927),(703,1148557008569901229),(728,10367606130769331109908),(729,35365138975855109248172054),(731,9335065917328345866399),(732,1148557009710604447),(733,2924853),(734,1148554808607236246),(736,2474746160557239841457292339200020),(738,107598678076773038438522948),(739,93696437024583479422345241),(741,14094540948),(742,140204713099489),(744,9335174033409303806120),(750,1008928926440464542),(778,11437445230550093045801),(788,126035128804232467466305562),(789,9371972902526926135401),(805,76472712488368409822077089),(811,140203706269886),(812,8486322015906839584791),(824,213856219611140),(825,1121522765952377038),(826,216055242866692),(827,218254266122244),(829,869295893689606294),(830,123709823778911),(831,9335079445721226248324),(832,869283245211238424),(833,3514711),(834,36572293687334791498874900),(835,3514653),(836,3547445),(838,139104127328388),(839,11363757332347545362452),(841,139102315061401),(842,77078356129400333486489760),(843,140202632405182),(844,26296534901074886576562205),(845,3318031),(846,1139516820879220900),(847,139103321948308),(848,138003609215111),(850,1013431976714576025),(851,11363739317949035880468),(852,9408852908468268695711),(853,13872496536165005320245),(856,140201759989950),(857,1148541614803345562),(858,3514649),(859,3547417),(860,9076798001593969688708),(861,3416349),(862,139104060408019),(863,1013431975909269657),(864,1108007568822427783),(867,3514655),(868,1062977069301235887),(869,9408708772937214402710),(870,123709689569486),(871,1148557009912447198),(872,1117020816129425449),(873,9335043399330544484511),(874,8486529194685113376822),(877,3481897),(878,3547433),(879,74357424408490929508958342),(880,17046675553),(881,217707194990636),(882,216060075294796),(883,222105241501740),(884,2048738790276218430029222100934687),(885,828761849185247365),(887,120960708944025),(888,9408708772936409096342),(889,16711606425),(890,139103322128580),(891,140204713017569),(893,2531609),(896,2140029502323630850052),(897,828761849185206425),(899,3449143),(902,3547447),(903,122060220588185),(904,16980385952),(905,136905707937945),(907,140204712976577),(908,574474001590633498625774551209),(909,8523251548799699968166),(910,8523265057949247438998),(913,3547457),(914,1950162546057314324),(916,1013430876397756575),(917,299612623073582792313586130969),(918,8301904129062719357064),(920,6937351642940008283642415571984406),(921,124825059259460919809728537),(922,1139548159443722414),(923,8412679160296561352741),(924,684630166153011332),(925,950360688592978068),(928,6937210550115180895720094751178773),(929,2072795),(932,140204712976574),(933,3383639),(934,126451958227045),(935,1032518465439133596883513319444),(936,125358017388679),(937,140204712927380),(938,136903627546777),(939,107598382910851808959569961),(940,136905707946153),(941,1130538761300140182),(942,8301904132363334844569),(943,8458527442281703817503829112725540),(944,136905707921561),(945,77078319204407881946759340),(946,84628054130599149541924872),(948,846844682201284956692020650015),(949,76473782331960244600963231),(950,1148557008569901247),(951,3416421),(952,3481957),(953,2924825),(955,11363649245956488470569),(956,9408979012007419617439),(957,21103725755664602793293956060455157782),(958,3481959),(959,126039260973990218192724004),(960,136905774579814),(961,140204712886445),(962,1013430876330533017),(963,123709957873809),(964,136905708019865),(965,7121271975400382447766),(966,8377402724799867251619418779992086),(968,1139538264174731440),(969,84628054391823321830498329),(970,138553766912117),(972,11363649245956354228265),(973,123709958095055),(974,7121289988698641997972),(975,140202833838287),(976,100066161860671),(977,125356406153333),(980,1148557006153883817),(981,139103322169492),(982,1148524020469325969),(986,9408708773486836179104),(987,9334921797192467603601),(988,1139516820879122592),(989,140204444156073),(993,4464598511229095051300),(1007,140202699489439),(1016,106115154485408),(1023,13134545706772720951337),(1028,1823973793681547270),(1030,17046675577),(1053,126459139006569),(1065,83572547723273),(1070,933442456991607486040481513494),(1073,767599900499239686596781842456),(1086,136353804632183),(1087,11363649242107862130708),(1103,140200686117036),(1105,1148536116574019782),(1106,3383607),(1107,9408979023550479843517),(1108,126456051982423),(1109,140203706269907),(1110,105015844151468),(1111,2393557092557860895820887300947988),(1112,12617996333166656643094),(1113,8744747577974843482260),(1114,139104060407956),(1115,11437512784544503603222),(1116,11437373172956055117855),(1117,140204713017564),(1118,1108013061883494424),(1119,1067452076055625780),(1120,139104798736604),(1121,833265441161150488),(1122,864795044384989340),(1123,140204712886460),(1124,120960373399705),(1125,9150310206077084893214),(1126,16711614590),(1127,140204712960220),(1128,846777347407683748),(1129,1148557007965921461),(1130,2548021),(1131,11437373172956055117849),(1132,140204713017532),(1133,93997782959210404992327709),(1134,1112492474403037332),(1135,89767428043307229095829545),(1136,11437260579115939127321),(1137,869298094524981415),(1138,7932928714643804045462),(1139,139104060145843),(1141,16711868600),(1142,16711614550),(1143,12349014102),(1144,93695551328666361425813529),(1145,103366442524819),(1146,299616552193145460409961259033),(1147,8412526037911579992116),(1148,1139548159443738805),(1149,9408708773486836048025),(1150,14765711508),(1151,120960373129285),(1152,84628054139606348930883592),(1153,139102986404014),(1154,1148555360645005502),(1155,139654620700759),(1156,1148557009710989502),(1157,8458391268881293148950555974344745),(1158,105015844151461),(1159,3416373),(1160,2454389457624683023001919437324308),(1161,86867257270295),(1162,140204444147893),(1163,7010591510958125162646),(1164,17114800360),(1166,3383655),(1167,1139534415682732237),(1169,17114800312),(1171,1121498015665127448),(1172,1148557009711120606),(1174,106115557138606),(1176,11363716799950899028004),(1177,11437512784544503603238),(1179,1013430876397641873),(1180,869295895434494109),(1181,8781695134059420057773),(1183,140204578291884),(1184,7121271971552024567961),(1185,76473745681688467896443048),(1186,8412562077158187901096),(1187,1148555359906750654),(1188,11363757363134139375652),(1189,828761849185280148),(1190,139103322169540),(1191,9335097462319832473769),(1192,139103322169477),(1193,864776896871931929),(1194,143617668984422448746939432964),(1195,11437373174605322436639),(1196,1148557009711120574),(1197,139103053660364),(1198,1071986468787191953),(1199,9371909852130196578344),(1200,16711999672),(1201,93696104744499372399837215),(1202,135254830145686),(1203,1139547610023469239),(1204,76472970796820940098805928),(1205,14430011540),(1206,93091014645392451370721300),(1207,130857454641328),(1208,7121298997548305088657),(1209,9335174023510947725493),(1210,9334903781686459678748),(1211,963857191877664901),(1212,9076811512392852299974),(1213,1108009218089869510),(1214,74356059178275094828253334),(1215,79167588868105),(1216,140204511649982),(1217,1148555358832697527),(1218,869298094524858527),(1219,123709957988512),(1220,1013428127618302111),(1221,123709488226464),(1222,7121262956101197283358),(1223,869298094525046944),(1224,107598678076772488547999780),(1225,126451958226985),(1226,139105000005820),(1227,20106967047813607907317098882370052116),(1228,16846364904),(1229,118210654806169),(1230,9408965512751396298927),(1231,8707800057628622971040),(1232,106115557138609),(1233,107603142224867673034735652),(1234,1013431976714690720),(1235,11400551742402673942569),(1236,4705974643180616368518633853419657),(1237,1148557009710866622),(1238,84628054391824421409202196),(1239,123709823385745),(1240,1013432526336262303),(1241,139103322128532),(1242,139101174472878),(1243,1135011022027219100),(1244,115458654150789),(1245,1112490273768939653),(1246,1148553159809417388),(1247,869295895300382880),(1248,1013430876330262687),(1249,7896021713497137275014),(1250,16712007895),(1251,139104127500494),(1252,139105067180238),(1253,1062963875161702575),(1254,140204712624237),(1255,1148540514352070815),(1256,1148540514956067020),(1257,139104060186781),(1258,16711614633),(1259,108313439338637),(1260,84628054247696588882518024),(1261,4990042273254063605149242020479144),(1262,7084410015749225414812),(1265,1148557006153908407),(1266,886400735277397602011667947561),(1267,1265544484197007380),(1268,1139542112867983549),(1270,9408708775685859311775),(1271,15638257784),(1272,1148557005482746028),(1273,93091568025196665124528169),(1274,8621046651157975999391358970568708),(1275,16711688375),(1277,869298093987987519),(1278,1139516820879048857),(1281,1148557007093506231),(1294,2361444477154332344336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728308,get4 s2728308 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728308 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14542b483c10991 0x22ec22f87a30822 0x7542e988cf0642 0x8a444f8593114e) (w 0xd5c1a4883d02b2 0xc8638b863706a6 0x2dc264c1290f49 0x2944eb84628a7f)) (q (w 0x6a4108805f011a 0x124c3ed83bb0b5a 0x14fc40d82af0522 0x164435886570862) (w 0x10441f880e102e2 0x20143f688bf0f46 0x1c5c17584210c6e 0xa1c2e9862d132a))) (q (q (w 0x12c446c8579113e 0x13e42fa8321118e 0x29402f421188d2 0x6ac40182c902ee) (w 0x17d42f387c30e56 0x1f6c43582cd05b6 0x1ea403584590606 0x227c14385d50422)) (q (w 0x12c431689950e2e 0x23642bc8569118e 0x11a427c85f50642 0x37c21c83d48423) (w 0x1f8c04c811308de 0xc0c35b876f0e96 0x1ac3d887a70f4a 0x20a422c8287016e)))) (q (q (q (w 0x93c0b885e7082a 0x196444583f10f52 0x84441e88130ff6 0x265438b82eb0842) (w 0x15a446384b10c5a 0x13e42fa832111b2 0x4a108c2cd08d2 0x200c32b80b70b06)) (q (w 0x204c40887a9049e 0x84426384cd100a 0x17d419089950e2e 0x4e316846909f2) (w 0x179c16a82db00bd 0x1ea403580a502e2 0x201c3f786d5109a 0x17d430888310a6e))) (q (q (w 0x15a431689950e2e 0x227c143406b91b2 0x12c42bc801300d6 0x11a419088c711b2) (w 0xe8421085f509f2 0xeda009c66100a6 0x21ca035c2910602 0x1cc2009c6610026)) (q (w 0x1ec43d2870d0e96 0x215a05bc5f50c3a 0x1872009c66d0026 0x60a108c5b310ba) (w 0x6f4161424f81ba 0xe042ed82af8602 0xa44180806b0ed6 0x2ac43942d586a6))))) (q (q (q (q (w 0x15ba055c0130cc2 0x12c40aa83f10726 0xbac3ef815d0732 0x2ac41980db0c5a) (w 0x4e029866d0026 0xb4038869b00dd 0x56c237812b083e 0x1b1c341827902ae)) (q (w 0x255c38f870b0746 0xda407081d70252 0x22943a58768805b 0x162c19b823680a7) (w 0x56c095825b005a 0x1df436380cf02ae 0x75c4ab87090e16 0x21ba016c36901c2))) (q (q (w 0x161404140138026 0x193433a815b0b0e 0x12402786c70f7a 0x1c342e18451009a) (w 0x23c418f81470e16 0x1c606c837503ae 0xe72041c03900ed 0x229a055c223044a)) (q (w 0x26f2094c357113e 0x15e4258889f09ee 0x181409488d9118e 0x181409484fc82ab) (w 0x11a40aa89ab02bb 0x556009860509f2 0x204c40185211021 0x2c42388350122)))) (q (q (q (w 0x16ac23385690682 0x231412f84c1017e 0x159419683250736 0x22a430286210ac2) (w 0x131c1b382730de6 0x5c401640918d9e 0x215c405886b0fe6 0x1be43cc402d9042)) (q (w 0x9040298333017f 0x217c40987fb1052 0x15842b28297005a 0x19142608835108e) (w 0x1b3c26384270122 0xa1c1f884150b22 0x188413986f30e86 0x18b432484f908d2))) (q (q (w 0x1192016c2eb0c0a 0x1405d80918682 0x178c19382ab06c2 0x12c422b87831176) (w 0x258420b851907e2 0xbac302862d062a 0x1d2429182868177 0x5c42ac873482e3)) (q (w 0x11a405d835f118a 0x18b4302802d09f2 0x119400283408177 0x188204ec09d0556) (w 0x2ee30280bb0aca 0x18b405d85590c89 0x15e411f85aa8177 0x243c3cc886a82e3)))))) (q (q (q (q (q (w 0xa5c41086150e0a 0x90402980be844b 0x89442f88131052 0x211c2ae8565052e) (w 0xd9c1cd825f0b5a 0xd8426088cf06be 0x26ac196832502e2 0x164436784270c0a)) (q (w 0xccc3f741718176 0xc544914225908a 0x5541d08013005a 0x2ec30289ab0722) (w 0x5540b888d90af2 0x2462016c3a10026 0x4c01680bb8aca 0x27c3e9402d906a))) (q (q (w 0x27c3e841558fd6 0x27c3f141718fd2 0x3743e842378ff6 0x16fc2d8424181c2) (w 0x273a0d6c1ad0226 0x18b439a84370ade 0x96e30285b905d6 0x12c41f8859109e9)) (q (w 0xb400982eb04b6 0x1fe417e80be805b 0x55404f81d701ba 0x180c04f40bf852e) (w 0x96e17c8922813f 0x190212fc57d07e1 0x127c405427d84fa 0xa1e14b87990df2)))) (q (q (q (w 0x204c3fd80b31051 0x190a18fc5f10f02 0xa1c43543218846 0x11a4268831f1042) (w 0xc841968847050f 0x1c12193c5cf0622 0x17bc0d986430efe 0x2084435832d0c2a)) (q (w 0x211c2e7831f050e 0x1bcc139832706ce 0x1e242e986930c4e 0x16941df42878622) (w 0x1f40b143278c86 0x39c0048381136a 0xc9c1ab8349027a 0x62c4dd83cb092a))) (q (q (w 0x1a4c13e84bf050e 0x173c2e985d10e86 0x1f618887890c4e 0x1f84073c8db0639) (w 0x2fc0eb87e70f9e 0xd6411b815502e2 0x2fe23484d1065a 0x21fa09ec37506f9)) (q (w 0x1dd436e8689016a 0x154c0d985211322 0x2d60eb82970bde 0x15a418f882110d6) (w 0x2fc32286430982 0x58e30385f10b9e 0x25d411bc0af0359 0x1dcc15d4287865a))))) (q (q (q (q (w 0x13042b487ef1322 0x6cc14386450c86 0x207406c81770bde 0x201c3eb884d109e) (w 0x173c305860702c6 0x58e23484d1073e 0x73c1e689e90a91 0x3843a582fd08de)) (q (w 0xc7e05987f8850f 0xa1c37c87991122 0x5540b885350aba 0x13441968359017e) (w 0x2fe14b860308d2 0x200c3f5813d0fa5 0x39c3e7413d905e 0x39e0eb87e70fa2))) (q (q (w 0x1fa4038c17700e1 0x11a4268841d1002 0x39c3f041718c06 0x2cc3e740e782e2) (w 0x2ce30187e70fa2 0x2bc15d86fb10fd 0x37414b87f302e3 0xc7c40842879016)) (q (w 0x39c05982871122 0x1f82059c603027a 0x2d4448881100e2 0x1c6301846909a2) (w 0x26405480b107a9 0x105439986ad0226 0xfc4281837502ee 0x225c40987e30cb2)))) (q (q (q (w 0x15a4317882100e2 0xdec26185410c8a 0xb3405f80b30982 0x22c2038c46909a2) (w 0x36435681710e96 0x134440587f30f26 0x20843ed886b08d2 0xbe41c289da8133)) (q (w 0x19142bc85db108e 0x13041bd83590a82 0x1c60b180710132 0x2662b085d10c41) (w 0xca038c07d00e2 0x1ccc049825703b6 0x1ab448788a505fa 0x37406981130d5e))) (q (q (w 0x2bc0be833b065e 0x1fac41387d302aa 0x180c234882f12be 0x12c33b4033852e) (w 0x8cc1b786e3143a 0x7fc14f80e306e6 0x154c46d80b51266 0x180c0eb88df03fa)) (q (w 0x22f2025c1b3052e 0x12c3f1855d0c0e 0x186c3f387cf0fc2 0x3b443f404b873e) (w 0x1fcc049c0af02fa 0x1d2c0d887328167 0x1abc356890f114a 0x132c057817d0226))))))) (q (q (q (q (q (q (w 0x37405988910ff2 0xce14b80330096 0x13040c383590da5 0x1f5a019c0330097) (w 0x182c42340b393ee 0x1ad44bf8118817f 0xac417c86ff0f6e 0x5f4057832d108e)) (q (w 0xc842ed89da81a7 0x211c17c83870c46 0x1fcc0d9853501a6 0x2cc4358821017e) (w 0x258443640b38066 0xcc059884705f2 0x26403e80710096 0xb400983a1106a))) (q (q (w 0x2d416887988067 0x199442b404b852e 0xb6016887300e3 0x279c08c40338066) (w 0x275203ec333015e 0x174c13e4099861e 0x26401640b38b9e 0xf1a016c0130066)) (q (w 0xce1ec852d0c5e 0x2fe30287610fb5 0x1f9a069c30b04a9 0x106a05fc0d3017e) (w 0x1ba071c605060a 0x202409f81570256 0x1c2c02484a10d8e 0x14c1bb82310d5a)))) (q (q (q (w 0x75c04484cd06d2 0x31c4a988210fe6 0x2fc07180dd10ae 0x14e2b089188093) (w 0x124037c27310d9 0x12448a88468093 0x4c01683a110e6 0x18944b989428093)) (q (w 0x215c044c353060a 0xb400980490cca 0xb418489d48093 0x212a009c0130092) (w 0x220c09480b50c22 0x1c4441c88251102 0x22ec46385690762 0x64501884a805b))) (q (q (w 0x220444187f707e2 0x12dc2588839104a 0x1c5c210843b005a 0xb63e087bf05d6) (w 0x2062024c1dd0de9 0x64c3f3880111ea 0x1c440d1819d017f 0x210c444862b0f46)) (q (w 0x212a016c02d1136 0x220c3fb801913c6 0x1efc41c88251102 0x14ac32b40198f82) (w 0x26d444f859301c7 0x1bdc2bc879f05d6 0x10ec00c84b7118e 0x2fa00cc7170842))))) (q (q (q (q (w 0x12dc38881c90346 0x210c444862b0f46 0x6601680191136 0xfc42c8856f03a9) (w 0x1bdc25883a5075e 0x15c417588cf11b2 0x2fe1d88710805b 0x11a40168889091a)) (q (w 0x192c4cf402d8ae2 0xfc4114876d0d62 0x233c46c84b10692 0x39e2b882eb0afe) (w 0x1f9c076c1a30e21 0x564082881911ea 0x90c1ab834906ba 0x20042f484b7091a))) (q (q (w 0x39c44d88431112 0x642b889d3005a 0xe7c00986370cde 0x11941e087568033) (w 0x21a2016c5d90ad2 0x268c32040e78026 0x242c3cc85d90b92 0x4660d9876f096e)) (q (w 0xcb4246802d0c89 0x12dc3a780a50232 0x1764024402d8ede 0x2fc024c48d0c8a) (w 0x46607380bf896e 0x41440184d706d9 0xcb41ab834902b2 0x2072095c4890bf6)))) (q (q (q (w 0x56409e83b7070a 0x7e42bc86310326 0x1fac095848d0c8a 0x20ac3e981c90912) (w 0x4ae07684b70c92 0x1ec43d386890059 0x4fe2dd82b0827b 0x18740aac4890fb5)) (q (w 0x3b42fd8557027a 0x135c1b687f882c7 0x58c3f088110912 0x3b42fd8159020a) (w 0xd241ab8359065a 0x294070868482c7 0x12244d984070fae 0x155c0d9813d0c3a))) (q (q (w 0x12241be413d81da 0x1f843fc8811109a 0xedc1b38385027a 0x1764318819302b2) (w 0x123432281f90af2 0x17ec3d181c902c6 0x4ac43780ed096e 0x5ac3a0805e8257)) (q (w 0x1fb440284d701b2 0x122430e87a50e96 0x4f62fd80ed0faa 0x4f40c984731309) (w 0x20fc47b87a30392 0x46407384b70256 0x8c23240198032 0x5644e540238a62)))))) (q (q (q (q (q (w 0xf1c21e8349136a 0x175c2ec862f0046 0x12dc246864106ae 0x4c00c857110d2) (w 0x8e26e84d88033 0x21cc08cc4b70f3d 0x4ae2bb874307e2 0x4ac25b88bb10e5)) (q (w 0x4f633188568257 0x6607380190256 0xb62f7890f0059 0x21ca00cc01910dd) (w 0x4ae09e84b7119e 0x1a7417682bf0395 0x21ca0b1c3530542 0xdd405b417191a6))) (q (q (w 0x64c4e040b789ae 0x153c05b88030363 0x179c21e85950b5a 0x14f40ac848901ba) (w 0x230c41383f1103a 0x18c44b4839f06b6 0x2da0eac8f90c5e 0x1a044e040b781c2)) (q (w 0x5bc3ed41dd8fa2 0x53c1fd846483f3 0x4c20a7c8f90bb2 0x44c08a8169009e) (w 0x23fc099413181ba 0x4ce47c85d906a6 0x12dc31b80b70261 0x122430e87b10d6e)))) (q (q (q (w 0x90e24489968263 0x90c4c686d3100d 0x4cc05281310fde 0x122430e87a70ede) (w 0x31c2f3855703f2 0x15dc0ea88d3120e 0xd6c0b18353091a 0x5ac4574133896e)) (q (w 0x6c4408416b89ae 0x29409885b502d6 0x16542d6854f029e 0x56424480dd087a) (w 0x1f8442683f10a7a 0x5c40ea81330ff2 0x58c0b780c70026 0x18c4469890706b6))) (q (q (w 0x15dc25b88f90c5e 0x39c00c8353091a 0x3143a9413190de 0x86a099c82f0fa6) (w 0x1c8c38f8775114a 0x9e407083690746 0x18ac3e688190bce 0x15a43a988651122)) (q (w 0x6840c683c1065a 0xf4c34f88b502d2 0x17d425b80c50e22 0x1405e8090829f) (w 0xfc422b849d0272 0xbac37b87790232 0x53c18c87e7059e 0xb3425b80c70266))))) (q (q (q (q (w 0x4c40738019027a 0x9e01387028123 0x1d4c42a82f10802 0x31446483d30bc2) (w 0x27c429e4133896e 0x4cc3f387d7029f 0xf4a099c4b706b6 0xa841788401004e)) (q (w 0x198c3ec8845018a 0x39c00c80910266 0x1acc1f840278262 0x31c3bc81190272) (w 0x1d4c05e82eb096e 0x2460848319059e 0x24425b835b029d 0x39c013813d10e6))) (q (q (w 0x9e43781310032 0x9c15c83530255 0x21bc07384b70032 0x9e4da89028033) (w 0x253c26786c90451 0x158c2b885d70c62 0x164c1c680e28123 0x38e25b802705d6)) (q (w 0xd4c47c89c90919 0x38e07188728233 0x21cc095c38d09fd 0x12dc01380e30b2a) (w 0x157c0f2854881c7 0xaac1ee85e30c32 0x147c00280030a26 0x29423283c10796)))) (q (q (q (w 0x19142b4832d056a 0xfb431784570c82 0x16aa098c227096e 0x4c41f885770886) (w 0x2740e641318522 0x115c32085e30b3e 0xa204ec4b70c5e 0x2a4057836f03b6)) (q (w 0x6e40db87db11ae 0xcb415a82b3014a 0x2741f88577091a 0x163c13285190c32) (w 0x1c34344876f0262 0xa5c35587b10f4e 0x89c076829108d2 0x192425b8027049a))) (q (q (w 0x1a9a014c2cd0f46 0x1fe4196809d815e 0x64c1c5834d0da6 0x1ec43f088110d12) (w 0x20d405b86ab0052 0x1e8c25b802701da 0x84a014c0ed02aa 0x78448b89770e72)) (q (w 0xbd42db848f070a 0x211a098c2230522 0x12dc01381310052 0x9b2014c46901da) (w 0xf7401d8645074a 0x7942a487190c5e 0xa4441d83f10b1e 0x12dc234854f0446)))))))) (q (q (q (q (q (q (q (w 0xa4148854f0f22 0x39c07184b7004e 0x39c25b81190032 0x9b403f880a8053) (w 0x235c16c8367039e 0x7743d880dd0e1a 0x20d405b86ab052e 0x153c2fa80ed0026)) (q (w 0x1654148843d0b5a 0x4c442384b7004e 0x55407184690f46 0xee07684b7004e) (w 0x1f840ee85e7016d 0x11d42f3845280ff 0x17d403f80dd00be 0x83402183cd108e))) (q (q (w 0x2f406482c30012 0x176c0b48267014a 0x21c12e88e30206 0xb5447c849100d6) (w 0x55401d83530602 0x10f42ca85ad0a9e 0x11a401380e30052 0x6414884b70026)) (q (w 0x195a009c0e701da 0x4c437402989ba 0x1d0c4e388b48027 0xfc417588728077) (w 0xbac1f840438e86 0x10e09e804280ff 0x52c1f0875108c9 0x1cd413389dd0866)))) (q (q (q (w 0x174c3068657134a 0x1842c8878309ce 0xfac25b862d118e 0x1862348873087a) (w 0xf4c2f086eb0795 0x12dc46480c5060e 0x10cc04183e0810f 0x195c4d281a704ce)) (q (w 0xfbc1f584e70ef2 0xd6c29e8595087a 0x16542d6855f10e6 0x10f4234853d04fe) (w 0x184063808706b6 0x19fa030c3eb096e 0x182041c4b7004a 0x39c4378043027a))) (q (q (w 0xca009c0130032 0x12dc00983d90122 0xdc2009c01901ce 0x166c09540198912) (w 0x10e04d80ca8067 0x1860bd81b300f9 0x39c29380bf10ad 0x176437a407d8026)) (q (w 0x32424686450682 0x2d441a40878582 0x9e434c40919042 0x20f440987cb0ff6) (w 0x22d42b480911052 0x6340d08197023e 0x12dc16683150e22 0x246139839f0a4e))))) (q (q (q (q (w 0xdac13c87210745 0x201c3e2802d0ea6 0x65c08f881d044a 0x1bcc0b4818d0342) (w 0x26e1cf85270e22 0x1ffa05bc52f0ded 0x117c37e83c10ee2 0x249c04d87da81c7)) (q (w 0x4c07385270122 0xa6c0e9409180fa 0xacc13a81ff0532 0x1dd4046868910a6) (w 0x7c010832d0862 0x191428489910016 0x10f42b485a50682 0xec45a83d30bb2))) (q (q (w 0x12dc05986211366 0xb436c81b30bde 0x176439283c28017 0x20c28485110eea) (w 0x15a42bb85a31322 0x860d985ef096e 0xcb42ec80e30561 0x294010848d0c82)) (q (w 0x188441081b30016 0x21b408484b70166 0x1f4048883504e6 0x1ca2005c01301ce) (w 0x10c40464021887a 0x275c28481a7003e 0x15c01085a50682 0xec45a83d3087a)))) (q (q (q (w 0x12dc0434021896e 0xb41ad8020805b 0xe7c00580c701a6 0x12dc059862100fa) (w 0x21ac00980e70a4e 0x12dc05986210aca 0xf62005c01301ce 0x8625b85611332)) (q (w 0x2e00580e70026 0xf1c12f86bd0de9 0xf64059402d896e 0x2c2a786210b9e) (w 0x2e00980e7096e 0x27f2009c2f50129 0x4a4009403b8346 0x1ba2009c6110522))) (q (q (w 0x12a03ec369052e 0x91c00d404b934e 0x5f44d6401b811e 0xd4c2a6806a810f) (w 0x85c1bf871a80d7 0x24613c87c6811f 0x8a204ac15d07d1 0x18d403985451276)) (q (w 0xf9c4a385d70c66 0x23aa039c3890b1a 0x115423c409b85fe 0x39e0ce850a81c7) (w 0x2552081c205076d 0x17f42e3411983a2 0x15e41ab86468257 0x4e626e89828267)))))) (q (q (q (q (q (w 0x4f62fd80d902d5 0x9a0a7c5e911e9 0x4c625b806b0262 0x7141c281eb076d) (w 0x58e176869d06a6 0xbb40b184b712d1 0x25341a0848c82c7 0x185c07b897d06ae)) (q (w 0x9a0b5c2a9000a 0x7fc06681cf0f16 0x1d3c35786d90222 0x5be2ab80af02f2) (w 0x13c0e4887b0fea 0x21dc39b84b712ce 0x20dc3ee88230f92 0x123c0b1800b02d6))) (q (q (w 0x254406589b282d7 0x13c0b7417188aa 0x21dc43d87f50e6e 0x20dc3ee88230f92) (w 0x12dc4b381c902e2 0x58c005848f02d6 0x117435c40bf817e 0x11544a8802d09c2)) (q (w 0x2fc3a188670c2e 0x4c609880bf8016 0x13841d3823907e1 0xaa407b845d05ca) (w 0x1ac20487b902e2 0x1d0c0988617129a 0x2402035c0bf05ea 0xec03540bf809e)))) (q (q (q (w 0x1ae30789288077 0x3fa07bc42507e1 0x2c0a841318006 0x27619f809c82a3) (w 0x181c28b855b0a89 0xf1c25a845e82c7 0xcf44f9416b87e2 0x5c6153815882df)) (q (w 0x18820bdc1ef077a 0xfd423f417d8ac2 0x115430b80f50e1e 0x16441ef8482832f) (w 0x183c32a86570bb2 0x6de21283de8363 0x1bf20dcc4e30a1d 0x72614b86f913ea))) (q (q (w 0x26220e6c4e312c9 0x11e407f81b70326 0x12b428541cf88fa 0x195a0e9c4db03a3) (w 0xf7c0e7842d0712 0x11e20e7c4e30c1e 0x40c46841d58c12 0xc04150828b05c6)) (q (w 0xee448683be8207 0x75627181d483b7 0xfa0eec4e1007d 0xe341b141e589b6) (w 0x24da0f7c3250446 0x35c0c141f98892 0x81606282c48307 0x836335800b1139))))) (q (q (q (q (w 0x3da043c487010d 0x142c28784ad096a 0x85e25983f081ef 0x25e210dc6671139) (w 0xfc2111c61307ae 0x152a112c4b5095a 0x12cc2304239896a 0x1e041bc81628487)) (q (w 0xda445c41638a2e 0x15cc2b185ae848f 0x32e00180ca849b 0x1b3212ac0430369) (w 0x9e41004257887a 0x1a841da81d48403 0xd1c1dd41d58bb2 0x5c60b883b684bb))) (q (q (w 0x97e0ca87b51281 0x7ae14189b503d5 0x9d61a186c107bd 0x109413ec8ab1145) (w 0x13c403542838852 0x183c068406b8b22 0xa1e1ed852481a3 0x26e2145c29312b9)) (q (w 0x1c06542998186 0x1cd413489288197 0x22b2134c62d0caa 0x1fd211fc325047e) (w 0xf1214fc7dd015e 0x55443342a78022 0x219a155c4af10f6 0x2bc3b242b38016)))) (q (q (q (w 0x58e2ad81628577 0x11fa0e6c60f0399 0x14d40b142cf87be 0x836332820c82c7) (w 0xaba155c1090555 0x180c06f42af869e 0x6e60d181b881bf 0x79209cc6330271)) (q (w 0x13c414141e588b6 0x6630180188507 0x5ba039c61100e5 0x13c413e416f8bda) (w 0x93e243824e84fb 0x842015c2970055 0x73c1f042118c02 0x8e3198022839f))) (q (q (w 0xb46176838505c5 0x1d40a2817f0f8d 0x1d60b28167024e 0x5162f6833f0901) (w 0x3ae07580f30011 0xff20b2c4b90311 0x7fc0e48011001a 0xa5c0eb88df1262)) (q (w 0xfa006c1b30a2a 0x24e2008c60f09c6 0x137c0e8403f85f2 0x3e607c86fe82cf) (w 0x43602781810219 0x243c43f80b10055 0x1c243be86db0e0a 0x19520c0c2d902ff))))))) (q (q (q (q (q (q (w 0x23220c4c63309de 0x1cea0e8c457095a 0xb560628299003a 0x23a171c2a111c9) (w 0x92c209408f83d2 0xee44d083bc8497 0x7ac4a2815885cb 0x261a0f5c29106a6)) (q (w 0xc0c1fc42f189ce 0x13743524307906a 0x20d218cc4ad0617 0x17411d431f925a) (w 0x15b411a81af04ee 0xd4c41a405d8ede 0x8d60058870835f 0x7760f281dd07e1))) (q (q (w 0x1fca11dc3290451 0xd9c0ca893311b6 0x3419683b7077e 0x18040fe85ef04de) (w 0x20d20cac82103ae 0x21b40ca80d381a6 0x21ac2b2854f12c2 0x233418886270ac2)) (q (w 0x65618886f3108e 0xb1a13bc65d10e1 0x7fc08881ab014a 0xa2c3e3885302e6) (w 0x21a42c182390b02 0x19743bd86db0d6a 0x21c428a87090e16 0x22443588f103ae)))) (q (q (q (w 0x15942b084d71042 0x189c47785d50a9e 0x21cc40580d70c4a 0x186c3ed884710da) (w 0xe041b383f912c2 0x6ae18289bf05ca 0x7ae1a981eb077d 0x65441a82510355)) (q (w 0x13e0278a1c8357 0x574094869512b1 0x6060eb818082bb 0x13a0aec60502b9) (w 0x7fc11983730636 0x7f446f817f001a 0x17e40d98553016a 0x60a006c1d7052e))) (q (q (w 0x5fc30a404f83ea 0x13cc16b41f5852e 0x5ec1c486e083fb 0xf8c4b089b710e2) (w 0x182c01f898f045e 0x93a01fc2ad05f2 0x132c06e82fd0d5a 0x8be4e2886682f7)) (q (w 0x58a119c5a10479 0x18cc1f841638b1a 0x15d444f89050d62 0x4bc2d485ad12de) (w 0x8ba097c5610c0a 0x51437f86b5010e 0xa5c1a387f3015e 0x51437d82ba810f))))) (q (q (q (q (w 0x4dc027880a847b 0x24fc2ef823d0fe6 0x56411987c710a6 0xab41dd8293051a) (w 0x13e2c98821052e 0x19422382170299 0x44c42987f3014a 0x243c35a8231028a)) (q (w 0x1c2c0bb80d70b5e 0x185440585750e0a 0xd9c1d4838f113e 0x164c2c88087009e) (w 0x21b430081d7025e 0x21ac20b856102c6 0x208401f8847052e 0x27ec0fa404f90e6))) (q (q (w 0x16342c9886d068e 0x1a4263815a810f 0x5dc06b808b043a 0x7d4405806510da) (w 0xa4c1b3838f113e 0x1e640e4886c80cb 0xeec2eb832d072a 0x1140268065120a)) (q (w 0x1161498087052e 0x21b437e81d7051d 0xd541ca87990a9e 0x24141dd85d7065a) (w 0x1960d9851b052e 0xe3c405817713b1 0xa4c043804500ca 0x219c12980d4808b)))) (q (q (q (w 0x21cc0c1824f1016 0xd9c470880a80cb 0x2c408c83bb0f5a 0x5bc4a4832d0152) (w 0x243c383879910fe 0xa4c02286c30d8a 0x17b414b80650f8e 0x1160d988730c0a)) (q (w 0x27b421385431165 0x14e410e85a9138a 0x27bc2c683e70ec6 0xcb4052802f10da) (w 0x1e6443f816f1292 0x1abc356890f123a 0xa5c27c861b008a 0x146c43985ed0c6e))) (q (q (w 0x8740d8402f8366 0x202c129838f00ea 0x37406b868710ce 0x51404986ff019a) (w 0x1fcc057833f094e 0x1974439804f005e 0xfc42382971042 0x1b82017c1ab032a)) (q (w 0xbe017830f0f76 0x219c3f984cb013d 0xefc304832d06b2 0x21cc18782910eb2) (w 0x2c117404582ba 0x1960178871009f 0x21b443585ef0019 0x194034c55d0ac2)))))) (q (q (q (q (q (w 0x57443980451042 0xfc423802f10e2 0x19ca017c1ab073e 0x21cc12980cd0b7a) (w 0x5fc034822105b2 0x21ac14b860103ae 0x1584423886d1042 0x27144fb82730aca)) (q (w 0xfe0d5839f10ce 0x6543ed802f090e 0x3743018180805f 0xfc436886b1042) (w 0x9cc302817d0176 0x6ac14b87db10e6 0x96c4234045832a 0x202a022c04510e6))) (q (q (w 0x29408884df02e6 0x11843e3885302d6 0x12e407381f900ae 0x243c35a81450fe6) (w 0x34382870b10d6 0x21c40eb85ed05b2 0x9cc00585d310da 0x17f414b80dd0c42)) (q (w 0x21a404c882100d2 0x65401787db008a 0x1f6c01f839f0356 0x27dc423400d832a) (w 0x1a4423400d801a 0x20841cf89f7119a 0x1d6a017c6270132 0x37443381fd04a6)))) (q (q (q (w 0x88416c880b019a 0x21cc0eb860102fe 0x1584034886d10d6 0x20841cf861f0aba) (w 0xbe442382970132 0xb6406e822e807f 0xa5c0eb860102fe 0x264410806f10d6)) (q (w 0x51406b80f8808b 0x1fcc4058853015e 0x5a40ce8193034a 0x24644394065852e) (w 0x51437c88a50256 0x93c1174075852e 0x75c3008220810f 0x4ac439816310da))) (q (q (w 0x1f1c04386ad114a 0xa5c03a87f30332 0x8f4243822e80eb 0x63c3f987c710a6) (w 0x21a403a880b030e 0xa5c01f804500ca 0x208401782f9108e 0xbe0ca800d0132)) (q (w 0x1a401f809510e5 0x2c4338609009e 0x21c404c8821073e 0x23ac159403f805e) (w 0x21c401f884705f2 0xbe0ca87db005e 0x1e40c9817b10d1 0x694429403f9016))))) (q (q (q (q (w 0xfc32e814710d2 0x54088403f82d2 0x1ad4363816d03fe 0x1c24385805d0db6) (w 0x135c1ba831d08da 0x1fcc40587c710a6 0x21a40ce8193034a 0x14542f5803f090e)) (q (w 0x22443581d710e2 0x15942b080dd1042 0x94431388470a9e 0x258443681690fb6) (w 0x20d418288cd060a 0x360ca800d005e 0x20d4006830511d9 0x18040c0400d805e))) (q (q (w 0x12e42854015852e 0x18c4b5402f833a 0x1160b889da807f 0x13e2fa85f310f1) (w 0x502032c7f11069 0x1f6c410835d10a6 0x40c308880c80d3 0x20d415082af070a)) (q (w 0xa44126883b029e 0x5543f980d900d2 0x68c0ce81a50fb6 0xec43885e502d2) (w 0x219c11c84430bea 0x1cc43940699016 0x214c0a0865b0a9e 0xec43885e51042)))) (q (q (q (w 0x7a44d440738fb6 0xa442af82e7011e 0x55406c807305ea 0x5a40d181a50fb6) (w 0x17d440580690472 0x13ac406406990ce 0x21c403481930a1a 0x1a625a84430076)) (q (w 0xfc2039c3891019 0x1cc40681390a02 0x1a6034803b10e2 0x1ce11c81d307e1) (w 0x4e440640759316 0x1e601d887107e2 0x117407181cf1019 0x77403c84e10446))) (q (q (w 0x115430b803b10e2 0x203203cc0750346 0x110c25a850909c6 0xec438806900f2) (w 0x21a41f1851c80d3 0x21c203cc2f700d2 0x176c1d3865d0286 0x1c740f683e505c2)) (q (w 0x21e17b80f10012 0x115407a82990245 0x21c13b80c30566 0x1d2428e408785ee) (w 0x21e04388730712 0x2e443982b304ed 0x3a417d805b0d96 0x21c00280070552))))))))) (q (q (q (q (q (q (q (q (w 0x1a44348079033e 0x104378400785ee 0x184422a80f5032e 0x104159851c8083) (w 0x1c434866110e6 0xe2407d400780d2 0x1e633088688083 0x20d40d989cd0f85)) (q (w 0x20844ca82ed10d6 0x4c316886d008a 0x21cc30887490252 0x21a4020848b00f2) (w 0x21a4003851d0fb6 0x2a40dd400780d2 0xf5c13e4013856a 0x111428840418b2e))) (q (q (w 0x6cc487875e808b 0x6000883480f3 0xb22043c2490b01 0x13fa044c2a5017a) (w 0xfc41a408b8b2e 0x23e22b8242807f 0x112049c0dd0645 0x3442b40458336)) (q (w 0x44c37d868e812b 0x19540ea86568133 0x20d204fc4e30c0a 0x10f41f840a98612) (w 0x2ee32f88708173 0x26ba05ec60912f5 0x12f402240c38336 0x3361a88834808b)))) (q (q (q (w 0x25a06ac3051069 0x141204bc5d90c66 0xafc41a40d781de 0x1444273822481b3) (w 0x137428540e78a1e 0x39c21e822507e2 0x13843cd40e78472 0x3be221891e81d3)) (q (w 0x3c61f784ed04e9 0x20d207cc3970311 0xa0c0dc40fb8606 0x44e0de88348207) (w 0x20d208cc2c31069 0xb1441a4129858e 0x4be17988348257 0x20d209bc3451069))) (q (q (w 0x31441a4139869e 0x50e1658834818b 0x20d2060c0c11069 0x32441a41458582) (w 0x51e18088348193 0x20d20a6c1c11069 0xa8441a414f85de 0x576156836482b7)) (q (w 0x20d20b1c2bd1069 0x71441a416b8546 0x5be0e3883482db 0xc520b8c2ad062d) (w 0x232441a4177855a 0x5fe4df883482f7 0x20d20c0c99b1069 0x25c441a41839296))))) (q (q (q (q (w 0x63e4e18834830f 0x20d2018c0311069 0x106c41a419783be 0x18e03188348333) (w 0x20d20d5c8f91069 0x1d5441a40a38146 0x40608088348363 0x20d20dcc7031069)) (q (w 0xd6c41a41bb8dde 0xf601e8834837b 0x20d202ac0551069 0x81c41a40c7818e) (w 0x1ee03d88348383 0x20d20e2c2ad1189 0xab4109406780ce 0x72646e8834838f))) (q (q (w 0x20d2021c2ad0085 0x81441a41cf8f3a 0x756479883483a7 0x32a0eec2ad04a9) (w 0x74441a40cb855a 0x77e168883483a3 0x20d20f4c2e31069 0x1cec41a41ed84f6)) (q (w 0x7f616a883483eb 0x20d20f5c1eb1069 0x2cc31040898112 0x75c11680ce8167) (w 0x126409d41ff8c02 0x7bc1d9826c840b 0xc1a0f7c22706c6 0x1a344a64207833e)))) (q (q (q (w 0x152109c48d12a2 0x175409440558342 0x68633288588253 0x85e4ac823f0b51) (w 0x21fc3ff80170055 0x197444d4017852e 0x87632d88888057 0x221a015c02b1109)) (q (w 0x198410d421d843a 0x24c424421b843a 0x115c1f8409385b6 0x75c0728110843b) (w 0x7941ef40e581ba 0x9cc1f78609017a 0x160028130817b 0xaac48881ad10f5))) (q (q (w 0x5a419683b10a4e 0x4c60c982cd0126 0x15c26384e10572 0x10c23d41ad896e) (w 0x12dc0d6879a83cb 0x10f433e41ad814a 0x176422a86450262 0xfac05281ad0106)) (q (w 0x232a098c4b700ae 0x226c43d87fd027a 0xa7a09ec1691222 0x149c155813d0016) (w 0xcb41d383b11356 0x113422a86450126 0x4c423085d30bb2 0xb3402b819d0326)))))) (q (q (q (q (q (w 0x12dc3c2839f09f2 0x118421281e480af 0x254422a802f0a12 0x15c00587dd09c2) (w 0x208202bc4b70f0a 0x344374093861a 0x16ac4f485668263 0x110c28883b30f22)) (q (w 0x4f625d85770c8e 0x1642d58265038d 0x4f420283410452 0xec41d980cb0106) (w 0xb40fc834906b2 0x84c03989b30e86 0x219c4a6895108aa 0x12dc005813301da))) (q (q (w 0xb602b81310c36 0xb40d782130565 0x12625b8048805b 0x6d414c872d10d1) (w 0x219c22a80c501f6 0x4dc10280a280af 0x6ec0318009019a 0x31407d80d70302)) (q (w 0x7240d784c480b3 0xe41048419092e 0xffc091867b0346 0x102c06280fb01e6) (w 0x15a031c1bb0302 0x60403180590792 0x864410405790ce 0x35e0f6865280e7)))) (q (q (q (w 0xc2076c66700ad 0xfa018c0f50712 0xfe07d80c500c6 0x3b4079c871035e) (w 0x197407940ed90ce 0x3b444d886700ae 0x166031805881db 0x3b2031c21f05b9)) (q (w 0x342076c8670362 0x7d416740d18272 0x3040018123003a 0x3ce08d8306803b) (w 0x7ba07ac1ed05d1 0x7c428c85e30c9e 0x3d40a6816f02c6 0x3cc092819f0102))) (q (q (w 0xc060801d08ee 0x34427984f100b2 0xc7c018860f01f6 0x4e444f80cd035e) (w 0x13e404b8946803b 0x6bc0668139113e 0x30418f801d0b32 0xa1c2ec89468063)) (q (w 0x28c01880eb0012 0x33427984ed0276 0x166409c889f026e 0x166432b831f003a) (w 0x4e444f831f003a 0xfc43380ed00ae 0x226c0a8801d90ce 0x2c438880d110a))))) (q (q (q (q (w 0x62c1834031803a 0x176c09540318062 0x15e07d81d2807f 0x227c114899d076d) (w 0x20607d892280b3 0x224c0eb8063019d 0x5ea031c5830b1a 0x19442d584270a86)) (q (w 0xd9c446882100c6 0xedc0b682450226 0x21440ac80e100b2 0x11a4018881510fa) (w 0x3ec01f81c9003a 0x178414a81cf00ce 0xc602b815b02d6 0x16ac2ee84270895))) (q (q (w 0x20401840638ca2 0x212c0ff88828063 0x25e33388808103 0x3ec0e481990a39) (w 0x160c2c680810062 0x5641db8367052a 0x5b40898821012e 0x21c401f816b00b2)) (q (w 0x56c07d81c90332 0x73c033803100ae 0x62c02c824500c6 0x11a4183820702b2) (w 0x3ec01f81c9003a 0x15c0b581cf00ce 0x197432d88848063 0x7411a803110e6)))) (q (q (q (w 0x5ac0954031801a 0x73c01881a303b6 0x10fc00d403181f6 0x72c23185cb078e) (w 0x99c02a81d10372 0x28418f8281030e 0x742348107031e 0xc409b8139019a)) (q (w 0x68c07d812107fe 0xa4c0b083bc8037 0x3ec090801b0f0e 0xffc02d401b8346) (w 0x68c07d872d03fa 0x704083401b8036 0x11a4105810500ab 0x98c18f40578272))) (q (q (w 0x11a407d805480b3 0x83c1de8381003a 0x494090805700b2 0x4e407d801d07fe) (w 0x6e018801b0346 0x81c2c9896f0a75 0xc409c831f113e 0xc409b81590036)) (q (w 0x13dc24d817a80ab 0x35a02bc6b10a86 0x16ac2c085290252 0x164c25285dd00ae) (w 0x74234831f113e 0x6c01881af0272 0x56407d88fb00aa 0x84200ec031026e))))))) (q (q (q (q (q (q (w 0x6bc10d405583ae 0xac018801b003a 0x6c01881af10e2 0xf4069401b803a) (w 0x6e006801a803b 0x1e00e886f000e 0x6c00381a300c9 0x15d42d54007818a)) (q (w 0x7640688708037 0x2aa015c12f1245 0x12b40d1830b02ce 0xf60c986a88063) (w 0x3e202bc66102a1 0x17dc45b40598c22 0x18e30780f080b7 0x77a032c38d05d1))) (q (q (w 0x17ac02e406782b6 0x60c11d803e80bb 0xc4c410403f8bb6 0x25e2b288208103) (w 0x2082050c2891041 0xa4441040a38226 0x3162b188208183 0x2082066c55f1041)) (q (w 0x9fc41040d1828e 0x146028882081a7 0x208206bc14d1041 0x78441040e1829e) (w 0x3b60f1882081d7 0x2082078c1bf1041 0x2a441040f383ce 0x3d610a88208153)))) (q (q (q (w 0x5da07cc1f302e1 0x25c31340fb83e6 0x3fa040c081020b 0xacc3ca40ff82be) (w 0x3c15b41078c3a 0xeda007c0b1022a 0x34c11440b181a2 0x3142d740d38142)) (q (w 0x44e22185730182 0x1dda08ac9130fb5 0x1814389411b91aa 0x1b6c3be80168243) (w 0x1c14384890f0ede 0x5606e8014802f 0xfda091c57b0b55 0xe420c412588aa))) (q (q (w 0x10ac0fb4035806a 0xc7c07580668073 0x274413440678272 0x183c03582eb0ab2) (w 0x1ae035807e81d7 0x1fe00580eb10cd 0x1ca075c0a3113d 0x3b401b82290146)) (q (w 0x21a403f851c806f 0x2c4075814280e7 0x1cc439407f81a2 0x211a039c8690cc2) (w 0x34a016c02d0076 0xee2d385ab0da2 0x69c00480350119 0x7141308101032e))))) (q (q (q (q (w 0x18c401d859d04d6 0x230432084e50296 0xbac0778239081e 0xf1c0418341080a) (w 0x115430d821301d2 0x25344a884b70f56 0x1cc00588670e86 0x1bdc3318872806b)) (q (w 0xd411183c70682 0x25344a8874308aa 0x215c039800b10ce 0x16ba016c073005a) (w 0xd606285750142 0x183c27180110dbd 0x20e01688708077 0x20e041866910ad))) (q (q (w 0x1ec019803f0ca1 0x38c01d8011085a 0xce271860f08aa 0x38c32b842d0075) (w 0xefa01fc4e308aa 0x1d7203dc0930346 0x6740e140a18126 0x16b400d86d0818b)) (q (w 0xca069c43d0b22 0xeb4002801b03ba 0x6dc2c881030756 0xbc07b889f071e) (w 0x38c01f80110076 0x138c3078455039a 0xfc2002c08300e6 0xc940ae803105e2)))) (q (q (q (w 0x97c03d80a10472 0x30400380930346 0xc60ce825c805f 0x1f6c438809d0fe6) (w 0x1a2404180c1005a 0xfc426e84a50f62 0x1fca019c0730a02 0x31443887db013a)) (q (w 0xfe041802d00e6 0x113c3ed800f079d 0x131c06f846f08e2 0x1ec434486b7007e) (w 0x55430e87a50e96 0x21b41f982970bd2 0x12d4221803d0482 0x13c30e88470066))) (q (q (w 0x17a4002886702aa 0x1cc0168083005e 0x5a40bc832a801f 0x1f6c06e80af0132) (w 0xc43f9833f02aa 0xfc425684dd094a 0x21c441d88470226 0x219c0608501001e)) (q (w 0xb4041802f000a 0x235c423400f80e6 0x18743d8870d10c6 0x144338155009e) (w 0xc604183670bd2 0x54c26a806d0dcd 0x18f40b9840302ae 0x202c3e383310c76)))))) (q (q (q (q (q (w 0x2142f487db0026 0x5cc08b8153008e 0x49c3ed880b0f8e 0x1ad436384ad093a) (w 0xfc410e83c1121e 0x14cc382870b0e1a 0x16c21a843d0892 0x44c07880350aea)) (q (w 0x20ec3a682970482 0xc42a7884710e2 0xd9c44f838f0456 0x20c0178155001e) (w 0x144338073005a 0x174c2ec8064801f 0xfc42d5840d08be 0x164c25284dd0a0e))) (q (q (w 0xef42808225063e 0x34403980c10162 0x3d2009c083001e 0x17c3ed4033806e) (w 0xcc2a7824102aa 0x2940648009108e 0x5fc03f808902d2 0xe0c1c781390146)) (q (w 0x21c42f28013113e 0x304017800f01a2 0x219c041802d00e6 0xfc2007c005009e) (w 0x4e0d182390632 0x4c3ed801910d9 0x211c03980830a02 0x66007800510ce)))) (q (q (q (w 0xc414680d30025 0x1cc30d8019113e 0x4e00789930106 0x1541f885830051) (w 0x21b406e80730a02 0x1c3ed81551326 0x131c26440198106 0x160c2f286570c3a)) (q (w 0xb402a88711016 0x110c01e886d01ba 0x211c3ed8019096a 0x3c4c98073009e) (w 0x20c009800702aa 0x12aa00cc00510ce 0xb4c43888a50bca 0x211c120886d03ae))) (q (q (w 0x55400c8367071e 0x3c4c98013000e 0xb40028867009e 0x25bc05c40058106) (w 0x8c06680c10a72 0x110c091400f8b1a 0x16ac206845e8027 0xfc40ac84b50886)) (q (w 0x260404585d90c6a 0x50200cc58d0046 0x1c34429886305b6 0xefc3d88169034a) (w 0x1afc0aa80f9020e 0x219c43e854f010e 0x10429c85ab0036 0xb41f8843d09ce))))) (q (q (q (q (w 0xe3c007858d0046 0x1400c889f051a 0x17a4041861b00e6 0x4641d5850e801f) (w 0x16ac26c82450bb6 0x3c21e84e70272 0x227c146801307e2 0x14011858d0032)) (q (w 0x1cc034808300e6 0xb400e40058106 0x59c4d84005800a 0x3cc07e81e8801f) (w 0x6241f8401381c2 0x8043e340198a02 0x182404b86208037 0x10c0658124803b))) (q (q (w 0x6cc09f87fe8047 0x23f401280228053 0x8e304827308aa 0x1eac03a814b0425) (w 0x22240298880804b 0x226432e8884805b 0xc62788696805f 0x16f2019c09510dd)) (q (w 0xc6475803105be 0x21cc01ac6650065 0x9425b8022806f 0xcc43788690176) (w 0x21a2011c873006e 0x1ac018803b050a 0x23ac031809701f6 0xe7c1398455138a)))) (q (q (q (w 0x8e43780330046 0x7ec012c19510ad 0x47408f80388063 0x182405e80750c4a) (w 0xc4434803788aa 0xe633588948063 0x205c447801712c5 0x211c335860103ae)) (q (w 0x1ac04b80250072 0x14c27d8121138a 0x5e139803100c6 0xda419a811b0c29) (w 0x220c016885b1096 0x1ac01b880f10e2 0x18c324819509f6 0x5c04d808104e6))) (q (q (w 0x5e43780230062 0x6142438333046d 0x13041af88c68047 0x134c0968628805b) (w 0x9601287da8063 0x21a201bc01710cd 0x1f7c48440398cca 0x21a201dc3670f42)) (q (w 0x5c159403d890e 0x9a42c8895a807f 0x10617586050d9e 0x10e00b82b310e1) (w 0x2464023c65f10e5 0x10c4378033012e 0xfe01f80ba8087 0x261c1f8404f8066)))))))) (q (q (q (q (q (q (w 0x3e11c8167001e 0x156438852710d1 0xe7c07d80350cbe 0x21bc08480430066) (w 0x16e037886e806b 0x17e439841710d5 0xdc02f8015108d 0x21bc00680fb006a)) (q (w 0x5602d81090086 0x21aa01ac44707e1 0x83401b405b82fa 0xbac142405f8066) (w 0xe5c02c856f07e2 0x16600a805f0066 0x8c3f9802d0509 0x1644058115099a))) (q (q (w 0xcc01b80150212 0x25fc030402380be 0x3c0b281910fe6 0x25b2016c0330086) (w 0x16605787930df6 0x1abc05f80c30f8d 0x1643f984b900f2 0xcd4016880b022a)) (q (w 0x21a431080b710e2 0x42402d855310e6 0x1bc0198043006e 0x21bc00a860b009e) (w 0x89428440238046 0x13ac2b780190886 0x170200cc60b072e 0x19c4228829b0c72)))) (q (q (q (w 0x15ac02682a70e4e 0x1ad40ec89910222 0x1bf437f86db0ee2 0x5d42ff80290562) (w 0x14542a981b30bde 0x1140484029866a 0x1e7c36c83f10406 0x1fcc25c808f00f2)) (q (w 0xa405280af021e 0x154c05b8871066a 0x45443586210366 0xcc02181091016) (w 0x21cc00c805300de 0xdc01e860b009e 0x5643780150046 0x17a00cc86f004a))) (q (q (w 0x8e43780971232 0x12a012c0150fb5 0x211c31682eb0076 0x1f6c43582ff050a) (w 0x14c466806f10ae 0x3402f86490c0a 0x8e011801510de 0x91a007c18d001d)) (q (w 0x1f4409402991aa 0x219c43782731116 0xfc3f3402d802e 0x3400a80810fb2) (w 0x2d4016403790de 0x174c2b4832d00b6 0x47c4d988b50d3e 0x841a580190e22))))) (q (q (q (q (w 0x21c402a8025096e 0x6601b886f10d2 0x8c00c80470065 0x24c4014880a8033) (w 0x17bc0d98335001e 0x25c42b87db10e2 0x181448c85cd00b6 0x8c43488670032)) (q (w 0x21bc0068017002a 0x1f6c3798846801f 0x144378015001e 0x562548148801f) (w 0x121200bc00f0361 0x144374019801e 0x85c21785588047 0x15842a388cf0082))) (q (q (w 0x215a012c6050ae2 0x189c06a80298072 0x8c00780210ac2 0x94439402190e2) (w 0x197c01188710042 0x113c25180308043 0x840298872804b 0x22943c640218046)) (q (w 0xc604a8022805b 0x3c08c40218042 0xde00781428067 0x32201cc00f0289) (w 0x3c0ad403b801e 0xfe00781ae807b 0x2020c00f032d 0x3c06c4001801e)))) (q (q (q (w 0x11600781aa8087 0x31a023c00f0379 0x3c0ea404b801e 0x13e00781ea809b) (w 0x1a029c00f0151 0x3c0684007801e 0x16600780d680ab 0x28a015c00f0055)) (q (w 0x3c058405b801e 0x4e007801280bf 0x21ba007c00f00cd 0x221200cc7db0032) (w 0x110401a4061800a 0x192406d4035811a 0x10c004406380c2 0x30402f4043809a))) (q (q (w 0x16401b405f807e 0x4c0078042806f 0x3e02a803d0c2e 0x134004803b006d) (w 0x15e447380328013 0x15402f838100b6 0x140174013807e 0x1da019c04b005f)) (q (w 0x156425f84b10882 0x18bc1258034806f 0x9c022864704ce 0x2ac0018051006e) (w 0x15401f800f0012 0x6a4009805f0182 0x1c3248013009e 0x18c017887b00aa)))))) (q (q (q (q (w 0x1f9400080050066 0x18c0038005110a 0x68400e80038042 0xc00e8874800f) (w 0x1e001800d000e 0xc00080170fb5 0x219c4348021000e 0x14c082400380ae)) (q (w 0x1c40068002800f 0xe014800d00c2 0x8a004c0050031 0xd40d34007800e) (w 0x275c2748431003e 0x15dc2d2821d0796 0x142445a846108ce 0x11c12b80390a22))) (q (q (w 0x12c3a180490166 0x360108527096e 0xc084839f0176 0xe01880090046) (w 0x9e4086400f90e6 0x2c0004013800e 0x2541428021000e 0x1443788690012)) (q (w 0x27c00880fe8003 0x246422a81cd00ea 0x6a005c0210082 0x52008c00712fe) (w 0x1e5c2e286e51012 0x16ac2c585690f1e 0x941d1826f04e2 0x11240cd87f30672)))) (q (q (q (w 0x4d41e885830022 0x1df438f89e5019e 0x229435d876f0db6 0x5d44ab87050e12) (w 0x75c2a9880b0f42 0x21ac2f588470c02 0xe01080070006 0xa7416982590e01)) (q (w 0xb405680a707a2 0x42c235805d114a 0x4c36c86d701ca 0x1f1c00887f304f2) (w 0x5a40c8816512fe 0x219c06e80e70006 0x75c30085eb0016 0x1bc43885150aa6))) (w 0xe7c002886f001a 0x3c43580090212 0x8400388470002 0x18062))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,182),(7,254),(17,248),(21,17114800311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728308 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (w 0x3c000802b0045 0x0 0x0 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h64 h100 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have good : Claims4 f s2728308 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3960,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1014 u28 28),(R u37 Z1913 37),(R u57 Z3014 57)⟩,⟨⟨(R Z348 u69 69),Z4133,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1216,(R Z2221 u108 108),Z3327⟩,⟨Z560,Z1431,(R u64 Z2449 64),Z3570⟩,⟨Z794,Z1582,(R Z2804 u117 117),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4022 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨(R u65 Z447 65),(R u121 Z1265 121),Z2333,Z3399⟩,⟨(R Z614 u108 108),(R u21 Z1462 21),Z2563,Z3615⟩,⟨Z821,(R u64 Z1615 64),(R u120 Z2889 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u120 Z2047 120),(R (R Z3205 u122 122) u128 128)⟩,⟨Z499,Z1326,(R u106 Z2374 106),Z3460⟩,⟨Z688,Z1522,Z2626,Z3670⟩,⟨Z923,Z1712,(R u57 Z2923 57),Z3892⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4076,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u64 Z3270 64)⟩,⟨Z531,Z1388,Z2413,Z3519⟩,⟨Z769,Z1547,(R u120 Z2684 120),Z3757⟩,⟨Z967,(R (R Z1815 u97 97) u100 100),(R u121 Z2944 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3966,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1019,(R u101 Z1934 101),(R u121 Z3028 121)⟩,⟨⟨Z375,Z4140,Z375,Z375⟩,(R u120 Z1221 120),Z2233,Z3339⟩,⟨Z565,Z1435,(R (R Z2482 u108 108) u128 128),Z3577⟩,⟨Z807,Z1586,(R (R Z2829 u53 53) u56 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨Z462,(R u121 Z1277 121),Z2349,Z3425⟩,⟨Z619,(R u85 Z1482 85),Z2580,Z3633⟩,⟨Z825,Z1637,(R (R u120 Z2907 120) u128 128),Z3860⟩⟩,⟨⟨⟨Z149,Z4055,Z149,Z149⟩,(R u85 Z1111 85),(R u120 Z2057 120),Z3211⟩,⟨(R u106 Z505 106),(R Z1339 u122 122),Z2386,Z3467⟩,⟨Z697,Z1530,Z2643,Z3691⟩,⟨(R Z930 u81 81),(R u106 Z1758 106),(R u57 Z2927 57),Z3908⟩⟩,⟨⟨⟨Z300,(R (R Z4105 u36 36) u100 100),Z300,Z300⟩,(R u85 Z1170 85),Z2170,(R u64 Z3277 64)⟩,⟨Z541,Z1392,Z2417,Z3525⟩,⟨Z777,Z1559,Z2753,Z3763⟩,⟨Z971,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2950 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1035,(R u101 Z1939 101),(R u121 Z3038 121)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u120 Z1226 120),(R u37 Z2290 37),Z3380⟩,⟨(R Z586 u28 28),Z1439,(R (R Z2487 u108 108) u128 128),Z3595⟩,⟨Z812,Z1592,(R u120 Z2840 120),Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1079 21),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨Z473,(R Z1309 u28 28),(R u106 Z2361 106),Z3434⟩,⟨Z634,Z1507,(R Z2592 u122 122),Z3642⟩,⟨Z897,Z1644,(R u57 Z2914 57),Z3864⟩⟩,⟨⟨⟨Z173,Z4062,Z173,Z173⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R Z3258 u128 128)⟩,⟨Z515,Z1358,Z2392,Z3498⟩,⟨Z742,Z1538,Z2649,Z3735⟩,⟨Z941,Z1785,(R u121 Z2936 121),Z3919⟩⟩,⟨⟨⟨(R Z323 u5 5),(R (R Z4112 u36 36) u100 100),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1187,Z2193,Z3317⟩,⟨Z546,Z1423,Z2425,Z3547⟩,⟨Z781,Z1570,(R u120 Z2790 120),Z3780⟩,⟨(R Z986 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2999,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u37 Z1962 37),Z3050⟩,⟨⟨Z429,Z4165,Z429,Z429⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3386⟩,⟨(R Z591 u28 28),Z1445,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3609⟩,⟨Z817,Z1599,Z2850,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1086 21),Z2026,(R u64 Z3160 64)⟩,⟨(R u106 Z489 106),(R Z1314 u28 28),(R u106 Z2368 106),Z3445⟩,⟨(R Z665 u69 69),Z1516,Z2615,Z3661⟩,⟨Z903,(R Z1655 u128 128),(R u57 Z2919 57),Z3881⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4069,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),(R Z3262 u128 128)⟩,⟨Z519,(R Z1365 u28 28),Z2408,Z3509⟩,⟨Z748,Z1542,(R u120 Z2674 120),Z3752⟩,⟨Z946,Z1809,(R u121 Z2940 121),Z3925⟩⟩,⟨⟨⟨Z334,Z4126,Z334,Z334⟩,Z1199,(R Z2217 u108 108),Z3322⟩,⟨Z556,Z1427,Z2435,Z3563⟩,⟨Z788,Z1576,(R u120 Z2794 120),Z3786⟩,⟨Z995,(R u37 Z1909 37),(R u57 Z3010 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),Z1931,(R u57 Z3015 57)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u120 Z1217 120),Z2222,Z3328⟩,⟨Z561,Z1432,Z2457,Z3572⟩,⟨Z795,Z1583,Z2806,Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u37 Z1973 37),(R (R Z3100 u122 122) u128 128)⟩,⟨Z455,(R u121 Z1268 121),Z2339,Z3403⟩,⟨(R Z615 u108 108),Z1470,Z2565,Z3619⟩,⟨Z822,(R Z1627 u28 28),(R u120 Z2897 120),Z3854⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u85 Z1107 85),(R u120 Z2051 120),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u106 Z500 106),(R Z1336 u122 122),Z2375,Z3462⟩,⟨Z693,Z1526,Z2630,Z3679⟩,⟨Z924,Z1731,(R u57 Z2924 57),Z3897⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4077,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1166 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u64 Z3271 64)⟩,⟨Z532,Z1389,Z2414,Z3521⟩,⟨Z771,Z1550,(R u120 Z2686 120),Z3759⟩,⟨Z968,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3969 u36 36) u100 100),Z35,Z35⟩,Z1027,(R u101 Z1936 101),(R u121 Z3029 121)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,Z1222,Z2242,Z3341⟩,⟨Z567,Z1436,(R (R Z2484 u108 108) u128 128),Z3578⟩,⟨Z809,Z1587,(R (R Z2830 u53 53) u56 56),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4031,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1995 101),(R u57 Z3124 57)⟩,⟨Z465,(R Z1282 u81 81),(R Z2354 u42 42),Z3427⟩,⟨Z621,Z1496,Z2583,Z3635⟩,⟨Z883,Z1638,(R (R u120 Z2909 120) u128 128),Z3861⟩⟩,⟨⟨⟨Z153,Z4056,Z153,Z153⟩,(R u85 Z1112 85),(R Z2059 u100 100),(R u64 Z3220 64)⟩,⟨Z506,(R Z1340 u122 122),Z2388,Z3488⟩,⟨Z709,Z1533,Z2644,Z3716⟩,⟨(R Z932 u81 81),(R (R Z1761 u97 97) u100 100),(R u57 Z2928 57),Z3911⟩⟩,⟨⟨⟨Z305,(R (R Z4106 u36 36) u100 100),Z305,Z305⟩,(R u85 Z1171 85),Z2172,(R u64 Z3280 64)⟩,⟨Z542,Z1393,Z2418,Z3528⟩,⟨Z778,Z1563,Z2770,Z3764⟩,⟨Z980,(R u101 Z1889 101),(R u57 Z2951 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3974,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1036,(R u101 Z1941 101),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1228 120),(R u37 Z2291 37),Z3382⟩,⟨(R Z588 u28 28),Z1440,Z2488,Z3601⟩,⟨Z813,Z1595,(R u120 Z2841 120),Z3822⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),Z2009,(R u121 Z3143 121)⟩,⟨Z476,(R Z1310 u28 28),(R u106 Z2362 106),Z3436⟩,⟨(R Z643 u5 5),Z1512,(R Z2593 u122 122),Z3644⟩,⟨Z898,Z1646,(R u57 Z2916 57),Z3866⟩⟩,⟨⟨⟨Z175,Z4063,Z175,Z175⟩,(R u21 Z1132 21),(R u57 Z2083 57),(R Z3259 u128 128)⟩,⟨Z516,(R Z1362 u28 28),Z2395,Z3500⟩,⟨Z745,Z1539,Z2651,Z3741⟩,⟨Z943,(R (R Z1787 u33 33) u36 36),(R u121 Z2937 121),Z3922⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z4113 u36 36) u100 100),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1188,Z2194,Z3318⟩,⟨Z547,Z1424,Z2427,Z3548⟩,⟨Z782,Z1571,(R u120 Z2791 120),Z3782⟩,⟨Z989,Z1905,(R u57 Z3001 57),(R (R Z3949 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),(R u37 Z1969 37),Z3052⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3388⟩,⟨Z596,(R u21 Z1449 21),Z2541,Z3610⟩,⟨Z818,Z1600,Z2852,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1102,(R (R Z2034 u36 36) u56 56),(R u64 Z3173 64)⟩,⟨(R u106 Z492 106),Z1317,Z2369,Z3452⟩,⟨(R Z668 u69 69),Z1517,Z2616,Z3663⟩,⟨(R Z906 u17 17),(R Z1656 u128 128),(R u57 Z2920 57),Z3883⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4070,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1145 21),(R u121 Z2102 121),(R u64 Z3265 64)⟩,⟨Z520,(R Z1366 u28 28),Z2409,Z3512⟩,⟨Z749,Z1544,Z2675,Z3753⟩,⟨Z956,Z1811,(R u121 Z2941 121),(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨Z335,Z4130,Z335,Z335⟩,(R Z1206 u56 56),(R Z2218 u108 108),Z3323⟩,⟨Z557,Z1428,(R u64 Z2438 64),Z3564⟩,⟨Z789,Z1577,(R u120 Z2795 120),Z3787⟩,⟨Z1001,(R u37 Z1910 37),(R u57 Z3011 57),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R u101 Z1932 101),(R u121 Z3026 121)⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,(R u120 Z1218 120),Z2229,Z3331⟩,⟨Z563,Z1433,Z2465,Z3574⟩,⟨Z796,Z1584,Z2823,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨Z459,(R u121 Z1271 121),Z2344,Z3417⟩,⟨(R Z617 u108 108),(R u85 Z1475 85),Z2567,Z3620⟩,⟨Z823,Z1633,(R u120 Z2898 120),Z3858⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,(R u85 Z1109 85),Z2052,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u106 Z501 106),(R Z1337 u122 122),Z2379,Z3463⟩,⟨Z694,Z1527,Z2641,Z3689⟩,⟨Z927,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 Z2925 57),Z3902⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,(R u85 Z1168 85),(R (R u106 Z2168 106) u122 122),(R u64 Z3274 64)⟩,⟨Z538,Z1390,Z2415,Z3522⟩,⟨Z773,Z1551,(R u120 Z2691 120),Z3760⟩,⟨Z969,(R u37 Z1875 37),(R u57 Z2947 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3971,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R u101 Z1937 101),(R u121 Z3036 121)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R u120 Z1223 120),(R u37 Z2284 37),Z3372⟩,⟨Z574,Z1437,(R Z2485 u128 128),Z3579⟩,⟨Z810,Z1588,(R u120 Z2837 120),Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨Z470,Z1288,(R u106 Z2356 106),Z3432⟩,⟨Z622,Z1500,(R Z2588 u122 122),Z3639⟩,⟨Z894,Z1640,(R (R u120 Z2910 120) u128 128),Z3862⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,Z1129,Z2064,Z3237⟩,⟨Z512,Z1341,Z2389,Z3491⟩,⟨Z723,Z1536,Z2645,Z3722⟩,⟨(R Z934 u81 81),Z1765,(R u57 Z2929 57),Z3917⟩⟩,⟨⟨⟨Z308,(R (R Z4107 u36 36) u100 100),Z308,Z308⟩,Z1180,Z2179,(R u64 Z3283 64)⟩,⟨Z543,Z1421,Z2420,Z3545⟩,⟨Z779,Z1565,Z2771,Z3775⟩,⟨Z982,(R u101 Z1891 101),(R u57 Z2953 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3978,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,Z1958,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2299,Z3384⟩,⟨(R Z589 u28 28),Z1441,(R u57 Z2490 57),Z3604⟩,⟨Z815,Z1597,(R u120 Z2842 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4038 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),Z2011,(R u121 Z3144 121)⟩,⟨(R Z484 u42 42),(R Z1311 u28 28),(R u106 Z2366 106),Z3437⟩,⟨(R Z644 u5 5),Z1513,Z2594,Z3647⟩,⟨Z899,Z1653,(R u57 Z2917 57),Z3868⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,(R u21 Z1133 21),(R u121 (R u106 Z2093 106) 121),(R Z3260 u128 128)⟩,⟨Z517,(R Z1363 u28 28),Z2400,Z3505⟩,⟨Z746,Z1540,Z2656,Z3746⟩,⟨Z944,(R (R Z1788 u33 33) u36 36),(R u121 Z2938 121),Z3923⟩⟩,⟨⟨⟨Z331,Z4124,Z331,Z331⟩,Z1193,Z2195,Z3319⟩,⟨Z548,Z1425,Z2428,Z3550⟩,⟨Z783,Z1572,(R u120 Z2792 120),Z3783⟩,⟨Z990,(R u37 Z1906 37),(R u57 Z3002 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u37 Z1970 37),(R Z3076 u28 28)⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1248 57),Z2325,Z3390⟩,⟨Z597,(R u21 Z1452 21),Z2560,Z3613⟩,⟨Z819,Z1605,(R Z2858 u117 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u120 Z2045 120),(R u64 Z3174 64)⟩,⟨(R u106 Z495 106),Z1319,Z2370,Z3456⟩,⟨(R Z669 u69 69),Z1518,Z2618,Z3665⟩,⟨Z920,(R Z1657 u128 128),(R u57 Z2921 57),Z3886⟩⟩,⟨⟨⟨Z261,Z4071,Z261,Z261⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u64 Z3267 64)⟩,⟨Z522,Z1367,Z2411,Z3515⟩,⟨Z751,Z1545,(R u120 Z2678 120),Z3754⟩,⟨(R Z959 u17 17),(R (R Z1813 u97 97) u100 100),(R u121 Z2942 121),Z3930⟩⟩,⟨⟨⟨Z343,Z4131,Z343,Z343⟩,Z1213,(R Z2219 u108 108),Z3324⟩,⟨Z558,Z1429,(R u64 Z2443 64),Z3568⟩,⟨Z790,Z1578,Z2796,Z3789⟩,⟨(R Z1011 u28 28),(R u37 Z1911 37),(R u57 Z3012 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u101 Z1933 101),(R u121 Z3027 121)⟩,⟨⟨Z363,Z4139,Z363,Z363⟩,Z1219,Z2230,Z3337⟩,⟨Z564,Z1434,Z2470,Z3575⟩,⟨Z806,Z1585,Z2824,Z3814⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨Z460,(R u121 Z1274 121),Z2345,Z3424⟩,⟨Z618,(R u85 Z1478 85),Z2579,Z3632⟩,⟨Z824,Z1635,(R (R u120 Z2906 120) u128 128),Z3859⟩⟩,⟨⟨⟨Z146,(R (R Z4053 u36 36) u100 100),Z146,Z146⟩,(R u85 Z1110 85),(R u120 Z2053 120),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u106 Z504 106),(R Z1338 u122 122),Z2382,Z3465⟩,⟨Z695,Z1529,Z2642,Z3690⟩,⟨Z929,(R u106 Z1755 106),(R u57 Z2926 57),(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4104 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u64 Z3276 64)⟩,⟨Z539,Z1391,Z2416,Z3524⟩,⟨Z775,Z1553,(R Z2697 u100 100),Z3762⟩,⟨Z970,(R u37 Z1879 37),(R u57 Z2948 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1034,(R u101 Z1938 101),(R u121 Z3037 121)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,(R u120 Z1224 120),(R u37 Z2285 37),Z3375⟩,⟨Z580,Z1438,(R (R Z2486 u108 108) u128 128),Z3593⟩,⟨Z811,Z1589,(R u120 Z2839 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨Z471,Z1305,Z2358,Z3433⟩,⟨Z630,Z1506,(R Z2589 u122 122),Z3641⟩,⟨Z896,Z1643,(R (R u120 Z2911 120) u128 128),Z3863⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R u21 Z1130 21),(R u57 Z2076 57),Z3251⟩,⟨Z513,Z1355,Z2391,Z3495⟩,⟨Z736,Z1537,Z2647,Z3733⟩,⟨Z936,Z1782,(R u121 Z2935 121),Z3918⟩⟩,⟨⟨⟨Z309,(R (R Z4111 u36 36) u100 100),Z309,Z309⟩,Z1182,Z2192,(R u64 (R Z3288 u56 56) 64)⟩,⟨Z545,Z1422,Z2424,Z3546⟩,⟨Z780,Z1566,(R (R Z2777 u53 53) u56 56),Z3776⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),(R u57 Z2955 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,(R u37 Z1961 37),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z415 1),Z4153,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3385⟩,⟨(R Z590 u28 28),Z1444,(R u121 Z2516 121),Z3606⟩,⟨Z816,Z1598,Z2849,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),Z2020,Z3158⟩,⟨Z488,(R Z1312 u28 28),(R u106 Z2367 106),Z3439⟩,⟨Z647,Z1514,Z2604,Z3651⟩,⟨Z901,(R Z1654 u128 128),(R u57 Z2918 57),Z3875⟩⟩,⟨⟨⟨Z181,(R (R Z4067 u36 36) u100 100),Z181,Z181⟩,(R u21 Z1140 21),(R u121 (R u106 Z2096 106) 121),(R Z3261 u128 128)⟩,⟨Z518,(R Z1364 u28 28),Z2401,Z3508⟩,⟨Z747,Z1541,Z2662,Z3750⟩,⟨Z945,Z1808,(R u121 Z2939 121),Z3924⟩⟩,⟨⟨⟨Z333,Z4125,Z333,Z333⟩,Z1194,Z2209,Z3321⟩,⟨Z554,Z1426,Z2430,Z3551⟩,⟨Z784,Z1575,(R u120 Z2793 120),Z3784⟩,⟨Z992,(R u37 Z1908 37),(R u57 Z3003 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u37 Z1971 37),Z3087⟩,⟨(R u65 Z443 65),(R u57 Z1251 57),Z2329,Z3395⟩,⟨Z603,(R u21 Z1461 21),Z2562,Z3614⟩,⟨Z820,Z1606,(R u120 Z2886 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),Z2046,Z3204⟩,⟨(R u106 Z498 106),Z1325,(R u106 Z2372 106),Z3458⟩,⟨Z677,Z1519,Z2619,Z3668⟩,⟨Z922,(R Z1658 u128 128),(R u57 Z2922 57),Z3888⟩⟩,⟨⟨⟨Z262,Z4072,Z262,Z262⟩,(R u85 Z1157 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u64 Z3268 64)⟩,⟨Z528,Z1373,Z2412,Z3517⟩,⟨Z756,Z1546,(R u120 Z2680 120),Z3756⟩,⟨(R Z962 u17 17),(R (R Z1814 u97 97) u100 100),(R u121 Z2943 121),Z3931⟩⟩,⟨⟨⟨Z346,Z4132,Z346,Z346⟩,(R u120 Z1215 120),(R Z2220 u108 108),Z3325⟩,⟨Z559,Z1430,(R u64 Z2445 64),Z3569⟩,⟨Z792,Z1580,Z2797,Z3792⟩,⟨(R Z1013 u28 28),(R u37 Z1912 37),(R u57 Z3013 57),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
