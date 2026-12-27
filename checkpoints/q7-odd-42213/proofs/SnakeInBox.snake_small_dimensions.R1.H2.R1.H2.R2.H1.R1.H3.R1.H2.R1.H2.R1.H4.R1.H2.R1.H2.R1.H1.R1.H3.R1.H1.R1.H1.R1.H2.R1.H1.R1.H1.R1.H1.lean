import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2727213 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11879653521) (lf 123710025212065) (lf 125354526933016)) (node (lf 99516071190675) (lf 139100906021021) (lf 69826438291503) (lf 136354475212896)) (node (lf 1302559) (lf 127008023044231) (lf 16712122600) (lf 1302559)) (node (lf 56628540153895) (lf 1108007568553951430) (lf 3522847) (lf 56628540153895))) (node (node (lf 10134560903) (lf 1499191) (lf 130307766132901) (lf 1294366)) (node (lf 47830836387863) (lf 69823350956087) (lf 1153052362329948336) (lf 47830836387863)) (node (lf 53328528793629) (lf 13758931085) (lf 1153060609606910172) (lf 53328528793629)) (node (lf 128104984289417) (lf 53332555816989) (lf 3490135) (lf 128104984289417))) (node (node (lf 92919001391241) (lf 4362526745) (lf 8781695141208057757862) (lf 1474612)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 1859795) (lf 6715326495144419672198)) (node (lf 88521357631633) (lf 14966972559) (lf 70927023841345) (lf 88521357631633)) (node (lf 12685025453) (lf 14832738461) (lf 3449251) (lf 12685025453))) (node (node (lf 113811198713999) (lf 12819341499) (lf 136904835899561) (lf 117660629778496)) (node (lf 87421711769747) (lf 106115557105825) (lf 7986667575) (lf 87421711769747)) (node (lf 123708011454609) (lf 1728659) (lf 17249050873) (lf 123708011454609)) (node (lf 16040583343) (lf 123710025097375) (lf 83572547584016) (lf 16040583343)))) (node (node (node (lf 9798992004) (lf 12550840499) (lf 1013431976714698912) (lf 139648178307096)) (node (lf 12147925139) (lf 106115557073053) (lf 17114718415) (lf 136354743648356)) (node (lf 88521357615255) (lf 181425459019852) (lf 8523833403) (lf 88521357615255)) (node (lf 100616656707719) (lf 1108007568553853078) (lf 3522871) (lf 100616656707719))) (node (node (lf 11208351879) (lf 135801968320663) (lf 1062977070778040484) (lf 126454441230366)) (node (lf 118207768879251) (lf 69823216672799) (lf 958547) (lf 118207768879251)) (node (lf 53328528793617) (lf 5436465223) (lf 2089087) (lf 53328528793617)) (node (lf 1044931881915957384) (lf 68725718491165) (lf 3440993) (lf 1044931881915957384))) (node (node (lf 95117487743109) (lf 8120623129) (lf 1908841) (lf 136351522422836)) (node (lf 7896026205551422750854) (lf 140200551833759) (lf 8389599349) (lf 7896026205551422750854)) (node (lf 106113677910169) (lf 15101206735) (lf 70926889590881) (lf 106113677910169)) (node (lf 15906218149) (lf 53332690034775) (lf 3219847) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 68726792429645) (lf 136352327729216)) (node (lf 837756402579759250) (lf 1153027620231151776) (lf 16712130743) (lf 837756402579759250)) (node (lf 1351717) (lf 14832672917) (lf 17249050817) (lf 1351717)) (node (lf 11879702697) (lf 140202699579599) (lf 1179664) (lf 11879702697)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 1153045214430625952) (lf 1277980)) (node (lf 10268876933) (lf 139100905971885) (lf 140203773452463) (lf 138555109113976)) (node (lf 122608365592727) (lf 14631420108) (lf 17114816731) (lf 122608365592727)) (node (lf 127005875298439) (lf 66526426882073) (lf 3522881) (lf 127005875298439))) (node (node (lf 13356032135) (lf 1107986125593821334) (lf 61029942616135) (lf 105564391079976)) (node (lf 100615582834823) (lf 140200686117051) (lf 811091) (lf 100615582834823)) (node (lf 35736342732817) (lf 7449862223) (lf 9445881521099734106302) (lf 35736342732817)) (node (lf 1532077) (lf 16980353243) (lf 3391845) (lf 1532077))) (node (node (lf 112711552966797) (lf 3557105689) (lf 66527500738601) (lf 117659958689846)) (node (lf 88520954912905) (lf 9371806279240076607646) (lf 8389566517) (lf 88520954912905)) (node (lf 88521223381137) (lf 123709085556881) (lf 17249067261) (lf 88521223381137)) (node (lf 7449600047) (lf 69825364418639) (lf 3441021) (lf 7449600047))) (node (node (lf 7674638256168252850312) (lf 68723570810909) (lf 15906676909) (lf 1867876)) (node (lf 1286173) (lf 1613893) (lf 16577781975) (lf 1286173)) (node (lf 125906229469349) (lf 120960373522580) (lf 141303956119745) (lf 125906229469349)) (node (lf 106114751766697) (lf 9371954918371161194654) (lf 86871619387416) (lf 106114751766697)))) (node (node (node (lf 11074183301) (lf 103366241173652) (lf 107598678076773038304280612) (lf 139648446742556)) (node (lf 12147990677) (lf 9298023808194401632412) (lf 17248936113) (lf 12147990677)) (node (lf 8191210140627843072142) (lf 14832771277) (lf 114852675792889672658419772) (lf 8191210140627843072142)) (node (lf 92919941079177) (lf 16846119067) (lf 3293521) (lf 92919941079177))) (node (node (lf 92919001325703) (lf 3691421737) (lf 128108608413863) (lf 126455112319016)) (node (lf 118209782145171) (lf 106115691307167) (lf 2023603) (lf 118209782145171)) (node (lf 53328528744465) (lf 14966972615) (lf 9408965512754617893054) (lf 53328528744465)) (node (lf 7315267629) (lf 15101304989) (lf 3482023) (lf 7315267629))) (node (node (lf 87420906365063) (lf 8120705065) (lf 15638257833) (lf 136351656640566)) (node (lf 87971199107208) (lf 141300197744829) (lf 8121147447) (lf 87971199107208)) (node (lf 123708011454621) (lf 6107619411) (lf 141304358969537) (lf 123708011454621)) (node (lf 12819226791) (lf 123710025195679) (lf 3408255) (lf 12819226791))) (node (node (lf 14161191059) (lf 106115557187741) (lf 139104127590573) (lf 2080894)) (node (lf 8117288054694580748428) (lf 1630279) (lf 113643749955258445950943320) (lf 8117288054694580748428)) (node (lf 125906229436549) (lf 103366625961301253300994070) (lf 3350935) (lf 125906229436549)) (node (lf 12953460909) (lf 1843297) (lf 105563317338136) (lf 12953460909))))) (node (node (node (node (lf 1106053) (lf 12953460881) (lf 123709890896033) (lf 126454038577176)) (node (lf 10268876947) (lf 106115557138605) (lf 17114718439) (lf 138553498501216)) (node (lf 34636831121431) (lf 117661570228358) (lf 17181909224) (lf 34636831121431)) (node (lf 100617059377319) (lf 999917328870719638) (lf 3162411) (lf 100617059377319))) (node (node (lf 11208302727) (lf 3691307031) (lf 128108474179749) (lf 117658348077086)) (node (lf 47832447000599) (lf 69823350956079) (lf 1153052362061512880) (lf 47832447000599)) (node (lf 35736342749209) (lf 15906611405) (lf 1153060609606910140) (lf 35736342749209)) (node (lf 792726454291169416) (lf 68725718605853) (lf 3318163) (lf 792726454291169416))) (node (node (lf 684626317392527492) (lf 8120705079) (lf 9076843046387410583718) (lf 123157382692916)) (node (lf 7895918115861830975622) (lf 140200551866527) (lf 1859763) (lf 7895918115861830975622)) (node (lf 106113677910173) (lf 8781650092566125265038) (lf 70927023808609) (lf 106113677910173)) (node (lf 15906250925) (lf 16980353181) (lf 3506553) (lf 15906250925))) (node (node (lf 927828394321764486) (lf 12685107355) (lf 16712016041) (lf 123158187999296)) (node (lf 102815008792731) (lf 141300197728417) (lf 17114800375) (lf 102815008792731)) (node (lf 7084274890716363292816) (lf 14698602707) (lf 141304224751841) (lf 7084274890716363292816)) (node (lf 35737416572945) (lf 140202833862815) (lf 85771570872336) (lf 35737416572945)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 1153045214564941984) (lf 86871887822876)) (node (lf 99516339658901) (lf 139101174472877) (lf 17114718383) (lf 138553766936676)) (node (lf 105014166282391) (lf 1695949) (lf 17114833147) (lf 105014166282391)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 3178813) (lf 127005875314855))) (node (node (lf 13355835527) (lf 855784546461073558) (lf 1044961022799544484) (lf 136350046027806)) (node (lf 87421443301511) (lf 96111964126363120197550110) (lf 1007735) (lf 87421443301511)) (node (lf 53330676293663) (lf 7449747535) (lf 115457138711704186634747998) (lf 53330676293663)) (node (lf 1044931881915941000) (lf 15101305051) (lf 3490145) (lf 1044931881915941000))) (node (node (lf 95118293082253) (lf 4362510377) (lf 66527500755045) (lf 139650057355316)) (node (lf 1253401) (lf 140200551768223) (lf 8121131109) (lf 1253401)) (node (lf 123705863954585) (lf 123709085573265) (lf 70926889394241) (lf 123705863954585)) (node (lf 12684992653) (lf 69825498701911) (lf 3375485) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 1548349) (lf 68726792429613) (lf 139650862661696)) (node (lf 981886983952629915) (lf 9445602264933595480224) (lf 17114783975) (lf 981886983952629915)) (node (lf 99517413531813) (lf 14765670596) (lf 141304224555201) (lf 99517413531813)) (node (lf 106114751783057) (lf 140202699579551) (lf 123154966773776) (lf 106114751783057)))) (node (node (node (lf 13221568645) (lf 103915996995749) (lf 6913040483) (lf 123155772080156)) (node (lf 12147957909) (lf 139100905971869) (lf 140203773255855) (lf 139654620758136)) (node (lf 7010483411371519295630) (lf 7315529805) (lf 17114816699) (lf 7010483411371519295630)) (node (lf 1035923583082487942) (lf 66526963769369) (lf 3547567) (lf 1035923583082487942))) (node (node (lf 7305658333200028598407) (lf 1107989974220062870) (lf 108203214782563847118798918) (lf 1376296)) (node (lf 118207768879239) (lf 106115691372719) (lf 2056439) (lf 118207768879239)) (node (lf 53328528777233) (lf 14027448519) (lf 9445881521099733975230) (lf 53328528777233)) (node (lf 1532079) (lf 14832853149) (lf 3359079) (lf 1532079))) (node (node (lf 918828892453707908) (lf 8120606761) (lf 15638257893) (lf 123157516910646)) (node (lf 720660063086346376) (lf 1581121) (lf 8523817079) (lf 720660063086346376)) (node (lf 106113677893785) (lf 15101206673) (lf 141304359002337) (lf 106113677893785)) (node (lf 11879702695) (lf 69825364418591) (lf 3506557) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 68723570745373) (lf 16980484301) (lf 1884262)) (node (lf 103914654638229) (lf 15369609413) (lf 16577781943) (lf 103914654638229)) (node (lf 125905424130181) (lf 14765555860) (lf 17248821441) (lf 125905424130181)) (node (lf 97318390276241) (lf 9371954918371161129118) (lf 92369177608216) (lf 97318390276241)))) (node (node (node (lf 13221666949) (lf 99517749035156) (lf 107598678058756990325784612) (lf 98966650126366)) (node (lf 12147925125) (lf 1564735) (lf 1153052362330144976) (lf 12147925125)) (node (lf 1318945) (lf 15906513101) (lf 114852675792889672658288700) (lf 1318945)) (node (lf 128104447402149) (lf 9224371956933029675162) (lf 3359063) (lf 128104447402149))) (node (node (lf 84122371432581) (lf 3691421721) (lf 131407143297191) (lf 139649252048936)) (node (lf 100615985488007) (lf 140200686117039) (lf 2056419) (lf 100615985488007)) (node (lf 53330676293657) (lf 16040714439) (lf 2105473) (lf 53330676293657)) (node (lf 4094009381) (lf 139103322218701) (lf 3375481) (lf 4094009381))) (node (node (lf 113809185431687) (lf 8120705049) (lf 136904835915945) (lf 138550679928886)) (node (lf 87971199090824) (lf 106115691323553) (lf 8523800663) (lf 87971199090824)) (node (lf 106113677861009) (lf 5839151123) (lf 17249067233) (lf 106113677861009)) (node (lf 11745419407) (lf 123710025162959) (lf 3441023) (lf 11745419407))) (node (node (lf 10403111059) (lf 139101174472891) (lf 1135037413527748780) (lf 125358687682646)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 140754200477928) (lf 8117414157133615939732)) (node (lf 810742502202318980) (lf 103367511432038939215151126) (lf 3416479) (lf 810742502202318980)) (node (lf 11879686289) (lf 106390194929471084095537232) (lf 1245208) (lf 11879686289))))) (node (node (node (node (lf 1204357) (lf 1466419) (lf 141302345474209) (lf 136349643374616)) (node (lf 99516339626131) (lf 106115557138589) (lf 16040911055) (lf 139653010145376)) (node (lf 86441664369572614550798358) (lf 126457663250566) (lf 2056315) (lf 86441664369572614550798358)) (node (lf 96218610196615) (lf 1108007568553951382) (lf 3195179) (lf 96218610196615))) (node (node (lf 13355786375) (lf 93696104730988573316399126) (lf 130307497435301) (lf 123155906297886)) (node (lf 47832447049751) (lf 69823350956063) (lf 1153051262549885104) (lf 47832447049751)) (node (lf 53328528793625) (lf 15906480269) (lf 1153060609606779068) (lf 53328528793625)) (node (lf 1044931881915957412) (lf 68725987057741) (lf 3375457) (lf 1044931881915957412))) (node (node (lf 756683911430455428) (lf 3691323417) (lf 9076870068535266164902) (lf 125356405981236)) (node (lf 7896026205551489900690) (lf 105015642808479) (lf 1728691) (lf 7896026205551489900690)) (node (lf 123705863954589) (lf 1712209) (lf 70927023808577) (lf 123705863954589)) (node (lf 12684992677) (lf 9298167940976811278492) (lf 3539321) (lf 12684992677))) (node (node (lf 927837190414786694) (lf 16845873339) (lf 1117020816129425576) (lf 125357211287616)) (node (lf 120407194837147) (lf 869299194305052832) (lf 16712130791) (lf 120407194837147)) (node (lf 8264866511433774596240) (lf 14430134419) (lf 141304224751809) (lf 8264866511433774596240)) (node (lf 106114751783081) (lf 140202699612375) (lf 86871082516496) (lf 106114751783081)))) (node (node (node (lf 9463472261) (lf 12550856883) (lf 9445746397716005126304) (lf 98966515908636)) (node (lf 10537345173) (lf 139101174472861) (lf 16040714415) (lf 139653278580836)) (node (lf 122606352326807) (lf 1794253) (lf 16980599003) (lf 122606352326807)) (node (lf 127004935774343) (lf 66526963769431) (lf 3211583) (lf 127004935774343))) (node (node (lf 11208417415) (lf 1107989974220161190) (lf 1062975421309026468) (lf 139648580960286)) (node (lf 100615985504407) (lf 106115691405495) (lf 974931) (lf 100615985504407)) (node (lf 35736342732825) (lf 6375989319) (lf 115457138711704186634616894) (lf 35736342732825)) (node (lf 163831125229612) (lf 139103322218715) (lf 3514795) (lf 163831125229612))) (node (node (lf 112710479126669) (lf 4362510361) (lf 57731273498665) (lf 105565330604086)) (node (lf 88520954929301) (lf 7084410014100092207262) (lf 8121131061) (lf 88520954929301)) (node (lf 123705863954577) (lf 14027448465) (lf 70926620958785) (lf 123705863954577)) (node (lf 15906349229) (lf 53332690001951) (lf 3391869) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 68723839311925) (lf 16980484325) (lf 1753174)) (node (lf 981886983818403986) (lf 1153027620231053472) (lf 17114783959) (lf 981886983818403986)) (node (lf 125905692598437) (lf 14765670548) (lf 17249018081) (lf 125905692598437)) (node (lf 12953460911) (lf 140202699514015) (lf 136349106503696) (lf 12953460911)))) (node (node (node (lf 11074117765) (lf 103915996881045) (lf 15504023779) (lf 126454307012636)) (node (lf 99516339626117) (lf 139100905906333) (lf 1144045712428351662) (lf 139654889193596)) (node (lf 8191210140627843104918) (lf 7315497029) (lf 2072701) (lf 8191210140627843104918)) (node (lf 1384489) (lf 14967087323) (lf 3293515) (lf 1384489))) (node (node (lf 84122371432583) (lf 9076653868811560468630) (lf 108203214782563847118798886) (lf 123156577386536)) (node (lf 118209782161559) (lf 106115691372703) (lf 2023651) (lf 118209782161559)) (node (lf 53330676293661) (lf 14966989007) (lf 9445881521099197104318) (lf 53330676293661)) (node (lf 12483674284) (lf 15101305037) (lf 3457383) (lf 12483674284))) (node (node (lf 25840603766799) (lf 8120606745) (lf 128108608659625) (lf 125356540198966)) (node (lf 87971199107220) (lf 96718788228421268288176160) (lf 8121147495) (lf 87971199107220)) (node (lf 123705863938201) (lf 1008921229322190992) (lf 141304359002305) (lf 123705863938201)) (node (lf 12819243183) (lf 123710025195735) (lf 3359103) (lf 12819243183))) (node (node (lf 10134659219) (lf 95507501207548606221221916) (lf 16980484269) (lf 2031736)) (node (lf 121508719763613) (lf 15369543813) (lf 16577650871) (lf 121508719763613)) (node (lf 99517413499013) (lf 1761367) (lf 9482770506747171569856) (lf 99517413499013)) (node (lf 11879686313) (lf 9371954918370892693662) (lf 98966247473176) (lf 11879686313)))) (node (node (node (lf 13221798021) (lf 846776247694688404) (lf 107598678076773038304034852) (lf 100066161770526)) (node (lf 6641530511650192507012) (lf 69823350956091) (lf 1153052362330144944) (lf 6641530511650192507012)) (node (lf 18144022470673) (lf 14832738501) (lf 141304224522429) (lf 18144022470673)) (node (lf 97318121808009) (lf 1810525) (lf 3424599) (lf 97318121808009))) (node (node (lf 92918464454789) (lf 8120623157) (lf 9076870068535266394310) (lf 100067638165556)) (node (lf 118209782210711) (lf 140200686117023) (lf 2056403) (lf 118209782210711)) (node (lf 53330676293649) (lf 13893165199) (lf 70927023841401) (lf 53330676293649)) (node (lf 7315365933) (lf 123709890863261) (lf 3408249) (lf 7315365933))) (node (node (lf 96217938927759) (lf 8120508441) (lf 16712016101) (lf 139650191573046)) (node (lf 32437673631771) (lf 141300197744817) (lf 8523800631) (lf 32437673631771)) (node (lf 123705863905425) (lf 1761491) (lf 17249067201) (lf 123705863905425)) (node (lf 16040452263) (lf 140202833862871) (lf 3506559) (lf 16040452263))) (node (node (lf 14161207443) (lf 103916399665309) (lf 1957999) (lf 136353804124246)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 140754200477928) (lf 8117414157133615939724)) (node (lf 1026915284316102788) (lf 103367511432038939215052822) (lf 3547567) (lf 1026915284316102788)) (node (lf 106114751733905) (lf 106390194929471084095537184) (lf 117657945423896) (lf 106114751733905))))) (node (node (node (node (lf 1204359) (lf 12282405043) (lf 1153045214564942032) (lf 138548666662936)) (node (lf 10537312403) (lf 139101174472885) (lf 16040911023) (lf 126459138850916)) (node (lf 86441664369572614550765582) (lf 126458200121478) (lf 8523849851) (lf 86441664369572614550765582)) (node (lf 127005338443943) (lf 1108003719927611542) (lf 3309867) (lf 127005338443943))) (node (node (lf 10134610055) (lf 105015642742935) (lf 1062977070778040516) (lf 125354929586206)) (node (lf 100615582834835) (lf 69823216705567) (lf 1007733) (lf 100615582834835)) (node (lf 35736342749201) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 35736342749201)) (node (lf 1044928033423917192) (lf 68725987057693) (lf 3408225) (lf 1044928033423917192))) (node (node (lf 86321394720901) (lf 8120623145) (lf 9076870067985174806694) (lf 126455917625396)) (node (lf 7896026205551489900678) (lf 140200551833775) (lf 1126035161941164210) (lf 7896026205551489900678)) (node (lf 88521357598865) (lf 1513254010252525584) (lf 70927023611969) (lf 88521357598865)) (node (lf 11611185293) (lf 1826911) (lf 3187075) (lf 11611185293))) (node (node (lf 114910844559501) (lf 16845889723) (lf 1941613) (lf 126456722931776)) (node (lf 120409073901723) (lf 1153027620231151792) (lf 16712130775) (lf 120409073901723)) (node (lf 8265006124671624773776) (lf 14832787605) (lf 17249050849) (lf 8265006124671624773776)) (node (lf 97318524493969) (lf 140202699612319) (lf 100065222246416) (lf 97318524493969)))) (node (node (node (lf 10000343173) (lf 12282388627) (lf 1153045214564843680) (lf 100066027552796)) (node (lf 99516071190661) (lf 103915996946589) (lf 140203773452495) (lf 136354877866086)) (node (lf 122608365609119) (lf 1794255) (lf 16980598971) (lf 122608365609119)) (node (lf 127005875364007) (lf 53332287348761) (lf 3375425) (lf 127005875364007))) (node (node (lf 13355901063) (lf 1107989974220161174) (lf 1892455) (lf 98967321215016)) (node (lf 118208171548823) (lf 106115691405471) (lf 1007699) (lf 118208171548823)) (node (lf 53328528777241) (lf 7449731143) (lf 9445881521099734106334) (lf 53328528777241)) (node (lf 1433773) (lf 123709890977949) (lf 3375461) (lf 1433773))) (node (node (lf 95118293049477) (lf 8120705077) (lf 66527500754985) (lf 1490998)) (node (lf 88520954929289) (lf 9371810785588751483038) (lf 8389566565) (lf 88520954929289)) (node (lf 123708011454623) (lf 15101206733) (lf 141304359002361) (lf 123708011454623)) (node (lf 1433647) (lf 69825498701855) (lf 3416479) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 68723839311901) (lf 15906676941) (lf 1835104)) (node (lf 981886983952621714) (lf 1153027620096835744) (lf 17114783927) (lf 981886983952621714)) (node (lf 99517145063557) (lf 14094467220) (lf 17249018049) (lf 99517145063557)) (node (lf 11879702673) (lf 8265145767599913156766) (lf 85772107743256) (lf 11879702673)))) (node (node (node (lf 13221601413) (lf 103366241173668) (lf 15436906723) (lf 136349911810076)) (node (lf 10537312389) (lf 7084401006900703232156) (lf 16040960177) (lf 10537312389)) (node (lf 8191210140627843104910) (lf 14027432133) (lf 114852675792889672658419804) (lf 8191210140627843104910)) (node (lf 97318121824421) (lf 14832853147) (lf 3342667) (lf 97318121824421))) (node (node (lf 92918464454791) (lf 4362526773) (lf 108203214755541699262988326) (lf 125355600674856)) (node (lf 100615985488019) (lf 140200686117047) (lf 2023635) (lf 100615985488019)) (node (lf 35736342700049) (lf 16040730831) (lf 9445881518900173848766) (lf 35736342700049)) (node (lf 1417261) (lf 16980386013) (lf 3539303) (lf 1417261))) (node (node (lf 43432789811215) (lf 4362412057) (lf 16712016103) (lf 126456051843126)) (node (lf 84122707067016) (lf 106115691421857) (lf 8121147479) (lf 84122707067016)) (node (lf 123705863938193) (lf 1728595) (lf 17249067257) (lf 123705863938193)) (node (lf 16040468655) (lf 140202833862875) (lf 3383707) (lf 16040468655))) (node (node (lf 10403094675) (lf 106115557187765) (lf 15906480301) (lf 2064508)) (node (lf 6936696433977169445004) (lf 125358017388676) (lf 2039929) (lf 6936696433977169445004)) (node (lf 125906229502117) (lf 103367511432038939215151174) (lf 3326211) (lf 125906229502117)) (node (lf 106114751766673) (lf 9371950412022486253726) (lf 100065759117336) (lf 106114751766673)))) (node (node (node (lf 9597689991) (lf 103366241058964) (lf 130307766132933) (lf 105563719991326)) (node (lf 1237015) (lf 35738356211743) (lf 1071986469257216176) (lf 1237015)) (node (lf 35736342749213) (lf 15906480325) (lf 139104127525053) (lf 35736342749213)) (node (lf 128104447385737) (lf 68725987057755) (lf 3473751) (lf 128104447385737))) (node (node (lf 92919001325701) (lf 4362526761) (lf 9076870068535266394278) (lf 105565196386356)) (node (lf 118209782145159) (lf 105015911309471) (lf 2056371) (lf 118209782145159)) (node (lf 88521357631641) (lf 16040845519) (lf 70927023841377) (lf 88521357631641)) (node (lf 11879686309) (lf 16980353229) (lf 3424633) (lf 11879686309))) (node (node (lf 113810124972175) (lf 4228358203) (lf 15638241449) (lf 1572928)) (node (lf 50029859676187) (lf 141300197744801) (lf 7986798647) (lf 50029859676187)) (node (lf 123708011454617) (lf 1794259) (lf 141304358772929) (lf 123708011454617)) (node (lf 12819226767) (lf 140202833862863) (lf 3539327) (lf 12819226767))) (node (node (lf 7748434236364146507923) (lf 139100906021045) (lf 69826438291535) (lf 139652339056726)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 17181909238) (lf 8117414157133615890572)) (node (lf 1026919682631049348) (lf 122609976533143) (lf 3383707) (lf 1026919682631049348)) (node (lf 12953460905) (lf 106390194929471083827036192) (lf 123155503644696) (lf 12953460905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5e01a803b0011 0x8ae11584b90465 0x2540ba828f043d 0x1a66103822e8467) (w 0x6d234dc5070a59 0x14b2158c2b10576 0x16c234ec4ad095e 0x12b41bc45b18b9e)) (q (w 0xfa41c0437986fa 0x175c2cd437d89da 0x173e2e785cc895b 0xff428b85a78b4e) (w 0x10fa234c469074a 0x1b234fc4b90986 0x16e188805300b6 0x1a8625b84bd0a5d))) (q (q (w 0xdb4236801b05ed 0xd7c286852106d6 0x3fc13180ee8d47 0xf5c18846a581f2) (w 0x1482354c3df0d4f 0x13b41c246ab8a16 0x23c00446ad815e 0x175c2ea46af8102)) (q (w 0x146c29685cb0d63 0x1ace28384db07a6 0x1ad6070808501ed 0xe0e1c184b70711) (w 0xabe15782b90369 0x16ea15cc14901b1 0x14921c4c5d50bae 0xdb235bc50b0aaa)))) (q (q (q (w 0x52431246b98126 0x142c29246bb82be 0x1afe14386b68d7b 0x1754360c5d70b49) (w 0x16d42dc859e8d87 0x13bc164822e8b3f 0x16e6360859a8b6b 0x14aa2d5c5ad0b55)) (q (w 0x142c29146c1895e 0xa86150852c8d8b 0x1832363c5530d79 0x7c40da460d8126) (w 0x1b2e0ff82ee8d93 0x18f2366c0930c81 0x13a428046cf8126 0x1b4e04986488da3))) (q (q (w 0x6d236ac46d0a4d 0x168c2ca46d78392 0x16560d683090b0e 0x9ec145848b0369) (w 0x1b6e27384fe8db3 0x86236ec4e909fd 0x1b8604486df8416 0xb9a371c0890011)) (q (w 0x5ac10f46e583fe 0x1ba614385248dcf 0x1bae0a482bd05d9 0x8ba376c35d06d9) (w 0x1bc615b86ef89de 0xad4379c1890455 0x1bde14985248deb 0x6d237cc4db0d25))))) (q (q (q (q (w 0xfac35646fb8a1e 0x1836046860c87d7 0x862356c3c306d9 0x6fc0da46fd840e) (w 0x1c0614982188dff 0x6d2381c1830455 0x17042df47058582 0x16ce2eb85b28e0f)) (q (w 0x6b2384c4ef0461 0x138c27f45878b0e 0x1c3619d84948e17 0xdea387c1ff05d9) (w 0x166c2ea87118d3a 0xe341ff85a50afe 0x54c04580da8aff 0x1c4e27a82308b37))) (q (q (w 0x22380c2070e01 0x15fa38ac0b1014e 0xe341bc457f8796 0x54c14682ee8e2f) (w 0x17462e085d08e33 0x17c238dc09b0dc5 0x17042ce471d8256 0x142c297459d8bb6)) (q (w 0x9fc14881b48b83 0x15ec2e6851a8e3f 0x169e2d3851a8af7 0x86a0bac1750435) (w 0xa540da45cd840e 0x1b0c29642818502 0x15de2bc8576852b 0x86415f81c50369)))) (q (q (q (w 0x15e610386990436 0x1b7a2d0c5ad0b41 0x8340da45ad810a 0x1c8615682e88dbf) (w 0x127419984770621 0x169c1fe47238946 0x128c0e1849a8b4f 0x1c9e2dc83fc8e4b)) (q (w 0x13f2394c5130369 0x74c173472b89ca 0xc6c23d472d83b2 0x452397c49d0946) (w 0x1b7c117473181c6 0x81c10b4733831e 0x15f62be85888e6b 0x6d22c4c20b0011))) (q (q (w 0x5dc39a4737830e 0x1cee13b81b48e73 0x1cf6147827d0369 0x86239fc0190431) (w 0x11e42144741838a 0x1d0e285853088f3 0x223a2c0a10c39 0xbd421547478026)) (q (w 0x1d2e00e80088e93 0xffa3a6c0e101f5 0x1ba3a7c3790b72 0x83c263475183f6) (w 0x38403f475386c2 0x62c31840e1810e 0x4842d347558c9a 0xe123abc4d104e2)))))) (q (q (q (q (q (w 0x76c032475986ba 0x1cee141873a80cb 0xdba3adc1c50531 0xa94296475d86ba) (w 0xc6c24e475f87a6 0x6fc0be47618946 0xb9c0a782d08ec7 0x6fc0d781b105de)) (q (w 0xb4610c801902fa 0x13a43b2c57109fd 0x7ac39d47678cbe 0x85a3b4c2ed05d2) (w 0x12cc25c85230842 0x85a3b5c50309fe 0x70c29184bf037e 0x9143b3864e8edb))) (q (q (w 0x81c39f87348ecf 0x37406f85948e7f 0x1d9c12e867481bb 0x6bc0d882ce81bf) (w 0x1400180c28ecf 0x1dc602580fe8edf 0xe1a3b9c2070c81 0x1dd627a80b906ca)) (q (w 0x223bbc35d070d 0x6fc10f47798172 0xd8400441bf85de 0x9e414481b48ef7) (w 0x1df62b686dc8513 0x6c4104817d042d 0xb4616882168eff 0x8c23c0c5710a05)))) (q (q (q (w 0x16523c1c02f0062 0x64a240c47f0902 0xe5c076478583b2 0x1e2601180d88f0f) (w 0x8c411787830f09 0x86a3c2c0b5070e 0x1e2e04780db0022 0x140a3c6c09301a9)) (q (w 0x7b4176478f8ada 0xbbc15982888f23 0xa24390479385da 0x1e4c0fc81ed036a) (w 0x5f4366821a8e43 0x65422e82d10506 0x1e2c27484e30ae2 0x8e432084b902be))) (q (q (w 0x193c06f85fb0f02 0x103a168c65f09d2 0x3722b8c34907b6 0xb443b2405580aa) (w 0x10e411840dd8cbe 0x352168c0b5070e 0x1d6a21cc0d9001e 0x1d6e10d821904c2)) (q (w 0x36406a80810d2d 0x12fc10c476582ba 0xacc0fc81b48f03 0x1e5617482ef055a) (w 0x16fa3cbc18f0459 0x14f427c851b0ba2 0x16ea2dfc4c90a0e 0x1f43a545d1895a))))) (q (q (q (q (w 0x13e23ccc36d06e6 0x17441bd43898712 0xab40da45d189f2 0x1e7607182688f37) (w 0x8b23cfc3b70a4d 0x1a6a3d0c4ef056e 0x1e8e269853d0712 0x87a3d2c7830011)) (q (w 0x1a623d3c00f0022 0x17ea3d4c4f300ea 0xb43c440df81be 0x1eae22786728f13) (w 0xdba3d6c78b0e29 0x1d1e262820b0e8e 0x1bfa3d7c46d0a45 0xa0c0df46ff83aa))) (q (q (w 0x87c10486fe837f 0x1e323d8c2ef0432 0x81c3c5871502be 0x24c1b7478d82be) (w 0x8643d385888f67 0x22c2cd80210b13 0x1b3c06d459b850a 0x14c23d3c15f0422)) (q (w 0x1ed627584470976 0x86a3dbc4c3042d 0xd743d947b98986 0xc8e191847a8f77) (w 0x1e2a3dec1d70a61 0xc9402947478e8e 0x1141a9806f0942 0x7b417681df03c2)))) (q (q (q (w 0x62bb8000864b 0x37616980dd0ce9 0x1cea2bbc6d301a9 0x166c3a38589064a) (w 0x65406a81bf0042 0x1cea192c7a702be 0x1b3c192458983da 0x15cc06e82470422)) (q (w 0x64411840dd8f1a 0x166e15981b4864b 0xbbc17682770506 0x1abc34b80da8d9f) (w 0x1a5e3b280b1014e 0x4623a3c42302f9 0x136c3af478d80ba 0x1e9e13082ce8ebf))) (q (q (w 0x2d4118869903b2 0x17543af867d09ea 0xa9416a858f0bae 0x19a429485070a82) (w 0x64a2c7c62b040e 0x14c4116848b0906 0x1756160826509de 0x1c542ea81750531)) (q (w 0x81c0ca80cd0162 0x9bc2c786930a2a 0x46c0a581550c2e 0x374334823f0cb2) (w 0x5d436980d682eb 0x71410d41758422 0x34434c82610532 0x1a4c2778175019e))))))) (q (q (q (q (q (q (w 0x8fc32c82070b1e 0x9bc0a5811b0a2a 0x37433481550c2e 0x5d615286b281a3) (w 0x8622eac2c70e09 0x34410382110da6 0x374334823f0cb2 0x175e0bc821a81a3)) (q (w 0x8442bb82070f59 0x19a411f865901a2 0xedc3cc40d181ba 0x1d7e0ee822c8e0b) (w 0x13bc28582c70a62 0x2c4382821a8f5b 0x8c2382c207019a 0x1efe103869903b2))) (q (q (w 0x24012801f0685 0x3ac188807f091a 0xeec1d684030802 0x440be846d0a42) (w 0x5540a580d70436 0x12cc25b86d3036a 0x9fc0da87050f7e 0x81c10881950522)) (q (w 0x374334823f0cb2 0x148a00fc0d10d22 0x1d9c23a86990966 0x143c3df81b4875b) (w 0x11b429183bb8966 0x81c10b83ad02fa 0x1b5a1d6c1950a52 0x1eb434c85230582)))) (q (q (q (w 0xeb434984ef0a16 0x86410b808f019a 0x1964103814b003e 0x1a4406e8669047e) (w 0x1c542bb401f81a2 0x81c108801f0f16 0x374334823f0cb2 0x17b40ae8696803f)) (q (w 0x8fc32c801f03c6 0x10d200fc0dd0cd2 0x13cc3cb40d18826 0x96406e865e875b) (w 0x13cc34c401f803e 0x1a643df87a68803 0x10d63a0821a8807 0x15de00280030191))) (q (q (w 0x197c34bc23f0c9d 0x7c27f84e901ba 0x86c2028798803f 0x2c438a86af0f16) (w 0x12dc1b646af840e 0x14a410382190806 0x1abc06a814b080a 0x156c33544058126)) (q (w 0x159c3484405880a 0x81c10c826b0b1e 0x163e06a814b0236 0x1b4c2c7855b0d25) (w 0x1abc3b285ed03c6 0x101412c84050422 0x7a0f1c01f01ba 0x19320f1c1e30ada))))) (q (q (q (q (w 0x1962202c669048e 0x10162028259047e 0x10122c7c5930b21 0x37400f81e30ada) (w 0x3762ea8698803f 0x100a0f1c59d06f5 0x81c10c87bf0af2 0x37627780dc8af3)) (q (w 0x164628385410a35 0x167615b84ef0d31 0x37a357c25d0bf5 0x1ca429840df803e) (w 0x8c01480688daf 0x31c00380c48e0b 0x53c15782ec818b 0x9643be8604818f))) (q (q (w 0x95c00f823f0bee 0xedc1b6401f81be 0x7e00f864081bf 0x9ec0da474184a6) (w 0x13243d147658516 0x1d063a086748f2f 0x8aa3ccc01306dd 0x164c2c047a3856a)) (q (w 0x15b436e87408b03 0x91c31e45938e82 0x8e432c47418c92 0x193a3a0c74104a6) (w 0x7e2c9801f0472 0x164e2fa825d0c91 0x164c12982510c09 0x164e26b86f884a3)))) (q (q (q (w 0x1be632d826f0c1d 0x14dc299848b0e51 0x81c05685b48f4f 0x1b3c2c487948b6b) (w 0xa0c0fc82ee8d9f 0x6d416185328f5b 0x1ec417447c18e52 0x12cc29b47b1850e)) (q (w 0x82c06445358a6a 0x71c0be4537840e 0xa40324015802a 0x71e274869880cb) (w 0x14023e1c4e909f9 0x12e410c47c589ce 0x1bd605d86f48f8f 0x1db2150c4dd0541))) (q (q (w 0x134c2df476d8522 0x1cce27987328b7f 0x15fa234c4cf08d1 0xe9c3ab457f89ae) (w 0xb4627882d08eaf 0x6b22c1c5830359 0x165c18441ad8b0a 0x160e2e385828613)) (q (w 0x16620d6c5c90359 0x1ccc11545858b46 0x166618686a28b2f 0x1e122bfc5430afd) (w 0xc02d45a389ea 0x171e228867080b7 0x17260c584f30885 0x862351c1cd0a49)))))) (q (q (q (q (q (w 0x12fc28984350532 0x5c4105821a8e67 0x1bbe2ea86ee8f0b 0x1f2604180910011) (w 0x106c0dc83150b29 0x93c31e41b98832 0xa7c32e43158486 0x5bc10d429f854a)) (q (w 0x1a2a3e5c207054b 0x101a345c4c90996 0x1ae23e6c3df0692 0x154083477b8ef6) (w 0x1560838057020a 0x1e6a02bc2bb05d9 0xbbc17481eb03ee 0x41e15982ec820b))) (q (q (w 0x416082876503d6 0x85a3cdc2f106e1 0x1dfc10487cf8032 0xba43b681d5036a) (w 0x1bea3bfc7b105de 0x70e29385250386 0x1dfa37dc50b0a65 0x7ac0da477f850e)) (q (w 0x60406841f783ee 0x1e76104879c81a3 0x81c05e82b5045d 0x143c29240bd89ea) (w 0x1f4604c836c8f63 0xdb23e9c3b10621 0x155437d47d58136 0x16402580688faf)))) (q (q (q (w 0x1f6e153852c8fb3 0xbda13ac58b04e9 0x3fc1b88321002e 0x2fc3bc40178132) (w 0x1de62aa86c48b17 0x1e9a3eec5510b81 0xadc17387df8506 0xcc421947e18aba)) (q (w 0xa1c37e432d865a 0x1f8e24184a28663 0x19323f2c2870e69 0x149232dc65b0ad2) (w 0x14d23f3c21d097e 0xd743e847e98906 0x1fae0c782348fa3 0x10723f6c47502f9))) (q (q (w 0xc741e2441d82d2 0x12242e047ef86de 0xa4423a86c48fe3 0x1af62a886bc8fe7) (w 0x1fd6243818f087d 0x1e9a3fbc5510fe5 0x13bc15b87e103f2 0xacc17347e18aba)) (q (w 0x1fee15a82e68ff3 0x1e9a068c4df01a1 0x1b5a3d3c55d0562 0x15740fc81ed0562) (w 0xa1404c86fc8daf 0x1ffe24b85228ffb 0xdb41b7831d05ed 0x200e00280891003))))) (q (q (q (q (w 0x5f2402c50f0a45 0x148a39fc7350e7e 0x6d438f880788ea 0x202e28385a69013) (w 0x1cfa406c3cf0a7e 0x100e0e384030ece 0x6d22bec57d0b6d 0xac20f6c1f903da)) (q (w 0x12fc10d41f98fe6 0x1cfe0f7806e8b6f 0x14aa3e7c7cf0431 0x14aa361c3fd0d86) (w 0x13407f47f38a0e 0x11cc1df86aa901f 0x7bc02e806e9023 0x122c16585309027))) (q (q (w 0x26439e8218902b 0x54262821c902f 0x138c2ab84fa9033 0xda61b4821c89f7) (w 0x148c3e787ed042d 0xbda40dc4b30972 0xcb41ff481d863e 0xcac1948432865b)) (q (w 0x60c1164329865a 0xcb61f283808657 0x12ac40fc70709f1 0x20861fe85a70b52) (w 0xbc19c837f0605 0x208e03d80ee86ff 0x1bc038800d00a5 0x157c0df82b0801b)))) (q (q (q (w 0x20962778742837f 0x1482413c3b706e5 0x7b4083482988da 0x20ae3ca827b0eca) (w 0x352192c4f30649 0x120c36b482d816a 0x156438546d789d6 0x12c411184368ab3)) (q (w 0x12b42d9837706f2 0x8c401180d68447 0xff42dc837a86ef 0xe9c1388820886f) (w 0x125c3bc44b1899a 0x1d0c245876505ce 0xf3c2838756892f 0x141c2bd85d88b73))) (q (q (w 0x15ee1d382710d36 0x20aa385c5550e85 0xec06d482b8ad2 0x20c622b8500905f) (w 0xe14419c3390609 0x1eb415882e8906b 0x20e61ce8436906f 0x36a3a3c01d0e8d)) (q (w 0x10da41dc0d50042 0x1baa41ec5a7095e 0x10d40be483f8aba 0x129c29648418436) (w 0x5dc214484389f2 0x117427e484588e2 0x1740e98068908f 0x212626d869a80d3)))))))) (q (q (q (q (q (q (q (w 0x223afc1e10ebd 0x125a425c0b70176 0xb40c9449783f2 0x213e14a83fc909b) (w 0x10ce1bc859f0865 0x14d4299875f0e51 0x10d43a3459f8baa 0x21460e981928e8f)) (q (w 0x1ce2082c1610209 0xd6421b4853851e 0xdac00d836c86b3 0x864105874a90ab) (w 0x122c29a4857843e 0xf34090843690b3 0x21761a9840c90b7 0x14ba42fc171043d))) (q (q (w 0xfaa430c4eb0906 0xf7c29a43eb86ba 0x1642432c48910c7 0x52406a486784de) (w 0x21ae278838690d3 0x14d2436c28d0a4d 0xe1a437c48907da 0xfca438c3850672)) (q (w 0x34a439c3870672 0xdba0a3c1470082 0xdb243ac36d063a 0xbfc1be47ef8fde) (w 0x141c2a082a090ef 0xe0401783848543 0x21e601683868a83 0x1ab243dc0390351)))) (q (q (q (w 0x46c1fe46ad811a 0x7fc252487d873a 0x82c1b2807e90ff 0xbb203fc0a90102) (w 0x20120ecc1a503b2 0x7f4177480588da 0xf5c288839a83fb 0xcd419b85349103)) (q (w 0xdac25e85209107 0x150218dc3170636 0x123424e488586c6 0x22260ca8464910f) (w 0xe02445c3cd07f9 0xc3c1ca888d860a 0x1282447c875078a 0x24c37648919106))) (q (q (w 0x224e04087848ddb 0x14821bbc0b106ed 0x2256285846d0aa2 0x13f22a7c54f09fd) (w 0xadc11544fd8ac2 0x22661db836a912f 0x86a44dc18b0461 0x6c06b489d8126)) (q (w 0xc341f9401b8026 0x228627a8758913f 0x228e274856f09fd 0x13f2452c0930661) (w 0xf7c3f844fd88ae 0x13bc16482348fe3 0x22a60b885cc914f 0x1ca439e82c30f39))))) (q (q (q (q (w 0x13407c479d836a 0x82410b48ab877a 0x79436448ad82e2 0x22be279822c8d93) (w 0x1112458c4eb0879 0x1722459c48309d6 0x4ac2f248b5882a 0x4ec38e48b7827a)) (q (w 0x20962ea88248e3b 0x14840e682610369 0xe341fe48b98a4a 0x2b403148bb8a9a) (w 0x18e032822b004e 0x19600c800f0345 0xcb627683630659 0x169a45ac4551169))) (q (q (w 0x175a45ec3a704de 0xacc19548bf811e 0xb4616885a29183 0x69a152c09b0549) (w 0x1c0a2d1c16f001e 0x1ec06148c38566 0x1b041bd48c58312 0x231e262821a8d83)) (q (w 0x1d0a464c14905d1 0xbda465c48309d6 0x12e444e48cd8006 0xf2c29548cf8a02) (w 0x9dc456452b8a0e 0x1cec158879091a3 0x1c3a41bc8370f5a 0xcec18148d3856e)))) (q (q (q (w 0x222a46ac5c9087e 0x1394418488b824a 0x235e19a84109063 0x8aa207c353081d) (w 0x236e06c88d985be 0x153a465c5511195 0x156c3e6454f89c6 0xc6618c831a8f9b)) (q (w 0x166218dc1571155 0x142c39945998762 0x16e629f85b88e67 0x20da295c53f0a55) (w 0x15740fc48378aba 0x7660f281d883f3 0x12c2082c56b0209 0x137c11144b18a92))) (q (q (w 0x137e29f857a8447 0x1b022bdc4ef0b3d 0x1324410459f89b6 0x125e2ae84968d83) (w 0xfc61f8830f07e9 0xfd622084b50889 0x342220c2590c65 0xd8440140d1889a)) (q (w 0x113626d852a888b 0x1b0226fc4d109bd 0x13a4201452b8a92 0x113c22886868807) (w 0xc7419080fc889f 0xc860b587e481fb 0x26414987810ded 0x1eac31946878786)))))) (q (q (q (q (q (w 0x1bde2ad885c8d83 0x22723d5c31f0a4d 0x12dc25c87b30e8e 0x1f0a3a3c09309fe) (w 0x108c17b480388c6 0x1ecc43a8821803a 0xe4004485d8126 0x142c27784c69157)) (q (w 0x11d4148852691bb 0x2386228863a91bf 0x36a417c08f105d 0x61c44748e382be) (w 0xb842bb81a30e76 0x36c42a80d70292 0x81c25c803f0006 0x5bc10f8285050e))) (q (q (w 0x61e15284c50126 0x16fa447c6c905d9 0xf141b848e5874e 0x23a617b837091cf) (w 0x23ae1e783cd0cfd 0x23ac31183cb0c59 0xc341ca88e88c47 0xbdc47348eb87de)) (q (w 0x135c26c865091cf 0x189c052843689b3 0x12a426586550cf6 0xff42d4870709f2) (w 0x1964270867c8b53 0xc3c47344e189b2 0xaa438846278616 0xfba33dc0a507a6)))) (q (q (q (w 0x14c4299835f0926 0x189c4754493898e 0x12f426084928c4f 0xa1414387df0c4e) (w 0x6140d144938e76 0x13fc25b885c8c4f 0xb8417181a90346 0x1f7e26288008cfb)) (q (w 0x24c42f88e78432 0x36c33e867491d7 0x23ac049819b033e 0x21ec004419b830e) (w 0x67406d467d830e 0x111433e487b85c2 0x19f6049887b02e2 0xb443dc4450011))) (q (q (w 0x66c33e819901ae 0x61c475809302e2 0x1b2431381b48337 0x189e10580090072) (w 0xa0c13b819b0436 0x66e0c3809311d6 0x86c14182770c4d 0x189e0c38093043e)) (q (w 0xb40b8818710f5 0x24c313819901ae 0x61c04988e68333 0x188a473c62702e2) (w 0x12f425b83c70a66 0x17461c685d091d7 0x150c2a484930d29 0xd5c475866d0ba2))))) (q (q (q (q (w 0x2cc270885d096e 0x13dc33781870162 0x66c143868b0426 0xb5c0a4844902e2) (w 0x35c04f80db05c6 0x664473867d033e 0x5c443d80930c4e 0x182a0c3c1870c4e)) (q (w 0x178a0ccc5e50266 0x6660cc81210252 0x102a0cdc38d0cd9 0xef4206421391ae) (w 0x1e142224493869e 0x941c145d18112 0x13041b843838042 0x189e1ca83ee8983))) (q (q (w 0x19f601c81890351 0x92c3c2c4630c65 0x21ee2b0880290bb 0xfca125c24b0c65) (w 0xec443943f3872a 0x235e34f823090e7 0x10540c58455087d 0x1b4411b864e91cf)) (q (w 0x8de127867510ba 0x143c11881830369 0xc2242ec4b3097e 0x1b942f940018002) (w 0x65440d84968613 0xa1c2aa81f90612 0xa1c28585550f5e 0x17ce254881e8613)))) (q (q (q (w 0xd9427a80b90709 0x1eae18e87aa870b 0x692385c6d90e15 0x148240fc1a90022) (w 0x94431948eb897e 0x228605a88a084a3 0x8ac37781830dbd 0x23b62ea85388dbf)) (q (w 0x239a44dc4f31135 0x9418148e789e6 0x23c626287b291df 0x24c41d821910ae) (w 0x36403a80da91e7 0x8b4426822e91eb 0x23de04888e2909b 0x14c247cc09101b5))) (q (q (w 0x7c31948fb89d6 0x23fe04180d491fb 0x2406054808301ad 0x2262481c3b90819) (w 0xd7442a489986ba 0x2b41154905876e 0x2426103822c920f 0x6ee0dd81bd0831)) (q (w 0x21e2485c1d10b29 0xc418248798062 0x146628385188063 0xfea240c39f0901) (w 0x23406a490d8796 0xd601a80d8921f 0x5ea015c02b0609 0x2dc070417b8032))))))) (q (q (q (q (q (q (w 0xc0a070c361041e 0xa742c34911805e 0xad417642a38546 0x244e04880d68b0f) (w 0x64a48ac153121d 0xb2408c802903b6 0x229e1f18145114e 0x14d248bc3e30ded)) (q (w 0x246e16489198ab6 0x189248ec53d0fe5 0x16d4310491f8b6a 0x22c38049218c9e) (w 0x247e48f86528e03 0x17d430383090c11 0x181e0c884428613 0x8bc2cdc2ad0b35))) (q (q (w 0x1f9c233841c9247 0x81c384441d8a4e 0x142628487da8fcf 0x19323edc4ef0469) (w 0x1972492c60f051a 0xcc634a864b0662 0x249e2b385690cc5 0x1f5e27782b70fad)) (q (w 0x17fa494c0b10011 0x12ec213491f923e 0x57c0df82e89257 0x17fc0a785f0837f) (w 0x247c34246bb8d76 0x2ec115491f8c86 0x182c2da8618925b 0x160c13a492f8c1e)))) (q (q (q (w 0x103e0b0840e84eb 0xac22c1c4591165 0x22ce17482ef03e2 0x117c0b684710851) (w 0xabc36482e49263 0x24d613d86c89267 0x186c0a486eb1166 0x7e437249378aaa)) (q (w 0x9ec158888e9273 0x22ce2aa88b30516 0x24e614385551271 0xbbc17482ad0d91) (w 0x1d9436481069277 0x1f02083c93b04f6 0xb2c42c4815902a 0x86449fc71f127b))) (q (q (w 0x142c3fb88150972 0x8b408488c4902b 0x1b7c0da820d04d2 0x4dc2f1410989de) (w 0x20562a88814918b 0x36a20dc4130835 0x90c2fb49418082 0x24fc35e494384b6)) (q (w 0x175419546bd8aa2 0x175439e86e68657 0x62438446e7858e 0x1bce05886f28e13) (w 0x24fe0f481f50369 0x6d24a2c1710e69 0x161a4a3c2c5057e 0xc242fc4587926a))))) (q (q (q (q (w 0x7940f88108926b 0xfba084c2b705ce 0x252637d8743067e 0xc4236fc5d50dbd) (w 0x224a5c3e707da 0x25362f78085012a 0x226a384c2070e11 0x7d424e494f841e)) (q (w 0x226a4a8c4590906 0x130c2e44953840e 0x38c49945c99136 0xb14425822a81c7) (w 0x1f2c37e871f0306 0x25560c4892c9267 0x1ba22c3c5871275 0x6d23c0c2870f02))) (q (q (w 0x240c1807704d2 0x251c42e89550456 0x81c39a87cf02d6 0x251c38140779266) (w 0x1de03b82910e3e 0x9a62b5814f0b0d 0x2ae01c80ab01a5 0x232417781f1055d)) (q (w 0x6a422f817e83e3 0x13cc3df45878346 0x232601f800890bb 0x1c0a483c947120d) (w 0x7540d14957858a 0xd2420649598e3e 0x15cc390440d8ace 0x251c39881b48e43)))) (q (q (q (w 0x172622c85c88e63 0x20a422f846d1255 0x207c0bf81a49257 0x1e4c0f2828882ff) (w 0x52c06a47939276 0x484406495b815a 0x10d44918578901b 0x6f413a495d840e)) (q (w 0x230439d41bd83a2 0x85610a895884eb 0x9d2401c56d1005 0x23bc0d44275840e) (w 0x23be22d872a9183 0x10424acc16d08f1 0xf84188495f86a6 0x258e1f0840c92c3))) (q (q (w 0x259628684730621 0x10a23ecc0370fb1 0x6d24b3c46d08be 0x1c7c45687b708f2) (w 0x11e60d381ab03a6 0x87a456c03f1155 0x11e2045c08b0e7a 0x1584281447982e2)) (q (w 0x5ac0da496988c6 0x25ae10c821f0412 0x1e4a0f9c1f30fb1 0x22b423c479382b2) (w 0x230223cc89308be 0x83434f833b127e 0x17260c5889b0b92 0x136c1e882fb0865)))))) (q (q (q (q (q (w 0xd1e09e834687a3 0x8d2219c4ab0b4d 0xd3c20844ab858a 0x54c14482ee8fb3) (w 0xbf417d80009127 0x1bcc16e867c8003 0x1244165874285bb 0xabc44742fb89d6)) (q (w 0x5240f8828b04f6 0x70e0f281c283e3 0x11d417ec59b05cd 0x142c084449183fe) (w 0xa042924109820e 0x14c419f86fa8503 0x1d4118433f8a16 0x1594143881a8cfb))) (q (q (w 0x223e23a82b08e87 0x148c1738475055d 0x25b604f837a9183 0x22ba4b7c2530c65) (w 0x1b240d44971841a 0x1a36470868c92e7 0x256436487370349 0x1cde20a88d102e2)) (q (w 0x62c190859b115d 0xc842cd48e1840e 0x25d601080428643 0x70c1754977903e) (w 0x5fe0c1817e8387 0x2542175c80503d9 0x11d40da495188ea 0x143c3fa852712f3)))) (q (q (q (w 0x235a4bdc5250976 0x123424d48d789e6 0x25fe096861292fb 0x12ec28787f50369) (w 0x260e0ab80709303 0x12aa4c2c261052d 0x54406944ab831e 0x12ae27984aa82a3)) (q (w 0x22fa4c3c2070549 0x154c3f848bf840e 0x1fc6269891c8aa7 0x1fd248bc14d122d) (w 0xe3c44547f589e6 0x23b627788ec9117 0x234a390c1590e41 0x136c33d48d38aba))) (q (q (w 0x6fe2af81be8cf7 0x1cda248c5690921 0x50c071445588aa 0x4262aa810881c7) (w 0x1520a1c4590b91 0x13642d44055823a 0x864262836c89b3 0xa4e14980990786)) (q (w 0x140c20f885505ed 0x148425b836b063e 0x158c27f84b3076e 0x7ce0a081f2863f) (w 0x202220fc4e509f9 0x143c4bc44e58586 0x259a27ec5250a4e 0x107c323452182e2))))) (q (q (q (q (w 0x158e1ec89608abf 0x22d40a1833b1221 0x1e3439845a991ce 0xf8c35e45c9928e) (w 0xbec27288ca8e63 0x45217dc5510a16 0x4ec2f744e581ca 0x60c0d44737826a)) (q (w 0x1bf413f871f127e 0x22d638f896a8f1b 0x18e22e3c5c70c65 0x113e22786370896) (w 0x18de3fb85d51195 0x12d625a84c3045d 0x154446589510ba9 0x191422586468c73))) (q (q (w 0xbee17d861c8c8b 0x1fde300844b0c05 0x1ec638f87b10369 0x239e338844b0ce5) (w 0x92c31982570be9 0xec41df83108497 0x197c2b2872a9223 0x21b2125c24b08ae)) (q (w 0x641b944578786 0x92e12582508033 0x1a8e28586a30d55 0x3fa197c32f1215) (w 0x46204bc047012e 0xf861f0811980be 0x6d222dc45b0f85 0x11f42cf41d583aa)))) (q (q (q (w 0x16941fa84ad0d62 0xf2c3a783ff05f2 0x1d3e43d86688e57 0x1d3c126855f0c91) (w 0x23ba2afc24b085e 0x92c2af86590ac2 0x62c27988d48abf 0x116e2b2845a8e9f)) (q (w 0xdbc009874b0345 0x131410686c900ca 0x1e8c11680b71096 0x62c27986f5056a) (w 0x7fc24884a480cb 0x424349872b068a 0x124622d818b06ea 0x5fc01b84150e9d))) (q (q (w 0x1d94170816512e6 0x1244146828b04f6 0x194340818b020e 0x11642b4837508b6) (w 0x19431580a1024a 0x19622d8681071e 0x16a4145817f0ec9 0xedc279897b03fe)) (q (w 0xdd403284590ad6 0x19642b288ee80cb 0x196125855f00ca 0x19020bfc31705ed) (w 0x196032824b84aa 0xa6c22384c3115d 0x167c34e82f908fa 0x12b4358837b06f2))))))))) (q (q (q (q (q (q (q (q (w 0x1942fd431789e6 0x1d3222dc24900cb 0x8ec0324087810e 0x116c20f864880cb) (w 0xa02032c5fb00ca 0xbcc188423b8786 0xbce26d87108503 0x222a20fc0a30e89)) (q (w 0xc341f7445b873a 0x29c4a7430d8616 0x157e02c806a8923 0x16642b2c34f0621) (w 0x159c1db84110426 0x10462cd85968427 0x140a11cc2390c65 0xcd425045678e8e))) (q (q (w 0x1de444782e68b2f 0x1adc36c85348b3f 0x2044188891107ce 0xa5a2d4c2bd10de) (w 0xe6c351852501ce 0x14cc18884b70762 0x252c49e823b10de 0xfba073c50b1022)) (q (w 0x14d41d8851f1122 0xdac42a881c8477 0x12dc11d88950d56 0xb5c3b2870b0916) (w 0x8ee0ff88b30b3e 0x16a41fc837512de 0x215438a86de87df 0x167e1d8835f0d46)))) (q (q (q (w 0x170428f81c10b2d 0x252424488b90baa 0x165e277850b0622 0x167e2cf82530c61) (w 0xb1c23a85970d89 0x17e42cf89490baa 0x20441fc837504aa 0x8f41f7864d09de)) (q (w 0x165c16480e68b2f 0x84411e83ef0c9a 0x14ec33a854d01cf 0x161c04188aa8b2f) (w 0x19e22cfc85506da 0x8f432e46318a86 0x165c31886748c93 0x1a4c2a386688b2f))) (q (q (w 0x15342a1866a8c63 0x9242fa46318c62 0x1aae12489348d3b 0x8ee123823b0c5d) (w 0x6d424588250c7a 0x9ee143828b04f6 0x8ee1ba83f90475 0x8ec317c9391035)) (q (w 0x142c3d782b11292 0x1de423a86b70762 0x8ee1ba83f904f6 0x1ebc277862f0c79) (w 0xac44a4462f8a16 0xec423a823b0c5e 0xdd413d86b70ef2 0x165c29d823b87f2))))) (q (q (q (q (w 0x61c124860884f7 0x91c31d462f87f2 0x18be325862f0d6f 0xb9c190825d0c75) (w 0x22940b286090406 0xa1c317865d0d9e 0x14ec13d864b0d0e 0x197c2a1859707f2)) (q (w 0x5ac10b427b8a9a 0xda61b4842c8c77 0x230415784bf0c75 0x1b6614381ff0dca) (w 0x1ade2d4864b0d6e 0x1b7e3b682eb02f9 0xcc43f287fb0136 0xa1c36c86b70cba))) (q (q (w 0x14ec28a85a90c96 0xcc613d85430b2e 0x202418882c310dd 0x252c35e893d0762) (w 0x18fc318850b1022 0x14ec2a6827b0662 0x206c19f427b8b2e 0x9ee13d86748587)) (q (w 0x1b7a02dc02500b5 0x1f9410387fb0f9e 0xb32198c2870db2 0x193a166c1af0362) (w 0x14ec32086dd0472 0xcfe13d896904f6 0x20a4495850d0501 0x9ec2a786788a9b)))) (q (q (q (w 0x13fc3b587428a9f 0x153c2a3865f050e 0x25a429d833f04f6 0x57c109427b84f6) (w 0x151e12a8609067f 0x5ee216817b06e1 0x197a216c3d710c1 0xb0c18845458a8a)) (q (w 0xa1c35f81f90762 0x96433141f99022 0x7e6340863503f2 0x81c3f287cf02f9) (w 0x24c10c42c3850e 0x165e13d866e8a9f 0x18d62f886bb12c5 0x12f4143879b0839))) (q (q (w 0x23f42cb441d8dd2 0x13f63b284fc8d6f 0x6d235dc2490ca5 0x143c4ac893f110e) (w 0x143e22f846d0976 0x122c15d86a70a69 0x1a9e1db84fd1022 0xa1c37489650f3d)) (q (w 0x1a9c2a3864b0d7b 0xaec4314547876e 0x13f42a3848d0cf2 0x1a7215dc53b076e) (w 0x17da2a3c23d067e 0x161a34ec33f04aa 0x60c381876f12ea 0x7fc13481050b36)))))) (q (q (q (q (q (w 0x1a7431e4105835e 0xedc27e81050a8e 0x9a629d8375067e 0xedc35e86b70b2e) (w 0x17ea2a3c5970a76 0x16bc20c43918722 0x132c1e984130446 0x92430086350c06)) (q (w 0x67c01982f90c9e 0x26c10b800902d2 0x31425f81df0112 0x1b943fc87810e5a) (w 0x9a414386d90dd2 0x119c22484590722 0xd2424684a10946 0xdd427e82bb0a8e))) (q (q (w 0x7fc1db827b0a76 0x19d42cb833f0d6e 0xd7c13188808067 0x1b1c3518311052e) (w 0x192c10981551022 0x31611e83b70bea 0x101a0aac8110621 0x55418883f7069e)) (q (w 0xedc109814b0b32 0xc441eb86fa8297 0x204435184ef0baa 0x52c1db86090bee) (w 0x18fa062c375018a 0x14ec062825504b6 0x1404488e8818b 0xc441af888101d2)))) (q (q (q (w 0x6cc34388110e62 0x19e41db88df0f62 0x3162a2853b018a 0x3cc18388cd06e1) (w 0x22e40ef89850686 0x12dc2758535081a 0x154c24486a307be 0xc2c1db850b0d8e)) (q (w 0x3a61ba86790692 0x209c26282a505ed 0x3ce1db86b90126 0x16e1a1805b060d) (w 0x14d4206816303be 0xc3c18583df0e62 0x237c3d8848d0692 0x123425184590cf2))) (q (q (w 0xd241ba87b103d2 0x3a434380f311be 0x3142a2830b076e 0x1adc2cb86750a76) (w 0x18402d40338066 0x153202dc30f0616 0xedc01988290a1e 0xce29d86b70b2e)) (q (w 0x1282030c0750139 0xc7c2cb40c5892a 0x57c41540338066 0x3ce0fc864281d3) (w 0x3cc0a5c5a90475 0x3ce32f84f712de 0x3ca0aac38d0cdd 0x56c41540f38882))))) (q (q (q (q (w 0x18b422d8308833f 0xb0c19888a511be 0x170c2d5862f0cba 0x19ac346864b09f2) (w 0x7e626b80330a2a 0x24c20e887d0efd 0x88e12386328427 0xff444581210bdd)) (q (w 0x1a1c10988df073a 0x1904310865f0586 0x16f42d880330c9e 0x114427c85c30b56) (w 0x7e41e582230c66 0x554079896f0996 0x197a079c03309ae 0x3cc32786410662))) (q (q (w 0x1104337896f0446 0x52c32f40f38ce2 0x39c0a541f98422 0x1fe40bb81b48297) (w 0x197440282eb0fca 0x7e4335862f050e 0x72c00642138422 0x1c54491400d80de)) (q (w 0x5ec128874105ea 0x5ee319828b050e 0x237c1dd88bf0e29 0x5ec31f84050bf2) (w 0x23ac25984bb097a 0x18cc23688290daa 0x72e143864082f7 0x84c325423b92de)))) (q (q (q (w 0xff414d82948427 0x20ac0f6811b05ce 0x17da128c6330e82 0x153c0bb81ed05fa) (w 0x84c1e5825106d2 0x1b1425d84bf0a0a 0xcc11d87af100a 0x91c1c6846d09ae)) (q (w 0x18cc12e817b073a 0x3cc32f84f712de 0x6d2079c66f0882 0x17c08b417b83de) (w 0x7ac0ad82ec80bf 0x66449285ef0b36 0xa340808121024a 0x1e8a080c7650516))) (q (q (w 0xd5c4b641eb815a 0x84e478854e83df 0x8ee04980ad12b9 0x5e00b881901fd) (w 0x94645d834707f5 0x197a134c47d093d 0xe8445d427b8ad2 0x9ec07942958792)) (q (w 0x13f213dc44107f2 0xd141ce84a3090e 0xa5e2b483ff07fa 0xaee33c856907dd) (w 0x4040f881070c39 0x662080c11b05a6 0x46c0f8810103fa 0x39e073866a8203))))))) (q (q (q (q (q (q (w 0x197a0fec9210c81 0x2340a342c3849e 0x193c05685e90c22 0xbe638a80d685d7) (w 0x17a4308804102a1 0x1884056814682a3 0x21fa0a3c64f0bd2 0x15a408042fd8ad2)) (q (w 0x4062b481ff0e32 0x117c23682fd0cbd 0x13c0044307868a 0x3fc07d808701c6) (w 0x1844046828d0156 0xf0c308404f8c42 0x51c37a87c88157 0x4cc327865f0c42))) (q (q (w 0x11c38a40e38242 0x54407f864f0bd2 0x4a4308808d051a 0x197c07180ab009e) (w 0x15a40f8404f8236 0x1992055c1870c36 0x61c32040e3830e 0xfe4094c65f01f7)) (q (w 0x90c11e815184f6 0x8f41218128851b 0x7bc2cf430987f2 0x7fc0c182b30456) (w 0x193c2b484fd035e 0x12b4108828d04f6 0x16ac1fe839d0b76 0x54426684f90b86)))) (q (q (q (w 0x197c019838d09ae 0x7be265867082a3 0xca428481b905a9 0x19e4310829b0826) (w 0x8ac14a81690ce6 0x227444d80dd120e 0x60c308826b0e2a 0x261c10381af039e)) (q (w 0x193c45a82930dfa 0xa3433886410d9a 0x1ac42d98151049e 0x16f42d885c50b1e) (w 0x7bc27c85c30b56 0xcc26b838d04f6 0x16ec0f784f88373 0xe3426b80330372))) (q (q (w 0x1b34454864e8373 0x54412781b90c82 0x18820a8c27b051a 0x4ac09a813d05d6) (w 0x9ec0a88309009e 0x61c49b864a809f 0x18743eb861e82a3 0x7be2aa81f08373)) (q (w 0xf2c2a882bb01cd 0x24c40a40e7809e 0x39c0a8863f0c3e 0xf2c1e3827b07f2) (w 0x39e121804f079a 0x19e20a8c2930c21 0x39e02783cb01ce 0x93c0dc81ef0cbd))))) (q (q (q (q (w 0x13c1e383cd01ce 0x13c1e681fd04f6 0x13c1e5867901ce 0x145411e86aa809f) (w 0x250a073c529009e 0x39e02780e70442 0x176a0dcc5690db1 0x135c33d837b0be6)) (q (w 0x177442141ef814a 0x7bc25685a10b76 0x6e437285f10536 0xa1c26b80330ad2) (w 0x18241e5823d0bea 0x13c13d838d0bf2 0x8844a1824901ce 0x13c2fd40e7809e))) (q (q (w 0x7f608d882a83df 0x81c148832b0e3d 0x1754457428d89de 0x190412a81ee8527) (w 0xb5649c864c852b 0x14941b3841711b9 0x81c1468219128a 0xb56285855105aa)) (q (w 0x7bc073827b04b6 0xc42175c42f052a 0x14340f0847300b6 0x1ba427e88df0a4e) (w 0x16e14386e503fe 0x1364188850f0f5d 0x16c1ce83b1077e 0x59414d857f068a)))) (q (q (q (w 0x1a1c37283f1083e 0x196c14381b90d96 0xdd428a865d0c9a 0x9ec1c683f90066) (w 0xa540f780e7009e 0xc842b486e480b7 0x1dc30f431f850e 0x197a03bc09f0142)) (q (w 0x9ec14a8321863e 0x1da02dc42f00b6 0xbac02d4077863e 0x1b8a02dc1ef04b6) (w 0x19ac4c389330dea 0xbae16a86230cba 0x10bc02d83cb04b6 0xdd413d80e7052a))) (q (q (w 0x96c326405b83de 0x7fc22c82968653 0x132c27c85c30b56 0x135c01984550caa) (w 0x195c14a827b071a 0x39c194805b01ce 0xbec32e432983de 0x195c19483cb079a)) (q (w 0xbee02d829501ce 0x199a16ac63705a9 0x78c2964329863e 0x16ec27c84a70952) (w 0x22bc335829b062e 0x1dc194818b11c2 0xe3426b803305aa 0x9ec02d81ef01ce)))))) (q (q (q (q (q (w 0xa4a03bc295040e 0x1cd4333875502d6 0x81c0ca828d0212 0x7bc12d80768213) (w 0x2384335407785f6 0xf2c12d82eb0212 0x9ec1ba82fb00ee 0xa540f780e7009e)) (q (w 0x196c0e1404f80b6 0x21c00481f3055e 0x18742f383c3012e 0x1454326860f124a) (w 0x4ec08d80e704f6 0x13c09c8125025e 0x7f432f405b83de 0x16c0f7804f0276))) (q (q (w 0x16e2a8814a809f 0x191203bc2bb0c95 0x29411e857f060e 0x13c217827b0552) (w 0x9ec0f8864f0c42 0x16c03b85fb0ad2 0x19430140778cbe 0x8f432340878066)) (q (w 0x192432540978cae 0x19ec11e80aa81cf 0x9ec1c683f90066 0x12b435880e70c9e) (w 0x188c04b82970b4a 0xdd40ff856903e2 0x13c224838d0066 0x1dc02d827b010e)))) (q (q (q (w 0x1de11e812880b7 0x16c31f823d0c99 0x7e202dc3150496 0x38c30040878aa2) (w 0x17e414387b6812f 0x25c23c81710a42 0x2ae23c85fa812f 0x25c05582430ca9)) (q (w 0x13c225827b07f2 0x2ae124864e812f 0x38e02d8097812e 0x39e30181870ccd) (w 0xfe4084c1290bf5 0x4a602d821104f6 0x169425686b105e5 0xf2c20f82970536))) (q (q (w 0xa1c0dc81ff0dca 0x193432d865d0cae 0x145404381290492 0x112413d838d0066) (w 0x90c071805b009e 0x112c332405b8c9e 0x8f432240878cce 0x1dc2fd40e3809e)) (q (w 0x115a03bc27b07f2 0x4bc32f86110ad2 0x1de071846d00ee 0x1dc04b824901cd) (w 0x193c02d827b07f2 0xcc184806480ef 0x42204bc07704f6 0x25c071c3f90422))))) (q (q (q (q (w 0x404326409784f6 0xcc0718065012e 0x25e03b805b04f6 0x92432681b90c39) (w 0x25c0658065024a 0x16c13d803300ee 0x4d40a8831500ef 0x13a02dc05b00ee)) (q (w 0xefc1aa407791ce 0x67c24e83370a9a 0x11b40ff856905fa 0x9ec1fc80770cbe) (w 0x25e02d804f0892 0x1fdc18f82550c89 0x16c027827b010e 0xcdc1884087812e))) (q (q (w 0xbf424e85990632 0x197c23681ff0ad2 0x13c13d80870892 0x207c0ff865e810f) (w 0x11240a180b10012 0xdb204bc4910316 0x192071c3610112 0xcc1ba80970642)) (q (w 0x9ec02d8087009e 0x194127864080cb 0x24fc0c181a4810f 0x5c44a2827f0e3e) (w 0x112413d8077010e 0x1ffa03bc05b009e 0x1e3410a89810932 0x843b383f50352)))) (q (q (q (w 0x13cc00480bb005e 0x81c45789530c72 0x21c4c385d10316 0x194169804f0892) (w 0x13e13d805b00ee 0x16e4b982ad12e1 0x3ca032c33f0cbd 0x1de027892711fa)) (q (w 0x1da043c04f0cdd 0x91c32940778882 0x39e05d8234812f 0x19604380650bf5) (w 0x190a079c31f0d75 0x1dc33180f304aa 0x18f2079c04f00ca 0xc7c3274101820a))) (q (q (w 0x32c1ba82490202 0x1dc032825509fa 0x13c49380f3076e 0x196121804f8cbe) (w 0x261c25b83770ef5 0x190436686b9040e 0x1dc1db864f049e 0x19404385fb009e)) (q (w 0x39a027c04f04b6 0x13cc48440658322 0x13c33a40778316 0x39e1c785fa810f) (w 0x1fd421e87230369 0x23ec25d85110a26 0xadc2ae84830dae 0x406018822a81e7)))))))) (q (q (q (q (q (q (q (w 0xe02084c09b0bad 0x1d7c250412986ba 0x52e0cb82e68273 0x19320a8c2710b4d) (w 0x17920cbc25b0492 0x16620cfc1370246 0x41427e41b98ad6 0x23f41db856b063e)) (q (w 0x241404e80de820b 0x1eac188409d86ba 0xe1411783db05ae 0x41c04e820f0172) (w 0x13d444c831f0f26 0x23f40dc856b020a 0x207c02181a8813b 0x37e19d84a08087))) (q (q (w 0x272082c4d30cfd 0xc060409d81d2 0xcc29f86908183 0x123c17f88b081d3) (w 0x6e62628874820f 0x1d220e1c1330961 0x8620f1c1790f72 0x844135826f0c1a)) (q (w 0x7c603a80c283df 0x2d44508833070d 0xbda0fcc35d09ea 0xccc18241fd90ea) (w 0x9be1ee8758842b 0x9c61ea83ab0815 0x1cd213dc3b90fa1 0x81c13a822d0296)))) (q (q (q (w 0xba437f82ee8297 0xa3613a8944850f 0x1502149c3db0a81 0xb43d0429587aa) (w 0x1c2214bc2070b3a 0x81c44e42bb8162 0x21d4410836e85ab 0xbce22884f885d7)) (q (w 0x620fec1fd0f65 0x11bc2134019803a 0xed41d5831085f7 0xe1c01081a885fb) (w 0x13c422c8301031a 0xc1e1da87d8831b 0x3da184c6230a55 0x3ba18ac07500f6))) (q (q (w 0x7fc0d240ef872e 0xc661d9836c862f 0xe1a190c55b0fc5 0xf2c40540a98152) (w 0x18341b643298a7e 0x140a195c39d074e 0x5744af433188c2 0x1860308800867f)) (q (w 0x15e0a980571125 0xc1619688850609 0x2182196c4f10251 0x1a841be43438aba) (w 0x227a19bc3370666 0x13b43ee43478616 0x1fc21a4c48907d2 0x173c3588517037a))))) (q (q (q (q (w 0x16fc2de85bb04be 0x134c28384f90f2e 0xd9e30680d2837b 0x21aa1b4c4ed0f4d) (w 0x2e411843718602 0x1e621bec4f5041e 0xe447e43818122 0x56c10180728763)) (q (w 0xece22f849e80e7 0xff409d812f0379 0x132427c85c30b56 0x6f62a184d30726) (w 0x132428c43b7874e 0xefe2ae87e88777 0x17021e1c5511021 0x142c29988b903c2))) (q (q (w 0x13440a841e18aa2 0x54628383a70a7e 0x75215cc0af0571 0x8d20e0c2610382) (w 0x62c34f83f506fe 0x4120eac4f308b2 0x4d445e41058b26 0x98613086fc86ff)) (q (w 0x1e4130807d0801 0x99c3d486fc80f3 0x13cc03c84c704ca 0x85a03cc207082a) (w 0x6d40bb8429039a 0x1e41038415031e 0x63c103867c831f 0x73410e426189e6)))) (q (q (q (w 0x6d2132c1770852 0x10fc13082650ebe 0x10542798079031e 0xbec1884079840e) (w 0x99c263835f0502 0x10ec181802f046a 0x1fd442281b5040e 0x63e24284f3082a)) (q (w 0x22130c7490011 0x6440bcc26102f2 0x1e40c7844304c3 0x10fa0c7c4f3082a) (w 0x13cc03c841504c2 0x1e40bc418f831e 0xc043034079882a 0x10540c7807909e6))) (q (q (w 0x5e61a8898280f3 0x19203cc45300f1 0x1cec39c406589e6 0x13c336418f8b36) (w 0x996091860a84c3 0x15e2133c0b10649 0xbee10384350dde 0xc062f581270c49)) (q (w 0x8ea181c20d0dfd 0x55c37b423b8b6a 0x9be276826e82af 0x19d2082c4f70209) (w 0xa0c31d43ef82aa 0x5360a683e087e3 0xa520f1c09b03c5 0xd94054429586c6)))))) (q (q (q (q (q (w 0xcde1f483368153 0x63a1b1c53d0775 0x15a427e418f8566 0x3ce27780f286cb) (w 0xf42179c4cb05e5 0x5042e443bb88fe 0x7f604981fc8283 0x5a1bfc54b06fd)) (q (w 0x144421640178132 0x74c21f43d18ab6 0x74e27584bb0e52 0xc9a03cc0790c81) (w 0x166c116432788ee 0xcc415281fc87c3 0x190427f84b9096e 0xa96320856d0ace))) (q (q (w 0xcc627683dd0a81 0x10aa1fac3530e7d 0xfde0b982f50982 0x1c0c1fec9310369) (w 0x8341fe43ff896a 0xebc1cd43fd8986 0x1b240d240e581ca 0xe6e22f817111a2)) (q (w 0xebe28883e70a65 0x102e1c084c50f15 0x10361af83ab0d71 0x24c1c08011118d) (w 0x106610387128127 0xd8a02dc18b00b5 0x173c2d8846b0376 0xd8e3af884c8377)))) (q (q (q (w 0x1d420bdc1fb02f5 0x11c41d941fb8096 0xfec18985168767 0x1340374313874a) (w 0x230c1fe822e80df 0xae19e802a87f7 0x15bc174858905d9 0xcf641b864085d3)) (q (w 0x19021fec70f11f9 0x13c33b441d8e76 0xa541498310883f 0xa56241891a8527) (w 0x19d2213c4b705f5 0x2cc1b8442984c2 0x10ae399864086e3 0x1902067c0cf0815))) (q (q (w 0x118c11c840b8ace 0x228c327856f0a06 0x86406686988473 0x1b7410382df05c6) (w 0x91431940cd89d2 0x17ec327850308c6 0x10b611c88a30ade 0xf2c21b84af109d)) (q (w 0x3961ec80e4886f 0x44a1ecc8570eb9 0x8aa08ac1150682 0x3121a0c0230042) (w 0x166c15981ed08ee 0x1902062c30b055a 0x6ec2ca430b8fc2 0x10f612a85fa8877))))) (q (q (q (q (w 0x62c4bb443f8c82 0x50c47e444180b6 0x23f44c3824a8287 0x1cec2cd86e48887) (w 0x954320820707e2 0xe8c21d44519186 0xeec15385bd0752 0x104c3cb84f90b7e)) (q (w 0xf4c1cd867111ce 0x8a40e786790a7a 0x52c135873b09de 0x81c1f8859b05ce) (w 0x7fc33984d70992 0x15cc47e84510496 0x2841c8809d0cee 0x1164220414b8bf6))) (q (q (w 0x52c47e814303fe 0x53c0b086110c42 0x50e336815f02b2 0xbb418b81c50b35) (w 0x7fc22c893b0316 0x50c367843e8297 0xec4004414f8ae6 0x10e406c80d50106)) (q (w 0xcfc2f48055013e 0x177c1ce83a90b02 0xf4c29e869b0d66 0xadc0db86210cf2) (w 0x132414d859b056a 0x184426b809d0cee 0x15cc3ca826b0e42 0x19b40a1814f07fa)))) (q (q (q (w 0x9c418840558ae6 0x92a04ec571060e 0xf541c280090faa 0x13d414982fd0622) (w 0x110c004414386ba 0xa4c0a183db070a 0x57c2fd835d09ea 0x92a0a1c573013a)) (q (w 0x7fc06282e704ea 0x11640c58042818b 0x13d40ff80c5031a 0xed420383dd11fa) (w 0x5842fd8143069e 0x1541ae809d02be 0xf3c34d40438ae6 0x16c16e88c880ab))) (q (q (w 0x16e0a5849108b2 0x81c062c96f0c81 0x50e38a8009064a 0x66a0a5c05b12dd) (w 0xe9c406414f905a 0x153c308862104d6 0x190410387fd0476 0x50c048814f0296)) (q (w 0x132427980430cde 0x19e402d882b0cee 0x1b8412986408287 0x83c053822f05b2) (w 0x13cc02d86330286 0x1b3c06241438aba 0x19da02dc05b0286 0xa6c16b84df100e))))))) (q (q (q (q (q (q (w 0x644192822b097e 0x184438a80090822 0x52431083cf02a6 0x2d41c080d6818b) (w 0x244214814386ba 0x16e40a1819a8297 0x50e048814b0cee 0x24062819111b1)) (q (w 0x188426981430e2a 0x3160a986110292 0x12f425f82d10335 0x75429884490386) (w 0x120c0798677078e 0xadc465855d077e 0x184427980c50cf2 0x3160ad85e902a6))) (q (q (w 0x153c39d82d70759 0x137c33b40f3840e 0xa6c21481050c46 0x1bc411789010cf2) (w 0x83c0538491008a 0x19040628005000e 0x54c0ad861101e6 0x10b4279805b0292)) (q (w 0x228202dc0430cde 0x13d41ae80b510e6 0x137c33b842906ca 0xadc1598679079e) (w 0x524310866f0536 0x25ba062c1530c22 0x8bc10780090de6 0x52431081430e2a)))) (q (q (q (w 0x19da079c1530c22 0x13d4214819b0b72 0x18440a4862101e6 0x27c1fd40f382a6) (w 0x12bc36088e710b6 0x66c1e687570962 0x152433984d50cda 0x21e444b4105874e)) (q (w 0x13bc1ae80b503f2 0x10a408286768287 0x3cc33c84ef0286 0x19cc26a866f018a) (w 0x18440a486210236 0x119439740c582a6 0x8bc1b18715117e 0x66c18440f3840e))) (q (q (w 0xe9c07984f509de 0x9ac17182d705c2 0x153c36084350cee 0x1b341038187114a) (w 0x54c30880c50c82 0x316337811b0292 0x19e4308826b11c9 0x1ff42a7814f0d82)) (q (w 0x1b341038187106e 0x20ac33b866f0c82 0xdec1ad800081e7 0x2c336862306f2) (w 0x27c38a80b5015a 0x3144b780f28003 0x2e021805b085a 0x41615b855d05d9))))) (q (q (q (q (w 0x184400088c30511 0xe941d3839f095a 0x135427c85bf0b76 0x9ac33c85490992) (w 0xfdc38a83fe8003 0xe9c308808d04f2 0x2440294143873a 0x18c0a3804100e6)) (q (w 0x184408a81130266 0xffc310828904c6 0x27c081846f1186 0xd1438b849f0766) (w 0x2124486847d0862 0x12b435885ab089a 0x146c19485cb0ba6 0x422488e70286))) (q (q (w 0x7e4336819b0796 0x88417286f304d6 0x7fc2a484c90ce6 0x19dc46986790a0e) (w 0x89c48a40019056 0x1124473816d062e 0x234383814f09f2 0x137c29686110bb6)) (q (w 0x166c15a8621079e 0x19e428380010536 0x1524079800b11a6 0x31441586770992) (w 0x10b402d867309aa 0x1902000c0430cde 0x184412a800b8ffa 0xe4c283884f074e)))) (q (q (q (w 0x18841e781250536 0x19e42a184d3056a 0x20243204053856e 0xe7442782550a0a) (w 0x15a423a828b0a4e 0x134c2a180530cee 0x188433c8125079e 0x166c15a82b70566)) (q (w 0x14e1c9829b055a 0x954319831f0c81 0x1fd202dc5fb04ba 0x112436085c7082a) (w 0x1ce000843c80c7 0x9d439d80630a55 0x59410182e704d6 0x1f842ce83c7021a))) (q (q (w 0x18e277855d106e 0x9ac0de894511cd 0x13241c983290796 0xf3c1db40918c82) (w 0x2f4146862111ce 0x1dc048866d09ea 0x18c33c825d0c66 0x1ff4308812f074e)) (q (w 0x16c33b80730c82 0x42fd839300a6 0x22000c0430cde 0x120200cc0e30032) (w 0x16341554053874a 0xf9c272405b835a 0x1ce393837880c7 0x542048c2c70759)))))) (q (q (q (q (q (w 0x3bc07b40bd8266 0x38e39e80fe818b 0x213a077c3d90c81 0x13741e782a90242) (w 0x40e1af831881e7 0x45a086c2190c81 0x2102089c05d0596 0xd6208ac801098a)) (q (w 0x197a08bc3c90742 0x4b44624121885a 0x4ce1428640824b 0x21a20a1c8f30c81) (w 0x1f3c3204147815e 0x4661f681188297 0x19020a7c27b0c81 0x71c32041518132))) (q (q (w 0xc3c1f2830482b3 0x5b6105864082c3 0x190204cc09901c5 0x5ac32040e3851e) (w 0x61e10b864082d7 0x19020c6c21b0c81 0x1a6432041918466 0x6b613b86408337)) (q (w 0x19020dbc2830c81 0x87c32041bd843a 0x71635a86408387 0x190204ac0950c81) (w 0x2043204085810a 0x22604486408103 0x1902047c08f0c81 0x5bc320409b8136)))) (q (q (q (w 0x71e104864082df 0x19020e7c27d0c81 0x5c432041d584fe 0x5de0bb864082e3) (w 0x1902103c2910c81 0x1cd432042098d72 0x85e39e86408417 0x190210cc5cd0c81)) (q (w 0x16d4320421b8f5a 0x87e3d98640843b 0x1902114c7bb0c81 0x1d6c320422f886a) (w 0x92e38f86408467 0x190206ec0dd0c81 0x1da432042638f7e 0x9d63dc864084e3))) (q (q (w 0x190213bc5370c81 0x205c3204279888a 0x9f624b864084f7 0x190213fc4030c81) (w 0x217c320428390a6 0xa2642b8640850b 0x190203fc07f0c81 0x2274320428b8b46)) (q (w 0xa3e3768640851b 0x1902148c8cf0c81 0x17443204293905e 0xaa638d8640854f) (w 0x1902155c9870c81 0x1c0432042ad917e 0x6fe0df8640856b 0x1902165c7e70c81))))) (q (q (q (q (w 0x100432042d192ba 0xb664a6864085af 0x190216ec9530c81 0x1e7432042e190ba) (w 0xb962d6864085c7 0x190217ec9450c81 0x24bc32043058dce 0xc263e38640860f)) (q (w 0x1902045c08b0c81 0x1dc32043178a9e 0x84e109864080ef 0x190200bc0170c81) (w 0x78c32041ef83de 0x7f60fe864083c7 0x190215dc2bb0c81 0x84403043198dc2))) (q (q (w 0x84614b864080c3 0x19020c7c18f0c81 0x8ec320429785f6 0xbee42286408477) (w 0x1902084c1090c81 0x1064320431f881a 0xcfe2db8640864b 0x19021a2c7cb0c81)) (q (w 0xb5432040938126 0x336066864085ab 0x1902174c2e90c81 0x33c3204359884e) (w 0x6600c8640819f 0x190208ac1150c81 0xe243f940998132 0xb8a1adc53d09a6)))) (q (q (q (w 0x1da1afc2170ee2 0x73c0de4077860a 0xe5c07541cf838e 0xd8e120865881d7) (w 0x14e20a2c1450925 0xcf216fc52f05be 0xf94297436582b6 0xa4a1bcc4ed0a22)) (q (w 0x12e40c6415d82ba 0x31606280fe86f7 0xbaa07fc37b09fd 0x200207fc0ff096e) (w 0x155c27f438986c2 0x1a0c29e86848723 0x150c2a486948727 0x2240c643938726))) (q (q (w 0xe6e2ea8530872f 0xe7e28e897d0495 0x203a1d0c55b10c9 0x1406043a38782) (w 0x1ebc3f68522800b 0xb940a580088183 0x25543b98957042e 0x212c04a8344874b)) (q (w 0xaa414b43a5874a 0x3e007875c8753 0x19ba17ec2fd0c65 0x1b34400838111c6) (w 0x1fa1c0c66d06ba 0x2409981ad01d6 0x51c114828f0512 0x72c1e2407f8d9a)))))))))) (q (q (q (q (q (w 0xe0c3bb83950612 0x35c48a815f004a 0xc7436680b31076 0xe02075c28f0452) (w 0x8a4075807f05ea 0x6ac319407f8cda 0x51e09981c281d7 0x14c20d5c1cb0219)) (q (w 0x5c43194289867e 0xcfe262810c82e3 0x2041c0c16d0319 0x88c000864e8707) (w 0x2040b681aa872b 0xe541fc80fa8357 0x89203fc67500fe 0x15bc36d42258afa))) (q (q (w 0xd203fc66d00fe 0xcfc1c3403582b6 0x9605980d7004a 0x43219fc1490285) (w 0x1ef41734387897e 0x3421cac2b1036a 0x120c3478181044a 0x189c10440d188fa)) (q (w 0x34416f84a1066a 0x5ac14d86890c66 0xe5417381770392 0xcf42ae81ed014a) (w 0xcfc31584e10cb2 0xe1c184807f06ea 0x131410281c3037e 0x3460868773038e)))) (q (q (q (w 0x1284186833506a9 0x1564068418185be 0x16c420d862881a3 0xbcc26c85bd079a) (w 0x135c1ba838d0a92 0x1952102c0970992 0xbc41094209848e 0x113c08d8169040a)) (q (w 0x5ac31982090906 0x71c2ae839502ee 0x1dcc19e8149070e 0x34403f81bf021a) (w 0x70c184827d0cee 0xe9c123860e82d3 0xe540b5863302d2 0x54c1c381c70aba))) (q (q (w 0xc2413e8677067a 0x70c068810d0ee6 0xe540b58633012e 0xc241c381c70aba) (w 0x6fc068810d0ee6 0xe540e481810386 0xd942ae81ed0292 0xc2403f8375067a)) (q (w 0x71c0e181bf070e 0x91c33a4097821a 0x91c34040d18c9e 0xd5413441698ca6) (w 0xbac18784250d86 0x1fbc1b781b90656 0x14fc2838515098a 0xa1431981690c46))))) (q (w 0x5240a9811b06ea 0xfbc2c9814302b6 0x71c0f6877300fe 0x5de0e180970cf2) (w 0x5241ba85771002 0x1dcc262807f0286 0x303 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12953510009),(2,819742003801809029),(5,106115154288692),(6,515044718533180521813973803150),(7,118210654445701),(10,125355601207437),(11,68916889132195394822053940),(12,120957353115700),(13,108312164221061),(15,1843241),(18,74356870853012241870020660),(21,15436669071),(24,126457663250599),(25,16979599447),(26,869278850789548167),(33,123708011634809),(39,16979533911),(41,314474553005990655443782287404),(42,945824880326294207709865033759),(43,9445881489758954430617),(45,19345137664825822487609374),(47,67103020796430335752749201),(48,68916520053189935857958965),(49,77077101530108795473338518),(50,8523251546600273862791),(52,52896666541324006669254792),(55,62871706577752443885592718),(57,2596388618048186536256527420096534),(59,77077544220446314779017268),(60,127008962437172),(63,106113140441140),(64,84122639949876),(66,86321663205428),(67,16980574295),(68,10000425012),(69,783716505653289012),(71,84122639835188),(72,1148544910854865071),(73,84121834528820),(74,86321663090740),(75,9408708775684315709492),(76,8117351106738832638004),(77,10000310324),(78,140752589611168),(84,1108003719121936531),(85,12214804505),(94,314474552489441284032781590545),(96,77380587633840836425588868),(98,465521675725584822268471689356),(99,9445746381770133438623),(102,9187347844051558932532),(103,689133765310586932),(104,16644489257),(110,1148518521837371444),(111,9445795929614452318384),(112,100615985537171),(113,103915459944500),(114,9224385467181551575197),(115,83569393999959),(116,9150166094738910617687),(117,1044931881580167208),(119,968377283910877236),(121,2596462902913208881831109944664093),(125,1008912430745722932),(126,7564052382712339865754),(127,9445854497851829289012),(128,8486430124843791212694),(129,14698127508),(130,1148524020133920928),(131,9408884439714182652111),(132,125906027847732),(134,103366039601204),(137,77077212143019243320066193),(138,1026913083950399540),(139,2596440612436493993450895095078934),(140,77076658808251026444042385),(144,2039872),(146,702640711069343769),(148,135254830145734),(153,106115556941876),(156,633899657759821052573258219695),(160,67102135271649454511538321),(161,103364831682612),(162,9445746397714998091933),(163,869284898573287476),(165,103366039478324),(166,8301967182756440096913),(167,123709487816756),(168,10537312308),(170,123153423212631),(171,9408852909568585605265),(172,1121500773102043188),(174,1013394038529761332),(176,1148553160346525911),(180,1117015865104793641),(181,95119098552372),(182,12013690932),(183,92919806599220),(184,125905154768936),(186,2596462903820604222816333704167455),(187,41210713095787103499973871972385792052),(188,68009641311112967805321352),(189,12483698833),(191,125358352932996),(192,41210611606985291316495168889320087604),(195,103366039732276),(198,97867541938228),(199,1031430430359216180),(200,95118292983860),(203,105565331071001),(204,711654512695975969),(205,1107989974219931700),(207,711647910324084761),(213,1139516818865676340),(214,106115557187636),(219,106115557072948),(221,8458079279276121550873565743300653),(222,846774597487591476),(224,12819341489),(225,103365100077108),(226,56825417196149820548546612),(227,12550823988),(229,139101174472756),(231,842263300809064500),(233,77078282337941882249027756),(234,139100906020916),(236,77379812613877415105822880),(240,1148557009710989532),(241,127558717841460),(245,869295344537821337),(246,12953534641),(247,6567730009707427373108),(248,7895918115861831000198),(249,6383334645262242160775),(251,106115355779217),(252,1035946124077375622),(253,7674624745370176069774),(254,1026936174030127156),(259,139100905906228),(261,103366375276596),(264,1148524020133584948),(266,126457864577158),(267,103915527053364),(268,100616321007668),(269,1153027619090071604),(270,1148518520964980788),(271,115461875507252),(273,11275280439),(276,118210654576692),(277,104465886920854),(279,97868145918004),(281,76169411045731338307141684),(283,532533),(284,16711688345),(285,1107986124318646324),(293,139100905914420),(296,3925388515712633758514657782762701783212589121),(304,16980295801),(305,1107986125392363572),(306,5829873724570430832665),(307,1040432131183157383),(311,140202833797270),(312,9445602264931716177972),(314,124805576818740),(315,7896012694752540540980),(316,15302025268),(317,97868213100596),(319,5152348602382944499068770406547508),(320,125908712800453),(321,1031424931592904756),(323,9445602263833949544608),(324,633902378211985178799264399412),(325,8560050449807722979380),(326,97867541979188),(327,120960708714548),(328,1121523861571182644),(329,720660062750679092),(330,9408879932815751700639),(331,9076662876008936013876),(335,1144014365272825887),(336,14093884498192558989367),(337,1819524072808636460),(338,136904298405940),(339,11342602292),(340,10000318516),(341,100616656429108),(342,1031424930250530868),(343,106115691282591),(344,140200686117036),(346,1139511321576022068),(348,968380033428299912),(349,9408663729242681434164),(353,12885893173),(357,1148518521434718260),(358,864796144030818462),(360,9372053975568166846516),(362,100616321048628),(363,1040435979809374260),(364,5608481308422950846488),(366,1040432130579152948),(367,77078245480485829779923105),(368,1040432130981806132),(369,9408623198495705374772),(370,103364630306868),(372,1121502422839328820),(373,128107198849172),(380,824242854381551748),(381,1044961022799355956),(382,1031427681042202664),(384,8264852992934283845665),(385,860288146155643045),(386,77076068480920418014887988),(387,47153752236140336288874524),(389,1148539963723669556),(390,1008928926440464542),(393,63145469524914422841368397206182887501),(394,6936696433976968110220),(395,103366039642164),(396,12617670708),(397,8301958157414907936913),(399,123709756219444),(400,9408884439714115485872),(401,1135037413527888044),(402,968374536339898420),(403,8117504253867792375948),(404,2576175539736011340464121482543136),(405,7748321630426986422324),(406,127008492937414),(407,33551012250551835888664620),(408,1148541614467727495),(411,1153061706769506511),(414,140200685862964),(416,104465886683271),(417,1148555359436914881),(418,824251650474549300),(419,1144037465621373086),(420,140204712845519),(428,7785390790849267400756),(429,314474553374984090860693209176),(431,5172559195142638352926123196817460),(433,1116992771199606809),(434,1148524018120400948),(435,5903647236802543517724),(436,1148539965200146604),(440,1040449725516685447),(443,9076622340863711936647),(444,1153061708313092311),(445,135800693096500),(446,118209782268051),(447,309521886338924840862033125405),(448,90169886793780),(449,90170222338100),(450,122060220588179),(451,138001326964788),(452,125354258882692),(456,17114800374),(457,1144052858850648185),(459,97867541930036),(461,77380661420849021798768812),(463,626468995062044342302247723060),(464,140202833731774),(465,7564011834922329342097),(466,7010586999660842557492),(468,9076662876008935899188),(471,9445881518898898518175),(481,17114833101),(488,140203236532443),(496,9076667379610442629286),(501,140202162249881),(503,136354474958935),(505,9371954918371362455710),(506,8301823051074750234764),(514,136352328237097),(517,1153058405080047668),(519,1153045214564720785),(526,106115557081140),(527,8322490455),(533,9408969986661927780404),(534,2040001),(537,21270183528423902203044975291021099040),(539,21270224090761486845677428061761699862),(542,10201538613),(564,2596457951153199336783898911285280),(597,8523220018653901873302),(600,2535600813381616266737337235669021),(624,136353804632183),(637,17114800360),(666,1153061708313116862),(672,1108007568553951367),(687,62870046294216368882516103),(689,123710025072799),(690,123709689569486),(701,9445881505702342967468),(705,1148544911861424294),(706,3318097),(709,118209782145156),(712,114852638899398225093468220),(713,139654620700759),(717,106115691372716),(725,3514721),(732,38388006895680449608409117),(743,3416445),(746,140200551833772),(774,84122639171612),(785,1144031963700273247),(792,1144050657679908961),(837,138553766912117),(843,12214345769),(847,1071984270166614182),(850,544759509646406076895413289100),(852,140202833862860),(854,139102315061401),(855,10201538601),(856,3383679),(865,21270224100671354684636769964616515616),(870,10268876852),(872,16712007863),(873,1116976830227611700),(877,17181909207),(885,9445881489758954447001),(888,1148524020133937302),(892,9297978754048064987190),(895,105015844151461),(898,6494006103054195196039),(902,1144045712428294318),(906,100615582834820),(910,711652310518341665),(914,1153052362061512877),(923,702645111263600673),(933,108312969494662),(937,1126035161940942995),(944,1153052362061488304),(945,1026918033095172228),(951,963857191877664901),(953,12282388532),(954,118210789040275),(955,135254360244374),(958,16711950519),(961,1107994922022486151),(962,16712015912),(963,995397782700515474),(964,91819959591047),(967,16712007905),(968,1153027620231045280),(971,38388007003775639510253630),(978,9076694401208206639236),(979,1148553159809441964),(986,77380661366797577248817318),(992,77380661402821424854696095),(993,140754200363191),(994,16712007895),(996,10268876934),(998,140202833838287),(1001,139103053660364),(1005,9408695262138332397718),(1007,125356339265668),(1013,74357461157846294518423702),(1024,125358419640452),(1025,136904298651817),(1033,7674633752569565028492),(1038,130307430326404),(1041,981886983952621719),(1048,2040039),(1050,74357424376962982599639174),(1052,36722519824170737593641585380952375318),(1053,87971199090823),(1054,1427417853497886287820331148575534319357132822),(1055,1148524019664019609),(1059,140754200477925),(1061,100615985488004),(1063,21270224100671354205007912149505785888),(1064,1035925232349929606),(1068,1153061707239112879),(1072,1153061709118496990),(1075,114852638899398225093468189),(1080,1108003719927685270),(1082,14094540948),(1083,1148544913002610895),(1084,1108003719927357575),(1088,9408852908469007302810),(1089,1153061706366836926),(1092,1117020816129425449),(1094,74357424408490929508958342),(1099,1148524020133838998),(1104,122060220588185),(1107,5172583969358076896419974768468118),(1110,92919001399433),(1111,1040435979809603750),(1115,711647912471830561),(1131,8781695141205171814550),(1133,77680605177702377904586888),(1137,1013416029299310728),(1139,126459139006569),(1142,9408965508355497320620),(1146,87971199082632),(1147,1013416029299212421),(1148,87971198992517),(1151,87971199107219),(1152,118207768846472),(1153,9445746397715199426717),(1159,87971467567254),(1160,16980353230),(1161,84122706968709),(1163,1148541614802854033),(1164,1148548761964495038),(1167,67704494910301063121977368),(1172,824242854582960260),(1174,855784545655709831),(1184,761196308224704657),(1185,100065759666241),(1187,105015642783903),(1197,1013410532143866004),(1215,8264843959344669401113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727213,get4 s2727213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18ac30b83a701e5 0x3ce29f85070cb2 0x10da0c0c18101ad 0x1964340862b014a) (w 0xb9c1ce829b009e 0x15a401986790a4a 0x1dcc0f681810cee 0x52408d8387038e)) (q (w 0xfbc04b85930286 0x452019c31700fe 0x5dc086409781f6 0xcc0e18011012e) (w 0x15a445680c0812f 0x4404b86770356 0xce1c381c30066 0x25e283853f109d))) (q (q (w 0x18ca019c42d0065 0x88a060c16901f6 0x71c086411581f6 0xcc0af8573050e) (w 0xd2c00640338386 0x5f41b788750502 0x77c0ae831f051a 0x1f420e81f704e2)) (q (w 0x1fc1ba80c904ee 0xcc0d681b70266 0x360af80d51076 0x103c101811105d9) (w 0x360af80d5001a 0x238c049883b0089 0x362b9800d02be 0x31c022c2a70191)))) (q (q (q (w 0x31e0db8375033a 0x112064c1d90839 0xbb4157807f06ea 0x35406380c90342) (w 0x6dc03f883b01b6 0xcc006857302be 0x1164418354801b 0xd9424587610946)) (q (w 0xcc0db841d0562 0xcc0d681ed001a 0x1161868044818f 0x11ec210837b0511) (w 0x216418680450942 0x107415883650916 0x72c0db807f06ea 0x1bac063800d0066))) (q (q (w 0x11601981ad03da 0x1894309811d0bd5 0x56c4a040c78332 0x18cc20580d08193) (w 0xabc3c840c98192 0xcc0db8149083a 0xe9c08a860e81a3 0x1324099826b0652)) (q (w 0x1fc1c681cb0cee 0xe9c052883c8223 0x44432e86190c5a 0x1fc1ba8623071a) (w 0x19dc264813304d6 0x11406081cb0726 0x3406480d1018e 0xdd427080330266))))) (q (q (q (q (w 0xfbc07940a580fe 0x1fc05286810d26 0xcc0e586770266 0x10b40688045001a) (w 0x3600680fa808b 0x18cc03fc2470c9d 0x15bc022400d801a 0xba2006c00d0cea)) (q (w 0x40064045819a 0x6dc2cd8044814b 0x19d2006c00d0066 0x36366800d014a) (w 0x193a019c0390c65 0x2cc2768879112e 0x11c425040398012 0x166c15982db0e1a))) (q (q (w 0x36432788db0456 0xfcc1aa836b05ee 0x21e43bb8871068e 0x57c01a80390a82) (w 0x240400480b301b2 0x13d432740358572 0x24040048371006a 0xe611e800c806b)) (q (w 0x19d2022c1a70c65 0xd601a80390472 0xfa408384bb0685 0xc441a8806e8073) (w 0x76c48c83d707be 0x40c188406f83ba 0x1c60bc80710696 0x6bc0eb839911d9)))) (q (q (q (w 0x26407c86a50d52 0xee4003806706a2 0x1aa40ab400782a2 0x1c4003806b009a) (w 0x84003c3b902a2 0xc540624027804e 0x19e0d880e30096 0xa5a035c2930011)) (q (w 0x24053808109de 0x17ec15d82d30556 0xb2c3c4819280e3 0x1aa052c4ef04c6) (w 0x179405280b1014e 0x87408d8131023e 0x1c52035c0710bf6 0x183406d80a5819e))) (q (q (w 0x17ec08d806b0183 0x64c0118366818b 0x1ac06282630596 0x13bc08d85fb00e2) (w 0x1c6164819a80d7 0x4b409184ef0c16 0xb1c03740c580d6 0x262037c19310a2)) (q (w 0xf5c1ef8311077a 0x175402582c70236 0xee40ab40c7833e 0x46c03787db018e) (w 0x1dcc06288a7033e 0xee404c406f80d6 0x2662ea82c70096 0x8d40118029000d)))))) (q (q (q (q (q (w 0x229c0cf806f0132 0x1ac277811b0ee6 0x2140044007818a 0x37418281890322) (w 0x314003819b0462 0x1892003c4ef0ee6 0x4ec277800700e2 0xc42003c06b0246)) (q (w 0x156c1d08145075e 0x19bc27782c907c6 0x1022014c06b0276 0x220418883df0696) (w 0x7c403d807d0636 0xee4013876f0012 0x19bc014819f029e 0x1ac065813b000e))) (q (q (w 0x156c3e040278236 0x17a014c3e309de 0xed41d5831101da 0x1e1c089405f8362) (w 0x17c014406f8366 0x245c16483e300de 0x9c092860b016e 0x48c09680070cde)) (q (w 0x1e08d806b0276 0x1c013c3e30529 0x208c0d8839a8053 0x85c00a80f7070e) (w 0x1dcc04680910116 0xc9a02fc07909de 0x3f41de8051069e 0x14bc07188230d52)))) (q (q (q (w 0x1ed425d85d50582 0x30c016802f088e 0x120c1e8855b00be 0xa400384ef0236) (w 0x1e941458344805f 0x13bc3b9858308b2 0xbe003802f0316 0x85c18a80150385)) (q (w 0x1dc03c87730122 0x1c08d802f00ea 0x4b408f85f0805f 0x14413285ee80a3) (w 0x46c08f80c080bf 0x1ae014802f00be 0x2409882930bc9 0x1ac02f811b060e))) (q (q (w 0xbc02f8267014e 0x1c29487730442 0x156c2bd402f8052 0x1784033c0670ee6) (w 0x46c091812705b2 0x17c02880bf07ba 0x146014802f016a 0x240cf809500cd)) (q (w 0x2fc02f80510be2 0xbc05a83dd0172 0x17fa014c11b0052 0xbe38e86250246) (w 0x1c3b9809104f5 0x4d4095860a80a3 0x247c08f861280cf 0x884065821d00ce))))) (q (q (q (q (w 0x19e02880290a52 0x1ae39b897f0bfd 0xa6014805100ce 0x1c02f802700d5) (w 0x31c3f5821680a3 0xd4c1dc8903002e 0x13bc3b9819f0ab6 0xa401382dd00f2)) (q (w 0x1442fd811b000e 0xd7c1e08310802f 0xb6409e85e10232 0x46c03180f10bfe) (w 0x2541d14027805e 0x12c18881c50012 0x4dc09d85eb0232 0x18c1718217004e))) (q (q (w 0xbc16480650956 0x46c3b98051002e 0x2200bc0070052 0x99c14b808f0102) (w 0x13bc0038029002e 0x1792003c2d30ee6 0x182c00481310076 0x2401d85e2802f)) (q (w 0x29c00b811f024e 0x46c06a883b01b6 0x1b344ad40178d9a 0x46c4878017802e) (w 0x23408d80db014a 0x22dc1804017802e 0x2c405380090526 0x9e00b811b015a)))) (q (q (q (w 0x19ba014c4e905a1 0x4d43064017802e 0xec08d80d48077 0x157a00bc027002e) (w 0x96c2fd40278046 0x17aa028c0170077 0x17fa02fc5e10276 0x1c12031c137027a)) (q (w 0x12c004820b0dfe 0xafc04a8085042e 0xa41188263128e 0x1dcc34084e902b2) (w 0x1c143b1820a80cb 0x85c141804b03e6 0x98c4a3809505b2 0x13a40ac80290462))) (q (q (w 0x1dcc032813b0c0a 0x14407880070236 0x5c031805f005e 0x44034822c8097) (w 0x6340238947042e 0x13a4008c22f021a 0x1dcc30282d90012 0x254008406581e2)) (q (w 0x4ec340884b09d2 0x12c05d80b700ca 0x1dcc017806300be 0x4602880170236) (w 0x212c02e804707e9 0xbc3b9827a805f 0x18ac0918604805f 0x144008802f0efa))))))) (q (q (q (q (q (q (w 0x17ea017c11b002e 0x4dc2f44047802e 0xa2017c02f008e 0x4dc2f6802982a2) (w 0x12e0178051000e 0x1c02580290c09 0xa60178051002e 0x64c13f8015004d)) (q (w 0xd4c2b68803108e 0x8c413182170416 0xb4c3b9883109d2 0xbc00880070236) (w 0x1342af40078052 0x251c0a083410ac6 0x561a9805903f6 0x394409804d0621))) (q (q (w 0xe9425984b70326 0x66c16b822b029a 0x22013c01506a6 0x251c10b819105ca) (w 0x18ac00a8027058a 0xa40238123000e 0x46c0288011005e 0x17ec0968610800f)) (q (w 0x3a2003c017000e 0x341ac40118a86 0x5e2768160802b 0xdda013c77307c1) (w 0x13241ad402989d2 0x11e13681ee805f 0xe7a025c4cb0375 0x7d4319404d8a3e)))) (q (q (q (w 0x1660b5863280a3 0x18ca02ec1e50c65 0x1184319405f83fe 0x19622f863280c7) (w 0x18ca033c4590c65 0x7a431940698402 0x1be0f3863280d7 0x18ca020c0410c65)) (q (w 0xf4319403f807e 0xde01b8632807b 0x18ca038c16f0c65 0x61431940758306) (w 0x1e60c5863280ef 0x18ca03dc1730c65 0x694319407d8312 0x2160d186328103))) (q (q (w 0x5f2048c1a90c65 0x13bc33c4095832a 0x2963c2878e8133 0x1f1205bc4e30721) (w 0xdf400440bb8f0a 0x1ac0da40c1807e 0x5440a340c380a2 0x31e01f88f6818b)) (q (w 0x32647a892901b1 0x22066c0a711fd 0xd2067c0c90066 0x21c408040358066) (w 0x34627a835d0eee 0x34206ec2430cc5 0xa400440d1816a 0xb52071c4c506c2))))) (q (q (q (q (w 0x1040b340e580e2 0x244a074c0d701aa 0x1e1427d40ed807e 0x1a603480ea81e3) (w 0x3ce058807d112d 0xd207bc8350eed 0x8a201ac00306ba 0x23e406440f985ea)) (q (w 0x1b3407f85028193 0x1e1428140fb89fe 0xce401840fd8ac2 0x4060b8829081ff) (w 0x70a088c0630da1 0xbaa047c08f00e2 0x1b4436682d501c6 0x3de1ae80f681c7))) (q (q (w 0x632007c013001d 0x4e13c816d02e2 0x402089c2ad01c5 0xc0c048406380c6) (w 0x862080c22b0462 0x104069411582e2 0x1e403380908083 0x29c10786f08123)) (q (w 0x11608080448233 0x37a034c03d00d1 0x1d401340df8666 0xac2013c1b7083a) (w 0x164075410180b2 0x1de03b8023036a 0x47624483370945 0x61a08fc0590101)))) (q (q (q (w 0xda425f81b700b2 0x13b424483e905be 0x4040e14123867a 0x3fc1c2410185ce) (w 0xfc06080090eea 0x222406140c18066 0x129207fc49b0942 0x146032847100a2)) (q (w 0x13b41ee83311119 0xc8439281d2824b 0xcec09241278906 0xf741ae81290a6a) (w 0x4b60af82ee8257 0x33a03bc0770101 0x31e0af80cd018e 0xcc066c03f0011))) (q (q (w 0x82a067c20f0067 0x1c40c6413180b2 0x1f401b8084826b 0x1f405f8324826f) (w 0x4c61038130817f 0x1ac03b80cd01d5 0x194046808b039e 0x21203bc1710706)) (q (w 0x242045c2270382 0x29c16080330186 0x1e434f88d7115e 0x1592066c48300ce) (w 0x218425d8127020e 0x41e1e8855b07ba 0x15741bc80390621 0x120c03387610906)))))) (q (q (q (q (q (w 0x47a01cc05f0aba 0x22bc16085d50186 0x47e033877300f2 0x49e326800d0bed) (w 0x1b3428e802501dd 0x1f4c0f04025851e 0x4f627683c30692 0x2407a800f01b5)) (q (w 0x4c18e83c501de 0xa3c36680170a82 0x5e1ae84ed0452 0x197c09e824f0bf6) (w 0xc4016838a8283 0xc60cb8140805b 0x193a03dc07b01d5 0xb40424141847a))) (q (q (w 0x2429780370912 0x61c0b2809b097e 0x86c18c8101018a 0x15743d381b700b2) (w 0xd74276803100be 0x5e0a0813d002e 0x1e9c15e81b705cd 0x5c018805f0aba)) (q (w 0x36a00bc14109da 0x40c01f806902ce 0x4c18880090e96 0x8a4366887710ea) (w 0xe4033835d06e2 0x5c32782490bf6 0xfac2fd402d8282 0x5c01c802d032e)))) (q (q (q (w 0xb6121864e802f 0xc600b88a10879 0x2e4004809b0269 0xc2c3b980bf0752) (w 0x5e27680170062 0xb34096800500c1 0x37c0328323039a 0xee428980c3023a)) (q (w 0x12243e6810b0a5e 0x4f41ae81250256 0x274276812904de 0x19c08340058ab6) (w 0x12401e806c8063 0x30c028816300c2 0x175416482b71142 0x27413780050582))) (q (q (w 0x854015855b0256 0xee427681290662 0xd7401881250f9a 0x48c154842a800b) (w 0x1f3429783b9000a 0xcc401881250912 0xd7427680170ab6 0x1aba00bc07f000b)) (q (w 0x1600280171142 0x7e200bc1970bf5 0x1b3443a402b819a 0xac0a0403186ba) (w 0x94c16185fb006a 0xac01885fa8057 0x141f483e50622 0xae12d865e800b))))) (q (q (q (q (w 0x40554031800a 0x19e4002c0050062 0xde0e8805a8063 0x15a01cc0830065) (w 0x2cc438403d8aba 0x48433a403f8012 0x14611c865e8093 0x20f201ec05f0079)) (q (w 0xcc06940578866 0x8c4067804480b7 0x186279806700f2 0x2b409f80e100b5) (w 0x29c019405b811a 0x1a6073866c80cf 0x19ba028c0510bf5 0x934024406d871e))) (q (q (w 0x1fe1c480088093 0x8dc33a804900a1 0x20e368864e8093 0x194204ec0750459) (w 0x95402440a78002 0xc6018866c8173 0x10e32f80430c9d 0x2e42fd40c38cde)) (q (w 0x33611e80488173 0x2e406a803901b1 0x33e11b865e8073 0x242066c0cd0c9d) (w 0x17c066806100ce 0xe2030c0cf0172 0x19e05c80c900ce 0x184431083cd0961)))) (q (q (q (w 0xf441f81050236 0x19e402f80490172 0x33406381550cde 0xf602480b9019e) (w 0x464019807b0011 0x239c33c805f01e6 0x124066803d0892 0x19dc05c80cf00c2)) (q (w 0x1240188049009e 0x18440a980668063 0x1f2402085e88067 0x524308807d017a) (w 0x2e4056805b03d6 0x18842dc8032807b 0x1241c683cb007a 0x33c063866f0172))) (q (q (w 0x19dc05c80cd0062 0xc63368049009e 0x59c0378423026d 0xdac04682cf05ee) (w 0xbe4022820d068e 0x1f43c1810f07e6 0x1ddc07688710182 0xe40fc80d11142)) (q (w 0x1403083f906ba 0x33405a84f50092 0x88406180310172 0xce11b8049019a) (w 0x18405c803503f1 0x94c01980cd0062 0xdec01f40318092 0xd7436681710026)))))))) (q (q (q (q (q (q (q (w 0x2444202803101f2 0x3427b8677051e 0x2a400440138062 0xce278837105fe) (w 0x13d401ac0b505a1 0xc436680050026 0x1b6c2738024800b 0x19dc00286750062)) (q (w 0x141308676800b 0x4e0188062800b 0x19d401cc56101f5 0xc401c403d8062) (w 0xfe01881128073 0x1633b80050079 0x2201ec3810011 0x2fc08a81090112))) (q (q (w 0x10632780310ee6 0x102002c0050bf5 0x19b4002825d0492 0x1633a8677009e) (w 0x140a020c2410c9d 0x19dc002856108ba 0x1dc17d8298800b 0x17e2022c03100ca)) (q (w 0x112024c6050486 0x9d40e1818d038e 0x1b34006840502e2 0xc411080050a2a) (w 0x8c154803c800b 0x17c0f1808101d6 0x5c018817100ca 0x8840028605048e)))) (q (q (q (w 0x5e0b68396800b 0x5a011c0310189 0x92433a40178062 0xb542fd4005800a) (w 0xf601881710c9e 0xc427a86cd0069 0xc4006865e806b 0xf412c80458bf6)) (q (w 0x174042403d800a 0x5c40c7841d0682 0x197c018807d05fa 0x193c3b981090012) (w 0x5c400b825b000a 0x19d4018803d04ba 0x1400985fa800b 0x5e09080048027))) (q (q (w 0x4a01ec1110009 0x4e00b86970082 0xf401f82570bf5 0x1600b80050026) (w 0xc42fe800d0cc1 0x5e06589428027 0x43201ec0310319 0xc40de403f8062)) (q (w 0x16e01881c2809f 0x22202ec03102a1 0xc404d405f8062 0x18e018877280c3) (w 0x1b4a032c03103a9 0xc410540678062 0x1de018821e80df 0x8ba03dc0310451))))) (q (q (q (q (w 0xc411940818062 0x226018824a810b 0x9e2046c0310855 0xc413d40918062) (w 0x2a6018814a8137 0xad2056c031051d 0xc417040b58062 0x2f601881fc8173)) (q (w 0xc62060c0310655 0xc410840c38062 0x31e0188296818b 0xaa2064c0310475) (w 0xc415240cb8062 0x24e0188092819b 0x3ba067c03105a9 0xc400a40d18062))) (q (q (w 0x660188018802b 0x1b32005c0310015 0xc409940d38062 0x136018804c81ab) (w 0x1c2006c0310019 0xc400340718062 0x1660188058800f 0x23a06fc03101c5)) (q (w 0xc4098408f8062 0x2fe01880be81c3 0x392013c031004d 0xc409340e38062) (w 0x96018802481cb 0xfa018c031023d 0x33433a40d581aa 0xd3402640cd8bf6)))) (q (q (q (w 0x36425c8167009e 0x74001888901ee 0x2444400800f00f6 0x14069835d015a) (w 0x12341a680fe8007 0x19428e851f02ce 0x24c04780db0112 0x2444069835d1002)) (q (w 0x59a007c005015a 0x24c02680db069a 0x2cc400888901a2 0x2b4488800f0006) (w 0xe002835d01a6 0x3e26984dd0cb1 0x24c04780f501b5 0x2b4069835d1002))) (q (q (w 0x1be42c8404d800a 0x13e00282430d16 0x185c047c4cf10cd 0x13e002804f0d12) (w 0x156294829f00a9 0x15430e82430c55 0x3c02785cb0d62 0x2b41ce85290c62)) (q (w 0x136202804c801f 0x19dc026800f0cbd 0x12840bd8166801f 0x19428f80db066a) (w 0x940688093065a 0xdc4019848505fe 0x1ab4488800309e2 0xd7406980ad001e)))))) (q (q (q (q (q (w 0xc02485f68007 0x37434040038cda 0x19a2001c0030ca6 0xd8a007c64d0492) (w 0xc0078017802e 0x2bc00d88008007 0x141ae80d300f6 0x9612185f70037)) (q (w 0x19b4012801b0c09 0x198400d85f8804b 0x14338401b804a 0x6c0cb8362804b) (w 0xc00d800f0006 0x30c05480088007 0x14a401a803a801f 0x184038803c8037))) (q (q (w 0x2402f80c68067 0xee05f80330b16 0x6c01a860504ae 0x14a4001806309ea) (w 0x1f4044800e8037 0x3844a3822b00ea 0x6c336403d80c6 0x13d4031803a8037)) (q (w 0xec12e85f88077 0x6c3348661006a 0x17ea001c5290006 0x1c402d401b801a) (w 0x2fc013800e8077 0x3e055806309ea 0xee00480610075 0x3e001800f0035)))) (q (q (q (w 0xea024c05d01a9 0x34357403b8186 0x4a007c00f0006 0xc169800f0492) (w 0x19d4001800f014e 0x3e33680bb0007 0x95c2fd80350d2d 0xc294842d0cbe)) (q (w 0x21c001c66d001e 0x90c32f400f8cee 0xf407440138cea 0x196405a80e30e2a) (w 0x19dc20f860500ce 0x94201ac0130006 0xc4c15180530b0a 0x11fc2e7804b0b56))) (q (q (w 0xbc2de85c3053a 0x112c20984f90f2e 0xe3428383cb09b6 0x19ca012c0250992) (w 0x38c04d87150172 0x22ba017c64f00c6 0x18540318079010a 0x1454069802f0c1e)) (q (w 0xe3426483cb06fe 0x197c01285fb0a0e 0x540718800804b 0x38c38a800501a6) (w 0xd401286590c0a 0x9600980030022 0x92017c07d1259 0x5fc09c402b8056))))) (q (q (q (q (w 0xdb41b984b7103a 0x1ac1358329073a 0xcc02e809b007e 0x185c00280630006) (w 0x1964267813b06fe 0x15d401586890cd2 0x1b400785150a0e 0xf2c2948013004a)) (q (w 0x19da009c0050006 0x197a012c01301fa 0x2002015c2210082 0xd6002803300ba) (w 0xf61d380c10bdd 0x14300808f0bdd 0xa842ec85cf017a 0xf401980030796))) (q (q (w 0x140425b84b9006a 0x4c02880050f0a 0x20a012c02b004a 0x4e01280130f0a) (w 0x35c1ab809f1071 0xa012c37300ee 0xe741b9402b87de 0x11c04a8329003a)) (q (w 0x18c00380cf0102 0x133c033823f0cb2 0xac12c86890c0a 0x4c32f80050006) (w 0x974334401d801e 0x76009801d04ae 0x7433b80390bf5 0xae32f801304ae)))) (q (q (q (w 0x64310839d02e9 0x33c01480470192 0x8fc327806309d2 0x1a433880d3099e) (w 0x66002853f06ea 0x37c3a580930049 0x18c00380cf0052 0x1406980910c9e)) (q (w 0x136c00c823f0bf6 0x7400980030796 0x4c12b802b0a7e 0x9cc19740078cbe) (w 0x25c361807304be 0xe9c08b805708d2 0x141c1e584db025e 0x1c43ef4013899e))) (q (q (w 0x66011805d0092 0x92434480130c2e 0x4400d806d0146 0x14003800f0006) (w 0x181400080e4803b 0x62011c00d05a6 0x40034019800a 0xa6c01740018c9e)) (q (w 0xcc04b862b0012 0x18c09783a70142 0x1a2432c86170026 0x1b404880190002) (w 0xf2c26d801d0046 0x3c0018011000e 0x91c3024001800a 0x9140008007001a))))))) (q (q (q (q (w 0x97400040198002 0x600380190046 0x28412f8273006d 0x4c19486c3012e) (w 0x2c30b812f074e 0x43448659099e 0x141c00c802300da 0xb4c1e584db001e)) (q (w 0x140018011000e 0x63378007085a 0x5c000802d0199 0xe000801f014a) (w 0x200403f80b10029 0x18c01985fb01a6 0x19d2003c005003e 0xc000800704b6))) (q (q (w 0x15b43c287c2800f 0x400f8003000e 0x11405586748007 0x10c00040078006) (w 0x1c33a82210006 0xea000c0030242 0xb433a4003804e 0x240468752800f)) (q (w 0x26406340098196 0xcc2fd80d30e2a 0x1c169800100c6 0x18c163809c8017) (w 0x13bc004400f89de 0x2e12d800a8013 0x175402c808b00dd 0x1f4118822d0042)))) (q (q (q (w 0x18c019809b0012 0x1a4c004c00f09de 0x10bc20b80070016 0x3e002800105a6) (w 0x2c34980310d1d 0x1e000800f000e 0x3c4000c0010cf1 0x6a003c65f000e)) (q (w 0x2e33a80070156 0x105c00480c50005 0x400584ef0062 0xe003842d000a) (w 0x19d4006865f04b2 0x600080b70bf6 0x482002c00304ba 0x1433a800104ae))) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h81 h100 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have good : Claims4 f s2727213 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z1227 120),Z2465,Z3932⟩,⟨Z488,Z1536,Z2824,Z4138⟩,⟨Z724,Z1811,(R (R (R Z3102 u92 92) u108 108) u122 122),Z724⟩,⟨Z945,(R Z2217 u108 108),Z3467,Z945⟩⟩,⟨⟨(R u65 Z116 65),Z1341,Z2580,(R (R Z3969 u36 36) u100 100)⟩,⟨Z519,Z1560,(R u120 Z2909 120),Z519⟩,⟨Z781,(R u101 Z1938 101),(R Z3205 u122 122),Z781⟩,⟨Z1034,Z2333,Z3722,Z1034⟩⟩,⟨⟨Z184,(R u28 Z1400 28),Z2643,(R (R Z4038 u36 36) u100 100)⟩,⟨Z559,Z1592,(R u121 Z2942 121),Z559⟩,⟨Z805,(R u101 Z1999 101),Z3268,Z805⟩,⟨(R u85 Z1104 85),(R u106 Z2373 106),Z3861,(R u85 Z1104 85)⟩⟩,⟨⟨Z336,(R u85 Z1475 85),Z2688,Z4069⟩,⟨Z645,Z1646,(R u57 Z3015 57),Z645⟩,⟨Z823,(R u121 (R u106 Z2100 106) 121),(R u120 Z3301 120),Z823⟩,⟨(R u85 Z1170 85),Z2417,Z3895,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1268 121),(R Z2483 u108 108),Z3939⟩,⟨(R u106 Z495 106),Z1540,(R u120 Z2840 120),Z4145⟩,⟨Z751,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3118 57),Z751⟩,⟨Z970,(R Z2221 u108 108),Z3579,Z970⟩⟩,⟨⟨(R u65 Z126 65),Z1387,(R Z2589 u122 122),Z3974⟩,⟨Z542,Z1572,(R u57 Z2917 57),Z542⟩,⟨Z786,(R u37 Z1959 37),Z3211,Z786⟩,⟨(R Z1040 u92 92),Z2349,Z3760,(R Z1040 u92 92)⟩⟩,⟨⟨Z285,(R u28 Z1404 28),Z2647,Z4047⟩,⟨Z564,Z1598,(R u57 Z2947 57),Z564⟩,⟨Z809,(R u120 Z2045 120),Z3276,Z809⟩,⟨(R u85 Z1109 85),Z2383,Z3868,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,Z1496,Z2770,Z4076⟩,⟨(R Z665 u69 69),(R Z1655 u92 92),(R u121 Z3029 121),(R Z665 u69 69)⟩,⟨Z883,(R u106 Z2161 106),(R u120 Z3305 120),Z883⟩,⟨(R u120 Z1215 120),Z2425,(R (R Z3906 u36 36) u100 100),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R Z2487 u108 108),(R (R Z3949 u36 36) u100 100)⟩,⟨(R u106 Z500 106),Z1544,Z2850,Z4165⟩,⟨Z769,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3143 121),Z769⟩,⟨Z982,Z2233,Z3619,Z982⟩⟩,⟨⟨(R u65 Z130 65),(R Z1391 u92 92),Z2600,Z4019⟩,⟨Z546,Z1583,(R u57 Z2926 57),Z546⟩,⟨Z791,(R u37 Z1972 37),Z3259,Z791⟩,⟨(R u85 Z1062 85),(R u106 Z2361 106),Z3776,(R u85 Z1062 85)⟩⟩,⟨⟨Z293,(R u28 Z1408 28),Z2662,Z4055⟩,⟨Z602,Z1605,(R u57 Z2953 57),Z602⟩,⟨Z814,Z2052,(R u120 Z3292 120),Z814⟩,⟨(R u21 Z1144 21),Z2399,Z3876,(R u21 Z1144 21)⟩⟩,⟨⟨Z404,Z1519,(R u120 Z2792 120),(R (R Z4106 u36 36) u100 100)⟩,⟨Z671,Z1712,(R u121 Z3039 121),Z671⟩,⟨Z924,(R (R u106 Z2168 106) u122 122),Z3309,Z924⟩,⟨Z1219,Z2431,Z3919,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1337 u92 92) u122 122),Z2563,Z3960⟩,⟨(R u106 Z504 106),Z1550,(R u120 Z2894 120),(R u106 Z504 106)⟩,⟨Z775,(R u101 Z1933 101),Z3180,Z775⟩,⟨Z1018,(R u101 Z2322 101),Z3694,Z1018⟩⟩,⟨⟨Z175,(R u28 Z1396 28),Z2630,Z4027⟩,⟨Z554,Z1587,(R u121 Z2938 121),Z554⟩,⟨Z795,(R u101 Z1995 101),Z3263,Z795⟩,⟨(R u21 Z1080 21),(R u106 Z2368 106),Z3830,(R u21 Z1080 21)⟩⟩,⟨⟨Z331,(R u28 Z1412 28),(R u120 Z2680 120),Z4062⟩,⟨(R (R Z616 u92 92) u108 108),Z1636,(R u57 Z3003 57),(R (R Z616 u92 92) u108 108)⟩,⟨Z819,(R u57 Z2076 57),Z3297,Z819⟩,⟨(R u85 Z1166 85),Z2412,Z3882,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1529,Z2797,(R (R Z4113 u36 36) u100 100)⟩,⟨Z719,Z1765,Z3073,Z719⟩,⟨Z929,Z2192,Z3328,Z929⟩,⟨(R u120 Z1223 120),Z2435,Z3925,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1228 120),Z2476,Z3933⟩,⟨(R u106 Z489 106),Z1537,(R u120 Z2837 120),Z4139⟩,⟨Z730,(R (R Z1813 u97 97) u100 100),(R (R (R Z3104 u92 92) u108 108) u122 122),Z730⟩,⟨Z967,(R Z2218 u108 108),Z3517,Z967⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1349 28),Z2583,Z3971⟩,⟨Z522,Z1562,(R u120 Z2910 120),Z522⟩,⟨Z783,(R u101 Z1939 101),(R Z3206 u122 122),Z783⟩,⟨(R Z1036 u92 92),Z2339,Z3756,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z189 u100 100),(R u28 Z1401 28),Z2644,Z4041⟩,⟨Z560,Z1595,(R u121 Z2943 121),Z560⟩,⟨Z806,Z2009,Z3270,Z806⟩,⟨(R u85 Z1106 85),(R u106 Z2374 106),Z3863,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z348 u69 69),(R u85 Z1481 85),(R u120 Z2691 120),Z4070⟩,⟨Z647,Z1648,(R u121 Z3026 121),Z647⟩,⟨Z824,(R u121 Z2102 121),Z3302,Z824⟩,⟨Z1199,Z2418,Z3896,Z1199⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),(R Z2484 u108 108),Z3940⟩,⟨Z497,Z1541,(R u120 Z2841 120),Z4146⟩,⟨Z756,(R u101 Z1889 101),(R u121 Z3132 121),Z756⟩,⟨Z971,Z2222,Z3598,Z971⟩⟩,⟨⟨(R u65 Z127 65),(R Z1388 u92 92),(R Z2591 u122 122),Z3978⟩,⟨Z543,Z1574,(R u57 Z2919 57),Z543⟩,⟨Z787,(R u37 Z1961 37),Z3232,Z787⟩,⟨(R Z1041 u92 92),(R u106 Z2356 106),Z3762,(R Z1041 u92 92)⟩⟩,⟨⟨Z287,(R u28 Z1405 28),Z2649,Z4049⟩,⟨Z565,Z1599,(R u57 Z2948 57),Z565⟩,⟨Z810,Z2046,Z3280,Z810⟩,⟨(R u85 Z1110 85),Z2388,Z3873,(R u85 Z1110 85)⟩⟩,⟨⟨Z401,Z1500,Z2771,Z4078⟩,⟨(R Z668 u69 69),Z1656,(R u121 Z3036 121),(R Z668 u69 69)⟩,⟨Z920,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3306,Z920⟩,⟨Z1216,Z2427,Z3909,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1319,(R u57 Z2490 57),Z3952⟩,⟨(R u106 Z501 106),Z1545,Z2852,Z4166⟩,⟨Z771,(R u37 Z1908 37),(R u121 Z3144 121),Z771⟩,⟨(R Z985 u81 81),Z2242,Z3620,(R Z985 u81 81)⟩⟩,⟨⟨Z139,(R Z1392 u92 92),Z2615,(R (R Z4022 u36 36) u100 100)⟩,⟨Z547,Z1584,(R u121 Z2935 121),Z547⟩,⟨Z792,(R u101 Z1985 101),Z3260,Z792⟩,⟨(R u85 Z1066 85),(R u106 Z2362 106),Z3784,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u28 Z1409 28),(R u120 Z2674 120),Z4056⟩,⟨(R Z612 u92 92),Z1606,(R u57 Z3000 57),(R Z612 u92 92)⟩,⟨Z815,(R u120 Z2057 120),Z3293,Z815⟩,⟨(R u85 Z1156 85),Z2401,Z3878,(R u85 Z1156 85)⟩⟩,⟨⟨Z405,Z1520,(R u120 Z2793 120),(R (R Z4107 u36 36) u100 100)⟩,⟨Z709,(R u106 Z1755 106),(R u121 Z3040 121),Z709⟩,⟨Z925,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u120 Z3310 120),Z925⟩,⟨Z1220,Z2432,Z3922,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1338 u92 92) u122 122),Z2565,Z3964⟩,⟨(R u106 Z505 106),Z1553,(R u120 Z2906 120),(R u106 Z505 106)⟩,⟨Z777,(R u101 Z1934 101),Z3181,Z777⟩,⟨Z1019,Z2325,Z3716,Z1019⟩⟩,⟨⟨Z178,(R u28 Z1397 28),Z2639,Z4033⟩,⟨Z555,Z1588,(R u121 Z2939 121),Z555⟩,⟨Z796,(R u101 Z1996 101),Z3264,Z796⟩,⟨(R u21 Z1081 21),Z2369,Z3858,(R u21 Z1081 21)⟩⟩,⟨⟨Z333,(R u28 Z1413 28),Z2682,Z4063⟩,⟨(R (R Z617 u92 92) u108 108),Z1640,(R u57 Z3011 57),(R (R Z617 u92 92) u108 108)⟩,⟨Z820,(R u57 Z2080 57),(R u120 Z3298 120),Z820⟩,⟨(R u85 Z1167 85),Z2413,Z3883,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1530,(R Z2804 u117 117),Z4125⟩,⟨Z720,Z1782,(R (R Z3099 u108 108) u122 122),Z720⟩,⟨(R Z930 u81 81),Z2193,Z3331,(R Z930 u81 81)⟩,⟨(R u120 Z1224 120),Z2456,(R (R Z3928 u36 36) u100 100),(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1235,Z2477,Z3937⟩,⟨Z491,Z1538,(R u120 Z2838 120),Z4140⟩,⟨Z747,(R (R Z1814 u97 97) u100 100),Z3105,Z747⟩,⟨Z968,(R Z2219 u108 108),Z3519,Z968⟩⟩,⟨⟨(R u65 Z118 65),Z1367,Z2586,Z3972⟩,⟨Z531,Z1563,(R u120 Z2911 120),Z531⟩,⟨Z784,(R u101 Z1941 101),(R Z3207 u122 122),Z784⟩,⟨(R Z1037 u92 92),Z2343,Z3758,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z190 u100 100),(R u28 Z1402 28),Z2645,Z4042⟩,⟨Z561,Z1596,(R u121 Z2944 121),Z561⟩,⟨Z807,Z2011,Z3271,Z807⟩,⟨(R u85 Z1107 85),Z2379,Z3864,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1482 85),(R Z2697 u100 100),Z4071⟩,⟨Z648,(R Z1653 u92 92),(R u121 Z3027 121),Z648⟩,⟨Z825,(R u121 Z2106 121),Z3303,Z825⟩,⟨Z1213,Z2420,Z3897,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1274 121),Z2485,Z3944⟩,⟨(R u106 Z498 106),Z1542,(R u120 Z2842 120),Z4147⟩,⟨Z757,(R u101 Z1891 101),(R u121 Z3137 121),Z757⟩,⟨Z972,Z2229,Z3608,Z972⟩⟩,⟨⟨(R u65 Z128 65),(R Z1389 u92 92),(R Z2592 u122 122),Z3980⟩,⟨Z544,Z1580,(R u57 Z2921 57),Z544⟩,⟨Z789,(R u37 Z1969 37),Z3234,Z789⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2358,Z3763,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z288,(R u28 Z1406 28),Z2651,Z4050⟩,⟨Z592,Z1600,(R u57 Z2950 57),Z592⟩,⟨Z812,(R u120 Z2047 120),Z3283,Z812⟩,⟨(R u85 Z1111 85),Z2389,Z3874,(R u85 Z1111 85)⟩⟩,⟨⟨Z402,Z1513,(R u120 Z2790 120),(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z669 u69 69),(R Z1657 u92 92),(R u121 Z3037 121),(R Z669 u69 69)⟩,⟨Z922,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u120 Z3307 120),Z922⟩,⟨(R u120 Z1217 120),Z2428,Z3915,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1331,(R u121 Z2516 121),Z3954⟩,⟨Z502,Z1546,(R Z2858 u117 117),Z4167⟩,⟨Z773,(R u37 Z1911 37),Z3158,Z773⟩,⟨Z989,(R u101 Z2304 101),Z3668,Z989⟩⟩,⟨⟨Z172,Z1393,Z2616,Z4025⟩,⟨Z548,Z1585,(R u121 Z2936 121),Z548⟩,⟨Z793,(R u101 Z1986 101),Z3261,Z793⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u106 Z2366 106),Z3789,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z308,(R u28 Z1410 28),Z2677,Z4057⟩,⟨(R (R Z614 u92 92) u108 108),Z1630,(R u57 Z3001 57),(R (R Z614 u92 92) u108 108)⟩,⟨Z816,(R Z2059 u100 100),Z3294,Z816⟩,⟨(R u85 Z1157 85),Z2409,Z3880,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1521,(R u120 Z2794 120),(R (R Z4111 u36 36) u100 100)⟩,⟨Z713,(R u106 Z1758 106),(R u121 Z3041 121),Z713⟩,⟨Z926,Z2170,Z3313,Z926⟩,⟨(R u120 Z1221 120),Z2433,Z3923,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1339 u122 122),Z2567,Z3965⟩,⟨Z506,Z1557,(R u120 Z2907 120),Z506⟩,⟨Z779,(R u101 Z1936 101),Z3200,Z779⟩,⟨Z1027,Z2329,Z3719,Z1027⟩⟩,⟨⟨Z179,(R u28 Z1398 28),Z2641,Z4034⟩,⟨Z557,Z1589,(R u121 Z2940 121),Z557⟩,⟨Z797,(R u101 Z1997 101),Z3265,Z797⟩,⟨(R u21 Z1085 21),Z2370,Z3859,(R u21 Z1085 21)⟩⟩,⟨⟨Z334,(R u28 Z1414 28),(R u120 Z2684 120),Z4064⟩,⟨Z621,Z1641,(R u57 Z3012 57),Z621⟩,⟨Z821,(R u121 (R u106 Z2093 106) 121),(R u120 Z3299 120),Z821⟩,⟨(R u85 Z1168 85),Z2414,Z3885,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z447 65),Z1532,Z2806,Z4130⟩,⟨Z721,Z1785,(R (R Z3100 u92 92) u122 122),Z721⟩,⟨(R Z932 u81 81),Z2195,Z3339,(R Z932 u81 81)⟩,⟨Z1225,Z2458,Z3930,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),(R Z2482 u108 108),Z3938⟩,⟨(R u106 Z492 106),Z1539,(R u120 Z2839 120),Z4141⟩,⟨Z749,(R (R Z1815 u97 97) u100 100),(R u57 Z3106 57),Z749⟩,⟨Z969,(R Z2220 u108 108),Z3524,Z969⟩⟩,⟨⟨(R u65 Z125 65),Z1384,(R Z2588 u122 122),Z3973⟩,⟨Z541,Z1569,(R u57 Z2915 57),Z541⟩,⟨Z785,Z1957,(R Z3210 u122 122),Z785⟩,⟨(R Z1039 u92 92),Z2345,Z3759,(R Z1039 u92 92)⟩⟩,⟨⟨Z284,(R u28 Z1403 28),Z2646,Z4043⟩,⟨Z563,Z1597,(R (R u121 Z2945 121) u122 122),Z563⟩,⟨Z808,(R (R Z2034 u36 36) u56 56),Z3274,Z808⟩,⟨(R u85 Z1108 85),Z2382,Z3866,(R u85 Z1108 85)⟩⟩,⟨⟨Z395,(R u85 Z1488 85),Z2753,Z4072⟩,⟨Z660,(R Z1654 u92 92),(R u121 Z3028 121),Z660⟩,⟨Z827,(R u106 Z2150 106),(R u120 Z3304 120),Z827⟩,⟨Z1214,Z2424,Z3902,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1277 121),(R Z2486 u108 108),Z3945⟩,⟨Z499,Z1543,Z2849,Z4151⟩,⟨Z760,(R u101 Z1895 101),(R u121 Z3138 121),Z760⟩,⟨Z980,Z2230,Z3614,Z980⟩⟩,⟨⟨(R u65 Z129 65),(R Z1390 u92 92),Z2594,Z4017⟩,⟨Z545,Z1582,(R u57 Z2924 57),Z545⟩,⟨Z790,(R u37 Z1970 37),Z3258,Z790⟩,⟨(R u85 Z1060 85),Z2359,Z3775,(R u85 Z1060 85)⟩⟩,⟨⟨Z290,(R u28 Z1407 28),Z2656,(R (R Z4053 u36 36) u100 100)⟩,⟨Z596,Z1603,(R u57 Z2951 57),Z596⟩,⟨Z813,(R u120 Z2051 120),Z3291,Z813⟩,⟨Z1129,Z2392,Z3875,Z1129⟩⟩,⟨⟨Z403,Z1516,(R u120 Z2791 120),(R (R Z4105 u36 36) u100 100)⟩,⟨(R Z670 u69 69),(R Z1658 u92 92),(R u121 Z3038 121),(R Z670 u69 69)⟩,⟨Z923,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u120 Z3308 120),Z923⟩,⟨(R u120 Z1218 120),Z2430,Z3918,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1336 u92 92) u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3958⟩,⟨(R u106 Z503 106),Z1547,(R u120 Z2889 120),(R u106 Z503 106)⟩,⟨Z774,(R u101 Z1932 101),Z3179,Z774⟩,⟨Z1016,(R u101 Z2311 101),Z3670,Z1016⟩⟩,⟨⟨Z173,(R u28 Z1395 28),Z2618,Z4026⟩,⟨Z550,Z1586,(R u121 Z2937 121),Z550⟩,⟨Z794,(R u101 Z1987 101),Z3262,Z794⟩,⟨Z1076,(R u106 Z2367 106),Z3792,Z1076⟩⟩,⟨⟨Z309,(R u28 Z1411 28),(R u120 Z2678 120),Z4058⟩,⟨(R (R Z615 u92 92) u108 108),Z1635,(R u57 Z3002 57),(R (R Z615 u92 92) u108 108)⟩,⟨Z818,Z2064,(R u120 Z3295 120),Z818⟩,⟨(R u85 Z1159 85),Z2411,Z3881,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1527,(R u120 Z2795 120),(R (R Z4112 u36 36) u100 100)⟩,⟨Z718,(R (R Z1761 u97 97) u100 100),Z3052,Z718⟩,⟨Z927,Z2191,Z3327,Z927⟩,⟨Z1222,Z2434,Z3924,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1340 u92 92) u122 122),Z2579,Z3966⟩,⟨Z512,Z1559,(R u120 Z2908 120),Z512⟩,⟨Z780,(R u101 Z1937 101),Z3204,Z780⟩,⟨Z1031,Z2332,Z3721,Z1031⟩⟩,⟨⟨Z181,(R u28 Z1399 28),Z2642,Z4035⟩,⟨Z558,Z1591,(R u121 Z2941 121),Z558⟩,⟨Z804,(R u101 Z1998 101),Z3267,Z804⟩,⟨(R u85 Z1103 85),(R u106 Z2372 106),Z3860,(R u85 Z1103 85)⟩⟩,⟨⟨Z335,(R u21 Z1449 21),(R u120 Z2686 120),(R (R Z4067 u36 36) u100 100)⟩,⟨Z622,Z1642,(R u57 Z3014 57),Z622⟩,⟨Z822,(R u121 (R u106 Z2096 106) 121),Z3300,Z822⟩,⟨(R u85 Z1169 85),Z2416,Z3886,(R u85 Z1169 85)⟩⟩,⟨⟨Z455,Z1533,Z2823,Z4132⟩,⟨Z723,Z1808,(R (R (R Z3101 u92 92) u108 108) u122 122),Z723⟩,⟨(R Z934 u81 81),Z2214,Z3341,(R Z934 u81 81)⟩,⟨(R u120 Z1226 120),Z2460,Z3931,(R u120 Z1226 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
