import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472861) (lf 3522847) (lf 9518817198302440767492)) (node (lf 7674566190327676371080) (lf 1794255) (lf 3187075) (lf 7674566190327676371080)) (node (lf 123705863954585) (lf 141302345474257) (lf 123705863954585) (lf 123705863954585)) (node (lf 16040583343) (lf 111225898279995991999184944) (lf 16040583343) (lf 16040583343))) (node (node (lf 10000343173) (lf 106115691405495) (lf 3391797) (lf 10000343173)) (node (lf 1237015) (lf 16040845519) (lf 16912711708) (lf 1237015)) (node (lf 1368103) (lf 13208337187768711561254) (lf 1368103) (lf 1368103)) (node (lf 132504104607917) (lf 140754200363192) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7305658333200028598407) (lf 11806492703664571285536) (lf 3547567) (lf 7305658333200028598407)) (node (lf 828750302635262088) (lf 778263) (lf 13087719478) (lf 828750302635262088)) (node (lf 10920940888539839889416) (lf 132506789404841) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1396149973036711958) (lf 2105473) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 86321394720901) (lf 5302181895) (lf 3457381) (lf 86321394720901)) (node (lf 8117414157133615890572) (lf 139103053652125) (lf 2064608) (lf 8117414157133615890572)) (node (lf 11879686309) (lf 139104396091565) (lf 11879686309) (lf 11879686309)) (node (lf 136901614280857) (lf 3252619) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 1597573) (lf 35738356244511) (lf 3375401) (lf 1597573)) (node (lf 1543675923) (lf 14832738501) (lf 3383707) (lf 1543675923)) (node (lf 123708011454617) (lf 1153045214564941984) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737416572945) (lf 9445818464106941382832) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13221666949) (lf 140200686117039) (lf 3522869) (lf 13221666949)) (node (lf 100615582834835) (lf 123709085573321) (lf 12215148598) (lf 100615582834835)) (node (lf 56628540153895) (lf 131407143297191) (lf 56628540153895) (lf 56628540153895)) (node (lf 8855301943827363070096) (lf 17249050845) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 1188959098322862084) (lf 9445602264933327044768) (lf 3342667) (lf 1188959098322862084)) (node (lf 87421711769747) (lf 14832853147) (lf 126456722931776) (lf 87421711769747)) (node (lf 8560118009301034123400) (lf 136904835899593) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 855785096552431766) (lf 141304359002305) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1171471) (lf 927851487757353094) (lf 3424615) (lf 1171471)) (node (lf 87421577519247) (lf 8523604047) (lf 16644882534) (lf 87421577519247)) (node (lf 8707709976289488437388) (lf 69826572574823) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136901614182553) (lf 3449251) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1335443) (lf 69823350956087) (lf 3162411) (lf 1335443)) (node (lf 29139004465171) (lf 7449731143) (lf 3539327) (lf 29139004465171)) (node (lf 1368227) (lf 1876069) (lf 1368227) (lf 1368227)) (node (lf 106114751783081) (lf 811059) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 4764852231) (lf 140200551833775) (lf 3473719) (lf 4764852231)) (node (lf 819742003734659206) (lf 114912724066449) (lf 2064419) (lf 819742003734659206)) (node (lf 127005875314855) (lf 127558852591782) (lf 127005875314855) (lf 127005875314855)) (node (lf 1482805) (lf 69826438225983) (lf 1482805) (lf 1482805))) (node (node (lf 110512261111943) (lf 1630403) (lf 3539285) (lf 110512261111943)) (node (lf 120407194820755) (lf 6241869853) (lf 15436636262) (lf 120407194820755)) (node (lf 1532077) (lf 136904835670185) (lf 1532077) (lf 1532077)) (node (lf 104465886920854) (lf 141304224686305) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 113809185431687) (lf 1044949476249747652) (lf 3178861) (lf 113809185431687)) (node (lf 8191210140627843072142) (lf 140202833862863) (lf 2064491) (lf 8191210140627843072142)) (node (lf 7449600047) (lf 140203907735783) (lf 7449600047) (lf 7449600047)) (node (lf 1548349) (lf 3178761) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 69823216705591) (lf 3326251) (lf 1409359877)) (node (lf 86321931657363) (lf 16040730831) (lf 12886147136) (lf 86321931657363)) (node (lf 55528088969221) (lf 13134568226422339960868) (lf 55528088969221) (lf 55528088969221)) (node (lf 132504104607919) (lf 2039989) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 13355786375) (lf 11806492703664705601584) (lf 3408193) (lf 13355786375)) (node (lf 720660063086346376) (lf 761925) (lf 16644374568) (lf 720660063086346376)) (node (lf 6715398561535624495238) (lf 62129454243881) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11363464594523139899412) (lf 14093884496544365527102) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 110511187435657) (lf 125907571875973) (lf 3318163) (lf 110511187435657)) (node (lf 86322065875085) (lf 139103053766813) (lf 2064579) (lf 86322065875085)) (node (lf 4094042157) (lf 1958123) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 141303956119745) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 927837190414786694) (lf 1044949476249731208) (lf 3482023) (lf 927837190414786694)) (node (lf 35736342749201) (lf 141302345490653) (lf 2064632) (lf 35736342749201)) (node (lf 12819226791) (lf 9372026984762365821102) (lf 12819226791) (lf 12819226791)) (node (lf 33538661785629) (lf 3490077) (lf 33538661785629) (lf 33538661785629))))) (node (node (node (node (lf 1106053) (lf 139100905906333) (lf 3211559) (lf 1106053)) (node (lf 7674638256168252850312) (lf 1053962173398220994) (lf 3219847) (lf 7674638256168252850312)) (node (lf 106113677893785) (lf 141302345375905) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450033) (lf 111225898279995991730552880) (lf 1450033) (lf 1450033))) (node (node (lf 13221568645) (lf 106115691372719) (lf 3424565) (lf 13221568645)) (node (lf 2080563207) (lf 14966972559) (lf 126454441230366) (lf 2080563207)) (node (lf 30239724216359) (lf 131407277777095) (lf 30239724216359) (lf 30239724216359)) (node (lf 8855234388183685070992) (lf 8523833435) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 1122313) (lf 106115691421873) (lf 3162443) (lf 1122313)) (node (lf 17044376608787) (lf 581655) (lf 16644489270) (lf 17044376608787)) (node (lf 10920940892388331913224) (lf 136904835915977) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1396146124410372118) (lf 70927023743041) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 112710479093893) (lf 6912794631) (lf 3539301) (lf 112710479093893)) (node (lf 86441664234464075638292494) (lf 1135028616763637916) (lf 17047486590) (lf 86441664234464075638292494)) (node (lf 12685025453) (lf 139104127393965) (lf 12685025453) (lf 12685025453)) (node (lf 106115288604825) (lf 3293443) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1204359) (lf 69823350956091) (lf 3408169) (lf 1204359)) (node (lf 10109040946669330530323) (lf 15906480325) (lf 3408255) (lf 10109040946669330530323)) (node (lf 123708011454609) (lf 1153045214564843680) (lf 123708011454609) (lf 123708011454609)) (node (lf 62126769446953) (lf 9445818463007429755056) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 13221798021) (lf 105015911309471) (lf 3359031) (lf 13221798021)) (node (lf 87421443301511) (lf 132505178595529) (lf 15436374118) (lf 87421443301511)) (node (lf 56627600613383) (lf 130857454854342) (lf 56627600613383) (lf 56627600613383)) (node (lf 3691421747) (lf 16980353213) (lf 3691421747) (lf 3691421747))) (node (node (lf 84122371432583) (lf 9445602263833815416992) (lf 3490127) (lf 84122371432583)) (node (lf 102815008792731) (lf 14967070875) (lf 131954281152576) (lf 102815008792731)) (node (lf 8560118009301034107016) (lf 136905372803273) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 104465954168998) (lf 141304358969569) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 17043571204103) (lf 1035941177349128326) (lf 3457383) (lf 17043571204103)) (node (lf 122606218076303) (lf 8523603999) (lf 16913317990) (lf 122606218076303)) (node (lf 3288719399) (lf 62129856897103) (lf 3288719399) (lf 3288719399)) (node (lf 9150449853405433594024) (lf 3514795) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 1597587) (lf 35738356146207) (lf 3195179) (lf 1597587)) (node (lf 3556941843) (lf 100949364644900102929432590) (lf 16644177936) (lf 3556941843)) (node (lf 1351717) (lf 13134568226422340206660) (lf 1351717) (lf 1351717)) (node (lf 97318524493969) (lf 203417839222834) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 2617434119) (lf 9371810785588751548590) (lf 3506487) (lf 2617434119)) (node (lf 84122774184073) (lf 132506252353737) (lf 2064547) (lf 84122774184073)) (node (lf 127004935774343) (lf 1908841) (lf 127004935774343) (lf 127004935774343)) (node (lf 1387141674136125476) (lf 14093889002893577404510) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 110510650499205) (lf 1613893) (lf 3359063) (lf 110510650499205)) (node (lf 981871590655615122) (lf 6241755165) (lf 2031683) (lf 981871590655615122)) (node (lf 1532079) (lf 893035) (lf 1532079) (lf 1532079)) (node (lf 106115288719529) (lf 141304224686273) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 113810124972175) (lf 936859236700815496) (lf 3375473) (lf 113810124972175)) (node (lf 1318945) (lf 123710025097375) (lf 2064619) (lf 1318945)) (node (lf 11879702695) (lf 132507192058063) (lf 11879702695) (lf 11879702695)) (node (lf 35738222026805) (lf 3293449) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 4630618117) (lf 69823216705567) (lf 3440941) (lf 4630618117)) (node (lf 86321931657349) (lf 14027448463) (lf 2031768) (lf 86321931657349)) (node (lf 55528894275589) (lf 1892455) (lf 55528894275589) (lf 55528894275589)) (node (lf 106114751766697) (lf 2072805) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 11208417415) (lf 11806492703664705601568) (lf 3440961) (lf 11208417415)) (node (lf 828750302635278484) (lf 565269) (lf 16912810024) (lf 828750302635278484)) (node (lf 8486285992611741450374) (lf 62129454227497) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1387141674136010772) (lf 140754603065566) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 110512261243017) (lf 1026932878448541828) (lf 3514795) (lf 110512261243017)) (node (lf 8117288054694580748428) (lf 139103322218701) (lf 2031816) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 62129722662989) (lf 7315267629) (lf 7315267629)) (node (lf 136901614297257) (lf 3162371) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 44532435656717) (lf 12175328519692063703106) (lf 3539315) (lf 44532435656717)) (node (lf 35736342732817) (lf 123710025212065) (lf 17047683198) (lf 35736342732817)) (node (lf 11745419407) (lf 70926084202605) (lf 11745419407) (lf 11745419407)) (node (lf 139101174472891) (lf 3359007) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1204357) (lf 7084401006900703232156) (lf 3227943) (lf 1204357)) (node (lf 7674638256168252833928) (lf 7315497029) (lf 3416479) (lf 7674638256168252833928)) (node (lf 123705863938201) (lf 1153045214564942032) (lf 123705863938201) (lf 123705863938201)) (node (lf 26941189333009) (lf 111225898279994892218925104) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 13221601413) (lf 106115691372703) (lf 3473717) (lf 13221601413)) (node (lf 3691241495) (lf 8781650092566125265038) (lf 16644292638) (lf 3691241495)) (node (lf 56628003282983) (lf 131407277777063) (lf 56628003282983) (lf 56628003282983)) (node (lf 8855301943827497320592) (lf 8255135803) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 22541129293831) (lf 141300197728433) (lf 3244363) (lf 22541129293831)) (node (lf 32437673631771) (lf 188022797156374) (lf 16912924726) (lf 32437673631771)) (node (lf 6789194545579406164104) (lf 136904835915945) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1396149973036613654) (lf 141304359002361) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 112711552966797) (lf 127007486189767) (lf 3359079) (lf 112711552966797)) (node (lf 86441664369572614550798358) (lf 1826911) (lf 16644866148) (lf 86441664369572614550798358)) (node (lf 15906250925) (lf 8855504637150434525356) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184553) (lf 3326211) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1335431) (lf 35738356211759) (lf 3457321) (lf 1335431)) (node (lf 10134659219) (lf 13758931085) (lf 3441023) (lf 10134659219)) (node (lf 319523) (lf 1153045214430625952) (lf 319523) (lf 319523)) (node (lf 62125695639569) (lf 1007715) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 1105927) (lf 140200551866551) (lf 3408183) (lf 1105927)) (node (lf 100615985504407) (lf 114912858284177) (lf 2031651) (lf 100615985504407)) (node (lf 88859811120685952352403462) (lf 130857454854310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 3959857203) (lf 1153060608667254972) (lf 3959857203) (lf 3959857203))) (node (node (lf 110510650499207) (lf 581699) (lf 3375445) (lf 110510650499207)) (node (lf 120407194837147) (lf 122060556427418) (lf 16644571200) (lf 120407194837147)) (node (lf 10994736881380318609442) (lf 136905372803241) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 104465954168982) (lf 141304224751841) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 25840603766799) (lf 128107132035269) (lf 3506535) (lf 25840603766799)) (node (lf 8191075032088930599054) (lf 140202833862875) (lf 2031723) (lf 8191075032088930599054)) (node (lf 4228259887) (lf 62129856897071) (lf 4228259887) (lf 4228259887)) (node (lf 4228358203) (lf 3547567) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 873787397950718084) (lf 69823350956079) (lf 3244331) (lf 873787397950718084)) (node (lf 3557007381) (lf 14027448519) (lf 16912613392) (lf 3557007381)) (node (lf 29140078370853) (lf 13134568226422340206628) (lf 29140078370853) (lf 29140078370853)) (node (lf 132503030849705) (lf 2072825) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 4764917767) (lf 1581121) (lf 3522871) (lf 4764917767)) (node (lf 101715631349911) (lf 123709085524113) (lf 98967321215016) (lf 101715631349911)) (node (lf 127005875364007) (lf 62129454243941) (lf 127005875364007) (lf 127005875364007)) (node (lf 1387141674136125460) (lf 14093889002893577273406) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 92919001325701) (lf 6778626117) (lf 3424599) (lf 92919001325701)) (node (lf 85837127663781805736280084) (lf 139103322218715) (lf 2031811) (lf 85837127663781805736280084)) (node (lf 1053944579064430754) (lf 909419) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 106115288719513) (lf 141304224555201) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 96217938911367) (lf 1044945627757707400) (lf 3408241) (lf 96217938911367)) (node (lf 18144022470673) (lf 140202833862815) (lf 16644964464) (lf 18144022470673)) (node (lf 12819243183) (lf 140203907735759) (lf 12819243183) (lf 12819243183)) (node (lf 35738221977645) (lf 3358995) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 4630683653) (lf 69823216672799) (lf 3457325) (lf 4630683653)) (node (lf 99516071190661) (lf 14966972615) (lf 2064536) (lf 99516071190661)) (node (lf 8412526037914533249156) (lf 13208364209916567371846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 132503030833321) (lf 2072757) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 13355901063) (lf 96718788228421268288176160) (lf 3473729) (lf 13355901063)) (node (lf 828746454143238280) (lf 186923151294484) (lf 16644472884) (lf 828746454143238280)) (node (lf 1384489) (lf 136905372803303) (lf 1384489) (lf 1384489)) (node (lf 1499191) (lf 140754603065534) (lf 1499191) (lf 1499191))) (node (node (lf 24740957921293) (lf 1630279) (lf 3375461) (lf 24740957921293)) (node (lf 8117414157133615939732) (lf 123709890863261) (lf 2064584) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 62129722662957) (lf 7315365933) (lf 7315365933)) (node (lf 136901614297241) (lf 3187075) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 114908697059465) (lf 1695949) (lf 3252619) (lf 114908697059465)) (node (lf 88521357631641) (lf 141302345490641) (lf 17047715966) (lf 88521357631641)) (node (lf 16040452263) (lf 62129856946225) (lf 16040452263) (lf 16040452263)) (node (lf 139100906021021) (lf 3408159) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1335429) (lf 1564735) (lf 3309863) (lf 1335429)) (node (lf 1204243) (lf 14027432133) (lf 3359103) (lf 1204243)) (node (lf 123705863905425) (lf 1013431976714698912) (lf 123705863905425) (lf 123705863905425)) (node (lf 26941055115281) (lf 132507192074449) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 11074183301) (lf 140200686117047) (lf 3506485) (lf 11074183301)) (node (lf 87421443301523) (lf 1712209) (lf 16912728094) (lf 87421443301523)) (node (lf 30239321546759) (lf 128108608413863) (lf 30239321546759) (lf 30239321546759)) (node (lf 8855301943827497287824) (lf 17249050861) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 22541129293829) (lf 9445602264933595545760) (lf 3293515) (lf 22541129293829)) (node (lf 50029859676187) (lf 14967087323) (lf 15033958464) (lf 50029859676187)) (node (lf 8560118005452542083208) (lf 128108608430249) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 105015642742935) (lf 141304359002337) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 918828891648401540) (lf 127007083520135) (lf 3408231) (lf 918828891648401540)) (node (lf 86441664369572614550765582) (lf 8523604059) (lf 16913301604) (lf 86441664369572614550765582)) (node (lf 15906218125) (lf 1957999) (lf 15906218125) (lf 15906218125)) (node (lf 136902151184537) (lf 3350935) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1597575) (lf 35738356211743) (lf 3522857) (lf 1597575)) (node (lf 1220629) (lf 15906480269) (lf 3506559) (lf 1220629)) (node (lf 1351843) (lf 6913040483) (lf 1351843) (lf 1351843)) (node (lf 62126769446929) (lf 1007667) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 2617319431) (lf 105015642808479) (lf 3424567) (lf 2617319431)) (node (lf 100615582834823) (lf 123709085556937) (lf 2031779) (lf 100615582834823)) (node (lf 100616656707719) (lf 1071984270166769830) (lf 100616656707719) (lf 100616656707719)) (node (lf 3557187603) (lf 2089087) (lf 3557187603) (lf 3557187603))) (node (node (lf 110511187370119) (lf 1614019) (lf 3424597) (lf 110511187370119)) (node (lf 120407060603027) (lf 1810525) (lf 16913006656) (lf 120407060603027)) (node (lf 1433773) (lf 132506789159081) (lf 1433773) (lf 1433773)) (node (lf 101167352037526) (lf 141304224751809) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43432789811215) (lf 128107132035209) (lf 3539303) (lf 43432789811215)) (node (lf 8191210140627843104918) (lf 123710025195679) (lf 2031851) (lf 8191210140627843104918)) (node (lf 7449485359) (lf 69826572574767) (lf 7449485359) (lf 7449485359)) (node (lf 104466222637210) (lf 3383707) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 1089541) (lf 69823350956063) (lf 3309867) (lf 1089541)) (node (lf 3556941829) (lf 14966989007) (lf 11275534376) (lf 3556941829)) (node (lf 55528894308389) (lf 13134550210374361710628) (lf 55528894308389) (lf 55528894308389)) (node (lf 106114751783057) (lf 2040037) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 11208302727) (lf 11806208975238779502624) (lf 3375425) (lf 11208302727)) (node (lf 101715094446217) (lf 132506252353681) (lf 105564391079976) (lf 101715094446217)) (node (lf 127005875298439) (lf 57731273498665) (lf 127005875298439) (lf 127005875298439)) (node (lf 1387137825643986964) (lf 14093889002892771967038) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 110511187370117) (lf 6778560517) (lf 3490135) (lf 110511187370117)) (node (lf 85837127663781805736230924) (lf 123709890977949) (lf 2064451) (lf 85837127663781805736230924)) (node (lf 1417261) (lf 1941739) (lf 1417261) (lf 1417261)) (node (lf 136902151184567) (lf 141303956250849) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 783713206245908614) (lf 1044949476249747592) (lf 3457393) (lf 783713206245908614)) (node (lf 35736342749213) (lf 1144036915530023070) (lf 16913399920) (lf 35736342749213)) (node (lf 16040468655) (lf 8855513644349823500462) (lf 16040468655) (lf 16040468655)) (node (lf 35738221977629) (lf 3440925) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 9463472261) (lf 69823216607263) (lf 3375413) (lf 9463472261)) (node (lf 810733704834072708) (lf 16040714439) (lf 16644276252) (lf 810733704834072708)) (node (lf 8412526040113556504708) (lf 13208364209916567371814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106114751766673) (lf 17249018041) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13356032135) (lf 11806492703664705503264) (lf 3522881) (lf 13356032135)) (node (lf 828750302635278472) (lf 778311) (lf 16912908340) (lf 828750302635278472)) (node (lf 10920940892388331929636) (lf 132506789404873) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1396149973036711974) (lf 140754602934462) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 42333143965709) (lf 6912860231) (lf 3391845) (lf 42333143965709)) (node (lf 8117414157133615939724) (lf 139103322218653) (lf 2031840) (lf 8117414157133615939724)) (node (lf 90673421238059478307602444) (lf 13429734148749316948012) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101716973658265) (lf 3227907) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 6493974569610265067656) (lf 1794253) (lf 3449251) (lf 6493974569610265067656)) (node (lf 88521357598865) (lf 123710025113761) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819226767) (lf 70926084186193) (lf 12819226767) (lf 12819226767)) (node (lf 139101174472877) (lf 3490079) (lf 139101174472877) (lf 139101174472877))))))
set_option maxRecDepth 65536 in
private def p1652298 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d422fc48508bd 0x114e244845288eb 0x70227fc4890855 0x123421983b5071e) (w 0x115422b83e907d6 0x2940d581c087d3 0x1406244848688ab 0x12de26681e9096d)) (q (w 0x140e1cc839d09f1 0xf3e1e783cd098d 0xf3c27083d9099d 0x131e08080be879f) (w 0x12fa282c30f0639 0x121421c4507872a 0x142e0f384b68a13 0x12dc28581e30971))) (q (q (w 0x77c0f084b883c7 0x108e23f842283bf 0xe8225bc4ff083d 0x4c4198450b86a2) (w 0x142628484208a1b 0x125c24c81e50935 0x11fc227449783c6 0xfde06b82bd07ee)) (q (w 0x77c25a81e90979 0x113e10883b483bf 0x10da24cc489086d 0x108c0dd44b589fe) (w 0xe8221dc2370876 0x66c0aa434b8696 0x144607e80ec8a1f 0xc32289c42b037d)))) (q (q (q (w 0x122423945158566 0x141a28bc46508e7 0xfac1fc45078732 0x105c22c844687d7) (w 0x12f21fcc14d04f6 0x1062223c39d072a 0xc5a20cc14d07ce 0xa1c13b45198722)) (q (w 0x5840aa428784ea 0x147624284208a37 0x135625784d50029 0x147e0ec81e90985) (w 0x121a290c22d02a9 0x142412044998932 0x149624484648a47 0xc2a20bc4170299))) (q (q (w 0x121a293c10105ea 0xb24184447388e6 0xd1c09981488593 0x6960b081a4890f) (w 0xa0a294c131039d 0xc3414e82c70512 0x8c40d2452b8616 0x6960e48149028e)) (q (w 0xe2a067c0cf0599 0x92a0cec361033a 0x6ea081c1030402 0xd8608b818b0a46) (w 0xe2e21084850815 0x10ba210c09b0181 0xf7a217c48d08fe 0x1216000841508fa))))) (q (q (q (q (w 0x5520dfc1ab037d 0xc5a0fec1fd0406 0xf9c1f24203822e 0xf9e22d845687cb) (w 0xcec22bc117027d 0x6d4284823a8a47 0xf841ef80008477 0xf861f7851287bf)) (q (w 0x10d21f7c3ed081d 0xfb4214440f87da 0x10a6242814c87db 0x9ea20ac4150299) (w 0x11e423b4435888a 0x11de0c58522888b 0x382227c38f089d 0xe3c1da448580c2))) (q (q (w 0xf741ed80008a27 0x141c08b84e687b7 0x114c20f43dd872e 0x103623c840c8a5b) (w 0x1022297c0c901b9 0x10ae21585318912 0x302299c0cd01b9 0x14de0f4853580b6)) (q (w 0x4e229cc39509f9 0x5e41d081dd03d2 0xfc0888539077a 0x14e625b81b4807f) (w 0xca401f83950939 0xf3427e403f864e 0x1382193c03f09c6 0xfc19383c50796)))) (q (q (q (w 0x6dc1c88314807f 0xca61b483b2864f 0xe4606280c707f1 0x12321e2c4730705) (w 0x58c0d143cd88fe 0x68e124824702ee 0xc72239c2f5077d 0xdc05f44e38a2e)) (q (w 0xe0623a83808a2f 0x11d616d82af0619 0x11aa1e6c3cd08d1 0x14c4232446b88f2) (w 0x14c602b842088cb 0x10a229dc06d0721 0x314061806b00da 0x1ae07a80e501ce))) (q (q (w 0x89c1de83250395 0x13f417584a680db 0xc961bd83b8818b 0x2ea1dcc47908c1) (w 0xe82010c0bf0042 0x922230c3d7067a 0x6840aa453d82e6 0x91c12582210446)) (q (w 0x150611081548a7f 0x72a065c0cb03dd 0xd9c1954543844e 0x5d60ba851a8a8b) (w 0xef201cc0390661 0xf94000417782ee 0x35c02e839087cb 0x72a06ac0f501aa)))))) (q (q (q (q (q (w 0x148206bc2230a7a 0x5f40e543918462 0xeda118c231077a 0xda411e84998932) (w 0xc3c18f451b8786 0x1400180b08a43 0xbac10b851a8163 0x10fe220843e8a37)) (q (w 0x3c229ec2070395 0x5ee11781c902f6 0x7322a3c1730391 0x89c0e645498722) (w 0x12540c684f68a97 0xacc19f82768a9b 0x15461e683b68a9f 0x552234c47f08d1))) (q (q (w 0x15120ffc1ff03f6 0x5dc0ff447f84ba 0x88c2a3824882ef 0x132e0c684ca8a8b) (w 0x153a200c4410801 0x294262444184ce 0x9441354547894e 0xdde1ac837684d7)) (q (w 0x96a128c25104d1 0x44409c425b849e 0x4ee088813a8273 0xd92134c35906f1) (w 0x43c08e435786ae 0x47e087811e823b 0x5d21acc39507b9 0xf5c1a54175821e)))) (q (q (q (w 0xd7e1a9835e8697 0x121a086c10d0259 0x93c295412d80a2 0x5de122817686cb) (w 0x22a000c3e30001 0x10440a6408b87ea 0x536209814c848b 0x57a1bcc41d02bd)) (q (w 0x110c13d415f8836 0x9ee224827a87bb 0xe4a149c44b0525 0x12241fd439388f6) (w 0x22e244808a87c7 0xffa1bcc47906f1 0x116c14943f588b6 0x91624082448527))) (q (q (w 0x5321eec48107b9 0x11f4202414d8906 0xfce22c83f287f7 0x52000c4590001) (w 0x136400a424f849e 0x1016260801487ff 0xa0a00ac4d10029 0x2414140138026)) (q (w 0x3e00782828013 0x1012141c4b307fd 0x12ac00a43ff8952 0x5de1218176802b) (w 0x8da121c117064d 0xc9e1078455096a 0x6ca18cc1170631 0x1102202c1170a32))))) (q (q (q (q (w 0x7dc2504411809e 0x147422f84048827 0x3c00984d4880b 0x135220dc4ef0012) (w 0x70220ec0af0152 0x47a220c20f014a 0xd1c096814702c2 0x87422a412d8266)) (q (w 0xacc1a782768267 0x11260d584408887 0x22e0d780c30115 0x51c0e5822d02e9) (w 0x30e09883410292 0x1bc072853b01cd 0x7dc19340e581ce 0x6ac29c845482eb))) (q (q (w 0x8a4124422d841e 0x15020bbc1ff02ee 0x92c1238197033e 0x8a61118248833f) (w 0x65e0cf81ff032e 0x50a0bbc177048d 0x4ac214419f87de 0x48409f4249824a)) (q (w 0xda4094831e864f 0x4a42904341861e 0x89611281cc8897 0x21222cc33b09c9) (w 0xc7222dc06100a6 0x21223cc30f06d2 0x1840298009055a 0xf74238835e80a7)))) (q (q (q (w 0x56c1af42ad86a6 0xd601a832086bf 0x5be0b7816b0a41 0x93a01ac0330069) (w 0xeea087c10f0056 0x4840e8424f86ea 0xf7624c823e86eb 0xb8617082d90835)) (q (w 0x13fc280844f0381 0x112c1488320889f 0xa46094830f066e 0x102223dc40f08dd) (w 0x6640aa43e187c2 0x13fc0e041998342 0x96c13a41a1886e 0x8442274287850e))) (q (q (w 0xcac0be8138889f 0x8c138447d8662 0x96c138448184ee 0x120e0c484ca84e3) (w 0x712243c18106ed 0x96c13941c588f6 0xcac01f832c8913 0xaa4185403f875e)) (q (w 0x1e224cc2f3075f 0xbbc07780ed02fe 0xddc1de417f8502 0x1a603480828953) (w 0x302255c29d04d5 0x5da04ec057013a 0x6641144177844e 0x66629f81fb03fe))))))) (q (q (q (q (q (q (w 0xe2113c4450705 0xdc05e4039806e 0xf240bb4037839e 0x6661e9819882ef) (w 0x12c07f80ab017d 0x3fe1b483b68097 0xc52085c10b032d 0xc2a0cbc30f066a)) (q (w 0x15421043c98566 0xf4e1ca84d680ab 0x34e082810101a5 0x6d214dc29b01e1) (w 0x8041d64421812a 0x9c62408270896b 0x2e2260c2070381 0x7e04d80e1003e))) (q (q (w 0xc22265c189047d 0xe414344d1820a 0xc1a18267072e 0xb2616582c88073) (w 0x7060d582110381 0x2e2165c18b0705 0xf4c2694383809e 0x1366159827887a7)) (q (w 0x2fa28cc131028d 0xda295c0af009e 0xa405e4037815e 0x67c23140238046) (w 0xcb414f8250833f 0x16c05f42518662 0x93e178824e8a73 0x143a1fdc3fb0219)))) (q (q (q (w 0xa412d41918322 0x14ee0ed850a8a1f 0x14fe15482af001d 0xc7a2a0c2070399) (w 0xdc401f431f8aa2 0x59e0b38356807f 0xe54256428f851e 0x16c05c44ad8962)) (q (w 0xa5e14b830c8963 0xc2a01fc33d007d 0x143a19ec107056e 0x244045450f8512) (w 0x24619c83408117 0x5d219cc33508f1 0xc096417581ee 0x42e1ea810a825b))) (q (q (w 0x69e0d3814f0351 0x4b20d4c3370895 0xa4143412d80a2 0xc3c101434184ea) (w 0xa3e14780e08407 0xd4214444b875a 0x6cc0b681ed0112 0x6fc0e1813f036e)) (q (w 0x6ac20783ef07da 0x6ca0b6c4ad0252 0xfb40b6813f02b2 0x56609481ab07de) (w 0x5bc0b883e1027d 0x5b60d48129066e 0x7401a80890001 0x13fc0db83170386))))) (q (q (q (q (w 0x102c204851d08be 0x45c18783d30356 0x762568129066e 0xfb40ac8019036d) (w 0xd7a00cc3d30356 0xc5c18a828506fa 0x50409f801908c6 0x105c1228471003a)) (q (w 0x5b41878129066e 0x6a41aa81170356 0xe941c9401d895a 0xd414282ac806b) (w 0xc541be815b003a 0xf4c00c8463062e 0x4fc0d483550522 0xc3c09483370282))) (q (q (w 0xd609481c28033 0x27a044c2b50619 0xc220acc00b0006 0x68411c415b852e) (w 0xeda0b6c2110356 0x134244416f878a 0xb9c1d9404d8006 0x12b403541718746)) (q (w 0x35625680d480d7 0xf6a0d0c4ad0491 0x12b41f241a9895a 0x7b625683de8387) (w 0x105a000c4ad0001 0x12b40724245895a 0x926256841881cb 0x532142c4ad0829)))) (q (q (q (w 0x12b41fc414d895a 0x26404d84d48523 0xab60908144852f 0xc3c1b48335063d) (w 0x6a60d483f0863f 0x9ea1aac39709cd 0x45c0db41c38386 0x53c0a9820486bf)) (q (w 0x8160fb842082a7 0x3021bec39509e5 0x6da1c9c0bf011a 0xdf427743a3896e) (w 0xe9609481be86fb 0x6cc10c815d0039 0x13fc28e81ab074a 0x117c18a84090a4a))) (q (q (w 0xcdc18781170816 0x145a0aec13f003b 0x2b4263403b8076 0xf4135421980b6) (w 0xece2848238862b 0xcdc094811702b9 0xf1602c827682bb 0xf6e0d681af0341)) (q (w 0xa420d4c1a90091 0x1194290436d86da 0xd6c14843df88ae 0x45c0d943e186ba) (w 0x46412b83168367 0x95e15a83068233 0x12d21f2c0990a5d 0x21f6c3d505be)))))) (q (q (q (q (q (w 0x7dc0dd4127824e 0xf4428a43f1822e 0x10560ea854a87f3 0x49612f81250521) (w 0x14520c2c1850509 0x61c0c24291820a 0x5ac0d48140830b 0xf4c0f68285030a)) (q (w 0x82410982848283 0x6840a0813e82d7 0xb7c148413f87a6 0x4540fc81ba8283) (w 0x4fe0d6813e822b 0xa0a0c2c1d50a85 0xdf40aa4187815e 0x6861be836482ab))) (q (q (w 0xe420d6c37d03f9 0xdf40ff41fd86fa 0x8261be854883ff 0x22061c37d0185) (w 0xdf4007400986fa 0x4e1be8012801f 0x662029c37d00a5 0xdf40bb419986fa)) (q (w 0x42e1be810a82ef 0x14fa0c8c37d0321 0x62c1c2429186fa 0x6160c283fe86cb) (w 0x241bec0130505 0xe1615782a90522 0x24009800f0029 0x16c1a784d8802b)))) (q (q (q (w 0x3408881848723 0x642003c011000e 0x3612582470442 0x7ec0ff81910451) (w 0x3c1be400d801a 0x7d4122400f8012 0x16c221401183e6 0x61602d80bc8223)) (q (w 0x3a40d6819300fd 0x18603080db01c2 0x552003c00702ed 0x9ea03fc22f0456) (w 0xc413080e3018e 0xa7414f83ba8063 0x61c26240c784d6 0xaa41bb83ba81b7))) (q (q (w 0x9d4139834705fe 0x3a6110815481c7 0x3a20bbc1310395 0x16c26340e98446) (w 0x64603f81cc830f 0x2ea0c9c1050961 0x9420fdc0ad0202 0x41405d4221868a)) (q (w 0x5140b181fc8447 0xe5414141638396 0xfda054c0af0152 0x17e169825500be) (w 0x1352114c3cb0a15 0x52a115c0a70156 0xc320a5c34f032a 0x106a0cac3d1056e))))) (q (q (q (q (w 0x3440bf424b85e6 0x94613f82f681a3 0xacc182825b053a 0x9561e883910222) (w 0xe4412a82db04b5 0xd1c133834084ab 0xd341eb83a084c3 0xa5412d827884f7)) (q (w 0x4a13fc28704fa 0x35214fc2d705ba 0xa5413540d58572 0x127214ac27504f2) (w 0x4c411042b783d2 0x2540c9849e8443 0x6841c84193811e 0x7420d0c2b30222))) (q (q (w 0xbb420d422f845e 0x9ee0f4827a8573 0x6e2169c3450741 0x97c0e141138226) (w 0xe341da41b984c6 0x98e1cd84e48387 0x60c0c7845b0925 0x18416c8052869b)) (q (w 0x63c1a684930562 0x22029c4af0306 0xaa415781f10a66 0xb7c029830702da) (w 0x64c24f80a10456 0x40402d808f012a 0xb5416d841a80c3 0x126416a841a8563)))) (q (q (q (w 0xb6626d84750612 0xb6e26f847509b5 0x106a1a6c3470a31 0xb621bbc49905de) (w 0xb6626f849b0202 0xdf610b83c301fd 0x136c16c82db06ed 0xb6626f849b0202)) (q (w 0x621bbc1db0a51 0x740db841f0a4a 0xefa1c6c1ab022e 0xe82150c3bd0542) (w 0x59c06f43b58692 0xcbe1b9832e82cf 0x144a065c0cb02a9 0xdcc1c443f78a7a))) (q (q (w 0x1034235801886e7 0x660d581170862 0x32a1c4c2a90835 0x1392065c1d1026a) (w 0xcba0e8c39b022e 0xaac1b9432f84ca 0x14602882608557 0x106a03fc07f0195)) (q (w 0x37407080cd00ca 0x144c0db40cb85c2 0xe92170c48f04c3 0x65a1b9c2110032) (w 0x2b405f41978702 0x6bc09f438183ba 0x4fe204841f036e 0x48c23b842b037d)))))))) (q (q (q (q (q (q (q (w 0x10e411c4123841a 0x54411941af880a 0x414186406780ce 0x6fe15084a882a3) (w 0x5aa09ac135045d 0x83c0b5c21307f6 0x83e1b5836c841b 0xf7c165812509c5)) (q (w 0x62c0fa81f3041e 0xc8c139420f861e 0xbb420d82af04f2 0xf1c1df82a1077a) (w 0x8ce15c8308845f 0x127c24982df0111 0x136c07980f701f2 0xbc0b5408989be))) (q (q (w 0x8fc23b814303ea 0x62c21f83ef0482 0x69a0b5c33b022e 0x5a402780eb0102) (w 0x32c032829701be 0xbf417982ef0836 0xb32032c2df0202 0x5a420d80cb01b2)) (q (w 0xc1c0d382af0552 0x12bc03f806504ae 0x19616f80ad0202 0x104026807104a1) (w 0x2e414b8267026e 0x26c242404180b2 0x1c61d981ba809b 0x1fe1df82a10571)))) (q (q (q (w 0x140428e85130369 0x20611c84370872 0x6ac10883b30369 0x36619f832e8197) (w 0x80a075c3c7049d 0xf440a04137866e 0x5a608382568283 0x14e20d3c1d90431)) (q (w 0xf5c1e4420383d2 0x6a61e981a88433 0x342003c1bd000d 0x74c00640d18016) (w 0x74e1a983e0801b 0xf7a0dcc24d0371 0xcd40cb4241866e 0x4961268124832f))) (q (q (w 0x38a072c0f501c9 0x75400340e38886 0x38e1e380e2800f 0x4fa0f4c1e90741) (w 0x140408cc45f0232 0x4fe18781170916 0x1c2126c2eb06f9 0x932127c1f7040e)) (q (w 0x128a126c455085e 0x11d400a84990266 0x132420f810909fe 0x6ac08b838d036e) (w 0x4ce1618320802b 0x92a126c2110499 0xf4104424b85de 0x444061819d04d6))))) (q (q (q (q (w 0x3ac1e3805b0566 0xccc25784db0187 0x8ba088c51f0986 0x7f408f822f8056) (w 0x4c428c814902c2 0x12bc188833509d2 0x147c02d82630666 0x136c08884f50986)) (q (w 0xb1c151841a8223 0xcf40ca808305b6 0x6242498059020e 0x139408b843b0306) (w 0x7dc07b839b042e 0x50416c849f094a 0x136c24d83d10566 0x20e25e84df0972))) (q (q (w 0x2dc14b826704e5 0xd8c145828f0322 0x6c02440b7895e 0xde41b2807b0632) (w 0x101c0a683f306ba 0x50c019810d0806 0xee422283390a46 0x107c2128525081a)) (q (w 0xd840dd820b042a 0x45c0c583c30102 0xcc08c401b8676 0xc3c12084670a4a) (w 0x19427483690672 0xea41d3801f023a 0x7c40fa81f7093e 0xc4408b833b0036)))) (q (q (q (w 0x28411a84db09da 0x12e427a818b097a 0x6e24d81010986 0x98a019c0cd01dd) (w 0x13ec26f82d90036 0x12628e82608037 0x8fc0b584390922 0x45c10b818b0786)) (q (w 0xad4020816880f7 0xc6c03d80f90926 0x127c08284c309da 0x129410b808103ee) (w 0x13ec25c818b0786 0x4fc1be40418622 0x13b419d804109d2 0x2040fa84db0936))) (q (q (w 0x62c1e184a5042e 0x98c020c4fb0972 0x2040fb849f05be 0x6c25282170146) (w 0xb0416180a109be 0x13d40c583c3097a 0xe5425c84fb0106 0x13c14b80ba8037)) (q (w 0x7dc2638101093e 0x29406581eb094a 0xf0c0c5801b037a 0x126c25e808309ea) (w 0x13ec25c84db09be 0xe740508235072a 0x16408380688037 0x6241f1849301ce)))))) (q (q (q (q (q (w 0x6ec21d841f0306 0x7dc1cd84e5022e 0x3dc15984b9097a 0x136c24d8141093e) (w 0x137c1e882d9094a 0xbac10b839d072a 0x137c1e882d9094a 0x1a600d839509f6)) (q (w 0x36415581730271 0x1404024407b867e 0x20e21b84390093 0xc1c12580b700c9) (w 0x2de16f8101015a 0x106c066816700c9 0x40405b82af0552 0x4ac09f406585be))) (q (q (w 0x19427480ff063e 0x127c16f801f023a 0x2040f881f503ee 0xf0c11a84db09da) (w 0x12e419d83110316 0x40405684bd09ea 0x3ec1b040b78936 0x127c03981f70926)) (q (w 0xbe416f82b101e2 0x7c08e806480e7 0x6b200fc101015a 0x12bc032c01f026a) (w 0x148a06cc0ad0622 0x6ec212840d06ea 0x136c06c849f03ee 0x1cc08b818b046a)))) (q (q (q (w 0x126c056810105b2 0x137c25c84f5097a 0x14b416240d9872a 0x5c41c78125036e) (w 0xd741ad813f0652 0xda412081970256 0x81c10580d909d2 0x137c27682d9016e)) (q (w 0x62c27d83c30036 0x45c03484f50676 0x2de1ca84b9097a 0x10405c802d052d) (w 0x124c02c804d083a 0x127c07980f905be 0x20c0f881f7047e 0x2dc25282170102))) (q (q (w 0x137c26d849b0986 0x13d40c584fb0786 0x12e425e811700d2 0x107c0db402d872a) (w 0x6c01681ab089e 0x13ec03484f50786 0xe5425c84bd022e 0x1cc127849e805b)) (q (w 0x12e408b818b05be 0x83c1ad81968083 0x127c00f84e906d2 0x134c27681f103ee) (w 0x62c27d83c3046a 0x45c27a833b0622 0x109200fc4b9097a 0x1c40dd83b1044e))))) (q (q (q (q (w 0x10418382a7003e 0xcec0c583c3015a 0x12e425e811709ea 0x129408082e705ca) (w 0x70200fc4fb05d6 0x7c26181ab0746 0xb417584a505b2 0x136c24d84bd022e)) (q (w 0xe5427d84df0972 0x98c1ce80690036 0x7540cc401b872a 0xb6208807a803f) (w 0x130c016801504c5 0xfe416a82b1003e 0x13ec25c84db095e 0x13341ea849b0212))) (q (q (w 0x561ca84df0036 0x7e20580490811 0xb6060850f04e5 0x6dc121838f0649) (w 0x147422f85010083 0xcec2058409003e 0x1474170401f822e 0x57a024c3fd07ea)) (q (w 0x7e41ae805d0846 0x13608b818d022a 0x147422f848f0081 0x1ac1fe83f50092) (w 0xa5c050849f009a 0x10c02380c1017e 0x134c276801f0286 0x7e08b833b031a)))) (q (q (q (w 0x5c16280310001 0x22c02f8249048a 0x28420e83e308a6 0x151420f80f5009a) (w 0x8040ff81bb093e 0x86c10f824703e2 0x13b408b801f040e 0x129417584b909a6)) (q (w 0x13d427d83d505b2 0x136c084852b002a 0x754257810b0926 0x137c24d801b099a) (w 0x61ca8263072a 0x10b428e81d1036d 0x130c0d5821d08aa 0xb6425284b90002))) (q (q (w 0x137c00d84cd07aa 0x6223839509f6 0x561fc80eb0561 0xc2414b82ed0521) (w 0x127c16f844b061a 0x6e1e381f103ee 0x6c21d820700fd 0x22400a84f50316)) (q (w 0x126c00382db099a 0xf1c16c84a509b6 0x1e08b831109be 0x141412f80d5026d) (w 0x134c27684e9066e 0x50c022820c802b 0x13d419d804d0a46 0xd9c00a831b06e2))))))) (q (q (q (q (q (q (w 0x10341dc83eb077a 0x109c10382130a4a 0x6ec21d841f084a 0x13340fb818900be) (w 0x41c084849f0926 0x13b400380f3020a 0xf1c16c84a50936 0x12e408b84df0002)) (q (w 0xb6c03f4007872a 0x110410384cd0212 0x6dc20f84ff08aa 0x45c00384c30356) (w 0xb6425284b90936 0xe5426f8001078e 0x1e0ad82328003 0x1c15882f1075d))) (q (q (w 0x137c1e384db05b6 0x12f40008262800f 0xab2000c39d072a 0x13a428d831f0306) (w 0x9c00ac1f7069a 0x85c04483c3093e 0xe4c2668297013e 0x764006852b0182)) (q (w 0xbac25e805b095e 0x136c26f81a109ea 0xd1c23f83b6801b 0xfa42748491058a) (w 0x7041e1824d081e 0x13ec10e82eb09b6 0x6e16c84a5014a 0xfb4081819b06ad)))) (q (q (q (w 0xe4c29c80b1013e 0x6c26684970182 0xb6c27a800d0986 0x16c09e84df0342) (w 0x13ec24d84db0002 0xb642528311097a 0xeac0f7400d872a 0xa0414e80d3060a)) (q (w 0x52c13581c702aa 0xc011834d028e 0x9540ce802b000a 0xd3c22182b30722) (w 0xfdc089401b80b6 0x4c428c85010a3a 0x13a421b8439068e 0xf0c00fc51b047a))) (q (q (w 0x147c00d84f5031e 0x7dc10b822d0986 0x42424f8493099a 0x340798105020e) (w 0x12bc16c84a505d6 0x136c000805b09be 0xe5425e84fb0936 0x3dc00a400d8622)) (q (w 0xa5c04f849f004e 0x16c29580c10726 0x85c17581d9097a 0x7a00ac1a7094a) (w 0x127c24981f7031e 0x540798105020e 0x76425282eb042e 0x5625e805b034e))))) (q (q (q (q (w 0x334031838904f1 0x38406e822b004a 0xa5a00dc05b0962 0x6e1a3801b00a2) (w 0x11a40e082c30671 0x7e248848d081e 0xb0418e847b0381 0xcd400f80ff057e)) (q (w 0x7e108830f06d2 0xd0414380b10961 0x2941f482c504ba 0x13ec02d84a505d6) (w 0xb7c00d40278986 0x6e0f881f7093e 0x214146802504b5 0x63c24982b504f2))) (q (q (w 0x9c00d80cb0306 0x84424d805b09be 0x41a384c309f6 0x127a012c39509b6) (w 0x3cc082823b03ee 0x84400f84e9004a 0x133400a84c30356 0xf041e883d509ea)) (q (w 0x137c24d8311001a 0x12f427d800109b6 0xe741ca8263072a 0x561a780c2801b) (w 0x58420e81fd045d 0x4c428c8149034a 0x7e02d84af068e 0x43c1df81c7028d)))) (q (q (q (w 0x9dc13a80bd05fe 0x1400180c70682 0x4bc0d2402580b6 0x94143841d018e) (w 0x96084810700b6 0x824011814f01c5 0x81c072402b80b6 0x1004292831d057e)) (q (w 0xa94228844d06ce 0xb3c15882fb057a 0x55c0a28165075a 0x71c129826d021e) (w 0x6fc071807703fa 0x16c26984ed0462 0x124c079805f0222 0x9427284e9061e))) (q (q (w 0x31c01580a1000a 0x41c00a801f0006 0x7dc11684c30a3e 0xb642528105093e) (w 0x12f408484cd078e 0x136c000800d000e 0xe54257849b09be 0x71c08781628063)) (q (w 0xc40a981bf01c6 0x1400180c70056 0x12bc00a801f00b6 0x7dc11684c30a3e) (w 0xb642528105093e 0x42425e84cd078e 0x40068007020e 0xe5424d84df09b6)))))) (q (q (q (q (q (w 0x149409980e4800b 0x1bc149402b87c6 0x39405181ed086a 0x1484237846d0802) (w 0x46c1bd837f0372 0xaf418b831305a2 0x10dc226845d047a 0x48418282e50056)) (q (w 0x81c129826d0a1e 0x21c0df80e3039e 0x27c0a78157018e 0x10740c2820902b2) (w 0x17c1878025000a 0x16c26984ed09ca 0x13d40c7811101e6 0x5400f84e90926))) (q (q (w 0x8b4261851f095e 0x1294082849f03ee 0x12f426683c705b2 0x3400381070212) (w 0x126c26f84db0002 0x61ce839b072a 0x1609481c50121 0x48c23b81270021)) (q (w 0x461ca84de801b 0x10e40448217046d 0x8042418405099a 0x112c249845903e2) (w 0xacc15a84a509ea 0xb7c272830d05b2 0x41400384fb09b6 0x2b403240158936)))) (q (q (q (w 0xf540a082df095e 0x14040e18316803f 0x96205840908be 0x3e4142836f07b9) (w 0x50c01781a903da 0x7cc0fa802508ee 0x45c1758217035e 0x67c09b40258316)) (q (w 0x7c05c84e90086 0x139425e8117015a 0x13340c58459020a 0x50427a84b907aa) (w 0x14c411580ba803f 0x94252801f03d6 0xf5427a84cd08b2 0x13ec00a81410782))) (q (q (w 0x41415d84db000e 0x24c04b849f0936 0x404784bd012a 0x12e426984ed0022) (w 0xe6c1ce839509ca 0x5617280608023 0x8ac00d805302d9 0x76402d808f004e)) (q (w 0x50427a83c30142 0x13ec1088095093e 0x77c0c980b5000e 0x78c26d800109be) (w 0x126c008851f027a 0x54252401b872a 0x13d41e1824d01fe 0x84404a849f0282))))) (q (q (q (q (w 0x13ec0e0840f0922 0x28428f80b5000e 0x136c00084df0326 0xe5424d81df03c6) (w 0x6a003c011027a 0x1c27483470736 0x1e008839509b6 0x41424f8095088d)) (q (w 0x137c26d80070a6a 0x23c00883950936 0x4140ac40018002 0x88401e850c800f) (w 0x33c0094011868a 0x50c1c581ba8027 0x2fc05d8043011e 0x6e1d981b2802b))) (q (q (w 0x1200fc51d06bd 0x2942274005843a 0x75c112402585d6 0xae1a1832a804f) (w 0xbe27083d709ed 0xc6179829b060d 0xea020c0950475 0x5e409d8037000e)) (q (w 0x77413d81cd039e 0xf640f2850a800f 0x1161e180ca806f 0xcc4195817d04d1) (w 0x1261a1847c808f 0x2600480010505 0x1361a1826504e1 0x128420980950101)))) (q (q (q (w 0x14e07c84ca80a3 0x11c13e82990099 0x425f402b8056 0x17604d80b8808f) (w 0x88a02fc1a30779 0x79416940618132 0x1961a183a080c7 0xce2034c18104d1)) (q (w 0x12ea037c37d079a 0x5640c24071856e 0x1a41964073807a 0x1de17583dc80d3) (w 0x9da026c27d0099 0x9f4171407b80b6 0x334064800880ff 0x20616b84d08013))) (q (q (w 0x1e0ee8461000d 0xca03bc21700ed 0x814267403381fa 0x1304239408383ce) (w 0x112425340858142 0x70427e83cb010a 0x5fa042c1ab0142 0x21e1c282b50592)) (q (w 0x137404381590705 0x11da043c1b10202 0x12ec275801d0252 0xd241a8834309ce) (w 0x2261a884dc803b 0x128420983c30081 0x3cc0848105099e 0x14d426e40418356))))))))) (q (q (q (q (q (q (q (w 0x12742508071020a 0x12ec283808f012a 0x31412e806e8117 0x40427e807b094e) (w 0x14dc11484f70606 0x1274038827b03d2 0x139c26e8037099e 0xde25d8089072e)) (q (w 0xf414180290529 0x1374059808d0682 0x12ec0448397093a 0x1a2014c0370636) (w 0x4c40bb83cb07ae 0x18a01bc53b03b6 0xa0a01ec4cf079e 0x137402d812d0726))) (q (q (w 0x14740da841300aa 0x214108842d0082 0xe5c28385030356 0x13f413d84f7007a) (w 0x15604481e90796 0x14340088265006d 0x1c40448055098a 0x22c01484eb093a)) (q (w 0xc7c01740118976 0xe8409082070782 0xa60ed81cf039a 0x1cc011827f04d5) (w 0xc0c082834104f2 0x1274101805b030a 0xc6c03884dd0742 0x12ec04483970a06)))) (q (q (q (w 0x61c24e40238022 0x10cc1f382c5018a 0x13f401581c104ba 0xe5c114834b007a) (w 0xddc26280890a0e 0x8c27584dd00e2 0x13aa008c4bb0022 0x151c06283770052)) (q (w 0xf2c27e84dd030e 0x139c04480a103d2 0x44038849d072e 0xe1426e40118976) (w 0x141c04380810047 0x1282014c52705ea 0xe14102830d05ba 0x112421684dd0a3a))) (q (q (w 0x2d426284cf0356 0x3c28381dd03ce 0xb2015c2f105da 0x1374032805704d6) (w 0x8b426280af0152 0x25401583970826 0x3c18682dd0942 0xde28382f105da)) (q (w 0x1b406b813b0a85 0xd4275403d815e 0x137420f806509fe 0xf426281ab06be) (w 0x128404a8037099e 0x4409e830d05ba 0xbb400785070142 0xe5c27383a105e2))))) (q (q (q (q (w 0xc9c0e540358056 0x10942628207081a 0x104c1f881750876 0x125426780950312) (w 0x41408381090942 0x8c01a403781e6 0xd642738333006e 0xbb401583970742)) (q (w 0x1372015c5070022 0xa641c384870686 0xefc1dd83a10616 0x40401b84a6806b) (w 0xd642738333006a 0x141c00883970742 0xf607d843a806b 0x12842098207012a))) (q (q (w 0x12542a68117077e 0xe1415a84e70102 0xc2c26e8219072e 0xd40f380b5099e) (w 0x129a02ac5070022 0xae02a82f50056 0xd642738333006d 0x13140ee83970742)) (q (w 0x133c04a81f7045a 0x40408484a1094e 0x1562838011020a 0x13140c5800709ed) (w 0x44209822d002a 0x16e05d808f0362 0x81c1a5805900bd 0x107c27f845509ba)))) (q (q (q (w 0x105426281ab036e 0x141c09e805b099e 0xccc0088359017e 0x15405d808f0742) (w 0x9bc26e405b8056 0x3c02d82dd02a2 0x2fc01a82f105da 0xd602a802b0742)) (q (w 0x13ac006803f09ed 0x640d98093012e 0x10341cb84e706be 0x112421684310a3a) (w 0x79c26284cf0356 0x135c278803503ba 0x129a006c5070022 0x36015800d0052))) (q (q (w 0x16424a81890079 0x13ac1a1835904f2 0x20c20f84ff074a 0xa242508413012a) (w 0xe14007830d05ba 0x78425f81ab0022 0x133c0ee84c50422 0xa600684fd03ce)) (q (w 0x13dc2a680950089 0x8642508413056a 0xa417780810616 0x131400684fd0022) (w 0x12fc0f384cf03ba 0xa6080849903c2 0xa0a013c0ad004d 0x5740558047013a)))))) (q (q (q (q (q (w 0x139c2758393098e 0xed4032854d04de 0xa415982b50742 0x3427e801109ba) (w 0x1f403c402b8202 0x5ec0768159006b 0x7741cc81fb0702 0xb2401584c5015a)) (q (w 0x8c14082ef0102 0x104c00a40238202 0x141c1ac854d099e 0x2b41cc8007004e) (w 0xbcc00782dd0022 0x8c186830b05de 0x1e1d083330202 0x194273838d09d5))) (q (q (w 0x3427e8011076a 0x128425f809509ba 0xbbc179800f05ba 0x404011830d0616) (w 0x1e2818007098a 0xb2007c02909b9 0x19402c80158956 0x1c02584dd076a)) (q (w 0x8c185830d001e 0xa7418a40078202 0xc2c18680bf005a 0xed408382b500b2) (w 0x54186400f80ca 0x5603283b50616 0x1ac1ed801f07f9 0xf0c26780e902ae)))) (q (q (q (w 0x81c00a82a702de 0x90409080c50396 0x1425f84a1098a 0x23c00b809d0a62) (w 0x2fc06082830142 0x12cc26b84f10726 0xe841998007094e 0x13dc1b483b509ce)) (q (w 0x194275800d09fa 0xd2c007854d092a 0xf0c03b40158022 0x5e0798109099e) (w 0xda400384a7002a 0x13ac00684fd09ee 0xd2c007854d00ca 0xda400b40158022))) (q (q (w 0x28400280da802f 0x2c0018017017e 0x129c00684fd002a 0x13ac1da84e7000e) (w 0x3c2a684f700ca 0x12001c0110696 0xbda002c4eb014a 0xc2c18682c700fe)) (q (w 0x141c0308359006e 0xa0c00284c50152 0xc02b826f009e 0x1941a584e709ee) (w 0x3427e8011076a 0xe841998007094e 0xe4024400389ba 0xe5c273801909d6))))) (q (q (q (q (w 0xb1412e84c5027a 0xf9c26e8547018a 0x78425f84550866 0x3427e821d0022) (w 0x7742628007094e 0x8414140038006 0x7742958013000b 0x14c21b8025098a)) (q (w 0x137415782b5092a 0xc041e783c10022 0xf2c27e830305fa 0xaa426e40078006) (w 0x13f41758051000e 0xbc0c583c10796 0x1e0088003079e 0x13140ee85310151))) (q (q (w 0x12540298437004a 0x14400384dd056a 0xbc0c583c105d6 0x13f41818011079e) (w 0x372003c0030796 0xaa4157809b0012 0x5b426e81f10826 0x2ac05384c50506)) (q (w 0x13f41e080a1015a 0xf3c017818b0796 0xc18183010022 0x77429580048013) (w 0x37c03a8066800b 0x33401981f10a22 0xe0c04781590196 0x3440d884fd0506)))) (q (q (q (w 0xe7c010400b898a 0xad406880050016 0xf2c1e08385055e 0xf3c017818b07b2) (w 0xc0c17e83010022 0x129c00484dd0006 0xec01a4007800e 0x5ec0e480f10062)) (q (w 0x129c05681dd0702 0x81c1088217098a 0xc041e584fd079e 0x26001830305fa) (w 0x1e00480070a0d 0x129c10b80c500a1 0x13f41e081050202 0xf3c017818b0796))) (q (q (w 0x2628380110006 0x85c028853109b9 0x77405484a7018a 0xf2c27e83c1015a) (w 0xc1e7802f0316 0x2600485070022 0xb1424a825d0789 0x2e25380c500a6)) (q (w 0x48c19d81d30631 0x96417382e909ce 0x97413c82c504a6 0x29c141848100ae) (w 0x137400e800b0156 0x7cc108800709ae 0x44017818b02da 0xf9c216845f0782))))))) (q (q (q (w 0x70427f84370866 0x13f42838009098a 0xc1e780a10796 0x2e02b805c8013) (w 0x9dc04c82670505 0x129a006c00b0172 0x102414f802507ca 0x10c02781430506)) (q (w 0x7c4209800b001a 0x13408b833b0036 0x440c583c109ce 0x1040d58009000e) (w 0x13f426e801d0422 0xc01783cf0796 0xdcc1aa4007872e 0xf3c008800709d6))) (q (q (w 0x1e00183cb09fa 0x12005c1dd039d 0x8fc20980f300c2 0x7740c583c10472) (w 0x48423b840d087a 0xe5c27380110016 0x1504001802f079e 0x1c26284dd03ba)) (w 0x13e424e85070012 0x109c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1652298 : (runProg 5 (evenMask 217) (s1652298,get4 s1652298 0) p1652298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h44 h58 h59 h62 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u44 (R u43 (R u42 Z2224 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2225 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2226 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1542,Z3467,(R (R u1 Z18 1) u5 5)⟩,⟨Z401,(R u101 Z1895 101),Z3866,Z401⟩,⟨Z810,Z2475,Z810,Z810⟩,⟨(R u85 Z1170 85),Z2881,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1580,Z3564,(R u65 Z63 65)⟩,⟨Z512,(R u101 Z1998 101),(R Z3959 u62 62),Z512⟩,⟨Z936,(R Z2618 u59 59),Z936,Z936⟩,⟨Z1223,(R (R Z3103 u108 108) u123 123),Z1223,Z1223⟩⟩,⟨⟨Z139,(R Z1632 u28 28),Z3620,Z139⟩,⟨(R Z617 u108 108),(R u44 (R u43 Z2177 43) 44),Z4052,(R Z617 u108 108)⟩,⟨(R Z1013 u28 28),Z2680,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3264,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z284,(R u43 Z1783 43),Z3780,Z284⟩,⟨Z723,Z2375,(R (R Z4139 u48 48) u62 62),Z723⟩,⟨(R u85 Z1103 85),Z2794,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1436,Z3322,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1556,Z3508,(R u65 Z23 65)⟩,⟨(R u1 Z408 1),(R u101 Z1936 101),Z3881,(R u1 Z408 1)⟩,⟨Z822,(R Z2484 u108 108),Z822,Z822⟩,⟨Z1199,Z2910,Z1199,Z1199⟩⟩,⟨⟨(R u65 Z70 65),Z1588,Z3570,(R u65 Z70 65)⟩,⟨Z541,Z2042,Z3986,Z541⟩,⟨Z945,Z2639,Z945,Z945⟩,⟨Z1234,(R u122 Z3196 122),Z1234,Z1234⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1657,Z3670,(R (R Z163 u12 12) u36 36)⟩,⟨Z645,(R u101 Z2311 101),Z4072,Z645⟩,⟨Z1040,Z2687,Z1040,Z1040⟩,⟨(R Z1388 u89 89),Z3294,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨Z300,(R Z1813 u107 107),Z3787,Z300⟩,⟨Z761,(R u43 Z2399 43),(R Z4151 u60 60),Z761⟩,⟨Z1128,Z2811,Z1128,Z1128⟩,⟨Z1440,Z3333,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1560,Z3517,(R u65 Z31 65)⟩,⟨Z465,(R u37 Z1970 37),Z3886,Z465⟩,⟨(R u85 (R u65 Z868 65) 85),Z2541,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1213,(R u57 Z2927 57),Z1213,Z1213⟩⟩,⟨⟨(R u1 Z101 1),Z1597,Z3577,(R u1 Z101 1)⟩,⟨(R Z564 u107 107),Z2050,(R Z4013 u62 62),(R Z564 u107 107)⟩,⟨Z971,(R (R Z2644 u113 113) u123 123),Z971,Z971⟩,⟨Z1288,Z3231,Z1288,Z1288⟩⟩,⟨⟨Z177,(R u101 (R u65 Z1698 65) 101),Z3715,Z177⟩,⟨Z657,(R u42 Z2336 42),Z4090,Z657⟩,⟨(R u85 Z1062 85),Z2693,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3304,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z333,(R Z1865 u108 108),Z3810,Z333⟩,⟨Z775,Z2416,(R Z4158 u62 62),Z775⟩,⟨(R u21 Z1144 21),Z2837,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1500,Z3351,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1566,Z3525,(R u1 Z37 1)⟩,⟨Z486,(R u101 Z1987 101),(R Z3925 u12 12),Z486⟩,⟨Z899,(R Z2567 u58 58),Z899,Z899⟩,⟨Z1217,(R u122 (R u121 Z2976 121) 122),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z118 65),(R Z1628 u28 28),Z3615,(R u65 Z118 65)⟩,⟨(R Z613 u108 108),(R u44 (R u42 Z2128 42) 44),(R Z4031 u60 60),(R Z613 u108 108)⟩,⟨Z983,Z2654,Z983,Z983⟩,⟨(R Z1313 u58 58),(R Z3237 u59 59),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z185,Z1754,Z3756,Z185⟩,⟨Z702,Z2365,(R Z4100 u62 62),Z702⟩,⟨(R u21 Z1078 21),(R u101 (R u85 Z2742 85) 101),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1428,Z3309,Z1428,Z1428⟩⟩,⟨⟨(R Z349 u69 69),(R Z1870 u108 108),Z3830,(R Z349 u69 69)⟩,⟨Z785,Z2464,(R (R Z4165 u60 60) u62 62),Z785⟩,⟨(R u85 Z1166 85),Z2856,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1517,Z3456,Z1517,Z1517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1546,Z3500,(R u65 Z19 65)⟩,⟨Z404,(R u101 (R Z1904 u69 69) 101),Z3868,Z404⟩,⟨Z815,Z2481,Z815,Z815⟩,⟨Z1182,Z2884,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z65 65),Z1584,Z3566,(R u65 Z65 65)⟩,⟨(R u43 Z530 43),(R u101 Z1999 101),Z3974,(R u43 Z530 43)⟩,⟨Z941,Z2626,Z941,Z941⟩,⟨Z1231,(R u57 Z3117 57),Z1231,Z1231⟩⟩,⟨⟨Z141,Z1634,Z3661,Z141⟩,⟨Z619,(R u44 (R u43 Z2179 43) 44),(R Z4062 u60 60),Z619⟩,⟨(R Z1015 u28 28),Z2681,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3273,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z291,(R u43 Z1785 43),Z3783,Z291⟩,⟨Z746,(R Z2380 u106 106),(R Z4140 u48 48),Z746⟩,⟨(R u85 Z1104 85),Z2799,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1437,Z3325,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1557,Z3509,(R u65 Z25 65)⟩,⟨(R Z429 u41 41),(R u101 Z1937 101),Z3882,(R Z429 u41 41)⟩,⟨Z823,(R Z2486 u108 108),Z823,Z823⟩,⟨Z1200,Z2911,Z1200,Z1200⟩⟩,⟨⟨(R u65 Z71 65),Z1591,Z3572,(R u65 Z71 65)⟩,⟨Z543,Z2043,Z4004,Z543⟩,⟨Z946,(R (R Z2641 u113 113) u123 123),Z946,Z946⟩,⟨(R u57 Z1239 57),(R u122 Z3203 122),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z172,Z1658,Z3686,Z172⟩,⟨Z647,(R u101 Z2317 101),Z4075,Z647⟩,⟨Z1041,Z2690,Z1041,Z1041⟩,⟨(R (R Z1389 u89 89) u123 123),Z3296,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z305,(R Z1817 u107 107),Z3789,Z305⟩,⟨Z765,(R u43 Z2401 43),(R Z4152 u62 62),Z765⟩,⟨(R u21 Z1130 21),Z2812,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1442,Z3337,Z1442,Z1442⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1561,Z3519,(R u65 Z32 65)⟩,⟨(R u42 Z469 42),Z1983,(R Z3915 u60 60),(R u42 Z469 42)⟩,⟨Z883,(R Z2562 u58 58),Z883,Z883⟩,⟨Z1214,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z1214,Z1214⟩⟩,⟨⟨(R u1 Z102 1),Z1601,Z3578,(R u1 Z102 1)⟩,⟨Z593,Z2054,(R Z4014 u62 62),Z593⟩,⟨Z972,Z2647,Z972,Z972⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z3232 u59 59),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z180,Z1712,Z3716,Z180⟩,⟨(R Z666 u69 69),(R u42 Z2347 42),(R Z4097 u60 60),(R Z666 u69 69)⟩,⟨(R u85 Z1066 85),(R u37 (R u21 Z2710 21) 37),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1425,Z3305,Z1425,Z1425⟩⟩,⟨⟨Z335,(R Z1866 u108 108),Z3826,Z335⟩,⟨Z777,Z2417,(R Z4159 u62 62),Z777⟩,⟨(R u85 Z1156 85),Z2838,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1501,Z3357,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1569,Z3530,(R u1 Z42 1)⟩,⟨Z496,(R u101 Z1988 101),(R (R Z3937 u12 12) u60 60),Z496⟩,⟨Z903,Z2594,Z903,Z903⟩,⟨Z1219,(R u122 (R u121 Z2977 121) 122),Z1219,Z1219⟩⟩,⟨⟨(R u65 Z128 65),(R Z1629 u28 28),Z3616,(R u65 Z128 65)⟩,⟨(R Z614 u108 108),(R u44 (R u42 Z2132 42) 44),(R Z4032 u62 62),(R Z614 u108 108)⟩,⟨Z985,Z2660,Z985,Z985⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z3258 u123 123) u125 125),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z187,(R Z1763 u106 106),Z3763,Z187⟩,⟨Z719,Z2369,(R (R Z4111 u36 36) u60 60),Z719⟩,⟨(R u21 Z1080 21),Z2765,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1429,Z3317,Z1429,Z1429⟩⟩,⟨⟨Z368,(R u37 (R Z1888 u5 5) 37),Z3841,Z368⟩,⟨Z791,Z2465,(R Z4166 u60 60),Z791⟩,⟨(R u85 Z1167 85),Z2861,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1530,Z3460,Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1547,Z3501,(R u65 Z21 65)⟩,⟨Z405,(R u37 Z1911 37),Z3875,Z405⟩,⟨Z816,(R Z2482 u108 108),Z816,Z816⟩,⟨Z1188,Z2885,Z1188,Z1188⟩⟩,⟨⟨(R u65 Z68 65),Z1585,Z3568,(R u65 Z68 65)⟩,⟨(R u43 Z531 43),Z2009,(R Z3978 u60 60),(R u43 Z531 43)⟩,⟨Z943,Z2627,Z943,Z943⟩,⟨Z1232,(R u57 Z3124 57),Z1232,Z1232⟩⟩,⟨⟨Z147,Z1647,Z3665,Z147⟩,⟨Z621,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R Z4063 u62 62),Z621⟩,⟨Z1036,Z2682,Z1036,Z1036⟩,⟨(R (R Z1366 u28 28) u59 59),Z3291,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z293,Z1797,Z3784,Z293⟩,⟨Z747,Z2382,(R Z4145 u60 60),Z747⟩,⟨(R u85 Z1106 85),Z2802,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1438,Z3327,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1558,Z3512,(R u65 Z26 65)⟩,⟨(R u65 Z434 65),(R u101 Z1938 101),Z3883,(R u65 Z434 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2487 u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1201,(R u57 Z2923 57),Z1201,Z1201⟩⟩,⟨⟨Z88,Z1592,Z3574,Z88⟩,⟨Z544,Z2044,(R Z4011 u60 60),Z544⟩,⟨Z962,(R (R Z2642 u113 113) u123 123),Z962,Z962⟩,⟨(R u57 Z1242 57),(R Z3208 u125 125),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z174,(R u37 (R u1 Z1672 1) 37),Z3707,Z174⟩,⟨Z648,(R (R Z2325 u105 105) u125 125),(R Z4076 u60 60),Z648⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2691,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3302,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z308,Z1856,Z3791,Z308⟩,⟨Z772,Z2411,(R Z4156 u60 60),Z772⟩,⟨(R u21 Z1131 21),Z2813,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),Z3339,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1562,Z3521,(R (R u65 Z34 65) u69 69)⟩,⟨(R u42 Z478 42),(R u101 Z1985 101),(R Z3916 u62 62),(R u42 Z478 42)⟩,⟨Z894,(R Z2563 u58 58),Z894,Z894⟩,⟨Z1215,(R u122 (R u121 Z2973 121) 122),Z1215,Z1215⟩⟩,⟨⟨(R u1 Z103 1),Z1606,Z3579,(R u1 Z103 1)⟩,⟨Z597,Z2055,Z4017,Z597⟩,⟨Z980,Z2648,Z980,Z980⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z3234 u59 59),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z181,(R u42 Z1729 42),Z3719,Z181⟩,⟨Z694,Z2358,(R Z4098 u60 60),Z694⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R u21 Z2716 21) 37),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1426,Z3306,Z1426,Z1426⟩⟩,⟨⟨Z343,(R Z1868 u108 108),Z3827,Z343⟩,⟨Z779,Z2418,(R Z4162 u60 60),Z779⟩,⟨(R u85 Z1157 85),Z2840,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1511,Z3401,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1572,Z3531,(R u1 Z44 1)⟩,⟨Z499,(R u101 Z1995 101),(R (R Z3938 u12 12) u62 62),Z499⟩,⟨Z933,(R Z2615 u59 59),Z933,Z933⟩,⟨Z1221,(R u122 (R u121 Z2979 121) 122),Z1221,Z1221⟩⟩,⟨⟨(R u65 Z129 65),Z1630,Z3617,(R u65 Z129 65)⟩,⟨(R Z615 u108 108),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R Z4047 u60 60),(R Z615 u108 108)⟩,⟨Z989,Z2678,Z989,Z989⟩,⟨Z1341,(R (R Z3259 u123 123) u125 125),Z1341,Z1341⟩⟩,⟨⟨Z261,Z1765,Z3775,Z261⟩,⟨Z720,Z2370,(R (R Z4112 u36 36) u62 62),Z720⟩,⟨(R u21 Z1085 21),Z2766,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1430,Z3318,Z1430,Z1430⟩⟩,⟨⟨Z386,(R u101 Z1889 101),Z3854,Z386⟩,⟨Z804,Z2469,(R Z4167 u62 62),Z804⟩,⟨(R u85 Z1168 85),Z2863,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1536,Z3462,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1553,Z3505,(R u65 Z22 65)⟩,⟨Z406,(R u101 Z1932 101),Z3880,Z406⟩,⟨Z821,(R Z2483 u108 108),Z821,Z821⟩,⟨Z1194,Z2891,Z1194,Z1194⟩⟩,⟨⟨(R u65 Z69 65),Z1586,Z3569,(R u65 Z69 65)⟩,⟨Z539,Z2011,(R Z3979 u62 62),Z539⟩,⟨Z944,Z2630,Z944,Z944⟩,⟨Z1233,(R u122 Z3195 122),Z1233,Z1233⟩⟩,⟨⟨Z153,Z1655,Z3668,Z153⟩,⟨Z622,(R u101 Z2304 101),(R Z4070 u48 48),Z622⟩,⟨Z1039,Z2683,Z1039,Z1039⟩,⟨Z1384,Z3293,Z1384,Z1384⟩⟩,⟨⟨(R Z296 u69 69),Z1801,Z3786,(R Z296 u69 69)⟩,⟨Z749,(R u43 Z2394 43),(R Z4146 u62 62),Z749⟩,⟨(R u85 Z1112 85),Z2806,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1439,Z3328,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1559,Z3515,(R u65 Z27 65)⟩,⟨Z459,(R u101 Z1941 101),Z3885,Z459⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2490 57),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1202,(R u57 Z2925 57),Z1202,Z1202⟩⟩,⟨⟨(R u1 Z91 1),Z1596,Z3575,(R u1 Z91 1)⟩,⟨Z546,Z2048,(R Z4012 u60 60),Z546⟩,⟨Z970,(R Z2643 u113 113),Z970,Z970⟩,⟨(R u57 Z1245 57),Z3211,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z176,(R u101 (R u65 Z1692 65) 101),Z3710,Z176⟩,⟨Z651,Z2329,(R Z4077 u62 62),Z651⟩,⟨(R u85 Z1060 85),Z2692,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3303,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z309,Z1863,Z3792,Z309⟩,⟨Z773,Z2412,(R Z4157 u60 60),Z773⟩,⟨(R u21 Z1133 21),Z2815,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3341,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z1563,Z3524,Z35⟩,⟨(R u42 Z479 42),(R u101 Z1986 101),(R Z3922 u12 12),(R u42 Z479 42)⟩,⟨Z898,(R Z2565 u58 58),Z898,Z898⟩,⟨Z1216,(R u122 (R u121 Z2974 121) 122),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z117 65),(R Z1627 u28 28),Z3614,(R u65 Z117 65)⟩,⟨Z605,Z2057,Z4019,Z605⟩,⟨Z982,Z2651,Z982,Z982⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z3236 u59 59),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z182,(R u42 Z1732 42),Z3722,Z182⟩,⟨Z697,Z2359,(R Z4099 u62 62),Z697⟩,⟨Z1076,(R u101 (R u85 Z2736 85) 101),Z1076,Z1076⟩,⟨Z1427,Z3307,Z1427,Z1427⟩⟩,⟨⟨(R Z347 u69 69),(R Z1869 u108 108),Z3829,(R Z347 u69 69)⟩,⟨Z780,(R Z2434 u107 107),(R Z4163 u62 62),Z780⟩,⟨(R u85 Z1159 85),Z2855,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1512,Z3454,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1573,Z3563,(R u65 Z62 65)⟩,⟨(R Z510 u106 106),(R u101 Z1996 101),(R Z3958 u60 60),(R Z510 u106 106)⟩,⟨Z934,(R Z2616 u59 59),Z934,Z934⟩,⟨Z1222,(R u122 Z3091 122),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z130 65),(R Z1631 u28 28),Z3619,(R u65 Z130 65)⟩,⟨(R Z616 u108 108),(R u44 (R u43 Z2175 43) 44),(R Z4048 u62 62),(R Z616 u108 108)⟩,⟨(R Z1011 u28 28),Z2679,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z3260 u123 123) u125 125),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z262,(R u43 Z1782 43),Z3776,Z262⟩,⟨Z721,Z2371,(R (R Z4138 u48 48) u60 60),Z721⟩,⟨Z1102,(R Z2777 u62 62),Z1102,Z1102⟩,⟨Z1434,Z3321,Z1434,Z1434⟩⟩,⟨⟨Z400,(R u101 Z1891 101),Z3861,Z400⟩,⟨Z808,Z2470,Z808,Z808⟩,⟨(R u85 Z1169 85),Z2873,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1541,Z3465,Z1541,Z1541⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1652298 ok1652298)
