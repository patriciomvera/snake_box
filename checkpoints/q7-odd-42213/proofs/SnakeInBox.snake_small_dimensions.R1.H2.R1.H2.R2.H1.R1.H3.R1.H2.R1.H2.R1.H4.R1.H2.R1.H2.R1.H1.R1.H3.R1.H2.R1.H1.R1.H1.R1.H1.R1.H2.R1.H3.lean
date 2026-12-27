import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 57349) (lf 57349)) (node (lf 88521357631641) (lf 13087604776) (lf 88521357631641) (lf 88521357631641)) (lf 8657575999) (lf 9445746397716005191840)) (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288670245) (lf 2064451) (lf 3288670245) (lf 3288670245)) (lf 119310502125705) (lf 136905372803301)) (node (node (lf 84672462880915) (lf 3375481) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 10404369013426366930962) (lf 105563585773596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3557105689) (lf 6241869851) (lf 14167680482237615964224))) (node (node (node (lf 873787397950718084) (lf 3326247) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454617) (lf 123157382692916) (lf 123708011454617) (lf 123708011454617)) (lf 1153027620096835744) (lf 61029942616135)) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957384) (lf 15772418144) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1679555) (lf 909419)) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849705) (lf 123709085556881) (lf 9445818463007429755056)) (node (node (lf 103914386186381) (lf 98966650126366) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977629) (lf 139103322218701) (lf 141304224555201))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 12214689846) (lf 99517413531813) (lf 99517413531813)) (lf 112713432342661) (lf 130857387475110)) (node (node (lf 43432789811215) (lf 3490145) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288703013) (lf 16913317990) (lf 3288703013) (lf 3288703013)) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 87421443301523) (lf 126453501706256) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 186923151294484) (lf 8523833435)) (node (node (lf 86440483642843358226989070) (lf 11275624488) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100905906333) (lf 8523603999) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 16913006656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1035937878814244998) (lf 66527500738601)) (node (node (lf 82209907429036952849072136) (lf 3178861) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 100949364644900102929432590) (lf 140203907735727)) (node (node (lf 119307280507029) (lf 109961363914776) (lf 119307280507029) (lf 119307280507029)) (lf 104465886920854) (lf 8120901705) (lf 140754603065566)) (node (node (lf 18144022470673) (lf 15436374118) (lf 18144022470673) (lf 18144022470673)) (lf 140200686117051) (lf 106390194929471084095471648) (lf 3522833)))) (node (node (node (node (lf 155655) (lf 3408159) (lf 155655) (lf 155655)) (node (lf 88521357598865) (lf 126455112319016) (lf 88521357598865) (lf 88521357598865)) (lf 106115691421873) (lf 6913040483)) (node (node (lf 84122371432581) (lf 3211601) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 1946329107) (lf 3473785) (lf 1946329107) (lf 1946329107)) (lf 16040452239) (lf 62128917192777) (lf 111225344864161882050265136)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 8120705049) (lf 14967070875) (lf 141304359002305))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 15772057652) (lf 303139) (lf 303139)) (lf 811075) (lf 13208364209916567371814)) (node (node (lf 86321394720901) (lf 3440987) (lf 86321394720901) (lf 86321394720901)) (node (lf 483375) (lf 139653010145376) (lf 483375) (lf 483375)) (lf 1925327) (lf 1958123)) (node (node (lf 810733704834072708) (lf 85771570872336) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030833321) (lf 132505178546321) (lf 203417839222834)) (node (node (lf 8117288054694580748428) (lf 13087522846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 1826911) (lf 141303419248833))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 16912924726) (lf 125906229469349) (lf 125906229469349)) (lf 1026930679425286276) (lf 57731273498697)) (node (node (lf 96217938927759) (lf 3342691) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315234853) (lf 16643981419) (lf 7315234853) (lf 7315234853)) (lf 13758931085) (lf 62129856897103)) (node (node (lf 100615582834823) (lf 16912613392) (lf 100615582834823) (lf 100615582834823)) (lf 29140480991253) (lf 188022797303878) (lf 1153060608667254972)) (node (node (lf 86441664369572614550765582) (lf 12215148598) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356244511) (lf 140202833862863) (lf 3522821))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (lf 57729259987013) (lf 62129453998121)) (node (node (lf 7674638256168252850316) (lf 3211631) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 14966972615) (lf 131407143362735)) (node (node (lf 88520954912905) (lf 10201423896) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 8120901705) (lf 140203706269886)) (node (node (lf 53328528793625) (lf 16107044899) (lf 53328528793625) (lf 53328528793625)) (lf 106115691307167) (lf 123710025212065) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 136350717116456) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 13134568226422340206660)) (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289447) (lf 15772221512) (lf 128104984289447) (lf 128104984289447)) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 3556974613) (lf 3219847) (lf 3556974613) (lf 3556974613)) (lf 26941055115281) (lf 101553901283135817486237712) (lf 132507192107185)) (node (node (lf 1286173) (lf 15771861020) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 6241869853) (lf 141304358904033))) (node (node (node (lf 78582687194285503361908741) (lf 3326251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (lf 5167980613) (lf 131407277777063)) (node (node (lf 112710479093893) (lf 3211615) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417379) (lf 131956697071716) (lf 1417379) (lf 1417379)) (lf 1679437) (lf 13429734148749316948012)) (node (node (lf 1677910023) (lf 92368640737296) (lf 1677910023) (lf 1677910023)) (lf 132504104607913) (lf 8855378520966094717072) (lf 2072805)) (node (node (lf 8117414157133615890572) (lf 126454441230366) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 6510338127) (lf 9482770504547611443392))) (node (node (node (lf 1543626759) (lf 3211583) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 109964048269376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6912811079) (lf 62129454243881)) (node (node (lf 927837191354318991) (lf 3457381) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685025453) (lf 17046683755) (lf 12685025453) (lf 12685025453)) (lf 5436465223) (lf 69826438291535)) (node (node (lf 819742003734659206) (lf 10200834072) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464594523139899412) (lf 188022797156374) (lf 69827243663423)) (node (node (lf 105014032031895) (lf 1335363) (lf 105014032031895) (lf 105014032031895)) (lf 69823350956079) (lf 1008928926708908190) (lf 3178761))) (node (node (node (lf 40133315338247) (lf 3408201) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059360903) (lf 15435874371) (lf 100617059360903) (lf 100617059360903)) (lf 99135754527527676485877828) (lf 128108608659657)) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 14966972559) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 16912678936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120623157) (lf 136903761928345) (lf 70927023808577)) (node (node (lf 18143888220177) (lf 2064419) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866551) (lf 123709890961617) (lf 3277079)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 105565196386356) (lf 106113677893777) (lf 106113677893777)) (lf 869299194305052832) (lf 130307497435301)) (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (node (lf 792726454291169416) (lf 139651399532616) (lf 792726454291169416) (lf 792726454291169416)) (lf 745551) (lf 9150634525732254580904)) (node (node (lf 3556941829) (lf 3383707) (lf 3556941829) (lf 3556941829)) (lf 62126769446929) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 51129505521685) (lf 139648446742556) (lf 51129505521685) (lf 51129505521685)) (lf 1548349) (lf 12839366271999406604316) (lf 141304224751841))) (node (node (node (lf 13221568645) (lf 3522863) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 109963377180726) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 130857454854310)) (node (node (lf 918828892453707908) (lf 3375457) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1925295) (lf 15435915366) (lf 1925295) (lf 1925295)) (lf 7315497029) (lf 139104396091597)) (node (node (lf 2080563207) (lf 9664225296) (lf 2080563207) (lf 2080563207)) (lf 8855301943827497320592) (lf 186923151458372) (lf 1693423836756508760)) (node (node (lf 17044242358287) (lf 136350046027806) (lf 17044242358287) (lf 17044242358287)) (lf 106115557073053) (lf 8523604059) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (node (lf 56628003282983) (lf 12885778496) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 66528037642341)) (node (node (lf 44533509398543) (lf 3424615) (lf 44533509398543) (lf 44533509398543)) (node (lf 11611185293) (lf 139654083887216) (lf 11611185293) (lf 11611185293)) (lf 6375989319) (lf 140203907735783)) (node (node (lf 2214797333) (lf 100065759117336) (lf 2214797333) (lf 2214797333)) (lf 3691307031) (lf 991321) (lf 14093889002892771967038)) (node (node (lf 8191210140627843104910) (lf 15033720928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823216607263) (lf 70925010329693) (lf 3326223))) (node (node (node (lf 40133852274697) (lf 3162443) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 16107044931) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 99135754527527676485861384) (lf 132506789404841)) (node (node (lf 10109040946669330530323) (lf 3482023) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12819243183) (lf 53331750412361) (lf 62129856913489)) (node (node (lf 972865490711117960) (lf 10940022812) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120623129) (lf 136354006106264) (lf 70926621089889)) (node (node (lf 53328528744465) (lf 98967321215016) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833759) (lf 141302345441489) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 155653) (lf 155653)) (node (lf 88521357631633) (lf 109962437656616) (lf 88521357631633) (lf 88521357631633)) (lf 8657575985) (lf 9445746397716005126304)) (node (node (lf 92919001325703) (lf 3359055) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288670217) (lf 2064579) (lf 3288670217) (lf 3288670217)) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 62128917192781) (lf 62129454063665)) (node (node (lf 87421711769747) (lf 10469531676) (lf 87421711769747) (lf 87421711769747)) (lf 8120606761) (lf 8255168603) (lf 141304359002361))) (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (node (lf 123708011454609) (lf 125356405981236) (lf 123708011454609) (lf 123708011454609)) (lf 1597507) (lf 61029942616103)) (node (node (lf 15944059559941) (lf 3539287) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044931881915941000) (lf 131956428636256) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1794253) (lf 876643)) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783057) (lf 132505178579089) (lf 1007715)) (node (node (lf 121506840682637) (lf 100066161770526) (lf 121506840682637) (lf 121506840682637)) (lf 35738221912093) (lf 139103322218653) (lf 141303956250849))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 15772074038) (lf 95119098552453) (lf 95119098552453)) (lf 125907571875973) (lf 1908841)) (node (node (lf 9961593105863934074886) (lf 3514795) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7315267629) (lf 139653412798566) (lf 7315267629) (lf 7315267629)) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 100615582834835) (lf 15771762704) (lf 100615582834835) (lf 100615582834835)) (lf 92484965266054652776169490) (lf 6376071239) (lf 8523833403)) (node (node (lf 86441664234464075638292494) (lf 12080021539) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 7084401006900703232156) (lf 105785658228184424664121374) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1035941177349128326) (lf 57731139051561)) (node (node (lf 82209907429036952849055752) (lf 3195245) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488437388) (lf 14027448519) (lf 132507191861423)) (node (node (lf 88520954929289) (lf 123155503644696) (lf 88520954929289) (lf 88520954929289)) (lf 12752183462) (lf 5973286937) (lf 140754603065534)) (node (node (lf 35736342749213) (lf 1925155) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372719) (lf 106390194929471083827036192) (lf 3358995)))) (node (node (node (node (lf 548871) (lf 3440927) (lf 548871) (lf 548871)) (node (lf 106113677910169) (lf 11275165736) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744829) (lf 106993846205060452603936802)) (node (node (lf 92918464454789) (lf 3342673) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 125357748158536) (lf 92919941079177) (lf 92919941079177)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 3556941843) (lf 3506553) (lf 3556941843) (lf 3556941843)) (lf 1450033) (lf 53331750363153) (lf 111225898279995991730552880)) (node (node (lf 837756402579759250) (lf 125354795368476) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120508441) (lf 122060556427418) (lf 141304358969585))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 131953475846196) (lf 319523) (lf 319523)) (lf 1614019) (lf 13208337187768711561254)) (node (node (lf 112709673787525) (lf 3178845) (lf 112709673787525) (lf 112709673787525)) (node (lf 483363) (lf 126459138850916) (lf 483363) (lf 483363)) (lf 1794243) (lf 1941613)) (node (node (lf 1237015) (lf 86871082516496) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 132506252353681) (lf 2072825)) (node (node (lf 8117414157133615939732) (lf 109961766567966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 6510338139) (lf 9482770506747171700960))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 139650191573046) (lf 125905424130181) (lf 125905424130181)) (lf 1026932878448541828) (lf 57731273498665)) (node (node (lf 113811198828687) (lf 3375461) (lf 113811198828687) (lf 113811198828687)) (node (lf 7315365933) (lf 16644923512) (lf 7315365933) (lf 7315365933)) (lf 14832738445) (lf 62129856897071)) (node (node (lf 100615985488019) (lf 139647641436176) (lf 100615985488019) (lf 100615985488019)) (lf 4094074917) (lf 1540282755513368598) (lf 2089087)) (node (node (lf 86441664369572064459407374) (lf 12885426211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823350956091) (lf 123710025097375) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 15033983072) (lf 100616656707719) (lf 100616656707719)) (lf 57729796874311) (lf 66527500509225)) (node (node (lf 7674638256168252850312) (lf 3244399) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 119307817394325) (lf 15771828248) (lf 119307817394325) (lf 119307817394325)) (lf 4362526773) (lf 136904298930377) (lf 2105473)) (node (node (lf 35736342749201) (lf 16107462768) (lf 35736342749201) (lf 35736342749201)) (lf 140200686117039) (lf 141302345490649) (lf 3326229)))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 16912810024) (lf 88521223381137) (lf 88521223381137)) (lf 106115557105825) (lf 13134568226422340206628)) (node (node (lf 110512261111941) (lf 3473749) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 131954818023496) (lf 128104447402121) (lf 128104447402121)) (lf 647245) (lf 9150666052579048063176)) (node (node (lf 29139004465157) (lf 3309947) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 101553901350691461298487312) (lf 132507057660081)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (lf 12685107355) (lf 6510321741) (lf 141304358904001))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 3277151) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532077) (lf 136354743648356) (lf 1532077) (lf 1532077)) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 3691192343) (lf 98965710602256) (lf 3691192343) (lf 3691192343)) (lf 132503030800529) (lf 8855446076609906966672) (lf 2072757)) (node (node (lf 1302559) (lf 10604077086) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 8523620447) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3309887) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 123158187999296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4899528711) (lf 66527500755017)) (node (node (lf 927837191354310790) (lf 3506533) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879686285) (lf 17047576702) (lf 11879686285) (lf 11879686285)) (lf 6376005711) (lf 69826438291503)) (node (node (lf 1253401) (lf 10939990040) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 1777753) (lf 14093889002893577404510)) (node (node (lf 7010483411371519295630) (lf 13422362659) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823350956063) (lf 1144036915530023070) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3424585) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875364007) (lf 15436636262) (lf 127005875364007) (lf 127005875364007)) (lf 99135164195684672269221896) (lf 128108608659625)) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (lf 7449468943) (lf 16040714383) (lf 62129856946281)) (node (node (lf 972865490711134356) (lf 139648178307096) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362526761) (lf 136354476007624) (lf 70927023743073)) (node (node (lf 53328528777241) (lf 2064547) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 141302345474265) (lf 3293463)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 12080144436) (lf 123708011454621) (lf 123708011454621)) (lf 1153027620231151792) (lf 15369543845)) (node (node (lf 110512261243017) (lf 3408215) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915957412) (lf 125359358771296) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 745539) (lf 9150666052578913616040)) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91882494582086001678942224) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 51131384602653) (lf 10603487262) (lf 51131384602653) (lf 51131384602653)) (lf 35738222026805) (lf 139103322218715) (lf 141304224751809))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (lf 6778626117) (lf 1071984270166769830)) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 1925307) (lf 15772467302) (lf 1925307) (lf 1925307)) (lf 7315628109) (lf 139104396091565)) (node (node (lf 3691241495) (lf 13087408144) (lf 3691241495) (lf 3691241495)) (lf 3691421747) (lf 1531274456746983444) (lf 17249018073)) (node (node (lf 34636696870935) (lf 16912728094) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472877) (lf 6376087583) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 3473729) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56627600613383) (lf 15772155968) (lf 56627600613383) (lf 56627600613383)) (lf 127007486189767) (lf 62129454227529)) (node (node (lf 44532435656713) (lf 3457383) (lf 44532435656713) (lf 44532435656713)) (node (lf 15906218149) (lf 16913465464) (lf 15906218149) (lf 15906218149)) (lf 7449731143) (lf 132507192058063)) (node (node (lf 84628054144109948558278664) (lf 105563317338136) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638307581975) (lf 729113) (lf 14093884496544365527102)) (node (node (lf 8191210140627843072142) (lf 15301640227) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 96111964126363120197550110) (lf 106390194929471084095537232) (lf 3375377))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 119310502125765) (lf 136904835915977)) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 62127843434569) (lf 62129856913457)) (node (node (lf 17044376608787) (lf 92369446043676) (lf 17044376608787) (lf 17044376608787)) (lf 4362510377) (lf 1794139) (lf 70926621089857)) (node (node (lf 53330676293649) (lf 100066832859176) (lf 53330676293649) (lf 53330676293649)) (lf 140200551768223) (lf 141302345375905) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 123156577386536) (lf 106113677910173) (lf 106113677910173)) (lf 8657575969) (lf 9445746397715736690848)) (node (node (lf 110511187370119) (lf 3490127) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046832169) (lf 17046683715) (lf 7046832169) (lf 7046832169)) (lf 119311039013001) (lf 132506789388457)) (node (node (lf 1677893651) (lf 3424633) (lf 1677893651) (lf 1677893651)) (lf 12819226767) (lf 53331750395921) (lf 111225898279995991999184976)) (node (node (lf 102815008792731) (lf 13087506460) (lf 102815008792731) (lf 102815008792731)) (lf 8120606745) (lf 12765696389844770185242) (lf 141304359002353))) (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 126455917625396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 565315) (lf 61029808136231)) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 385069) (lf 136354475212896) (lf 385069) (lf 385069)) (lf 1925325) (lf 1007723)) (node (node (lf 99516071190661) (lf 3309953) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 132506252353737) (lf 1007667)) (node (node (lf 121508719730837) (lf 105563719991326) (lf 121508719730837) (lf 121508719730837)) (lf 33538661785629) (lf 139103053652125) (lf 141303956250817))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 131953610063926) (lf 125905692598437) (lf 125905692598437)) (lf 1026932878649893058) (lf 62129454243941)) (node (node (lf 87420906365063) (lf 3539297) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094009381) (lf 16107044971) (lf 4094009381) (lf 4094009381)) (lf 14832738501) (lf 1957999)) (node (node (lf 87421443301511) (lf 131951059927056) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 5973270551) (lf 13946306040904549089338)) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298010295745849426076) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 13422362691) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 66528037642313)) (node (node (lf 6493974569610265067656) (lf 3309933) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 14966989007) (lf 140203773452495)) (node (node (lf 119307817394327) (lf 125354526933016) (lf 119307817394327) (lf 119307817394327)) (lf 12752183446) (lf 6510288969) (lf 140754602934462)) (node (node (lf 53328528793629) (lf 1335403) (lf 53328528793629) (lf 53328528793629)) (lf 106115691372703) (lf 106390194929469984315408416) (lf 3391763)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 15771959336) (lf 123705863954585) (lf 123705863954585)) (lf 106115691323553) (lf 1876069)) (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402149) (lf 126457259802696) (lf 128104447402149) (lf 128104447402149)) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 1946361877) (lf 3539321) (lf 1946361877) (lf 1946361877)) (lf 62126769446959) (lf 62127843385361) (lf 111225898279994892218925104)) (node (node (lf 981871590655615122) (lf 126454307012636) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511056562061215858712) (lf 1810525) (lf 141304358969569))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 136351522422836) (lf 417827) (lf 417827)) (lf 1630403) (lf 13208364209916567142438)) (node (node (lf 95118293082253) (lf 3277149) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736881380318609442) (lf 15301697636) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1925339) (lf 62129722662989)) (node (node (lf 1677910035) (lf 9663963152) (lf 1677910035) (lf 1677910035)) (lf 132504104607917) (lf 8855446076609906966728) (lf 2040037)) (node (node (lf 8117414157133615939724) (lf 123155906297886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 69825498701915) (lf 9482770506747171569856))) (node (node (node (lf 1543577607) (lf 3277113) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 12885450816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630279) (lf 66528037642343)) (node (node (lf 783713206245908614) (lf 3391845) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 90673421238059478307602444) (lf 2064491) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15906480269) (lf 69826572574799)) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (lf 4094074901) (lf 188022797303830) (lf 70927023726687)) (node (node (lf 88521357615255) (lf 12886237248) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956087) (lf 140202833862815) (lf 3383707))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 15301640259) (lf 127005875314855) (lf 127005875314855)) (lf 57729796874309) (lf 132506789404901)) (node (node (lf 7674638256168252833928) (lf 3260783) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 13893165199) (lf 9372026984762365821102)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (lf 3691421737) (lf 123709622395033) (lf 70927023808625)) (node (node (lf 53328528793617) (lf 16643981347) (lf 53328528793617) (lf 53328528793617)) (lf 140200686117023) (lf 123710025179297) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728433) (lf 13134550210374361710628)) (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 136352864600136) (lf 97318121808009) (lf 97318121808009)) (lf 630851) (lf 9150666052579048063144)) (node (node (lf 1946329093) (lf 3416479) (lf 1946329093) (lf 1946329093)) (lf 62126769446957) (lf 123709085573321) (lf 141303419117745)) (node (node (lf 33537051025421) (lf 136349911810076) (lf 33537051025421) (lf 33537051025421)) (lf 12819325083) (lf 6510321693) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (lf 6778593349) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 3293535) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1925293) (lf 16913301604) (lf 1925293) (lf 1925293)) (lf 6241787981) (lf 139104396091621)) (node (node (lf 2080563219) (lf 100065222246416) (lf 2080563219) (lf 2080563219)) (lf 132504104607889) (lf 6241853509) (lf 1876149)) (node (node (lf 18144022454295) (lf 15771877406) (lf 18144022454295) (lf 18144022454295)) (lf 106115557138589) (lf 6510338079) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 125357211287616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6912860231) (lf 66527500754985)) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 136355548954736) (lf 15906250925) (lf 15906250925)) (lf 7449747535) (lf 110620845065368920025317422)) (node (node (lf 18143619768341) (lf 92369177608216) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 794713) (lf 14093889002893577404478)) (node (node (lf 8191075032088930599054) (lf 13423108168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823216705567) (lf 1843297) (lf 3260681))) (node (node (node (lf 22541129293829) (lf 3457353) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005875298439) (lf 1925187) (lf 127005875298439) (lf 127005875298439)) (lf 99135754527523827993837576) (lf 136905372803303)) (node (node (lf 3422724115) (lf 3441009) (lf 3422724115) (lf 3422724115)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 70926084202605)) (node (node (lf 972861642219094152) (lf 86871887822876) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120705079) (lf 123159866572952) (lf 70927023743041)) (node (node (lf 53328528777233) (lf 17046683683) (lf 53328528777233) (lf 53328528777233)) (lf 105015642808479) (lf 123709890961569) (lf 3326231)))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 13087703092) (lf 106113677861009) (lf 106113677861009)) (lf 1153027620231151776) (lf 1062977070777794724)) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12175328519692063703106) (lf 1925227)) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 85837127663781805736280084) (lf 10940039198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 123709890977949) (lf 141304224686305))) (node (node (node (lf 11074117765) (lf 3195187) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 125356540198966) (lf 55528894275589) (lf 55528894275589)) (lf 6778560517) (lf 127558852591782)) (node (node (lf 17043571204103) (lf 3440993) (lf 17043571204103) (lf 17043571204103)) (node (lf 1053944579064430754) (lf 131956831289446) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 6241755149) (lf 139104127393965)) (node (node (lf 3691175943) (lf 109960827043856) (lf 3691175943) (lf 3691175943)) (lf 3959857203) (lf 186923151458324) (lf 141303956185305)) (node (node (lf 52228882915351) (lf 139648580960286) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472861) (lf 8523604047) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (lf 127007083520135) (lf 62129454227497)) (node (node (lf 82208726765350394861289480) (lf 3506535) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12684992653) (lf 139654620758136) (lf 12684992653) (lf 12684992653)) (lf 5302181903) (lf 132507192058031)) (node (node (lf 88520954929301) (lf 10201096216) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 6510288969) (lf 141304358887615)) (node (node (lf 1318945) (lf 15302156388) (lf 1318945) (lf 1318945)) (lf 106115691405495) (lf 106389051217826615441096736) (lf 3440913))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 16643981379) (lf 1384489) (lf 1384489)) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 62128917192783) (lf 62129856716849)) (node (node (lf 32437673631771) (lf 98966515908636) (lf 32437673631771) (lf 32437673631771)) (lf 4362510361) (lf 6376104027) (lf 70926620958785)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588751483038) (lf 9445746397716005191888) (lf 3244315))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 125355600674856) (lf 123705863954589) (lf 123705863954589)) (lf 96718788228421268288176160) (lf 9445746396616225063072)) (node (node (lf 110512261111943) (lf 3178833) (lf 110512261111943) (lf 110512261111943)) (node (lf 89464347790445215167578120) (lf 17047249022) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 62127843418129) (lf 111225898279995991999184944)) (node (node (lf 120407194837147) (lf 109961632350236) (lf 120407194837147) (lf 120407194837147)) (lf 8120705065) (lf 14967087323) (lf 141304359002337))) (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 12080472116) (lf 1335331) (lf 1335331)) (lf 581699) (lf 13208364209916567371846)) (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 368675) (lf 16913268832) (lf 368675) (lf 368675)) (lf 1794255) (lf 1941739)) (node (node (lf 99516339626117) (lf 83572547584016) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 123709085524113) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 10603749406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11658630518499585654812) (lf 1135028616763637916) (lf 141303956119745))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 136351656640566) (lf 99517145063557) (lf 99517145063557)) (lf 918844288368394372) (lf 66527500755045)) (node (node (lf 96216999387271) (lf 3309923) (lf 96216999387271) (lf 96216999387271)) (node (lf 3020201997) (lf 16108052592) (lf 3020201997) (lf 3020201997)) (lf 15906480325) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 136349106503696) (lf 100615985504407) (lf 100615985504407)) (lf 3557187605) (lf 6375923735) (lf 16980353213)) (node (node (lf 86441664369572614550798350) (lf 12214255651) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1564735) (lf 123710025195679) (lf 3416479))) (node (node (node (lf 13355901063) (lf 3260741) (lf 13355901063) (lf 13355901063)) (node (lf 96218610196615) (lf 13423370312) (lf 96218610196615) (lf 96218610196615)) (lf 44535120453701) (lf 66528037642281)) (node (node (lf 7674566190327676371080) (lf 3342701) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 16040730831) (lf 140203773452463)) (node (node (lf 119307280507017) (lf 126454038577176) (lf 119307280507017) (lf 119307280507017)) (lf 12282282134) (lf 8120967257) (lf 1153061708313116862)) (node (node (lf 35736342749209) (lf 1925283) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117047) (lf 123710025212121) (lf 3522835)))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 131952670539816) (lf 106113677910161) (lf 106113677910161)) (lf 141300197744817) (lf 59930162520133)) (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 13422649416) (lf 97318121824393) (lf 97318121824393)) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 1677893637) (lf 3187075) (lf 1677893637) (lf 1677893637)) (lf 62125695688721) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 981886983952621714) (lf 10469859356) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341787) (lf 6510321755) (lf 141304358969537))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 811043) (lf 16912908340) (lf 811043) (lf 811043)) (lf 1613893) (lf 131407277777095)) (node (node (lf 95118293049477) (lf 3342685) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433773) (lf 15772450916) (lf 1433773) (lf 1433773)) (lf 1053962173398220994) (lf 62129722662957)) (node (node (lf 2080579607) (lf 10939924496) (lf 2080579607) (lf 2080579607)) (lf 106114751733905) (lf 8265082710607389065360) (lf 2039989)) (node (node (lf 8117414155484147122316) (lf 125354929586206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 53332690034719) (lf 9482770506746634698944))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 13087801408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5302198343) (lf 62129454243913)) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686309) (lf 2064619) (lf 11879686309) (lf 11879686309)) (lf 1695823) (lf 69826572574767)) (node (node (lf 711652314142883974) (lf 86871619387416) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557072917) (lf 188022394503190) (lf 69827243663455)) (node (node (lf 122606352326807) (lf 1597475) (lf 122606352326807) (lf 122606352326807)) (lf 35738356146207) (lf 140202699612319) (lf 3457287))) (node (node (node (lf 13745036271623) (lf 3375433) (lf 13745036271623) (lf 13745036271623)) (node (lf 127004935774343) (lf 15302418532) (lf 127004935774343) (lf 127004935774343)) (lf 57729796874249) (lf 136904835916005)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691421721) (lf 136904298930329) (lf 70927023808609)) (node (node (lf 53330676293663) (lf 16644333688) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 123710025113761) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 100067638165556) (lf 123705863938201) (lf 123705863938201)) (lf 141300197728417) (lf 13134568226422339960868)) (node (node (lf 110511187435657) (lf 3539285) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289417) (lf 16913072200) (lf 128104984289417) (lf 128104984289417)) (lf 745549) (lf 8855486620552901755048)) (node (node (lf 3557007381) (lf 3359103) (lf 3557007381) (lf 3557007381)) (lf 62125695639569) (lf 132505178595529) (lf 9445818464107210014928)) (node (node (lf 51131384569883) (lf 16912711708) (lf 51131384569883) (lf 51131384569883)) (lf 104466222637210) (lf 6241755165) (lf 141304224751857))) (node (node (node (lf 11074084997) (lf 3440943) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 13087719478) (lf 55528894308389) (lf 55528894308389)) (lf 4899512325) (lf 130857454854342)) (node (node (lf 918828892453732493) (lf 3318163) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1532079) (lf 139653278580836) (lf 1532079) (lf 1532079)) (lf 6241755205) (lf 132507057823917)) (node (node (lf 3691175955) (lf 105562780467216) (lf 3691175955) (lf 3691175955)) (lf 8855234388183685070992) (lf 6241689621) (lf 2039929)) (node (node (lf 34636831121431) (lf 131951999451166) (lf 34636831121431) (lf 34636831121431)) (lf 139101174472885) (lf 69825498701855) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (lf 6912794631) (lf 57731273269289)) (node (node (lf 44531361898505) (lf 3408231) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684992677) (lf 16913399920) (lf 12684992677) (lf 12684992677)) (lf 5436465167) (lf 110621361578709332567638062)) (node (node (lf 1677910037) (lf 98966247473176) (lf 1677910037) (lf 1677910037)) (lf 1499191) (lf 729161) (lf 14093889002893577273406)) (node (node (lf 8191210140627843104918) (lf 15033172003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 53332690051153) (lf 3244303))) (node (node (node (lf 40133315338245) (lf 3490121) (lf 40133315338245) (lf 40133315338245)) (node (lf 6715398561535624495238) (lf 1925315) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 99135754527527676485877768) (lf 132506789404873)) (node (node (lf 3422740499) (lf 3457393) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 1712209) (lf 62129856946257)) (node (node (lf 972865490711134344) (lf 10469269532) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623145) (lf 136354476007576) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 17046986878) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833775) (lf 123709890896033) (lf 3375385)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 109963242962996) (lf 123705863905425) (lf 123705863905425)) (lf 1153027620231053472) (lf 1892455)) (node (node (lf 7379454313395251101828) (lf 3473751) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 15033262176) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695949) (lf 893035)) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 85837127663781805736230924) (lf 92369580261406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 139103053766813) (lf 141304224686273))) (node (node (node (lf 13221601413) (lf 3309875) (lf 13221601413) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 126456051843126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681079912863791333380) (lf 1071984270166769830)) (node (node (lf 25840603766799) (lf 3473761) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 84022336846697872777953286) (lf 125353990062096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187603) (lf 186922882859028) (lf 140754200363224)) (node (node (lf 34636696838159) (lf 11274616867) (lf 34636696838159) (lf 34636696838159)) (lf 103915996946589) (lf 6375989279) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 56628003266567) (lf 136352327729216) (lf 56628003266567) (lf 56628003266567)) (lf 927851487757353094) (lf 66527500738633)) (node (node (lf 82209907429028706310520840) (lf 3539303) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 15906349229) (lf 17047715966) (lf 15906349229) (lf 15906349229)) (lf 7449862223) (lf 140203907735759)) (node (node (lf 84122774184073) (lf 13087473688) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 8120967257) (lf 140203773386943)) (node (node (lf 18144022470681) (lf 15435874339) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405471) (lf 106390194929471084095537184) (lf 3457297))) (node (node (node (lf 84122371432583) (lf 3293515) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751782921) (lf 16644595832) (lf 2751782921) (lf 2751782921)) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 53331750412305) (lf 70926084186193)) (node (node (lf 50029859676187) (lf 100066027552796) (lf 50029859676187) (lf 50029859676187)) (lf 8120705077) (lf 8255152219) (lf 70926084087873)) (node (node (lf 87046201075363972785569808) (lf 11274838056) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 1581121) (lf 8302034753247350751392) (lf 3293467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15223a2c6a50e89 0x1522570c4510aba 0x2912571c4550b62 0x32572ca3f0c9a) (w 0x82573c137027a 0xd52574c07f0112 0xaf2093c127048e 0x821f0c3e107d6)) (q (w 0x2332575c0850122 0x246444c4aed922a 0x6ba578c86f15df 0xda2579c4c9098a) (w 0xaf41fb87630606 0xda63a483b10782 0x33a57ac28f0831 0x1b1c3aa4af78612))) (q (q (w 0xe4c0c74af98eea 0x1fda1c9c1a90362 0x171425747f795de 0x155c29e4afb8b92) (w 0x47c092802095fb 0x2c0648c891695ff 0x2c0e0a081450041 0x288a40ec8ef1039)) (q (w 0x2c165158a2f0d6a 0x2c1e397873315b5 0x2c263cd879914a5 0x2c2455387a714c1) (w 0x298410889ba9613 0x8340bb4b0b954e 0xf7c1f482bc961b 0xfa6105817687bf)))) (q (q (q (w 0x2a22587c6090c4d 0x2a52588c5710ade 0x2c465888aa50ada 0x25bc4b0856b12c5) (w 0x1cac5174b139622 0x223258bca2d162b 0x297a58cc8991232 0x2c6e55289b90422)) (q (w 0x2c763c7878314c1 0x2c7456f879b14c5 0x88410589ac8f37 0x22e2590c177163f) (w 0x2c9648b8b239232 0x1524593cb190a7d 0x1ca2595c5591653 0x178a47dc7cd11f6))) (q (q (w 0x1d5a596c77d0abe 0x19343854b2f8ee2 0x2c865908a529663 0x2c84110820d1349) (w 0x1e2452f4b2182ee 0x2cce3cd8adb15ba 0x2cd646d88f9113d 0xf9c59bc6d90ec5)) (q (w 0x2cee1fc83609673 0xd9259ec6910e7d 0x24544474b3f87f2 0x14ec5a1c8bb1683) (w 0x29525a2c5550bba 0x2d1e4fe8a510d12 0x1774591cb231131 0x2d2e59185489693))))) (q (q (q (q (w 0x23025a6c26d0c79 0x178c42e88c19186 0x2cfc5194b4f880e 0x241c4484b5194c6) (w 0x2d4e0cf85411006 0x294a5aacb430bb9 0x26b25abca510ada 0x215a5acc9ab0ada)) (q (w 0x8544ba4b5b9232 0x2d7e3f6813e96bb 0xaf25b0c20103a5 0xcc42104b63864e) (w 0x75610081d496cb 0x26225b3c5250c0d 0x23ca5b4c9870ada 0x1cbc58a4b6b9232))) (q (q (w 0x2db63918614962b 0x1fca5b7c6b50e91 0x22e42f147c18f82 0x20bc45b887e8fe7) (w 0x28b25b8c2ad093a 0x15225b9c7330e56 0xcc420d4b7589ba 0x2de6120835496ef)) (q (w 0x2dee35a86e10e31 0x2df610583ed083d 0x20c615687c51061 0x2dfe10a81231431) (w 0x25f45c0c733132d 0x9ac1b04b7f96fe 0x5ba5c2c3e51707 0xfb40ed4b87823a)))) (q (q (q (w 0x1fbe47f87ee9713 0x2e2e24684bf091d 0xaf23fac7c50fe9 0x24544214b8d859e) (w 0x27bc53f80209087 0x169435c8748971f 0x225446188449723 0x234447c88929727)) (q (w 0x2e5e30a853f172b 0xd825cccb430bc9 0xfc415e4b9b84ca 0x2d6e5ad8916973b) (w 0x28625cfc8c31129 0x294a5d0ca210442 0x26b25d1c217042a 0xa7a5d2c2170402))) (q (q (w 0x1d225d3c2310466 0x241c4824ba98d56 0x2eb65a089029757 0x1d5a46ac91911a9) (w 0x82c0b74baf8e82 0x2e9c34789ea9763 0x2ed635a87189767 0xab25dbc77515a9)) (q (w 0x2dac48b4bb9905e 0x1b1c3ac8b31122f 0x19fc13782a096d7 0x2ef627586ee9777) (w 0xd9a5dfc2cf0671 0x13142574bc184da 0x181430384e90b0e 0xa7c1fb8bbe9787)))))) (q (q (q (q (q (w 0x9b45dfc3610542 0xa8a5e3c67f178b 0x9041514bc98652 0xcc420f4bcb864e) (w 0x1aec1948720979b 0x8442e68b88979f 0x1f3444c854c9713 0x178c5e8c8b90f9b)) (q (w 0x825eac55f17a7 0x1c624d4c99d1352 0x2f5e34782a305b6 0x2f660a481430041) (w 0xa825eac5b317a9 0x10825edc68f0662 0x10625eec215077a 0x825efc2ff05ee))) (q (q (w 0x5d25f0c121023a 0x4840bc4be38206 0x50c5ec8aeb17cb 0x5cc08e8aea97cf) (w 0x8545f3cbe702ee 0x2fae483889c97d3 0x2fbe2a48bed923a 0x22f45f8c90710e5)) (q (w 0x2fd647f87b897e7 0xa8a5fbc00d105a 0x1b0636082d505b6 0x12740068bf510f9) (w 0x2fe647f887c97eb 0x25c25fdc5b30a91 0x24544384bfd8e56 0x30062388bff911e)))) (q (q (q (w 0xaf2045c08b0545 0x18521d8c3b10782 0x1f143e14c03846e 0x1f1c44785388f87) (w 0x301646188a08f8b 0x301e2ca81170a79 0x302611b86630c29 0x177a605c3dd0839)) (q (w 0x10d45284b4b9696 0x2d0c2ef4c0d94aa 0x304659185de981f 0x1fe243bc8c310ed) (w 0xee41ef47f98f96 0x304e1028421083e 0xaf41ef83ab0839 0x143c2f14c15864e))) (q (q (w 0x30561028c14982f 0x25f260cc4350a71 0x81420e4c1b821a 0x1eec3dc800c983b) (w 0x14f458c8bfa8f77 0xbfc17b841a983f 0x308e29787169843 0x1c5a612c88f0a79)) (q (w 0x130c3614c2789ee 0x288a614c7190e3e 0x28e2615ca1f086a 0x1122616ca3d086a) (w 0x1f2c4134c2f808a 0x212e3e5884a904f 0x211a618c2690579 0x2fdc15647cb8f96))))) (q (q (q (q (w 0x2fde2848470908f 0x1272416c82d0559 0xea415e4c3390fa 0xefc1d782bc986b) (w 0xefe47c88f6875f 0x23de21a865b08e1 0x30de3c1878b15ad 0x30dc56f879715b1)) (q (w 0x21d647c88749873 0x14fa60dc1111835 0x2a40d84c3b97fe 0x14b629680ec987b) (w 0x14e261fc7250ead 0x1ecc0064c418b26 0x9b450947b38f6a 0x1ed61b783811492))) (q (q (w 0x1cb458a82371569 0x31161f284189887 0x14f23e3c7c71849 0x16542ef4c258b2a) (w 0x31261f38762988f 0x1ed65fe87b51629 0x312e2aa844d183d 0x30462d98c1117f5)) (q (w 0x31362ca8c0f180d 0x313e2aa844d17f5 0x1fea3dac72b0f69 0x2c8c2f147fb921e) (w 0x16cc50a4c518a96 0x28cc13689fc98a7 0x45c2ca8c1e98ab 0x1aac38b8ad6983f)))) (q (q (q (w 0x232c23886170a12 0x2fec44c891910de 0x2b7c62184350cc6 0x1d8454b8a13156a) (w 0x315e39d872b0e5a 0x2464284886f11ed 0x2fec3d2889915ae 0x2ad41bd879b14c2)) (q (w 0x1cac3968a971426 0x13a42718c570e7e 0x1a4216844d08be 0x316604480e698af) (w 0x2c54136863518ad 0x265a62bc6330aaa 0x24644468c0717d2 0x1e6c5308bfb1132))) (q (q (w 0xdec2b8842d089a 0x15c439f872b1426 0x9b458a85550466 0x1e6e62b86330f6a) (w 0x301a5f4c09501d5 0x292262bc5951732 0xdb45094c5b86d6 0x30544dd4c5d9492)) (q (w 0xd741e383d7083e 0x21f447f87b915ce 0x164c08c8a61093a 0x14fc1b589970b1e) (w 0x22344248c070a72 0x226445089191186 0x13a43b08adf17f6 0x2a5c22f8435099e))))))) (q (q (q (q (q (q (w 0x3174134873f0ae2 0x10b4226823304ae 0x155431a863300d2 0x2b3454089f10f6a) (w 0xcec3968ab5159e 0x1cac3cd8a49162a 0x265c10a8a6095cf 0x24644468c0706d6)) (q (w 0x1cfa60acbfb1132 0x13a422f8c5d8ae2 0x305456f8c5f8ec2 0x1a4216844d15ce) (w 0x1ed42aa86350c66 0x1cac3cd8a49162a 0x29241b58b1c95cf 0x26ec0478b0298c3))) (q (q (w 0xd741b683d71426 0x2f840b981790256 0x22344248c07132e 0x226445089191186) (w 0x318456f8bfb182a 0x292419d8ae70e76 0x95c58a879b0e56 0x1a4216844d0466)) (q (w 0x316239dc7b50aaa 0xc04067479b8152 0x212604d81788f6b 0x15c45f348a18ae2) (w 0x2c0e095854e95cf 0x30d25f0c147167d 0xccc5f44be78766 0x30563958ade97d3)))) (q (q (q (w 0x1a460a842d18bd 0x117c2b58aa6982b 0x1cfc395876109d2 0x18d43198069085a) (w 0x1cbc5184c358e76 0x25cc525836f18bf 0x18cc31a8c15186a 0x28541c08c5e98c3)) (q (w 0x30d44b98c6104da 0x18ce31a8633182a 0x1cec554879915bd 0x24644654c158c66) (w 0x317e10088a0986b 0x30543c1878d154d 0x1d5a319c73b0c66 0xd923c1c5c107a6))) (q (q (w 0xc040694c15828e 0x318e1db8a4898c3 0x1d6a632c3811629 0x152a633c6270e46) (w 0x158e2b184510b82 0x56a634c1570a9d 0x32c0ec47f78fee 0x31ae06480ea8197)) (q (w 0x2b6a636c6c70ea5 0x5fc5b84c6f8f42 0x245c3854c7182fa 0x31ce5838a2c922f) (w 0x31d61c58c650702 0x247263bc5150911 0xacc1fe4c79920e 0x3c0a742b3855e))))) (q (q (q (q (w 0xb4419b43fd8022 0x31ee20f841d05fa 0x14fa5ffcbff08f1 0xb3c1aa4c7d886a) (w 0x170456e4c7f8842 0x153458c853c9903 0xedc5678be69907 0xeac1dc82bc990b)) (q (w 0x6c42ce818e990f 0x86c21082d3034e 0x3226606853e8b3b 0x153a5a8cb511349) (w 0x2d42645c62d166a 0x235a5a8c12b025e 0x1a41b34c8d922a 0x13ac3764c8f80ce))) (q (q (w 0x1b443698b709923 0x325657884749927 0x5da64bc90711e9 0x85c0944c9980be) (w 0x3c02f817702ea 0xd9417f8279002e 0x2c642a74c9b86ce 0x3276228855715fa)) (q (w 0x107a64fc72b14c1 0x9fc3154ca1864a 0x245443888d708ea 0x10d4466cc09119a) (w 0x1cbc4b289570c12 0x2c4c32b84510e5a 0x175439f85530ade 0x2332651c7a70e6e)))) (q (q (q (w 0x233630484350aae 0x107c21083e3190d 0xaf46438c0a994b 0x329e652832d064a) (w 0x32a62d0851b0c0d 0x233a655c17f0b09 0x1a2c56348cf920e 0x2e543084cad9522)) (q (w 0x31e663c88d8972b 0x223a46dc8f911b5 0x155c29f4c8d991a 0x2332657c4651856) (w 0x2c54466cab508a2 0x32c6396872b0c86 0x38440389190fb5 0x12740be80c1038a))) (q (q (w 0x23fc417887d055a 0x343df87b9116e 0x3860f0825904b6 0x31d464f8cb11945) (w 0x1cac3458a9684b7 0x9e23dcc72b15ae 0xd9411982f70292 0x118c24447db86c6)) (q (w 0x127c2508441001e 0x3ec0d285a70252 0x181c0bb81790b0e 0x69629380970c0a) (w 0x2922220c09117c9 0x12863958b1506da 0x88413e841f0fb6 0x2fc63845a78f4e)))))) (q (q (q (q (q (w 0x2f405f88468fb7 0x7140e4817d02f6 0x31c407c417d83c2 0x202448a87e501c2) (w 0x9fc356825902fa 0x1d6437f874108aa 0x1d6c63386290e4a 0x232c49088dd0c26)) (q (w 0x201c40689191186 0x8c4a4811702fa 0x2f6415f832b132e 0x18242e086c70256) (w 0x2b7c64d82bd15ce 0x2b345418ab51376 0x27cc56789f11502 0xf9c1ee8b151886))) (q (q (w 0x9f417c84a107ca 0x1cbc396872b0442 0x3862d383c70ade 0x24841a887250eb5) (w 0x203448c88c31082 0x1704363817d100e 0x2b7c01182bf022e 0x2f641e289971376)) (q (w 0x32941f283e70256 0x2a0c25089491936 0x2b3c4f88a81159a 0x9f458a8c4313e6) (w 0xf1c2b7872f0e56 0x1e9c21083910732 0x38421081a50442 0x1e9c397872b0442)))) (q (q (q (w 0x1bc434b85a70ade 0x2ff4396825b0f72 0x31d413e8ca30c86 0x1cac56040e1993e) (w 0x18c41b140e181c2 0x2c9a12dc3e70ec6 0x155c4cb854d022e 0x2ad454b8c87086a)) (q (w 0x17044dd427f959e 0x2c5413f85a795be 0xd9411982730256 0x88420e8c1506c6) (w 0x96c395867b0cde 0x1e9c2b7873f0942 0x95c095836684ff 0xaf4643859c8c63))) (q (q (w 0x241c405817c8b3b 0x8c44e8949132e 0x2f642a68ae90b3a 0x5e40b9812b0286) (w 0x2b3454089f10442 0xaf415f89bb1506 0x1d6a2cec9f3159e 0x302439187570dea)) (q (w 0x230c48d88d30c2e 0x14fc4478895122a 0x10d42ab859d0206 0x2ad454b8adf0b4e) (w 0x19d43218c4315ae 0x96c395867b0cde 0xf8c1ee83e5078e 0x1e9c39f84a104fe))))) (q (q (q (q (w 0x234212dcb150ade 0xd40b9427f91f2 0x96c64f459d82ee 0x19d439f40e181c2) (w 0x47c574425b8f46 0x1a5e10f817702e6 0x107a3dccc9710e5 0xcac1ef47e585ee)) (q (w 0xaf2404c41d0842 0x10841ee83e3065a 0x3845fe480d883a 0x2bbc480482f98ea) (w 0x1564423c7390a9a 0x21f61ee82bc90e7 0x1532468c185072d 0x1ccc4b84ae797da))) (q (q (w 0xd8a651c957193f 0xdc1aa4cb187ce 0x2eb429e4cb3806a 0xddc5244cb58e72) (w 0x32e63d08a48996f 0x2daa65dc05f15fd 0x25242d38a970a1a 0x2dae56f8ad71582)) (q (w 0x153c30a8c351131 0x30d63048451086a 0x32f656583771485 0x18f25c6c2f91719) (w 0x17044394cbf80c2 0x330e28684789983 0x107c662c2fd0ec5 0x1f0c0064cc787c2)))) (q (q (q (w 0x67c0528c708f87 0x11e2052c1e1033a 0xc945f34cc980f6 0x1ccc65b8b069997) (w 0xf8c3f28362996f 0x2f646598be7199b 0x2ac2667c17302f2 0x18da668c6670cc2)) (q (w 0xd9a669c4f309da 0x2bfc5ec817700be 0x2a0c5678ccf024a 0x333e1108cb70e66) (w 0x2bfc5b5827506cd 0xd543b6832b02c2 0x2e3456b8adf057a 0xf1c1f383e507ba))) (q (q (w 0x321420e8421101a 0x1ccc6668a83159e 0x32dc5838ccf0ada 0x169c4394b6b8442) (w 0xd9a667c12b028e 0x333c0b981771976 0x199c54187950ed6 0x2dac3d087a915ae)) (q (w 0x32ee1108cb7160e 0x1b1c22686371581 0x22643ac85490d8a 0x241c48c85a7123a) (w 0x241448083c707ca 0x333c39c869b06ca 0x32ec2a9856d0e6a 0x1e5456b8adf0cce)))))))) (q (q (q (q (q (q (q (w 0x2dac3b587a10f52 0x9f44178cb7160e 0x2ba40bc482f87fe 0x1a5c0a4814315fe) (w 0x107c1f18be68d2f 0xedc5674ae98842 0x8845b5c42115d2 0xc5c34b8948996f)) (q (w 0x1e843d48a8315ae 0x20bc1858221196e 0x3a466980d28d2f 0x32cc04f825105b2) (w 0x102c02f827906aa 0xd9c34d83e507c6 0x1a6e0b7873506ca 0x2bfc075806306cd))) (q (q (w 0x333c4a4869b02da 0x17e45418ad7062e 0x1dac3d087a90f2a 0x1cdc34b856d16d6) (w 0xc2c110827d160e 0x26da142c82f050a 0x3aa2fcca450276 0x318c2104697818a)) (q (w 0xddc1858cb90442 0xa164178285160e 0xd8c37086d904f1 0x20be1f8869b8ec6) (w 0x71257fc3f71739 0x202c29f85390326 0x227448c8907111a 0x155c21a854d1132)))) (q (q (q (w 0x2dae18183629133 0x1d625cec3f70ec6 0x1dd4363840716b6 0x1c2c3dc847696b7) (w 0x29823dcc50d0d8e 0x18243144c638e66 0xe1c1428c629967 0x325c4824285960e)) (q (w 0x542482c7390e16 0x11d264bc011001e 0xf4c5ad4cb79876 0xf1c1b04cb98b82) (w 0x334e3ac8cbb84ae 0x335652f83771465 0x33541c38373148d 0x217e430885e86e7))) (q (q (w 0x76a66ac3c706c5 0xc061fa83610602 0xd9266bc2f706c1 0x18243154cd995fe) (w 0x1e0a66ec45119b7 0x318462c4cdf95ce 0x1d9457d85c90156 0xf9c1b240ab86c6)) (q (w 0xa141c58c9e98b3 0x1b1c2288c8a850b 0x252418b8ad698c3 0xa161428b069917) (w 0x39602f806301c9 0x338610883df083d 0x1532671cc790eb1 0x241c46c4ce58aae))))) (q (q (q (q (w 0x339e39989f291b3 0x1db46604285850a 0xeb466682bc9983 0x28643d08ce98776) (w 0x28a41c385d51742 0xd92675c2850706 0xaf44178ced8292 0x20be16883e7064a)) (q (w 0xa141c18ceb145d 0xeec1d682bc99d7 0x33c63d08a2e99df 0x5cc398856d1855) (w 0x163429c853d0206 0x28bc48a8749111e 0x21cc39c812b1206 0x1db42e082d50ab2))) (q (q (w 0x28c44d082bd0cce 0xf941ee83e31456 0x108420e880d07ce 0xe1c2ea8ba11432) (w 0x33ac14283831452 0xe0c1c38a1919e2 0x33a456d4ceb850a 0xdec52f82211596)) (q (w 0x33a66758285145a 0x33c615782b70789 0x10bc2268aeb18ed 0x15042a88553152a) (w 0x223444e853d15fa 0x201c4058919120e 0x2654257811702fa 0x16342d185a10b36)))) (q (q (q (w 0x29fc5658ac90e92 0x251c56d89ed14fa 0xaf415f832b05aa 0x10741e383dd07c6) (w 0x2b2c2e08ce90842 0x28b41bd8a5f0442 0x26e40a1812b050a 0x29fc5ec8023028e)) (q (w 0x3314677455199d6 0x1d942908afa913b 0x20bc66683370156 0xf9c20e841f05a2) (w 0x2b2c13e855115ba 0x28b41bd8a5f0442 0x2f640a48147050a 0x297c6378ceb14fe))) (q (q (w 0x33ac1428a2d06f6 0xf8c66b841e8157 0x67c051817c8a43 0x5f60f088031016) (w 0x10bc5598671090d 0x22441438541046e 0x141c6384551904a 0x7240ca80bf01c6)) (q (w 0x1f74405817d038a 0x10bc243417d83c2 0x22442a885410c86 0x31c436782f4832b) (w 0x6740cf81b9014e 0x1d0465541b983c2 0x10f421d8bf48a0f 0x10bc24386711566)))))) (q (q (q (q (q (w 0x15464f68a7d1592 0x208c14386430c6d 0x15442a0888f122a 0x4e40dc834b0a0e) (w 0x200c41b88a902fa 0x18142778195120e 0x326c22d851504ae 0x3bc267809f06ce)) (q (w 0x4a44ca84af002e 0x16342d185a10b36 0x29fc564827d0e92 0xf1c18589ed14fa) (w 0x26e42e0880d15aa 0x251c16a82bf07ca 0x10741ee82bd0656 0x33a42108acb0a42))) (q (q (w 0x1b40b981030b3a 0xdec52f822102ee 0x2ac6758285145a 0x2aca0becceb15b6) (w 0x11e421a81958e62 0x2bf4447891510e2 0x16342d18995022e 0x1ec2868adb0e92)) (q (w 0x5f42a98b110cd2 0xaf419582d5128e 0x107440683dd15aa 0x2b2c2ea8ce90842) (w 0x297c11080ab0a42 0x33ac1428a2d06f6 0x5f462c8adc82fb 0xa14516837b14be)))) (q (q (q (w 0x297c63780ab19d6 0x33ac1428a2d06f6 0x5f61f283608157 0x2c540dcc37b14c1) (w 0x141e055872b0442 0x2ac3958285145d 0x1cac0dcc1b90aa3 0x233456046718156)) (q (w 0x15bc12d868b152e 0x694645425b8c86 0x1cfc39582850cf6 0x38418584210ade) (w 0x1c0430b41a587fe 0x230c43888d308f2 0x14fc4478895122a 0x155c21a8997022e))) (q (q (w 0x2ad456b8a97194a 0x96c0d2830b159e 0x1cfc321872d0e56 0x38414082830ade) (w 0x141c33880ab07fe 0x218440740e18aa2 0x1e643d381b8834b 0x285a055c0ab01c2)) (q (w 0x291a070ca2d06ee 0x386070838306da 0x2ae05582850942 0x6e64ab838b1459) (w 0x96e1c1838112dd 0x31d44ab41b98372 0x6e2140c2850156 0xa041c0828517fa))))) (q (q (q (q (w 0x1cac4f940ab8156 0x2ac4e2838313de 0x2fe443240ab850a 0x2b5a140c43f093a) (w 0x4ec52442838ef6 0x332c40642859376 0xcb421044a195d2 0xfcc3b245078766)) (q (w 0x1db456f43f3857a 0x26c409d8a3e8aa3 0x2a5c21a8ab48ce3 0xf416c82508cf7) (w 0x1e662798af684a3 0x9423eec0630f69 0x1aa437742518462 0x118e21684628ddf))) (q (q (w 0x117a375c6a90dd5 0x10ac222445f885a 0x112e215844a888b 0x1122223c42b088d) (w 0x8cc13b44498856 0x9ee119827a84ef 0x118213cc23304f1 0x1aa43764461885a)) (q (w 0x1afe35386be8ddb 0x932361c6a70d85 0x8c4129424d8462 0x956118825484a7) (w 0x2ef2127c231049d 0x10ac61748038d52 0x208e3958c42901f 0x3242412c2311719)))) (q (q (q (w 0x1a7c359482f8d52 0x1ac634f86b08d67 0x98a130c22b04c1 0x8b41a142638456) (w 0x10fe212843e8687 0x8fa22cc42708b1 0x1a8436b423f8452 0x1b5635086d48daf)) (q (w 0x2e12305c6a30c15 0x21c5dd4837829a 0x223e2aa8bfa90cb 0x33723cdc2130f35) (w 0x4bc2b148918c92 0x22561948bd68ac7 0x1b02454c42b1785 0x4cc5a846c18d4e))) (q (q (w 0x241e2aa8c56919b 0x2dd2404c20f1011 0x105444e4a7f8b7a 0x2ba63278c60913b) (w 0x1ee2575c6a11925 0x1efc00647b98c9e 0x1ede3db800c8f7f 0xc2006c7bd0019)) (q (w 0x1f3c02d40318f92 0x1ef63f180f880b7 0xab207cc7e701f1 0x20ac15647c99052) (w 0xb3641982cc855b 0xbd23e7c83505e9 0x20f41a142f59072 0xd0e41f83428fc7))))))) (q (q (q (q (q (q (w 0x12723f3c8790939 0x21fc24e482990f6 0x1276440849c9057 0x1382419c88309c1) (w 0x22942c244e1910a 0x16164538584906b 0x182a41cc8c90c15 0x23f4394460b918e)) (q (w 0x1d1648987448e53 0x1ef2403c919100d 0x24643e747bd9232 0x20ce48c88328f9f) (w 0x161241ac9191069 0x24543944585922a 0x1f7e47c87de8e53 0x138202dc8f900b5))) (q (q (w 0x218440244e19186 0x1f8643087e0900b 0x3e2018c8610061 0x218417a40f990c2) (w 0x1f2648787c885eb 0x238a3f3c90f0fcd 0x24443db483d9222 0xab648882ac8f6f)) (q (w 0x20a23f1c9110fc5 0x23fc40d48299222 0x20fe47f886a9037 0x1f52430c8ef11d9) (w 0x23bc43347d591de 0x36477800c90cf 0x22d23ffc8b70ffd 0x22dc3df486b916e)))) (q (q (q (w 0x20ae45b882a8f7f 0x20023ecc8550fb1 0x2154410480190aa 0x1fae42a87ea9043) (w 0x82409c8551025 0x10ac010485594ee 0x21e64e780208857 0x82211c4230041)) (q (w 0x12ac010442d885a 0x21ee50080208957 0x8243fca6f0041 0x293c010488194ce) (w 0x221654180209107 0x82452ca870041 0x28dc01048a794f6 0x22de5398020916b))) (q (q (w 0x82461c95f0041 0x287401048c794d6 0x238e49d80209193 0x12ba010c9850041) (w 0x54257401f803e 0x6e00d84ae802b 0x21e2257c9e710a9 0x27442114855844e)) (q (w 0x20e611788388847 0x21ea305c22f0c15 0x277443f48799382 0x21fe4ea888090f7) (w 0x2212440c9cd1105 0x27dc452488393e6 0x22964f588a6910b 0x22da453c9c91169))))) (q (q (q (q (w 0x254c46148b593c2 0x230e4ec88c6916f 0x238a463c9c51191 0x25e401048c9925e) (w 0x238e2aa8c1e8043 0x2272476c76f17a9 0x192461a489d8812 0x5240a1888091df)) (q (w 0x23f61d0899691f3 0x5400d801f171d 0x50c21548ff9596 0x50c5c7490f8292) (w 0x334c65949118292 0xb3c12a49138d8e 0x9bc33f8865053e 0x2466676869a922b))) (q (q (w 0x24be292868f091d 0x24ee1ba837f142d 0x257e50f84511449 0x261633c86d90e31) (w 0x20aa4e7c37f145d 0x28924f3c5bf0b76 0x1232500ca2b0d8e 0x50c0a4890f085a)) (q (w 0x28ac32c8a22943b 0x2adc32c8ad8946f 0x28f432c8a44949f 0x2a6432f8ab694cf) (w 0x26bc32f89aa94d7 0x19643328a8a94df 0x28f432f8a3894e7 0x2ad432c8ad694ef)))) (q (q (q (w 0x2a0e2ac854c94f7 0x2a1e32386591579 0x2bde50f865f1445 0x2bee55a865f152d) (w 0x1ef619f817b0f79 0xa7c1b183f11049 0x2bf613686790542 0x3040e287db0391)) (q (w 0x50c43c47db8392 0x50c4634b118292 0xc6449e4b518292 0x9b431c4b759526) (w 0x2e361f5841e970b 0x21f244eccef113a 0x108420e83230656 0x2eee1f1841e90fb))) (q (q (w 0x2ef643e8cef0646 0x6c244ec89d0839 0x11e2128c35504a2 0x2d0429f4bc38a12) (w 0xcac19182bc97ab 0x2ebe2d68bae97af 0x1d822d7c5af0bbd 0x1aca5ecc6c50b52)) (q (w 0x177a5fac82b11ca 0x163c2d68baf164a 0x2fe61f28364964b 0x307e333865d1565) (w 0x177a617c58f0a71 0x268a2d6c58f0b5a 0x26f261aca4b07da 0x30d661a83e507ce)))))) (q (q (q (q (q (w 0x22ea2d7c58f0b5d 0x310e2ef87c78f8e 0x315e264832b0171 0x32ca05cc4c90171) (w 0x16dc3ac44c98d8e 0x7c4404c6187ae 0x3b2637c0150036 0x1d92046c0a9011a)) (q (w 0x20434b4c758f12 0x182436386268103 0x31de1ea87568d2f 0x8a4117861313b5) (w 0x2340408b8e9923 0x324e21285388103 0xba617482eb0eb1 0x1a7c3f388e10d61))) (q (q (w 0x221a655c2c31937 0x1d92443c5110fce 0xf9c3b24cc587f2 0x18aa669c7931997) (w 0xb9c6594cd780ae 0xed44cb42e785d6 0x15466b4cdd876e 0x33a6304861099af)) (q (w 0x29c2675c7331501 0x29e45268a851672 0x28cc3cf8a449673 0x12ec30b4ced9492) (w 0x1a843a94cf3896e 0x1d0c5974cf58d4a 0x1ccc5664cf78796 0x1e143c48a5c99f3)))) (q (q (q (w 0x298c3cf8ad899f7 0x1e4c56f4cfd99f6 0x33f667e8ad714c2 0x335a67fc4bb0c21) (w 0xfe44dd4d018c12 0x10ae022842a9a07 0x21ea682c0450895 0x341e00a801f0036)) (q (w 0x3212684c8771215 0x602685c3b713e6 0xe3e0e181c9071e 0x10aa686c3c70ead) (w 0x296c637442b8462 0x343e25987c498df 0x1d82688c77d14c1 0x236c4844d138dbe))) (q (q (w 0x345e1f1841a9a2b 0x2fce2f18bf308f1 0x1d92040c2030101 0x1d0c3ab4d1995fe) (w 0x23fa1e5cb710796 0x1d8a68dc5a50b3e 0x34763c9832d07c2 0x347e28b851d11fd)) (q (w 0x34861d783fb0ec9 0xaf2691c25706cd 0x2b4a192c32d064a 0x1772196c6a90ec2) (w 0xb6c3614d259176 0x2e2c225848c9a4f 0x123c01c84869717 0x34ae3bf8ad69a53))))) (q (q (q (q (w 0x1b146594d2d94c2 0x234c5cf85389a5f 0x10942388a6491a7 0x9941b14b9f884e) (w 0x10f4087853a9a63 0x18dc31986389a67 0x13a422f46338e96 0x16d44cf4d3580ce)) (q (w 0x34e6460890a9a6f 0x34ee2aa8bab0e71 0x311a69ec7a50e7d 0x14543024c478ace) (w 0x284a6a0c5cb1a7f 0x156465a4d438e56 0x168c4bd8117196b 0x19643b687490b1a))) (q (q (w 0x20342108a0f05aa 0xf9c67782bd142a 0xdc44fd83e307ba 0x2704506873313f2) (w 0x35166a18a11140e 0x47c6a3c08510f1 0x27e26a4c17302ee 0x35361bf8d4b8e66)) (q (w 0x27f43d087311a89 0x35166a18a111a9a 0x5cc0bb811d1a8d 0x5e26a3c4411622) (w 0x35246a7c091024a 0xf841d98c7e9a93 0x35145094c7f8f2a 0x193431c8a089a8b)))) (q (q (q (w 0x1d8c50a4d518c86 0x14840958d511982 0x27e4507837113f6 0xedc19282f705fa) (w 0x107420f83ad19de 0x284c6a689fd0f42 0x2704506899f1a8a 0x1ed217bcd431422)) (q (w 0x74c1b081d709e2 0xdfc07e89fd07ca 0x21404b89f910f2 0x16740b981771a92) (w 0x51443c41d3828e 0x27e46a78d490282 0xbdc0e989fb06e2 0x74e2b68d431422))) (q (q (w 0x27e417bc7331425 0x350c508837f09e3 0x74e0e9822113fa 0xcda3dac58d1969) (w 0x1d241f1833785aa 0xef42d1841d101a 0x8843d08bbd17ba 0x10726a2ca0d1382)) (q (w 0x51c1f2852119de 0x22761f3889c9a93 0x108419bc3370e91 0x3304095852119de) (w 0x28545de8a0f0cca 0x353650689c1113a 0xeb467783251775 0x1db43da4d51901a))))))))) (q (q (q (q (q (q (q (q (w 0x35445078d4d0cca 0x267c44e8a15022e 0x1e846a2897b1a92 0x28441bf89fd0442) (w 0x283439989f90e56 0x74e0e98a031382 0x27e41b8872b1421 0x74e0e989fb0e66)) (q (w 0x284a3dac9210eb1 0x15a439c41d383a6 0x347636c8d1c9a8b 0x32fa3dcc4510f71) (w 0x1f2c1a84cbf80be 0x17c0ba4d49846a 0x2f442ef4d4d86ce 0x35562858c509aa7))) (q (q (w 0x355e39c8d390bc5 0x35665038659141d 0x22726adcd390e71 0x28346298d5d8f12) (w 0x82c69b4d5f9382 0x1e243b14d379abe 0x35865a08c069abf 0x25ec6238d639176)) (q (w 0x281469b8567042a 0x280c33287389acb 0x25ec45e8d471756 0x159c28789070bc6) (w 0x35a63cf8d509acf 0x35946b38d6b941e 0x27045068a131a6e 0x355a6b2c1d3140a)))) (q (q (q (w 0x320a6abc6650a12 0x35b60958d678b2a 0x5e40bb897b0206 0x355c50180971a8e) (w 0x34dc5de879f141e 0x8742b389c1141a 0x16d45f0899e9a6f 0x34dc5094d6f98a6)) (q (w 0x74c5028d651262 0x48404481789a6f 0x7940f6897b1262 0x7745888147133e) (w 0x283a6b8c3651acb 0x1dbc3bc8a151232 0x35c44e08d370ed6 0x354a69bc1d3140a))) (q (q (w 0x35c60958c530aaa 0x34dc6b9cd431421 0x1fc08e88789a6f 0x7940f6897b1262) (w 0x280c6ab8d6a80ff 0x310c2ca897b1a8e 0x5cc2ce810300fe 0x16dc4e08a0d02ee)) (q (w 0x25ea03fc76f0ace 0x31360ee8215189a 0x25ec05781210361 0x35946b8858d0b2a) (w 0x33bc626807f1622 0x28442b3876f1426 0x28544cf85b71a86 0xf741f383e5057a))))) (q (q (q (q (w 0x27045068d3707c6 0x223203fc1d3140a 0x2bbc5704c4d8f9a 0x27f41bf8d729a6f) (w 0xdc46b9407f80fe 0x1c3203fc07f13f6 0x331c6434d478a1e 0x1fc2784cc78772)) (q (w 0x13c60a2817680ff 0x16dc6abc6c70eb1 0xf8420e4d6587a6 0x16d45414d6b8a0e) (w 0x4ec5414d71933e 0x4ac0a28d709aeb 0x35de27b848a9ae3 0x14e42ed8643085e))) (q (q (w 0x16d45a088b910e6 0x35c44cf889b15de 0x5bc095814500ce 0x218c21f4d71810a) (w 0x315c0734d798f66 0x267c24580c501d6 0x7d40f284f71262 0x15242ef85db089a)) (q (w 0x196450340c592f6 0x27ec6b78a0498af 0x7945fc899e9adf 0x35ee43c811d12f6) (w 0x10643268325141d 0x2d846438a09030a 0xd84031827104ea 0x9c64e08a0d07ca)))) (q (q (q (w 0xcd4504864d141d 0x2d8603580eb04ea 0xaf45eb80ad01d9 0x18c063836107ba) (w 0x267c0f6893116c2 0x10c6bd80c504e2 0x176c22684f70916 0x2bbc45d85490bbe)) (q (w 0x14f4321888d1682 0x40c0b0816d196a 0x28442a989c1141a 0x136c22c40638ae2) (w 0x2c043db875910d2 0x310c02b88b90232 0x7b46088d530bbe 0xf941f3899f142a))) (q (q (w 0x26fc30f8365078e 0xf8c1b240c593fe 0x188439c40c784f2 0x22f45808bab0eb2) (w 0x7b42ef8b4b1172 0xf1c1f28a15133e 0x282406383611962 0x3bc04b8931018a)) (q (w 0x1194588887902de 0x28440318d7113f2 0x34a062c5530ae2 0x3b4245832309da) (w 0x2a421784f701ce 0x25ec49885390bb6 0x190c0f68b411172 0x267c44d8aef022e)))))) (q (q (q (q (q (w 0x15346418d5310e6 0x2440b7812b028e 0x154c0318d71018a 0x18e4fc85711422) (w 0x8542ef8d6312f5 0x28146b7806303ba 0x18e4fd89f90aa6 0x285450783e71231)) (q (w 0x27043b5876f0ef2 0x4ac32c8872818b 0x3143988365140e 0xef420e879f141e) (w 0x10743c48c53042a 0x2dc2063c3bd042a 0x1d5c26d86cf0e86 0x2bbc58085490eb2))) (q (q (w 0x1cc462b873881a7 0x35a450780d31202 0xaf450a8c53057e 0xf1c1f183dd07ce) (w 0x284c4bd8215018e 0x18c2c985950b1e 0xdc44fe89fb018a 0x284417b89f906fe)) (q (w 0x27fc4df8a0d0ae2 0x74c50289c11416 0x76a031c07f0aa6 0xee420c40c5819e) (w 0x18c6a18572818f 0x1d92031c1d300fe 0x13dc075407f8f1e 0x4ec64140c98192)))) (q (q (q (w 0x165408b8c82819f 0x3ae5778ce481cf 0x18520e9c1f7120d 0x18e2138c53f069e) (w 0x1ed2310c6370e76 0x1cee57086c7180a 0x9c65a08aed04e1 0x1ed60f785b50bc5)) (q (w 0x306243cc2711135 0x5ba48ccae11632 0x2daa498c1210112 0x4ac2a64b11860e) (w 0x2d8627786ea9633 0xbdc4fc83851ae5 0x32c2031c06312aa 0x19413c4b6b84e6))) (q (q (w 0x19be33786209757 0x1f0a164c2c91935 0x12742a6812d0262 0x113c53f883297af) (w 0x189a419caef0d9a 0x30462a58a7f966a 0x10743b382fd190d 0x314e609820507da)) (q (w 0x1c8262bcaef0a9d 0x65c0e24d438a4a 0x35be5ca853e9ac7 0x1c2a111c2231779) (w 0x10d429d4bbd8632 0x19143094d718aca 0x14943024d738c12 0x2f960478be49af7))))) (q (q (q (q (w 0x14fa6bec72b1501 0x1b143374d7f8222 0x16540fb85de9b03 0x360e2aa85b30eee) (w 0x354a6c2caef17f5 0x4ec6c3c5b503ca 0x109c3328bf69b13 0x14ac3014bf7884a)) (q (w 0x363633086149b17 0x1d826c7c24906a9 0x2c41c94d918db2 0x85c106818c8163) (w 0x1f54286807c831b 0x16643ce88ad14f2 0x125400580071502 0x11d2003c5d50936))) (q (q (w 0x8dc6c6400b9a12 0x1d2224ac429084a 0xcc45ee47d5877a 0x36361988b7c9a13) (w 0x324a6c9c20b02e5 0x29a44c185670b2a 0x29c26cac221042a 0x8840b94d9799b6)) (q (w 0x2540b74d998ade 0x8540b94d9b8412 0x15bc3d3873e9b3b 0x368643b84749b3f) (w 0x286a6d1c1dd038d 0x10946bf4da58e66 0x369e05589fe9aff 0x10626d4c0830541)))) (q (q (q (w 0x8843004dab87be 0xdc46d24dad8f42 0xa7a51aca351502 0xbfc20f4da5846a) (w 0x2c39c4daf8536 0x162a005c425084e 0x8845264db18b8a 0x36ce3b587710c0e)) (q (w 0x28d46dacd7d14f9 0x36de28b871e946b 0x19ac5388bc113fd 0x2a026dcca350ca6) (w 0x14942484dbb8e62 0x2a145f089a69b7b 0x36fe51a85b30b6a 0x22726e0c26d053d))) (q (q (w 0x29345428a810442 0x29d44e8877b0eda 0x2a026e1c76b146a 0x28d453a89d11aa2) (w 0x2140bb4dc58ed6 0x5246a640858292 0x1de46e18a689a9b 0x37166e28a791b87)) (q (w 0x34341b04dc78442 0x37261bf8a4c9a1b 0x365e12b826d1b2d 0x24045778dbf0a91) (w 0x157c32c87790e72 0x29b42138d7d14fa 0x1dbc59c4dcb9b76 0x2ce651a876b0efa))))))) (q (q (q (q (q (q (w 0x91c0a481430845 0x29341bf8a1b06ce 0x9b404d8bdb053e 0x197c3308a6513fe) (w 0x240459c87390c86 0x29c46df854915de 0x157c53c8a35084e 0x95c59d89a68847)) (q (w 0x336c54285b50256 0x23545fd85490a9e 0x157c51a842715de 0x36546e24a718c8e) (w 0x240439c877d149a 0x108c3238a71111a 0xd2439444238abe 0x372c2118db48693))) (q (q (w 0x2932211cdbb14da 0x1ce2538ca8507ce 0x1dbc5384d159a2a 0x1242538ca350efa) (w 0x29944ff85250136 0x196432f866114f2 0x108c5348dbb14da 0x29326cacd7d14fa)) (q (w 0x26c6d34db59b8e 0x36526d3c42314d2 0x15840054d958c86 0x5dc0368da714ca) (w 0xdfc52682211b8a 0x35f453e842314d2 0x3304542400b9b2a 0x1e846a8889d14f2)))) (q (q (q (w 0x27441bf8a4d0442 0x29f42118a6914ea 0x4ac6ca8a811afa 0x28d40058147134e) (w 0x1c10b86028017 0x45c2d484f71306 0x152423a8b9f0b1a 0x21dc649853f092a)) (q (w 0x242c5a08aed15de 0x109421389031202 0x299432f855302a6 0x108c534800b0ada) (w 0x36ec5368d7d14fa 0x269e1bf8db4800f 0x299432f80070e72 0x29a400585530ada))) (q (q (w 0x29b46be8a7d0846 0x33ac50d40079b76 0x29f2003c0070017 0x5d26a8cd7d0ab2) (w 0x365a6cac0390086 0x117a6cbca35084e 0x18f46d3c63909d6 0x36fe04d81769b6b)) (q (w 0x29941108dc58ada 0x1ce41bf8db9149a 0x36e66be8a7d1aa2 0x35126e3c2211b91) (w 0x45c00549a7934e 0x85c5a089830a7e 0x10c2a781791136 0x109c095890f0072))))) (q (q (q (q (w 0x1c51a842513a2 0x108c534856d1aa2 0x29f46e38172921f 0x108c534856d1afa) (w 0x27466758a1b121e 0x1c5c542875f06c9 0x17f453c8db30d1e 0x27fc6dc876b1b86)) (q (w 0x2d0413f8903092a 0x2744081853f1126 0x131c25f8ceb1436 0x243c6ca844b098a) (w 0x10942118a690ada 0x29f46a88007146a 0x108e6dd8a6d1afa 0x108c532865f134d))) (q (q (w 0x36ec5368d7d14fa 0x240a24acceb1436 0x33ac50d849504e2 0x197c6a88429084a) (w 0x29b46be8a7d14ca 0x24e224acdbb0846 0xa642858a790666 0x21dc6cb8b9f17ee)) (q (w 0x197c480890b11aa 0x1b143b144bf94ca 0x2ce454288d70c4e 0x370c3b78a7104e2) (w 0x27fc25f8d450ed6 0x10a421284270706 0x299432f880f1aa2 0xe45368d7d14fa)))) (q (q (q (w 0x1c6dd84230892 0x1e005849514d2 0x2572005c5c91a25 0x260a01cc007070a) (w 0x155c54b4423876a 0x34a4263844a8893 0xbf43764495890e 0x1d7e22a888e897f)) (q (w 0x1c62407c31d16c5 0x1d241d886dd0642 0x9a419082a0921f 0x260e021844a9273) (w 0x165460381e5181d 0x18fe36c863e934f 0x9824e8c773182d 0x27fe313862b05de))) (q (q (w 0x28d61be836b12b1 0x29961de879f0e91 0x29a608581190f85 0x5400d801f116d) (w 0x199455e4a6d92d6 0x2bfc3b14a718ca6 0x2ce61c882bc94f3 0x2d8e3be855f0bbd)) (q (w 0x2e7e01e80330531 0xd602080350531 0x2fde28581ed0bc5 0x5bc0b980970ae5) (w 0x33ae3398b4c982f 0xc2618484f30dd5 0xf9c3ca8cc70839 0x344e2688458998f)))))) (q (q (q (q (q (w 0x11444488b350a95 0x35462c68c829a53 0xa626bec6c713bd 0xf8c6984d9785a2) (w 0x8ac228862a9b67 0x10d430a422b845e 0x8be11782291b73 0x8ba6ddc73313e1)) (q (w 0x8be39c890315da 0x370e135814906cd 0x371e0a4814310a9 0xa8a6e4c26b06cd) (w 0x3fc0a74dcb80da 0x16a44234dcd84d6 0x211e3b187690ed6 0x18e26e7c5250e35))) (q (q (w 0x16d44cd427384e6 0x374e105841c9ba3 0x18a26eac2410535 0x1b646144ce399c6) (w 0x82c6d54dd78f26 0x2f9c1f08ca09b57 0x2f325f3cd6b0a0e 0x20c0b74ca187ce)) (q (w 0x16d46aa4d6b8292 0x1e6c4cd892d03da 0x2f040958dc7028e 0x118422f84ed09c6) (w 0x13b66b58465089a 0x15843298d150455 0x1e6e6d38b4c8457 0x1cfa496c6df1b6d)))) (q (q (q (w 0x11346754d558ade 0x36ec1c289c29b4f 0x376610a841c9b6f 0x854605cc0b101d) (w 0x376e4f1822717ba 0x884605cc0b0841 0x14f44bb859513ae 0x89c1cc834d1bb6)) (q (w 0x37766dd89c313c6 0x22744f4876d13e9 0x1dac4f182271ad2 0xdfc4e58371138e) (w 0x25da44ecdbb1386 0x88410a89d7180e 0x270c1bf89cb113a 0x15b45b34ddf9b76))) (q (q (w 0x15646ef89f096cf 0x8ba6f0cdb712a2 0xdfc4e5422f8cbe 0x36ec4e182211bc7) (w 0x276c11789d29bcb 0x1e746f2873116ce 0x14f408b89769bcb 0x36ec4e1858d0b46)) (q (w 0x37a61cc83509bcf 0x37ae4f8873113b5 0xd4464883991751 0x243448187cb15da) (w 0x37ac30686590e72 0x25446f289e9045a 0x1564114811713e2 0x378a5d4cdbb1386))))) (q (q (q (q (w 0x270c5d48c918f42 0x379c6f08db71b76 0x376a5d4c9f10ab2 0x26fc4e389cb077a) (w 0x270c1c1837106fe 0xb8435f4ddb9b76 0x15b44244de5899a 0x25dc6488dda9093)) (q (w 0x36ec4e189f11752 0x276a5d4cdb712a2 0x13b4648c9df19d6 0x8ae2ac822b045e) (w 0x4ac0a38dd11505 0x8ac4e9809b02de 0x5bc04d8572845f 0xdc44e344ed82e6))) (q (q (w 0x27b46dd89c3045e 0xe0c4df422f93ae 0x27b46dd89c3045e 0x37846db895115de) (w 0x2ea44eb8c0712ee 0x36ec4e189ed0ab2 0x270c10a8de2845f 0xdfc4e14dd19b76)) (q (w 0x21946be4de39b76 0xf1c20785730eb2 0x27d41b081770b66 0x26fc3c4826b0106) (w 0x35a44f483831bb6 0x271c0a48de31396 0x48408e837110aa 0x301c4bb8dd1045e)))) (q (q (q (w 0x25446f08ba913ae 0x278c1138b011b6e 0x15646dd89c313e2 0x219c427422f93da) (w 0x199432c83a7087e 0x1e7c4eb89e9180e 0xd4425b8ddd0f42 0x14116853d0a7e)) (q (w 0x27c415582a70452 0x271c1c189bf1396 0x270c1c2895106e2 0x92c6e340059b76) (w 0x276c04d8bc11b82 0x193432c89d313be 0x1e7c4eb89e90456 0x25dc6ed82150f42))) (q (q (w 0x25440028103022e 0x190c4e589bf138e 0xdfc1c18371070a 0x36ec4e189f10e72) (w 0x377c4a840058ab2 0x146dd89c3070a 0x27c411788411202 0x106a002c9ed0ab2)) (q (w 0xd441f383310732 0x1de408b89f513d2 0x8544eb89770ede 0x271c4e589510442) (w 0xdfc1c2889d137e 0x8b43b5838306e2 0x8ae6dd89c30452 0x275c4cd85b5188d)))))))) (q (q (q (q (q (q (q (w 0x302c0ee82210416 0x278c1138ddb12ee 0xdc44e38383137e 0x36ec4e1838512a2) (w 0x19642268c90844f 0x27d44f4888f0c9a 0x1e843c4879f13ae 0xe6408b8350845f)) (q (w 0x8bc6ed822712ee 0x272c4df89c712a2 0xdfc1c18371070a 0x22ec481822b0e72) (w 0x22345a087cb15de 0x27b42ac8005112e 0x270c4f88229045a 0x164f8872b1b76))) (q (q (w 0x31aa113c6e119dd 0x26c0b84229863e 0x8ae272860682e3 0x18ca116c7410e51) (w 0x1232117c6750db2 0x23c0bc42a7889a 0xe9e2c687488557 0x1c6439084e70ddd)) (q (w 0x18ce0368be289cb 0x19d635c851f0e41 0x2572427c3c70ec9 0x10a43054007800e) (w 0x20e621488388c17 0x1a262c4c51305 0x1e1459b48559afe 0x25463238cda913b)))) (q (q (q (w 0x34024aec6471965 0x19e449c49778c8e 0x1ef608387bc9273 0x359234bc6450d2d) (w 0x155c47749838eea 0x2456007891491df 0x2f9a4cdc69f17e9 0xc746d749bf8f26)) (q (w 0x88e3d082229387 0x331a4e3c55715d1 0x1dcc39d49cb842a 0x20ce2de88328e77) (w 0x243a4e9c5b317a5 0xe1c031490f8cf2 0x24560438914870f 0x320a4ebc4b51a1d))) (q (q (w 0x16cc39d49db8ab2 0x13ee27d88328e77 0x2e2a419c77713a5 0x2aaa4efc48d0086) (w 0x251a4f1c6550cc2 0x12724f4ca110132 0x300a4f6c58f0b26 0xd2429f49f18c12)) (q (w 0x189c5ec85488693 0x27d646b889b08a2 0x2ba63a48de50361 0x2ea637285c90ec1) (w 0x155c21a8bff0a71 0x2f8e0028d7897b3 0x362a5f3c7870ec1 0x168c4c04bf58f22))))) (q (q (q (q (w 0x300e293860697ff 0x306429f8a6913d9 0x14942bc4c0b800a 0x189a635c6010c06) (w 0x331e3048c9188a2 0x2ada2a8c55115ad 0x341a66dca9b0ede 0x1543164d01955e)) (q (w 0x182c22986c70a9e 0x13ec24e882b0f86 0x341e00288d515de 0x2b7c687cbe11375) (w 0x35e64b88d659492 0x35f6041826b053d 0x2852261c4c30d7d 0x34e42f24d7f8cc2))) (q (q (w 0x3c09445e58e72 0x22c42e14017802e 0x11442a74d399052 0x1b1c3b687069b17) (w 0x1ecc3f4811a9b5f 0x16cc4de47e9800a 0x197c5494db78b6a 0x18ea539ca731562)) (q (w 0x1b9c3b44dbb8dce 0x5140a088c29b8f 0x376e3bc8ad69ba3 0x377649581f512e9) (w 0x37740f281ed1251 0x5400f88c89bbb 0x1802464c9430036 0x1724301422b8456)))) (q (q (q (w 0x9b46584ddf8a2a 0x1c2c161899a9bc3 0xfec0654de38e0a 0xc1416e8b388197) (w 0x75c0ea81a90356 0x75648b87588353 0x184c25c86af16e1 0x1d4a48bc0050c2a)) (q (w 0x116259cc7410b72 0x36fc0314de590da 0x33126f3c56d0156 0x12d42ef4deb8f0e) (w 0x146384ded8bc6 0x29600280a498e3 0x1eca575c00515d5 0x1400647b3800a))) (q (q (w 0x1ede00287b6801b 0x1eea3e1c0050f85 0x143df47bb800a 0x2ee60028bb88f7f) (w 0x20c23edc0050fb5 0x144164831800a 0x1f2600287c8905b 0xf2a156c0050559)) (q (w 0x145b843cb800a 0x34e00280d296e3 0x29a25ebc00517ad 0x13dc3904005800a) (w 0x144457086d494d3 0x2dc444488e90626 0x37b437e84d51052 0xbac00386a10bc6)))))) (q (q (q (q (q (w 0x20c44f685e09bdf 0x1ddc18a86fd0d9a 0x2e3a6f8c2eb0d42 0x9ac1504df3823a) (w 0x18845604df58106 0xacc12a4df78e56 0x101c2aa8dee9bf3 0x210c57788c110b2)) (q (w 0x1d640f78841108a 0x16dc3ab8743175e 0x2502420c3d30eee 0x24d2422c967012a) (w 0x21141368a35012a 0xdf41b583191306 0x22e251ac37b00c6 0x13fc26d85e31b0a))) (q (q (w 0x36162db87590daa 0x1b446f7c9ed1885 0xa6c51a831b1b0a 0xdf400381ef0546) (w 0x20c4185837b00c6 0xbac15688e91076 0x1d5c3a187590d42 0x23a61e987770b6e)) (q (w 0x37bc36686d11579 0x1554474868d0cfa 0x1a8417582c11062 0x8d400387430eb2) (w 0xdec031884106a2 0x1d5c61f81ef06fa 0x23a61e987770b6e 0x15c454b8467111d)))) (q (q (q (w 0x1cac2a9853f12e2 0x2bbc1be8553169e 0x101c42c8b4110ae 0x1cac56b4a358eee) (w 0x27b421d85409b0b 0x2ad411d883116e2 0x1b4c6c287970e5a 0x28d439f8df70da2)) (q (w 0x2ebc3ac86a10d8a 0x1d5c1be80070e86 0x1ddc20388591682 0x1e5c5ad8df68f2f) (w 0x1e5e3bb87590d8a 0x28d65ad85091519 0x2af4558823b15d5 0x23045a78ded146a))) (q (q (w 0x28d63bb840710ba 0x15945498b5b1519 0x19f43438691146a 0x1d6447487970d1a) (w 0xd440038743175e 0xdf41bd80631082 0x16dc3ab8c3f03de 0x2dc23cbc3d30eee)) (q (w 0x8ec2f0870d0976 0x19cc54a8ab30a12 0x1b3c3668abf0cfe 0xefc32186a116b6) (w 0x101c42e88c110b6 0x12ec2f048e98eee 0x2dc421985010c22 0x2acc36886d30476))))) (q (q (q (q (w 0x1a3c3428abf152a 0x23044748ad50cf2 0x101c42c885d15da 0x10ce32186a10eee) (w 0x16dc3bb855517ed 0x28d669b88b891d3 0x23a655f8a9511d2 0x2b5418d86790d1e)) (q (w 0xbac35082ad1076 0x16dc3ab87430eb2 0xa625adc3d30eee 0x251c55f809504da) (w 0xb045ad83191306 0x2ebc3ac84330616 0x8d400387430e46 0xdec031884106a2))) (q (q (w 0x1e5c523837d12de 0x30fc3ab836b06fe 0xf4c3bb81ef0b6e 0x9b447489468867) (w 0xa8c14d80950136 0x291c4b785b70616 0x12f41638b7091d3 0x2a5428585e101c6)) (q (w 0x2e3a071c06d0136 0x894163c11d0242 0x1532112c17502ee 0x1754112812b0aaa) (w 0x4d401787ba844b 0x153429f8c3300ae 0x8942a98ded17f6 0x6cc36886d301c6)))) (q (q (q (w 0x35f400386a10b6e 0xbe06a823512de 0x3704047891106cd 0xccc15140d584da) (w 0xbc56a8947012a 0x230406a8abf0d8e 0x21745778b410fbe 0x101c42b885910b6)) (q (w 0x25bc523843311d2 0x21041a882350f2e 0xdac1be837b00c6 0x30fc0f783ff06fe) (w 0x1d5c3a18baf0eb2 0xbe1e987770b6e 0x7140e380510f85 0x38e0898193020e))) (q (q (w 0x6040e28051038d 0x42c083c00500a3 0x135424e880101c6 0x1a842ef85e31bda) (w 0x21744608857100e 0x44e1bd806281c7 0x8963df881f04c1 0x892219c0f119ae)) (q (w 0x7140e480f300a6 0x712112c6230866 0x41a079c0f101e6 0x37b426a849d1002) (w 0x2bbc0d288b90bc6 0x42c08b86a11146 0x1b543dd88ea820f 0x2b845fd84db08a6))))))) (q (q (q (q (q (q (w 0x41c08c810b05d6 0x10ce2db8759000e 0x37b4443831316e1 0x30c0e344bd8bc6) (w 0x20b40d281810626 0x1eec46287d70ffa 0x153426d8057097a 0xbac350843317f6)) (q (w 0x41c08c810b022e 0x2ebc3ab8743000e 0x1ddc2db81ef0eb2 0x1443df410787a6) (w 0x23145dc81a50ffe 0x4640838df1062a 0x1a840f781170216 0x1c3ab8743175e))) (q (q (w 0x16dc1e9875905d6 0x4e42a640518eee 0x38c0288406820f 0x1d640f7837d000e) (w 0x16dc3ab8743175e 0x155401783d30eee 0x9b43398638805f 0x1a4404d82a280a3)) (q (w 0xdac3958a4881c7 0x10ce12b829885d7 0x16bc21a8cab0c21 0x2ac455e85af8c12) (w 0x178c6f684f90a12 0x246c57685b70aca 0x1c20389211182 0x19f4346864306fa)))) (q (q (q (w 0x248c42f81130d0e 0x1ddc0f783d3005e 0x178429b83508c47 0x18541568701067a) (w 0x98411a88190c26 0x32cc12b80590532 0xc3418a86c7012a 0x2a4c5ba86090d2e)) (q (w 0x188c5478a8d1516 0x246c57687cb0b6e 0x2484460891d11b2 0xdec1b584070616) (w 0x1a1c33e868d0c86 0x248c42f81130d22 0x1ddc0f783d3005e 0x25b422886968c47))) (q (q (w 0x188c4b3896512c2 0x1a3433e86870d22 0x44c1be891d11b2 0xcf41a84623805e) (w 0x19ce1be8bfc867b 0x1e5e3bb85550bbd 0x112c40184c70e35 0x1ebc1368265008a)) (q (w 0xa84248848f0e56 0x1cb404d80e30e7e 0x84c5c340e38ae2 0x50c28589971292) (w 0x1cac4418a970b2a 0x1d2c2ea84f701c6 0xc2c150826b07fe 0x2a2c3048ce28faf))))) (q (q (q (q (w 0x142437e8703151a 0x13e432485ae8dfb 0x1cac54b8ac1156a 0x9b43eb824b0dfa) (w 0x2bb415182a104ae 0x246c1be8797000e 0x178c27b80e31bda 0x19cc2db89211182)) (q (w 0xc2c08982eb0c46 0xbc491885f080e 0x17543bb81ef07a6 0x25222d7c3ff0e96) (w 0x1cac37eca970a16 0x13dc07185af012a 0x16dc49088c10bc6 0x44c17586230ce6))) (q (q (w 0x248c42f84070616 0x1ddc0f783d3005e 0x15541ff874b0baa 0xbae2b28a9481c7) (w 0x14fc2d7c0050939 0x223c3af84570c47 0x118c245842f164a 0x19ce55f8ac9000e)) (q (w 0x122c022861b0895 0x127c627896f0136 0xa8c150826d0ce6 0x186e4b78df50136) (w 0x18aa339c73104a9 0x1924304861508ce 0x247446c891b15da 0x91412586728e07)))) (q (q (q (w 0x2afc56d87031566 0xa8411a825704da 0x2fdc4a380950546 0x37b427b861b152a) (w 0x16dc1a285550bc6 0x24745f5891b1682 0x101c18589211182 0x25bc1b58a470226)) (q (w 0x217c1be837f01c6 0x7bc1e9802f1246 0x142456a461b8eee 0x19ce3448685152a) (w 0x20ec112833d0559 0x10e4233831b0c4e 0xb9c30986150586 0x19e455f86090e06))) (q (q (w 0x16dc284850b15aa 0x2bb449187cb034a 0x2b2448e88d91236 0x8963398ab30c86) (w 0x2afc56a87011ae5 0x89454a867f0d1e 0x19cc559891b15da 0x2b5412b84c8844b)) (q (w 0x26c3478abf0532 0x1ac219ec6430cfe 0x119c41d8611107a 0x95c173862b0636) (w 0x25455f82990c12 0x140456a89470cf2 0xcf454a85090a16 0x2acc11282350582)))))) (q (q (q (w 0x236448d8aed0ce6 0x896321830b123a 0x182411a85350c29 0x19fc5598abf067a) (w 0x178c2f082eb0d12 0x25bc30d8643044a 0xdec089800701c6 0xc2c1bf836b06fa)) (q (w 0x2bb446c88c1080e 0x246c48e892110be 0x1ddc1e9802f1246 0x338a017c1ef0b6e) (w 0x38e30486c70c8a 0x1c2a112c50903a9 0x9c446b42c18a12 0xb9e3048cc7086a))) (q (w 0xbae2d5858f1885 0x24445c7808302ed 0x6c461431b97ca 0x10e6550801f002a) (w 0x132635c851d0e2d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(3,548888),(5,1153061708514468047),(6,1805979735667294212),(10,1053962173398220933),(11,98966516703367),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(23,4685909879624235917343),(24,130868728892618215167950853),(26,792726454291046533),(28,8120721461),(40,1071983720276615337),(45,128450951049373550557331463),(49,1376296),(63,1148554809076883646),(64,5030552625516973389041000359534712),(66,7969898763983680381063),(69,8560081976655388745861),(70,62871559003799854209179781),(82,3166850113202627131669033295454382120826470417),(85,1843241),(88,4462669916623847844076646281920645),(92,887303695062114436),(98,4503205020737253030085446568378502),(99,7121298993149721706653),(100,53199193144132843315724369),(101,77077212287142677800280218),(103,3468402265405316653076),(105,4605278129172223807062872598278588722674384940),(106,614088385706306278547459874936),(112,136351657132073),(113,316951037621258201802096492582),(114,6494006103054195196039),(115,3579091737046694469654),(117,227055459966998),(121,86441664369572614550757395),(124,15975105562108967944211),(131,1540282755513049095),(137,11274821685),(147,846776247090651269),(184,65289410611503914898604180),(190,869295344537821334),(198,8302016706409154158738),(202,139104864895076),(210,3547423),(212,318541185977412686956187226029941211709588),(220,136351522684969),(233,4722803376018327773213),(234,2596462900193605457090606491222064),(273,76473192180267822683013265),(274,21270224078386015904499766872292966448),(275,631425893486041697988612956322),(276,62870599741582824055120008),(277,9445746396616225054880),(278,1878070870179274802),(279,140204444623079),(287,10773132750418941878276),(294,810742502202318980),(295,1026919682631073957),(296,564567155771003225575670390932),(297,1026919682362613892),(298,1026919682631049348),(301,136349642825769),(304,10846928735012546469894),(305,10847144907794660253702),(312,126034354072509867390173237),(313,1071984270166646959),(315,819750800968704134),(316,1035923583082487942),(317,1035927981531652230),(319,3481957),(320,2150183033198643116711202311913476),(321,1135039056150732865),(322,138550680207383),(339,8560262138234817019975),(341,7969754636150751002757),(342,1769972931565568044),(345,1144019871287582878),(352,911162558709727164257830248496),(355,9150292209824074612856),(356,33853944744784538091667493),(358,129359047465727611898200076),(371,33249297426095926753697845),(372,14093889002891697856559),(373,4722803382067185057812),(378,130870278536229392593764366),(379,12148080680),(384,8191178623676855869590),(388,131957436235919),(397,5030572427117177516946135622762616),(402,8892384591956164354210),(406,140753260757118),(411,5192923328738372621993826374189200),(414,487325560224952354817216188726437334679653),(417,14905230450026009223186),(420,1032544755960121347877407989797),(436,42540468506035234244706733728592011414),(441,136352328237097),(451,11275280449),(455,47525620721578901624694724067850338318),(457,544759509646406076895413289100),(467,1153060608666992733),(471,8633927506343123763357),(472,9335106447525364908189),(479,3481969),(485,4259616578594857141790073091914923799635935276),(495,8633945526239057166495),(496,9408893426020367302818),(500,7969862721992052097160),(505,633902377769191254640641196191),(510,86871620378757),(529,869298644078583836),(533,108312969494662),(534,896305396087570564),(537,792726454156722215),(540,1008926177124515936),(543,11953940561512800755716),(544,7969898751339095335045),(546,125358017413317),(547,112163609419908),(548,16913072217),(549,125358017388676),(556,12027736546106405347334),(559,113263121064070),(560,126457260597382),(561,126457663250566),(586,71637415128356456089854150),(590,15053020595190753755202),(592,633898146528692003997742284960),(597,986377388634980484),(599,129202415255684),(606,17677103208383849787221779917033385037924235356542763618648096),(607,1144046262788145329),(609,1080994217999343788),(610,125359158239381),(612,77380587593335931865243849),(624,129661352860747545828704270),(626,633902075796053850299794063534),(630,74961665718648338935627924),(632,7969714103204348756103),(637,15237582624165078884425),(643,9445818439364506919072),(656,9445602261084432236694),(662,39881383643391652943156546327947608200),(680,1144052859924390009),(689,12618144960199757389849),(706,15385134048311526514714),(718,972865490711134341),(723,139654889455711),(726,106390195064580722116984864),(727,262470492037476332792856092678),(754,316949223900460359985593450528),(764,1080963976731164695),(773,222108194734179),(784,1121527164670107745),(785,56494339979132717992911096252432031750),(792,12281241623),(793,972861642218053641),(799,9408924972660920205478),(823,1121527164602982497),(824,1035927980457377815),(826,77380587593332632860598448),(829,138553767559237),(843,13208440776058035019846),(845,633902378027301561432032952454),(856,1639371844329504812),(857,1639370194458083372),(863,1080994217999302828),(864,76171182140357687318487176),(865,1135037413527748780),(874,13503521126143398363182),(875,13503584177088541343790),(885,1080995317645164718),(886,1144046262788145326),(887,1144045712428351662),(894,1135017066924613713),(916,229256362475570),(925,4685981958111477964862),(930,1819523526945357882),(943,1540300898462081103),(961,14093889002893577035807),(972,131401304367238),(973,70126220834231088076603526),(985,1751936540138848260),(986,106390194929467784755159071),(987,1769950938648330244),(988,2596462900193347130604433499627528),(989,1787965337157812228),(990,15237249312708716838931),(991,1823994134176776196),(992,3318039),(993,1842008532686258180),(994,229254349127748),(995,194069977038868),(996,1751958533056086060),(997,3547445),(998,227055460089878),(999,124825649438156246720233486),(1002,9445872506202152771741),(1004,3350799),(1005,3189150858733424164177580376726053472253952017),(1006,113260906021007),(1008,3547409),(1009,14499402080404399087634),(1010,9445602264932722991264),(1011,14352044320389790793794),(1012,163423802254450952530827460612),(1013,3350805),(1015,3252503),(1017,124524082223690521447628832),(1018,3350807),(1019,103668635803040358059900936),(1020,3547417),(1021,3186971),(1024,3350811),(1025,1144045712428294318),(1026,3547421),(1027,3383583),(1028,77379886400860856299806865),(1030,633898146528692006746655572128),(1031,8633945523490613698722),(1033,3350817),(1037,3252519),(1038,3285287),(1040,3350823),(1041,16710443045),(1042,1053947328648847525),(1043,3547433),(1044,14499618272979467206722),(1045,14942340130748496445506),(1046,1783483730447679532),(1047,1144046262788087982),(1048,1842030525603495980),(1049,38386973837475527985987606),(1050,15237560095721850101786),(1051,869295344739147911),(1052,224307217989731),(1055,3252551),(1057,3416373),(1058,8486263457566811160592),(1059,77077802506362152268005398),(1060,8301940149613870915732),(1061,3547447),(1063,140754602934335),(1066,186922882850869),(1071,3547457),(1072,3285359),(1074,1040442026653720711),(1075,3285317),(1077,3318111),(1081,576527279736995862),(1082,3481929),(1083,3514697),(1084,103669226409639227658108981),(1085,1026900988382969956),(1086,633896029395852146353091379345),(1087,900800198816596040),(1088,864771401797632064),(1089,138548264091780),(1090,1143994578694602878),(1095,188025011970118),(1096,1612345298226061350),(1098,77380144857947019029061768),(1100,250092300385911634847986851862),(1102,1148557009375518910),(1104,9187383865151929393300),(1106,1080944183911415920),(1107,819735405523927094),(1108,633896030576569881606447734944),(1114,1035908187637710950),(1115,684627416702812184),(1120,3514721),(1121,1008886589873487968),(1123,810728206269186100),(1124,981897982155816976),(1126,864760401982857239),(1127,3449189),(1128,855787295844065437),(1129,196269000294468),(1130,3383655),(1132,3449191),(1133,3481959),(1137,572010483688054813),(1142,4686017983608820858902),(1143,463926291855605782),(1147,99136086627472196929921094),(1148,7084373967159050666048),(1149,227057339220018),(1150,1134992872366907445),(1151,1117012568181407864),(1154,316949224232560306704590962736),(1155,4722803376017522294813),(1159,42540427911505465998566319173846450333),(1160,9150409303414520447096),(1161,520010943320057725327702356813301322391646),(1162,8523422693281852891271),(1163,3969686470582679748221268326546125840978395172),(1164,31133566534280437654290505),(1174,77380661380308926490812592),(1175,72846082639502610793832584),(1176,5903665252851260727429),(1180,1085494515534733448),(1181,100067638714433),(1192,13208413748962578186278),(1198,13208413752811003355174),(1199,1035937877538168884),(1211,13208413748962577801223),(1217,115457101755155197662339103),(1218,77380661380311127124476073),(1229,32946918338680239438708780),(1235,38689205319405180285083677),(1236,711649014467035166),(1247,77077913385024565716205728),(1249,77379812613877415105822880),(1251,4685981958109867065366),(1253,631420150497895524518841262233),(1255,138550545686593),(1256,871548175221081539510446325777),(1257,38690312137560403552239638),(1259,229254080634957),(1261,544987238132531220),(1263,70126110225834137407889544),(1265,1035953266741813289),(1267,14942340133497141215263),(1268,9150490359409638965264),(1270,15053020599040051101762),(1272,107598235332395619655786537),(1274,1030043493346199633567796625481),(1279,7261830578286269596025549368918022),(1280,8855473082259450224692),(1294,4706053878899433496267874852995204),(1306,1589827299820945481),(1307,8855464075059792781364),(1319,9372026978707803414633),(1330,9335137998564367016093),(1331,8855464076159304409142),(1332,9445818463007429492817),(1333,9371972920119112179817),(1334,981897982155882520),(1335,8412616104406569263134),(1336,1080990362527146057),(1337,1080989268317249641),(1339,8412616117600708796470),(1340,77380661366799225509478562),(1341,1135039062794510441),(1343,12654961887705280823366),(1345,188024609292310),(1347,1080990362527146085),(1392,1540287703919870025),(1393,1540287703919820879),(1394,8855473083358559150134),(1395,210562785673238),(1396,5192923328738667914020240177209492),(1397,314470321470415540720478142508),(1398,3416421),(1399,3383639),(1400,2810185),(1401,7564052382712138514580),(1402,58337681405923517195878537),(1403,8412616116501197168692),(1404,115457101795693092269465662),(1405,1135032463845695593),(1406,77077913385045456571408520),(1407,9408893424920318804130),(1408,3383679),(1409,188026622509126),(1410,1067452075250319412),(1411,1482872),(1412,141303955062848),(1413,1134995623226376222),(1414,8302007698110253547656),(1415,13208364209916567396422),(1416,16040517807),(1417,977347096280104984),(1418,2039860),(1419,12080578612),(1420,188026622558296),(1421,9150310206077084893214),(1422,141304358969408),(1423,869283249036984350),(1424,65287639638491247896166430),(1425,2892119),(1426,38690312137562053356797984),(1427,188572150300692),(1428,423386748182626324),(1429,544987236656513044),(1430,106389936675054051356319776),(1431,115457101795697489711996990),(1432,911162559004888583535002779696),(1433,141295700869184),(1434,2941271),(1435,1153061708514517182),(1436,1720445434923434075),(1437,1148518521434792086),(1438,1153058408301666473),(1439,140200014766230),(1440,3416405),(1441,2892117),(1442,29319919527915765629190164),(1443,8597047484457519939624),(1444,103668968123693699798007840),(1445,38689205319407381657468960),(1446,1044962120432017577),(1447,21269615559049534883946869228933873696),(1448,6752319063033396625460),(1449,27807802878564067291856908),(1450,103064505213886385210654752),(1451,8006751703237483102272),(1452,8006598580850152505374),(1454,7121168378863580069916),(1455,118476722705714804257079302),(1456,1080995317645303982),(1457,106389936675054052161626144),(1458,9445818439364976648352),(1459,77380144799410671112683673),(1460,8006589573650897764380),(1461,1148544911525994671),(1462,13134635780416750518308),(1463,9445872508951536042172),(1464,262470492037476332793191841836),(1465,16979525684),(1467,9445818439365111021737),(1468,846776247359185044),(1469,633902378470253129724186722479),(1470,9445881489758954447001),(1471,5940540724395374968860),(1472,12147982364),(1473,855784545856962695),(1474,1071984270166646953),(1476,9408852893621573304462),(1477,70126110225834137407783044),(1478,9445881489758954578080),(1479,1116972980930379896),(1480,9445872508949925167261),(1481,2793781),(1482,12581165904211053658180),(1483,31435797993684394429415444),(1484,103065648925529754084966432),(1485,855784546259771542),(1486,140754602614959),(1487,792726454290980997),(1488,6641553030194527731764),(1489,725165861937872960),(1490,725165861937872926),(1491,127554691555464),(1492,1153061707843379407),(1493,1035923583082487959),(1494,3088725),(1495,14093889002891899527230),(1496,7121159368915345899656),(1497,905316444773875824),(1498,77380587593335931865440432),(1499,9150665995397530320961),(1500,1819512527466643500),(1501,9445602261084499468448),(1502,911162558709727164256689332241),(1503,42374010718411283269738077724578283656),(1504,127005875314838),(1505,812122821762973238486863740936),(1506,42374010718423070628583765729854226568),(1507,42374010715938123606365895461245681800),(1508,8892375573760652378248),(1509,8560158544446727987336),(1510,9445818439365110866080),(1511,77380587593332631719485609),(1512,194070111256598),(1513,38689205319405182097031190),(1514,229254080528404),(1515,56826646987983072107273790602774519812),(1516,3837377681476855341064),(1517,8892235973167320187016),(1518,9445872482559699689625),(1519,869298093920936096),(1520,140200014766233),(1521,247610980104290664207699984388),(1522,7969754636151019479173),(1523,1148557009174143198),(1524,72845455238512379174199438),(1525,3449175),(1526,3137879),(1527,210562785673286),(1528,3449161),(1529,21269757543346214365297005674463756296),(1530,77077913344508114605703313),(1531,871548476862227118710610714641),(1532,106115154305174),(1533,1540300898059354182),(1535,9335065932722111774748),(1536,103064763441275221303672900),(1537,77379554481080115246923921),(1538,3514711),(1539,1531277205525930013),(1540,107598124629397786098835497),(1541,462801633332184017381191570540257448730630),(1542,1026930679088717888),(1543,103065648925530853865095200),(1544,272378244514564324466952290326),(1545,77379886400854259230040221),(1546,104465886863513),(1547,74961665678112093797253265),(1548,1531279404817907785),(1549,98966515687445),(1550,9445602264933595340957),(1551,1117018059497611305),(1552,1153027620096827559),(1553,42540184515162581868990440970974199952),(1554,1531277205525733396),(1555,9445818464107210014801),(1556,5192920853161189796119410466226348),(1557,1026930678283411508),(1558,1026930678417629238),(1559,1531277205727543364),(1560,70730683680981960566825122),(1561,14610298737421724516418),(1562,869299739899117598),(1563,141304358969456),(1564,141303955308656),(1565,180875568906260),(1566,66497856775238581375606917),(1567,14093889002891697963059),(1568,1531277205526126660),(1569,38689205319407381657157652),(1570,7121289989798958989471),(1571,106390195037559124553629725),(1572,1153061708312879287),(1573,896286151345405972),(1574,187473041489942),(1576,316941969976567251741429727254),(1577,633902377769191265085330546845),(1578,8523260544995784310824),(1579,227055057289238),(1580,140200686051478),(1581,138550679445557),(1582,1153058409375408281),(1583,75263048623324056102576276),(1584,115457138711697588155244575),(1585,12886384704),(1586,16710443033),(1587,7748766872050519959116362566647870),(1588,1540279455770157077),(1589,633900262407274883261901570200),(1590,115457138711704186299146334),(1591,981897982156210240),(1592,2150128559605231334346751075393563),(1593,16643981364),(1594,1148557008100139198),(1595,115457138711704185023717407),(1596,3137895),(1597,633897844481704544924962390160),(1598,1531279404549349396),(1599,5172593872878760172897590335242388),(1600,1144050652847792159),(1601,423388948413464596),(1602,869298644079460514),(1603,8633945525139679756445),(1604,102767107283366575902031892),(1605,1135039057156775977),(1606,2941269),(1607,13356163207),(1608,13208364209916567371849),(1609,186923151458371),(1610,103669226351078687398985736),(1611,100066162565253),(1612,7969745628951496278151),(1613,33853944744784538091667500),(1614,463921344053166100),(1615,12147949592),(1616,77380661380287484403196064),(1617,10200973336),(1618,633896029395829624506663829661),(1619,633898146528692003996467200157),(1620,77380587521266241387438240),(1622,1121525515468800072),(1623,12544812889798481444884),(1624,140200686051494),(1625,13208364209916567396390),(1626,576527279736979476),(1627,31435318265738591692029960),(1628,314470925933212749247080038431),(1629,100615380787239),(1630,136355213918249),(1631,127558852092039),(1632,4686017992406524485654),(1633,812122821762932697843544236040),(1634,1153061707239055519),(1635,13208364209916567396425),(1636,812120101089506725772176728081),(1637,1153061707239137463),(1638,1153027619761283232),(1639,628949709035806366029163995240),(1640,1080989263015518249),(1641,1148550411030372535),(1642,12282282047),(1643,13208337187768711176199),(1644,9408893420521534013590),(1645,9371972933313453039716),(1646,106115557138460),(1647,316951037953259055583450095638),(1648,633896030576466281221019943071),(1649,2596462899286689726949350430982182),(1650,188022797180950),(1651,1482915),(1652,13134568226422474448964),(1653,1040457421293019305),(1654,1157525167309062198),(1655,9335106449725394895010),(1656,1135011022027219100),(1657,13134550210374026240036),(1658,1720445434923409502),(1659,14093884495993535733819),(1660,1482859),(1661,1157565308946219072),(1662,141295700803648),(1663,107598235323386772811522116),(1664,1026940575633997924),(1665,1148556456263868446),(1666,125358017388709),(1667,309054892152826122236138738444093952146797661977198596),(1668,77380587593311188625367193),(1669,106115557138606),(1670,945841504495272542100618428510),(1671,1148556455726751774),(1672,1135012667871666273),(1673,12027736547755672788998),(1674,1616862643091210328),(1675,9445602263833748308143),(1676,77380661348778229930229922),(1677,9335169515514481582200),(1678,77077913385045457242562722),(1679,9150670547930928717944),(1680,5192928278685214825575074892079261),(1681,12282150951),(1682,125731864331660682236395552),(1683,1135037413527748773),(1684,31133566520766338961817622),(1685,1135039056150536257),(1686,1135039060378656865),(1687,13208945174268498190374),(1688,104465886994601),(1689,12544240884268300181509),(1690,122608969900183),(1691,1860043277463175241),(1692,2555846082366163931527589801771038),(1693,1896085819988181089),(1694,1121528813937426625),(1695,77379554490087314904653984),(1696,77379554463060768935116959),(1697,77380144848956865694474416),(1698,1693423836756508745),(1699,911162558709718157058575302673),(1700,15975623494759893843988),(1701,139099495628840),(1702,972878135094837383),(1703,7969898762884168753285),(1704,995347200601145364),(1705,38689205319407381657157654),(1706,1153058409375604889),(1707,115457138711699237825658942),(1708,8855464068462723014696),(1709,1589841045326987352),(1710,77078356106882334879662240),(1711,1148557009173881022),(1712,1878054376833458205),(1713,5801001907481576369783034735730710),(1714,1134991227193049118),(1715,3579091737045083799572),(1716,76473450475217251263070368),(1717,6752269527285920596103),(1718,5571353611107091849236),(1719,32644834507279763644121108),(1720,12544240887017348079636),(1722,1540297599322873887),(1723,8560194582591139020881),(1724,1134976378954039320),(1725,77380144799411771631280288),(1726,8560113501852780404871),(1727,9371702663459204046949),(1728,1121523316177100897),(1729,1585336894332870685),(1731,38689205310397979553931286),(1732,38689205310397981164560413),(1733,1540287703315718166),(1734,77380661380287483463590041),(1735,1031427680908943508),(1736,1153061708514517214),(1737,7969862721992052097172),(1738,972885831676248197),(1739,6973648475517619568776),(1740,9187491964736656031892),(1741,6235715653377287422097),(1742,7969862720892540469396),(1743,1121523865665151129),(1744,129661131472793214655168520),(1745,86444136377410172380987406),(1746,1044928033423687717),(1747,1040457420286271559),(1748,8560081976655523029127),(1749,579414275993122874328551252121),(1750,76472860125378542650794137),(1751,911162256773433678778264772656),(1752,1148541614803345562),(1753,106115154436265),(1754,1044962120566096006),(1755,139648580722783),(1756,13134550210374361751588),(1757,9408884439712303276198),(1758,72846340934460285912645768),(1759,7969898756287098986646),(1760,8560329682331811217544),(1761,100616656593031),(1762,8301940149613870915734),(1763,1148544913472209071),(1764,100616656568455),(1765,1044931881915940873),(1766,55314591999054208163840151),(1767,72846562344937564032016560),(1768,8264857501485405077600),(1769,9445602264933595340953),(1770,8560104498502420471974),(1771,42374254129622143326086140134291800236),(1772,9445602264933595324569),(1773,1135039056150732897),(1774,711654512695975969),(1775,77380661308244735383117984),(1776,1148544911525994665),(1777,500916914047738640329096488782097111679042),(1778,15053002574194771812358),(1779,1013420427815624854),(1780,11364045558875070693396),(1781,9408979012007553851551),(1782,106390194929471083827011616),(1785,74959193782878819228614776),(1786,8560113505701406646407),(1788,628942455813101224312129699972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1344280c7c30939 0xb421d80f100ae 0x14e42a4854d0bb6 0x2d045f588c10a7a) (w 0x16cc48d891d1242 0x16942cf8a6c8a6b 0x13e422784708b4b 0x186e09d88728bc3)) (q (w 0x19ce29286b50e41 0x1dbc4b8896d12c6 0x27c2380c76b0eda 0x35c421a889304fe) (w 0x89e1138d5e8e07 0xde15080370535 0x18a2b0c5610a91 0xb7c0d847978372))) (q (q (w 0x8cc61842e185c2 0x15323efc63b0faf 0x113c2b047fd8ab6 0x1441c47ff8b7a) (w 0x2d7a41dc45108a6 0xadc1e1483d8f6e 0x3c43f443c3855e 0x16c42d58c329083)) (q (w 0x217657f876890b7 0x1402443c77b14c1 0x4bc2a648c58862 0x23ae3958ace91d3) (w 0x290c491c26d0c81 0x21d42388371089a 0x264408b853b1126 0x181c2c68acf0b46)))) (q (q (q (w 0x23242988ac70a1a 0xe0c506832f0662 0x11942b484350cbe 0x12b425484a50d52) (w 0x23ac565840f081a 0x2d6e1b88a428a63 0x19fc31c8b5f84da 0x28325bacacb0d52)) (q (w 0x2b2c5ba8b878706 0x2b1c1988a0c96eb 0x30c632c866117fb 0x313e2c68749159d) (w 0x2a44655c8eb16e9 0x1cc456745318a62 0x14c46b9caaf1ae3 0x23ac5c38aca8a63))) (q (q (w 0x1c426d8c0a9b0b 0xefc23c88f70582 0x242c4848b4110ee 0x142c53a869d1206) (w 0x1de46a28d73086a 0xcbc19888c9158e 0x10e42b3830b1b0a 0x2b2c25684a50952)) (q (w 0x2ff26b9ca9111d6 0x35cc6f7c66b0cca 0x35ce4758acb1522 0x35ca627c6a7189d) (w 0x14c6475853116ea 0x1872030c06108bd 0x18e431b828908f6 0x18da144c6a70d52))))) (q (q (q (q (w 0x199c563871708fa 0x37bc5488289141a 0x1aa43218c31155e 0x2eb46a242898d4e) (w 0xcb408b876d0a76 0x10d42d185e71322 0x1cc42c68d011ae6 0xcc45638acf0e92)) (q (w 0x1a9c25684a9094a 0x14c414485530812 0x2a4420788eb1596 0x23ac5658b871956) (w 0x11ee33686388513 0x28a4298c733159d 0x1162144c2890a77 0x17422f3cc33107e))) (q (q (w 0x12a4569832d07da 0x5245ad432d895a 0xe0c506808302ee 0x20fe2988a29081a) (w 0x26c54885690f71 0x2b4c0bb876d00da 0xdc452183e70286 0xcbc19888c9158e)) (q (w 0x12b425484a50616 0x28a41448abb081a 0x15a641f84af0a62 0x1ee60bb80fb02f1) (w 0x14c45148569170d 0x20fe1b68a0c8ad3 0x163464e4b75852e 0x1a4405a8a91035a)))) (q (q (q (w 0x103425282b5065e 0x20fc1448abb0812 0x12bc0a2818f0252 0x5e43dc812b0206) (w 0x12b415d8b7502ee 0x1cfc2988a29081a 0x63e20785691596 0xaee0a18149095d)) (q (w 0xd9c02f829704f1 0x63c52182bb02ee 0xae42b48acb0e7e 0x63e144840f081a) (w 0xa5e47583831595 0x33042b4c8eb1595 0x5e4020829f0c86 0x2834198808f158e))) (q (q (w 0xd7c56989b5052e 0x14c451483e707ca 0x10340c7859d0256 0xa5e1b88aca831f) (w 0x290c2988a2911d6 0xd9c521418f831e 0xae4007827906da 0x340241fca0d02c2)) (q (w 0x10e430e8c4f0e06 0x15c42b78a91088e 0x20fc1268b871596 0x12a425282b5141a) (w 0x28a455d86a7095a 0x1cec196424d8206 0x15c42b78a910872 0xf1c25684a9094a)))))) (q (q (q (q (q (w 0x1c0e1f38b5a856b 0x2b4c3b686c71209 0x2b2c2a9850d0e06 0x1de465a483f856a) (w 0x2a442b68439189e 0x12b425484a5107e 0x232456382b51596 0x40c126832f0662)) (q (w 0x12b425484a50616 0xa2455d8409081e 0x9360c785311452 0x223c5d784570b5d) (w 0x2b8c680843b065a 0x2bbc58087310a72 0x240c4808acf1682 0x29d434e8739196a))) (q (q (w 0x12a421c8c4f078e 0xcb22d7c4ad094a 0x129421c85af0ede 0x1d22196c4ad0952) (w 0x2b1c56787170be2 0x16be35386a90eda 0x10c409b813d0a01 0xf9423a8a43086e)) (q (w 0x17040b789b500da 0x1ffc2a4812b0b72 0x242c57788771b16 0x2b4c2d787391202) (w 0x15b454884510e06 0x154c53a869d065a 0x1aa419a8c228b5f 0x1a7635384a9094a)))) (q (q (q (w 0x1024207840d0b5d 0x14c451482891576 0x2b1a126c24d031e 0x15c42b782b50d3a) (w 0x63c1448abb081e 0x193432a8bfc8b5f 0x16bc565824d0d3b 0xcb2126c2891576)) (q (w 0x1a62196c5530ada 0x2aec39b832d1ae2 0x142c5ec45af8c86 0x10e403d8d01189e) (w 0x2b2c2b78cad0d02 0xcc44648a0d0b5e 0x12a42528ac7066a 0xa24204840f095a))) (q (q (w 0x190c0c785311452 0x20fc4644681849a 0xcb42d78a91065e 0x190c34082b51596) (w 0x14c4514818f049a 0x12b425484a50616 0xa2455d8409081e 0x93628785e4831f)) (q (w 0xa2639983851451 0x12a4256818f14da 0x63e2b48acf094a 0x290a15ac79f159d) (w 0x2eac1b2432d86c6 0x32f450645af86c6 0x63c15c85af11d6 0x357c56742b98c3e))))) (q (q (q (q (w 0x2b3a340c6a9031e 0x1d1c30342898512 0x2a44110856d083a 0x13dc287850d1542) (w 0x95c1b8832c8c0f 0x2cc447988d51966 0x1cc45148d010c0e 0x12b425484a50e66)) (q (w 0xcbc464818f0616 0x1b1c25284ad0952 0x2b1c3b6869d159e 0x1a0456982b90662) (w 0x23d2196c28912d6 0x10e42878b311a76 0x1a743b6832d0f42 0x12a419788c90616))) (q (q (w 0x2b4c36384a5095a 0xae41988ac70d02 0x1cac56542b9959e 0x11c215ccacf0572) (w 0xde4521432d88a2 0x12b453688eb1596 0x2832303c4a50952 0x18e413686818716)) (q (w 0xae455d86a90c0e 0x12b453688eb1596 0x379234cc4a50952 0xa44340469d8f86) (w 0x181c1b188eb1596 0x12b4536818f0d32 0x10e2303c4a50952 0x18e221ccd9f0c42)))) (q (q (q (w 0x2b2c340cb5f0d52 0xae455d86070872 0x1aa425284a9095a 0x1aa421c8acb170e) (w 0x2aec25684a9094a 0x5ba21cc6070572 0x19f414b46998242 0xae455d84391b0a)) (q (w 0x19040a4845e852f 0xa4414b8a4306c2 0x1aa421c8d850cfe 0xae455d818f0952) (w 0x18a0c7c53b0c0e 0x19464c42978156 0x1da41fc89b48573 0x10e635485a90b6a))) (q (q (w 0x2e12303c3871595 0x1aa449146418d52 0x15b40a38b0c8e07 0x51c1b047178136) (w 0x63c1bf8a5a907f 0x232639a8aae831f 0x14ea47ac09b02dd 0xb2c309418f831e)) (q (w 0x1ccc51442c5858a 0x15a2165cacf06fe 0x91c14f418f831e 0x10d44f84569811e) (w 0x181e4758606920b 0x248e22b813d0a9d 0x296a257c11d095d 0xa3c13c4a758596))))))) (q (q (q (q (q (q (w 0x1144548405f80be 0x8d414d42798ada 0x2cc611a82a2851f 0x176a147c28f0c25) (w 0x14242ae8b5f8b66 0x1f3609587cc96eb 0x11445c2cbef18d9 0x2eae3548c48970f)) (q (w 0x23ac565828912d5 0x18540368b308513 0x1f24470496b88f2 0x151c09989fe8f93) (w 0x1852598c60912ee 0x254211cc239087a 0xac30a4bad88ae 0x1ab44eb870c97df))) (q (q (w 0x2ff6268854893af 0x32d2611c25706c5 0x1f0a618c87302aa 0x1c0a627c12d0262) (w 0x117a64ccabb089a 0x19fc1b08cab80ce 0x12a4320826d0e06 0x32f63ca8baa995b)) (q (w 0x2b4a680c7891755 0x2aea21cc5b30872 0x12d43864d3b8e06 0x35c63ca87669a8b) (w 0xa226b9c3e5083d 0x168c3ea4d85982a 0x208413047d58f42 0x10d43988aae9bcb)))) (q (q (q (w 0x37be4758acb1656 0xa2422682791a75 0x45c2e08dee84f3 0x1f546b98991136a) (w 0x8840c786a70f42 0x9e4144856d1522 0x34ee12b862c84f3 0x9e65148279159d)) (q (w 0x1b43428bd9155d 0x379c0bb87191522 0x320c3b6812b158e 0x18142c684f7196a) (w 0x45c2ac85c11b5a 0x35cc4c889b50ba6 0x12a435487a10faa 0x1d2c0c786a7095a))) (q (q (w 0x290c13c82890442 0x28a41bf8a5b06e2 0xa5c29888eb1596 0x2b2a13ccaa1159e) (w 0x2d6a256c8eb14ea 0x2b4c55084ad197a 0x2b2c2988a2904f2 0x197c464427991d6)) (q (w 0x373a53ac8eb1596 0x2a840c786a70d52 0x232265ec2790c86 0x2a4465e8ac70cb2) (w 0x9e44758acb14ea 0x2b1c6e78a909193 0x1aa4333866b14eb 0x23ac565818f0d4e))))) (q (q (q (q (w 0x32f613c86431542 0x1aa4326865314e9 0x23ac565818f0d4e 0x29d613c86431542) (w 0x283453a86811575 0x2b2c13c8643197a 0x9e64648a2911d6 0x14a459681fb1285)) (q (w 0x9e44758acb09ee 0x48c27646818e36 0x31b439186289193 0x95c55d8a758d8e) (w 0x2b2c3b7883f195a 0x235413c85b311d6 0x2fea550c2891602 0x2a841e38d571932))) (q (q (w 0x23ac565876f0abe 0x2c0457782790b66 0x1aa434786809543 0x3262340c18f0d4e) (w 0x1a045488bfb15c2 0x2b2c2af8aa1158e 0x2bbc13c85b311d6 0x1a0648588c11202)) (q (w 0x311a550c2b5158d 0x1eac1de899103ca 0x17540c78419083e 0x2b2c13c8ad30ede) (w 0x27444a14c9991d6 0x9e414481dd043a 0x26d456986f11932 0x63c15a841e9287)))) (q (q (q (w 0x13dc15a871c9933 0x1c6238ec1dd0bc6 0x2b1c548868f0f3e 0x1c0c55d8d5715c2) (w 0x1c0e5678bfb089a 0x296c1c386810e71 0x1dbc2af8d8507ca 0x9e456988eb1596)) (q (w 0x290c1b8853a8d03 0x1a064758acb0d02 0x296c34085b31285 0x1ce448588c106fe) (w 0x9e4569876f0abe 0x23ac56585311452 0xdfc64c8a5a9287 0x23ac56585311452))) (q (q (w 0x2b1c38e8943158e 0x63c35386a91286 0x23041bf8a5b0b66 0x14c451487391216) (w 0x9e4569876f0abe 0x1c6238ec8eb1596 0xf1c38149438d1e 0x24045778b010e3a)) (q (w 0xdfc39c8a0d14b6 0x1aa42988a290706 0x1dbc2af818f0d4e 0x2b4c2d988eb1596) (w 0x186c521455f84f2 0x16cc34089b50abe 0x23ac5658ad30ede 0xb2c565455f84f2)))))) (q (q (q (q (q (w 0x23c34c42cb91d6 0x12b46808ace8c37 0x2b2c29d8b5b0abe 0xbc431444ad91d6) (w 0x2eac569453b85da 0x23ac565876b0ede 0x311c4c8455f84f2 0x23ac56581dd042a)) (q (w 0x12ba340c2790512 0x1c62257c2890242 0x1aa43338ac7056a 0x12b4321818f0d4e) (w 0x232215ac8eb1596 0x9e42ea828911d6 0x12bc6fa8b5a8d33 0x190c4758acb031e))) (q (q (w 0x28a42768289095a 0x23ac2ea82150d32 0xa2415a8a0d04f2 0x35ca257c2cb14b6) (w 0x1a0432689b51542 0x190421c8abb134e 0x63c1b88a430abe 0xad450684ad0c86)) (q (w 0x28a46038b411176 0x26444758acb0ace 0x296c257853104f2 0x1c6c56342cb8596) (w 0x26c548852f0cca 0xad452d4439812a 0x2aba15aca0d0c0e 0xaec55d824b0c8e)))) (q (q (q (w 0xa244758acb0c82 0x28a45ad84ad0c86 0x190c0c782a30a62 0x23ac56582cb095a) (w 0x1aa415a8439056a 0x63c35384a9094a 0x175414488eb1596 0x63e256864304f2)) (q (w 0x166213cc4db0e15 0x9e2144c7e71156 0x134c385427989a2 0x15c42042b589be) (w 0xb2e2e68dea8577 0x153a21cc4990b31 0x129662787c308ae 0x12a621d8cff0a71))) (q (q (w 0x15da256c7331569 0x12be246848b0a4a 0x2d8c268858f1865 0x156459685491bda) (w 0x10ec29c44d38efa 0x2e442e58c6e8a63 0x26022afca5d18d6 0x181e4cc897f18b2)) (q (w 0x28cc4d282cb14c5 0x2fe44dd464194a6 0x1a665248a610d03 0x1a9e2de85bf0c81) (w 0x153c354c12b0d31 0x8d421183548e07 0x14fc30a8103021a 0x2d042128429149a))))) (q (q (q (q (w 0x31ac574442395da 0x10a610d87a10b46 0x378a38dc38b00c5 0x1cc451e471d8eda) (w 0x29240be89ba91d7 0x81410d89ac9323 0x1d163a288fa936b 0x28c2506c7331491)) (q (w 0x26845178a210596 0x1efc1a14a29942e 0x10a61de84289487 0x1dac3b68b6714b9) (w 0x2a463ce8b6694b7 0x942550cbe11359 0x28ea128c123076a 0x1cc45114aa19542))) (q (q (w 0x140255dca2f155f 0x1082563c437089e 0x2df2565c3b70f42 0x2b2c56f89bb0f2a) (w 0x9645b84acb8442 0xc09f425988aa 0x1c4f682810fea 0x942001c58f096e)) (q (w 0x1ccc4cb8251842a 0x85410e8928959f 0x2d6e3998aa695a7 0x1dac3b68b6f1545) (w 0x29d465d8d569757 0x32b65ad8a209933 0x2b3e6318acf1945 0x32ee2ca858d0c1a)))) (q (q (q (w 0x4d465ec7c313d9 0xf943ac89a109b6 0x179a67fc057078e 0x1e7c515891304f2) (w 0x33fc20c841d0616 0x25f407083bd042a 0x32ec3cb8a19145e 0x33d421e843500ae)) (q (w 0x2c041df853f0a92 0x4ac5a08aef11aa 0x21cc48189011212 0x156439b876f0e72) (w 0x164c2c7871b000e 0x2ac1c38cad0b2a 0xf9c1de8dd884f3 0x28c44be80e10f12))) (q (q (w 0x2b3c3cb8a19145e 0x16342ca82790f2f 0xe1c656871b0e6e 0x292213cc60d0156) (w 0x1ccc65dcadf18b2 0x31640704cff98c6 0x340667f8a191462 0x32d44ed876f0256)) (q (w 0xddc656873704f2 0x259213cc0ab070e 0x1cd45674d858e6a 0x32b42ca858d0e36) (w 0xaf2567c0ab070e 0xd9c1ee83e30466 0x2aea6e7c18f06ca 0x2aea567c279159e)))))))) (q (q (q (q (q (q (q (w 0x276c3b7812b19fe 0x32b413c8acf196a 0x9e6055838706ee 0x4542c885970a01) (w 0x33fe1b38a48959f 0x3766106821f1255 0x9464cb873504a1 0x378e26884db0e09)) (q (w 0x1d5c3ad876d0da9 0x12726f5c4990e82 0x2ac5ad4def8862 0x31de3a18c769be3) (w 0x136c6fbc7410939 0xa226fdc7590eae 0x2cbc3ac874109b6 0x1cc46064dfd8ee2))) (q (q (w 0x23ea52dc5a314b6 0x10c4563883b0e82 0x121a41dc10b086a 0x121e2b685250d06) (w 0x28f455889dd1019 0x1e841108731031e 0x37fe1f2841c8d07 0x28f44ee8d691561)) (q (w 0x121c4c94e01831e 0xef43414487930e 0x121e1108e01090e 0x2882341c77114c1) (w 0x37c66f880ab0706 0x311c08a81e51079 0x2862701c0f1000e 0x1ccc4ab4e0598c6)))) (q (q (q (w 0x13440db85e29c0f 0x33d42c989ed1bf6 0x136c3fa89ec9c13 0x1d0c63b8753027e) (w 0x382e02b8cf5000e 0xf6c0fe82e901bd 0x1f043f788531022 0x134426e813f0bc6)) (q (w 0x1c4f68e091bf6 0x382c2c9805719ea 0x305c399893281bf 0x9444b844dd9c0e) (w 0xbbc1434251945e 0x368c26e481185d2 0x189414340c38186 0x30c5fb831108b2))) (q (q (w 0x17543ac88111772 0x2b4c26e40c399ea 0xc4406e42879c0e 0xf640db81bf1772) (w 0x20ac41488690186 0x15c67a812b000e 0x7b426885e28187 0x4fc12882870186)) (q (w 0x1f6440087f50302 0x164c7028e0b01be 0xac29c8c2f0b1a 0x1fa4012802d0052) (w 0x9e4701810301e2 0x15c1c3838306ee 0x2bbc58088c10a92 0x209c0d287e11682))))) (q (q (q (q (w 0x240c480890b0256 0x1dbc39c8873121a 0x156439b8df10baa 0x18da014c71b000e) (w 0x10fa061c66d0db2 0x22b43f38867089e 0x37625b85991156 0x2a5a06fc60b11f5)) (q (w 0xef451941b796ce 0x15b40b941bf92fe 0x29e41f389cc84a3 0x2bfa143c18f0ec6) (w 0xc460c783e7139a 0x137654485a3130d 0x20b2312cbff14a5 0x10e21e4c3c9079e))) (q (q (w 0x168c4ba43cf8926 0x37bc29c44399376 0x19b63988a548c6f 0x380452a47d994c2) (w 0x20463998aae8fc3 0x28bc413c7351569 0xaea429c811105b 0x2bbc29c8549005a)) (q (w 0x21cc48189011682 0xaee00385590e72 0x380a433c7331461 0x2bbc460854900ae) (w 0x1ce443989011216 0xe0c42948ad8ab2 0x2b4e0f7883c90a7 0x292c56c8215194d)))) (q (q (q (w 0x63c4b989f71332 0x30be685835497ff 0x1e5e2c685950f2d 0x1a6a67ac86715bd) (w 0x2d441f381490026 0x1a6a6d1c0e11456 0xf9c0a48cb10466 0x368c3998ad71492)) (q (w 0x34047028ca319ea 0x22b415d469b99fa 0x1e5c34d8779115b 0x37c4014871b0e6e) (w 0xe0c13c88530c1a 0x2a8a014c377070e 0x263a13cc7870f0a 0x2b1a34dca9f0b46))) (q (q (w 0x35ea3cbc43108a6 0x8344ba48538ada 0x1e743cf8a529a03 0x368e39889649af7) (w 0x35126f7c5b51375 0xad42be82890976 0x31d61f38c74856b 0x153a6a2ca3d14aa)) (q (w 0x8846ae4df18272 0x2b4452c8acd1482 0x63c4f28969153e 0x380e3d08aa89c03) (w 0x272c703c23306c5 0x2924553899707ce 0x63c56f8a6112e2 0x1e243c38a529c17)))))) (q (q (q (q (q (w 0x38347018a629c1b 0x28cc66289a49c07 0x35c66b88aa69c1f 0x3846679857d0b31) (w 0x153a23dc6d908f5 0x1fc426c85bf027e 0x1c002800d093a 0x285a709c10b0232)) (q (w 0x31ac4b64e15941a 0x1e745154e1792c6 0x1b1c06f4e199442 0x37c42e140df8e9e) (w 0x20a414088b108a6 0x52444140018002 0x22c655089628e9f 0x28c450b8ccb1431))) (q (q (w 0x94610682509543 0x37c651d879d1489 0x2692567c109159d 0x256c5318e1b97c2) (w 0x28643c48aa09c3b 0x9423c4aa19462 0x88463f841c9c3f 0x63c1f04e21831e)) (q (w 0xaf60c782bc87c3 0x22a21b4c18f06d1 0x63c1ef48a9831e 0x304e0c78c1287bf) (w 0xec2614c18f1851 0x63c1d743b1831e 0x321e0c78c86875f 0x1282652c18f1949)))) (q (q (q (w 0x63c41244a1831e 0x2bfe0c78afe904b 0x2022406c18f1019 0x63c6704809831e) (w 0x33be0c78cee99c3 0x33621f9c18f07e5 0x63c57e4cd9831e 0x560c7801495fb)) (q (w 0x6a43ec18f10f9 0x63c00f401b831e 0x34860c78d20803f 0xc9263fc18f18fd) (w 0x63c4df4325831e 0x34760c78d1c937f 0x35726b4c18f1ad1 0x63c6534d5d831e))) (q (q (w 0x34660c78d18994f 0x88a629c18f18a5 0x63c4e54223831e 0x29e60c78a789397) (w 0x243a407c18f101d 0x63c0d4490f831e 0x36ae0c78daa8353 0x21726ebc18f1bad)) (q (w 0x63c3ef485d831e 0x1f5e0c787d68fbf 0x387a0c7c18f044d 0x51c0b74227896a) (w 0x387e4b98a4b1b6e 0x388e00380f11079 0x27dc4f5847b13c1 0x24ca712c23313ba))))) (q (q (q (q (w 0x1b9c6854bf597ea 0x1e541f68767083a 0x38a60a088829c4f 0x388420f82fd1909) (w 0xdca710c7950442 0x3c408d43739c3a 0x127414087eb1b16 0x253a08dc02d000e)) (q (w 0x1fae58f89630422 0x387651d8cd31545 0x38ae10a82211311 0x31fc710ce210ecd) (w 0x12863d484a09c5b 0x5cc036847716ad 0x22c45544e2f82de 0x5600a88c69163))) (q (q (w 0x2aa2718ccb1114d 0x291270eca531c3a 0xed420e4e338db2 0x82c3b28db69c6b) (w 0x30d465183b7083a 0x16cc6bc8aa106e6 0x219a71bc5a90b6a 0x38dc6bc83730f12)) (q (w 0x1c6c39b85b50b66 0x32b413e80290706 0x2b02014c3830156 0x2a9c4dd8adf1c4e) (w 0xa61bb802886e7 0x14fa550caa1145d 0x333c1284e27959e 0x292455385a7152e)))) (q (q (q (w 0x50c441425192e2 0x9f41c380289c6f 0xa438d89548053 0x10ec252849c8e37) (w 0x14f429c8c93020a 0x292271cc5591a66 0x1ce46ed8d1119a6 0x334c55e4e3b8ab2)) (q (w 0x2b02669ca3f14ae 0x38e45308a491bc2 0x240c4808b4115de 0x16ac2d885a91c76) (w 0x16c656f871b12e2 0x25c271cc6e11909 0x16c62d88e3b86f2 0xfb46668c850839))) (q (q (w 0x22c44ac87eb0f2a 0x254c4ad8973129e 0x23746028c689163 0x34e426c84df161e) (w 0x14f429c8c930876 0x1ab43c04c698ab2 0x109c69c843b0c22 0x20744928b310a9e)) (q (w 0x15642e188b310d6 0x2c3a2e1c6090052 0x1ce42e184d909be 0x2bbc46a827f1206) (w 0x31a444688931682 0xfb471a44df8ab2 0x1d9a2e1c2070f2a 0x207661a8de11c66))))))) (q (q (q (q (q (q (w 0x3154435c3f906c5 0x334c40e89a51466 0xdce5858372903b 0x1ce43b5881d110e) (w 0x1c0a40ec0290ab2 0x14e421d8d3909b2 0x24045a0842315de 0x156426f881d1206)) (q (w 0xaa413044238b52 0x115c3df8a43103e 0x13663048b0f0c52 0xaa41778bad1485) (w 0x129447884d90dae 0x2354699853d01ea 0x240c4808b410e52 0xaa630480290ab2))) (q (q (w 0x182446a84d911f5 0x12961988d7285df 0x170c108897f1326 0x26d41da8b6489b3) (w 0x136626c8975136e 0x26046908b791a31 0x13644e689a51466 0x2f3226cc103021a)) (q (w 0x32c44d18a450422 0x1d9c362862904ae 0x95c69744df986a 0x28cc1fc83630ece) (w 0x223446a84df134a 0x1ce43b584d90a7a 0x136670e86090ab2 0x13644808aef0551)))) (q (q (q (w 0x30d46b842a9868a 0x3d417786c514c2 0x2d043948d330a7a 0xa42ac89031202) (w 0xc7468540f58c12 0x35cc26cc41d05df 0x2c2c4dd8a49186a 0x3d439c876b110e)) (q (w 0x3d61a285590552 0x160c07a837314c1 0x16a421184990936 0x16c438d88b115be) (w 0x10741d4880e81eb 0x1fac1f68795083e 0x256c4b9894f12c6 0x16c407a837912a6))) (q (q (w 0x5ec07c40f58e36 0x2f2c26386c281f3 0x149434787210916 0x332c52442a98662) (w 0x108e553879506e7 0x126e13686790c7d 0x25c41bc842314c1 0x2b7c07a85b50b52)) (q (w 0x108e1c28a2e81eb 0x25c226fc111145d 0x3d607a84238846 0x28642c1c38512b5) (w 0x28c41c289728b63 0xf9c3ca87648b87 0x1c0e6b280f48daf 0x2b5a40ec0291425))))) (q (q (q (q (w 0x221e4dd8cfd1b1a 0x9a43dd89231581 0xc7466e82990212 0x220c1238c2f06aa) (w 0x26c2768141028a 0x216c4dd8a970416 0x306429c843d0876 0x240c4808b4115de)) (q (w 0x40c44387790e72 0x54c00385590e6e 0x3d440e87030baa 0x1dac6c68dda8e07) (w 0x1c0c65a88879376 0x3882381c0f5103a 0x27045028c7f0f2a 0xfb43ca84d89163))) (q (q (w 0x22c44dd8aa71596 0x374a26cc1530fd6 0x2a9c56583ed05de 0x32d43b580631376) (w 0xa438184d90206 0x264a177c0f50b52 0x26dc4f5811718a6 0x2df44dd44d99456)) (q (w 0x16a467e84d90662 0x1c0e1b88a4889b3 0x82c04d816f028e 0x306451789bb152e) (w 0x1de439c89031682 0x3d42ac881d09b2 0x284a26cc10305de 0xa426c8cb5110e)))) (q (q (q (w 0x212454b44d981ea 0xdc47054887954e 0xbbc51788b1822e 0x22ce07a815309b2) (w 0x248e4d08d8d1455 0xc9c4db89eb07e5 0x30d420f831d0662 0xa4031892306e2)) (q (w 0x20dc3cc8b8887e7 0x29243b3832f028e 0x2a9c1b883ed16fa 0x1dac0318a2f1376) (w 0xbbc26c88b3196a 0x298407a85a90052 0xcc42838ce085df 0xbbc56f44d98f52))) (q (q (w 0x141e014806285df 0xf846148e390835 0xcc404d868f1796 0x4c00c88828ecf) (w 0x8844f98e2c8f33 0x22ce0818aa70f2a 0x107c21083b307c1 0x32141f0841c9487)) (q (w 0x290e521831d064e 0x1dac553822113e6 0x22ce28388b3196a 0xdca458c1531161) (w 0x2a9c3ca8acb86e2 0x16d42d488b3145e 0x3d656f80f505de 0xbbe04d868f1b79)))))) (q (q (q (q (q (w 0x5d4459c44d1605 0x2c0e2b6809b125e 0x14946de84c50bf9 0x3d45304b318d1e) (w 0x363c0868cdc81eb 0x2e260818ab512e2 0x26d44c4821112e9 0x1c6c07a8b88936b)) (q (w 0x25c41bc83729713 0x1cd455b43738ed6 0x16a45c48cb506e6 0x137c4b8437381ea) (w 0x7c00d801489bf 0x108419383e0802b 0xdcc211401b883a 0xdce39a8a9a803f))) (q (q (w 0x85420c88d1101d 0x45c71548d187da 0x20c13d4b899742 0x1adc151829b130a) (w 0x271434283e1048a 0xf9c19887931446 0x23444cb4bad87d6 0x3362468c9bb022e)) (q (w 0xdc45248bcb828e 0x23444dd89970772 0x743cc48d1822e 0x209c2da8a2f11a2) (w 0x1e6607a801f103a 0x209c3cc88b1145d 0x187200fc01f01ea 0x1ade34282450d6e)))) (q (q (q (w 0x38c200fc01f15bd 0x7400980190466 0x16a4565882c8f33 0x7c56f8cb50ed6) (w 0x23c151401f81ea 0x7c53040f5888e 0x268c0df8c1c803f 0x256240ec97f186a)) (q (w 0x23461c288b186e2 0x328c1bc8a0d1541 0x332c46887891996 0x234600f85a90f12) (w 0xf7c565c80f0831 0x234439985c2983b 0xeb440745c3803e 0x82c5be801b11a3))) (q (q (w 0x2df63c489c51342 0x2df408b83711039 0x332c2e185070e66 0x16d42d4801f0f12) (w 0xdc410589a2903b 0x18c399892307e6 0x16d440e8cb50ef2 0x1e2466585c30052)) (q (w 0x107a1f9c5a9003e 0x30be1f0881d901e 0x1e2400d83bb075a 0x31a64e28ba118a7) (w 0x28ec63fc22118a5 0x333663483710f32 0x2d7225cc4b90e09 0xfb46e94b5d8416))))) (q (q (q (q (w 0x6401089a9077a 0x2d74629801d0026 0x1ccc66640218f12 0x1e2466583f30a0e) (w 0xfb62e1801f0b52 0x30d470f8af5107d 0x36dc10581531496 0x36ac12282a287e7)) (q (w 0xef41b883f2999b 0x285408181171332 0x1ccc51885b50052 0xdc46b48a4a87e7) (w 0xfcc65a877915b2 0x36dc10587331462 0xf7440743f393ee 0x2eea669c421083a))) (q (q (w 0x2eee1d68cef101e 0xdc45258d2199a6 0x2aa411087331462 0x28544fb83f31c06) (w 0x7c01485c307da 0xfb439985b087db 0x93467e43f3803e 0xdc4519424d8ed6)) (q (w 0x1ccc50c8be10b87 0x1ccc50c4cfd94c6 0x33f44d24d2f86e2 0xfcc1f6801f0b6a) (w 0x2f9c3878ae899fb 0x34ce30187490e62 0xf042e183110ec9 0x26043128ba31a66)))) (q (q (q (w 0x40c3998a19022e 0x2922e1ca530b52 0x24dc4d280a70b7e 0x77410f820d033e) (w 0x1ccc00f4d39949a 0x5d41af82989acb 0x35c65288b570136 0x1c241a5830f1a71)) (q (w 0x35c421a850d0c2e 0x1aec16d82d514ba 0x24dc5d189810d56 0x140270eca53043e) (w 0x112c30880230d5a 0x26c24487bd085e 0x1824528854708ae 0x295c52e82e7161e))) (q (q (w 0x31bc5d4800b09d6 0x166c2d085f50bee 0xa44fe8a4d0ab2 0x2f9c36285bb11aa) (w 0x17d63988a550b52 0x17f434985150dd5 0x5740b582a31782 0xb6c16a8e1d02d2)) (q (w 0x26042fa87490d76 0xa44fe87371746 0xefc13f8897100a 0xc1c36286a71126) (w 0x1d94188873114aa 0x16a41b88a3317ce 0x15642e1853d111a 0x1684222416994a6))))))))) (q (q (q (q (q (q (q (q (w 0xb541698749008e 0x23e404782430532 0xb9c52b8c551782 0x27f42ac884914a2) (w 0xb4e52a8a330052 0x1c3c0b08bc10dd5 0x180c300874909ce 0x18141738b56888b)) (q (w 0x31bc5d484e714ae 0xb4c222859b0b42 0x27f43988a5502d2 0x2f9c18386c50052) (w 0x16a43b2831114a6 0x5a62ac83711466 0x1e0402c830f05e9 0x279c24e89250f86))) (q (q (w 0x5ec05180a70a9e 0x67c49b80bf037a 0x77410f8d39033a 0x16ec4028a53149a) (w 0x1b462a829880b3 0x29541738bd914ae 0x156430184f70e62 0x38ba0bdc02913fa)) (q (w 0x114449b812b0a1a 0x297452b80e9193a 0x2c27386e509e6 0x5ec2cd85a118de) (w 0x21d401489fd1ae2 0x2f9c36287651126 0x156429e83711466 0x5ec5ab40e994a6)))) (q (q (q (w 0xa620bdca530c02 0x2d5c0b684511a76 0x139c372860514ae 0x5ec2cd85a118de) (w 0xb5c4c0805901d2 0xe641e082d105ba 0x1b141e3831102d2 0x1a9c5198be70eca)) (q (w 0x359450c83710c82 0x225c4468aef11aa 0x15642e1853d196a 0x298c01489fd0b52) (w 0x294c00f8e0307e6 0x373200fc3ed19fa 0xaf41cb8363039a 0x4444d0405999b2))) (q (q (w 0xdc451740e9929e 0x25c20b6ca4902d3 0x6f600f817b8712 0x7c0e6c3751491) (w 0xb4c1ab8d7885a7 0x6f62da81bd02a6 0x2ee20b8c56d02e1 0x288217ac39b073e)) (q (w 0x2892187c9630222 0x3c408d854f1b4e 0x30cc00087bb0212 0x6511802d0ab2) (w 0x99444183af024d 0x381c1b1814d0296 0x7a08dc3f9167e 0x9b437543118712))))) (q (q (q (q (w 0xd8c3c88b11093e 0x2bfc68c885d016e 0x91c023835505ba 0x85c0a188830026) (w 0x21246a68175043e 0xa0a05bc09b0ada 0x40c65a876b1662 0x19ec2b6809b016e)) (q (w 0x2de0148a13085e 0x1134228849b1581 0x95c4a88ac085bb 0x153c0958cff1782) (w 0x26c49743ed86ae 0x126e54b83f38ada 0xa0c1f6844d05ba 0x2bbc46a89030e72))) (q (q (w 0x2dc29c888d1682 0x1564306831112e2 0xa4509801f0b52 0xb4c0de8aa715be) (w 0x6f600f89cf104e 0xb4e34286b50c39 0x2122188c4530a9d 0xfb64ba8987041a)) (q (w 0x2cc2177c56d05dd 0x1ccc0de44f38ada 0x25b40888a2a8b87 0x253408b89568beb) (w 0xfec6e345f79836 0x7400988a68d5b 0xaf405788a68f03 0x6c40d581850306)))) (q (q (q (w 0x4f418847818f02 0x2e9468089888f23 0x170c49d801e90bb 0x17942878926924b) (w 0x29b22f2c1dd0406 0x6140c382bd0166 0xec42d281b10356 0x2ce4a986ad0dca)) (q (w 0x122470984f70971 0x113422b89610126 0x52c2a78d8b116e 0xc240ed812b029a) (w 0x1b142f280b312ce 0xfe43c287690bea 0x15dc0748957198a 0x16a439b871b0bee))) (q (q (w 0x16ac2da85d506ae 0x24045778cb50206 0x14e42178909077e 0x156439c89031682) (w 0xdfc5f089a08167 0x1df41c480b30b6a 0x5361d887488167 0xdfc0c3c38912ad)) (q (w 0x14e46468cc68973 0x18342ac8c2b143e 0x16ae3478d428b4b 0x1aec1948a250b4a) (w 0x2aec5158aff0db2 0xa44fc8a21138a 0x2a4a2d2c6c504f2 0x16922f2ca0f1092)))))) (q (q (q (q (q (w 0x9e43b0876506fe 0x6f42e189250166 0x1d1213cc5a9003e 0x183c1ce89e70686) (w 0x1c1c20384b31336 0x24cc08483190e16 0x77410b821f12fa 0x32d425c8153000e)) (q (w 0xefc486885f1202 0x240c5a085391212 0x156413c877b0e72 0xd5c51485bb0b7e) (w 0xafc1e38be70d8a 0x28843c3876515fe 0x16a40de801f0166 0xd0e49285c3138a))) (q (q (w 0x287c30684310001 0x16ec1a188491856 0x27e45108a290b7e 0x54c00383570052) (w 0x170c49280b30972 0x2bbc65a8103037a 0x240c5a085391202 0x7c13c877b0e72)) (q (w 0x4c4d440018ab2 0xdfc00040b3803a 0x8042764001803e 0x6f62ea8db7028e) (w 0x413cc37f1461 0x2922000c01f0b86 0x298200fc7331c76 0x49c1da834386ea)))) (q (q (q (w 0x13b40a081451106 0x284c4cb8a490402 0x1ccc08187371376 0x16d42ea8029003e) (w 0x2e7a1cec0010b2a 0x32c0ec82fb0fba 0xebc0d080a907f6 0x23c1238127008e)) (q (w 0x5040a288830026 0x265c091820109da 0x7c39989bb1426 0x1cdc1ce853f085e) (w 0x16d42ea85a90052 0x1ce44818b410b2a 0x32e2ac80010bb2 0x46e4dd811b132d))) (q (q (w 0x16542da871b0e66 0x1ccc6bc41a18002 0x32c1ab81a102a6 0x221c50940cb8b6a) (w 0x7662768a048343 0xbee199868f0541 0x290a1cec0cb1959 0x88463143fb8f2a)) (q (w 0x27cc1fd45a586ea 0xdd463185c38e66 0xe7450685070b4a 0xebc5bc401f803e) (w 0x6aa1d7c3f715fe 0x365c1aa45a581fe 0x58c57f82410c1f 0x183a356c36706c6))))) (q (q (q (q (w 0xbda307c241011e 0xe2453042f78052 0x1d1665187330dae 0x1b143b58d1512b9) (w 0x4ac1af88470eca 0x15b40ba47dd84ae 0x45411f48878136 0x2d04576853f0c2a)) (q (w 0x2a5c33d889111ae 0x1f7466c82bf110e 0x95c1368ac10c12 0x1cd401485590d5a) (w 0x220a356c9f3105a 0x47c092815d1b92 0x165c4f388170d5a 0x1c17b82171702))) (q (q (w 0x1d140a987331af2 0xd5c2d48001073a 0x183c441415d803e 0xd9c1b1814315fe) (w 0x1b46d0460f93e6 0x2244228816f11ba 0x95c1368ac10fba 0x35ac0d084350c1e)) (q (w 0x1ab60148559105a 0x4943eecdc31105 0x5743568817823e 0xe7417b87450e66) (w 0x7e2d480cb003e 0x32e00f837912ad 0x6c1d583b9185d 0xdd450c415d8f2a)))) (q (q (q (w 0xa44fc85b516fa 0x7c51080cb145e 0xeae2b6892e873b 0x34ca356cc691431) (w 0x1ab23a2c7870762 0x28bc1ce85d506ea 0x7c01489f90196 0x76c13683088197)) (q (w 0xe244ab8147107e 0x1c2c18c89330406 0x1da41df8a2b0d8a 0x33141fc89090f0a) (w 0x28bc550873912fa 0x17642ca85d71342 0x42d485590b6a 0x32c50b802913f2))) (q (q (w 0x33ac4af41db803e 0x37244634203889a 0x4740908b510613 0x4e405e81c0873b) (w 0x2ef20c9cacf0326 0x17f451584f70ef6 0x14fc615856d1606 0x2d0457783bf0326)) (q (w 0x240c4808909034a 0x286c2c68559121a 0x25f40ee802913f2 0x175e10f8933042e) (w 0x64c30888cf1015 0x2d044fa41938a6e 0x18242ac8caf0bb3 0x16ac50f46ad9446))))))) (q (q (q (q (q (q (w 0x289430481930d5a 0x1ac435d83291b22 0xa44fc8a1b1456 0x1cc451182bf0f0e) (w 0x17f20c9c597145e 0xefc0b5870b09ee 0xc6439c89090bae 0x279c47281930ef6)) (q (w 0x87c4be89330b2e 0x16a42ac81dd042e 0x16fc3c38a1b0b1a 0x1d122ebca2f0e62) (w 0xfdc5f383b1088a 0x2b3a222c7870eca 0x21dc29f847108a6 0x1564481890b1682))) (q (q (w 0x28ac0c98bf48d5b 0x239435687390ef6 0x25f42cb81e313ce 0x13dc50f8c2b088a) (w 0x175c30086030ada 0xf1c57f8731030e 0x2f9c2df87650d8a 0x28bc5508a290f0e)) (q (w 0x32c50b81db1442 0x7c50d89f9138a 0x16342d480290ab2 0x5245c1401f8002) (w 0xc8419482bc8197 0x76e1c289588327 0x1e242ebc37f12b5 0xe144b8894f198a)))) (q (q (q (w 0xdc40ed85b50b52 0xe144b14745803e 0x1d1600f87450ed3 0x1e064e483b10f01) (w 0x27ec010837f1465 0x269245bc0291492 0x3572467cb5d0402 0x343c70d89258f32)) (q (w 0xdc445b4927919e 0x42da85950e8a 0x20dc44148b7803e 0x254650989bb14c2) (w 0x25ec4cb80211301 0x22dc1bf8927924e 0x42ca83710052 0x1d1600f87450b6a))) (q (q (w 0x294a45bc3190569 0x28ec63a897586fe 0x1d14553801f0b52 0x266e002853e8e8b) (w 0x1d1600f83710e89 0x273e103821b1349 0x268a4f3c21b02b9 0x19046658a4d8422)) (q (w 0x29b62ea8b0b0f0e 0x25644b88c7512b5 0x7c2d4838506fe 0x25fc0ae8a329607) (w 0x27f20aec9c913f6 0x272e4e0897b1396 0x17544bf8ba302b9 0x88410b89809663))))) (q (q (q (q (w 0x2e7e6758a569707 0x2e965ab8dbf14a1 0x31d44c089cd0889 0x2cc44e58b831c16) (w 0x42c685a90052 0x2c0c0a987450baa 0xc4609c83109397 0x272e00f837f1395)) (q (w 0x2f042c581430315 0x145428d86eb18de 0x2d5c52885fd0a4a 0x162e10682210baa) (w 0x23e43de80230f75 0x295c5e0812b1753 0x2bbc46a8311198e 0x162c2328c89111a))) (q (q (w 0xfdc1f887311a8a 0x1d843b28c330d8a 0x27f451987870d4e 0xa42ac8a6114da) (w 0x17542be858d0b52 0x45c0c88153000e 0x44e58597003e 0xdfc58187450442)) (q (w 0xb2c4cf46a7803e 0x29224cfca1313f6 0x29b64e48a3318a6 0x2ef63cc8d5d1a1d) (w 0x29b45de864114c1 0x27f2320c5d5133e 0x267e50989fb18ea 0x2f0236bc6d714c1)))) (q (q (q (w 0x11c452b85471752 0x2bbc43a82e70622 0x3034644888d1126 0x2d5c27b87311a8a) (w 0x180430186c50ada 0x1b5c3c38c7517ce 0x16fc619899f14da 0x16a401485590c82)) (q (w 0x1d142ea857d0b1a 0x45c5818153000e 0x44e58597003e 0xdc400f837f0d4e) (w 0xfbc15e401f803e 0x18244ff431187ea 0x86c1de8cd287eb 0x15f64688d728a8f))) (q (q (w 0x19064b9838519e9 0x61456546a7803e 0x26640eb83bd0e8b 0x165461a820b028e) (w 0x27dc2d485b51b6e 0x88469048d19496 0x298c4688aa91c06 0x9e2468ca4b13ee)) (q (w 0x2b7c35388d10e66 0x400f8029142a 0x145418280d08003 0x221a068c48900d6) (w 0x2b7a279c09b09e6 0x300429f46a78e66 0x2b7c1b8886691a3 0x2922000c001003e)))))) (q (q (q (q (q (w 0x46e399801f8236 0x4344e5c12b13b5 0x1ccc4b88a611976 0xd9208dc71b0236) (w 0x16c44d083e7039e 0x46e08d8aa1142e 0x376c1d78cdd16ed 0x29244f9899714c2)) (q (w 0x2dda0e7c7330ed6 0x306c51583e7077a 0x73c50b85b1145e 0x1dac3bc8103021a) (w 0x46c097887313b6 0x356a08dc71b1946 0x77408d8b630efa 0x376c439411b8ab2))) (q (q (w 0x298400f89bf025e 0x23324dfc73313e6 0x276c466c12b18b2 0x27fe53689bf021a) (w 0x16c4565cc53145d 0x1c6c65189ff138a 0x30c4569411b8236 0x15245b1802d00ae)) (q (w 0x2bbc46085391926 0x240448580f11682 0x1ce44398cb51206 0x46e2ac811b0efa) (w 0x21cc0a780fb039d 0x814658812f04d6 0x298400f899718b2 0x165438d87331492)))) (q (q (q (w 0x53e6f086ea803f 0x106c277831d0662 0xf9c3c483bd1abe 0x285c50c8a2f12fa) (w 0x165438d801f1542 0x26fa00fc11b1946 0x2b2c50c49bf8b2a 0x328c00f89bf138a)) (q (w 0x328a00fc11b0e36 0x7e000801f0712 0x162063c327018d 0xf9c20d831d064e) (w 0x17dc4e58cd880b3 0x1e2402c83bd0776 0x314c4ac895312e2 0x16c41c2897112a6))) (q (q (w 0x16208dc3450e36 0x25346ae8789077a 0x25644a9895b12e2 0x46c2ca871b070a) (w 0x388a08dc001003e 0xdfc08d49bf8232 0xdc4651401f803e 0x7dc15d411b86f2)) (q (w 0x1df42ac853d16c6 0x7e08d801e8577 0x28bc5158d0912f9 0x1de43b58e05039e) (w 0x1ccc5be8a188237 0x1d9a0e7c1531af2 0x28bc6ed86fd0e6a 0x106a4e5c7990ed6))))) (q (q (q (q (w 0x27fe1f38331031e 0x272c3998a171456 0x1de43b58799043a 0x2b2e5218aca9397) (w 0x7943cc85dd1396 0x22e408d81cf1c0a 0x276c3b58aef0206 0x141c2ac88730a9a)) (q (w 0x22b64568cb495a7 0x454006884d0719 0xa400381030236 0x360a988ad0a0e) (w 0xe3670282150c0d 0x314c0ee89cb0bb9 0x22ec70287991976 0x4d4006853d1682))) (q (q (w 0x4ac45681cf0272 0x141c0a9855915a6 0x46c5bf8aca801b 0x46e70287990ed6) (w 0x4ac1c68c531975 0x38143cc811b10e6 0x36283800d0b2a 0x25fc4cb89ff1325)) (q (w 0x29b46538dda8237 0x1e6408d821518a6 0xfd20e7c7790ed6 0xe363db8be31032) (w 0x118c0e484e9109d 0x11341c68049017a 0x1a3c57e848b14ae 0x12cc2858a510136)))) (q (q (q (w 0x84c2ee893709ee 0x54c00381dd119e 0xe365198981085e 0x122a303c9271465) (w 0x119c528809b0d1e 0x213627b842f089a 0x213e0b98be511f1 0x118c27484eb0ec1)) (q (w 0x17740f68936915b 0x22b424584f70a52 0x15cc04d868f15fa 0xe346b58607109e) (w 0x73c519898114ba 0x236c45c8539085e 0x46408581a51682 0x227c5778103022e))) (q (q (w 0x1dac3bc88a31136 0x21cc2a689db00c6 0xa42ea85590e6e 0x181e0ee84ec871b) (w 0x242c08188c10bbe 0x156439b8739196a 0x1864225484f8baa 0xa8c39084c7008a)) (q (w 0x28e404d868f0916 0x291449a83310a16 0x8742ee8c5909ee 0x131e3bc876b03ba) (w 0x314c5368ca11bb5 0x22ec2a4844d098e 0x301c4468b4115de 0x1dac2ac8799039e)))))))) (q (q (q (q (q (q (w 0x1d8c27785d0898f 0x246452845d18eca 0x1866342868f14aa 0x1474467c59f18dd) (w 0x2b844c08a5106d2 0x22e45a08aef180e 0x233a493c9cd1176 0x27341e083691722)) (q (w 0x148c63748cf8d76 0x269470789370b9e 0x233c4c081e503ea 0x13dc27389270bba) (w 0x295c30c8bcf0e32 0x336419486bb130a 0x298451989cd14ba 0x213c3b58779098e))) (q (q (w 0x15641c6812b0a0e 0x25ec10a8d5c871b 0x27044fd89fd1426 0x336410a80c6898f) (w 0x1e64524899707ce 0x46c28789288a47 0x77410a821d0bc6 0x2304291878918a6)) (q (w 0x1ce4439890b0256 0x131c2ac8799039e 0x1aec1b4411b8052 0x273467d8a5d039f) (w 0x178c28789368a47 0x22022e7c1dd0426 0x5bc090811d1b92 0x15cc08e81728c33)))) (q (q (q (w 0x23c041809b1102 0x336429185cf0c32 0x21cc485812b1182 0x17542ac87370e72) (w 0x1a3c24645cf939a 0x1824138842f181a 0x58c57e8a57115a 0x1866306814902ca)) (q (w 0x148e4e6852319b1 0x53638786e10299 0x122c0a68895050d 0x15cc3478271085e) (w 0x153444d861917ca 0x22b44e685590e6e 0x2bf452b86090292 0x148c09588f9011e))) (q (q (w 0x1dac3bc87d914ba 0x298451989810b9e 0x16342ca84c70236 0x1754014800d071a) (w 0x21cc095884e801b 0x1cd43b3867a8237 0x1dac51789f31bb6 0x1a431a8462871b)) (q (w 0x24b45ed848b0e3e 0x142c50f809b0d1e 0x8742ee893309ee 0x28ac629833103ba) (w 0x10bc1c68733138a 0x2bbc5a088b90a72 0x15642a683711136 0xe3608d87790ed6))))) (q (q (q (q (w 0x1dac6ed8d8d0509 0x1ccc1b889228a47 0x1de41c6813b0a46 0xe361ab811b0ed6) (w 0x2d744cb88c902d1 0x21cc095813b0042 0xe342ca85d50e6e 0x400f800d0a0e)) (q (w 0x28bc10a8a428043 0x314a291c9f3132e 0x1ccc4e2897d042a 0x843b583710a46) (w 0x7c006838d0b2a 0x2862010c5070002 0x34bc530438d86e2 0x7c000800d0042))) (q (q (w 0x2d041bf82ba8043 0x1ce448588c11206 0xd9215dc77d0ab2 0x265c5178123075e) (w 0xebe50989f31492 0x287c3c2868f179d 0x13dc2878bf71456 0x84c59689a11266)) (q (w 0x148e3be81dd0402 0xc220e7c785039d 0x148c2768121023a 0x1ccc50b89c519b2) (w 0x156409585d50e6e 0xc24399897c8613 0xc2609583af1a96 0x1eec5128ae31865)))) (q (q (q (w 0x148e306843d122a 0x122c0fd85291265 0xa41ba83088b9f 0x156439c890b1182) (w 0xaec2ca877d10e6 0x400f81530042 0x1eec0f784d2803f 0x1c0788119137e)) (q (w 0xc262ac854900ae 0x1aec15182d70e91 0x18663c2868f0652 0x7e010837f003d) (w 0x28ec519821b02b9 0xdcc51040218322 0x381c4f38cac82bb 0x2932010c02107ce))) (q (q (w 0x28cc50b83fb025e 0xdce51d89c912b2 0x4ac62c88cd12b5 0x84702437386e6) (w 0x162010c0290e36 0x381c1328a43190a 0xfee63183e71962 0x336424480671159)) (q (w 0x33bc1dd8a1f16d6 0x17bc2f6806d00f2 0x314c0ad80591266 0x28bc21781df0446) (w 0x288429f8a291542 0x28642fb89c512fa 0x8470a83fb12ae 0x228c44d87f91682)))))) (q (q (q (q (w 0x1564439854d0ed6 0x7c00083730e36 0xde465140218e36 0x21ca010c02103bf) (w 0x31a451743738256 0x19fc23143fb9432 0x17bc244849100ce 0x8842e145ed8b92)) (q (w 0x31ba2e1c733154e 0x170c63146358b8a 0x60c0d445c3803e 0x842e185068ecf) (w 0x7c010850707f6 0x5ee399817a8043 0x27221fdc10d193d 0x822e1c23306ce))) (q (q (w 0x4bc4b8477d82f6 0x1df40c347d99376 0x1cd449f477d8042 0x2f044af484f812a) (w 0x285c1ce88871103 0x60c463439d93f2 0x5bc0d4808f0106 0x15b458641a9938a)) (q (w 0x19ec2f680b6919b 0x1ccc0b18165085e 0x19ea05bca0d0e6a 0x221a467c7350e66) (w 0x14e44678849016e 0xdd444d81031682 0x15642a689db070e 0x2d044678538816f)))) (q (q (q (w 0x248e2ac87391206 0x1ccc14182dd152d 0x22345778549141a 0x248c2ac88cf0a72) (w 0x220a141c12b110e 0x28341b3826b0e66 0xa0c16ec11f024a 0x2de05b812b05ee)) (q (w 0xa0e4d58c19135d 0x2da17bc7350cf5 0x843be8b5b06ea 0xbba05bc001003e) (w 0x183429c8c2b085e 0x226c5158abb1682 0x1564439854d0ef6 0x233e510802913f2))) (q (q (w 0x287c2ac8c191575 0x2bbc44085489247 0x27e42ac8923111a 0x113449748818052) (w 0x1dec5778a2b0a92 0x40c29e8cb5111a 0x220404d88870ada 0x156450b88cf0256)) (w 0xdd4510802913f2 0x7c010877d016e 0xb78002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,567520080616554591),(1,1182075624587667308012432321767702822859759622),(2,1842008535035191302),(3,548888),(5,1153061708514468047),(6,5172393296668825182825018793918518),(10,981897982156111924),(11,98966516703367),(13,77380661164111952570761376),(15,9408406997672487878753),(16,77073670124933020702474292),(20,8121024553),(23,4685909879624235917343),(24,130868728892618215167950853),(26,792726454291046533),(27,1044931881915957381),(28,8120721461),(40,1071983720276615337),(44,5192928266292470768899918767857816),(45,128450951049373550557331463),(47,1035925232752582793),(48,113263121064073),(49,1376296),(63,1148554809076883646),(64,5030552625516973389041000359534712),(66,7969898763983680381063),(69,8560081976655388745861),(70,62871559003799854209179781),(82,3166850113202627131669033295454382120826470417),(85,1843241),(88,4462669916623847844076646281920645),(89,89620801962014),(91,77073670124933020702703668),(92,887303695062114436),(97,1148550411634647238),(98,4503205020737253030085446568378502),(99,7121298991500185829533),(100,53199193144132843315724369),(101,855784545856987271),(103,3468402265405316653076),(104,2509127872200584590782962731572205651737247879),(105,4605278129172223807062872598278588722674384940),(106,614088385706306278547459874936),(110,17614299422823098871850617961630105604),(111,1022660578643487147123047915570),(112,136351657132073),(113,316951037621258201802096492582),(114,6494006103054195196039),(115,3579091737046694469654),(116,810734804546076693),(117,227055459966998),(121,86441664369572614550757395),(122,574465840824801729019882274969),(124,130868064787318511960752147),(131,1540282755513049095),(137,11274821685),(141,418469979413970268087508516956),(147,846776247090651269),(166,5192928284428313670220789434302621),(167,631421964403192332820594147497),(174,123152013983796),(180,138550545686583),(182,138550680387705),(184,68009493705636830541693076),(189,99516003852353),(190,869295344537821334),(195,810731503931105332),(198,8302016706409154158738),(199,77078356138407532741238946),(201,1085469776657326242),(202,139104864895076),(208,76168230282957338354188328),(210,3547423),(212,302207299246929641495460197286859846615092),(219,633901471333094496787538059336),(220,136351522684969),(222,5152346112901601790314414433116255),(223,9334903781686459678748),(230,138550679904321),(231,5172640919436952383953338451075222),(233,4722803376018327773213),(234,2596462900193605457090606491222064),(236,614085965235094272387098345512),(237,819738703185756213),(239,83571004334132),(257,69218382694824703269855284),(273,9335065917328345809041),(274,21270224078386015904499766872292966448),(275,6652887869636691537966286678171653),(276,62870599741582824055120008),(277,9445746396616225054880),(278,1878070870179274802),(279,140204444623079),(284,13134550210374361489413),(287,10773132750418941878276),(294,42704005247813407684962955897476481041),(295,1026919682631073957),(296,345768758475654274293132749675302683590680),(297,1026919682362613892),(298,1026919682631049348),(300,17614360255191490719705165482711916583),(301,136349642825769),(304,10846928735012546469894),(305,10847144907794660253702),(312,126034354072509867390173237),(313,1071984270166646959),(315,819750800968704134),(316,1144013269855313985),(317,1035927981531652230),(319,3481957),(320,2150183033198643116711202311913476),(321,102767107283347884472991774),(322,138550680207383),(323,9445881514498435940416),(324,262472305979671133941301526556),(327,7221112276277194897570290918531170),(331,1843368),(339,8560262138234817019975),(340,348491019297533494583952609768534596460680),(341,7969754636150751002757),(342,1769972931565568044),(345,1144019871287582878),(346,500916914047728736808634654312452399169564),(348,972869339471618183),(349,36573843403010711197589528),(350,102266259734690),(352,911162558709727164257830248496),(354,13134550210374361653293),(355,9150292209824074612856),(356,33853944744784538091667493),(357,1148557008301383839),(358,129359047465727611898200076),(361,9335137994714465509540),(366,6678482547142590373942),(368,8744747577974843482260),(371,33249297426095926753697845),(372,14093889002891697856559),(373,4722803382067185057812),(375,8892344063958235553945),(378,14905446628856040955950),(379,138551888355397),(381,8892235959972979155080),(384,8191178623676855869590),(388,3925396681326061128581923743628768696166703125),(391,1008905282778824725),(392,860288145685758111),(397,5030572427117177516946135622762616),(402,1085473625552068770),(406,99135754595086069412732996),(411,5192923328738372621993826374189200),(414,487325560224952354817216188726437334679653),(417,138551350992951),(420,1032544755960121347877407989797),(436,5192928284428129117191315299475606),(441,680113920598147166),(451,11275280449),(454,864790092622331959),(455,47525620721578901624694724067850338318),(457,544759509646406076895413289100),(462,4563987866691752381426825846751272),(467,1153060608666992733),(469,72846082571946965169545352),(471,631425588007558918026092150812),(472,1139514621251829917),(479,3481969),(481,864795044384989340),(484,14610298723676822274079),(485,4259616578594857141790073091914923799635935276),(487,1567305453124837404),(495,869299742987010207),(496,1148524020670759074),(500,7969862721992052097160),(502,557124100550373124896297566236),(505,8892344063958369771673),(506,7261830578286269609536348251029510),(509,99516003098645),(510,86871620378757),(529,138550545940601),(532,5132063716900431918647267483123860),(533,108312969494662),(534,896305396087570564),(537,792726454156722215),(540,1013431422796677148),(543,11953940561512800755716),(544,7969898751339095335045),(546,347130055658815803393863585041862202990745),(547,112163609419908),(548,16913072217),(549,125358017388676),(556,12027736546106405347334),(559,113263121064070),(560,126457260597382),(561,126457663250566),(573,1148550411634647206),(579,344403143877773608138607139854387507544092),(586,71637415128356456089854150),(589,76171218979783945162530888),(590,15053020595190753755202),(592,72846082535909922618753184),(594,77380144655275139924230303),(596,107606942200102012205072461),(597,986377388634980484),(598,15302303844),(599,614091105826374980348880814216),(604,98966248038465),(606,17677103208383849787221779917033385037924235356542763618648096),(607,1144046262788145329),(609,1080994217999343788),(610,125359158239381),(611,77075219795527307280842780),(612,77380587593335931865243849),(617,65803926046321381885117773951621668896),(620,596755108134165072296501575839),(622,9335047906772287815708),(623,138550545940501),(624,129661352860747545828704270),(626,633902075796053850299794063534),(630,74961665718648338935627924),(632,7969714103204348756103),(633,5192893614550836934599659501068438),(637,15237582624165078884425),(640,262470492037476332790507159556),(643,11275280488),(656,9445602261084432236694),(657,17175382609140244257401757984493728101310688088051372980846598),(662,39881383643391652943156546327947608200),(664,1531279404817907789),(666,63639386761100925068469608393353134146),(669,13208337187768711503919),(675,633901772974109454557689168029),(680,1144052859924390009),(687,191585055368475097503405513132335148921966158475558976),(688,1540297599323021382),(689,12618144960199757389849),(692,8560104494653659881605),(702,5192923314532350520866966590455967),(705,864774699459543093),(706,15385134048311526514714),(709,191583776298079779791197808124415732634916134998048832),(718,972865490711134341),(722,66497856775238581576958099),(723,139654889455711),(725,77380144848953015792959657),(726,106390195064580722116984864),(727,1035932380182200488),(728,864790094703173696),(737,10939973686),(743,328070753400917055172556699297475245539361),(744,9445881506804203503774),(747,864774699459452952),(748,844352487453392592332927991881),(752,99135754568064471581401156),(754,594279226837983090544078290984),(755,2150187984958800258232302042628102),(758,42373706459991562006666946836161552520),(762,1080962876816883733),(763,98966516727829),(764,1080963976731164695),(771,74961665718644490443587617),(773,222108194734179),(775,5172638426026010519688672596623494),(780,631425893485956111452408717448),(781,6235720159176139391109),(784,1121527164670107745),(785,56494339979132717992911096252432031750),(786,9335047902374241239068),(792,12281241623),(793,972861642218053641),(794,77077323039681759478808640),(795,8276064949556524417626995826434114),(799,9408924972660920205478),(800,139648178307193),(822,139101106634816),(823,1121527164602982497),(824,1035927980457377815),(825,633901773564580930594388123824),(826,77380587593332632860598448),(829,138553767559237),(832,1135013221251596318),(833,1135012667871715449),(843,13208440776058035019846),(844,1134989573764857886),(845,1139532208941039644),(846,252563344724350999821138575364),(851,17047134334),(852,1134942294093578263),(854,513165916040404387381072138537310370676765),(856,1639371844329504812),(857,1639370194458083372),(859,1085493417432424617),(863,1080994217999302828),(864,76171182140357687318487176),(865,1135037413527748780),(874,13503521126143398363182),(875,9408974508407926480960),(885,1080995317645164718),(886,1144046262788145326),(887,1144045712428351662),(894,1135017066924613713),(896,4706086065340196616688798272528408),(897,138550679904309),(907,8301940157311056339097),(909,92369178271848),(910,4103510000078896115692321176743685211910930498),(916,229256362475570),(925,4685981958111477964862),(930,3914975527545450087381877440880795),(935,9297983256004196974724),(943,1540300898462081103),(947,36890539414285154468593473256208629907),(948,1008889887535661109),(958,77074629378151098207764532),(960,42041297947473536324782085358434172982),(961,14093889002893577035807),(968,1540279455971729415),(971,32039854962522750940889106),(972,140200685887542),(973,70126220834231088076603526),(985,1751936540138848260),(986,106390194929467784755159071),(987,1769950938648330244),(988,972865490711109768),(989,1787965337157812228),(990,15237249312708716838931),(991,1823994134176776196),(992,3318039),(993,1842008532686258180),(994,229254349127748),(995,194069977038868),(996,1643872141999194156),(997,3547445),(998,227059285344344),(999,124825649438156246720233486),(1002,1139540463197888669),(1003,1040433780048076967),(1004,138549069545495),(1005,3189150858733424164177580376726053472253952017),(1006,9297983264800424214660),(1007,71939646596761015184359593),(1008,76472970526560426597548086),(1009,14499402080404399087634),(1010,9445602264932722991264),(1011,14352044320389790793794),(1012,163423802254450952530827460612),(1013,869283245211238424),(1015,3252503),(1017,124524082223690521447628832),(1018,3350807),(1019,103668635803040358059900936),(1020,3547417),(1021,3186971),(1022,188022796787734),(1023,1540300899669893193),(1024,3350811),(1025,1144045712428294318),(1026,3547421),(1027,3383583),(1028,9445602263832338882705),(1030,77380144655277889642840224),(1031,869296994543542434),(1032,16979361844),(1033,3350817),(1035,9297983271398567780501),(1037,3252519),(1038,77378373754334914192621728),(1040,3350823),(1041,16710443045),(1042,105015844151461),(1043,16912916580),(1044,14499618272979467206722),(1045,14942340130748496445506),(1046,16912252980),(1047,1144046262788087982),(1048,1842030525603495980),(1049,38386973837475527985987606),(1050,15237560095721850101786),(1051,869295344739147911),(1052,224307217989731),(1053,562167573797939605874769175981462533611526),(1054,163424406791147737239764647940),(1055,855784545655709849),(1056,163423802254450953630540414980),(1057,3416373),(1058,8486263457566811160592),(1059,77077802506362152268005398),(1060,8301940149613870915732),(1061,3547447),(1062,596745133610583386893566124096),(1063,6678482547141717557264),(1065,77380144799411770624311449),(1066,186922882850869),(1069,14610298741271156064322),(1070,725163659088871452),(1071,3547457),(1072,3285359),(1074,1040442026653720711),(1075,139654956302388),(1077,140200014823583),(1081,576527279736995862),(1082,3481929),(1083,3514697),(1084,103669226409639227658108981),(1085,1026900988382969956),(1086,77378373745326065200660625),(1087,900800198816596040),(1089,138548264091780),(1090,1143994578694602878),(1091,8301940149613401129108),(1095,188025011970118),(1096,1612345298226061350),(1098,77380144857947019029061768),(1100,250092300385911634847986851862),(1102,1148557009375518910),(1104,9187383865151929393300),(1106,1080944183911415920),(1107,819735405523927094),(1108,77379554463061318557016224),(1110,1153061707776057478),(1112,819738703185747992),(1113,188029844250712),(1114,1035908187637710950),(1115,4103511359878993811936335088127610055137918993),(1120,3514721),(1121,1008886589873487968),(1122,2150158270770895451292580360273924),(1123,810728206269186100),(1124,614085966009929586575100027030),(1126,8301940144115842990216),(1128,31435318297265438485676052),(1129,196269000294468),(1130,3383655),(1132,3449191),(1133,3481959),(1137,572010483688054813),(1140,1540282755513049113),(1141,139100435546166),(1142,4686017983608820858902),(1143,463926291855605782),(1146,7416352313939464470676),(1147,99136086627472196929921094),(1148,7084373967159050666048),(1149,227057339220018),(1150,1134992872366907445),(1151,1117012568181407864),(1154,107598235332395619991330857),(1155,4722803376017522294813),(1159,5192923329041194566386265514852509),(1160,9150409303414520447096),(1161,520010943320057725327702356813301322391646),(1162,8523422693281852891271),(1163,3969686470582679748221268326546125840978395172),(1164,31133566534280437654290505),(1170,9408978994412750372918),(1175,72846082639502610793832584),(1176,5903665252851260727429),(1180,1085494515534733448),(1181,100067638714433),(1185,77380144857966262361653417),(1192,76169078801650733361201182),(1198,13208413752811003355174),(1199,1035937877538168884),(1205,3969979134355033190765393884673595603453288516),(1210,1008911877768216629),(1211,13208413748962577801223),(1217,115457101755155197662339103),(1218,77380661380311127124476073),(1224,9298028299147228397598),(1229,123625209237920110642372614),(1231,9408839369072419717160),(1235,38689205319405180285083677),(1236,711649014467035166),(1242,869283245211238428),(1247,16322454054790491575328774),(1249,77379812613877415105822880),(1251,4685981958109867065366),(1255,1013398437381013534),(1256,871548175221081539510446325777),(1257,38690312137560403552239638),(1259,8458675967281456266927013980905520),(1261,544987238132531220),(1263,70126110225834137407889544),(1265,1035953266741813289),(1267,9408852893622244491421),(1268,9150490359409638965264),(1270,15053020599040051101762),(1272,107598235332395619655786537),(1274,1030043493346199633567796625481),(1280,8855473082259450224692),(1286,12215296054),(1294,4706053878899433496267874852995204),(1300,6641395372868669702174),(1306,1589827299820945481),(1307,8855464075059792781364),(1319,9372026978707803414633),(1325,344403143755990007953536269975289051258944),(1330,9335137998564367016093),(1331,8855464076159304409142),(1332,9445818463007429492817),(1333,9371972920119112179817),(1334,9408659225643523244086),(1335,8412616104406569263134),(1336,1080990362527146057),(1337,1080989268317249641),(1338,7748766872353378643851472991404070),(1339,8412616117600708796470),(1340,9445881514498435940514),(1341,1135039062794510441),(1343,12654961887705280823366),(1345,188024609292310),(1347,1080990362527146085),(1352,76473450434699699231654041),(1367,139100301328436),(1373,12080414772),(1379,2150158270166432550494117516427270),(1383,32039965665502439871258630),(1392,1540287703919870025),(1393,1540287703919820879),(1394,8855473083358559150134),(1395,210562785673238),(1396,5192923328738667914020240177209492),(1397,314470321470415540720478142508),(1398,3416421),(1399,3383639),(1400,2810185),(1401,7564052382712138514580),(1402,58337681405923517195878537),(1403,8412616116501197168692),(1404,115457101795693092269465662),(1405,1135032463845695593),(1406,9408924972107942928520),(1407,1148522920622260386),(1408,3383679),(1410,1067452075250319412),(1411,1482872),(1412,141303955062848),(1413,1134995623226376222),(1415,13208364209916567396422),(1416,16040517807),(1417,977347096280104984),(1418,2039860),(1419,12080578612),(1420,188026622558296),(1421,9150310206077084893214),(1422,141304358969408),(1423,869283249036984350),(1424,65287639638491247896166430),(1425,2892119),(1426,38690312137562053356797984),(1427,188572150300692),(1428,423386748182626324),(1429,544987236656513044),(1430,106389936675054051356319776),(1431,115457101795697489711996990),(1432,631417428828201191850891345948),(1433,141295700869184),(1434,2941271),(1435,1153061708514517182),(1436,1720445434923434075),(1437,1148518521434792086),(1438,1153058408301666473),(1439,140200014766230),(1440,3416405),(1441,2892117),(1442,29319919527915765629190164),(1443,8597047484457519939624),(1444,103668968123693699798007840),(1445,38689205319407381657468960),(1446,1044962120432017577),(1447,21269615559049534883946869228933873696),(1448,6752319063033396625460),(1449,27807802878564067291856908),(1450,103064505213886385210654752),(1451,8006751703237483102272),(1452,8006598580850152505374),(1453,15033868384),(1454,869283249036443676),(1455,106390195064580722184093776),(1456,1080995317645303982),(1457,106389936675054052161626144),(1458,9445818439364976648352),(1459,77380144799410671112683673),(1460,8006589573650897764380),(1461,1148544911525994671),(1462,13134635780416750518308),(1463,9445872508951536042172),(1464,262470492037476332793191841836),(1465,16979525684),(1466,106390195064589518612693065),(1467,9445818439365111021737),(1468,846776247359185044),(1469,633902378470253129724186722479),(1472,12147982364),(1473,1013398437112578076),(1474,316951037953344632224653967430),(1475,316951037953344632224653967433),(1476,58337312349436052207304725),(1477,70126110225834137407783044),(1478,9445881489758954578080),(1479,1116972980930379896),(1480,9445872508949925167261),(1481,2793781),(1482,12581165904211053658180),(1483,31435797993684394429415444),(1484,103065648925529754084966432),(1485,855784546259771542),(1486,140754602614959),(1487,69218308948382454345678912),(1488,6641553030194527731764),(1489,725165861937872960),(1490,475420058105111980443754364992),(1491,127554691555464),(1493,5132016673969828633983881329975392),(1494,5172611194367829774781917111812148),(1495,14093889002891899527230),(1496,7121159368915345899656),(1497,905316444773875824),(1498,77380587593335931865440432),(1499,9150665995397530320961),(1500,1819512527466643500),(1501,633901771793499819441768382624),(1503,42374010718411283269738077724578283656),(1504,127005875314838),(1505,812122821762973238486863740936),(1506,42374010718423070628583765729854226568),(1507,42374010715938123606365895461245681800),(1508,8892375573760652378248),(1509,9408663730892553052313),(1510,9445818439365110866080),(1511,77380587593332631719485609),(1512,194070111256598),(1513,38689205319405182097031190),(1514,229254080528404),(1515,56826646987983072107273790602774519812),(1517,8892235973167320187016),(1518,9445872482559699689625),(1519,869298093920936096),(1520,140200014766233),(1521,247610980104290664207699984388),(1522,7969754636151019479173),(1523,1148557009174143198),(1524,72845455238512379174199438),(1525,3449175),(1526,3137879),(1527,107598235323386771133341701),(1528,3449161),(1529,21269757543346214365297005674463756296),(1531,871548476862227118710610714641),(1532,106115154305174),(1533,1540300898059354182),(1534,1540282755513458767),(1535,633902074024670957282156314648),(1537,77379554481080115246923921),(1538,3514711),(1539,1531277205525930013),(1540,107598124629397786098835497),(1541,462801633332184017381191570540257448730630),(1542,1026930679088717888),(1543,103065648925530853865095200),(1544,272378244514564324466952290326),(1545,9445602257235269116061),(1546,104465886863513),(1547,74961665678112093797253265),(1548,1531279404817907785),(1549,98966515687445),(1550,477901681540642181157739561119),(1551,1117018059497611305),(1552,1153027620096827559),(1553,12752183335),(1554,1531277205525733396),(1555,9445818464107210014801),(1556,633901471333153050184327233708),(1557,1026930678283411508),(1558,1026930678417629238),(1561,14610298737421724516418),(1563,141304358969456),(1564,141303955308656),(1565,180875568906260),(1566,66497856775238581375606917),(1567,14093889002891697963059),(1568,1531277205526126660),(1569,38689205319407381657157652),(1570,7121289989798958989471),(1571,106390195037559124553629725),(1572,1153061708312879287),(1573,896286151345405972),(1574,187473041489942),(1575,1842008533156159492),(1576,316941969976567251741429727254),(1577,9408978994411810865312),(1578,8523260544995784310824),(1579,227055057289238),(1580,140200686051478),(1581,138550679445557),(1582,1153058409375408281),(1583,75263048623324056102576276),(1584,115457138711697588155244575),(1585,12886384704),(1586,16710443033),(1587,7748766872050519959116362566647870),(1589,633900262407274883261901570200),(1590,115457138711704186299146334),(1591,981897982156210240),(1592,2150128559605231334346751075393563),(1593,16643981364),(1594,1148557008100139191),(1595,14093889002891697938463),(1596,3137895),(1597,633897844481704544924962390160),(1598,1531279404549349396),(1599,77078356066349937293803673),(1600,1144050652847792159),(1601,423388948413464596),(1602,869298644079460514),(1603,869298643609600157),(1604,102767107283366575902031892),(1605,1135039057156775977),(1606,2941269),(1607,13356163207),(1608,13208364209916567371849),(1610,103669226351078687398985736),(1611,100066162565253),(1612,63477898354499234048791791603186196574),(1613,33853944744784538091667500),(1615,12147949592),(1616,77380661380287484403196064),(1617,10200973336),(1618,77378373722804218773110941),(1619,77380144655275139454468253),(1620,77380587521266241387438240),(1621,113263121064087),(1622,15033172020),(1623,12544812889798481444884),(1624,140200686051494),(1625,13208364209916567396390),(1626,576527279736979476),(1627,31435318265738591692029960),(1628,314470925933212749247080038431),(1630,262472608211071987802104184836),(1631,127558852092039),(1632,4686017992406524485654),(1633,812122821762932697843544236040),(1634,1153061707239055519),(1635,13208364209916567396425),(1636,812120101089506725772176728081),(1637,1153061707239137463),(1638,38552257027463477718431273704848826504),(1639,628949709035806366029163995240),(1640,1080989263015518249),(1641,77378373745326065670439072),(1642,12282282047),(1643,13208337187768711176199),(1644,1148518521837469846),(1645,9371972933313453039716),(1646,106115557138460),(1647,316951037953259055583450095638),(1648,77379554359460933129224351),(1649,2596462899286689726949350430982182),(1650,188022797180950),(1651,1482915),(1652,13134568226422474448964),(1653,1040457421293019305),(1654,1157525167309062198),(1655,1139516821281816738),(1656,1135011022027219100),(1657,13134550210374026240036),(1658,17046683700),(1659,14093884495993535733819),(1660,1482859),(1663,138549606400054),(1665,1148556456263868446),(1666,125358017388709),(1667,309054892152826122236138738444093952146797661977198596),(1668,77380587593311188625367193),(1669,106115557138606),(1670,945841504495272542100618428510),(1672,1135012667871666273),(1673,12027736547755672788998),(1675,9445602263833748308143),(1676,9445881505702342918306),(1677,9335169515514481582200),(1678,9408924972108614082722),(1679,9150670547930928717944),(1680,77380587377132908953485472),(1681,12282150951),(1682,125731864331660682236395552),(1683,1135037413527748773),(1684,31133566520766338961817622),(1685,1135039056150536257),(1686,1135039060378656865),(1688,104465886994601),(1690,122608969900183),(1691,1860043277463175241),(1694,1121528813937426625),(1695,77379554490087314904653984),(1696,77379554463060768935116959),(1697,77380144848956865694474416),(1699,911162558709718157058575302673),(1700,15975623494759893843988),(1703,7969898762884168753285),(1704,995347200601145364),(1705,38689205319407381657157654),(1706,1153058409375604889),(1707,115457138711699237825658942),(1708,8855464068462723014696),(1710,9408978994412750389408),(1711,1148557009173881022),(1712,1878054376833458205),(1713,5801001907481576369783034735730710),(1715,3579091737045083799572),(1716,9335137974922383736992),(1717,6752269527285920596103),(1718,5571353611107091849236),(1719,32644834507279763644121108),(1721,9445602261084499345567),(1722,1540297599322873887),(1723,8560194582591139020881),(1724,1134976378954039320),(1725,1157564208629153856),(1726,8560113501852780404871),(1727,9371702663459204046949),(1728,1121523316177100897),(1729,1585336894332870685),(1730,99516003680280),(1731,38689205310397979553931286),(1732,38689205310397981164560413),(1733,1540287703315718166),(1735,1031427680908943508),(1736,1153061708514517214),(1737,7969862721992052097172),(1738,972885831676248197),(1740,9187491964736656031892),(1741,6235715653377287422097),(1742,7969862720892540469396),(1743,1121523865665151129),(1745,139098422280216),(1746,1044928033423687717),(1748,8560081976655523029127),(1749,58337607564905675761115289),(1750,76472860125378542650794137),(1751,911162256773433678778264772656),(1752,1148541614803345562),(1753,106115154436265),(1754,1044962120566096006),(1755,139648580722783),(1756,13134550210374361751588),(1757,9408884439712303276198),(1758,72846340934460285912645768),(1759,7969898756287098986646),(1760,8560329682331811217544),(1762,8301940149613870915734),(1764,100616656568455),(1765,1044931881915940873),(1767,106115154411670),(1768,8264857501485405077600),(1769,9445602264933595340953),(1770,8560104498502420471974),(1771,5172638443557316751253578446143660),(1772,1013398437112299536),(1773,1135039056150732897),(1774,711654512695975969),(1775,77380661308244735383117984),(1776,1148544911525994665),(1777,111225898279994892218916935),(1778,15089679871965743341574),(1779,1013420427815624854),(1780,11364045558875070693396),(1781,7748786679091554344558235304312878),(1782,106390194929471083827011616),(1783,138549069095007),(1784,9482765964655509372982),(1785,74959193782878819228614776),(1786,8560113505701406646407),(1787,123315119627687931564097602),(1788,628942455813101224312129699972),(1789,67798375982450341819159346552366448702),(1790,34894767853309693674704912139076398827576660312092),(1791,9445602263833748177055),(1792,4649061444515789193240),(1793,1157564200911634496),(1796,37272551673409786611934120211424960327099275796503),(1797,76166975647608965037260824),(1798,1157565308946088000),(1800,7221399456603135280277596391374876),(1801,465523892145839736306364676979242584678406),(1803,5192910943897813453810708473708568),(1804,9482765963555997745204),(1810,734156016010969188),(1811,6896281736640668729075604004249606),(1812,9297875169613139984516),(1813,869283249036984348),(1819,9297983256004196876420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b044ae86c5108d 0x183c12b835f04da 0x183e524882d0292 0x211e292868f0e3d) (w 0x236c28387330c1d 0x183e2ac854d113e 0x1ccc3a7c74f1491 0x183e307811f024a)) (q (w 0xebc4168899152d 0x221c39981531af2 0xb74014860f0a0e 0x21cc20084050c1e) (w 0x30142b043af8a0e 0x2244228856191ba 0x2a5c12b826d1582 0x1ccc524882d19fe))) (q (q (w 0xebc0958507110e 0x400f802116b6 0xebc09582dd0efa 0x843be8b5b0a0e) (w 0x130a16ec001003e 0x15b424684890d12 0xdd416e43af8136 0x14c3f442dd8042)) (q (w 0x22646578d2901e6 0x289445683ab143e 0x524011808f15fa 0x2d040a9800716a2) (w 0x228c0d281c91136 0x1862079c5590a9a 0x226450f84c38136 0x3cc66c81cf12fa)))) (q (q (q (w 0x28a45158abb0e62 0x24ec20084050ef6 0xa44fc887306ea 0x28845178787138a) (w 0x113c3cb8e2681e7 0x1d82200c5910ab2 0x19fc2f785150dd6 0x10bc202c48d0912)) (q (w 0x15b408181770a7e 0x100450f809b110e 0x1524226839d12fa 0x240c4808b4115de) (w 0x1564515877b0e72 0x33641578153000e 0xa44fc89c5142e 0x257c2b08890873b))) (q (q (w 0x95c2618a25143e 0xca455d898506ce 0x4e409a839d0d76 0x27e450b8a2919b2) (w 0x28bc3c389c50052 0xb74079812b1442 0x843be80b70b1a 0x841ba8001003e)) (q (w 0x2a746758a9a8043 0x7c3b48020816f 0x1224347853281e7 0xcfc07c42dd891a) (w 0x2274299849081f3 0xb7616e84630cfe 0x2a2421a87311535 0x128c29f842f05ba))))) (q (q (q (q (w 0x2e2410e8165094e 0x23c55389250ba2 0xf9c06581431186 0x226c51d8b41028e) (w 0x21cc2a683710ed6 0x294c1a285590256 0x106a16ec029140a 0xabc1938aa719de)) (q (w 0x1dac51d83e719b2 0x294c4ec887306e2 0xcfe16e8029140a 0x2a9c3c483bb0835) (w 0x27641f38cd9064e 0xb740148a0514a6 0x2c7c6298aa685bb 0xcfc16e8a3b0276))) (q (q (w 0x27640148a0514a6 0x7c00080f306fe 0x2e7467740f38042 0x25c462982dd80b2) (w 0x1dac4a9895b12b2 0xcfe38d8873070a 0xe144ad8c5912b1 0x84000833f0256)) (q (w 0x2b0219fc02106e2 0xcfa1cec67b19d6 0x295a19fc02106fe 0x2c447c44c39782) (w 0xb8466c45338286 0x1714637853306d2 0x27344c084450b92 0x249470682cb0c4a)))) (q (q (q (w 0x54c2638b311c16 0x45c1b885339706 0x8400f80290206 0x107a2b0c33f01e6) (w 0x183e3ca83e7064e 0x31bc1b486bd19b1 0x4842e485c511f2 0x18944e68981088a)) (q (w 0x131c70589251c1a 0x54c5c18b310a66 0x284c1108924898f 0x162a299c9fd13f6) (w 0x1d943b083f707e2 0x5941108a510bda 0x1cc4644458b82c6 0x10bc2c584650c4b))) (q (q (w 0x226c2c68b410a7e 0x1564095854d13b6 0x1bd4308458b8442 0x95c336860912ba) (w 0x2f041b3873914ae 0x2d0446a827f1206 0x10bc29f888d1126 0xabc1d58a5d080a)) (q (w 0x26c11089cd19b2 0x19fc5df43ab8ada 0xeac4568c5515fa 0x156404d8887002e) (w 0x884519821f0052 0x152422884c28757 0x1c6e312888d15de 0x38342c583ab14a2)))))) (q (q (q (q (q (w 0x15641108a3314c2 0x1d8a1d5c0290a66 0x1b5c67885c9029e 0x249400d83e71942) (w 0x18020a7ca6d0f32 0x15b46ef8ca90c6a 0x2d040a78a610c4a 0x276c3b5889b0b1a)) (q (w 0x14cc2ac88730a9a 0x119438d414f8052 0x33643078a61174a 0x29b40a7812b0b86) (w 0x131c0c885330756 0x15841b880290ab2 0x841a2801f0002 0xda200fc33f01e6))) (q (q (w 0x3ce3c385a305c2 0x19e436c83290e31 0xcfe6e28a96829f 0x7a1cec39d1491) (w 0xaf200fc02106fe 0x106c68b802187ba 0x2bd4148848c8757 0xe1451844c78832)) (q (w 0x158600f86408a67 0x2ffa2c5c01f19e9 0x1dac3bc889b1ac2 0x1564439854d06e2) (w 0x1ad435c8d048b87 0x1a3c39082a30916 0x13dc2858a990136 0x15242ee8331089a)))) (q (q (q (w 0x1de457788bb15b2 0x9344d3888d1682 0x252c4de8595180e 0x85410e820b1332) (w 0x298c56f855903ba 0x1402126c029142a 0x2adc571860f887a 0x37d443286891586)) (q (w 0x5dc20781350ae6 0x20dc04180cb137a 0x1524669888500ae 0xef4090811d0a7e) (w 0x24044cc8b4115de 0x163c2ca85931206 0x2b643bc8cb50e72 0x27dc54285591ad2))) (q (q (w 0x934276810315be 0x162c55485c30256 0xa450a800102a6 0x1cdc2b0801f14c6) (w 0x170e1b88a4a849b 0x9362c5801f049a 0x292c6698bbb15bd 0x285443983710ed6)) (q (w 0x18d653189f70052 0x1906669852119dd 0x4ac56f8e030b86 0x9342ea82210c6a) (w 0x453185610b16 0x7c4fb8029142a 0x93600f86a68003 0xc3448d770f69))))) (q (q (q (q (w 0x412682788ac3 0x134424e4001803e 0x178c2d68ded189e 0x109c2d98155021e) (w 0x23042d988731946 0x24045778bfb1216 0x1564000876f0e72 0x4bc3998698803f)) (q (w 0x16cc439812b1946 0x287a0aac0010ede 0xf94102817d098e 0x4b41de89a10f2e) (w 0x28bc4be8a17025e 0x141c0aa8a1912ae 0x4ac39b85d50aee 0x113421385b310e6))) (q (q (w 0x10bc4808aef17f6 0x14f42ca858f0a7e 0x1ce44818b41003e 0x77c2ac80010ede) (w 0x22d433f8b4c803f 0x77e136836282ab 0x6ac0c2c1851839 0x9e620c8327049b)) (q (w 0x1064265832f0169 0x6141ef824d034e 0x26b421485a6849b 0x91c5c085a9049a) (w 0x363c1aa82310482 0x40c1fd8cdd136a 0x1ccc58543fb98c6 0x373c0a589508853)))) (q (q (q (w 0x91c39989bb1492 0x2922263c3550482 0x131c1db8d0b1b66 0xa464f8379098f) (w 0x1b1c611895c8997 0x56c2a7806f0bce 0x10f424e81f1189e 0x14fc4eb82b5086a)) (q (w 0x2d0457788d5077e 0x240448489490ff2 0xc2c197890d1206 0xf946228739196a) (w 0x26ec55a8ad70aa2 0x156439984a11502 0x16f42dc85c10e96 0x162e39a8c9f0002))) (q (q (w 0x264401a80fb12a1 0xea4685880f04ca 0x283467387330b16 0x132c2148029195a) (w 0x170439b874b07f6 0xde4283801f0002 0x3f40eb4035993e 0xd601a8c6287f7)) (q (w 0x285c265c57d19a5 0x26843d0821106f2 0x288450c8957145e 0x7c2838035138a) (w 0x283201ac0010b82 0x1dac5c0821b19a6 0x8c4263812f10e6 0x2d6c0868cdd06aa))))))) (q (q (q (q (q (q (w 0x15f608180291946 0x15f42c5c379193d 0x15f62838035003e 0x1ccc2a886a910e5) (w 0x32b45068ce70942 0x7c000874b0852 0x9b44014429806a 0x2f6c15485ad84ca)) (q (w 0x56a154c331108e 0xaa4250806d03ba 0x154452487350cf6 0x2d0429f873313e6) (w 0x1dac451889b0ff2 0x2d6c09788730a9a 0x10a43a585591946 0x15f400f85070002))) (q (q (w 0x183c4b242a9806a 0x318c2c582a88853 0x15f63d085468553 0x28644e285f7145e) (w 0x162e4ab8379142e 0x132e3d082110995 0x211c5ed85ad095d 0x1e42178a1f0d1e)) (q (w 0xcc40ad853f00da 0x226c51587f91682 0x4bc2a68cc11146 0x25f40f884cb1342) (w 0x1e8411185471266 0xde450b858b145e 0x27145108a1912ae 0x1cdc00f80350552)))) (q (q (q (w 0x141c000874b0ab2 0x7646e889ac803f 0x143435687c4806b 0x265c39c89491206) (w 0x93456b8551065e 0x169c33d84d91b56 0xd44248733152e 0x363c1188241048e)) (q (w 0xa42ac873706aa 0x16f40a980070e96 0x42d985c1163e 0x2b3c3e18636806b) (w 0x2d04577879103b3 0x154439c89031202 0x169c08a810909b2 0x337455389f30342))) (q (q (w 0x40c2638035076e 0x1c3a580290ab2 0x2c7c2de85b902a6 0x7c600085b30b82) (w 0x240c5a082f70a7d 0x212426c85510e72 0xedc55389f30b4e 0x2c7c3a58559006a)) (q (w 0x7c400085b30b82 0x28343998950806b 0x42d98b5a8553 0x37c233871c895f) (w 0x1f0c09b83410a9e 0x127429f8437086a 0x2d0457783bf1056 0x24044848597152e))))) (q (q (q (q (w 0x1ce465a856d1206 0x51456b85511642 0x220c26c80490106 0x156439985a7132e) (w 0x16e40a980070e96 0x16cc2e08b1f0b7a 0x47c09181f10002 0x339c2578035024a)) (q (w 0xd408f81250552 0x1704014801f0a0e 0x5140b740358002 0x5043b340df8106) (w 0x45408481d883e3 0xd601a8c628213 0x374c210832707bd 0xeb44078ce083b3))) (q (q (w 0xaa63d081d90776 0x2e8450c89a1145e 0x170401a89c51442 0x7c28380010b66) (w 0x46c2ca8b80806b 0x8845ad82150ede 0x861f180208683 0x7c28383410001)) (q (w 0x23245c04341806a 0x46c43985950256 0x439b85d50ede 0xd5414a8418895f) (w 0x35ac71b8dce852b 0x91c1208733141a 0xf7c14a44c786aa 0x8c4095828502de)))) (q (q (q (w 0x154214ac3550482 0x21cc1aac76b16ca 0x131c1ab8733052a 0x2e6c2a88cce852b) (w 0x12864f984a107c6 0x2b5c4a482f71985 0x5bc26c8d9b00da 0x242c095828510ee)) (q (w 0x27cc2ac873910e6 0x23bc55a42f79092 0x24e411a82491582 0x226441344c78532) (w 0x131c04a894903c2 0xf1c17f89bb050a 0x1dac2a8841f19c2 0x68440784a105ee))) (q (q (w 0xea46858aa713e6 0xa541db8cdd0766 0xd0425780010e96 0x141c00f8029006a) (w 0xbde2578b5a852b 0x1e5c22881370739 0x20c0bb856d152e 0x1c4cb88830b22)) (q (w 0x1524226812b02a6 0x24045a08aef0a7e 0x1ce44398cb51206 0xbdc39983550ab2) (w 0xa6217bc0010e96 0x220c40782670106 0xea4685835313e6 0x47c09282f7076e)))))) (q (q (q (q (q (w 0xd0414a81030246 0xa5601a801f0a0e 0xbde3b785950235 0x25f214ac29518c5) (w 0x28645d0821505ee 0x13b43b783728683 0x285a1a9c7371442 0x26841aac6410276)) (q (w 0x4ac51782a90f42 0xd4c50c89c510e6 0x141c00f80350682 0x9521b9c2950002) (w 0xea614c82a10d0a 0x288c58286850e31 0x66465743b39456 0xecc3068c191132))) (q (q (w 0x4ec6ba889b1682 0x25f467783c7060e 0x2f74210841f142e 0xaa41988d691342) (w 0x1dac3b68a2f1456 0xd4c4248a1f06e6 0xd0450c89c50ab2 0x141c00f8035052a)) (q (w 0x355c51241998002 0x32c5e08a2b078e 0x2aba1a9c9c51ad2 0xd4c50b81370a46) (w 0x12404181770ae6 0x2bbc58088c70a7e 0x4ac090811d1682 0x163c4be89031202)))) (q (q (q (w 0xbdc39c88730b26 0x1cdc510876f0236 0x28640a980070ab2 0x4283801f0682) (w 0xd40cc8103145e 0x4ac1aa42f7852a 0x10d41d94353938a 0x107c50f8cef060e)) (q (w 0xcc4548853f0842 0x226c515858d1682 0xd4c2a68cc113b6 0xbdc15487a11342) (w 0xd040cc8103145e 0xd414a89c51432 0x42ac8507003e 0xd62b68084803f))) (q (q (w 0x66610685a303e1 0x98a14ac4371189 0x43c3e142639042 0x55443f42f7820a) (w 0xd060bd801e82ab 0x25944b3897707e9 0x259c675896486a7 0x28ec4248a3886ab)) (q (w 0x21fc00e81f086e7 0x28343998cce8767 0x21dc23c806d02de 0xfd62ac87391216) (w 0xfd40d0c7330341 0xa442e8289096a 0x54c00380010e96 0x153c026847487eb))))) (q (q (q (q (w 0x21dc4808aef08a6 0x1ccc12844a19216 0xfd456784a104a3 0x1dc439c874b0a6e) (w 0x17042d98559003e 0x1c00085bd0b72 0x12b2257c34102a6 0x14e4263c4350e6a)) (q (w 0x1ce44818b41095e 0x1564000801f0ee2 0x7c3b8874b04a2 0xd040a980010b66) (w 0x1366188883e895f 0x12bc29f84c704a1 0x1ce44818b410e96 0x16cc2ac801f0ee2))) (q (q (w 0x9461a081530002 0x14fa257c735135d 0x240c5a08103098e 0x131e2ac87710e72) (w 0x148e553820d067d 0x148a2a3c09b1199 0x1aca2c5c1470e66 0x101c6d786970746)) (q (w 0x34418c89b1089a 0x37644db83c71782 0x9ac0a481dd043e 0x26c04282ef0196) (w 0x26b44d58b591352 0x13c2068c7710b16 0x229c106809b0ada 0x34451d89a31472)))) (q (q (q (w 0x20ac4728289098e 0x32d429f842f096e 0x944081811f024a 0x240c5a0890d10be) (w 0x24241df890111aa 0x156400f87710e72 0x16f42dc85c10b66 0x54c00385070002)) (q (w 0x221c54d42518682 0x2da46df43419516 0x942278c85d130e 0x185a128c01f06ea) (w 0xbc430586d50dee 0x15fc59c88fb1bf6 0x11e43f18861092e 0x1fd43e0853907ea))) (q (q (w 0x9401587ed0fe2 0x20f409f8437022a 0x21dc4818aed1682 0x109c5808cf71216) (w 0x3c42a4845100ae 0x240457787ff10e6 0x42ac87710e72 0xfd600f825102a6)) (q (w 0x14e442082271bf9 0xf4c3a082950212 0x240c5a083f50f06 0x109c48588771602) (w 0x21cc078854900ae 0x1ce44808aef0ffe 0x54c00085590ee2 0x213a113c01f04a2)))))))) (q (q (q (q (q (q (q (w 0x4fc285878316da 0x774012802b17e6 0x210429b87f502ea 0xaec4f6857309da) (w 0x3c411385d51b06 0x2c044818aed0e6e 0x109c095890b1182 0x944439854900ae)) (q (w 0x1ffc232850702a6 0x1dc439c890115de 0x960008559003e 0x37c047873510f5) (w 0x3bc257820d02de 0x89e0a9812b107a 0xf4c09a84011bf9 0x15c213815d044e))) (q (q (w 0x17543038b2c82bb 0x10dc21a846702ba 0x9465a853f096e 0x2c044818b410e6e) (w 0x2bbc2a4890b1182 0x4ac2ac87391202 0x7c3b8825110e6 0x2012c5070002)) (q (w 0x9600f8025098e 0x20f408a885d0341 0x152402b84270052 0x156439c890115de) (w 0x1dc443980f102a6 0x1cd41a041158002 0x1f0c0168bee82bb 0x136c0ae84a9093a)))) (q (q (q (w 0xf4c39187410eb2 0x2bb45a081150f06 0x4ac2838b011206 0x2bbc2a48057084e) (w 0x942ac87391202 0x1dc4128887301e2 0x12b2016c001003e 0x45620383991b1e)) (q (w 0x1c8c0e3861501b2 0x1e0c1e981810a22 0x4fc40088891306 0x1fbc4f688290bce) (w 0xac59684d309a2 0x13b4420853703ba 0x360c15d85930b1e 0x1cdc078802d0baa))) (q (q (w 0x2bb448681a510be 0x33dc48588c11206 0x15c213812b1602 0x1ce44808aef0a92) (w 0x1dc412888730ab2 0x141c0a98001003e 0x148c4dd402d804a 0x37ea0d0c73301b3)) (q (w 0x6841e981350f86 0x2c043b8815d087a 0x152402b84270256 0x57625b8aef0ab2) (w 0x2bac25e82c5080d 0x68630487590da6 0xf443a882611965 0x71c6ab81a0838f))))) (q (q (q (q (w 0xc07b86090e52 0x163c25b8aed027e 0x1b4c25e81148007 0x260c1e987590342) (w 0x1fbc40d85e70006 0x77459684d309a2 0x5742ea858f09da 0xb465a853f096e)) (q (w 0x243442f80290e6e 0x23544818aed1682 0x2c0467b890b1182 0x152402b84270256) (w 0x156439c890115de 0x7c3b8825110e6 0x9428381530002 0x26c422a87e6805b))) (q (q (w 0x2f04068858b11c2 0x371451c40d1884e 0x28ec4d1820d01ef 0x217c278859101a2) (w 0xefc48088d5121a 0x43b887391212 0x1ccc19f40d18ab2 0x230c3448df4822b)) (q (w 0x25120aeca891536 0x45410f893d07e6 0x57451d4115889a 0x101c1858313022a) (w 0x10f46ab8aeb0746 0x136c0f187c30bce 0x1d043ac8dfd1bf6 0x3443c183d3026a)))) (q (q (q (w 0x2c0467b890d10be 0x152402b84270256 0x156439c890115de 0x10bc000877110e6) (w 0x360c5c040d1896e 0x49465a853f01a2 0xb40818123023e 0x23044818b41004a)) (q (w 0x1ce412885071216 0x1564000801f0ee2 0xb641c822c804b 0x2bb45a086090951) (w 0x7c012817a81a3 0x31b43a08288804b 0xdd4012411588aa 0x51c0d44025803e))) (q (q (w 0x38420aeca1713f2 0x33ac18a8a23047e 0x3864226895f056a 0x13dc40a8a2f08e2) (w 0x17fc30087b3115e 0x15e4082810f05ee 0x25f4103815d12ae 0x1cdc23284a10212)) (q (w 0xefc485887715da 0xa44fc8a1b1212 0x16f42dc85a9142e 0x17044d085b31442) (w 0x163429f8103004a 0x1ce44818b410a72 0x1564000801f0ee2 0x51c10688f4820b)))))) (q (q (q (q (q (w 0x38646358a2a8213 0xb6412a410f9442 0x14414e808d01da 0x9b433f80990a4e) (w 0xc643628a011266 0x1bc415a87050616 0xa2425d84b5021e 0x17dc0868207145e)) (q (w 0x41450f810912ae 0x14fc29c81030b1a 0xefc4818b410e6e 0x7c3b887391212) (w 0xa44fc8a1b0ab2 0x16f42dc85a9142e 0x17044d085b31442 0x28ba082c0250002))) (q (q (w 0x8346e28c2b0e62 0x285c0a385b31442 0x27e400085c11342 0x41608280250052) (w 0x426675882f00a1 0x9400f8105030d 0xf1c3918b2e820b 0x288c01583610c2a)) (q (w 0x257c101884104da 0x2c0457684650802 0x9450b89f91436 0x2bbc2a480570256) (w 0x14fc07885391202 0x156439c89031682 0x7c3b8810510e6 0xae01481530002)))) (q (q (q (w 0xf4c4c181a1155d 0x163c4f687f5027e 0x28840ee875f0b26 0x2f04443816f144a) (w 0x54c0158a1f0136 0x2304576890d10be 0xa44fc8a1b1216 0x4ac5808cf7142e)) (q (w 0x2404577854900ae 0x21cc29f80f10206 0x1ce44818b410a72 0x28bc2ac80010ee2) (w 0x61c012801f020a 0x30aa015c01f004a 0x46c51040f18406 0x27e40818537110e))) (q (q (w 0x436439812b0052 0x244c59c84f70e39 0x15b45158a010912 0x289404d8a1b07e6) (w 0x173c001410f9782 0x1f0c51581350d1e 0x217c481843d1226 0x33dc48588c1121a)) (q (w 0x208404d815300ae 0x43c51089ed0fea 0xefc2178465096e 0x115446a8b011212) (w 0x4ac2268bc1144a 0x43465a8a1b10e6 0x2404577854901e2 0x27e450b85590e72))))) (q (q (q (q (w 0x94082802b0052 0xe000801f0ee2 0x288400185611445 0x43465a84b7021e) (w 0x26c5e08a2508aa 0x230458088d502a6 0x4ac48483bf1216 0x10bc4398057089a)) (q (w 0x2bbc2a480f108ca 0x7c3b887391202 0x27e450b85590002 0x41401580250052) (w 0xdd400f8025030e 0xad44db4003803e 0xa7c14c86790616 0x33ac4d78cf3046a))) (q (q (w 0x5bc0a389b104da 0x362c23c844d00da 0x26fc42e84b50a9e 0x14fc08181171c26) (w 0x2bb45778877077e 0x242c48484a11682 0x156439c89031202 0x16e42e085b30006)) (q (w 0x7e0a980070002 0x26dc012cb1f1ad1 0xae4dd899d134a 0x1c9c64d83a506a1) (w 0x225c3e58b970c2e 0x3c629f889304fe 0x132a082c7e11569 0x43652b8ac113c2)))) (q (q (q (w 0x51c3b8810f9782 0x2a9c0128aa2827f 0x26fa012ca5313b2 0x315c29f862d00aa) (w 0x21c44378b4111aa 0x180c22884f708e2 0xac012820d027e 0x1dac3b8876d0e9a)) (q (w 0xc2ac8153003e 0x42e085b30b52 0x22dc4b6401f8b1a 0x1f43d0879d12b6) (w 0x1f4c300897108f2 0x384c3db8207096a 0x4642fb830f01d2 0x14fc088810b022e))) (q (q (w 0x2d045778877077e 0x240448589090942 0x156439c80391206 0x16a400183450052) (w 0x42dc85c10b66 0x119439b85790b1a 0x256c3f58e1681d3 0x1dac3b8876d070a)) (q (w 0x16a4001873701d2 0x163400085c10b66 0x9a4137878081d3 0x243c387863a82bb) (w 0x37c452286030cf2 0x28ca0bdca3b1392 0xad418c81a18552 0x28fc03e815d02f6))))))) (q (q (q (q (q (q (w 0x292423c87d3089a 0x25fc3db854f1b16 0x45c08c89bf096a 0x14fc70981030216) (w 0x2d045778877077e 0x240448589090942 0xa42ac87391206 0x16342dc85a90006)) (q (w 0x8344e48153000e 0x7c4d185b31476 0x57600085c101d2 0x1dc451982a91491) (w 0x268c51d820d02ba 0x16cc074801f1392 0x43a00fc0010b82 0x51c5e040e988a2))) (q (q (w 0xaf43428bce821f 0xfbc4e6868314ba 0x41412b883f02fa 0x43c0868cc70c5a) (w 0xc04074847109ee 0xac0128147041a 0x1dac2e085b30b52 0x25c20aec74d0eda)) (q (w 0x258c4a7817b8996 0xd140ae85b112a6 0x23541c285c10b66 0xdfc4498875111a) (w 0x2d0448187390006 0x42ac801f0a72 0x292410682a8803f 0x268c51d89591466)))) (q (q (q (w 0xe141bf801f1392 0x42e085b30006 0x5bc04783b2803f 0x21241f689ab028e) (w 0x40c08b885d1ad6 0x132c119817c82bb 0x148c10681a9974a 0xdfc3b6802b028e)) (q (w 0x14fc5a089030e72 0x16a4001855902ba 0x7c2c685c10b66 0x21740b741c78002) (w 0x92101c103022e 0x1ce41bf82278eda 0x80c29f8b411206 0x2a244d6809b028e))) (q (q (w 0x16cc0018559038e 0x71e00f80010b82 0x8b65d284a51525 0x940a3820d1b8a) (w 0xdfc3b5876d0056 0x14e45a089030e72 0x16cc0018559038e 0x71e00f80010b82)) (q (w 0x256a11fc0ad04a9 0x253c128c9710996 0x5ec2d8426992a6 0xe144a9894f06fe) (w 0xc1a281c70ed2 0x5ee00085c10b66 0x2d0429f810306e5 0x18043b587391206))))) (q (q (q (q (w 0x28e42b685a90b1a 0x214c52241c79476 0x240c39c876b0eda 0x8340e385391682) (w 0x76c51c8a3b0b52 0x156400f817b1346 0x42e085b30006 0x329a00fc02900c6)) (q (w 0x321c3a2417b8f52 0xa761e380ca838f 0x298215ac37f0005 0x31215dc7a90f3a) (w 0x5bc5d380170622 0x1464295847700da 0x1adc15d860309ee 0x8340a383010d0a))) (q (q (w 0x27ac2658a5c818b 0x4140628ad7058b 0x3160a3820d01d2 0x11342288ceb0219) (w 0x984176875485ef 0x3244316872300aa 0x153c084810d0d8e 0x156378874b05ee)) (q (w 0x303433d89dd0995 0x297435b82bc821b 0x20fc0be83ef139a 0x1d3409f862d04ae) (w 0x21dc46a890b0e72 0x51c18080c510de 0x31617b85a9041a 0x2bbc46a8b0100a9)))) (q (q (q (w 0x3143b687391202 0xa240c882b5021a 0xd140148559086a 0x163421785b30006) (w 0x16e425b88291032 0x7c21280010b7a 0x8340a383011b8a 0xad40d440558b52)) (q (w 0x8340a380550a46 0x26c202ac0010b66 0x153c6c5844d19d6 0x24040958aef018b) (w 0x2c7c3d087390c82 0x26bc01589a50eda 0x26742ac8435056a 0x42e089bb0b66))) (q (q (w 0x36b41bf89a4827f 0x1544dd813f16b2 0x16cc2d480030b1a 0x15600f80010b82) (w 0x7c4301879d1105 0xc440eb413f841a 0x19ec44186b70306 0x3714217813f0b46)) (q (w 0x4fe1068d6b028e 0x8c44f982d313b9 0x229209fc42f027e 0x4fc56b89eb0332) (w 0x136209fc20d1ad6 0x264c35b82d30516 0x4fc4bc89971316 0x211209fc08f085e)))))) (q (q (q (q (q (w 0x143466b893f0212 0x13dc09f86f11a0e 0x1e5c036854f08ee 0x2bbc46a88771b36) (w 0x42c08b8203000a 0x32d4480890b0206 0x43a585590e72 0xc040a984250006)) (q (w 0x10c421b820d028e 0x27cc0bd413f886a 0x8c416989f282f7 0x6a618883648333) (w 0xa2e0a386b70332 0x43414582c50aa1 0x127409f87710eda 0x16a43a58431086a))) (q (q (w 0x109421785c10b66 0x15410681471b8a 0x42dc85bd003e 0x45c26e815c821b) (w 0x1dc43b6822c827f 0x148c09f8cb50ed6 0x8340a38dc5021a 0x17042d985a90006)) (q (w 0x26da086c0550002 0x240416987390eda 0x3144d48aef0496 0x31609581430292) (w 0x1434301879d136d 0x25423b892b09ee 0x21dc3cb843900da 0x242c08581170406)))) (q (q (q (w 0xc2ac8739196a 0xaa09fc9bb084a 0x4fa0aec7710eda 0x212414189ab018a) (w 0x40c08b885d1682 0x57439c8cb51206 0x156402a810d1376 0x17042d985a90006)) (q (w 0x7c21780010b72 0x23c1fd812880ab 0x2c846c98b1f07ca 0x119415a857314a6) (w 0x16a400183450e6e 0x16cc2e089ad028e 0x10fa062c1910002 0x230c363895d0046))) (q (q (w 0x95c13680fd153a 0x294c1f2817d03ae 0x240446a837f004a 0x218c00085590e72) (w 0x13b400b84250fce 0x64439b89ad028e 0x89a07ec003068a 0x82c4ba410d8ee2)) (q (w 0x12dc14480c501fa 0x16f42dc85a90006 0x170408689ad084a 0x13b2062c0010b66) (w 0x32d4081811710ba 0x26b40a3810d018a 0x16cc001873700aa 0x7e00f80010b82))))) (q (q (q (q (w 0xad410689c90341 0x7c4d18a3b1492 0x7e00085c10b66 0x94202ac6cf0e0d) (w 0xe1400140c592a6 0x436062896281fb 0xad407e826912c5 0x7c00085c10b66)) (q (w 0x7e001801f03b6 0x18a07ec3b10361 0x28ea00fc029003e 0x3de715836501ee) (w 0x263452b857d1581 0x294209fc26d0466 0xd8409f845101ee 0x121a07bc5d5078e))) (q (q (w 0x116419f8a510d8e 0x12d4254844708f2 0x1d5c6fd87230962 0x1b404780f70eb2) (w 0xf3c1bf8b8302de 0x1ecc3e188691156 0x113402b88870f6e 0x40c08581170232)) (q (w 0x2c0443b853f0a92 0x4ac5a08aed15de 0x21cc48189011216 0xc00085590e72) (w 0x17540a98007003e 0x68664a854881ef 0xef46ff41d781d2 0x75c19f898714a2)))) (q (q (q (w 0x21240a3816f00da 0x243c52e41d79706 0x1a0c4c089cd14ae 0x89e3b687710ed6) (w 0xc742a889eb19dd 0x89c20e841f0662 0x1ac41528deb078e 0x1ca441c86170d56)) (q (w 0xa2447388f10e82 0x114c2278451000a 0x1db43b5858d0e96 0xd1c1a781170002) (w 0x248444d8aed0006 0x89e2ac854d180a 0x160406d80d70385 0x22bc3e9859900fa))) (q (q (w 0x42c00380050f6e 0xe3a06bc119022e 0x22bc3fd881303fe 0x7fa06dc5991156) (w 0x144c0e1888b1026 0x12c06d84990b02 0x11d423880d700e2 0x1dc40038029044e)) (q (w 0x45c08580010eda 0x21d445181a50006 0x12e2ac854d113e 0x114467587311581) (w 0x33cc2388105089a 0x1db43b8804b096a 0x2bb4001834f0002 0x153444f88751136))))))))) (q (q (q (q (q (q (q (w 0x15f2025c559003e 0x294454b887f0026 0x4ac0a1804b130e 0x2e0c4248d6b02a6) (w 0xc08b81d70056 0x156400f876b0206 0x407b876d0ee2 0x5ec4cb402b8baa)) (q (w 0x2f044f0404b8aa2 0x130c025864101af 0x11440d040db8ed6 0x21fc00e864082f7) (w 0x36c0bd833f14a2 0xac0b7806d011e 0x45c5c18d6b1092 0xc3a585590206))) (q (q (w 0x3dc3b8876b003e 0x1dc4261401d8002 0x36e5e08ac08057 0x36c0d0c2210c81) (w 0x1dac22880d70056 0x2754320402b8256 0x17546e2833f174a 0x29441f98a5c83af)) (q (w 0x75c113c22103ff 0x2bbc541812b0056 0x14fc595888d089a 0x1dac3b8876d003a) (w 0x7c000855901ee 0x26241bf8ba2803b 0x20f43e18e0901ef 0x45c08c805709da)))) (q (q (q (w 0x14fc2a481030216 0x2d045778b011182 0x240c480890b0256 0x156439b873910e6) (w 0x1c00f80030002 0x336a116c01d02a6 0x8d467780f11756 0x1a3c5ed82a304ca)) (q (w 0x114422a8a890136 0x2a0c0958bc1153a 0x165c2c8888d15de 0x2e24715853f1656) (w 0x27645538d690662 0x1db43b78a531546 0x156400e822d0ee2 0xc1a280010e96))) (q (q (w 0x54c003858d003e 0x133417080b4803b 0x28cc0df87d50362 0x5bc1bf808f012a) (w 0x45c4bf82170b1a 0x4ac5a0853f0206 0x156439c88731206 0x74524801f0006)) (q (w 0x28fc33c863a816b 0xc1c595844d08a2 0x25fc67782ff022e 0x2f74210841f1472) (w 0x291411083311522 0x1dac3b8876d1466 0x7c0018001016a 0x7452489c90b1a))))) (q (q (q (q (w 0x28cc10a84ec816b 0x230429f83090206 0x242c0958b4115de 0x21cc4bf89031202) (w 0x28ec3b785950e72 0x1cdc0a9801d016a 0x7c00180010ab2 0x254c2be85d6803b)) (q (w 0x14fc08885f712e2 0x156439c89031682 0x2d600e8003068a 0x25c44a9857d12b5) (w 0x6fe1a281110bee 0x1c044b2823d01e1 0x2584619868f0f76 0x114422a85970b22))) (q (q (w 0x253c4b3894d026a 0x3145e0857d0662 0x25c44a9895b12da 0x2a0c1c2812b00ae) (w 0x2cac446842715de 0x1dc43b681bf0a7e 0xc0008559016a 0x382205ac01d003e)) (q (w 0x46402b883d0f86 0x14fc2a481110216 0x2d045778b011182 0x21cc48189011216) (w 0x15643b787390072 0xe600f80030002 0xe43b480b503b5 0x343200ec003003a)))) (q (q (q (w 0x109406e813f0e82 0xbdc4d240398baa 0x68205ac4651912 0x100409a80b50f42) (w 0x11441ce80d70072 0x15642328437086a 0x11340958537084a 0x1e845d240b580ae)) (q (w 0x3162ea833f03ae 0x297452b8913168d 0x26c1f98bc1091a 0x3141108a5116ae) (w 0x1524226837f016a 0x2d0457788d51602 0x21cc48189010256 0x401485590e72))) (q (q (w 0x74217801f0006 0x27842be40b58baa 0x1f84675898d14ae 0x51c07440dd9706) (w 0x37420080f902ba 0x10d42298451073a 0x175429b842508ca 0x376226876d0ee2)) (q (w 0x2e0c3418a5b1301 0x15f44c940e98ee2 0x34244f540f19ad2 0x3a402580f112f2) (w 0x1dc43b5874b1706 0x126c2a840e98eda 0x10433f89c283af 0x17945498abd19de)))))) (q (q (q (q (q (w 0x5540098d6919a6 0xfcc45241558442 0x30cc3dd802310fe 0x75c0aa845708aa) (w 0x51c0a4815d01f2 0x7fc11080c50286 0x228c44d8b4101ba 0x10943a585590a9a)) (q (w 0x1dac2ea84b70a6e 0x1644226876d0ee2 0x89c06240dd81d2 0x374095802b01d3) (w 0xae3b68771089a 0x3763b886250d05 0x12a0aac19913d5 0xf741e2404b81e2))) (q (q (w 0x154419886b7083e 0x12c0c88bbb0ed6 0x884082815519a6 0x1d2c232843501ba) (w 0x1db43b8876b085e 0x29441778a5c81bb 0x1dac0db855082bb 0x21fc0098d688323)) (q (w 0x2ecc69040139526 0x5240c880130136 0x57411080c50286 0x152444d8b4101ba) (w 0x1dac3b8876d0056 0x1d2c0148559016a 0x7c00183450002 0x7429b842f0b1a)))) (q (q (q (w 0xae5cf8c888027 0x19045eb81350fd5 0xe406b85910802 0x11441ce802b0f42) (w 0x119421b84350ffe 0x175425b8537084a 0x152402b844d0256 0xbf426440398ab2)) (q (w 0x157c63783b10cea 0x269463585c70b96 0x4bc15d89cf0d1e 0x256c52e898114a2) (w 0x329a05aca61139a 0x2b5c09789cf0576 0x3764b8899713e6 0x25320c8c2b11b9d))) (q (q (w 0x3c42be89b5025e 0x1cdc05a80dd0322 0xa05ac12b0baa 0xafc41840dd8b06) (w 0x37ec15e86cf0e86 0xf741f187590eae 0x3741b080d7078e 0x405a8115027e)) (q (w 0x175425b84250b1a 0x152458088730256 0x156439c890115de 0x1ad422a8428816b) (w 0x253c6a18967026a 0x1e841988bc10d1e 0x25c44b68961021a 0x15c09585d5084a))))) (q (q (q (q (w 0x2c2c15d84a481e3 0x4fe2ea8ad71376 0x64119817d0165 0x160c1c280f08033) (w 0x259a059c5590a92 0x214413683db025e 0x1d0c1e382ad06c2 0x1d4c3ac82e90586)) (q (w 0x134426d8de30e16 0x16440598c990bce 0x15c15a8039016a 0x235458083bf0a92) (w 0x24240958b4115de 0x1ce443989031202 0x7c00180010ab2 0x4c00e84b7084a))) (q (q (w 0x254c2be894c8073 0x368c4b840b392e2 0xc21a8385016b 0x9b44ae89668323) (w 0x95414d419984ae 0x2f3c3628199006e 0x1a3c29288470c1a 0x256c05a88db0662)) (q (w 0x227c4b8896d12c2 0xd142ac854d070a 0x236c5e08352836f 0x1efc2a4881f113e) (w 0x10f409a813901e2 0x2d44a785910c1a 0xa42ac810d0166 0x4ac2ea84b7084a)))) (q (q (q (w 0xc3b581b701ba 0xe43b8876d0322 0x7c00e80130002 0x22d2009c003070a) (w 0x5dc041887b19d6 0x20f45ae80ef0b3a 0x1e5c09a812b02a6 0xac05b858f0b2a)) (q (w 0x10d42288573056a 0x109439b8465086e 0x2d04009801d0a6e 0x152402b844d1206) (w 0x156439c890115de 0x35a2015c01f10e6 0x2b0455e898d042a 0xe606b8bc114ae))) (q (q (w 0x2a4c4c3879f1a11 0x2092059ca51152e 0x32c6be8df507de 0x7b425589a5016b) (w 0x24dc6378121023a 0x14a428b851d09da 0x1a3c2f1848b03ba 0x294c52e8981109a)) (q (w 0x26c5d9844d085e 0x265c08e888281e3 0x7742768d690082 0x37d424584f70bc6) (w 0x26c198868f0546 0xaf415f8aea821b 0xf741f18c770eb2 0x20dc06589b7078e))))))) (q (q (q (q (q (q (w 0x13b4090811d114a 0xa240868993042a 0x2a8a086c09b1766 0x163c5538e2b1ad2) (w 0x26c5d980f1021a 0x1cdc01c84550166 0x12dc212842f0ab2 0x8c12a4039889a)) (q (w 0x33bc3e1889516de 0x145c132849d0dde 0x2a7424582a108aa 0x2f04347809b0546) (w 0x35ec54481350662 0x2a9c0128a531546 0xe4603859113b2 0x16341a2874b0ab2))) (q (q (w 0x4ac25b8425085e 0x22d2012c057089a 0x48408e8759053a 0x8542f384ed09b6) (w 0x295c54e898d0b1e 0x2f0454e40399782 0x9464c8039180e 0x152402b802b06fe)) (q (w 0x2bbc46a8b011182 0x2404485812b1682 0x1cdc39c88731206 0x7c00180010ab2) (w 0x4c00e84b7084a 0xf7416d82bc804b 0x994677841b0e92 0x26c3478bdb0546)))) (q (q (q (w 0x1cc466d84351512 0x2a9c5298aa30662 0x1dc43b6876f13b2 0x43a580250ed6) (w 0x96009801d0b1a 0x2dc2c78bd706a9 0x15243ff844d08a2 0x1dbc4b1402b8ab2)) (q (w 0x2de39c8039870a 0x109421b84350055 0x1e7c20d402b896e 0x32646778aa30662) (w 0x2f041f28a9d1736 0x2a9c529812f135a 0x3c6095896313b2 0x1e7c00c8c131355))) (q (q (w 0x2a4c528812f0662 0x4ac4b08a97130e 0x77427b85e28033 0x1a3c6b486b5092a) (w 0x254c4a6896d14ca 0x160c2c6838512e2 0x113407885950032 0xdfc46a8a830a92)) (q (w 0x242c460802b1602 0x405b890115de 0x4c39b85770ab2 0xc00f801d004a) (w 0x106467787aa8033 0xf1c1858b9b083e 0x178c3ac870b03ba 0x179c06b84d109b6))))) (q (q (q (q (w 0x6437880dd1932 0x1cdc1bf80f10b1e 0x235425b84250e96 0xefc48588c11602) (w 0x152402b812b1212 0x2404577802b1506 0x942ac8003016e 0x400f801d0026)) (q (w 0x400980250072 0x1cc461640138006 0x4c524801d08ca 0x98440d8c328033) (w 0x18242c8853b004b 0x115408a8d5714ea 0x19fc3448a3f147a 0x15242268057091a))) (q (q (w 0x240457788d51602 0x29143b6873910e6 0x15642ea856d05de 0x10bc00f80010052) (w 0x26c00e84b7084a 0xae00980191472 0x29246768d091489 0x12fc31d40399466)) (q (w 0x19fc432826f099e 0x113451c8a3f0bce 0x27b41768de4816f 0x2dc22a8d5714ea) (w 0x47445380390de2 0x28cc10a84ed0242 0x2c042a4805706fe 0x24040958aef11aa)))) (q (q (q (w 0x165439c887312fe 0xac51d876f0b1e 0xa42ac87370032 0x7c00180010e96) (w 0x4c00e84b7084a 0x4e001801303b6 0x36c06b81a10985 0x114407440198ed6)) (q (w 0x11341bf876d0032 0x2a0c2a487390256 0x22345a08aef1206 0x7c00180010ab2) (w 0x1c940dd88348033 0x1ffc41d82951bf6 0x2c0408585390862 0x2bbc2a48057000a))) (q (q (w 0x31200ec5590a7a 0x744c3821706fe 0x221c2a48057137e 0x21cc480812b15de) (w 0x1c00f80010e72 0x14f408b8103070a 0xc00985590032 0x12c39886828057)) (q (w 0x2cc21a810502aa 0x1dc43b68b831092 0x10bc08181170056 0x1d2c00c85390a7a) (w 0x156400180130002 0x45c07b84ec8033 0x32d408d812b0206 0xae001873710e6)))))) (q (q (q (q (q (w 0x2f3c44a85170ddd 0x33bc20d83dd057a 0x26c34782a104ca 0x2f0454e84511512) (w 0x22340958aef0a92 0x35a45c4853d13b6 0x2a8c4ec8aa70662 0x1dc43b6876f14a6)) (q (w 0x156400c802b0ed6 0xc1a280010e96 0x6fa00cc013003e 0x3264288404b86fe) (w 0x7b426884b31a26 0x12c4b185df0bb6 0x26fc436888b003a 0x14e42a48057000a))) (q (q (w 0x2bbc46a8b011182 0x2404485812b1682 0x1ce44398cb51206 0xe14003801f0002) (w 0x642ac80030026 0x664304828e8097 0x350c36289650d56 0x258434788470e02)) (q (w 0x15245e0896708a2 0x4ac57788d504fe 0x14f44ed888d1126 0x25b44b18331037e) (w 0x1dc43b6876f0b62 0x400c804b0ed6 0x4c1c2801f068a 0x5c200cc5590006)))) (q (q (q (w 0x28e4015804b842e 0x152402b89bf003a 0x45c5a08aef12fe 0x240c480812b0206) (w 0x439c8873196a 0x644ac8007003e 0x15640018013070a 0x28fc33c87de803b)) (q (w 0x28e42a48451089a 0xc1c446884715de 0xeec1d68cef0a7a 0x25fc210841f022e) (w 0xe451d82210662 0x1db43b78a33148a 0x256400e876b0ee2 0xe1400c89c91492))) (q (q (w 0xc00085590026 0x60148063003e 0x10d414a87c30059 0xdc40004013886e) (w 0xf1c0ef40018006 0x2c0464887551572 0x1a9439c890111aa 0x2001c6a30d42)) (q (w 0x660008a2719f2 0x95c13686291571 0x184200ec6a30d42 0x2ae46758aad086a) (w 0x1a8c350869f1922 0x7e01480011416 0x4ac46a801d06cd 0x156439c88731202))))) (q (q (w 0xae01480011416 0x21245688003151d 0x2a7c34d8217088a 0x26ca001c98f13ca) (w 0xc0de85b517c2 0x44408b8969131e 0x282c56687370206 0x1ca419d8a410052)) (w 0x1ce448186a30d4a 0x16a400085590032 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121041000),(1,576527279737004053),(2,1842008535035191302),(3,548888),(5,1153061708514468047),(6,5172393296668825182825018793918518),(9,567612091668746423928229493552451414016006),(10,981897982156111924),(11,98966516703367),(12,8121024564),(13,77380661164111952570761376),(14,13208693008427788361832),(15,108211995829103131991277641),(16,869299743725289634),(18,17614096554156082120619037040904036358),(20,8121024553),(21,824229108674003038),(23,4685909879624235917343),(24,130868728892618215167950853),(26,8301940157310452310151),(27,1044931881915957381),(37,68009493705635181274251412),(40,1071983720276615337),(42,911162559226249511320072618031),(44,5192928266292470768899918767857816),(45,128450951049373550557331463),(47,1035925232752582793),(48,113263121064073),(49,1376296),(63,1148554809076883646),(64,5030552625516973389041000359534712),(66,7969898763983680381063),(69,8560081976655388745861),(70,62871559003799854209179781),(82,3166850113202627131669033295454382120826470417),(85,1843241),(88,4462669916623847844076646281920645),(89,60452526669340693034958876),(90,8560113501852444860551),(92,887303695062114436),(97,1148550411634647238),(99,7121298991500185829533),(100,53199193144132843315724369),(101,855784545856987271),(103,3468402265405316653076),(104,15385052988466640126029),(105,4605278129172223807062872598278588722674384940),(106,614088385706306278547459874936),(108,76168562324351764637745182),(111,6235720160275651002503),(112,136351657132073),(113,316951037621258201802096492582),(114,6494006103054195196039),(115,3579091737046694469654),(117,227055459966998),(121,42374274372402249739397722304966475924),(122,574465840824801729019882274969),(124,130868175467782954218061843),(126,626464157218677832465591206028),(131,1540282755513049095),(132,76775645023141753464930473),(135,1040432130579226777),(137,11274821685),(147,846776247090651269),(159,623989788998452445540180819998),(166,5192928284428313670220789434302621),(167,77380661380311127124451497),(174,557132262127893157295816245312),(180,138550545686583),(182,138550680387705),(189,31435871762646291093946376),(190,869295344537821334),(194,3914970570949589667402261145559195),(195,810731503931105332),(198,8302016706409154158738),(199,77078356138407532741238946),(201,1085469776657326242),(202,139104864895076),(210,3547423),(212,824253300681728150),(220,136351522684969),(227,3914975523314209718730675329409179),(230,138550679904321),(231,5172640919436952383953338451075222),(233,4722803376018327773213),(234,2596462900193605457090606491222064),(236,633883637721648075729028767897),(239,127006345191593),(248,4503239674595355770091976715829395),(257,46246947236024008235532309),(273,9335065917328345809041),(274,21270224078386015904499766872292966448),(276,62870599741582824055120008),(277,9445746396616225054880),(279,140204444623079),(284,13134550210374361489413),(287,68915413289080658307686532),(294,32071438917219038555359323304420868228),(295,1026919682631073957),(297,1026919682362613892),(298,1026919682631049348),(300,17614360255191490719705165482711916583),(301,136349642825769),(304,10846928735012546469894),(305,15089896044747857125382),(312,126034354072509867390173237),(313,1071984270166646959),(315,819750800968704134),(316,36557684859612731954942076035150356628),(317,1035927981531652230),(319,3481957),(320,2150183033198643116711202311913476),(322,138550680207383),(323,9445881514498435940416),(324,262472305979671133941301526556),(330,262470492037462823644113813510),(331,1843368),(339,8560262138234817019975),(340,626465669076960151850127188121),(341,7969754636150751002757),(345,1144019871287582878),(348,972869339471618183),(350,102266259734690),(352,911162558709727164257830248496),(355,9150292209824074612856),(356,33853944744784538091667493),(357,1148557008301383839),(358,129359047465727611898200076),(366,5192928284426542530560093483966616),(371,33249297426095926753697845),(372,14093889002891697856559),(373,4722803382067185057812),(375,8892344063958235553945),(378,14905446628856040955950),(381,8892235959972979155080),(397,5030572427117177516946135622762616),(402,1085473625552068770),(406,99135754595086069412732996),(411,5192923328738372621993826374189200),(414,487325560224952354817216188726437334679653),(417,138551350992951),(420,1032544755960121347877407989797),(436,5192928284428129117191315299475606),(451,11275280449),(454,864790092622331959),(457,544759509646406076895413289100),(467,1153060608666992733),(468,596741507091464576815783280772),(469,77378373745326066140283042),(471,4868365156464516008258654713487513),(472,1139514621251829917),(479,3481969),(481,864795044384989340),(484,14610298723676822274079),(485,4259616578594857141790073091914923799635935276),(495,869299742987010207),(496,1148524020670759074),(500,7969862721992052097160),(505,8892344063958369771673),(510,86871620378757),(514,2854842513307583069908455193471538873542910088),(529,138550545940601),(533,108312969494662),(534,896305396087570564),(537,792726454156722215),(544,7969898751339095335045),(546,347130055658815803393863585041862202990745),(548,16913072217),(549,125358017388676),(559,113263121064070),(560,126457260597382),(561,126457663250566),(573,1148550411634647206),(586,71637415128356456089854150),(590,15053020595190753755202),(596,107606942200102012205072461),(598,15302303844),(604,98966248038465),(607,1144046262788145329),(610,125359158239381),(613,76472859994753809337565343),(620,6752283041383941660825),(623,138550545940501),(624,129661352860747545828704270),(626,633902075796053850299794063534),(630,74961665718648338935627924),(633,5192893614550836934599659501068438),(637,15237582624165078884425),(640,262470492037476332790507159556),(656,9445602261084432236694),(662,39881383643391652943156546327947608200),(664,1531279404817907789),(665,1144013269855313945),(666,63639386761100925068469608393353134146),(675,8301940149613803806870),(689,12618144960199757389849),(692,8560104494653659881605),(702,76472859994753809337565341),(706,15385134048311526514714),(718,972865490711134341),(722,66497856775238581576958099),(723,139654889455711),(725,77380144848953015792959657),(727,1035932380182200488),(737,1144014369366941749),(744,9445881506804203503774),(748,844352487453392592332927991881),(752,99135754568064471581401156),(755,2150187984958800258232302042628102),(758,42373706459991562006666946836161552520),(762,1080962876816883733),(763,98966516727829),(764,1080963976731164695),(780,631425893485956111452408717448),(781,6235720159176139391109),(784,1121527164670107745),(785,56494339979132717992911096252432031750),(792,12281241623),(793,972861642218053641),(799,9408924972660920205478),(800,633901771793472790146952986774),(822,139101106634816),(823,1121527164602982497),(824,1035927980457377815),(825,633901773564580930594388123824),(829,138553767559237),(832,1135013221251596318),(843,13208440776058035019846),(846,252563344724350999821138575364),(857,1639370194458083372),(859,1085493417432424617),(863,1080994217999302828),(864,76171182140357687318487176),(865,1135037413527748780),(874,13503521126143398363182),(885,1080995317645164718),(886,1144046262788145326),(887,1144045712428351662),(894,1135017066924613713),(896,4706086065340196616688798272528408),(897,138550679904309),(907,8301940157311056339097),(916,229256362475570),(925,4685981958111477964862),(935,9297848146915528572982),(943,1540300898462081103),(961,14093889002893577035807),(968,1540279455971729415),(973,70126220834231088076603526),(985,1751936540138848260),(986,106390194929467784755159071),(988,972865490711109768),(989,1787965337157812228),(990,15237249312708716838931),(991,1823994134176776196),(993,1842008532686258180),(995,194069977038868),(996,1643872141999194156),(997,3547445),(998,227059285344344),(999,124825649438156246720233486),(1002,1139540463197888669),(1003,1040433780048076967),(1004,138549069545495),(1005,3189150858733424164177580376726053472253952017),(1006,9297983264800424214660),(1007,71939646596761015184359593),(1010,9445602264932722991264),(1017,124524082223690521447628832),(1019,103668635803040358059900936),(1020,3547417),(1022,188022796787734),(1024,3350811),(1026,3547421),(1027,3383583),(1028,9445602263832338882705),(1030,77380144655277889642840224),(1031,869296994543542434),(1032,16979361844),(1033,3350817),(1035,9297983271398567780501),(1038,77378373754334914192621728),(1040,3350823),(1041,16710443045),(1042,105015844151461),(1045,14942340130748496445506),(1049,38386973837475527985987606),(1050,15237560095721850101786),(1051,869295344739147911),(1057,3416373),(1059,77380144857960215047700649),(1060,8301940149613870915732),(1061,3547447),(1066,186922882850869),(1069,14610298741271156064322),(1071,3547457),(1075,139654956302388),(1077,140200014823583),(1082,3481929),(1084,103669226409639227658108981),(1085,1026900988382969956),(1086,77378373745326065200660625),(1087,900800198816596040),(1089,138548264091780),(1091,8301940149613401129108),(1095,188025011970118),(1096,1612345298226061350),(1098,77380144857947019029061768),(1100,250092300385911634847986851862),(1102,1148557009375518910),(1104,9187383865151929393300),(1106,1080944183911415920),(1108,77379554463061318557016224),(1110,1153061707776057478),(1112,819738703185747992),(1113,188029844250712),(1114,1035908187637710950),(1128,31435318297265438485676052),(1129,196269000294468),(1130,3383655),(1132,3449191),(1133,3481959),(1137,572010483688054813),(1140,1540282755513049113),(1141,139100435546166),(1142,4686017983608820858902),(1143,463926291855605782),(1147,99136086627472196929921094),(1150,1134992872366907445),(1151,1117012568181407864),(1154,107598235332395619991330857),(1155,4722803376017522294813),(1159,5192923329041194566386265514852509),(1160,9150409303414520447096),(1162,8523422693281852891271),(1163,3969686470582679748221268326546125840978395172),(1164,31133566534280437654290505),(1170,9408978994412750372918),(1175,72846082639502610793832584),(1176,5903665252851260727429),(1180,1085494515534733448),(1181,100067638714433),(1185,77380144857966262361653417),(1205,3969979134355033190765393884673595603453288516),(1218,77380661380311127124476073),(1229,123625209237920110642372614),(1231,9408839369072419717160),(1235,38689205319405180285083677),(1247,16322454054790491575328774),(1249,77379812613877415105822880),(1251,4685981958109867065366),(1256,871548175221081539510446325777),(1257,38690312137560403552239638),(1259,8458675967281456266927013980905520),(1261,544987238132531220),(1263,70126110225834137407889544),(1265,1035953266741813289),(1267,9408852893622244491421),(1268,9150490359409638965264),(1270,15053020599040051101762),(1272,107598235332395619655786537),(1274,1030043493346199633567796625481),(1294,4706053878899433496267874852995204),(1306,1589827299820945481),(1307,8855464075059792781364),(1319,9372026978707803414633),(1331,8855464076159304409142),(1332,9445818463007429492817),(1333,9371972920119112179817),(1335,8412616104406569263134),(1336,1080990362527146057),(1337,1080989268317249641),(1338,7748766872353378643851472991404070),(1339,8412616117600708796470),(1340,9445881514498435940514),(1341,1135039062794510441),(1343,12654961887705280823366),(1345,188024609292310),(1347,1080990362527146085),(1379,2150158270166432550494117516427270),(1392,1540287703919870025),(1393,1540287703919820879),(1394,8855473083358559150134),(1395,210562785673238),(1396,5192923328738667914020240177209492),(1397,314470321470415540720478142508),(1398,3416421),(1399,3383639),(1400,2810185),(1401,7564052382712138514580),(1403,8412616116501197168692),(1404,115457101795693092269465662),(1405,1135032463845695593),(1406,9408924972107942928520),(1407,1148522920622260386),(1408,3383679),(1410,1067452075250319412),(1411,1482872),(1412,141303955062848),(1415,13208364209916567396422),(1416,16040517807),(1417,977347096280104984),(1418,2039860),(1419,12080578612),(1420,188026622558296),(1421,9150310206077084893214),(1422,141304358969408),(1425,2892119),(1426,38690312137562053356797984),(1427,188572150300692),(1428,423386748182626324),(1433,141295700869184),(1434,2941271),(1435,1153061708514517182),(1436,1720445434923434075),(1437,1148518521434792086),(1438,1153058408301666473),(1439,140200014766230),(1440,3416405),(1441,2892117),(1442,29319919527915765629190164),(1444,103668968123693699798007840),(1445,38689205319407381657468960),(1446,1044962120432017577),(1447,21269615559049534883946869228933873696),(1449,27807802878564067291856908),(1450,103064505213886385210654752),(1455,106390195064580722184093776),(1456,1080995317645303982),(1457,106389936675054052161626144),(1459,77380144799410671112683673),(1461,1148544911525994671),(1463,9445872508951536042172),(1464,262470492037476332793191841836),(1465,16979525684),(1466,106390195064589518612693065),(1467,9445818439365111021737),(1468,846776247359185044),(1469,633902378470253129724186722479),(1474,316951037953344632224653967430),(1475,316951037953344632224653967433),(1477,70126110225834137407783044),(1478,9445881489758954578080),(1479,1116972980930379896),(1480,9445872508949925167261),(1481,2793781),(1482,12581165904211053658180),(1483,31435797993684394429415444),(1484,103065648925529754084966432),(1485,855784546259771542),(1486,140754602614959),(1488,6641553030194527731764),(1491,127554691555464),(1494,5172611194367829774781917111812148),(1495,14093889002891899527230),(1496,7121159368915345899656),(1498,77380587593335931865440432),(1499,9150665995397530320961),(1500,1819512527466643500),(1503,42374010718411283269738077724578283656),(1504,127005875314838),(1505,812122821762973238486863740936),(1506,42374010718423070628583765729854226568),(1507,42374010715938123606365895461245681800),(1508,8892375573760652378248),(1509,9408663730892553052313),(1510,9445818439365110866080),(1511,77380587593332631719485609),(1512,194070111256598),(1513,38689205319405182097031190),(1514,229254080528404),(1517,8892235973167320187016),(1518,9445872482559699689625),(1519,869298093920936096),(1520,140200014766233),(1521,247610980104290664207699984388),(1522,7969754636151019479173),(1523,1148557009174143198),(1524,72845455238512379174199438),(1525,3449175),(1526,3137879),(1528,3449161),(1529,21269757543346214365297005674463756296),(1531,871548476862227118710610714641),(1532,106115154305174),(1533,1540300898059354182),(1534,1540282755513458767),(1537,77379554481080115246923921),(1538,3514711),(1539,1531277205525930013),(1540,107598124629397786098835497),(1541,462801633332184017381191570540257448730630),(1543,103065648925530853865095200),(1544,272378244514564324466952290326),(1545,9445602257235269116061),(1546,104465886863513),(1547,74961665678112093797253265),(1548,1531279404817907785),(1549,98966515687445),(1551,1117018059497611305),(1552,1153027620096827559),(1554,1531277205525733396),(1555,9445818464107210014801),(1556,633901471333153050184327233708),(1561,14610298737421724516418),(1563,141304358969456),(1564,141303955308656),(1565,180875568906260),(1566,66497856775238581375606917),(1567,14093889002891697963059),(1568,1531277205526126660),(1569,38689205319407381657157652),(1570,7121289989798958989471),(1571,106390195037559124553629725),(1572,1153061708312879287),(1573,896286151345405972),(1574,187473041489942),(1576,316941969976567251741429727254),(1577,9408978994411810865312),(1578,8523260544995784310824),(1580,140200686051478),(1581,138550679445557),(1582,1153058409375408281),(1583,75263048623324056102576276),(1584,115457138711697588155244575),(1586,16710443033),(1587,7748766872050519959116362566647870),(1592,2150128559605231334346751075393563),(1593,16643981364),(1594,1148557008100139191),(1595,14093889002891697938463),(1596,3137895),(1597,633897844481704544924962390160),(1598,1531279404549349396),(1599,77078356066349937293803673),(1600,1144050652847792159),(1601,423388948413464596),(1602,869298644079460514),(1603,869298643609600157),(1605,1135039057156775977),(1606,2941269),(1607,13356163207),(1608,13208364209916567371849),(1611,100066162565253),(1612,63477898354499234048791791603186196574),(1616,77380661380287484403196064),(1618,77378373722804218773110941),(1619,77380144655275139454468253),(1620,77380587521266241387438240),(1621,113263121064087),(1624,140200686051494),(1625,13208364209916567396390),(1626,576527279736979476),(1627,31435318265738591692029960),(1628,314470925933212749247080038431),(1630,262472608211071987802104184836),(1631,127558852092039),(1633,812122821762932697843544236040),(1634,1153061707239055519),(1635,13208364209916567396425),(1636,812120101089506725772176728081),(1637,1153061707239137463),(1638,38552257027463477718431273704848826504),(1640,1080989263015518249),(1641,77378373745326065670439072),(1642,12282282047),(1643,13208337187768711176199),(1644,1148518521837469846),(1645,9371972933313453039716),(1647,316951037953259055583450095638),(1649,2596462899286689726949350430982182),(1650,188022797180950),(1652,13134568226422474448964),(1653,1040457421293019305),(1654,1157525167309062198),(1655,1139516821281816738),(1656,1135011022027219100),(1657,13134550210374026240036),(1665,1148556456263868446),(1669,106115557138606),(1672,1135012667871666273),(1676,9445881505702342918306),(1677,9335169515514481582200),(1678,9408924972108614082722),(1679,9150670547930928717944),(1680,77380587377132908953485472),(1681,12282150951),(1682,125731864331660682236395552),(1683,1135037413527748773),(1685,1135039056150536257),(1686,1135039060378656865),(1688,104465886994601),(1690,122608969900183),(1691,1860043277463175241),(1694,1121528813937426625),(1695,77379554490087314904653984),(1696,77379554463060768935116959),(1697,77380144848956865694474416),(1699,911162558709718157058575302673),(1700,15975623494759893843988),(1703,7969898762884168753285),(1704,995347200601145364),(1705,38689205319407381657157654),(1706,1153058409375604889),(1707,115457138711699237825658942),(1708,8855464068462723014696),(1710,9408978994412750389408),(1711,1148557009173881022),(1712,1878054376833458205),(1713,5801001907481576369783034735730710),(1715,3579091737045083799572),(1716,9335137974922383736992),(1717,6752269527285920596103),(1718,5571353611107091849236),(1719,32644834507279763644121108),(1721,9445602261084499345567),(1722,1540297599322873887),(1723,8560194582591139020881),(1726,8560113501852780404871),(1727,9371702663459204046949),(1728,1121523316177100897),(1729,1585336894332870685),(1730,99516003680280),(1731,38689205310397979553931286),(1732,38689205310397981164560413),(1733,1540287703315718166),(1735,1031427680908943508),(1736,1153061708514517214),(1738,972885831676248197),(1740,9187491964736656031892),(1742,7969862720892540469396),(1743,1121523865665151129),(1745,139098422280216),(1746,1044928033423687717),(1748,8560081976655523029127),(1749,58337607564905675761115289),(1752,1148541614803345562),(1753,106115154436265),(1754,1044962120566096006),(1755,139648580722783),(1756,13134550210374361751588),(1757,9408884439712303276198),(1758,72846340934460285912645768),(1759,7969898756287098986646),(1760,8560329682331811217544),(1762,8301940149613870915734),(1764,100616656568455),(1765,1044931881915940873),(1767,106115154411670),(1770,8560104498502420471974),(1771,5172638443557316751253578446143660),(1773,1135039056150732897),(1774,711654512695975969),(1776,1148544911525994665),(1777,111225898279994892218916935),(1779,1013420427815624854),(1780,11364045558875070693396),(1783,138549069095007),(1785,74959193782878819228614776),(1786,8560113505701406646407),(1787,123315119627687931564097602),(1788,628942455813101224312129699972),(1789,67798375982450341819159346552366448702),(1791,9445602263833748177055),(1792,4649061444515789193240),(1810,734156016010969188),(1812,9297875169613139984516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bb400f88b306cd 0xcec520801d15de 0x1a8c35289030e52 0x1ce448088d50032) (w 0x40148a0b0ab2 0x2b443c385fc803f 0x26cc38285c109ee 0xbbc2b68717158a)) (q (w 0xb62d486a10d3e 0x16d4568886b1365 0xe144b440398b66 0xe454f802d016f) (w 0x32d429f858d085e 0x235400e8acd0006 0xcec52080291416 0xefc35186a50e52))) (q (q (w 0x240c5a089011212 0x2a3c2ac80190e72 0x29040158001003e 0x1ce448187290676) (w 0x6435186a50ab2 0x85c22240038002 0xc74643401d8b46 0xae6698ca5003f)) (q (w 0xdfc00c402d842a 0x26cc2658acc8073 0x27942d985c1153e 0x2b4463a8acc818b) (w 0x16a401c8a59018a 0xdc452080291416 0x3362062c0010032 0x88405b40d781e6)))) (q (q (q (w 0x2b345628a9f1ad2 0x2de4f2876d0ede 0x296405b83851c01 0xc1b88a410072) (w 0x16206dc0010032 0x2b345628c53031e 0xf9c06d800d0ef2 0xe452c80b715a2)) (q (w 0xa450589e5018a 0xdc452080030ed6 0x2242000c0010032 0x36d2001cd8b166a) (w 0x2c1c58b400d8cfa 0x15ac59e40198002 0x85c2b781728053 0x2de6db8aa88073))) (q (q (w 0x2bfa062c42f0915 0x36e1b1829905a2 0x5240a1872b1105 0x3a62ec8c1881bb) (w 0x1f1a078cdb31909 0x2e3a079cd830b2a 0x29c5a940f79b92 0x14fa082c5970876)) (q (w 0x1e34014410d852a 0x46e03082a0822b 0x2e3a0aac5711b7d 0xa820b8c141028a) (w 0x9f4185831913d2 0x49c5bc824c8323 0x1b423a4127876a 0x1a3c19082a28333))))) (q (q (q (q (w 0x16d40f78d528343 0x30642858b98836f 0x6f606888ba8377 0x1b3c1ae826313d9) (w 0x1d6461f8d570d9a 0x5bc0478b8e837f 0x128c2e940df81be 0x14942fe844b09d2)) (q (w 0x75e3ce82ef07e6 0xbbc0eb85a10895 0x19fc22e89de83af 0x7fe33f8abe83b7) (w 0x89e34687a30e7d 0x8b604780831105 0x127c271844b0921 0x20c006424d9716))) (q (q (w 0x98e37b847084a3 0x3062134c8d30c29 0x2d0c5ba42839686 0xa3e18c8cb88517) (w 0x331a14ac257053d 0x1b14613429d966a 0xa962288cc708e2 0x2be2134c43b04d1)) (q (w 0x18a2156cd8b17da 0x95212ec6cb04ba 0xac6167800d001e 0x23bc00182350529) (w 0xa7c15882a08007 0xac65ca8538852b 0x178215ac723122d 0xb1627d82bb90de)))) (q (q (q (w 0x301446d892118cd 0x16f43688549113e 0x182407442d388aa 0x89e2b7822681d3) (w 0x2b5210dc21b0055 0x1aac15842e18662 0x235421a8609054a 0x30644498875111a)) (q (w 0x88429288a8854b 0xa158c2ef07e6 0x114455a867b0332 0x2a5c6c5889f10ea) (w 0xbde2b88b3c8333 0x562cd85a10029 0x23bc44d8b410691 0x182421a85571b16))) (q (q (w 0xc260008ada8603 0xe202ac30d00a9 0x265c10b8be501ba 0xe62b78103022e) (w 0x9b4128c2510529 0x11941808ac10cfa 0x169c66f4301868a 0xc0454b87171376)) (q (w 0x11345c2430195be 0x26c44385c113be 0xb9c54b80d90d22 0x4ac5e08ac10d8e) (w 0x17541b58a490602 0x2b02180c56f15be 0x15346c585a7021e 0xc3621a82711136)))))) (q (q (q (q (q (w 0x355c11a8dc11581 0x30143e5892106a2 0x169c1e9854d1146 0x1a4438b809b1376) (w 0xe456f830d152e 0x38a186c36b1492 0x3642e083d31a46 0x2f0456086c705ce)) (q (w 0xdac524830d0256 0x1c943918adf0baa 0x19ea06cc0190602 0x1c8c06e8b971b8a) (w 0xd2c1a683011492 0x85c2b78be506d6 0x514714430191fa 0x6418080d8828b))) (q (q (w 0x1244271846281b3 0x1b1431d4301891a 0x16f422a8c10861b 0xc461be8970861f) (w 0x2b5c3b5801901b2 0x2ad4184878d0f46 0x18e425f82a081b3 0xc4e5a6826d08b6)) (q (w 0x5240a1842b054d 0x23641b3829f0d2e 0x355c671891d04ae 0xa9e04d86090d8e) (w 0xc56150845b097d 0xf4c15383131581 0x2b7c38b89bb0b4e 0xa9e04d869115ae)))) (q (q (q (w 0x316a189c0671105 0x1dac2248971054e 0x156c2a987a30f1a 0x6418480d9156a) (w 0x27bc0f880de81b3 0x5bc1498366854f 0x92c221861c8527 0x17ac0f843218d12)) (q (w 0x27bc0b980df0be6 0x40c088896f040e 0x36136800c81bf 0xab20f8cbe51105) (w 0xd8464883c70e46 0x271c44f825711b6 0xc22103c6c71b16 0x265206cc0d90e5a))) (q (q (w 0x12e08181170096 0x95c1368891157d 0xcfe10988a0855b 0x1d6426a82f316e1) (w 0x164c2c788330392 0x694490839f0736 0xbc0db81ef07a6 0x15344dd88a3180a)) (q (w 0x16cc540812b028e 0x1344df8bd48683 0x2b840cc817b1136 0x13655a8465086a) (w 0x8040268155152d 0x16cc0a9802f1376 0xa7614e8ae0809b 0x4741a3cc8f0859))))) (q (q (q (q (w 0x26c0ba89df0242 0x2bac14e8a970ae2 0x265c026839f0736 0x27cc2ca85930b1e) (w 0x16cc1ab8ab51502 0xa7608b80f2809b 0x5d40818c4b13bd 0x246454b85710136)) (q (w 0xd045e08ac1009a 0x1ebc56f868d0b66 0x2a9c1ff876b0032 0xd261848ab501b2) (w 0x143c54b833f1291 0x48445c85e30a12 0x269c2a6899715de 0x26ec3a785b503de))) (q (q (w 0xd5c09581470286 0x335c3da89be867f 0x235445f853f0a9e 0x21bc43a8b4115de) (w 0x142422888f710e2 0x12421a5c609086a 0x118c12684e31b2a 0x26c0ba89df191e)) (q (w 0xd2c54b86910ae2 0x30dc19f8bc11582 0x1dac00c83570692 0x54c55a80d9154e) (w 0xdac00c433f8612 0x6419f8c5a8693 0x1784578854c867f 0x143dd89ed10b6)))) (q (q (q (w 0xd4e2c9810b0232 0x2524226850f18a1 0x7741098b8b0b6a 0x317c4508c971376) (w 0x26c2b886910256 0x277c090831286ab 0x15c4348835501f6 0xd2452443558136)) (q (w 0x10d45938ae086e7 0x142422888d0871f 0xdf400c439d886a 0xcfe19f89710747) (w 0xcfa1d2c2010c35 0x2a9a19fc3090e5a 0x36606c833f0aaa 0x6ae13c81d10355))) (q (q (w 0xc9c20a81850359 0x321c1328036830b 0xec0c241ad882a 0xee0d681ab0832) (w 0x31e1f280c70351 0x6160008b0915b5 0x85418d41d181b2 0x269c33f89950ae6)) (q (w 0x24444dc80370b6a 0x9e613685d5028e 0x252219fc0d914c1 0x2dd45fb858d187a) (w 0x1cf42b881ad152e 0x1d3c4dd8be50242 0x1dac1ab8143028e 0x16cc3d28ad713e6))))))) (q (q (q (q (q (q (w 0x13c60541ad842a 0x2ad41628bc308e2 0x21d444d8b410cf6 0xece2848465113e) (w 0xf1656b80190e5a 0xf1454b872d06a9 0x22e46038997035a 0x153444d8aef1682)) (q (w 0x1c3b580190256 0xc2419f87a515ae 0x36459985b312e2 0x29fa0d6c1d10002) (w 0x2e1c2288ae10e46 0xd921aac6c70b66 0xd5454b81550822 0x2b5c3b58bc11582))) (q (q (w 0x1d0c3e443c58f4a 0x1d4c16182e90d66 0x1b142c982c10e0a 0x2484306866f16ea) (w 0x30141d983bf1172 0x14242d9889f15de 0x7f2160c3551582 0x22ec5e185e300ee)) (q (w 0x14fc4498b4110ea 0x2b1c40980050f86 0x16542c9858f13da 0x7f62278509000e) (w 0x22ec5a080130a71 0x4ec22781fd0bb6 0x15342a48791026e 0x1c28483550582)))) (q (q (q (w 0x265a009c33b0b66 0xfa410a89bb134e 0x2a5c2b8809b02aa 0x6b41e28a490026) (w 0x2ccc56b89710b66 0x3643b580190002 0xc2419f87a503a2 0x81401d8882826f)) (q (w 0x27cc41b83e50296 0x183411f82a28077 0xa04197821901da 0x9c27b84fd1292) (w 0x56c2f189d100da 0xec4dd83fd03d2 0x2a5c4cb853f0d22 0x163c3fc8b411172))) (q (q (w 0xb042c685950b26 0x320c451889b15de 0x54c1a2812b0ffa 0x16cc56b8a810222) (w 0xcfc3d281371666 0x36400c876b0612 0x31a01dc1d10002 0x248464c40c7840a)) (q (w 0x52e44f8c0511b6 0x301c2ca81f3181d 0x26ec0a588e8835b 0xec5e080c71582) (w 0x6b44cb8ad713e6 0x4dc0008b330b66 0x744184833f0f4a 0xee00c876b01b2))))) (q (q (q (q (w 0xec063c36f1491 0xd8a01dc019026e 0x15540c24137881e 0xbba01dc0d90076) (w 0x36629283f31152 0x251c603850b16a9 0x77410a821d132a 0x2a9458982b0830b)) (q (w 0x35ca0e8ca9512de 0x10243b241f38416 0x8fe0fa890683fb 0x3702158c5c511fd) (w 0x30143fe42c1846a 0x89c1888a608587 0x1cfa174c3090032 0x52443f43118cfa))) (q (q (w 0x1a5c56f433f8286 0x22345a088d513ea 0x114433d80390a7e 0x2b043048029152e) (w 0x1cfc3438ab50cfa 0x2b5c4b88c5b0ade 0xc2401d801914c2 0x32fc14a403985d2)) (q (w 0xa5633e826d001a 0xa52174c6c7198d 0x98c6b742958e5a 0x2b043048451198e) (w 0x224c46a8875052a 0x19ec54b853f111a 0x98e3968029156a 0xe41d9c37d14c1)))) (q (q (q (w 0x2cd465940398032 0x16a436282570a9a 0x1d943b183630256 0x20921e2c3f9167e) (w 0x1a3402643cf87e2 0xd541a0891915ae 0xe455385b30eee 0x1cb455a8a9714c2)) (q (w 0xc2417b82951582 0x13600c83450076 0x4e46058d370575 0x27d44dd8b410b6a) (w 0x2a9c3468199078a 0x19ec54b8a810072 0xbdc14a8ac10c12 0x1cb455a8019068a))) (q (q (w 0x13456f803b0612 0x34ac1a58ad6809b 0xa5455a8ac1009a 0x641a283570e5a) (w 0x2a5c5308039154e 0xec184897105ee 0xe41b98a608073 0xe600c8a6106fa)) (q (w 0x6a00fc01f1825 0x1b465b404d990e 0x8846cc81770206 0x321c21042bb8ade) (w 0x8540264341842a 0xfac18e841e809b 0x121444a404d809a 0x320a18ec71f1852)))))) (q (q (q (q (q (w 0x16a4643812b0bee 0xf9c665805906ca 0x9945b043739942 0xf166588ccb1892) (w 0xa6a1e8ca6912d5 0xa82119c2310466 0xf6e1368b4d0902 0xa6a1e2cde10789)) (q (w 0x145c12b87211a4e 0x1bbc3048629093e 0x8cc30683731586 0xf6c58886c50662) (w 0x223446a8153068a 0xcc418e81110a7a 0x8d41a843738c1a 0x4ac6028d8a87c7))) (q (q (w 0x114417482bb11ba 0x1a1c5608ab50cf6 0x89c6cf8ad70cfa 0xb44cb42bb952e) (w 0xa54560845111c6 0xbdc54b89f3068a 0x4ac5d8828487db 0x5ec0cc810300da)) (q (w 0x2a5c21a860d071e 0xb7c39183d08333 0x107c1e383df0eb6 0x9fc142820b03b2) (w 0x224c6418b0110ea 0x45c6038595111a 0x1b1436e8341132e 0xcc40cc8ac10c42)))) (q (q (q (w 0xfb42d989f30d1a 0x2a5c21a82bb154e 0x1dcc009419985ee 0xf463968ab48027) (w 0x29240098ad70332 0x2a5c15d8aa707da 0xec00c897105ee 0x4e184803907fe)) (q (w 0x98c5608563027d 0xa454b83ff052a 0xd144468aef018e 0x1cb433d41998222) (w 0xec01481990a7e 0x4c08883090072 0xe7455a41998032 0x19f43438ad71582))) (q (q (w 0x11942ba873f0d1a 0x4bc16142bb954e 0xf9465989bb11ba 0xb7c14d841b04ae) (w 0x145c39086c305b6 0x2c443778ac1093e 0xcc418e83db0d8a 0x2c8c3fe42c38c1a)) (q (w 0x2524097831d93a2 0x8140ee82191376 0x1dcc0d689970056 0x1d2c4f982c315ae) (w 0x2ad459e86910b66 0x2a5c1b78a490e5a 0x4440cc8aa70576 0xec00c801302a6))))) (q (q (q (q (w 0x27d2009c3090072 0x19f4560860904e2 0x1cb46cf8ab50cf6 0x3a2015c2f7152e) (w 0x2b0401689970b2a 0x2a5c4f98345052a 0x3a60158aa705ee 0x2b02026c2150099)) (q (w 0x666346822f054a 0x25242d481f51689 0x8d4151832f03fa 0x165408b839906a2) (w 0x82c6f785dc83fb 0x19f40fe801b03ba 0xe745e18ac100da 0xcec0cc8ad70a12))) (q (q (w 0x2a5c21a80e91492 0x1f2c2ca811705ee 0x22ec4498875112e 0x1344cb8c071682) (w 0x6e0158aa713e6 0x2b0409f812f1b15 0x2a5c1ff829504c6 0x223457780c70052)) (q (w 0xd14014867b0a7e 0x2ad400d89710222 0xe40098adf0e5a 0xae00c803b0612) (w 0x106c2ca8c87132d 0x312419883731622 0x25c44f983e7078a 0x2cf43968ab50036)))) (q (q (q (w 0x2a5c0638adf0d22 0x4440158aa70576 0x1cb455a801b12e2 0x6401c801315be) (w 0x1402009c3090076 0x25c200dc45708aa 0x4c2ad844905ee 0xa22009c03b0612)) (q (w 0x1c8c3a086cd0952 0x248460c87830eb2 0x226c6028b4115da 0x26e42e083d30a9a) (w 0x85c149812b028e 0x640818117132a 0xae0008aa514fa 0x17042a6812b1781))) (q (q (w 0x2234577810f1372 0x1dac349802b0a7e 0x2b7454a84350c1a 0x2b543d08a5f0f0e) (w 0x40098aa50f3a 0x45c06f89948057 0xee5e08abe8073 0x14fc44688d505d2)) (q (w 0x2b7421a81470072 0x355a01cc00115aa 0x1e0a06fc2e918f2 0x2bb449086150e46) (w 0x370444d8c05046a 0x10d4095816719ca 0x2f040a1831b0b82 0x408b8995042e)))))))) (q (q (q (q (q (q (q (w 0x1d64226830c81d3 0x22345778b010a92 0x2afc13680e90a7e 0x26e42e083d301be) (w 0x297c56a802b0072 0x1e1c3d0879d15ba 0x1dac0098019154a 0xae0008a95086a)) (q (w 0x10d41c7863302f5 0x5f43d840398b66 0xe455f867904da 0x51c2ea80010e96) (w 0x2cec136869281bf 0x51c06f8add0f0a 0x15cc3068001152a 0x21e457040df8baa))) (q (q (w 0x10d400c8abf0c12 0x2f02074c001152a 0x85418d813f8286 0x3a433c81998f62) (w 0x26542ea85730e96 0x26e43b585b5134e 0x64015801301be 0x114c60540e98002)) (q (w 0x2d045f885e111ee 0x14243da88bb117a 0x2b74599878515aa 0x6406f89b901d2) (w 0x10d43b58a7d0026 0x37e0158001152a 0xe4074c10f157d 0xa0fec001028e)))) (q (q (q (w 0x5ec01c806d0256 0x251a001c5b3086a 0xc6c41982130a16 0x297c095814303de) (w 0x66454a879f1782 0x269c4ca8003157e 0x1d2c2d981fd1372 0x15cc0008a950ed6)) (q (w 0xd2c55f40038baa 0x36ec19c40398002 0x37046288243089a 0xdc0ee82130b6a) (w 0x244418d89b9011e 0x9b40958143028e 0x74c4ca80391782 0x1e243c28ad50a12))) (q (q (w 0x37c0018add1666 0xd5c01585d50ae6 0x25bc3b580130032 0x297a001c001152a) (w 0x4c00c87a106d6 0x2652015c001154a 0x2f9444d80399ac2 0x37e095817119ca)) (q (w 0x40c0cccc3b1785 0x37c1f484ed00da 0x7f62ea80010416 0x9c449087230ead) (w 0xf5c672889b180a 0x2b540fe89b90276 0x16cc1b58a5f0f3e 0x10d4000896f0ed6))))) (q (q (q (q (w 0x7f41b58b3283fb 0x291c01585d50ae6 0x2a5400980190006 0xdac52340038002) (w 0xc0ca80128057 0xb0448b40038002 0x1d0436686cf0cfe 0x31dc3ac8abf0e46)) (q (w 0x2bb44908d570f06 0x170453e889b180a 0xe8414741fd87a6 0x87c55f8995128e) (w 0x37145e081dd042e 0x17040fe854d0256 0x26c00c87171372 0xac0fec00115aa))) (q (q (w 0x43d0879d14be 0x98e3b580130032 0x186c08e80b5171d 0x2d60a3820109da) (w 0x1d6426b82f30795 0x30140d289210392 0x6dc2a684b51146 0x7bc59285b31066)) (q (w 0x37e46be428f87a6 0xa4e08e8b8f0196 0xa9605a84ed0c36 0x122c0c48af30895) (w 0xa8c5c787150326 0x1a3c04d89ef1afa 0x2bac2c982688313 0xacc1b0825719c6)))) (q (q (q (w 0x18343a5823504aa 0x164c57542698c12 0x95c2268ce31696 0x29f4134829f0312) (w 0x16cc306809b0002 0x18243b58b250d1e 0x12740de85de8313 0x62401187c313da)) (q (w 0x2f0455f82d302d6 0xf4c0f78b250b66 0x4d409c839b0732 0xe7c147812b054a) (w 0x1dac05a89b9005e 0x26543d8868f14fa 0x98c1ff8aa5053a 0x641a2874b0c1a))) (q (q (w 0x48414940238002 0xa3c095802302ea 0x2d44dc802f073e 0x26c3b58a7d068a) (w 0x2a9414e89950c1a 0x1ec434780010032 0xac131874b07fe 0xe2011c0010032)) (q (w 0x18a414888d7016a 0x33bc30486c70832 0x5f45cd8abf04ae 0x51c10583e51782) (w 0x456a8aa513de 0x115c17680248073 0x355c53a830f1672 0x182436380d10d2e)))))) (q (q (q (q (q (w 0x227c46d889b04fa 0x962a68c051242 0x2afc136813704f1 0x640958143004a) (w 0x2b542d9876b14fa 0xd5c00080130f3e 0x14f421e8cbc82d7 0x246c11a8b41172e)) (q (w 0xf1c2078d570532 0x2b8c09a80cb04d6 0x52c0128b8f020e 0x2afc081811d0c12) (w 0x5ac5e0861b09da 0x26e44d38995042a 0x29f400c83570072 0x2a942d9809b0ed6))) (q (q (w 0x297c3cf8ad504c6 0xe600080130046 0x143c4a3832f0101 0x6ac2c685db09ee) (w 0x27bc0b881410242 0x19fc6d24081842a 0x2afc3918257122e 0x2ebc1ae86cd0d9e)) (q (w 0x318463b8d570eae 0xef404089b907ae 0x22e44908c07132a 0x30144258b4115da) (w 0x1534451889b15de 0x453e80130256 0x6419d85b30136 0x2ee411d89168283)))) (q (q (q (w 0x236c415874304ba 0x164c2c78aed0e52 0x320c187889b113e 0x182419d85b30a9a) (w 0xd64071416b8d8e 0x1c2a0b8c16b0b66 0x23544a388f30a1e 0x1064659830b065e)) (q (w 0x5ac0b883c706b6 0x2e3c48a8abf0d8e 0xd141de861b023a 0x453e80130032) (w 0x5ae08181410c1a 0x36ac16c833d0545 0xcbc076822919de 0x176c0fa84f7128e))) (q (q (w 0x2d0446a88bb0bbe 0x26546038595111a 0x6410584ed02d6 0x16cc04d89ef0026) (w 0x5f60008aa50282 0x265410a816b09d9 0x5040be89b9134e 0x1e7c56a8039148e)) (q (w 0x2a942d9802314be 0x4c00c800104c6 0x10bc59440238ed6 0x347c0624039889a) (w 0x3162c6859f0a72 0x506065840f1be9 0x854276861b1be5 0x4c011819482d7))))) (q (q (q (q (w 0x2a407e40238002 0x251c109808d063e 0x22e43da84f70a1e 0x6dc2a6858d15de) (w 0x23609085b513de 0x26e42da89a7132a 0x3f609581471222 0x400980190056)) (q (w 0x62659f8adc82fb 0x13b407bc11d01ed 0x26e42da89a7132a 0x2a940be80190312) (w 0xbac5b841ab8002 0x16d45a7839b069a 0xf1c1b241b783de 0x2f0455f86cb036e))) (q (q (w 0x15244eb870b09b6 0x22e445f8aef077e 0x143c18c87b51176 0x29f40d58213128e) (w 0x27bc56e8cd9057e 0x26e42da89a7132a 0x64552817d0312 0x182413841ab8002)) (q (w 0x2f043da8abf1176 0x11c4a3842f0a1e 0x186c09080af0426 0x269c4ca81ab0486) (w 0x640c489b90b6a 0x5f44f78cd90136 0x1e1c552878515aa 0x4c0008b3315ba)))) (q (q (q (w 0x64015876b0046 0x65400080231666 0x25bc00180010026 0x16cc55240038002) (w 0x8e52f8b330f42 0xc000801306fa 0xdf452f40af8032 0x40098aa50f42)) (q (w 0xa0bec0190006 0x7e40ad41b78746 0xa820dec06d13d2 0x9b433f8137826e) (w 0xdbc5238025157e 0x1e7c56a876b14fa 0x10d454a81bd14be 0x1fe444d8b410a7e))) (q (q (w 0x6dc59987fd1146 0x4440be80af0026 0x413e80030032 0x203c0e38396804b) (w 0xf9410284191736 0x4bc52389b9038f 0xef4012812b0266 0x27bc00981b714be)) (q (w 0xc0be81ad132a 0x400c80af0ed6 0x26e41978c44804b 0x7740fc81e9128e) (w 0x142427e8280836f 0x9e0ad85e3004e 0x9c1b781b7148d 0x1fe45a088b90a7e))))))) (q (q (q (q (q (q (w 0x163c451889b15de 0x320c56a87fd0b26 0xdf452f879f077a 0x6b44ca811114fa) (w 0xef40e340278ed6 0x291c4dc837d14be 0x9c0958133025e 0x5f40d68995004a)) (q (w 0x643b58003015e 0xe00089ef0026 0x2f042e081471371 0x23bc2228abf15ba) (w 0x27bc1b5834f148e 0x265410b85a30b52 0x51c1534025822e 0x111456e85c11372))) (q (q (w 0x85c2d185a913de 0x18040128b12815f 0x45c4ca85a3042e 0x25bc00180130032) (w 0x960008aa50b52 0x17040478afd15b9 0x43c5e089b91222 0x22345778d8b157e)) (q (w 0x5f654a84350a7e 0xa7c56e835f0ec9 0x24444dc80450b82 0x1a3c279871705de) (w 0x16a4306817d0136 0x51c103803a82fb 0x17040fe89b9152a 0x4001817d15aa)))) (q (q (q (w 0x26542d18444838f 0x2b745f089b903c6 0x27bc00981dd038e 0x62a0f4c5a90002) (w 0x1bac6d88bc101fe 0x17f428a851b11fe 0x10d42c68a951626 0x2f9c5f0853f0a7a)) (q (w 0x743b283f107ee 0x62e4f7896f154a 0x81e5cb872706a1 0x9b41af8dc50d25) (w 0x5da114c2a30532 0x244407687490be2 0x90c16b82d905b6 0x251c10f80950452))) (q (q (w 0x217c203830b0632 0x26541d0818b112e 0x1d941e38aff003a 0x2b540f481c715ba) (w 0x27bc009801902fa 0x16a4306896f0006 0xac0128001154a 0xaa012c0010032)) (q (w 0x40c08b8995015e 0x25bc0098019015f 0x1d220e3c001154a 0x1c240b386ab01b6) (w 0x180c30084f71782 0x23fa0b3cbe70d8a 0x59c0f4c59b0b42 0xb9c1568abf0dca))))) (q (q (q (q (w 0x2f9c362800113de 0x166c27388fe82cf 0x2c4c65486010c0a 0x59a114caa5152a) (w 0x43ba8add0806 0x8a421a8207046a 0x744ca83a117ce 0x25bc552877515ba)) (q (w 0x1f0a0b3c00113de 0x10d4661807100ee 0x97c0ff829e80e3 0x70463887cf04ae) (w 0x8d411e87c3017a 0x1134202407794fa 0x1dc103842f0a9e 0x1c454a8b130136))) (q (q (w 0x251c18c8105093a 0xefc15f8167043e 0x1f2c57788d510ea 0xfdc57f83a1034a) (w 0x16fc3de86c5078e 0x223444981e30b76 0x2f9c3b28995112e 0xb2c00e818b1372)) (q (w 0x5f456a877515ba 0x27bc53e80130032 0x2a942d4896f0006 0xac0e380250002) (w 0x26e2012c0010032 0x8841548c531902 0x1c64b789ef14be 0x81a03bc001015d)))) (q (q (q (w 0x8f4057c53f1726 0x4d424e87c3087a 0x4142dd85bf0272 0x26544a389b90742) (w 0x77410b821f041a 0xd9a05ec00114fa 0x14fc44688d5055a 0x59e6e28a95086a)) (q (w 0x2a9403880770256 0x23fa0bec00112de 0x32a43008d410b36 0xaa0c5ca951626) (w 0x9403b80bd02fa 0x4c00c8aa500e2 0xaa012c00112de 0x26e42d98add198a))) (q (q (w 0x42d480030b6a 0x82c62940778032 0x1dc4b789ef14be 0x16d42d989b915ba) (w 0x960008013004a 0x1de0d981470405 0x1604144834f19e5 0x26e41e981eb038a)) (q (w 0x1f41b58a4700ee 0x113c03687b30fa2 0x3064238847908a6 0x6945a08aed10ea) (w 0x1534451889b113e 0x9453e827d15ba 0x180c27b81190216 0x168c3008b13086a)))))) (q (q (q (q (q (w 0x45c4ca82170026 0xc552896f0032 0x74015407d8002 0x265400989ef00fa) (w 0x25bc5528019022e 0x5ec55f407d8002 0x51c05ec06d1782 0x40c4248a9500ee)) (q (w 0x2a9408b8995042e 0x243c5db40778002 0x1c8c55f86ab0eae 0xd3c13888ef0c2e) (w 0x408b899513de 0x3014490889b15da 0x18ea0bdc4350a9a 0x244469a80370e22))) (q (q (w 0x27bc5e08679121e 0x26e41e9817a82fb 0x212454a843500ee 0xc56e836b148e) (w 0x85c00985a30206 0x2a9400c8117132a 0x2c448840778002 0x168c4f780d70286)) (q (w 0x171447f802b042e 0x1f403b85cd0b92 0x640818117132a 0x2a94012896f0026) (w 0x1dd40fe40778002 0x2a5403ec2ef15aa 0x14fc523842f086a 0x153444d8b4106d6)))) (q (q (q (w 0x2c600c800115ba 0xf1c5f388990451 0x26e400e899503c6 0x4c00187650596) (w 0x9455280770162 0x35e00089ef12de 0x1f6c4058beb0a99 0x35c10f8947020a)) (q (w 0x2bfc1d081e3057e 0x743b28995078e 0xc4f78a7d0032 0x2c400982cb1372) (w 0x2a944b7802500ee 0x2c4c654401d8002 0x14fa06bcaa5152a 0x6ce21a817b989a))) (q (q (w 0x118a0e0c67f1b81 0x1224443867f002e 0x5ec21785ed0922 0x35c04d851b042e) (w 0x23fc0d98a951626 0xd1400e85c90b8a 0x2c400180130032 0x25bc0128aa500ee)) (q (w 0x400c802b0002 0xef41988ae8803b 0x45c4ca8bdd0b46 0xeba03bc2210206) (w 0x19c5ee87d5064e 0x348464b81510252 0x26c4248dc50f72 0x10d454a81d11626))))) (q (q (q (q (w 0x2d0403b853f085e 0x884154854d1136 0x641a2801d14be 0x25bc00189ef0026) (w 0x455280250c1a 0x2c605e816e803b 0x940588349148d 0x45c4ca82170206)) (q (w 0x4ac0258a95086a 0x644b78aa5003a 0x1dc52f404b8002 0xc00980190096) (w 0x4552860d12de 0x1524228803a8097 0x10d429f888d15de 0xfcc5db8dfa8077))) (q (q (w 0x152411e844d0f86 0x1f2c5778b01040e 0x6429f8897111a 0x1de0008add14fa) (w 0x41403b842f00f9 0x4d44ca89470742 0x85c10f83d30272 0x1c5c6e289b903ba)) (q (w 0x4ac00c803b152a 0x23fa03bc00115ba 0xaa03ecd410b8e 0x944b7801900ee) (w 0x12c00e8001154a 0x171435e88fe80ef 0x85c22283690b92 0x2c64f78cd90b46)))) (q (q (q (w 0x74095804b02cd 0x2f60008aa512de 0x6c0bf85910339 0xd9c1368abf0a92) (w 0x20145778207047a 0x14fc44b888d0f96 0x59e0008a7d0032 0x101400b8bc71159)) (q (w 0x2c4c04d888705de 0x59c2178435152a 0x2f410f8947020a 0x2c44ca83a103c6) (w 0x33644dc82af026a 0x27bc00c83450596 0x2a94012896f0006 0x12c00e812b0002))) (q (q (w 0xac009807707fe 0x291a025c0010032 0x19044dc80778276 0x12c52f82210552) (w 0x4c552801d0256 0x44b7800313de 0xbc1cf828e803b 0x51c058c9b90097)) (q (w 0x1ddc2ea8a7d09da 0x2c205ec0010032 0x26543bb8a7d0402 0x2b52058cadd053a) (w 0x24543478abf0296 0x24445c78573054a 0x2f408e81210636 0x26541b58a470162))))))))) (q (q (q (q (q (q (q (q (w 0x2b742a6829d0eee 0x183400c83450002 0x2c3a05ec3ff0baa 0x29e455f86c50036) (w 0x27bc53e861915fa 0x5ee3bf80fc82cf 0x59c57f857b0ba1 0x236c06880c50c32)) (q (w 0x153444d889f1682 0x42c00189ef0026 0x6408b89950232 0x457e8abf0d1e) (w 0x2b5457e88ad018b 0x23c2b9816782f6 0x50c0a389110636 0x175400184ed1ad6))) (q (q (w 0x265408180bd0026 0x6760008019022e 0x13e23c804f08e1 0x10d460c850b06a6) (w 0x7140b38a94838b 0x226c44f8b4110ea 0x17540018a7d0a9a 0x251c10080bd0026)) (q (w 0x6408b89950426 0x5240ce81630002 0x71e00289ec82cf 0x1a3c062847d179d) (w 0x6aa062c0030026 0x31456a877f011a 0x71454a809b02ea 0x226c44f8b4110ea)))) (q (q (q (w 0x175453e80130a9a 0x84c4a381030e96 0x26540ce82011372 0x59c66c8019022e) (w 0x31600089ef017a 0x22b453c814d0915 0x2b543478afd0c32 0x26c4f7814902f6)) (q (w 0x13b430d80f6829b 0x14fc54a842f029a 0x226c2c68b410366 0x1754000854d1906) (w 0x2bf40bd8ad481ef 0x244418d808f0ae6 0x351a0b3c5d50286 0x1aac56a877f0632))) (q (q (w 0x53466c83690c32 0x14fc54a842f0136 0x16345a083bf0366 0x1534641889b113e) (w 0x3dc109894713de 0x2f400180190002 0x265205ec0c50026 0x31405e80f79ace)) (q (w 0x64000802b0002 0x3160f689d0817b 0x7644a38ad51372 0x2f741de832f0662) (w 0x22e46038995042a 0x153444d8aef1682 0x26520a6c9ef15ba 0x297c0a6804d01ce))))) (q (q (q (q (w 0x27bc0098019017a 0x94000896f0006 0xd3401740bd803a 0xa744ca82011372) (w 0x39e08184ed15ba 0x400c812b0baa 0x1a3c152802a833b 0x15cc1ff860d068a)) (q (w 0x4745c7808302ee 0xa744ca861b09da 0x1754000801915ba 0x1aac02a82608367) (w 0x16344f687491042 0xec45a083bf0a7a 0x38c182891b123e 0xf1c571806b1aae))) (q (q (w 0x32c135814b08fe 0x4c13e8357054a 0xffc00189ef14fa 0x245455f80490eee) (w 0x2e3c04181770ae6 0x186c2ea84ed023a 0xd1456e829d132a 0x6cc56a860d0032)) (q (w 0xf340b840498002 0x6cc56a8049148e 0x5dc2b98915157e 0x186c08e8b8f0106) (w 0x183453e834509da 0xa744ca87770baa 0x126000801915ba 0x95c3048aeb19c5)))) (q (q (q (w 0x29f45e08367157e 0xe6c6218a470b26 0xbc1e9813b073e 0x77410082eb1372) (w 0x1ddc4ca819d0092 0x400c8add053a 0x29fc57140498256 0x163c4f6801b0d92)) (q (w 0x175427640558b26 0x2a52035c1030256 0x23fc0dd86df1286 0xca45c8858d0b3e) (w 0xf044f781cf0d76 0x143c1a68b4e8197 0x26540658ad50632 0xa3438c40cb822e))) (q (q (w 0x23fc17186df06ce 0xca45c881a30b3e 0x1dfc56a81cf0d76 0xafc1e083c90196) (w 0x4e452387bb19b2 0x8044a389b90276 0x265403581dd0426 0x6408581170232)) (q (w 0x44f78a7d0026 0x1ae024812b0006 0x347c0e9859f1329 0x1a3c30c8bcf09ee) (w 0x2afc1c78a950136 0x32e35d8329130a 0x47418d81ab0ae5 0x26e44d389950c36)))))) (q (q (q (q (q (w 0x13b40658ad5167e 0x4c00c8a4719b2 0x1754001800113de 0x24546f940cb8e96) (w 0x32a0b8c4ed074a 0x1ac024812b0692 0x14f46468cb28197 0xa842c686c504ae)) (q (w 0x26c3478619112a 0x53c55f838f152a 0x291c66c86bb0652 0x641b5800113de) (w 0x12409580030026 0x1aac1b4419d80d6 0xefc29e870d0b1a 0x178c45d88bf1682))) (q (q (w 0x84c4a383190a1e 0x2cfc4dc89a7132a 0x77456a877f13de 0x2b543bf80cb0056) (w 0x4024806b033a 0x4ac00180130032 0x1b146598abe8093 0x1a3c38f825704da)) (q (w 0x143c56a833117b6 0x2a542ee809b09ee 0x2d040c288d51176 0x301c2ca8947111a) (w 0x19044ca81dd043a 0x44f78a47005a 0xeb41ef881c80d7 0x32e10581d90776)))) (q (q (q (w 0x297c035813b1372 0x7405e812b0092 0x27bc0098019004a 0x654000896f0006) (w 0x62a00ec0130002 0x96552896f041a 0x1261e987751aad 0x2c4c01280d700f9)) (q (w 0x2a944b7820d152a 0x1ae0cd8d62804b 0x53203ec12b01cd 0x33a05ec9b90276) (w 0x331456e40cf8b6a 0x72073c5a90b66 0x2b720c5c01906fa 0x66e2d485c118ea))) (q (q (w 0x1d2456a84130b55 0x1c9c30986ab0d5e 0x65c5dc823b06a2 0x7240e183d507b2) (w 0x1efc54a849d0182 0x1bc03980790f86 0x1f2c07c8aed02b6 0x228c44d87f9034a)) (q (w 0x320c3fe85970b22 0x265400c811114fa 0x77411189470afa 0x7409780031a42) (w 0x27bc26589b90336 0x4009818b14be 0x65c16e8adc832f 0x297c690801d02a6))))) (q (q (q (q (w 0x44f780030316 0x1e45f141978026 0x56c29f806f00e6 0x226c3fc80f91682) (w 0x320c3fe85971146 0x65c037c12f0222 0x265400e8a7d0032 0x77411189470afa)) (q (w 0x26e40cd80031a42 0x62c52f89ef0996 0x66c6a880010026 0x4c26589b9025e) (w 0x6400e811113de 0x1ce000818b14be 0x1cc03cc36f148d 0x400c801d154a))) (q (q (w 0x16d407389b880e7 0x1b8c36e846281cf 0x1c7c35a8cef092a 0xcc434787210836) (w 0x143c2858ad5152a 0x2d0445d85dd09ee 0x251c4ca8c070b2a 0x20dc1f2820f040a)) (q (w 0x39c4f78d2103ba 0xcc435d83aa81f3 0x16602c8d20832f 0x163456a81970e91) (w 0x16456e8c83063a 0x54c1de8219128e 0x39c4f78d2103ba 0x3e44dc812f01ee)))) (q (q (q (w 0x17542bb811101ce 0x1cc03c80f782a6 0xc00e818b14be 0xe00980190002) (w 0x4e001872b0025 0x72a00cc1c70a71 0x2402988010302 0x1b341ae81bf13da)) (q (w 0x163c63083d718ee 0x13ec42a810c8013 0x178c45d88b91682 0x302a00ec2eb0a12) (w 0x227c5a08875009e 0x37ea027c4351136 0x1dcc1aa40538a6a 0x4ec5738c6080e7))) (q (q (w 0xc1c67740f98b66 0x13dc210841f0e3e 0x43662185db03ba 0x32620c0c36d00c5) (w 0x2354580854d0256 0xa0c2ed419d95de 0x2dd20d5c58d0347 0x145a089ed1176)) (q (w 0x13c5fd84531816 0x10d43b98509058a 0x6ee2858cc88367 0x6fe3b9828b0a79) (w 0x6c3a0817f1069 0x8dc057417f826a 0x7742ee40af886a 0x13bc3b241c3883e))))))) (q (q (q (q (q (q (w 0x2ce400d41c58ec6 0x6fa0e3c77317f6 0x16ba0e5c1170b2a 0xf820e7c3631842) (w 0x335461f41d38d76 0x7fe1058dfe83fb 0x16345a0853101a5 0x178c3a488bb1172)) (q (w 0x143c15f82d5164a 0xf1c010877303da 0x21f420e8ad5128e 0x27bc10a8bdd1ad2) (w 0x80e0ff89b901ce 0x10f405180750061 0x87426889470d3a 0x22ec09a8d690bba))) (q (q (w 0x2d04641805715aa 0x16544718773112e 0x269c0f28117180e 0x7fc10189b9132a) (w 0xc6073823713de 0x26541b281171ad9 0xeec1de802100eb 0xc607389ef0062)) (q (w 0x174420d8587066d 0x82c10e889d19de 0x249463a83e716d6 0xdb4523803115ba) (w 0x2afc4f7896f000e 0x1cac00080031422 0x28e0008b730baa 0x72c0c28d6915a9)))) (q (q (q (w 0x27bc10189950b2a 0x16544ca420781ce 0x2ba0c2c185042a 0x2b5410381b30732) (w 0x6146ae8d6915ba 0x27bc1b68a4701ce 0x2be00080031422 0x2bc073c7331459)) (q (w 0x44b780070146 0x2ac55240a38e56 0xc50880a3015f 0x2842051c72b0002) (w 0x4103c00306da 0x28c0ca42198e56 0x5ca051c72b0002 0x5ce08188b90f9a))) (q (q (w 0x10ec27e86cf16e1 0x176c63b8baf0eb2 0x2d0445c89210a72 0x8a644d8aef180a) (w 0x1d5c36786cd0569 0x305211dcc770eb2 0x93c023425d87ca 0x10bc4a3832b0152)) (q (w 0xd146a9853903da 0x226c5a089a7132a 0x3144a340478a9a 0x11c2c681b10152) (w 0x2440908aef1172 0xd9409589110a9a 0x26e44d389950832 0x1264029404784ba))))) (q (q (q (q (w 0x464002869d0926 0x9fc5d7823a80a7 0x24644688931602 0x41c5fd810b00a5) (w 0xb8a029c2290a7a 0x305c056812104a6 0x7543558317128e 0x4ac36684fd1bc6)) (q (w 0x41c5fd854d0bce 0x23cc11d891d17d6 0x164c2c780d31196 0x8415f809100a6) (w 0x265402383c7081e 0x27bc12e89b9134e 0xd1454a8aa50ed6 0xc50882370c1a))) (q (q (w 0x269c4dc40478002 0x14e10a820b132a 0x2a9420583bd00e9 0x11c0ca40758f42) (w 0x864523805300ea 0x8c3b5896f000e 0x1e84552879f15aa 0x439580a31666)) (q (w 0x5da023c00116e6 0xb14036804f1632 0x14240d984350332 0x2dd40b981be809f) (w 0x614027819480eb 0x2b54011896f000e 0x45998aa50f3e 0x1e8402384650ae6)))) (q (q (q (w 0x45b9872b0146 0x1be459c85e6808f 0x13e2ed850317fa 0xdb450880cb0179) (w 0x1d2c39589ef12de 0x9b415040918b66 0xc450883310136 0x190c0038091148e)) (q (w 0x2a5455f896f008e 0xc639581950e56 0x2844051cd21148d 0x14c4f7865d0122) (w 0x1cac4b785b30ee6 0x11c0188ad5032a 0x2f4404040318e56 0x2062ea81710256))) (q (q (w 0x2bbc58088bb009d 0x320c4468b4100ae 0x16cc08b8c0711c6 0x1bec05082cc809f) (w 0x69c1a7834d0de6 0x3fc1eb80f90452 0x2040a889b9023a 0x30146418a4700a6)) (q (w 0x17540b5812b0a9a 0x28441a2860d122a 0x26541de85b30cba 0x15e54a8abf009e) (w 0x2040a8811d0b49 0x16544ca83bd02d6 0x14c2ea80570b1a 0x197450889150b66)))))) (q (q (q (q (q (w 0x2afc1a2860d152a 0x206136813680af 0x1974508809b00ae 0x1dac54a8abf0c86) (w 0x13a02bc79f15aa 0x15c0ca404f8b2a 0x1c023803112de 0x74414b40318e56)) (q (w 0x2a9202bcaa50f42 0x1cc448a4091852e 0x371469087b902a2 0x88401280910136) (w 0xc45528b130f42 0xd1455f89ef12de 0x1c62018c72b152a 0x347436c889d03a6))) (q (q (w 0x2d042878d248143 0x16544a380bd8b6a 0x77410e89b9180e 0x13462980cb132a) (w 0x2b5460f8a1112de 0x1cc432189ef0142 0x88455240d38e56 0x307c50880d318a6)) (q (w 0x2b7439880a115aa 0x11c32180311666 0x1cac55f89ef12de 0x1cc43318ab28063) (w 0x4ec05140d39422 0x34c065814d1372 0x1d2c4f785b3030a 0x270c6a488a28147)))) (q (q (q (w 0xe64677854d022e 0x2f74210813b132a 0x32c03883311372 0x35a4523833b01a6) (w 0x25bc11089ef0c86 0x196c0ca40718e56 0x1c407fcad501a7 0x1cac4b780a3154a)) (q (w 0x5dc041816a80e3 0x2619d80088147 0x24840048911148d 0x228c602884b034a) (w 0x4ac06f854d1372 0x265403a8be50146 0x14c33481cb1422 0x8c56a8aa50ae6))) (q (q (w 0x1c43b5879f0f42 0x1194395896f000e 0x2acc32d8ad48013 0x2ccc56e87310142) (w 0x11c32180310012 0x2dcc3958abf13de 0x25543308da28013 0x254c6b488b08063)) (q (w 0x1d627b8bce80e3 0xd8c095802111da 0xdc44ac826d1782 0x28e03881dd12a6) (w 0x1b7467781971161 0x28c4b18d43108e 0xd8a051c9530662 0x19646d141078042))))) (q (q (q (q (w 0x190c051810b92da 0x244b389610062 0x2840854031808e 0x254c4b3803112e6) (w 0xc600480470c86 0x2772051c38300c5 0x270433081198e62 0x5ae6688d5882a3)) (q (w 0x220b8c3711475 0x269c4d141738146 0x58c5e0417792fe 0x5da0ccc26d0542) (w 0x5c42d9876f06e2 0x2f7421082210332 0x5c619882330196 0xdc38c86b504a9))) (q (q (w 0x33bc3eb86dd0536 0x8cc0b883bb075a 0x299a0b8c3450662 0x6ce66981a78e62) (w 0x9b4150840d06c5 0x32c0d9821502ee 0x1dbc2d98643174e 0x42458880508367)) (q (w 0x26c5398a39037f 0x6ce3a583710366 0x2e9c6698371034d 0x28720e9c6430136) (w 0x2f046e081650496 0xdc432c8a3b1536 0x2e9c0e982211546 0x28e20b2c6430136)))) (q (q (q (w 0x2a241108cd306e2 0x5c40d9816513aa 0x190c004803102e6 0x203c1504165808e) (w 0x1cc453941b3974e 0x1f5c0d9809b03a7 0x5c40b283bb075a 0x24023864302e6)) (q (w 0x1dbc4d341658062 0xb4110898d153a 0x17041b88a3f1a42 0x278405180cb1362) (w 0x596018800902ca 0x1cc40508d7f156d 0x546321815102e3 0x5440b5c73102d5))) (q (q (w 0x5ce3738d5e82a3 0x108405081990b85 0x17e20eac3310466 0x16d44ed812b1782) (w 0x264c4db81170b2a 0x8a62da89a68433 0x19643bc89af1316 0x196454d42198432)) (q (w 0x314c11082191546 0x8660658a4f009a 0x8ee56c8c7f1545 0x190c0ea87310431) (w 0x275404d8ba683ab 0x2a6437386388433 0x203c3eb82a10136 0x7541dd83ad19de)))))))) (q (q (w 0x75632181510432 0x3362127c73113c5 0x19c42ee8abd00ea 0x276c45d87790256) (w 0x301c2da8b41134e 0x26c408b8a9d0b2a 0x32c4c681dd0442 0x93c504804d18a6)) (q (w 0x5940ea8ac313c2 0x2402386430062 0x288c33089f88063 0x2402387310e66) (w 0x4d8062 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,1116985623434821720),(2,1842008535035191302),(3,548888),(4,626455994976894840288429211672),(5,1153061708514468047),(6,9187518990184724373638),(9,92915846938712),(10,9335065932723052249140),(11,98966516703367),(12,56494339996463878542870390203616501766),(13,262474421489111940856354586628),(14,11693429349792574127033792681261052810452663418886),(15,77378373749821968246628509),(16,869299743725289634),(17,9482766000939929952320),(18,633901773822506524921481986072),(19,23478191431483432608607629950603023112141241786390),(20,1153058408905646249),(21,1116992771199606837),(22,77378373722800370482389145),(23,4685909879624235917343),(24,42540427792623927267447805758409187352),(26,8301940157310452310151),(27,1044931881915957381),(28,896324634051018772),(29,41209779968758932740073175661240983572),(35,626455994460376999025307025432),(36,115457101755155197461012511),(37,21270224061050925755155257587472261142),(38,42540427792642665765288844291706716184),(39,1427420574925851353675888582976021036211281949),(40,1071983720276615337),(41,41209982773048835617809516929191968821),(42,4549505845744475954852957417098487461239209988),(43,626472622171418430341015732248),(44,5192928284426542553085788671983768),(45,128450951049373550557331463),(47,1035925232752582793),(48,113263121064073),(49,1376296),(53,708130115659372115451963482134),(55,16617256711711587814067013104418627601),(56,626470504780198072470003425304),(57,38387564205356127261229129),(58,77380587593332629370642513),(59,1116992771199328279),(60,1116992771199508505),(62,2832532237543186697977376836824664797561937941),(63,1148554809076883646),(64,77682044239927754783793288),(66,7969898763983680381063),(69,8560081976655388745861),(70,1551071081350180199049083379796850134508964053932514205718),(72,136350717116512),(80,633902378470253129724321079458),(81,11275280437),(82,3166850113202627131669033295454382120826470417),(85,1843241),(87,136347495694377),(88,345768094125389603382474618869220177780758),(89,60452526669340693034958876),(90,5030612053590440849532441729376376),(91,1144037461258649695),(92,887303695062114436),(94,844309262526116190601418629137),(97,1148550411634647238),(98,871548175221081539510446317585),(99,138550679347225),(100,53199193144132843315724369),(101,77380587377125211902304409),(103,3579082729847573962772),(104,15385052988466640126029),(105,9335169459982902829129),(106,614088385706306278547459874936),(107,5192923331155670732768742554009624),(108,633898146196754203357199204505),(109,631406548532790262012252012680),(110,1121496922798088324),(111,22655684089167904363208482657389413295311049793589),(112,136351657132073),(113,316951037621258201802096492582),(114,6494006103054195196039),(115,139104864895028),(116,74960153085633744996335718),(117,227055459966998),(120,7121294493398921978018),(121,4685909892268954984468),(122,574465840824801729019882274969),(123,348491185592923166426346390184927470985241),(124,38690312196112147047440415),(126,189339731610148476635623421807526855042592941923639349),(127,9335169525954070257737),(130,30528218014090309706874897),(131,869295344940531874),(132,76775645023141753464930473),(133,9335133448778606780440),(134,263421057933894280344394584951755039628226767025274900),(135,1040432130579226777),(137,11274821685),(138,1148554809278275753),(140,16979877988),(141,70125298497036199161831590),(147,477899565293223516106281689236),(155,77682044068785470446026888),(159,1040432130579177619),(160,77682044068785470445920391),(162,1134994527540666500),(165,6957319625446342578645266030452830),(166,23386858736341625387180513260567381489062735421462),(167,77380661380311127124451497),(168,633901773195470375192980562025),(170,9187383865151929393302),(174,557132262127893157295816245312),(179,1563334791415151295180127692453975992883466003121061765173),(180,138550545686583),(181,1139542658395349097),(182,138550680387705),(184,348491185451042873031844452178345791004777),(185,9408979015304142635183),(187,3691789784069847965679522123530293),(189,23112760206316952714309499732068938608018079621173),(190,191585055368496877402678428774544214527103852709355640),(191,37726427255220877562400048245629676095459138134020),(192,11274739765),(194,41209982773048835322558027308739403829),(195,810731503931105332),(196,9150409306712988172408),(197,9150346227178059530305),(198,8302016706409154158738),(199,77078356138407532741238946),(200,5030612046638600864382017795006513),(201,1085469776657326242),(202,139104864895076),(203,5192923329041231288720035847413922),(204,70126220757666046120566937),(205,76473708544981196688056351),(206,8377088291052830543897623087792216),(208,8892235963271715520648),(209,316943179013094359008904085577),(210,3547423),(211,9335133465271281197110),(212,824253300681728150),(213,547208186717044953375140610121),(214,38689205319405180285067289),(217,8560158547195238596744),(219,5030515483387044213317892521074713),(220,136351522684969),(221,812120101421584147895967621137),(222,381157461096423973647143180879102969298964),(223,9372026980363983577257),(224,8523301086195570999432),(225,58491224589297118869675336938363224144),(226,140754602811582),(227,34897165191586475881274910188456113852197860687876),(229,38387564173822681921527837),(230,138550679904321),(231,77379738826909367880048808),(232,5192910949639215013315020124127256),(233,1139542660542832745),(235,345768926515665459991283141704777471303812),(236,633883637721648075729028767897),(237,571997214891462477152714293383),(239,127006345191593),(244,9335169517714511872120),(248,623987068029811007700732100742),(249,9445602261084499337369),(254,115459168029195979291607091),(255,9445602263833748168857),(257,1569464773578191143262762425277140732584951461836306972738),(259,74957828512123440136118325),(268,1044928033222500424),(269,77379554359464781218594973),(273,9335065917328345809041),(274,21270224078386015904499766872292966448),(275,1121528813467279513),(276,4722803380415568797725),(277,9445746396616225054880),(278,1135000025098764425),(279,140204444623079),(281,127555161366691),(284,13134550210374361489413),(285,5132043899279636125360638393188448),(287,4722803376017522270225),(294,70126110225837436143992964),(295,1139537157682962473),(296,5050894465311373050871758022033561),(298,1026919682631049348),(300,17614360255191490719705165482711916583),(301,136349642825769),(313,1071984270166646959),(315,819750800968704134),(317,1035927981531652230),(319,3481957),(322,138550680207383),(323,9445881514498435940416),(330,9187518990184724463785),(331,1843368),(334,4685909892268955181085),(341,7969754636150751002757),(344,77078171598925695356076152),(348,972869339471618183),(350,102266259734690),(355,9150292209824074612856),(356,33853944744784538091667493),(368,9150454352606141546608),(373,4722803382067185057812),(375,8892344063958235553945),(378,14905446628856040955950),(379,1153058407294771353),(381,8892235959972979155080),(384,70126184012810432111771782),(392,1153058409308422313),(393,1135016517638963332),(394,42207857236281420364848136389787959432),(400,1062975419631083653),(402,1085473625552068770),(406,99135754595086069412732996),(415,7379521872338403491912),(416,77378373691277921869865113),(417,138551350992951),(419,896316942033502340),(451,11275280449),(454,864790092622331959),(457,544759509646406076895413289100),(467,1153060608666992733),(468,596741507091464576815783280772),(472,1139514621251829917),(473,138551350435865),(481,864795044384989340),(482,9445881515598618747049),(487,1148522920622301349),(488,16913473636),(493,70126220910802178286157993),(495,869299742987010207),(496,1148524020670759074),(497,11363937476332505939988),(505,8892344063958369771673),(514,2854842513307583069908455193471538873542910088),(529,138550545940601),(533,108312969494662),(534,896305396087570564),(537,792726454156722215),(544,7969898751339095335045),(548,16913072217),(559,113263121064070),(560,126457260597382),(561,126457663250566),(573,1148550411634647206),(590,15053020595190753755202),(596,107606942200102012205072461),(598,15302303844),(604,98966248038465),(610,125359158239381),(620,6752283041383941660825),(623,138550545940501),(624,129661352860747545828704270),(626,633902075796053850299794063534),(630,74961665718648338935627924),(637,15237582624165078884425),(656,9445602261084432236694),(662,39881383643391652943156546327947608200),(665,1144013269855313945),(675,8301940149613803806870),(692,8560104494653659881605),(702,76472859994753809337565341),(706,15385134048311526514714),(718,972865490711134341),(723,139654889455711),(744,9445881506804203503774),(752,99135754568064471581401156),(762,1080962876816883733),(764,1080963976731164695),(780,631425893485956111452408717448),(781,6235720159176139391109),(784,1121527164670107745),(785,56494339979132717992911096252432031750),(792,12281241623),(799,9408924972660920205478),(822,139101106634816),(825,633901773564580930594388123824),(829,138553767559237),(832,1135013221251596318),(843,13208440776058035019846),(859,1085493417432424617),(863,1080994217999302828),(864,76171182140357687318487176),(874,13503521126143398363182),(885,1080995317645164718),(886,1144046262788145326),(894,1135017066924613713),(896,4706086065340196616688798272528408),(897,138550679904309),(907,8301940157311056339097),(925,4685981958111477964862),(935,9297848146915528572982),(943,1540300898462081103),(973,70126220834231088076603526),(988,972865490711109768),(989,1787965337157812228),(993,1842008532686258180),(997,3547445),(1002,1139540463197888669),(1003,1040433780048076967),(1004,138549069545495),(1005,3189150858733424164177580376726053472253952017),(1006,9297983264800424214660),(1007,71939646596761015184359593),(1010,9445602264932722991264),(1017,124524082223690521447628832),(1019,103668635803040358059900936),(1020,3547417),(1026,3547421),(1027,3383583),(1028,9445602263832338882705),(1030,77380144655277889642840224),(1031,869296994543542434),(1032,16979361844),(1035,9297983271398567780501),(1041,16710443045),(1045,14942340130748496445506),(1049,38386973837475527985987606),(1057,3416373),(1059,77380144857960215047700649),(1060,8301940149613870915732),(1061,3547447),(1071,3547457),(1075,139654956302388),(1082,3481929),(1085,1026900988382969956),(1086,77378373745326065200660625),(1089,138548264091780),(1091,8301940149613401129108),(1095,188025011970118),(1096,1612345298226061350),(1098,77380144857947019029061768),(1102,1148557009375518910),(1104,9187383865151929393300),(1106,1080944183911415920),(1110,1153061707776057478),(1114,1035908187637710950),(1130,3383655),(1133,3481959),(1137,572010483688054813),(1141,139100435546166),(1151,1117012568181407864),(1154,107598235332395619991330857),(1155,4722803376017522294813),(1159,5192923329041194566386265514852509),(1160,9150409303414520447096),(1164,31133566534280437654290505),(1175,72846082639502610793832584),(1176,5903665252851260727429),(1180,1085494515534733448),(1181,100067638714433),(1229,123625209237920110642372614),(1231,9408839369072419717160),(1235,38689205319405180285083677),(1249,77379812613877415105822880),(1257,38690312137560403552239638),(1261,544987238132531220),(1263,70126110225834137407889544),(1267,9408852893622244491421),(1272,107598235332395619655786537),(1274,1030043493346199633567796625481),(1294,4706053878899433496267874852995204),(1306,1589827299820945481),(1307,8855464075059792781364),(1331,8855464076159304409142),(1332,9445818463007429492817),(1333,9371972920119112179817),(1335,8412616104406569263134),(1336,1080990362527146057),(1337,1080989268317249641),(1339,8412616117600708796470),(1340,9445881514498435940514),(1341,1135039062794510441),(1345,188024609292310),(1347,1080990362527146085),(1392,1540287703919870025),(1393,1540287703919820879),(1394,8855473083358559150134),(1397,314470321470415540720478142508),(1398,3416421),(1399,3383639),(1403,8412616116501197168692),(1405,1135032463845695593),(1406,9408924972107942928520),(1407,1148522920622260386),(1408,3383679),(1410,1067452075250319412),(1411,1482872),(1412,141303955062848),(1417,977347096280104984),(1418,2039860),(1421,9150310206077084893214),(1422,141304358969408),(1427,188572150300692),(1433,141295700869184),(1435,1153061708514517182),(1436,1720445434923434075),(1438,1153058408301666473),(1439,140200014766230),(1440,3416405),(1441,2892117),(1444,103668968123693699798007840),(1446,1044962120432017577),(1455,106390195064580722184093776),(1457,106389936675054052161626144),(1459,77380144799410671112683673),(1463,9445872508951536042172),(1465,16979525684),(1466,106390195064589518612693065),(1467,9445818439365111021737),(1469,633902378470253129724186722479),(1477,70126110225834137407783044),(1478,9445881489758954578080),(1483,31435797993684394429415444),(1485,855784546259771542),(1486,140754602614959),(1488,6641553030194527731764),(1494,5172611194367829774781917111812148),(1498,77380587593335931865440432),(1503,42374010718411283269738077724578283656),(1504,127005875314838),(1506,42374010718423070628583765729854226568),(1508,8892375573760652378248),(1509,9408663730892553052313),(1510,9445818439365110866080),(1511,77380587593332631719485609),(1513,38689205319405182097031190),(1517,8892235973167320187016),(1518,9445872482559699689625),(1519,869298093920936096),(1522,7969754636151019479173),(1524,72845455238512379174199438),(1525,3449175),(1529,21269757543346214365297005674463756296),(1532,106115154305174),(1533,1540300898059354182),(1537,77379554481080115246923921),(1538,3514711),(1539,1531277205525930013),(1540,107598124629397786098835497),(1544,272378244514564324466952290326),(1546,104465886863513),(1548,1531279404817907785),(1549,98966515687445),(1552,1153027620096827559),(1554,1531277205525733396),(1561,14610298737421724516418),(1564,141303955308656),(1567,14093889002891697963059),(1568,1531277205526126660),(1569,38689205319407381657157652),(1571,106390195037559124553629725),(1577,9408978994411810865312),(1578,8523260544995784310824),(1580,140200686051478),(1581,138550679445557),(1582,1153058409375408281),(1586,16710443033),(1593,16643981364),(1594,1148557008100139191),(1595,14093889002891697938463),(1596,3137895),(1597,633897844481704544924962390160),(1598,1531279404549349396),(1599,77078356066349937293803673),(1601,423388948413464596),(1602,869298644079460514),(1603,869298643609600157),(1605,1135039057156775977),(1607,13356163207),(1611,100066162565253),(1618,77378373722804218773110941),(1619,77380144655275139454468253),(1621,113263121064087),(1624,140200686051494),(1625,13208364209916567396390),(1628,314470925933212749247080038431),(1638,38552257027463477718431273704848826504),(1644,1148518521837469846),(1645,9371972933313453039716),(1652,13134568226422474448964),(1653,1040457421293019305),(1654,1157525167309062198),(1655,1139516821281816738),(1656,1135011022027219100),(1665,1148556456263868446),(1669,106115557138606),(1672,1135012667871666273),(1676,9445881505702342918306),(1677,9335169515514481582200),(1680,77380587377132908953485472),(1686,1135039060378656865),(1688,104465886994601),(1690,122608969900183),(1694,1121528813937426625),(1695,77379554490087314904653984),(1696,77379554463060768935116959),(1697,77380144848956865694474416),(1703,7969898762884168753285),(1704,995347200601145364),(1705,38689205319407381657157654),(1706,1153058409375604889),(1710,9408978994412750389408),(1711,1148557009173881022),(1715,3579091737045083799572),(1716,9335137974922383736992),(1717,6752269527285920596103),(1718,5571353611107091849236),(1722,1540297599322873887),(1723,8560194582591139020881),(1726,8560113501852780404871),(1728,1121523316177100897),(1730,99516003680280),(1731,38689205310397979553931286),(1732,38689205310397981164560413),(1733,1540287703315718166),(1735,1031427680908943508),(1736,1153061708514517214),(1738,972885831676248197),(1742,7969862720892540469396),(1743,1121523865665151129),(1745,139098422280216),(1748,8560081976655523029127),(1753,106115154436265),(1756,13134550210374361751588),(1758,72846340934460285912645768),(1760,8560329682331811217544),(1762,8301940149613870915734),(1765,1044931881915940873),(1767,106115154411670),(1770,8560104498502420471974),(1771,5172638443557316751253578446143660),(1773,1135039056150732897),(1774,711654512695975969),(1779,1013420427815624854),(1780,11364045558875070693396),(1786,8560113505701406646407),(1787,123315119627687931564097602),(1810,734156016010969188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59619286dd0e31 0x1dbc2ca8d89142d 0x26844be8ba10332 0x255c0658bdd0842) (w 0x11c32187330662 0x8cc02680310012 0x13402386430662 0x94e3988a3683ab)) (q (w 0x8644a9425d8e66 0x240ea825c84bf 0x6ca0eac0470062 0x1f5c4ab8a1f0136) (w 0x7541dd83ad076e 0xc40238643009a 0x7563998a24809b 0x5c2026c031009a))) (q (q (w 0x93c50441718c86 0x219a0a8c151049f 0x754321825d0142 0xc4026815104be) (w 0xc600480470c86 0x2a6a026c731140d 0x17041b88cdb02ee 0x108453782210332)) (q (w 0x1cc44b280cb17ba 0x1d2c32183310466 0x29aa0bbc81103a6 0x74c32180a10e62) (w 0x14ba0bbc1771c4a 0x88410e84c109ce 0x2dbc21087210e32 0x259c55583310d6a)))) (q (q (q (w 0x134321817714e2 0x119433586650cbe 0x25946d4845e82ef 0x1c643ef86b509c6) (w 0x8cc67786dd0e3e 0xeb41dd87d70662 0x840a183648333 0x7541b88a4483ab)) (q (w 0x203c01b8da9114a 0x6644b689eb1456 0xedc1d683bb0fae 0x58c1b08a3e8333) (w 0xc1c0d9841f06e2 0x33bc35a87190606 0x27845558a250662 0xedc0cc8a7112ce))) (q (q (w 0x197c0268177075a 0xc4232866b0cca 0xc600480470c86 0x1e7c004816b008d) (w 0x1e7c085416b8062 0x42e02380090062 0x299a0bbc37114cd 0x29cc04d83710102)) (q (w 0x94c3cf87310c86 0x1f5c0d940818f3e 0x42c39980808333 0x11c0b580310012) (w 0x4740a184ec8103 0x143c0f687f28217 0x2a0c4d8894115de 0xa8c0958147065e))))) (q (q (q (q (w 0x42c45a824b0c36 0x8541b88a3f0282 0x1cd4512804f131a 0x2b0c04d8aab0b66) (w 0x2a3455e8a87153a 0x190c3b5800712ce 0x11c395816b0102 0x1e243d0879f0012)) (q (w 0x11940e9404f8062 0x24018879f009e 0x1cc45564009808e 0x3e2023c6610063) (w 0x8845208a9f0ede 0x284210826d15a2 0x26c350833117b6 0x13e4f280cb1366))) (q (q (w 0x20656286590061 0x25a40238a0b009e 0x2b2400086431572 0x11e0048a8f0e56) (w 0x4023879f0101 0x11e004872b1592 0x592027c09b0331 0x2ab456286b50f3e)) (q (w 0x13c50586610cce 0x11c1dd83ad19de 0x2ae44b489e5151e 0x2456480010c86) (w 0x197c01840478e56 0x245648001008e 0x80c07040098e56 0x26e2018c3451592)))) (q (q (q (w 0x10f421d81ff02fe 0x2e5c4468c83148e 0x301c471859506da 0x16cc0188995022e) (w 0x25bc003823700ae 0x182456480031422 0x11e3988ab316e6 0x39a027c3e7039d)) (q (w 0x2b740278a4706da 0xc508861f008e 0x2b2410340479592 0x1dcc4d38994809f) (w 0x284400380af0062 0x11c56a8ac90006 0x25bc0ff89b90336 0xc60ca804f148e))) (q (q (w 0x7146af82fd0dd5 0xc456e83e70836 0x11c30f804f148e 0x192c0ca403196e6) (w 0x17740cb8a68808f 0x2d0409d88bb148e 0x26e42da8c07029a 0x10840ee89ef0196)) (q (w 0xcc45ee89950b2a 0x320c1f380768103 0x16545b981170102 0x16d45ee841b132a) (w 0x32c4dc81d10662 0x65203bc9ef12de 0x1dc56a80818c8a 0xc432180471422)))))) (q (q (q (q (q (w 0x1c2a018c72b0012 0xc2c02f844d1aee 0x52c20c8bdf17f6 0x187c0a383e506c2) (w 0x11e0ce88f30d8e 0x32cc59c8c7704b1 0x227c60288db1242 0x17e304854d1822)) (q (w 0x177c3a081b50b09 0x1d7c02a849d1236 0x4d40a587c3038e 0x26e402f812b0272) (w 0x184c21786af008e 0x8dc4f882390952 0x187c34a8ab30c12 0x2b240018a110d8e))) (q (q (w 0x232c45c888d00a6 0x291c3988ad5033a 0x2a544b78007009e 0x1dac3cf87a1154a) (w 0x8c56a808116e6 0x1cac018879f1666 0x1cc44d740318012 0x269c2568a22808f)) (q (w 0x1cc44c58a9b19b6 0x108411080470b82 0x1d2c065833117ba 0x13e3988ab0808f) (w 0xdc451e4047808e 0x2adc39983e7175a 0x13c198841b0e62 0x368c026825f008e)))) (q (q (q (w 0x13a023c0010c86 0x193432380470f3e 0x2401880010caa 0x26e428280a48063) (w 0x87410585dd128e 0x22ec5238d6903ba 0x2d0422a836d100a 0x165460388e3112e)) (q (w 0x25bc00380570b66 0xc508811713de 0x51c29040479592 0x1dcc4d3404f8416) (w 0x26e42e0809100a7 0x2b541b68a47009e 0x2844172896f008e 0xd82023cac90006))) (q (q (w 0x8841818aa51ada 0x31d46ae82870b52 0x2b741f0836d148e 0x240018a11008e) (w 0x25bc56483bb0732 0x265408b89ef19de 0xc41db8a2d077a 0x22ec0e140478e56)) (q (w 0x1c845a0830709ee 0x16cc2ca8c070e32 0x2acc19280570d6a 0x27bc328864b15aa) (w 0x534552404f8c86 0x107c52382210276 0x6cc2e082ff04ca 0x32c407809b1372))))) (q (q (q (q (w 0x25bc3a5804f1422 0x13e3218a9513de 0x2b54559832516f5 0x190c4f786510c96) (w 0x291c2ca80ce80ab 0x6cc1108265154a 0x32c04d8c531372 0x13c56e80551422)) (q (w 0xeb400480470c86 0x27bc6778a9512de 0x28b41de8995022e 0x11e3958031076e) (w 0x251c2ed80970191 0x310c5a081f51176 0x14c2ca8c071372 0x105420b8ad5154a))) (q (q (w 0x1e7c3d08b330046 0x33bc08b80470ed6 0x27bc54a8995145a 0xedc1de872b12de) (w 0x13dc48340478062 0x350c39081dd12c6 0x203c35a870100e2 0x25544b68965129a)) (q (w 0x4321895312c2 0x6cc1818718809f 0x26c67786b500a7 0x25e4059898b101e) (w 0xef41d6897b1326 0x301c5a1810c80ab 0x190c3b785b30b2a 0x281202bc1170002)))) (q (q (q (w 0x17e5018a070ce6 0x211c38c86b51535 0x1c604d81b30606 0x8841b88d211471) (w 0x15c02f80711512 0x15e0008643064a 0x6cc132837115c9 0x15c5498a0f0136)) (q (w 0x432183ad19de 0x17e10c89c080af 0x187c027805500ae 0x190c01883bd075a) (w 0x4323864d0caa 0x2dea027c009008e 0x25cc4b28cef101e 0xeb44a9895512da))) (q (q (w 0x281c5bd8a1480af 0xdc435a8a3c80ef 0x6cc18182650e32 0x67c05380a4812f) (w 0x377449e8a8f1356 0x2b8c04b80950136 0x225c446880515de 0x191c3218595180e)) (q (w 0x25e17281170002 0x1c45448c7f1531 0xc9403b80cb012e 0x432386550c86) (w 0x16d42fc89da80e3 0x6cc4db859504ca 0x283c04d80cb0476 0xe6467780711526))))))) (q (q (q (q (q (q (w 0x195432183bd075a 0x17c08b80010c9a 0x1c027805700aa 0x193432a86430062) (w 0x2402380010c8e 0x33bc4078052800f 0x27e45158b050136 0x1c50f8957138a)) (q (w 0x190c01883b7075a 0x4323864d0caa 0x33b2003c009008e 0x33bc0d9837104ca) (w 0x25b44f58a2b0136 0x1c3cf8a93141e 0x432186550c9a 0xc41d683b7008e))) (q (q (w 0x203407040078012 0x612018c34513de 0x11e1108aa50b66 0xf1c56a873b0121) (w 0x9f4023841d0062 0x241457689f48063 0x612023c6570c12 0x82c55289b90b6a)) (q (w 0x11c0ca404f8442 0xb82018c03115ba 0x284400184210c9e 0x1c004804f0062) (w 0x2dcc395896f1592 0x114447180908063 0x3574070404784fa 0x13c4f7804715ba)))) (q (q (q (w 0xc1c5da4047945a 0x193c20f8ab315aa 0xc40786430c92 0x28b402780471422) (w 0xef41db8cef132a 0x1c0048031075a 0x1cac4f7896f1592 0x11e32780728063)) (q (w 0x1e845998ad5154a 0x2439580310f3e 0x194c0004031800e 0x1e00480070062) (w 0x96a004c2fd04e5 0x19dc050403182a6 0x1cac0188006809f 0xd8c1ee81b28063))) (q (q (w 0x228c3fc815b00da 0x2c6c09785c10a9a 0x3dc690826d03ba 0x1cac4f7836f148e) (w 0x14e33f80070222 0x14c56e805900f1 0x1c0a980311422 0x1cac55f8a9513de)) (q (w 0xedc0dc403196e6 0x1c0a9872b0062 0xeec1f0817280a7 0x41c523405599de) (w 0x14c50887d706de 0xeec1d683b7145a 0x2afc4f780070062 0x54c0dc40318e56))))) (q (q (q (q (w 0x1cac02bc00700a7 0x291a038c73300bf 0x1ce09581331782 0x291c13681bd026d) (w 0x1e84552811106de 0x153445187f90cfe 0x1c6398a1100e6 0xc4038872b0046)) (q (w 0xc63958a95157e 0x1d24322819715a9 0x26544a38d5100de 0x15f4111812f0b82) (w 0x34845528b1b03ba 0x4441b78a4701ee 0xc4f78a7d000e 0x28445b9872b1592))) (q (q (w 0x2dca039c72b00e2 0x2b7402c8a4706de 0x54c0388a1100e6 0x1ce39589ef000e) (w 0x1c450880810005 0x2b24039879f15aa 0x15a018c0310e56 0x15e3958031076e)) (q (w 0x66c03687f70a99 0x77458d82a10256 0x348401082651736 0x190c1b78a4701ee) (w 0x15c5088003101e 0x33bc1d683bb1592 0x1c1de8c1b13de 0x1cac01883b7145a)))) (q (q (q (w 0x8c0d68aa480af 0x28b402b876b0f42 0xc41de83b7132a 0xe9a018c0070e56) (w 0x56450b8d53032e 0x17d44fc837902ae 0x15e3b781530222 0x7740cb83a71885)) (q (w 0xcc41bc8421142e 0x15c1c289f91456 0x16241cb40578ede 0xdc02e809c80e3) (w 0x1761118bc10542 0x350c0cb8379142d 0x287c5158a210662 0x190c02b838513f2))) (q (q (w 0x23aa02bc38b0002 0x1ccc02b407386f2 0x27ac198823280af 0x432180571382) (w 0xe1450b40578716 0x41c2825280ef 0x15c39986f10103 0x5c4323824e80af)) (q (w 0x28c2026c9c1009a 0x28fa04bca250142 0x13e5258a39009e 0x190c3238385012d) (w 0x1cc455b40978002 0x27402c8072813b 0x8cc3998153012e 0x4321804d0662)))))) (q (q (q (q (q (w 0xdbc3998a2a809b 0x27ac56c8059148a 0x1360a9804d141e 0xde40d380590a65) (w 0x1934378815302a2 0x4643998001009a 0x402b804d0cb2 0x844510404d8716)) (q (w 0x1dc69083851342 0x17041c5837900c6 0x15e399804d0b66 0x1ccc039c3851389) (w 0xdbc4cf405780ae 0x16a41c58a1513f2 0x1c0188057009a 0xc41bc800680ef))) (q (q (w 0x2b6402c8a66812f 0x2a646a180b68143 0x2ddc02c819707ca 0x25c0508331009e) (w 0x54c30686470cb2 0x15c02680010c86 0x13603b80070062 0x25c47580590139)) (q (w 0xc402b8153009a 0xc40398077000e 0x34c2026c733000e 0xde41c28a170042) (w 0xedc1dd8cef00c6 0x1341db838b00e6 0x1a026c0070062 0x1343cf80310102)))) (q (q (q (w 0x2ac43268aaa8063 0xc63998030809b 0x3dc136805d1549 0x2afc198836f148e) (w 0x54c32d864915aa 0xc32189ef08ca 0xdbc003404f9592 0x251c0cd806e80af)) (q (w 0x88c0ee8b1b132a 0x3dc5528d210436 0x28440278057148e 0x29f44f78a2d00be) (w 0x13e01880070e56 0x41c2873115ed 0x1194003804f00af 0x6dc00e404f8062))) (q (q (w 0x4cc098812d148e 0x2844001865b004e 0x72c4ca83bd00a6 0x8c56a8aa50222) (w 0x1c3958ac9145a 0x1e843cf876b0062 0x1ba408d401d809e 0x424028826d0012)) (q (w 0x190c5078ced169a 0x19945388a7306f2 0x1e7c00e80010cd6 0xc42328007009e) (w 0x2b52004c7330e96 0x1540c78abf0c9e 0xc03c805907ce 0x54c51680531422))))) (q (q (q (q (w 0x2b7439989ef1592 0xc4003872b1666 0xc423280570012 0x19b2003c733000e) (w 0xe3452f40098cc2 0x6ba00ec72b000e 0x7b44c08d530b1a 0xe54529876f134e)) (q (w 0xd8c0ae85c10256 0x10402289a51782 0x24dc12a84d9007a 0xa8417d83290326) (w 0x191c52b826d1b82 0x432189cd0c1a 0x2974528809b1432 0x28cc4ad89fd0cda))) (q (q (w 0x297c0008009003a 0x142011c0070e56 0x295c1368ceb062a 0x1bc432c864d14aa) (w 0x26c00e8a330046 0x244fe864312b6 0x1d2c3958a5f0002 0x28641c2800714a2)) (q (w 0x8e003872b14be 0x8c013c65f0cd9 0x1c3958a5f0002 0x64c1c883628047) (w 0x745198c550542 0x190c4e6895b0136 0x2944011800913fa 0x191c52b865914ba)))) (q (q (q (w 0x1c3958a5f0002 0x1cac52f8a19070a 0x76003866d000e 0x28641b88afd1465) (w 0x256c04d801d14c6 0x9c528800913fa 0x1c3958a5f0002 0x295c323866c8013)) (q (w 0x1cac52f80010012 0x1aec0a74009800e 0x28641c28008803b 0x26003872b14be) (w 0x2452e86590cd9 0x1cac0038a5f0002 0x21c0ed40078e66 0x8e1bd80068013))) (q (q (w 0xec41e086e114f1 0x2d9c6a08014804f 0x8c5084015841a 0x1d8a011c72b145a) (w 0x1222018c1c50dd6 0x23fc28d84910c5e 0x1d940e287630b8a 0xac4300404f8f0e)) (q (w 0x251c2d18c0280a7 0x78c0f58b13132a 0x2a9454a81dd03ce 0xfe01f80b880ab) (w 0x2dd2005c7870015 0x15742f040578ee6 0x1763c783c480b3 0x31202fc56d01b1)))))))) (q (q (q (q (q (q (q (w 0x1e14013406f8b6e 0x1ce0f78832804f 0x76203bc55501e5 0x155448c40798416) (w 0x21e33f83da8103 0x89200dc4270035 0x15b400a40978ee6 0x2760f087da802b)) (q (w 0x1012050c56d03ad 0x81409340a5925e 0x2be2aa82ea814f 0x29200ac79d0029) (w 0x1a2c62e40a58f0e 0x16cc6c080968167 0x2de1be8006812f 0x2da05cc5450c55))) (q (q (w 0x1cac516896f0ab6 0x265414e8188816f 0x190c5168aa5016a 0x1cac56480070316) (w 0x31605b81470046 0x2a540ca864901d1 0x62c05b80c50e2e 0x1cac56480070046)) (q (w 0x1cac0038a2d0056 0x2fec21e801a818b 0x24745a08beb0a7e 0x2afc57587591236) (w 0x12c09581351782 0x2bc1e98ac914fa 0x164c017839b073e 0x1ddc2e081ef1886)))) (q (q (q (w 0x1c5168aa515ba 0x1cac52380c51372 0xe417740af8046 0x4ac075403987e6) (w 0xee63e803b111a 0x694203806b1329 0x228c0ee821710be 0x104641854d1092)) (q (w 0x37040c8812b1222 0x1dd455f826d1782 0x26c01c8ad50c8a 0x291c057803b152a) (w 0x8c0c58643016e 0x2b741e985c11592 0x1c39580c51372 0x28b4003836b032a))) (q (q (w 0x13ac65540398e56 0xee0288ceb1782 0x225430c86df1a35 0x1c42e8406b8f0a) (w 0x1ac57f8d19057a 0x1e144f78027173a 0x336403a85dc804f 0x320c5a0812b1176)) (q (w 0x9c4ca8595180e 0x190c51689ef0136 0x7bc2da8ac90316 0x3144dc8007154a) (w 0x8c05b872b148e 0x18fa038c0390f0a 0x2f041368d911a6a 0x1c454a8649157e))))) (q (q (q (q (w 0x1c0c586430f0a 0x1cac52380391592 0x3f45e040718046 0x196c3bf8abf152a) (w 0x291c0388ad50c8a 0x8c0c580b7145a 0x1cac5528ac9000e 0x1c516836b032a)) (q (w 0x19c66c40718e56 0xfcc57e8bcf08c6 0x2c3c3809b0a4a 0xdc1e780d48017) (w 0x2f04136889d1222 0x2c54a8649157e 0x190c4f787311566 0x1140274075948e))) (q (q (w 0xb3c57f8255009f 0x2afc1368dc10542 0x190c4f7860d0c8a 0x291c04d856d032a) (w 0x2a52057c07515aa 0x1d456a80af01a6 0xe4038836b00eb 0x28b401180b70316)) (q (w 0xe6003872b1592 0x1cc455f86491565 0x2be2ca8d8680e3 0x14a01cc7330071) (w 0x172469f40538456 0x2a5406b805303d2 0x242029caa50f0e 0x24639580390aaa)))) (q (q (q (w 0x32e4071830b0865 0x2de1d081c1157e 0x1543ba89950082 0x297c163812907a6) (w 0x348401a81790f72 0x1704516809b13de 0x2a54552805f15aa 0x2f7419386be80ab)) (q (w 0x371464b81290faa 0xdac52f81790f72 0x17c06b8055148e 0x24404d8aa50aa6) (w 0x28b456e896f152a 0x155401289b90c1a 0x1cac01c85570ab6 0x17f43a3839680ab))) (q (q (w 0xaf425384e9031a 0xa7c0d0846306be 0x440078d950382 0xbbc0508bcf008a) (w 0x26c347892f0a4a 0x210c0fe83e28143 0x19fc1368dc11602 0x101c55f885710b2)) (q (w 0xc643ba80c59972 0xdac52380a115aa 0x251c52f83a107a6 0x85c10f8221132a) (w 0x26e42e0805503ba 0x2a942a989ef004a 0x2a54048809b0aaa 0xe42ad896f0aae)))))) (q (q (q (q (q (w 0x18343958a2d15ba 0x1040f180b680ab 0x1ee41638129132a 0x28b404d803502f2) (w 0x1c5c4dc83d30b82 0xe8418c80c4806b 0x85c10f8995128e 0x17041e9803503ba)) (q (w 0x28b404d87171372 0x1e8456a8a5f0056 0x154c02a876b0f3a 0x1554552855b12de) (w 0x24401c8557152a 0x6543958a2d15ba 0x2a01ac7330e56 0x2bfc027400b8d1e))) (q (q (w 0xa845df82cf1222 0x27bc33f826d1b82 0xd7c14f404f8136 0x5d42f7842b0eca) (w 0x22b44ef848f091a 0x15604d8011001e 0x2444456826b177d 0x87c04d80551716)) (q (w 0xabc05240558442 0x2de04d8cd91b2a 0x189c2a183c70139 0x223436281a511aa) (w 0x17a42a084f5112e 0xb543a4858d03d2 0x120c21582bf0532 0x33457f835f085e)))) (q (q (q (w 0x2b245ce8031014a 0x41403a809b14fa 0x2afc304894703ba 0x4ac00880551566) (w 0x13c00788ad016e 0xdac523821f0016 0x26e410b89950742 0x88452f8787004a)) (q (w 0x24401a8053145a 0x15545528557152a 0xe42a9855b12de 0x36a062c72b13de) (w 0xc4052835f0856 0x22b405b80c50786 0x13c04d8011001e 0xdac52389ef0016))) (q (q (w 0x28b452f8787042e 0xd4029821f0442 0x2a942ab8a950122 0x154c2ad896f0aaa) (w 0x27205bc72b0072 0x2e640388d50172 0x1eec61980c109c1 0x23740d2809d0272)) (q (w 0x1bfc00d8cb311be 0x18442c8823d0dea 0x232c20385410c2a 0x16a405c8857111a) (w 0x120c26282570bfa 0x2941b383c7085e 0xafc45680ef0062 0x336400b8129055e))))) (q (q (q (q (w 0x15405b8911110e 0x2b2455981050c12 0x1d40ee809b14fa 0x2afc4a38ad50632) (w 0x291c4f7800b009e 0x85c4ca83a106d6 0x297c3c380251372 0x14c10f8221145a)) (q (w 0x155c54a8091006a 0x156c4b78555154a 0x1cc439580390aa6 0x1554011400b8e66) (w 0xa5c3958aa50e66 0x27bc5e580268037 0x1c015809b00d6 0x25bc08b89950036))) (q (q (w 0x8e395800b0222 0x2a94088807d12dd 0x26e405a802a804b 0x2b743bb80250096) (w 0x190c0038a7d0046 0x2a94564801b0006 0x25bc08b8995152a 0x1cac0058a2d0222)) (q (w 0x84c5e28abe8047 0x5ec55984ed0c8a 0x1c1ff81030e62 0x2a9456480030c86) (w 0x25bc04d8117132a 0x2b5400d800b0222 0x28b4003802b0e56 0x2344dc40278e56)))) (q (q (q (w 0xdac52380b51222 0x9c01280b109da 0x25bc0118ad50efe 0x28b408b8111132a) (w 0x190c003800b0206 0x2a94564801b0006 0x8e399872b152a 0x2c44dc80df09d9)) (q (w 0x943bb85b30096 0x29f4564810315ba 0x25bc2328573154a 0x58c0b340258222) (w 0x25bc5528bc115fa 0x2acc3248abf0222 0x265400380250e62 0x6c001800b022e))) (q (q (w 0xac39580231592 0x1cac073872b000e 0x6c001802301fe 0x180a011c72b1592) (w 0x24440be80370e26 0x27bc4878bc104da 0x1c43ce85a3042e 0x85c4248a950c86)) (q (w 0x2b2400180070056 0x6c0118117132a 0x2c088896f0206 0x1ba422f40258e56) (w 0x35ac67580510212 0x196c5598a4700ea 0x2a5456a864f157e 0x85c424802506d6))))))) (q (q (q (q (q (q (w 0x4444b78117132a 0x6c56480030046 0x28b4003800b0206 0x2dca001c7330e56) (w 0x212410b8995022e 0x155c4b78aa5152a 0x1cac001855b0aaa 0xe00581030036)) (q (w 0xc2ac8387000d 0x227400e8afe8017 0xdfc4e28a310f0a 0x28402f401b9276) (w 0x6c003401d8ada 0x6e00580030ab2 0xdfc51186471449 0x1c000801b0047))) (q (q (w 0x1a00dc0030ab2 0x96001855906fe 0x2bbc5fd844d0c79 0xe240878956804f) (w 0xe541b1402b86fe 0xf41d88193035e 0xa8416782550082 0x25f42c68dc11272)) (q (w 0x255c6238b630136 0x9c1c481ef1172 0x2bdc51089a10b66 0x1dc40008643138a) (w 0x6c49d802b04da 0xc2ac80070016 0xc2ac800706fe 0x2bdc00a8186804f)))) (q (q (q (w 0x15640038001004a 0x61a00ac0270006 0x944e28af7003a 0xc2ac80070002) (w 0x1e7400d874b0016 0x1c49d8015004e 0x401180030ab2 0x1cc40018559000e)) (q (w 0x5604d8bc88017 0x2a32005c7330015 0x2aaa00dc65f0c8e 0x6e00d8a8b0ca6) (w 0x1b7449c80610fbd 0x2a1c026401d856e 0x1c1bf8a368047 0xc000800b0ab2))) (q (q (w 0x2bfc1b140038e66 0x1cc4001400784da 0x2a4c3268a8c8007 0x340338b4c8017) (w 0xbe415e400d8cfa 0x9e136879a804b 0xd92015c42d1699 0x26c5ed40318042)) (q (w 0xe613383a8806b 0x23542a586311121 0x2a025c45115de 0xccc150400b94e2) (w 0x13e110805e809b 0x1463a982f10da9 0x14e52286651471 0x1565128653143d))))) (q (q (q (q (w 0x17e1f38793166d 0x9941988c870835 0x2a9c3d18ad680c3 0x1b6c647845e80d7) (w 0x1f92038c6390c7a 0x10d4674407585fe 0x236327832c80fb 0x2f041368569067d)) (q (w 0x27639a801a8123 0x11ea048c6430122 0x329a034c0c300d2 0x11a050c2150f4a) (w 0x1cbc14a40478aba 0x35f4047802a814b 0xae09f826d053e 0x2ca047c00313e5))) (q (q (w 0x159c61240b18f16 0x2de3d280b2816b 0x220a05cc7a70051 0xb6c27240c18006) (w 0x321a061c2af059e 0xb5c1ef40c58646 0x83c404832f083e 0x32e3d48b768193)) (q (w 0xaaa01fc2d9007d 0xcc414d40cd8082 0x34e08e8100819f 0xc84248851b0d81) (w 0xc51740d58886 0x36663d876281af 0x1c7c16f83070579 0x22a06dc3910e42)))) (q (q (q (w 0x2e341a0408b865e 0x31443e40df842a 0xfac3b140c5994a 0x287c3328a2a81c3) (w 0x1f406882c881cf 0x310203ecaed1b72 0x1443ab40d18862 0x321c1dc803880a3)) (q (w 0xe6041800f0662 0xd9a041c6ed0c75 0x3b2074cceb00ce 0x1bb2075c21d066a) (w 0x82c27640ef860e 0x12463c869681e7 0xe4416880248093 0x19c00b8886804b))) (q (q (w 0x13604a804c802f 0x19f42b8872f04a1 0x3be077863881ef 0x132027c7a9009d) (w 0x8c4064404d8d1a 0x9601280da8193 0x72068c56501a1 0x24c06a401d855e)) (q (w 0x26c2b6848e8127 0x2460488a1e81ab 0x36e54b86531581 0x15a443d81491781) (w 0x33ac136813f15ee 0x3e6048865f0c86 0x194c07c809d1449 0x1cd453b409d8122)))))) (q (q (q (q (q (w 0x27604e80f9942e 0x361207ec00312e1 0xe2425c89610cbe 0x91c647887a81ff) (w 0x2bdc00d802b027e 0x406048865f0c86 0x118451282491af9 0x24432981010076)) (q (w 0x3fc04e80f90c86 0xee047837f06ea 0x28da048c0030399 0x28742b480451b7a) (w 0x190c5e0802b04da 0x2ad2022c56d0136 0x11404ecac10c8e 0xec048808f06fe))) (q (q (w 0xee0008003052e 0xdfc01d873501ad 0xee001838912e2 0x2922022c00314c1) (w 0x33a048c00301e2 0x32c13680210482 0x190c5248a7b013a 0x844078dd48197)) (q (w 0x23c13681df07ba 0x23c04880ca81e3 0xde400082970006 0xc53080fd0e6a) (w 0xc21140918076 0xec02240918122 0x28dc01581768077 0x277c2168d4f019a)))) (q (q (q (w 0x212401187b90012 0x884027809b0ada 0x2614b8643011e 0xb5c1b8802b14ed) (w 0x7464282bd15ee 0x108401283910a32 0x29cc3d48331083e 0x23c11080090036)) (q (w 0x1ada004c2970c86 0x28fa00dc24501ea 0xdc40108a390ca6 0x6c15e801d00aa) (w 0x941c885190a3e 0x1ea4198841f0842 0xa5c321808f0442 0x3a4013401b8012))) (q (q (w 0x39c1b8805304da 0xa5c321801b0016 0x2e00487350012 0x2b9415b85150105) (w 0x19c1b881b301aa 0x3044f380d70572 0x1cd43dc8a1d0252 0x15b44248de70126)) (q (w 0x24005804f0136 0x24401d8221011e 0x43218003052e 0x284c3338ad68013) (w 0x2b5c3268ac08017 0x2ad43308a128037 0x12742dc8050803b 0x362a011cdf711e2))))) (q (q (q (q (w 0x11240094025964e 0x9e3488643159a 0x29845f280dd18b5 0x265c2b78d9f042e) (w 0x1cdc583811709be 0xee5098027162a 0x19ec54b84490049 0x2cf2022c72d004b)) (q (w 0x156c009864500d6 0x1cb455a85d5159a 0x1134024404f8ad6 0x2b7c06a89bb0b4e) (w 0x45456b85fb041a 0x25c41138d551142 0x11405c8a61009e 0x284c013872d156a))) (q (q (w 0x10c18040498076 0x3ec4ef80671106 0x25c42b7802502be 0xec50980270e5a) (w 0x112012c0490c3e 0xec5098025009e 0x1e343d180ee804b 0x15ac59e826d03be)) (q (w 0x2c5405c83b28077 0x1265848310808b 0x2c54022800d018d 0x1241b58b14808b) (w 0xea027c5d50ade 0x29245a6800d08b6 0x1144b88027009e 0x3650980251582)))) (q (q (q (w 0xf1c3b580e300d5 0xd9c1b2873f04ae 0x2a5c0358028804b 0xa62ea86490c8a) (w 0x5c6ca824d08c5 0x17ec10b89df0922 0x25c40aa809b110e 0x154c2ad84490e7e)) (q (w 0x2b3430f80290026 0x1cb455a8737160e 0x5e0068a13004e 0x17542b5836b0091) (w 0xee5e08a49162a 0x2b34035865b0025 0x25c2022c72d156a 0x11240228d5506de))) (q (q (w 0x2c5401385d5152e 0x2b045e08a490076 0x36509800d002e 0x5e54b84490089) (w 0x169c5e080251581 0x2b7c00b8547050a 0x17542b78d550f1a 0x1cb455a80270256)) (q (w 0x2b040148012802f 0x4cc2ad8a491782 0x34095801712e2 0x284c566872d156a) (w 0x4ac0978680801b 0x36055800c802f 0x9632180f10139 0xf1c1e98c151375))))))))) (q (q (q (q (q (q (q (w 0x34b402e8ade804f 0x2b5c0068aa70ee6 0x9b404380708053 0x2dc5fc87d88077) (w 0x19242a68a970256 0xcc455a803b1582 0x116321872d1a7a 0x12656b864507a1)) (q (w 0x15540fc850f13a5 0x26404d894912e2 0x2ad40d9865b152e 0x2f0408483dd0256) (w 0x2b041368db303be 0xa402e8adf0092 0x34553864315ae 0xdc06182548053))) (q (q (w 0x1261988cb1019e 0x840ad80c31b95 0x265c653806103ba 0x320c45185950ff2) (w 0x27cc56f85b3008a 0x137c2a9800d154e 0x2a5c05b8971002e 0x12455a8ac10c92)) (q (w 0x1cbc1988d3d0076 0x190c01487a50e5a 0x16a46b389968043 0x841f3807f00c2) (w 0x25c426f80170092 0x2b043248a97016e 0xcc455a85530076 0x1e94396872f1a7a)))) (q (q (q (w 0x2a9c32189f30052 0x340c3b24017801a 0x2b6a010c5a90b6a 0x92004c00d0012) (w 0x18c006ca2f0e6a 0xe24530838b070a 0x2b6c00083791492 0x28bc0df8702804b)) (q (w 0x2c00d8a7b0e6a 0x2d32014cadb0002 0xdfc5178569068e 0x190c4f9826d027e) (w 0x2b6c01289710002 0x28ba01dcadb070e 0x11604e837f0e6a 0x73456d80010076))) (q (q (w 0x1cd40b4403b95b6 0x2b6c000809d0093 0x26ec14280ae809f 0x342c1a08079132e) (w 0xcc457d809b1272 0xddc5178a130e6a 0x27cc524804f06e2 0x944b880010aaa)) (q (w 0x245538adb0ede 0x364d3800c809f 0x265c00681f31375 0xb64f98331005a) (w 0x7439a80a3145d 0x2984027802d00a3 0x42aa80290076 0x1dbc2d9802512e2))))) (q (q (q (q (w 0x245538adb15be 0x2b6c02880008053 0x26ec0068284805b 0x1dbc2d980010aaa) (w 0x1eb45538adb15be 0x3601680090052 0xa8c54b803f0915 0x25427b846b01d6)) (q (w 0x7d445d894916be 0x40c05a8c431682 0x1134095800d01e6 0x190c2aa888f0a9a) (w 0x2b7c3b785b30002 0xb43d5833115b6 0x944b880290f5a 0x2455389970b2a))) (q (q (w 0x514123808a801b 0x7d427689bb1292 0x28bc08181dd03ca 0x22e460380b5188e) (w 0x3444d8aef1682 0x43218555132e 0x2b6c56f876f0b66 0xa43d6802d154e)) (q (w 0x3601289710012 0x27cc0a380a702d9 0x9b4125809c8077 0x220c11680370546) (w 0xfe32181410286 0x363c12b803515f5 0x28bc61f83b506ba 0xfc524837107ae)))) (q (q (q (w 0x13b4095803b1376 0x1eac19885b30002 0x1eb40068215005a 0x212c01289710052) (w 0x1dbc60289211146 0x245538adb15be 0xa8413587028077 0x48c1168883145e)) (q (w 0x190c01d8121023a 0x1eac1988adb0002 0x2401487ad005a 0xee006802512e2) (w 0xe41428ccd0139 0x220c150826b04de 0x13b408e8123045a 0xec2a6812b0c36))) (q (q (w 0xb4198800d042a 0x16cc01487ad0f56 0x2a9c2aa89f315be 0x2b6c00086430012) (w 0x272006c02512e2 0x220c151826f0492 0x28bc092811f045a 0x5a2014c6430e06)) (q (w 0x36a401b8883023e 0x2b6c00086430052 0xa6524802512e2 0x29ea016c37115b5) (w 0xdd453083310e6a 0x2924014802d145e 0x3362014cadb0002 0x1d3c6be8df5059e)))))) (q (q (q (q (q (w 0xb61ab89f31106 0xc04194816119b1 0xac15180db0036 0xb400780410086) (w 0x3e32189f3045a 0x265c4dd8d110451 0x50c08e8b3f18b2 0xa440b8a2f001e)) (q (w 0x40048aa70aaa 0x34012897115b6 0xa61a18ada801f 0xac06d80150035) (w 0x27200ac64313e6 0x90c122802d027e 0x11200ac643002a 0xa45248015000e))) (q (q (w 0x2b6c00089f314c2 0xa6006802512e2 0xb4198824b0545 0x50c00d809d045a) (w 0x27cc00a8cd9000e 0x33c461040078c86 0x1e4c032827b01be 0x27401a87350662)) (q (w 0x1c4f980db0036 0x1c0248a48802b 0x944b8800d0052 0x375a00dcadb0002) (w 0x1e4c36c809b112a 0x6c53d8afb0662 0x2b6c0008643002a 0xa4006802512e2)))) (q (q (q (w 0x1c7c36c809c802b 0x28bc2ee84f70e6a 0x376c08b88b90662 0x36246418aef0ed6) (w 0x265c2da85951aea 0x77410a89bb050a 0x292400a84ed01e6 0x15540078029000e)) (q (w 0x43218009154e 0x34012897115b6 0x17c0708276800f 0x2982007c6d90f26) (w 0x1a423d800f070e 0x2c00e86551582 0x400680071426 0x44c58a400195b6))) (q (q (w 0x197456b40078002 0x2e39680b7156a 0x28ba006c66307a1 0x2c4b8872f0702) (w 0x1c530800d152e 0x28ba003ca130002 0x439b8b070302 0x3628481a28017)) (q (w 0x301a007c077132d 0x26ec4a48595017a 0x854105821d132e 0x24553855503ba) (w 0x6e1f380d8802b 0x4ac57780210a99 0x265c6038c59111a 0x28bc00a801b018a))))) (q (q (q (q (w 0x2a9c2aa89f30e5e 0x292456b80010012 0x3194509401b8016 0x2c54000401d8002) (w 0x6c4b883810043 0x45308a13163a 0x2a5c00683d08037 0x36740d885710b1a)) (q (w 0xee40728883023a 0x269c4cb8931015a 0x373c1b389bb0656 0x2924000855517f2) (w 0x2b7c3b985b30016 0x360048aa715ae 0x36740b78571013d 0x6c2008c011023a))) (q (q (w 0x1cb41dc8ab50356 0x15c40198a970062 0x27cc090859d02de 0x1dcc2d980010aaa) (w 0x220a012c009154e 0x7b45f940118022 0xf9404b89bb0cf6 0x2b0413a8361078e)) (q (w 0x155454b804700f6 0x292400080071426 0x143c3b985b30016 0x212014c009154e) (w 0x292400080290ae2 0x9400840298016 0x143c0058a490002 0x460048aa71292)))) (q (q (q (w 0xa4008823f132d 0x344a48c8b0a1e 0x2b5c56f87731426 0x14b2006c009154e) (w 0xe4c20a84a70946 0x2a5c02b858d0362 0x2a406281790ae2 0x1bc09089490112)) (q (w 0x2bbc4d388b9132e 0x50c3a7854d1376 0x27cc006812b028e 0x2c52480010aaa) (w 0x2b5c56f87730b66 0x8400a8009154e 0x2b5c00d801d12e2 0x37a443e400d94c2))) (q (q (w 0x45c4a48727043a 0x2c5441181bb1812 0x224c3e5887504fe 0x265c2ca8c19112e) (w 0x2dc0508a970cf6 0x24553855513e6 0x2ad43d280071426 0x2c524800d0e5a)) (q (w 0x25c2003ca610002 0x2c5450980070702 0xdec01040078002 0x4a003ca13000e) (w 0x2a9c0038acd0aaa 0x196c1e8400b8012 0x25c417b800d952e 0x11a400c853e8023))))))) (q (q (q (q (q (q (w 0x4f40aa8a9709f6 0x2bbc2a4854d0256 0x178c45d88b91682 0x545248b330b66) (w 0x2a0456683ff002e 0x1cdc0048aa70aaa 0x563b580070002 0x36005800d0001)) (q (w 0x316a00cc7b903e1 0x2b04310875d03be 0x29843968ab50c8a 0x2455380150f5e) (w 0x4432186f112e2 0x5600080070016 0x8244cb82291375 0x2455385550426))) (q (q (w 0x1ee402183128037 0x124400d88a102aa 0x2a5c04a8571091e 0x13dc28785091292) (w 0x190c008876b002a 0x25c40048aa70016 0x3a008c001000e 0x245538103023a)) (q (w 0x5bc0a18c5a801f 0x2f4a00ac971001e 0x5bc076812b09ee 0x15543b58041007a) (w 0x245538c390b66 0x25c404a83330546 0x40038ad70d1a 0x220c1358c5a803b)))) (q (q (q (w 0x2540268015003a 0x1e945308971000e 0x40088c3915ae 0x11a44cd8022802b) (w 0x3444478ae1089e 0x22e45a08aef1602 0x155428585e31176 0x28d42f1401d8b66)) (q (w 0x2f0454b86fd1582 0x24553855502aa 0x2f92010c0070002 0x1cc4cb86fd0ae2) (w 0x51c6a989bb0b2a 0x8409581430e9e 0x16cc00a836b1492 0x1dac3d28c3914c2))) (q (q (w 0x25c40048aa70aaa 0x4456b8001000e 0x226c02c807c802b 0x2b84324858f10de) (w 0x2b0430480810096 0x1cb40528ab50cf6 0x2455385551502 0x8654b8001000e)) (q (w 0x22ec447846b0bb9 0x15544468b4115de 0x2d2444740238b66 0x8c29c846908da) (w 0x11ca011c5b30aaa 0x6cc1a8806d0a6e 0xe444e18075046a 0x2f3421083410732))))) (q (q (q (q (w 0x178c3bb8a610662 0x1f2c2ca899713e6 0x22e444f88751146 0x4f402d402595de) (w 0x13405d800504ae 0x1bf45f4849d0a7e 0x13dc27c846f08da 0x15545408acd004a)) (q (w 0x8c2c9858f0d1a 0x84524833b0016 0x540598a970b66 0x4456b8001000e) (w 0x227c0048aa712e2 0x188a002c89b1682 0x14229844f08d2 0x2a04566889b1682))) (q (q (w 0x8c2c9858f0aaa 0x540598a970016 0x25c40088ad70002 0x34a002c009154e) (w 0x3dc13788830306 0xa14560861b0e5a 0x142a68ae10256 0x2c0118595132e)) (q (w 0x2a9c2aa85b30042 0x2a5c346873f0012 0x400380150166 0x164b8801115ae) (w 0x2ad456086490025 0x2b7c396822f0043 0x540598a97000a 0x245538555159a)))) (q (q (q (w 0x2b5c000800712e2 0x8454b40058022 0x2b34058872d045e 0x25c40048aa70aaa) (w 0x4456b8001000e 0x1cc09c801c802b 0x252437e89bb0eee 0x854109820114c2)) (q (w 0x2a5c0118595132e 0x2a9c2aa8a81159a 0x1f74142401d8012 0x1dc4cb82010242) (w 0x4ac0ba8103001e 0x1c4b88009154e 0x72405f82f4801f 0x26ec013882b005e))) (q (q (w 0x265c2f1820109fe 0x164c52481a51172 0x228c577858f0b2a 0x3c2a68d5306d6) (w 0x1dac530801b1292 0xbdc04d80b70ae2 0x2b7c2d9800b003a 0x4456b8005002a)) (q (w 0x2a9c2aa8a81159a 0x25c400380010012 0x29841978948800b 0x26ec15081ef03da) (w 0x110400c814500ca 0x2522007c09b03ba 0x7d40208a610116 0x3c4cb812903ee)))))) (q (q (q (q (w 0x15c445081550f72 0x3e0ee809b0d22 0x2b0433d85090119 0x1a3433e868715ae) (w 0x40048aa70aaa 0x2b5a008ca97000e 0x32459987a500ae 0x25419780110546)) (q (w 0x26ec4a488751176 0x7d453088931682 0x16540fb8c0703ca 0x3c54b87370aaa) (w 0x1c1a28971000a 0x460048aa70002 0x2b5a00ac01f00f1 0x1c4b8800f001a))) (q (q (w 0x360048aa70002 0x66003826d18b5 0x9140a281a918b5 0x2b043248ab50496) (w 0x3c54b89f30032 0x4c000834512e2 0x26ec2aa8acd000e 0x24553800503de)) (q (w 0x25402683330546 0x1c4b881fb1292 0x340048aa70002 0x2522007c345000a) (w 0x26ec03a81ed009a 0x1e9419880150682 0x27cc006800f14c2 0x25c41a28009154e)))) (q (q (w 0x140ee8001000e 0x2a002c011132e 0x31a002c0050c86 0x15545668013002e) (w 0x1c0028009154e 0x2c5400283b30002 0x30002 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h42 h43 h58 h59 h62 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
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
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,Z4021,Z804,Z804⟩,(R u28 Z1613 28),Z2484⟩,⟨⟨Z174,Z3670,Z174,Z174⟩,⟨(R u28 Z1000 28),(R Z4099 u62 62),(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z1853,Z2684⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3858,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),Z2022,Z2875⟩,⟨⟨(R Z643 u5 5),Z3946,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u28 Z1408 28),(R u37 Z2285 37),(R Z3288 u62 62)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3506,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z822,Z4041,Z822,Z822⟩,(R Z1658 u92 92),Z2600⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R Z1040 u92 92),Z4136,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,Z1215,Z2052,Z2911⟩,⟨⟨Z705,Z3964,Z705,Z705⟩,Z1512,Z2369,Z3306⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z4059,Z920,Z920⟩,Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨(R u21 Z1077 21),(R Z4152 u62 62),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1933 101),Z2803⟩,⟨⟨Z539,Z3911,Z539,Z539⟩,(R u57 Z1251 57),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z745,Z3982,Z745,Z745⟩,Z1546,(R u43 Z2401 43),Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z957,(R Z4077 u62 62),Z957,Z957⟩,(R Z1815 u107 107),Z2662⟩,⟨⟨Z378,Z3810,Z378,Z378⟩,(R u85 Z1112 85),Z1983,Z2841⟩,⟨⟨Z595,Z3928,Z595,Z595⟩,(R (R Z1388 u89 89) u92 92),(R u43 Z2231 43),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z779,Z4004,Z779,Z779⟩,Z1583,Z2459,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,Z4027,Z808,Z808⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z178,Z3690,Z178,Z178⟩,⟨Z1016,Z4105,Z1016,Z1016⟩,Z1866,Z2689⟩,⟨⟨(R u42 Z466 42),Z3862,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u85 Z1171 85),Z2028,Z2882⟩,⟨⟨Z650,Z3952,Z650,Z650⟩,(R u28 Z1413 28),(R u101 Z2317 101),Z3294⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4045,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59)⟩,⟨⟨Z284,Z3737,Z284,Z284⟩,⟨(R u21 Z1050 21),Z4140,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z510 u106 106),Z3896,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1221,Z2056,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z719,Z3968,Z719,Z719⟩,Z1527,Z2382,Z3310⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z924,(R Z4063 u62 62),Z924,Z924⟩,(R Z1762 u106 106),Z2650⟩,⟨⟨Z334,Z3774,Z334,Z334⟩,⟨(R u21 Z1083 21),Z4156,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1938 101),Z2812⟩,⟨⟨Z546,(R Z3916 u62 62),Z546,Z546⟩,Z1296,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R Z3208 u125 125)⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,Z1556,Z2416,Z3338⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z4085,Z969,Z969⟩,Z1821,Z2666⟩,⟨⟨Z403,Z3820,Z403,Z403⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z2851⟩,⟨⟨Z602,Z3934,Z602,Z602⟩,(R (R Z1393 u89 89) u123 123),(R u42 Z2237 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z784,Z4009,Z784,Z784⟩,Z1587,Z2465,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4031,Z813,Z813⟩,Z1642,(R Z2562 u58 58)⟩,⟨⟨Z182,Z3710,Z182,Z182⟩,⟨Z1022,Z4109,Z1022,Z1022⟩,Z1870,Z2693⟩,⟨⟨(R u42 Z475 42),Z3868,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1194,Z2034,Z2889⟩,⟨⟨Z671,Z3956,Z671,Z671⟩,(R u85 Z1475 85),(R u42 Z2336 42),Z3298⟩⟩,⟨⟨⟨Z61,Z3525,Z61,Z61⟩,⟨(R u85 (R u65 Z862 65) 85),Z4049,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u42 Z1723 42),Z2627⟩,⟨⟨Z291,Z3752,Z291,Z291⟩,⟨(R u85 Z1061 85),Z4144,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1905,(R Z2777 u62 62)⟩,⟨⟨(R u43 Z521 43),Z3900,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1226,Z2060,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z723,Z3974,Z723,Z723⟩,Z1536,(R u43 Z2387 43),Z3315⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3608,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,Z4067,Z932,Z932⟩,(R u43 Z1773 43),Z2654⟩,⟨⟨(R Z350 u69 69),Z3780,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1104 85),Z4160,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1959 37),Z2823⟩,⟨⟨(R Z564 u107 107),Z3920,(R Z564 u107 107),(R Z564 u107 107)⟩,(R Z1313 u58 58),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3226⟩,⟨⟨Z762,Z3991,Z762,Z762⟩,Z1562,(R Z2430 u107 107),Z3351⟩⟩,⟨⟨⟨Z148,Z3653,Z148,Z148⟩,⟨Z979,Z4089,Z979,Z979⟩,Z1839,Z2676⟩,⟨⟨(R u1 Z408 1),Z3825,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z2859⟩,⟨⟨Z613,(R Z3938 u62 62),Z613,Z613⟩,(R u28 Z1398 28),Z2269,Z3271⟩,⟨⟨Z788,(R Z4013 u62 62),Z788,Z788⟩,Z1592,Z2472,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z817,Z4035,Z817,Z817⟩,(R Z1653 u92 92),Z2586⟩,⟨⟨Z186,Z3716,Z186,Z186⟩,⟨(R Z1036 u92 92),Z4113,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1879 37),Z2697⟩,⟨⟨(R u42 Z479 42),Z3881,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1202,Z2045,Z2907⟩,⟨⟨Z684,Z3960,Z684,Z684⟩,Z1500,(R Z2353 u62 62),Z3302⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4053,Z899,Z899⟩,Z1728,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z298 u69 69),Z3758,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1068 85),Z4148,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1911 37),Z2793⟩,⟨⟨(R u43 Z530 43),Z3904,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1232,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,Z1540,(R u43 Z2394 43),Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z943,Z4073,Z943,Z943⟩,Z1788,Z2658⟩,⟨⟨Z363,Z3787,Z363,Z363⟩,⟨(R u85 Z1108 85),Z4164,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1969 37),Z2837⟩,⟨⟨(R u28 Z577 28),Z3924,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u28 Z1349 28),(R u43 (R u42 Z2226 42) 43),(R Z3236 u59 59)⟩,⟨⟨Z774,Z4000,Z774,Z774⟩,Z1573,Z2438,Z3390⟩⟩,⟨⟨⟨Z159,Z3661,Z159,Z159⟩,⟨Z985,Z4095,Z985,Z985⟩,Z1844,Z2680⟩,⟨⟨(R Z429 u41 41),Z3830,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u85 Z1157 85),Z2016,Z2865⟩,⟨⟨(R Z617 u92 92),Z3942,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u28 Z1404 28),(R (R Z2273 u106 106) u107 107),Z3281⟩,⟨⟨Z795,Z4017,Z795,Z795⟩,Z1598,Z2478,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z805,Z4022,Z805,Z805⟩,(R u28 Z1624 28),Z2485⟩,⟨⟨Z175,Z3680,Z175,Z175⟩,⟨(R u28 Z1006 28),(R Z4100 u62 62),(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z1856,Z2685⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R u85 Z1168 85),Z2025,Z2878⟩,⟨⟨Z645,Z3947,Z645,Z645⟩,(R u28 Z1409 28),(R u37 Z2290 37),Z3291⟩⟩,⟨⟨⟨Z35,Z3509,Z35,Z35⟩,⟨Z823,Z4042,Z823,Z823⟩,Z1659,Z2601⟩,⟨⟨Z258,Z3724,Z258,Z258⟩,⟨(R Z1041 u92 92),Z4137,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,Z1216,Z2053,(R u57 Z2923 57)⟩,⟨⟨Z712,Z3965,Z712,Z712⟩,Z1514,Z2371,Z3307⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z4060,Z921,Z921⟩,Z1754,Z2647⟩,⟨⟨(R Z323 u5 5),Z3763,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1080 21),Z4153,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1934 101),Z2804⟩,⟨⟨Z541,Z3913,Z541,Z541⟩,Z1256,(R u43 Z2175 43),(R u57 Z3118 57)⟩,⟨⟨Z746,Z3983,Z746,Z746⟩,Z1547,Z2406,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,Z4078,Z959,Z959⟩,(R Z1817 u107 107),Z2663⟩,⟨⟨Z379,Z3811,Z379,Z379⟩,Z1128,(R u101 Z1985 101),Z2842⟩,⟨⟨Z596,Z3931,Z596,Z596⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u43 Z2232 43),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z780,Z4006,Z780,Z780⟩,Z1584,Z2460,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z809,Z4028,Z809,Z809⟩,Z1636,Z2511⟩,⟨⟨Z179,Z3696,Z179,Z179⟩,⟨Z1018,Z4106,Z1018,Z1018⟩,Z1867,Z2690⟩,⟨⟨(R u42 Z469 42),Z3863,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1182,Z2029,Z2884⟩,⟨⟨(R Z665 u69 69),Z3953,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u28 Z1414 28),(R (R Z2325 u105 105) u125 125),Z3295⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4046,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59)⟩,⟨⟨Z286,Z3742,Z286,Z286⟩,⟨(R u21 Z1053 21),Z4141,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u101 Z1898 101),Z2753⟩,⟨⟨Z512,Z3897,Z512,Z512⟩,Z1222,Z2057,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z720,Z3969,Z720,Z720⟩,Z1529,(R u43 Z2383 43),Z3311⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z4064,Z925,Z925⟩,(R Z1763 u106 106),Z2651⟩,⟨⟨Z346,Z3775,Z346,Z346⟩,⟨(R u21 Z1085 21),Z4157,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1940 101),Z2813⟩,⟨⟨Z550,Z3917,Z550,Z550⟩,(R u28 Z1299 28),(R u43 (R Z2192 u41 41) 43),Z3211⟩,⟨⟨Z750,Z3987,Z750,Z750⟩,Z1557,Z2417,Z3339⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨Z970,Z4086,Z970,Z970⟩,Z1824,Z2667⟩,⟨⟨Z404,Z3821,Z404,Z404⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z2855⟩,⟨⟨Z604,Z3935,Z604,Z604⟩,(R u28 Z1395 28),Z2266,Z3264⟩,⟨⟨Z785,Z4010,Z785,Z785⟩,Z1588,Z2467,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,(R Z4032 u62 62),Z814,Z814⟩,Z1646,(R Z2563 u58 58)⟩,⟨⟨Z183,Z3712,Z183,Z183⟩,⟨Z1025,Z4110,Z1025,Z1025⟩,(R u37 Z1873 37),Z2694⟩,⟨⟨Z476,Z3871,Z476,Z476⟩,Z1196,Z2035,Z2901⟩,⟨⟨Z678,Z3957,Z678,Z678⟩,(R u85 Z1481 85),(R u42 Z2340 42),Z3299⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4050,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1724,Z2630⟩,⟨⟨Z293,Z3754,Z293,Z293⟩,⟨(R u85 Z1062 85),Z4145,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1906 37),(R Z2778 u62 62)⟩,⟨⟨(R u43 Z522 43),Z3901,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1227,Z2061,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z724,Z3975,Z724,Z724⟩,Z1537,(R u43 Z2388 43),Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3611,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z4070,Z933,Z933⟩,(R u43 Z1774 43),Z2655⟩,⟨⟨(R Z352 u69 69),Z3782,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1105 85),Z4161,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1960 37),Z2824⟩,⟨⟨Z565,Z3921,Z565,Z565⟩,Z1331,Z2223,(R Z3232 u59 59)⟩,⟨⟨Z771,Z3993,Z771,Z771⟩,Z1563,(R Z2434 u107 107),Z3352⟩⟩,⟨⟨⟨Z152,Z3654,Z152,Z152⟩,⟨Z980,Z4090,Z980,Z980⟩,Z1840,Z2677⟩,⟨⟨(R u1 Z411 1),Z3826,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1145 21),(R u101 Z2000 101),Z2860⟩,⟨⟨(R Z614 u92 92),Z3939,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u28 Z1399 28),(R (R Z2270 u106 106) u107 107),Z3272⟩,⟨⟨Z790,(R Z4014 u62 62),Z790,Z790⟩,Z1595,Z2473,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z819,Z4036,Z819,Z819⟩,(R Z1654 u92 92),(R u122 Z2587 122)⟩,⟨⟨Z187,Z3718,Z187,Z187⟩,⟨(R Z1037 u92 92),Z4133,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1882 37),Z2699⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,Z1205,Z2048,Z2908⟩,⟨⟨Z687,Z3961,Z687,Z687⟩,Z1501,Z2358,Z3303⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z4056,Z901,Z901⟩,(R u42 Z1729 42),(R Z2643 u113 113)⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨(R u85 Z1073 85),Z4149,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1913 37),Z2794⟩,⟨⟨(R u43 Z531 43),Z3905,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u57 Z1239 57),(R u42 (R Z2139 u41 41) 42),(R u122 Z3090 122)⟩,⟨⟨Z736,(R Z3979 u62 62),Z736,Z736⟩,Z1541,(R u43 Z2395 43),Z3322⟩⟩,⟨⟨⟨Z113,Z3617,Z113,Z113⟩,⟨Z946,Z4074,Z946,Z946⟩,Z1797,Z2659⟩,⟨⟨Z371,Z3789,Z371,Z371⟩,⟨(R u85 Z1109 85),(R Z4165 u62 62),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1970 37),Z2838⟩,⟨⟨Z587,Z3925,Z587,Z587⟩,Z1358,(R u43 (R u42 Z2227 42) 43),(R Z3237 u59 59)⟩,⟨⟨Z775,Z4001,Z775,Z775⟩,Z1574,Z2456,Z3392⟩⟩,⟨⟨⟨Z160,Z3663,Z160,Z160⟩,⟨Z988,Z4096,Z988,Z988⟩,Z1846,Z2681⟩,⟨⟨(R u65 Z434 65),Z3833,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),Z2017,Z2866⟩,⟨⟨Z619,Z3943,Z619,Z619⟩,(R u28 Z1405 28),Z2276,Z3282⟩,⟨⟨Z797,Z4018,Z797,Z797⟩,Z1599,Z2481,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z806,Z4025,Z806,Z806⟩,(R u28 Z1625 28),Z2486⟩,⟨⟨Z176,Z3686,Z176,Z176⟩,⟨(R u28 Z1007 28),Z4101,(R u28 Z1007 28),(R u28 Z1007 28)⟩,Z1862,Z2686⟩,⟨⟨(R u42 Z463 42),Z3860,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1169 85),Z2026,Z2880⟩,⟨⟨Z647,Z3948,Z647,Z647⟩,(R u28 Z1410 28),(R Z2299 u41 41),Z3292⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z827,Z4043,Z827,Z827⟩,(R u37 (R u1 Z1666 1) 37),Z2613⟩,⟨⟨Z261,Z3733,Z261,Z261⟩,⟨(R u21 Z1044 21),Z4138,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z499,Z3891,Z499,Z499⟩,Z1217,Z2054,(R u57 Z2925 57)⟩,⟨⟨Z716,Z3966,Z716,Z716⟩,Z1517,Z2375,Z3308⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4061,Z922,Z922⟩,(R Z1759 u106 106),Z2648⟩,⟨⟨Z331,Z3764,Z331,Z331⟩,⟨(R u21 Z1081 21),Z4154,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1936 101),Z2806⟩,⟨⟨Z543,Z3914,Z543,Z543⟩,Z1288,(R u43 Z2179 43),(R Z3129 u62 62)⟩,⟨⟨Z747,Z3984,Z747,Z747⟩,Z1551,Z2411,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z4079,Z967,Z967⟩,Z1818,Z2664⟩,⟨⟨Z400,Z3816,Z400,Z400⟩,Z1129,(R u101 Z1986 101),Z2849⟩,⟨⟨Z598,Z3932,Z598,Z598⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u42 Z2234 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z781,Z4007,Z781,Z781⟩,Z1585,Z2461,Z3403⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3465,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z810,Z4029,Z810,Z810⟩,Z1640,Z2541⟩,⟨⟨Z180,Z3707,Z180,Z180⟩,⟨Z1019,Z4107,Z1019,Z1019⟩,Z1868,Z2691⟩,⟨⟨(R u42 Z472 42),Z3864,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1191,Z2030,Z2885⟩,⟨⟨(R Z666 u69 69),Z3954,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u28 Z1415 28),Z2329,Z3296⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4047,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59)⟩,⟨⟨Z287,Z3746,Z287,Z287⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4142,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1901 101),Z2765⟩,⟨⟨(R u43 Z516 43),Z3898,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1223,Z2058,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z721,Z3972,Z721,Z721⟩,Z1530,Z2385,Z3313⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,Z4065,Z930,Z930⟩,Z1765,Z2652⟩,⟨⟨(R Z347 u69 69),Z3776,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1102,(R Z4158 u62 62),Z1102,Z1102⟩,(R u101 Z1941 101),Z2814⟩,⟨⟨Z555,Z3918,Z555,Z555⟩,(R u28 Z1300 28),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3219⟩,⟨⟨Z751,Z3988,Z751,Z751⟩,Z1560,Z2418,Z3341⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z971,Z4087,Z971,Z971⟩,Z1830,Z2674⟩,⟨⟨Z405,Z3822,Z405,Z405⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2856⟩,⟨⟨Z606,Z3936,Z606,Z606⟩,(R u28 Z1396 28),Z2267,Z3269⟩,⟨⟨Z786,Z4011,Z786,Z786⟩,Z1589,Z2468,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,Z4033,Z815,Z815⟩,Z1647,(R Z2565 u58 58)⟩,⟨⟨Z184,Z3713,Z184,Z184⟩,⟨Z1027,Z4111,Z1027,Z1027⟩,(R u37 Z1874 37),Z2695⟩,⟨⟨(R u42 Z477 42),Z3875,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1197,Z2042,Z2905⟩,⟨⟨Z679,Z3958,Z679,Z679⟩,(R u85 Z1487 85),(R u42 Z2342 42),Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4051,Z883,Z883⟩,(R u42 Z1726 42),Z2639⟩,⟨⟨(R Z296 u69 69),Z3755,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1064 85),(R Z4146 u62 62),(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1907 37),Z2790⟩,⟨⟨(R u43 Z525 43),Z3902,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1228,(R u42 Z2128 42),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z725,Z3976,Z725,Z725⟩,Z1538,(R u43 Z2389 43),Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z4071,Z934,Z934⟩,(R u43 Z1782 43),Z2656⟩,⟨⟨Z353,Z3784,Z353,Z353⟩,⟨(R u85 Z1106 85),Z4162,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1961 37),Z2829⟩,⟨⟨Z566,Z3922,Z566,Z566⟩,(R (R Z1335 u89 89) u92 92),(R u43 (R u42 Z2224 42) 43),(R Z3233 u59 59)⟩,⟨⟨Z772,Z3994,Z772,Z772⟩,Z1569,Z2435,Z3355⟩⟩,⟨⟨⟨Z153,Z3656,Z153,Z153⟩,⟨Z982,Z4092,Z982,Z982⟩,Z1842,Z2678⟩,⟨⟨(R u1 Z414 1),Z3828,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1154,Z2009,Z2861⟩,⟨⟨(R Z615 u92 92),Z3940,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u28 Z1401 28),(R (R Z2271 u106 106) u107 107),Z3273⟩,⟨⟨Z792,Z4015,Z792,Z792⟩,Z1596,Z2474,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z820,Z4037,Z820,Z820⟩,(R Z1655 u92 92),(R Z2590 u113 113)⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨Z1038,Z4134,Z1038,Z1038⟩,(R u37 (R Z1888 u5 5) 37),Z2700⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,Z1213,Z2049,Z2909⟩,⟨⟨Z694,Z3962,Z694,Z694⟩,Z1503,Z2359,Z3304⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,Z4057,Z903,Z903⟩,(R u42 Z1732 42),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z305,Z3760,Z305,Z305⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4150,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1914 37),Z2799⟩,⟨⟨(R u43 Z532 43),Z3906,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u57 Z1242 57),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3095⟩,⟨⟨Z737,Z3980,Z737,Z737⟩,Z1542,(R u43 Z2399 43),Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z954,Z4075,Z954,Z954⟩,Z1801,Z2660⟩,⟨⟨Z374,Z3791,Z374,Z374⟩,⟨(R u85 Z1110 85),Z4166,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1971 37),Z2839⟩,⟨⟨Z592,Z3926,Z592,Z592⟩,(R Z1367 u59 59),(R u43 Z2228 43),Z3246⟩,⟨⟨Z777,Z4002,Z777,Z777⟩,Z1580,Z2457,Z3394⟩⟩,⟨⟨⟨Z162,Z3665,Z162,Z162⟩,⟨Z989,Z4097,Z989,Z989⟩,Z1849,Z2682⟩,⟨⟨(R u65 Z437 65),Z3835,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),Z2019,Z2869⟩,⟨⟨Z621,Z3944,Z621,Z621⟩,(R u28 Z1406 28),(R u37 Z2278 37),Z3283⟩,⟨⟨Z798,Z4019,Z798,Z798⟩,Z1603,Z2482,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z807,Z4026,Z807,Z807⟩,Z1630,Z2487⟩,⟨⟨Z177,Z3689,Z177,Z177⟩,⟨Z1012,Z4102,Z1012,Z1012⟩,Z1865,Z2688⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,(R u85 Z1170 85),Z2027,Z2881⟩,⟨⟨Z648,Z3949,Z648,Z648⟩,(R u28 Z1412 28),(R u101 Z2304 101),Z3293⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,Z4044,Z830,Z830⟩,(R u37 (R u1 Z1672 1) 37),(R Z2615 u59 59)⟩,⟨⟨Z262,Z3735,Z262,Z262⟩,⟨(R u21 Z1045 21),(R Z4139 u62 62),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z502,Z3895,Z502,Z502⟩,Z1219,Z2055,(R u57 Z2927 57)⟩,⟨⟨Z718,Z3967,Z718,Z718⟩,(R Z1524 u62 62),(R Z2380 u106 106),Z3309⟩⟩,⟨⟨⟨Z87,Z3570,Z87,Z87⟩,⟨Z923,Z4062,Z923,Z923⟩,(R Z1760 u106 106),Z2649⟩,⟨⟨Z332,Z3773,Z332,Z332⟩,⟨(R u21 Z1082 21),Z4155,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1937 101),Z2811⟩,⟨⟨Z544,Z3915,Z544,Z544⟩,(R u28 Z1291 28),(R u43 Z2188 43),(R u122 Z3203 122)⟩,⟨⟨Z748,Z3985,Z748,Z748⟩,Z1553,Z2412,Z3331⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z968,Z4080,Z968,Z968⟩,Z1819,Z2665⟩,⟨⟨Z401,Z3817,Z401,Z401⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z2850⟩,⟨⟨Z600,Z3933,Z600,Z600⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u42 Z2235 42),(R Z3261 u125 125)⟩,⟨⟨Z783,Z4008,Z783,Z783⟩,Z1586,Z2462,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4030,Z811,Z811⟩,Z1641,Z2547⟩,⟨⟨Z181,Z3708,Z181,Z181⟩,⟨Z1021,Z4108,Z1021,Z1021⟩,Z1869,Z2692⟩,⟨⟨(R u42 Z474 42),Z3866,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1192,Z2031,Z2888⟩,⟨⟨(R Z670 u69 69),Z3955,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1461 21),(R u42 Z2330 42),Z3297⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4048 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1712,Z2626⟩,⟨⟨Z290,Z3749,Z290,Z290⟩,⟨(R u85 Z1060 85),Z4143,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2766⟩,⟨⟨(R u43 Z519 43),Z3899,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1225,Z2059,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z722,Z3973,Z722,Z722⟩,Z1532,Z2386,Z3314⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z931,Z4066,Z931,Z931⟩,(R u43 Z1770 43),Z2653⟩,⟨⟨(R Z349 u69 69),Z3778,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1103 85),(R Z4159 u62 62),(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1958,Z2815⟩,⟨⟨(R Z560 u107 107),Z3919,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u28 Z1302 28),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3225⟩,⟨⟨Z757,Z3990,Z757,Z757⟩,Z1561,Z2424,Z3345⟩⟩,⟨⟨⟨Z146,Z3652,Z146,Z146⟩,⟨Z972,Z4088,Z972,Z972⟩,Z1837,Z2675⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z2858⟩,⟨⟨(R Z612 u92 92),Z3937,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 Z1397 28),Z2268,Z3270⟩,⟨⟨Z787,Z4012,Z787,Z787⟩,Z1591,Z2470,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z816,Z4034,Z816,Z816⟩,Z1648,(R Z2567 u58 58)⟩,⟨⟨Z185,Z3715,Z185,Z185⟩,⟨Z1034,(R Z4112 u62 62),Z1034,Z1034⟩,(R u37 Z1875 37),Z2696⟩,⟨⟨(R u42 Z478 42),Z3880,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1201,Z2043,Z2906⟩,⟨⟨Z681,(R Z3959 u62 62),Z681,Z681⟩,(R (R Z1496 u89 89) u125 125),(R u42 Z2347 42),Z3301⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,Z4052,Z898,Z898⟩,(R u42 Z1727 42),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z297 u69 69),Z3756,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1066 85),Z4147,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1910 37),Z2792⟩,⟨⟨(R u43 Z528 43),Z3903,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1231,(R u42 Z2135 42),Z3052⟩,⟨⟨Z730,Z3977,Z730,Z730⟩,Z1539,Z2392,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z4072,Z936,Z936⟩,(R u43 Z1785 43),Z2657⟩,⟨⟨Z360,Z3786,Z360,Z360⟩,⟨(R u85 Z1107 85),(R Z4163 u62 62),(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1962 37),Z2830⟩,⟨⟨(R u28 Z568 28),Z3923,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1341,(R u43 (R u42 Z2225 42) 43),(R Z3234 u59 59)⟩,⟨⟨Z773,Z3999,Z773,Z773⟩,Z1572,Z2437,Z3385⟩⟩,⟨⟨⟨Z154,Z3658,Z154,Z154⟩,⟨Z983,Z4094,Z983,Z983⟩,Z1843,Z2679⟩,⟨⟨(R u1 Z420 1),Z3829,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1156 85),Z2011,Z2862⟩,⟨⟨(R Z616 u92 92),Z3941,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u28 Z1403 28),(R (R Z2272 u106 106) u107 107),Z3274⟩,⟨⟨Z793,Z4016,Z793,Z793⟩,Z1597,Z2476,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z821,Z4038,Z821,Z821⟩,(R Z1657 u92 92),Z2594⟩,⟨⟨Z190,Z3721,Z190,Z190⟩,⟨(R Z1039 u92 92),Z4135,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,Z1214,Z2051,Z2910⟩,⟨⟨Z697,Z3963,Z697,Z697⟩,Z1511,Z2365,Z3305⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z904,Z4058,Z904,Z904⟩,Z1735,(R Z2645 u123 123)⟩,⟨⟨Z308,Z3761,Z308,Z308⟩,⟨Z1076,Z4151,Z1076,Z1076⟩,(R u101 Z1932 101),Z2802⟩,⟨⟨Z533,Z3910,Z533,Z533⟩,(R u57 Z1245 57),(R (R u42 (R Z2141 u41 41) 42) u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z741,Z3981,Z741,Z741⟩,Z1543,(R u43 Z2400 43),Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z955,Z4076,Z955,Z955⟩,(R Z1813 u107 107),Z2661⟩,⟨⟨Z376,Z3792,Z376,Z376⟩,⟨(R u85 Z1111 85),(R Z4167 u62 62),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1972 37),Z2840⟩,⟨⟨Z593,Z3927,Z593,Z593⟩,Z1384,(R u43 Z2229 43),Z3257⟩,⟨⟨Z778,Z4003,Z778,Z778⟩,Z1582,Z2458,Z3395⟩⟩,⟨⟨⟨Z172,Z3668,Z172,Z172⟩,⟨(R u28 Z997 28),Z4098,(R u28 Z997 28),(R u28 Z997 28)⟩,Z1852,Z2683⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z2020,Z2873⟩,⟨⟨Z622,Z3945,Z622,Z622⟩,(R u28 Z1407 28),(R u37 Z2284 37),Z3284⟩,⟨⟨Z803,Z4020,Z803,Z803⟩,Z1606,Z2483,Z3447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
