import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s788477 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106115624206496) (lf 3457383) (lf 141838207991812)) (node (lf 819742003734659206) (lf 794713) (lf 109964048269376) (lf 819742003734659206)) (node (lf 10847144912193109417990) (lf 62129454243913) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12617810068) (lf 1720445434923434046) (lf 12617810068) (lf 12617810068))) (node (node (lf 13356032135) (lf 1646665) (lf 85771570872336) (lf 13356032135)) (node (lf 972865490711134344) (lf 14832853149) (lf 131956831289446) (lf 972865490711134344)) (node (lf 128104447385737) (lf 16175177933) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819341499) (lf 3350935) (lf 12819341499) (lf 12819341499))) (node (node (lf 113810124972175) (lf 15906513101) (lf 131951596797976) (lf 113810124972175)) (node (lf 53328528793625) (lf 140202833862815) (lf 53328528793625) (lf 53328528793625)) (node (lf 15906218149) (lf 132507192107241) (lf 15906218149) (lf 15906218149)) (node (lf 69823350956091) (lf 3359031) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 10268876933) (lf 62127843385361) (lf 131951999451166) (lf 10268876933)) (node (lf 106113677910161) (lf 1013430876934635680) (lf 106113677910161) (lf 106113677910161)) (node (lf 97318524493969) (lf 16510681304) (lf 97318524493969) (lf 97318524493969)) (node (lf 105015642808479) (lf 3359055) (lf 105015642808479) (lf 105015642808479)))) (node (node (node (lf 9798992004) (lf 13691822212) (lf 3457393) (lf 9798992004)) (node (lf 18143619751945) (lf 6510288921) (lf 123158724870216) (lf 18143619751945)) (node (lf 100616656707719) (lf 1621353597059530792) (lf 100616656707719) (lf 100616656707719)) (node (lf 1396146674501730326) (lf 1148555360443678910) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 22541666164741) (lf 119310502125705) (lf 109960827043856) (lf 22541666164741)) (node (lf 981886983952621714) (lf 1008927827197264028) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1044931881915957384) (lf 69826572574823) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12953559227) (lf 3383707) (lf 12953559227) (lf 12953559227))) (node (node (lf 7674638247921714299016) (lf 5302181903) (lf 100066027552796) (lf 7674638247921714299016)) (node (lf 35736342732817) (lf 106390194929471084095537232) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819243183) (lf 2056439) (lf 12819243183) (lf 12819243183)) (node (lf 69823350956079) (lf 3522871) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1677910035) (lf 132506252353743) (lf 109962437656616) (lf 1677910035)) (node (lf 123708011454621) (lf 57731273252903) (lf 123708011454621) (lf 123708011454621)) (node (lf 132503030833321) (lf 1900760) (lf 132503030833321) (lf 132503030833321)) (node (lf 7084410014100092207262) (lf 3473751) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 11074183301) (lf 4899528711) (lf 3449251) (lf 11074183301)) (node (lf 84628054252200188107210760) (lf 14564270233) (lf 139651399532616) (lf 84628054252200188107210760)) (node (lf 127005875298439) (lf 128108608430249) (lf 127005875298439) (lf 127005875298439)) (node (lf 1107989974220161190) (lf 70927023611969) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 40134926082057) (lf 8560262142083443753096) (lf 85772107743256) (lf 40134926082057)) (node (lf 8117414157133615890572) (lf 6510338127) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1532077) (lf 140203773452495) (lf 1532077) (lf 1532077)) (node (lf 12953559197) (lf 3473689) (lf 12953559197) (lf 12953559197))) (node (node (lf 1220629) (lf 16040714439) (lf 131951865233436) (lf 1220629)) (node (lf 53328528744465) (lf 106390194929469984315408416) (lf 53328528744465) (lf 53328528744465)) (node (lf 16040583343) (lf 1859763) (lf 16040583343) (lf 16040583343)) (node (lf 106115691405471) (lf 3522881) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 3691175955) (lf 123709085524113) (lf 131952670539816) (lf 3691175955)) (node (lf 8264866511433774596240) (lf 13208364209916567142438) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1532083) (lf 17114816699) (lf 1532083) (lf 1532083)) (node (lf 96716463925156082222497824) (lf 3375457) (lf 96716463925156082222497824) (lf 96716463925156082222497824)))) (node (node (node (lf 13355786375) (lf 127007486189767) (lf 3441023) (lf 13355786375)) (node (lf 119307280490633) (lf 6510321755) (lf 139653010145376) (lf 119307280490633)) (node (lf 89462576903014139050622984) (lf 15638012073) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35737953558569) (lf 3227907) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 110511187435657) (lf 1794255) (lf 109961363914776) (lf 110511187435657)) (node (lf 1318945) (lf 8523604047) (lf 1318945) (lf 1318945)) (node (lf 11879686309) (lf 1974385) (lf 11879686309) (lf 11879686309)) (node (lf 1548461) (lf 3424553) (lf 1548461) (lf 1548461))) (node (node (lf 10182728842672787832836) (lf 62128917192783) (lf 109961766567966) (lf 10182728842672787832836)) (node (lf 123705863954589) (lf 1013431976714764496) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737416572945) (lf 2023607) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200686117039) (lf 3424585) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 87421443301511) (lf 188022797303878) (lf 1490998) (lf 87421443301511)) (node (lf 94569275629700) (lf 8781695141208057757862) (lf 94569275629700) (lf 94569275629700)) (node (lf 12617924772) (lf 137454792966332) (lf 12617924772) (lf 12617924772)) (node (lf 96718788228421268019740704) (lf 3490145) (lf 96718788228421268019740704) (lf 96718788228421268019740704))))) (node (node (node (node (lf 1106053) (lf 106115489988768) (lf 3228009) (lf 1106053)) (node (lf 1253401) (lf 729161) (lf 123158187999296) (lf 1253401)) (node (lf 100617059377319) (lf 62129454243881) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 1720445434923302974) (lf 1499191) (lf 1499191))) (node (node (lf 7305658333200028598407) (lf 99135754527527676485877828) (lf 86871082516496) (lf 7305658333200028598407)) (node (lf 972865490711117960) (lf 15101305037) (lf 139653412798566) (lf 972865490711117960)) (node (lf 792726454291169416) (lf 16175177901) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9224227824150620029082) (lf 3449251) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 113810124955783) (lf 14832738501) (lf 139648178307096) (lf 113810124955783)) (node (lf 53330676293663) (lf 1008928926708908190) (lf 53330676293663) (lf 53330676293663)) (node (lf 15906349229) (lf 132507192107185) (lf 15906349229) (lf 15906349229)) (node (lf 35738356211759) (lf 3424567) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 10537312389) (lf 62128917192721) (lf 139648580960286) (lf 10537312389)) (node (lf 123708011454623) (lf 1884387) (lf 123708011454623) (lf 123708011454623)) (node (lf 132503030849705) (lf 2015464) (lf 132503030849705) (lf 132503030849705)) (node (lf 140200551833775) (lf 3391829) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 1089541) (lf 1630279) (lf 3482023) (lf 1089541)) (node (lf 84628054144109948558278664) (lf 5973286937) (lf 1638472) (lf 84628054144109948558278664)) (node (lf 127005875314855) (lf 16175145191) (lf 127005875314855) (lf 127005875314855)) (node (lf 11437260579666835849238) (lf 1148555360443547838) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 40134925950981) (lf 8560226109437932765320) (lf 1179664) (lf 40134925950981)) (node (lf 1286173) (lf 1826911) (lf 1286173) (lf 1286173)) (node (lf 1044931881915941000) (lf 69826572574799) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12685107357) (lf 3178773) (lf 12685107357) (lf 12685107357))) (node (node (lf 1543675923) (lf 100949364644900102929432590) (lf 109961632350236) (lf 1543675923)) (node (lf 53328528777233) (lf 106389051217826615441096736) (lf 53328528777233) (lf 53328528777233)) (node (lf 16040468655) (lf 2023651) (lf 16040468655) (lf 16040468655)) (node (lf 69823350956063) (lf 3375425) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 2080579607) (lf 123709085573265) (lf 123156577386536) (lf 2080579607)) (node (lf 123705863905425) (lf 1612349146718330950) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751766673) (lf 2089211) (lf 106114751766673) (lf 106114751766673)) (node (lf 9371810785588751483038) (lf 3490135) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 13221666949) (lf 6912860231) (lf 3416479) (lf 13221666949)) (node (lf 84628054252200188107194376) (lf 123159866572952) (lf 1835104) (lf 84628054252200188107194376)) (node (lf 1035923583082487942) (lf 16175145161) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1107989974220161174) (lf 70926084087873) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 84122371432583) (lf 181425459019852) (lf 86871619387416) (lf 84122371432583)) (node (lf 1302559) (lf 8523620447) (lf 1302559) (lf 1302559)) (node (lf 12483674284) (lf 140203773452463) (lf 12483674284) (lf 12483674284)) (node (lf 1581245) (lf 3490073) (lf 1581245) (lf 1581245))) (node (node (lf 1677893651) (lf 16040845519) (lf 139648446742556) (lf 1677893651)) (node (lf 53330676293657) (lf 123710025212121) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040452239) (lf 1126035161941164210) (lf 16040452239) (lf 16040452239)) (node (lf 140200686117051) (lf 3547567) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 3691241495) (lf 132505178546321) (lf 105565330604086) (lf 3691241495)) (node (lf 1351717) (lf 128108608413863) (lf 1351717) (lf 1351717)) (node (lf 1466515) (lf 16779149532) (lf 1466515) (lf 1466515)) (node (lf 96718788228421268288241712) (lf 3408225) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 11208351879) (lf 127007083520135) (lf 3473791) (lf 11208351879)) (node (lf 720660063086346376) (lf 6510321741) (lf 1884262) (lf 720660063086346376)) (node (lf 89464347826477860678582280) (lf 1080992019110232232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35737953558553) (lf 3252619) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 110512261177481) (lf 14631420108) (lf 123155503644696) (lf 110512261177481)) (node (lf 35736342749213) (lf 8523603999) (lf 35736342749213) (lf 35736342749213)) (node (lf 15906250925) (lf 62129856913489) (lf 15906250925) (lf 15906250925)) (node (lf 1548445) (lf 3457321) (lf 1548445) (lf 1548445))) (node (node (lf 10268876947) (lf 62128917192781) (lf 123155906297886) (lf 10268876947)) (node (lf 88521357598865) (lf 1013431976714764448) (lf 88521357598865) (lf 88521357598865)) (node (lf 62126769446953) (lf 17114783975) (lf 62126769446953) (lf 62126769446953)) (node (lf 105015911309471) (lf 3244363) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 100615985504407) (lf 188022797303830) (lf 126456051843126) (lf 100615985504407)) (node (lf 1368103) (lf 9076843046387410583718) (lf 1368103) (lf 1368103)) (node (lf 12617924756) (lf 15839494332) (lf 12617924756) (lf 12617924756)) (node (lf 96718788228420168508112928) (lf 3514795) (lf 96718788228420168508112928) (lf 96718788228420168508112928))))) (node (node (node (node (lf 1204357) (lf 5167980613) (lf 3309933) (lf 1204357)) (node (lf 18143619768341) (lf 729113) (lf 1572928) (lf 18143619768341)) (node (lf 96218610196615) (lf 57731273269289) (lf 96218610196615) (lf 96218610196615)) (node (lf 1396149973103861798) (lf 14093889002892771967038) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 1122313) (lf 99135754527523827993837576) (lf 92368640737296) (lf 1122313)) (node (lf 102815008792731) (lf 15101304989) (lf 139654083887216) (lf 102815008792731)) (node (lf 1044931881915957412) (lf 131957301805228) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1548349) (lf 3514795) (lf 1548349) (lf 1548349))) (node (node (lf 113811198697607) (lf 15906611405) (lf 86871887822876) (lf 113811198697607)) (node (lf 18143888220177) (lf 1144036915530023070) (lf 18143888220177) (lf 18143888220177)) (node (lf 15906218125) (lf 132507057856689) (lf 15906218125) (lf 15906218125)) (node (lf 35738356211743) (lf 3473719) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 702645114753925252) (lf 123709085573321) (lf 100066832859176) (lf 702645114753925252)) (node (lf 88521223381137) (lf 1892455) (lf 88521223381137) (lf 88521223381137)) (node (lf 106114751783057) (lf 2015448) (lf 106114751783057) (lf 106114751783057)) (node (lf 140200551833759) (lf 3359063) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 11074084997) (lf 5302198343) (lf 3539313) (lf 11074084997)) (node (lf 84628054252200188107210772) (lf 15101272265) (lf 126457259802696) (lf 84628054252200188107210772)) (node (lf 127004935774343) (lf 15638257865) (lf 127004935774343) (lf 127004935774343)) (node (lf 1396149973036613654) (lf 70927023743073) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 22541666230281) (lf 8560262138234951729288) (lf 126453501706256) (lf 22541666230281)) (node (lf 121506840682645) (lf 6510338139) (lf 121506840682645) (lf 121506840682645)) (node (lf 163831125229612) (lf 140203907735759) (lf 163831125229612) (lf 163831125229612)) (node (lf 1548475) (lf 3375385) (lf 1548475) (lf 1548475))) (node (node (lf 10134659219) (lf 14027448519) (lf 123155772080156) (lf 10134659219)) (node (lf 53330676293661) (lf 106390194929471084095537184) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226791) (lf 2023603) (lf 12819226791) (lf 12819226791)) (node (lf 69823216672799) (lf 3440961) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 1677910023) (lf 123709085556937) (lf 1376296) (lf 1677910023)) (node (lf 123708011454617) (lf 1612349146718330918) (lf 123708011454617) (lf 123708011454617)) (node (lf 132504104607913) (lf 2056411) (lf 132504104607913) (lf 132504104607913)) (node (lf 9371806279240076607646) (lf 3539287) (lf 9371806279240076607646) (lf 9371806279240076607646)))) (node (node (node (lf 13221798021) (lf 6912794631) (lf 3359103) (lf 13221798021)) (node (lf 119307280507029) (lf 14967087323) (lf 126458870415456) (lf 119307280507029)) (node (lf 1035927981531652230) (lf 16175145129) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1107986125593821334) (lf 3162371) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 92919001325703) (lf 1695949) (lf 92369177608216) (lf 92919001325703)) (node (lf 8191075032088930599054) (lf 6510338079) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1417261) (lf 1080995317645164718) (lf 1417261) (lf 1417261)) (node (lf 12953559197) (lf 3522841) (lf 12953559197) (lf 12953559197))) (node (node (lf 1946361877) (lf 16040714383) (lf 92369580261406) (lf 1946361877)) (node (lf 53330676293649) (lf 123709890961617) (lf 53330676293649) (lf 53330676293649)) (node (lf 8781505959783715618958) (lf 2089207) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115691372719) (lf 3342663) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 3691175943) (lf 14631461010) (lf 109963377180726) (lf 3691175943)) (node (lf 11611218085) (lf 9076870068535266394310) (lf 11611218085) (lf 11611218085)) (node (lf 12550856883) (lf 16779149500) (lf 12550856883) (lf 12550856883)) (node (lf 96718788228421268288241696) (lf 3440993) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 11208417415) (lf 113263121064070) (lf 3506559) (lf 11208417415)) (node (lf 972865490711134356) (lf 6510321693) (lf 1966192) (lf 972865490711134356)) (node (lf 89464347826477860678565896) (lf 1941613) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 31339772715033) (lf 3293443) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 110512261243017) (lf 6241787981) (lf 1245208) (lf 110512261243017)) (node (lf 53328528793629) (lf 123710025195679) (lf 53328528793629) (lf 53328528793629)) (node (lf 12684992677) (lf 111225898279995991730552880) (lf 12684992677) (lf 12684992677)) (node (lf 1564735) (lf 3506473) (lf 1564735) (lf 1564735))) (node (node (lf 10537312403) (lf 62128917192777) (lf 1294366) (lf 10537312403)) (node (lf 106113677910169) (lf 1013431976714698912) (lf 106113677910169) (lf 106113677910169)) (node (lf 62126769446929) (lf 17114783927) (lf 62126769446929) (lf 62126769446929)) (node (lf 140200551866551) (lf 3293515) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 100615582834823) (lf 188022394503190) (lf 131953610063926) (lf 100615582834823)) (node (lf 30239321546759) (lf 9076870068535266164902) (lf 30239321546759) (lf 30239321546759)) (node (lf 11946721428) (lf 2089087) (lf 11946721428) (lf 11946721428)) (node (lf 106115624304816) (lf 3539297) (lf 106115624304816) (lf 106115624304816))))) (node (node (node (node (lf 1204359) (lf 4899512325) (lf 3375473) (lf 1204359)) (node (lf 13745439023113) (lf 6510288969) (lf 139650862661696) (lf 13745439023113)) (node (lf 127005338443943) (lf 62129453998121) (lf 127005338443943) (lf 127005338443943)) (node (lf 1396149973103861782) (lf 1148555360443678942) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 22541666164743) (lf 99135754527527676485861384) (lf 100065222246416) (lf 22541666164743)) (node (lf 981886983818403986) (lf 14832738461) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1044928033423917192) (lf 1957999) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738221912093) (lf 3547567) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 6493974569610265067656) (lf 5436465223) (lf 92369446043676) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 1843297) (lf 35736342732825) (lf 35736342732825)) (node (lf 11879702695) (lf 1085498367650955440) (lf 11879702695) (lf 11879702695)) (node (lf 69823350956087) (lf 3506487) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1237015) (lf 132505178595529) (lf 105564391079976) (lf 1237015)) (node (lf 106113677893785) (lf 61029942616135) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751766697) (lf 16510681304) (lf 106114751766697) (lf 106114751766697)) (node (lf 140200551768223) (lf 3424599) (lf 140200551768223) (lf 140200551768223)))) (node (node (node (lf 11074117765) (lf 6912811079) (lf 3252619) (lf 11074117765)) (node (lf 84628054252196339615170568) (lf 15101272217) (lf 131954818023496) (lf 84628054252196339615170568)) (node (lf 127005875364007) (lf 15638257833) (lf 127005875364007) (lf 127005875364007)) (node (lf 855784546461073558) (lf 70927023743041) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 40133852274697) (lf 8560262142083443769480) (lf 131951059927056) (lf 40133852274697)) (node (lf 8117414155484147122316) (lf 69825498701915) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1433773) (lf 140203907735727) (lf 1433773) (lf 1433773)) (node (lf 12953559213) (lf 3424537) (lf 12953559213) (lf 12953559213))) (node (node (lf 10403094675) (lf 16040730831) (lf 1277980) (lf 10403094675)) (node (lf 35736342700049) (lf 106390194929471083827036192) (lf 35736342700049) (lf 35736342700049)) (node (lf 16040452263) (lf 2056371) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405495) (lf 3506497) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 3691192343) (lf 132506252353737) (lf 126455112319016) (lf 3691192343)) (node (lf 123708011454609) (lf 1612345848116068390) (lf 123708011454609) (lf 123708011454609)) (node (lf 1499315) (lf 2056379) (lf 1499315) (lf 1499315)) (node (lf 1581121) (lf 3318163) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11208302727) (lf 12027736546106405347334) (lf 3383707) (lf 11208302727)) (node (lf 119307817394325) (lf 1810525) (lf 131956428636256) (lf 119307817394325)) (node (lf 1384489) (lf 132506789159081) (lf 1384489) (lf 1384489)) (node (lf 1107989974220062870) (lf 3187075) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 110512261111943) (lf 1794253) (lf 100065759117336) (lf 110512261111943)) (node (lf 8191210140627843104910) (lf 69825498701855) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094009381) (lf 1144046262788145326) (lf 4094009381) (lf 4094009381)) (node (lf 12684992669) (lf 3309863) (lf 12684992669) (lf 12684992669))) (node (node (lf 1677893637) (lf 62127843434569) (lf 100066161770526) (lf 1677893637)) (node (lf 88521357631641) (lf 123709890961569) (lf 88521357631641) (lf 88521357631641)) (node (lf 1450033) (lf 2023655) (lf 1450033) (lf 1450033)) (node (lf 106115691307167) (lf 3375433) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 100615582834835) (lf 1531274456746983444) (lf 123157516910646) (lf 100615582834835)) (node (lf 11342749829) (lf 9076870068535266394278) (lf 11342749829) (lf 11342749829)) (node (lf 12684927125) (lf 16779018428) (lf 12684927125) (lf 12684927125)) (node (lf 96718788228421268288176160) (lf 3473761) (lf 96718788228421268288176160) (lf 96718788228421268288176160)))) (node (node (node (lf 13355901063) (lf 126457663250566) (lf 3539327) (lf 13355901063)) (node (lf 972861642219094152) (lf 15101305051) (lf 2080894) (lf 972861642219094152)) (node (lf 128104447402149) (lf 200118431744044) (lf 128104447402149) (lf 128104447402149)) (node (lf 35737953443865) (lf 3326211) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 96217938927759) (lf 14027432133) (lf 126454038577176) (lf 96217938927759)) (node (lf 35736342749209) (lf 123710025097375) (lf 35736342749209) (lf 35736342749209)) (node (lf 11611185293) (lf 111225898279994892218925104) (lf 11611185293) (lf 11611185293)) (node (lf 35738356244535) (lf 3309867) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 10537345173) (lf 53331750363153) (lf 126454441230366) (lf 10537345173)) (node (lf 123705863954585) (lf 1013431976446263456) (lf 123705863954585) (lf 123705863954585)) (node (lf 106114751783081) (lf 16577781943) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200551866527) (lf 3342667) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 711652314142883974) (lf 1777753) (lf 139650191573046) (lf 711652314142883974)) (node (lf 56628540153895) (lf 1908841) (lf 56628540153895) (lf 56628540153895)) (node (lf 103366039732372) (lf 1720445434923434078) (lf 103366039732372) (lf 103366039732372)) (node (lf 106115624304800) (lf 3424615) (lf 106115624304800) (lf 106115624304800))))))
set_option maxRecDepth 65536 in
private def p788477 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129e107828704f1 0x12a610982b104f1 0x63e0c7834d032d 0x65e1d7841107e9) (w 0x602255c16f0325 0x4ca256c06301ee 0x8aa0e9c1d303b2 0x105c1f241d98622)) (q (w 0xf021ebc3d7095f 0xd4417b43c1882e 0xa1404644b1869a 0xca41c044b380de) (w 0x12bc1d64381871e 0xe0a25bc27b096b 0xe8e1f383a30832 0x9ea25cc4170829))) (q (q (w 0x1cc15d84bb8746 0x28225fc283097b 0x6cc24344c181be 0x7440eb81328987) (w 0xa44147848883a3 0x10e4146843a83af 0xdac1bb44c583ae 0x132618c8368898f)) (q (w 0xd5424883130949 0xfc2265c36506d2 0x133e20a84cd882e 0x102c1f444d1859e) (w 0x104c1f144d38802 0xa04165827707e6 0xb2e26683e484ef 0xfec1fc43e384f2)))) (q (q (q (w 0xb3c1fcc3cf07e7 0xdd2266c1f70827 0x105c1e544d586d6 0x13661e083ca89af) (w 0x4ca26dc34d02f5 0x5b410144dd82ce 0x13861ac836689bf 0xd641b244e38632)) (q (w 0x139e0b9817a89cb 0xd9a124c24904f1 0x6cc1bb44e98632 0x3d40e981fc89d7) (w 0x6ec1bb44ed8366 0x13c61b7813289df 0x7e2279c1bd03f1 0x8fc11744f587f2))) (q (q (w 0x4e4099422f845a 0xa9c190837a847f 0x13de0dd817a8643 0x10520eec1dd0265) (w 0xd541b1441589ae 0x13e61ae819489af 0xd92096c3bf0259 0x43409443bf86aa)) (q (w 0xa9427744fb8622 0xea41f2827a89fb 0xb3c1f2c3f10753 0x13de0b784f689ff) (w 0x1de03e80770011 0x39e07381b50405 0x71c0c284d903e9 0xee420883cc8a03))))) (q (q (q (q (w 0x10ce06184328773 0xf1c1d283eb04f1 0xe960e382b3030a 0x10641f3c41107cd) (w 0x7e2282c2790a07 0xf62283c0c30396 0x14261fa83d98822 0xf0a285c36b070d)) (q (w 0xe0c0c284190822 0x6b40dc8132830b 0x143615982788787 0x4ca1cfc3a1073d) (w 0x5f40bd81db027a 0xfaa1d0c16f0956 0x143e1e383eb87f6 0x4ca273c05d09cd))) (q (q (w 0xd5c1b1451182ea 0xb32179c2f30a27 0xb2c16643e387c6 0xdc61b881328597) (w 0xed228ac50f0311 0x98c16743b5874e 0xe6c1cc80008a2f 0x5340a381fc8733)) (q (w 0x146601680908737 0x144608785110325 0xf2228dc16f02f1 0xf6c11943a7874e) (w 0x6a60d481328793 0x6ae0db81ab0265 0x6de1fb840b0811 0x114219fc2d1067e)))) (q (q (q (w 0x440bd43db80aa 0x4f609e817a87ef 0xe561cb83950001 0xec41cbc40b0775) (w 0x12cc25a827c8763 0x67c23243bb80de 0x674233440988e6 0xeba204c4090336)) (q (w 0x119e1e683af8822 0x143225ac1c50315 0xe22165c2b30596 0xa74224451d86d6) (w 0x12fe0e684be8a3f 0x282290c29106d1 0x2d2291c03901b6 0xa441b3404f809e))) (q (q (w 0x634287827c816b 0x6a60d781a88a1f 0xeea292c28d06c1 0x149e1428055018e) (w 0x143a294c07b0325 0x14b60e6852b80e6 0x3e21ddc2850775 0x5e410180630272)) (q (w 0x14be07481b102f6 0x3e400881b302f5 0x7f407181ec8a63 0x4e409781310406) (w 0x38e0d981790a62 0x1920f6c28d06c9 0x146c008804d0a5e 0x7540b781a902f6)))))) (q (q (q (q (q (w 0x5bc0ca8191090a 0x14be041811706b2 0x8040ff81650351 0x14ce02a84488a63) (w 0xdd41a7813902f1 0x14bc23c45358276 0xfdc28d452f833a 0xca41bf43f782de)) (q (w 0x1046208841886ff 0xd5c29bc30b06c5 0x6760ce84788a73 0x146a1cdc1b30735) (w 0xb5c1bd453b8352 0x3e409c81410406 0xd641b281b307ee 0x12141cd81170a76))) (q (q (w 0x3e40bc439b8a5e 0x672098c13102e2 0x45c071439b8736 0x14be128833681c7) (w 0xd9a112c3d70449 0xcf21ebc28d061a 0xa3c1b2453b880e 0x28c006817c8a7b)) (q (w 0xd64071453f80c2 0xb82071c34d06aa 0xffa136c2a304da 0x102c20043ff8822) (w 0xd9407184848803 0x38e1cd843d051e 0x8021cdc05f0301 0x6bc0d481d1028e)))) (q (q (q (w 0x80c0b581d08403 0xfc0aa416b83fe 0x6a410081d102ca 0x5ea01fc16b035e) (w 0x43c0c84155869e 0x29605281a2821f 0x8fa0b2c50304f5 0x5ec0c081710292)) (q (w 0xd440be41a38406 0x8061cf8000835f 0x11820eac1d50265 0x80a11fc47d00e6) (w 0x6840f5439f8366 0x7760f181dc83d7 0x78c1c4814f0321 0x6520f1c35d06d6))) (q (q (w 0x5360b784ab029a 0x7dc205c4150709 0x4ca208c38f0652 0x10561a4836f029a) (w 0x7aa281c35f0955 0x5f20f5c4ab029a 0xc040413d827a 0x66423c4081800a)) (q (w 0x15061b2835901c6 0x5f409e800d01f1 0xaec0e584108a87 0x56c0ac842e8a8b) (w 0xf461e983d08a8f 0x15120eec1dd0955 0xe840f543d38176 0x7ae0b7817b029a))))) (q (q (q (q (w 0x15020eec35d03b9 0x78c1e143a1851e 0x6c02341e382de 0x5341e14017802e) (w 0x67c1d0843c8037 0x740c8404781c6 0x38e1ff8384803b 0xe860a082450649)) (q (w 0x13921ffc4d5098e 0xaac16d4541851e 0x6cc0d181fe8a93 0x117c039847a8347) (w 0x3c09f80f88a97 0x4fe1ac84aa801f 0x13ea255c35906c5 0xa0428644fb806e))) (q (q (w 0x14a61ac85288a9b 0x12d21ebc35707ad 0x6e429a44b580e6 0x14461af85108a6b) (w 0x9220b5c0e102d5 0x38401f42498572 0x61ce8000807f 0x8ca1cec3dd0465)) (q (w 0xf84125423387be 0xfec1d9424b882e 0xf7620784028767 0xe72000c3ef0001) (w 0x14440c7439d87de 0xf8626c81f087bf 0xfbe085835f05f5 0xdda1fdc3a7030d)))) (q (q (q (w 0x7a2201c3250286 0xdac285838b02a2 0x72c0e2847e83d3 0x5bc07b817c881f) (w 0x100e2018372882f 0x5c426cc01102f1 0x52409981318262 0x68c10181ff0a6a)) (q (w 0xddc1d081788a23 0x153e1a4834d06ea 0xdec1bb813b09e1 0x15461b5838a89e3) (w 0x3e2288c1b30a21 0x5ec00885538282 0xdec1bb834f02f2 0x5c4098817a8aab))) (q (q (w 0x155e15783828263 0xc7a052c1710149 0xb3218fc39d080a 0xa641578557099e) (w 0xa6415782cc873b 0x73415b83848533 0xade1228376855f 0xb4200bc0170045)) (q (w 0x3cc28d402384b6 0x10160b7817a84b7 0xf0a0f2c1e50aa1 0x15c049414f829e) (w 0x6cc20240298052 0x155e0d9851a899f 0xe661e480530731 0x15660bf834f06ed))))))) (q (q (q (q (q (q (w 0x3e2115c2730455 0xec408e42738646 0x6f41c143b18126 0x6e419184d48ab7) (w 0x89e28482268abb 0x14260fc83b90235 0x7d61d783cd03e9 0x7e21d7c4670125)) (q (w 0xf040c343cd8816 0x146c1fb80f88817 0xebe1d781f888cf 0x4cc1e1832306e9) (w 0x46c1dc81f08abf 0x7c60dd83208237 0x6a2190c3070939 0x5ac01f853102a2))) (q (q (w 0x15740e9403f81c2 0x5ae056806481c3 0x65e0498197059d 0xe861a783a106e9) (w 0x10ba113c2270591 0xfc21543b9807e 0x8bc104822c8a63 0x15860e3840a845f)) (q (w 0x71c2b083cb03f1 0x142607f85088ac7 0xcd226cc4d902f5 0xadc26a456582a2) (w 0xcbc0f38388856f 0x15a60f184668acf 0x146a087c1e1021d 0x78c2b483750282)))) (q (q (q (w 0x9cc0bc456986d6 0xd241a6837509b2 0x15ae127833684e7 0xbce17a82f305ed) (w 0xb7a2b6c05f02f5 0x22132c2bf04ca 0x154c1ba456f80b6 0x15c620e83848aa7)) (q (w 0xd941ab831b06d1 0xa3c1df4573851e 0xf961f282cc8aeb 0x6a40fe834309a9) (w 0x2820d4c51d065e 0x28601980db00f2 0x153a1a1c3290709 0x15de0d9827384e6))) (q (q (w 0x129c19483eb0ae1 0x30c15a82ce8ae3 0xd6400e813e8af3 0x78c1bb401d82de) (w 0xa4c1b2457b86d6 0x6a22bfc3130afb 0xbc04540e181c2 0x834124824a805f)) (q (w 0x1542045c4af0656 0x12bc13e41a986aa 0x9260ae833c841b 0x9f2125c26f05bd) (w 0x34c046426f80de 0xbfc1b145818336 0xa7406682ca8b07 0xa7406682cc8b0b))))) (q (q (q (q (w 0x161e14082b30722 0xf92286c4af0a19 0x162603982b5017a 0xd6c198821905e9) (w 0xbd61fd83ec8433 0xda21fdc36b0acd 0xc2c1b04567851e 0x36416d458b86ae)) (q (w 0x163e18683628b1b 0xd541c385650715 0x13a614884e88717 0xd9a162c0df0589) (w 0xe441d14565861e 0xd8a2c8c2b3038e 0xad416645938626 0x165e08681268b2b))) (q (q (w 0x8722ccc10b0329 0xbee17d82f704a2 0xcda052c1df0149 0x57c26e43378296) (w 0x2d61ab80b489bb 0x145a2cdc0130411 0x34c2194517871a 0x13e026804e8867)) (q (w 0xdcc0a181a10265 0x2b4101414386ee 0x18409e41a18302 0x54c12a83348b3b) (w 0x7d60fa808c82a7 0x67c0168159075d 0xebe030841684ab 0x105e1e2840105d9)))) (q (q (q (w 0x167e151832506e9 0xbb228ac51504f5 0xc541b140e381c6 0x306060859485db) (w 0x166a011c29b0045 0xd6c29b42438486 0xbce1ab82f28537 0x2d2087c35f021d)) (q (w 0xdac15b40b5861a 0x9560678254856f 0x15c20d0c1b10341 0xae404541b1871a) (w 0x13fe15984fe8117 0xbe617c834b05f9 0x22a0d8c2b30361 0xe4427f408b84ae))) (q (q (w 0x8b4009822e85fb 0x8b607a85568027 0x5ae001800702d5 0x2a21a5c34906c5) (w 0x2bc058800501b2 0x13ba002c00f01f2 0x12aa054c36d0542 0xd740f240af862a)) (q (w 0x23625b808c8163 0x23a0f2c20f05d5 0xaec22e42eb80de 0xa7c151823a86bb) (w 0x13be107827c896f 0x1661ca83ab00b1 0xe5615a82b308c5 0x1bc038807500b1)))))) (q (q (q (q (q (w 0x1346268837e8757 0x13fe0e680730315 0xb3210bc3d5042d 0x126a11ec2cf047a) (w 0xd5c23d42cd861e 0xfc21eac4e106ce 0xf4095450d8a1a 0xd54285412b8632)) (q (w 0xd541ab84a28a6f 0x1656037808c8ae3 0x166e24c83930949 0x166c1c78391092d) (w 0x168610082328b37 0xd441a6831105ed 0x1696142827a8b47 0x1ae05f806b0119))) (q (q (w 0xf22025c04b00b1 0x168202cc2b1055a 0xd7c2cc40bf840a 0x6600c821c8563) (w 0x129a047c3b5011d 0x80410b421d89a6 0xd7e023846c842f 0xf26069806f0ac5)) (q (w 0xe9200fc01f043d 0x5e21d2c0ff0332 0x66c2ca44d3869a 0x149e10785268ac7) (w 0x1346159825d09a1 0x1bc2c8c59104f5 0x1642144c2b30512 0xacc16445918566)))) (q (q (q (w 0x1342164c25d050e 0x14141bf4287850e 0x71c28444d1841e 0x1a403682008a0b) (w 0x7240e0812c8403 0x18c02e80088383 0x18e16080b080bb 0x133c2ab801100c9)) (q (w 0x2c626784788023 0x13da088c1110add 0x156c0c942c180be 0x73c0ea45098692) (w 0x5bc27c41938326 0x11dc07681a283ab 0x112a27cc4cf086e 0x11ca2abc489054a))) (q (q (w 0x3fc17841d583aa 0x156e03e800885e3 0x16661ad83330a15 0x1f4239810903a9) (w 0x59c0e941d588e6 0x13720b3c1ff0406 0x6040bd84ed02e2 0xdbc2cf41d38366)) (q (w 0x57c29a84dd09e2 0x57e0d9839f09be 0x80c0ff81cf09b9 0xe7e0f18404839f) (w 0xb7a108c21104f9 0x1d4108427184e2 0x35c06d84208423 0x1114072842281af))))) (q (q (q (q (w 0x1dc0ee40db81ae 0x4ca03bc0f501ee 0x4ca0b1c16302d2 0x73a0edc1e103b6) (w 0x11ca074c0e9036a 0x6d60ea856f073e 0x154428e82530585 0x9f6299843683ab)) (q (w 0x77403b81b902f1 0x1342ad41b982de 0x1dc0dc83af02fa 0x984124407782de) (w 0x15427b84528373 0x5bc158424980a2 0xac41a883ee84c3 0x91c11942c38622))) (q (q (w 0xb3c14c823d0402 0x216159808500ae 0x8060d9815509d5 0x26a0b1c1630251) (w 0x48a03cc03500f2 0x2fa119c105006a 0x13dc22740bf840e 0xf0c0a4812285bf)) (q (w 0x8a40ba81628247 0xc5c08582c30562 0x8a613482dc82c7 0xbea112c22504f1) (w 0xc642924269861e 0xc4614684c885f7 0x10ea0dbc1b70679 0x14ba18bc44d00aa)))) (q (q (q (w 0xac42d1818f02a2 0x9e2158c10b0586 0xfac1f9827b010a 0x9ec0de83a2810b) (w 0x4f40c981ea84f3 0x5dc09142c382de 0x146c07a81dc8247 0xc03e806483bb)) (q (w 0x64094407d809a 0x944099816902c6 0xfbc1b381510a5e 0xd440c7830f0962) (w 0x661ac819502ea 0x1720a8c30f0a25 0x792084c1950212 0x13bc19483e90802))) (q (q (w 0x2bc24e84ab059a 0x254149416380ce 0xe04057849c82d3 0x83c17784010836) (w 0x6540de849b01f6 0x5bc0b18261027e 0x720bac48b06b2 0x124c02e82b304f2)) (q (w 0x42405582df00ce 0xd640b780ab05be 0x17619480e2803b 0x124c05782b3093a) (w 0x5d418c84aa81c7 0x8b40b181928213 0x5bc17d84850916 0x74008416386b2)))))))) (q (q (q (q (q (q (q (w 0x2c41b2804d012a 0x461ac8183090a 0x6f424d80fb01c5 0x44130813f032a) (w 0xd640b7810902c6 0x13403e807e8023 0x15041cf8063054a 0x77200ec49f0af6)) (q (w 0x7624f801d03c6 0xd941cf831902d1 0x741ac849f0956 0x12ac08f851a803b) (w 0x740a681950786 0x4400ec35902de 0xa0c271848a8023 0x292008c01104fe))) (q (q (w 0xf92031c13306e2 0x1f603982b50186 0xe6a03fc2bf0451 0x3b40af40958376) (w 0x1c603880be814b 0x66c06381c703e9 0x38e10783ba817f 0x15b2076c31506d1)) (q (w 0x3ee0d5813302e2 0x117203cc07908b9 0x2f4084c4850a62 0x8c205ec0cd0196) (w 0x8408a411f8412 0x49c0be81470026 0xa4401e83190256 0x4e2748357069a)))) (q (q (q (w 0x8bc11a824d023d 0x45618c85208043 0x41c093803504d1 0xb8416282d8823f) (w 0xdcc11a82370482 0x137410141278806 0xd940bc809702e2 0xab4038412b8366)) (q (w 0x129c25484ef0446 0x126a038c211041e 0xf6403882cd023e 0xb441f883f5095e) (w 0x127414e80cd04ba 0x121429e82ed0926 0x5f40d983c3069a 0x113c2458181035e))) (q (q (w 0xf44206411f812a 0x10ac06481b903ee 0xca4119815702c2 0x6941e182cd038e) (w 0xda424f849d090a 0x3b429e80a50a9e 0x254227828f0aea 0xb342cb849a828f)) (q (w 0x12bc1ec807082c7 0x33416883f107ea 0x4ac24e848504ba 0x51c249829d05da) (w 0xd40b18095089e 0x1c602d80610012 0x6cc16580cd0909 0x1c41aa84d3093e))))) (q (q (q (q (w 0x124c14e8163041e 0x1840048035028e 0x11e4227811f00b6 0x4a2038c0950916) (w 0xbdc134814b006a 0x3ec2b6810706a2 0xc9426a40fb8376 0x3d407d4107856e)) (q (w 0x2e403c40fb861e 0x240d88287039a 0x41c0b9849b093e 0x3d40dd856d01f6) (w 0x14f4249848b01ee 0xb2203cc2ed093a 0x79c0d440fb8a1a 0x41c1f183c30556))) (q (q (w 0x127407d849f017a 0x83c166836281f7 0xa742c4845d01f6 0x17c03c40fb85da) (w 0x14f424980fb089e 0x6e203cc48b01ea 0x3ac106842b080e 0xca404f80a300ce)) (q (w 0x3b41b4849d0242 0x124a07ac20f051e 0x121422780f50b0a 0x127c26d81b30376) (w 0xd5c24d820f06aa 0xa3c076854e81eb 0x334065810881f7 0xacc14e83e30b12)))) (q (q (q (w 0x5dc22780fb0926 0x126c10780f500be 0x1e41aa8357093e 0x44038848b08f2) (w 0x37c05b4071822a 0x10442a282ab08b2 0x55c0b084290192 0x11408282330246)) (q (w 0x29c01a823b0786 0x5f402d80610012 0x12040d681a50896 0x5742a240358366) (w 0x3ac06f842908b2 0x4840bb80a30172 0xa8c24081c7006a 0x49c0d281b3053e))) (q (q (w 0xd5c27e848d0a9e 0xda42478349069a 0x11d424880ed0a7a 0x132401ac3bf0912) (w 0x1c413f82810506 0x23c1f640458022 0x23e1ab856480e3 0x113c27e81bb02a9)) (q (w 0x2fa053c05100aa 0xddc2278485034a 0x7e205bc4fd09d6 0x55c0cd81c7018e) (w 0xb540af8347090a 0x13f405b844f05ae 0xc5407682ed0692 0x54424d8329093a)))))) (q (q (q (q (q (w 0x66c24240b7864e 0x6f4169818709d6 0xefc1b583890a16 0xc9c05b849f06aa) (w 0xe9c20080a703ca 0x13bc1f683e907a2 0x2de03781510936 0x127424d82b309a1)) (q (w 0x3b4047849f017f 0x2dc1498493077e 0x442458479087a 0x32e18880b7808a) (w 0xf0c0a7814b0249 0x3ae0d7818105e6 0x15ac11a820903b1 0x86c17c814b066e))) (q (q (w 0xde01b810d09f6 0x11ea07ac0450879 0xbb401b847d06fe 0x12b427384db0012) (w 0xdf418c827d0376 0x1bc2c8403780a2 0xacc042841d006e 0x158c23c40378926)) (q (w 0xdc24982b301a6 0xde18c84d7093e 0x422082c34b09d5 0xfc41f280c101a2) (w 0x1212060c5a5095e 0x1bc0608297020a 0x127c18c82b308f2 0x3d426b80370926)))) (q (q (q (w 0xc6402280110196 0xc4421c4011816e 0xa0414180378876 0x11400880b7850a) (w 0x11620583ac8023 0x125a060c2a50b19 0x32e05783590a7a 0x11dc23e828f01d9)) (q (w 0x150423f40cb8196 0x3d619c838f0b36 0x1de2ba807708ed 0x4260d98097039d) (w 0xd94147848309f2 0x294239410d86b2 0x1dc07a810d08ee 0x1de008843d0196))) (q (q (w 0xddc032804d0829 0x3a40b7840509b2 0x1272052c1b3045a 0x32e00e80af071e) (w 0x12140af82d70149 0x20c25583190526 0x11e4065835906ca 0x7203bc01100ee)) (q (w 0xebc0da401d8722 0x42426740a5890e 0x7424e838d014a 0xd6418c83650526) (w 0x11e416384ab015e 0x12ca00ec01100ee 0x124a03bc0c7008a 0x1274052c0ed051e))))) (q (q (q (q (w 0x149a065c011071e 0x10f424d844f0336 0x54414984fd0916 0x3a6176834901da) (w 0x3a407ac3110925 0x123c17a84ee81d3 0xc44142806f0336 0x3a42cd84a10882)) (q (w 0xdf40e3838f0196 0x32e008801d02a2 0x1242071c0c701c5 0x66c18884530a4e) (w 0x15c4221849909fa 0xbb405284d70692 0x296065801d062a 0x3a62498575093d))) (q (q (w 0xdac06384fd089d 0x29c24f819b0776 0x54424d820f087a 0x74065848b01d2) (w 0xc6414941098622 0x4242cd83bf09ae 0x4406580a501d2 0x126414983be814b)) (q (w 0x3ec0d984848197 0x3a624980a50a7a 0x83421583ad005d 0x57c03780b901de) (w 0x83c242843d014e 0xc4424581510936 0x7407480b70926 0x25c26d401d814a)))) (q (q (q (w 0xbb424281b309be 0x8aa017c49d01da 0x8e4078821f0076 0x5ac12182a903a2) (w 0x136c05682450646 0x6cc10181fd06ea 0x5b408282930692 0xc5407682ed090a)) (q (w 0xbc24e80a582a2 0x2de1638391071a 0xc54074c4d7093d 0x3c61c9849c81df) (w 0x6cc0e9809702cd 0x6cc2a78365093e 0x2dc07780f1090a 0x130a077c011003a))) (q (q (w 0x3b41df854f0b36 0x3a2078c29306ca 0x2dc07780f10632 0x46008801d058e) (w 0x92a00cc10b0031 0x454245401d851a 0xc4424540b7887a 0x84c2d040ef8926)) (q (w 0x5740fc40f1842a 0xbd413d40fb81aa 0x35420980fa8213 0x79c28e40fb84c6) (w 0x1aa086c35b0666 0x35428b406b8576 0x98c0ae81b701ab 0x47e0d8849c822b))))))) (q (q (q (q (q (q (w 0xacc0398165055d 0x10fc18685128243 0x12e41bf41238872 0x11ec05a8474824b) (w 0x51e185849a8257 0xc6c227834501cd 0xe2a073c36309aa 0x8e414a83870682)) (q (w 0x135415b84c70552 0x2ac073414b86d6 0x39e29e83630296 0xdac1c482530aa1) (w 0x123407f818c829f 0xc941f6830b074e 0x1cc122814104f6 0xd3c22c8375039a))) (q (q (w 0xacc0bd80dd08ea 0x68c26782010302 0x75c23484910366 0x5561b283630522) (w 0x5540abc0970a21 0x10f40d9827306ca 0xb5c14941558022 0x68c10084db06ca)) (q (w 0xe840bd415d8366 0x11b20afc2010302 0x2c422e852d01fe 0x51c107851101ba) (w 0x6cc24f836302be 0x8840ae81b309b6 0x144416b85548163 0xd9414980dd8366)))) (q (q (q (w 0x9cc0ab836482bb 0x554058843d0366 0x25c0c040b18022 0x41c09d81410406) (w 0xa4426a80e70536 0x10f40d9835506ca 0xbc204bc0110162 0x154419382ab043a)) (q (w 0x2c6107836b0712 0x12f204bc0970909 0x34428c40e7839a 0x20c2c7857c81a3) (w 0xd8a0aac2c7012e 0x3fc28a41578afe 0x20c0ab415f80de 0x13fc2304161858e))) (q (q (w 0xfb406883a70772 0x1bc1d4827b075a 0xe34250847d01fe 0x1bc23c41658566) (w 0x155405c829707ca 0x5840b281b30a22 0x2e428b41658566 0xfc1f881ff084a)) (q (w 0x12ec22a84af037a 0x1bc1c6812104f6 0x119423881b30652 0xacc0b0816508de) (w 0xfc0ce846c807f 0x44c0268194807f 0x5ac0978065009b 0x119c1fb8555015a))))) (q (q (q (q (w 0x6cc0b784cf0a22 0x20c0088155007e 0x1c413d403f812e 0x99414f823a815b) (w 0x1c4277412185b6 0x5560f6849280e3 0x57206ec0dd06c9 0x4401f808302aa)) (q (w 0x442bb403f812e 0xaf411d403f807e 0x586186829282bb 0x52e18681a10295) (w 0x41c14981410276 0x131c1b1815706ca 0x127c0d982c709aa 0x15dc04b803f0106))) (q (q (w 0x37424c41578022 0x4ec0a580ca81bb 0x135408382d70282 0x1554070851106ca) (w 0x20c06e81b306c6 0x55c01f80970022 0xfe24280110aee 0xa6401382590731)) (q (w 0x15c04882cf0046 0x12bc1f883ed076a 0xfa04bc2b304f6 0xa3423a40cb8b06) (w 0xd5c24d40dd88ee 0x52e148848a81c3 0xbfc1b48305087a 0x122c180802e82af)))) (q (q (q (w 0x10f417f83690522 0xfc070815708da 0x2942a7402f8196 0x153c26f82d70366) (w 0x15da052c1b3020a 0x2941b440e1822e 0x20c01f82ff08da 0x1214065802f01c2)) (q (w 0x1d407e8514805f 0xb406283b0807f 0x29620b8188805b 0x3161b682a106f1) (w 0x1392065c20f0749 0x110423e80e18522 0xcd428e4105891e 0x5960ed83de82af))) (q (q (w 0x9e03680270159 0x11dc22b80df0241 0x1652090c47704da 0xc0c080416781a6) (w 0x70409b8119023a 0x7ec00081c9076e 0xef4036808703f2 0x14c02b8097079e)) (q (w 0x56c06980850792 0x1b6159802f071e 0x2160698031032d 0x21e24984b70285) (w 0x14ea080c14f02ad 0x22e12b808b0656 0x47628383f90af1 0xbf2031c1ab00c5)))))) (q (q (q (q (q (w 0xa142ca40c38186 0x3ee1c980fa826f 0x1422046c2850119 0xa042c84143869e) (w 0x1c61458070829f 0x141208ac3910229 0xc3c07541578332 0x123c18684d681d7)) (q (w 0xec20b4c539094a 0x5ae0cf80c70062 0x8ea0b6c569093d 0x4341e141718662) (w 0x6ec1ff809482e7 0x144c186848a82eb 0xf040de818682ef 0x5e615583ad0aa2))) (q (q (w 0x2b20c1c03105d5 0xc4037818302f2 0x63629c849c82f3 0x63e11083570af9) (w 0x15442cc8331010d 0x1bc05682ab0a6e 0xb1c1b583570062 0x63c23c843d008e)) (q (w 0x11740b984d4808f 0xa7419f807d063a 0x9741c9844f017a 0x124c017815b060e) (w 0x11c2ba817508f2 0x5dc24f818d0672 0x136a023c16d08da 0x14da03ec1bb00be)))) (q (q (q (w 0x57c05282ab064e 0xbfc24d80ff00de 0x10f4017819909ae 0x5b424f846d08f2) (w 0x77c2af4087808e 0x21c0a583be814b 0xd540bc4087893e 0x2b601784790332)) (q (w 0xdac22e81e70149 0x1cc26b831b014b 0xd5405881bd0a1e 0x3fc182820f0442) (w 0x15d424940b18936 0x71429540bd887a 0x2b405880bc8297 0x21c236849f08f2))) (q (q (w 0xd92023c04702da 0x21e1ac84ab02c2 0x15341678247042d 0xed41f383f30052) (w 0xacc20f8419083a 0x140c0de8383015b 0x9c046806700d2 0xacc172819f01a6)) (q (w 0x122a058c02f0722 0x2c6058843d016a 0x8ec2148041009d 0x155c16b802d00ca) (w 0xb4c152829f0546 0xfdc0bd855501e6 0x56c08783c30a36 0xbfc186848f08b2))))) (q (q (q (q (w 0xd642558365010e 0x67c041853902de 0x2c4017819f00d6 0xb42628364805b) (w 0xb61ac80470162 0xa42a6823d01e1 0x2b41da83e707e6 0x50c20f8419083a)) (q (w 0x504062827506a6 0x67c15982e308ce 0x34c09f81bd073a 0x1941e1851b0722) (w 0x7bc0f58083000e 0x44c001837d005e 0xd640a6816f032a 0x9c046806700d2))) (q (q (w 0xbc159819f01a6 0x4941f885868007 0x122c2c9849d089e 0xd6424d843d0582) (w 0xc01783910566 0x9e1ac81548007 0xa60dd82a50aa9 0x19409780070099)) (q (w 0xd641fb817b08ce 0x9c245400782de 0xe023802d0006 0x1bc0a783d70925) (w 0x124a013c479005e 0x72016c06f029e 0x12cc13d80b90556 0x62c1e383b307d6)))) (q (q (q (w 0x71c0cc849b01fe 0x12ea00ec06f005e 0x1284060838f0556 0x10601781c708be) (w 0x12cc13d80b90a91 0x62c1e383b307d6 0x71c152804101fe 0xbc0cc806b00de)) (q (w 0xaac13884208083 0x9ec05c80cf018e 0xf1c1d983eb0966 0x10424d80ff0316) (w 0x664016828d003a 0x9c037802f038e 0x1fc11d401d88f2 0x9e06c80a903e2))) (q (q (w 0xb74120826b0475 0x95425d84290556 0xdec013848f071e 0x155c0dd80a901b2) (w 0x1ac22c81c70896 0x664037814f0912 0x1bc00e8077005e 0xbc23c81c70332)) (q (w 0x9e05a843c803b 0x71c15983910309 0xb42628368805b 0xc4c290843f01fe) (w 0x74013802f0332 0x106023800308f2 0x124c07f81990059 0x992016c02f0936))))))))) (q (q (q (q (q (q (q (w 0x39c22e804d81be 0xa8c24e823b071e 0x14f41a48127053e 0x10f41be802d051a) (w 0x740138041005e 0xe023800308f2 0xa4403385230859 0x117c159814f01f6)) (q (w 0x71c24a843f0942 0x3240ac811a803b 0xe001848a804f 0x11b2016c3130a41) (w 0x51c1ea40038006 0x24c1d684af094e 0x11da020c2b301a6 0xbc149804109ca))) (q (q (w 0x12aa020c0830442 0x19c00d404f828e 0xa4003804f00e2 0x11e404183590a72) (w 0xc4017819f0082 0x21412e849c800f 0x166c249819f0566 0x96a00dc02f06fa)) (q (w 0x113c087816b0786 0x12740ad816f08ba 0xbc0cf806b0052 0x1c00d84ab05fe) (w 0x1c11084ab0636 0x1140c1400788f2 0x67c00381c700de 0xe442c24007805e)))) (q (q (q (w 0x83c00dc493089e 0xa4c16080318936 0x14e4110802f09ca 0x1674088404188f2) (w 0x1ec0b281eb032a 0x13cc294404582de 0x4741fe845d07a2 0x9740ad80cd0b0e)) (q (w 0xb04249849d089e 0xdf42cd8007087a 0x11e4020816f005e 0x1504003843c809f) (w 0x10fa027c479009e 0xa4c21d80cb0b16 0x32c24940658442 0xbc03e8363028e))) (q (q (w 0xbc03285390062 0x26c00685528063 0x53c07d806701b6 0x124c01781c70566) (w 0x2540bd834f093a 0x12fc05581bb00be 0xbc21e837d0b36 0x17e003804f0062)) (q (w 0x113c06684f50b0d 0x124c0ad81c700cb 0xdf42cd805f093a 0xbc003804f0062) (w 0x17e065849a8063 0x2405080270855 0x27429f802500b6 0x117403380df0982))))) (q (q (q (q (w 0x3fc107814b0a1e 0x69417f8147089e 0xa41a6827306d2 0x71c21e853d051e) (w 0x1c0278031005e 0x8842b9843c804f 0x9e0138031000e 0x133419f81a7063d)) (q (w 0x22c066829d073a 0x124c24e844f04ba 0x166c23c82050582 0x9da014c02f06fa) (w 0x97422780cd053a 0x11e4249849d0582 0x116a014c02f0052 0xacc15d8477008a))) (q (q (w 0x5bc294403186fa 0x6f40e5847908ba 0x9c0cc8007087a 0x56c24e4045805e) (w 0x10f401880450052 0xc8400381ef06ae 0x9c0cc835f0082 0x2fc2494007805e)) (q (w 0x664020859b000e 0xbc013835f06fa 0xe023800308da 0x42003c2ff0021) (w 0x107416783850676 0x9ec25783eb07e2 0xac40c88067037a 0x9e159816f0216)))) (q (q (q (w 0x1382014c4ab08f1 0xa2018c4750526 0x622020c003000e 0x5a4251804585d2) (w 0x45c184404789ae 0x8c02c83dd008a 0xf041fe80470726 0xeec09b83ad076a)) (q (w 0x1bc0cd80d30b02 0xc4424c80110082 0xbc00384d70922 0x148422140238006) (w 0x1c26b84910046 0x53c07740238006 0x8c05b806f005e 0x11f2011c0030082))) (q (q (w 0x138407683d50602 0x1ec061845c8083 0x97424d801900ce 0xacc1c8849d09a2) (w 0xdf423c8493015e 0x10fc18084408033 0x884149808f01da 0x11e0b18008808b)) (q (w 0x88402080190525 0x1660cd8166809f 0x18402d8099008d 0xd5c047807901d6) (w 0x1f417640478936 0x83c180801b093a 0x13c02c8045008e 0x124c15983910022)))))) (q (q (q (q (q (w 0x1c26b8221093e 0x66c071401b805e 0x11e421e849b089e 0x159c0a8834909fa) (w 0x1c00d83630956 0xe01780030046 0x994136815d0241 0xa7c093401b81be)) (q (w 0x2cc00d402386da 0x12d405d83e08037 0xc142843c808b 0x1661408492809f) (w 0x41422b815b07a5 0x11fc095801b0892 0x103c022401b8a82 0x3fc0ad804d08c6))) (q (q (w 0x128c26584530476 0x152c2b083ca808b 0xe3c0ad804d03e6 0x16e0e384a10476) (w 0xe3c026835d00b9 0x16c07f849d0476 0xa0c00d8045038e 0xd5c2a08281050a)) (q (w 0xa8c011836905fe 0xd941a483bf024e 0x153c0d2846d04fe 0xd9403e835f005a) (w 0x122a00dc27f00b2 0x121200dc01b0506 0x13c00d83650aee 0xd200dc00304fe)))) (q (q (q (w 0xdc07a84890a82 0xa0c14282810036 0x25a001c00304fe 0x1542288447033e) (w 0x14427b802f0492 0xacc14e83e48037 0x13dc00d84430862 0x34c218401b80a2)) (q (w 0x166c18b801b019a 0xb0c2c984f700ce 0xbc001805106b2 0x8e1d5814e8037) (w 0x15402b83ab08f1 0x1360a7849e808b 0x114a022c04508f2 0x15402b84490046))) (q (q (w 0x3fc06685008047 0x48c21881990722 0xc5c01184350886 0x136c0d281bb04fa) (w 0xbc11080510b26 0x1b423e404f84fe 0x7bc204847f08ca 0x1bc026405b805e)) (q (w 0x9fc017804d80b6 0x85a02dc43d009e 0x22408c80fd01fe 0xfac1e5826f03f2) (w 0xf141e383c1072e 0xae40c080f3030e 0x6ec0ad81c70976 0x15c204805300de))))) (q (q (q (q (w 0xc5c2358499092e 0x166c02d843b01ba 0xbc0f7801b009e 0x884001805104fe) (w 0xa14140843a809f 0x3400a823080b7 0xdd40bf832301f2 0x8ec1a4834d04ce)) (q (w 0xc4c0f880a906c2 0x13401181bb00a2 0x124c02d843d005e 0x16c001804f0036) (w 0x10f4022802e801b 0x124c14984e500b6 0x384006c003001a 0x39428f83e4802b))) (q (q (w 0x27c05180670172 0xca408a84270072 0x119423d847d0606 0xb9c1e6401b8566) (w 0xe405c854702ae 0x27c04e83a5004a 0x53c0738067003a 0xacc14880830332)) (q (w 0x127c00d846d038e 0x166c05a829100a2 0xc249802f005a 0x5602c8015001a) (w 0x12bc1f88587089d 0x7ac033849f04f6 0xe541ac802f03de 0x7bc0f5807b0582)))) (q (q (q (w 0x124c0288359005e 0x122200dc00d0006 0x122a00ec2810506 0x74017847900be) (w 0x5a011c46d0a72 0x10bc06b80430066 0x97c11d8009047e 0xa5c153822704ba)) (q (w 0x5041058379018a 0xd3c07c82250272 0x3c00582070056 0x254273804b02f6) (w 0x20c02880ab0376 0x26190807500ce 0x2424e815b00c9 0xacc1c881c70976))) (q (q (w 0x11e4245802f0332 0x127c2368023003a 0x5400e801b0926 0x11e2004c003001a) (w 0xa2005c29309ca 0x8ea005c00b0626 0x361aa850b065a 0x15741aa83fb00c5)) (q (w 0x424155800c801f 0x7c400781d5037a 0x361aa82810152 0x29200ac055089d) (w 0x3c00681d500e6 0xbc0cc83550152 0x5421e400d8502 0x2e005800d001f))))))) (q (q (q (q (q (w 0x10f2006c56908f1 0x86411d401580de 0x1242154017861a 0x34c04880d1004a) (w 0x93c21e81990502 0x142c1c583b302a6 0x4240c382ab078e 0xdac00b8101037a)) (q (w 0xa04017819906aa 0x70c000812c802f 0xa04084803f037e 0x5c428540018332) (w 0x15c02980010556 0x10f41aa8281005e 0x5c14983610636 0x5140bf8351002a))) (q (q (w 0x4bc09a81410276 0x2a426a82b7020e 0x341aa80510376 0x24001800f0016) (w 0xf8c107849a8003 0x6b4098400b8502 0x424039845c801b 0x7a41c482ab037a)) (q (w 0x157c1fd832f002b 0x7bc1b584790332 0x15a41aa8281005e 0x5040c04017801a) (w 0x6e1e1813309aa 0x6c08683330029 0x5c18d84790332 0x7bc1b58569001a)))) (q (q (q (w 0xd541b18281005e 0x41df829100a2 0x124c23680090006 0x26053843c8003) (w 0x15641b781410009 0x13f40dd80a906f6 0x37c0404005854a 0x4f4051809f01f2)) (q (w 0xd941a6854302fa 0x14007828f0a82 0x6000800300a2 0x16221824908fd) (w 0x164c13e81bb09b5 0xf6a006c051015e 0x14423e844109ee 0x9c01d842c801f))) (q (q (w 0x10cc09480d50686 0x7840a483f1083a 0x64425783eb037a 0x19c08182b304f6) (w 0x13dc0f583c3062e 0x1441ac840502de 0xbc2cd81ef0006 0x3c23c800109ae)) (q (w 0xc0188005001a 0x16000800709ae 0x3a424982890879 0x36000802f000e) (w 0xbfc0204005800a 0x1411082930022 0x8ba002c00d0002 0x4c07b8021003e))))) (q (q (q (w 0x2d401e84e3013e 0x4003848b0522 0x36002800300a2 0x127c0028019005d) (w 0x3e00084d7001a 0x113c066829d0015 0x1f424983910566 0x3a005c53906c6)) (q (w 0x127c005859b008e 0xbc002800d0442 0x71c08f800109ae 0x3424f800b001e) (w 0x124c26b802f000a 0x22002c001000e 0x1c00280030ace 0x150400e40038002))) (w 0xa0c01b80f5006a 0xc13f82850502 0x2 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok788477 : (runProg 5 (evenMask 217) (s788477,get4 s788477 0) p788477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h43 h58 h59 h62 h92 h114 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u90 := (R (R (R Z4042 u26 26) u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u124 := (R (R (R Z4145 u50 50) u60 60) u114 114)
  have u126 := (R (R (R Z4146 u50 50) u62 62) u114 114)
  have good : Claims4 f s788477 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1657 u92 92) u128 128),Z3789,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z564 u107 107),(R u43 (R u42 Z2224 42) 43),Z4067,(R Z564 u107 107)⟩,⟨(R Z962 u17 17),Z2653,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R Z3233 u59 59) u61 61),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1818,Z3896,(R u65 Z130 65)⟩,⟨(R Z616 u92 92),(R u126 Z2365 126),Z4150,(R Z616 u92 92)⟩,⟨Z1031,(R u126 Z2793 126),Z1031,Z1031⟩,⟨(R u85 Z1475 85),Z3328,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z335,(R u101 Z1934 101),Z3936,Z335⟩,⟨Z784,Z2418,Z784,Z784⟩,⟨(R u85 Z1109 85),Z2886,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1557,Z3572,Z1557,Z1557⟩⟩,⟨⟨(R u90 Z499 90),Z2030,Z3977,(R u90 Z499 90)⟩,⟨Z811,(R Z2487 u128 128),Z811,Z811⟩,⟨Z1214,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z1214,Z1214⟩,⟨Z1596,Z3680,Z1596,Z1596⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3829,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z576,(R u43 Z2230 43),Z4105,Z576⟩,⟨Z970,(R (R Z2671 u50 50) u60 60),Z970,Z970⟩,⟨(R (R Z1365 u25 25) u59 59),(R Z3259 u128 128),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨Z155,Z1853,Z3906,Z155⟩,⟨(R Z670 u69 69),(R Z2377 u106 106),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1040 u92 92),Z2811,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u90 Z1527 90),Z3341,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z402,(R u37 Z1971 37),Z3945,Z402⟩,⟨Z791,Z2456,Z791,Z791⟩,⟨(R u85 Z1157 85),(R u121 Z2935 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1562,Z3579,Z1562,Z1562⟩⟩,⟨⟨(R u43 Z516 43),Z2045,Z4022,(R u43 Z516 43)⟩,⟨Z819,Z2604,Z819,Z819⟩,⟨Z1221,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z1221,Z1221⟩,⟨Z1600,Z3721,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u43 Z1774 43),Z3861,(R u65 Z69 65)⟩,⟨Z590,(R u124 Z2269 124),Z4113,Z590⟩,⟨Z982,Z2683,Z982,Z982⟩,⟨(R Z1389 u92 92),Z3274,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z161,Z1870,Z3918,Z161⟩,⟨Z723,(R u43 Z2387 43),Z723,Z723⟩,⟨(R u85 Z1062 85),Z2849,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u90 Z1538 90),Z3436,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z459,(R u101 Z1996 101),Z3957,Z459⟩,⟨Z795,Z2461,Z795,Z795⟩,⟨(R u85 Z1170 85),(R u121 Z2943 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1582,Z3619,Z1582,Z1582⟩⟩,⟨⟨(R u43 Z528 43),Z2055,Z4030,(R u43 Z528 43)⟩,⟨Z825,(R Z2619 u59 59),Z825,Z825⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z3144 121),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1627,Z3758,Z1627,Z1627⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1797,Z3883,(R u65 Z118 65)⟩,⟨Z606,(R u42 Z2330 42),Z4140,Z606⟩,⟨Z1010,(R u124 Z2693 124),Z1010,Z1010⟩,⟨Z1399,Z3321,Z1399,Z1399⟩⟩,⟨⟨Z185,(R u101 Z1895 101),Z3928,Z185⟩,⟨Z777,(R u43 Z2399 43),Z777,Z777⟩,⟨(R u85 Z1103 85),Z2859,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3510,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩⟩,⟨⟨(R Z480 u26 26),Z2019,Z3969,(R Z480 u26 26)⟩,⟨Z807,(R Z2482 u128 128),Z807,Z807⟩,⟨Z1199,(R u124 (R u121 Z3029 121) 124),Z1199,Z1199⟩,⟨Z1588,Z3654,Z1588,Z1588⟩⟩,⟨⟨Z543,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R (R Z4057 u50 50) u114 114),Z543⟩,⟨(R (R Z932 u81 81) u114 114),Z2643,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R u126 (R Z3209 u122 122) 126),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z1631,Z3762,Z1631,Z1631⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1658 u92 92) u128 128),Z3795,(R u65 Z19 65)⟩,⟨Z565,(R u43 (R u42 Z2225 42) 43),Z4070,Z565⟩,⟨Z967,Z2654,Z967,Z967⟩,⟨Z1341,(R (R Z3234 u59 59) u61 61),Z1341,Z1341⟩⟩,⟨⟨Z139,Z1839,Z3897,Z139⟩,⟨(R Z617 u92 92),(R u126 Z2369 126),Z4153,(R Z617 u92 92)⟩,⟨(R Z1036 u92 92),(R u126 Z2794 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1496,Z3333,Z1496,Z1496⟩⟩,⟨⟨Z344,(R u101 Z1936 101),Z3939,Z344⟩,⟨Z787,(R Z2430 u107 107),Z787,Z787⟩,⟨(R u85 Z1111 85),Z2889,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1558,Z3575,Z1558,Z1558⟩⟩,⟨⟨(R u90 Z502 90),Z2031,Z3980,(R u90 Z502 90)⟩,⟨Z813,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z813,Z813⟩,⟨Z1215,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z1215,Z1215⟩,⟨Z1597,Z3708,Z1597,Z1597⟩⟩⟩,⟨⟨⟨Z35,Z1765,Z3830,Z35⟩,⟨Z587,(R u43 Z2232 43),(R (R Z4106 u50 50) u114 114),Z587⟩,⟨Z971,(R u124 Z2678 124),Z971,Z971⟩,⟨(R Z1366 u59 59),(R Z3260 u128 128),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z157,Z1867,(R (R Z3910 u50 50) u114 114),Z157⟩,⟨Z671,Z2382,Z671,Z671⟩,⟨(R Z1041 u92 92),Z2814,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u90 Z1532 90),Z3412,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u1 Z408 1),Z1983,Z3949,(R u1 Z408 1)⟩,⟨Z792,Z2457,Z792,Z792⟩,⟨(R u85 Z1159 85),(R u121 Z2936 121),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1563,Z3614,Z1563,Z1563⟩⟩,⟨⟨(R u43 Z519 43),Z2046,Z4025,(R u43 Z519 43)⟩,⟨Z821,(R (R Z2615 u49 49) u59 59),Z821,Z821⟩,⟨Z1222,(R u126 (R u121 Z3132 121) 126),Z1222,Z1222⟩,⟨Z1603,Z3722,Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u43 Z1782 43),Z3875,(R u65 Z70 65)⟩,⟨Z591,(R (R Z2271 u106 106) u107 107),(R (R Z4133 u50 50) u114 114),Z591⟩,⟨(R Z985 u81 81),(R u124 Z2690 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1390 u92 92),Z3284,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z172,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3919,Z172⟩,⟨Z724,(R u43 Z2388 43),Z724,Z724⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2850,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3437,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩⟩,⟨⟨(R u42 Z463 42),(R u101 Z1998 101),Z3960,(R u42 Z463 42)⟩,⟨Z796,Z2462,Z796,Z796⟩,⟨(R u85 Z1171 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1583,Z3620,Z1583,Z1583⟩⟩,⟨⟨(R u43 Z531 43),Z2056,Z4050,(R u43 Z531 43)⟩,⟨Z883,Z2630,Z883,Z883⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1628,Z3759,Z1628,Z1628⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1801,Z3884,(R u65 Z126 65)⟩,⟨(R Z612 u92 92),(R u42 Z2340 42),(R (R Z4141 u50 50) u114 114),(R Z612 u92 92)⟩,⟨Z1014,(R Z2696 u114 114),Z1014,Z1014⟩,⟨Z1400,Z3322,Z1400,Z1400⟩⟩,⟨⟨Z186,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3931,Z186⟩,⟨Z780,(R u43 Z2401 43),Z780,Z780⟩,⟨(R u85 Z1106 85),Z2865,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3512,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩⟩,⟨⟨(R u90 Z488 90),Z2025,Z3972,(R u90 Z488 90)⟩,⟨Z808,(R Z2484 u128 128),Z808,Z808⟩,⟨Z1200,(R u121 Z3036 121),Z1200,Z1200⟩,⟨Z1591,Z3665,Z1591,Z1591⟩⟩,⟨⟨Z544,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z4058,Z544⟩,⟨Z936,Z2644,Z936,Z936⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z1632,Z3763,Z1632,Z1632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u42 Z1723 42),Z3816,(R u65 Z21 65)⟩,⟨Z566,(R u43 (R u42 Z2227 42) 43),(R (R Z4071 u50 50) u114 114),Z566⟩,⟨Z968,Z2657,Z968,Z968⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z3236 u59 59),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨Z141,Z1842,Z3900,Z141⟩,⟨Z647,(R u126 Z2371 126),Z4164,Z647⟩,⟨(R Z1037 u92 92),(R (R Z2802 u114 114) u117 117),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1500,Z3337,Z1500,Z1500⟩⟩,⟨⟨Z345,(R u101 Z1939 101),Z3940,Z345⟩,⟨Z788,(R Z2434 u107 107),Z788,Z788⟩,⟨(R u85 Z1112 85),Z2898,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1559,Z3577,Z1559,Z1559⟩⟩,⟨⟨(R Z507 u106 106),Z2042,Z4018,(R Z507 u106 106)⟩,⟨Z814,Z2594,Z814,Z814⟩,⟨Z1216,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z1216,Z1216⟩,⟨Z1598,Z3716,Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u43 Z1770 43),Z3832,(R u65 Z64 65)⟩,⟨Z588,(R u124 Z2266 124),Z4107,Z588⟩,⟨Z972,(R u124 Z2681 124),Z972,Z972⟩,⟨(R (R Z1367 u25 25) u59 59),Z3272,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨Z158,Z1868,Z3911,Z158⟩,⟨Z710,(R u43 Z2383 43),Z710,Z710⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2840,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3432,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1985 101),Z3952,(R u65 Z434 65)⟩,⟨Z793,Z2458,Z793,Z793⟩,⟨(R u85 Z1166 85),(R u121 Z2938 121),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1572,Z3616,Z1572,Z1572⟩⟩,⟨⟨(R u43 Z521 43),Z2048,(R (R Z4026 u50 50) u114 114),(R u43 Z521 43)⟩,⟨Z822,(R (R Z2616 u49 49) u59 59),Z822,Z822⟩,⟨Z1226,(R u126 (R u121 Z3137 121) 126),Z1226,Z1226⟩,⟨Z1605,Z3724,Z1605,Z1605⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u43 Z1785 43),Z3880,(R u65 Z71 65)⟩,⟨Z595,(R u101 Z2304 101),Z4134,Z595⟩,⟨(R Z988 u81 81),(R u124 Z2691 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1391 u92 92),Z3317,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z175,(R u101 Z1889 101),Z3922,Z175⟩,⟨Z772,(R u43 Z2389 43),Z772,Z772⟩,⟨Z1076,(R Z2855 u117 117),Z1076,Z1076⟩,⟨(R u126 Z1542 126),Z3439,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u42 Z472 42),(R u101 Z2000 101),Z3963,(R u42 Z472 42)⟩,⟨Z797,Z2472,Z797,Z797⟩,⟨Z1180,(R u124 (R u121 Z3026 121) 124),Z1180,Z1180⟩,⟨Z1584,Z3651,Z1584,Z1584⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z2112 u97 97) u106 106) u107 107),Z4053,(R u43 Z532 43)⟩,⟨(R u90 Z920 90),Z2641,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u121 Z1274 121),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1629,Z3760,Z1629,Z1629⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1813 u97 97) u107 107),Z3885,(R u65 Z128 65)⟩,⟨(R Z614 u92 92),(R u42 Z2342 42),(R (R Z4144 u50 50) u114 114),(R Z614 u92 92)⟩,⟨Z1015,Z2753,Z1015,Z1015⟩,⟨Z1402,Z3325,Z1402,Z1402⟩⟩,⟨⟨Z187,(R u37 Z1907 37),(R (R Z3932 u50 50) u114 114),Z187⟩,⟨Z781,Z2412,Z781,Z781⟩,⟨(R u85 Z1107 85),Z2884,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1553,Z3514,Z1553,Z1553⟩⟩,⟨⟨(R u90 Z491 90),Z2028,(R (R Z3973 u50 50) u114 114),(R u90 Z491 90)⟩,⟨Z809,(R Z2485 u128 128),Z809,Z809⟩,⟨Z1202,(R u121 Z3038 121),Z1202,Z1202⟩,⟨Z1592,Z3668,Z1592,Z1592⟩⟩,⟨⟨Z546,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z4061,Z546⟩,⟨Z944,Z2645,Z944,Z944⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z3211,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3764,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u42 Z1727 42),Z3826,(R u65 Z25 65)⟩,⟨Z567,(R u43 Z2228 43),Z4078,Z567⟩,⟨Z969,Z2666,Z969,Z969⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z3258 u128 128),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨Z149,Z1844,Z3902,Z149⟩,⟨(R Z669 u69 69),(R u126 Z2375 126),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1039 u92 92),Z2806,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1514,Z3339,Z1514,Z1514⟩⟩,⟨⟨Z400,(R u37 Z1959 37),Z3943,Z400⟩,⟨Z789,Z2435,Z789,Z789⟩,⟨(R u85 Z1156 85),(R Z2910 u128 128),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1560,Z3578,Z1560,Z1560⟩⟩,⟨⟨Z512,Z2043,Z4019,Z512⟩,⟨Z815,Z2600,Z815,Z815⟩,⟨Z1219,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z1219,Z1219⟩,⟨Z1599,Z3719,Z1599,Z1599⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u43 Z1773 43),Z3854,(R u65 Z67 65)⟩,⟨Z589,(R u124 Z2268 124),Z4110,Z589⟩,⟨Z980,(R u124 Z2682 124),Z980,Z980⟩,⟨(R Z1388 u92 92),Z3273,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z159,Z1869,Z3914,Z159⟩,⟨Z722,Z2385,Z722,Z722⟩,⟨(R u85 Z1060 85),Z2841,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u90 Z1537 90),Z3434,(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1987 101),(R (R Z3953 u50 50) u114 114),(R u65 Z437 65)⟩,⟨Z794,Z2460,Z794,Z794⟩,⟨(R u85 Z1168 85),(R u121 Z2941 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1580,Z3618,Z1580,Z1580⟩⟩,⟨⟨(R u43 Z522 43),Z2054,Z4027,(R u43 Z522 43)⟩,⟨Z823,(R (R Z2618 u49 49) u59 59),Z823,Z823⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u126 (R u121 Z3138 121) 126),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1606,Z3756,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1788 u33 33),Z3881,(R u65 Z117 65)⟩,⟨Z604,Z2329,Z4137,Z604⟩,⟨Z989,Z2692,Z989,Z989⟩,⟨(R Z1392 u92 92),Z3318,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z177,(R u101 Z1891 101),Z3924,Z177⟩,⟨Z774,Z2392,Z774,Z774⟩,⟨(R u21 Z1081 21),(R Z2856 u117 117),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u90 Z1543 90),Z3505,(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u42 Z474 42),Z2017,Z3965,(R u42 Z474 42)⟩,⟨Z804,Z2474,Z804,Z804⟩,⟨Z1182,(R u124 (R u121 Z3027 121) 124),Z1182,Z1182⟩,⟨Z1587,Z3652,Z1587,Z1587⟩⟩,⟨⟨Z541,(R u42 (R Z2139 u41 41) 42),Z4056,Z541⟩,⟨(R u90 Z923 90),Z2642,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u90 Z1331 90),(R (R u126 (R Z3207 u122 122) 126) u128 128),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z1630,Z3761,Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1817 u97 97) u107 107),Z3886,(R u65 Z129 65)⟩,⟨(R Z615 u92 92),(R u126 Z2358 126),(R (R Z4147 u50 50) u114 114),(R Z615 u92 92)⟩,⟨Z1019,(R (R (R Z2778 u50 50) u53 53) u62 62),Z1019,Z1019⟩,⟨Z1411,Z3327,Z1411,Z1411⟩⟩,⟨⟨Z334,(R u101 Z1932 101),Z3933,Z334⟩,⟨Z783,Z2417,Z783,Z783⟩,⟨(R u85 Z1108 85),Z2885,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1554,Z3524,Z1554,Z1554⟩⟩,⟨⟨(R u90 Z497 90),Z2029,Z3974,(R u90 Z497 90)⟩,⟨Z810,(R Z2486 u128 128),Z810,Z810⟩,⟨Z1213,(R u121 Z3040 121),Z1213,Z1213⟩,⟨Z1595,Z3670,Z1595,Z1595⟩⟩,⟨⟨(R Z560 u107 107),Z2223,Z4064,(R Z560 u107 107)⟩,⟨Z945,Z2647,Z945,Z945⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z3232 u59 59) u61 61),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R (R Z1655 u92 92) u128 128),Z3787,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p788477 ok788477)
