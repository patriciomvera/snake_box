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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105562780467216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 1614019) (lf 136904835915977)) (node (node (lf 110512261111941) (lf 1474595) (lf 110512261111941) (lf 110512261111941)) (lf 792726454291169416) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 1677910035) (lf 139650191573046) (lf 1677910035) (lf 1677910035)) (lf 106114751766673) (lf 1540282755513368598) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 140202699514015) (lf 3260747))) (node (node (node (lf 4630683653) (lf 12080840728) (lf 4630683653) (lf 4630683653)) (lf 1368227) (lf 6912860231) (lf 1958123)) (node (node (lf 918828891648401540) (lf 1335403) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315267629) (lf 14966989007) (lf 17114783927)) (node (node (lf 100615985488007) (lf 15435874371) (lf 100615985488007) (lf 100615985488007)) (lf 103915996995733) (lf 136904298930329) (lf 3440927)) (node (lf 86441664369572614550798358) (lf 69823350956091) (lf 1013431976714764496) (lf 3178845))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 99135164195684672269221896) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 123156577386536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 62128917192781) (lf 139104999932092)) (node (node (lf 119307280507029) (lf 131954818023496) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 6510321755) (lf 3309867)) (node (lf 8191210140627843104910) (lf 140200686117039) (lf 129757540286628) (lf 3228009))) (node (node (node (lf 40134925950981) (lf 92369580261406) (lf 40134925950981) (lf 40134925950981)) (lf 6715398561535624495238) (lf 1679555) (lf 62129856913489)) (node (node (lf 1677893651) (lf 1925300) (lf 1677893651) (lf 1677893651)) (lf 35737416605737) (lf 132506252353737) (lf 1148553160883421374)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 69825498701915) (lf 3506497)) (node (lf 53328528777233) (lf 96716463925156082222497824) (lf 9076870068535266164902) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 1613893) (lf 16175145161)) (node (node (lf 110512261243017) (lf 12885426211) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915941000) (lf 15906611405) (lf 2023603)) (node (node (lf 1677910023) (lf 123158187999296) (lf 1677910023) (lf 1677910023)) (lf 132504104607913) (lf 1777753) (lf 3490067)) (node (lf 88521223348365) (lf 106115557073053) (lf 106390194929471084095537232) (lf 3178833))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 10773096719422698307588) (lf 113812943986823) (lf 62129722466349)) (node (node (lf 113809185431687) (lf 2031651) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 13893165199) (lf 16712122600)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 99517749035156) (lf 136354476007576) (lf 3227941)) (node (lf 122606352326811) (lf 69823350956079) (lf 1013431976446263456) (lf 3440993))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 128107668906183) (lf 132507192058031)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 62128917192721) (lf 70927023726687)) (node (node (lf 119307817394325) (lf 126458870415456) (lf 119307817394325) (lf 119307817394325)) (lf 1107986125593821334) (lf 6241755165) (lf 3424567)) (node (lf 18144022470681) (lf 140200551866527) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 10603749406) (lf 40134926082057) (lf 40134926082057)) (lf 31339370061863) (lf 1794255) (lf 111225898279995991999184944)) (node (node (lf 1946329093) (lf 17047126142) (lf 1946329093) (lf 1946329093)) (lf 62126769446953) (lf 8855446076609906966728) (lf 70927023611969)) (node (node (lf 102815008776339) (lf 2031851) (lf 102815008776339) (lf 102815008776339)) (lf 12550824091) (lf 6510338079) (lf 3227973)) (node (lf 53330676293657) (lf 96718788228421268019740704) (lf 62129454243881) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 16644177936) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 13758963909) (lf 15638012073)) (node (node (lf 24740957921293) (lf 1597603) (lf 24740957921293) (lf 24740957921293)) (lf 1433773) (lf 1695823) (lf 1859795)) (node (node (lf 3691175943) (lf 131954281152576) (lf 3691175943) (lf 3691175943)) (lf 8855301943827497320616) (lf 6510288969) (lf 3408153)) (node (lf 121508719730829) (lf 139100905971885) (lf 106390194929469984315408416) (lf 3539285))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 1035937878814244998) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 17046683683) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 8781650092566125265038) (lf 17114833147)) (node (node (lf 31338296188937) (lf 2064451) (lf 31338296188937) (lf 31338296188937)) (lf 34638441930775) (lf 14967087323) (lf 3375401)) (node (lf 122606218076311) (lf 96114251522628260181950494) (lf 15638225061) (lf 3539297))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 119310502109321) (lf 140203773452495)) (node (node (lf 10403094675) (lf 12215287862) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 114912858284177) (lf 1720445434923434046)) (node (node (lf 972865490711134356) (lf 16644833376) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953558553) (lf 139103322218701) (lf 3277117)) (node (lf 18144022437905) (lf 140200551768223) (lf 13208364209916567142438) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 10604077086) (lf 110510650499207) (lf 110510650499207)) (lf 31339370061833) (lf 1053962173398220994) (lf 132507192107241)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 97318524493969) (lf 729109) (lf 3195139)) (node (node (lf 981886983818403986) (lf 17047576702) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 6375989279) (lf 3375433)) (node (lf 106113677910173) (lf 106115624304816) (lf 1621353597059530792) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 1630279) (lf 136904835670185)) (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 5302181903) (lf 17114800375)) (node (node (lf 87421443301511) (lf 13422362691) (lf 87421443301511) (lf 87421443301511)) (lf 12148170899) (lf 6510288921) (lf 3522841)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 123710025179297) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 16912678936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148056197) (lf 40136939708425) (lf 9298240007368015970476)) (node (node (lf 26939175854089) (lf 105564391079976) (lf 26939175854089) (lf 26939175854089)) (lf 15906349229) (lf 44535523123217) (lf 17114816699)) (node (node (lf 84628054252200188107210760) (lf 123158724870216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396149973103861782) (lf 14698569883) (lf 3522857)) (node (lf 122608365592719) (lf 106115691372719) (lf 15906414757) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 16644276252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 8560262142083443769480) (lf 9372026984762366017710)) (node (node (lf 12013756563) (lf 13423247432) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 132505178579145) (lf 1148555360443678942)) (node (node (lf 1269787) (lf 15772467302) (lf 1269787) (lf 1269787)) (lf 4094124059) (lf 1008927827197264028) (lf 3375425)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 16912728094) (lf 84122371432581) (lf 84122371432581)) (lf 89464347790445215167578120) (lf 7315497029) (lf 1085498367919587504)) (node (node (lf 99516339626117) (lf 15772074038) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849681) (lf 6376071239) (lf 3326211)) (node (node (lf 33537051025429) (lf 2064632) (lf 33537051025429) (lf 33537051025429)) (lf 106115557187741) (lf 140202833862863) (lf 3490121)) (node (lf 123705863954585) (lf 106115489988768) (lf 15638257833) (lf 10939924496))))) (node (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 1630403) (lf 136904835915945)) (node (node (lf 92919001391241) (lf 1474723) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957412) (lf 14832738501) (lf 2056439)) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 188022797303830) (lf 3547567)) (node (lf 121506840682651) (lf 106115557138605) (lf 1144037465621479630) (lf 3293515))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 1466531) (lf 6912794631) (lf 1925347)) (node (node (lf 918828892453707908) (lf 1925283) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009381) (lf 16040730831) (lf 16577781943)) (node (node (lf 711652314142883974) (lf 15436636262) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996881045) (lf 136903761928345) (lf 3490079)) (node (lf 86441664369572614550765582) (lf 35738356211759) (lf 8302034753247350751392) (lf 3318163))) (node (node (node (lf 4764917767) (lf 92369446043676) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 99135754527523827993837576) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 62128917192777) (lf 1139548160517701820)) (node (node (lf 119307817394327) (lf 16644636744) (lf 119307817394327) (lf 119307817394327)) (lf 855784546461073558) (lf 6241869853) (lf 3326251)) (node (lf 8191210140627843072142) (lf 140200686117023) (lf 129757942939812) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 12080889886) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707362447522) (lf 1794253) (lf 62129856716849)) (node (node (lf 1946329107) (lf 16107602032) (lf 1946329107) (lf 1946329107)) (lf 35737416605713) (lf 123709085524113) (lf 9408965512754617893054)) (node (node (lf 102815008792731) (lf 16107044971) (lf 102815008792731) (lf 102815008792731)) (lf 12819325107) (lf 53332690034719) (lf 3522881)) (node (lf 53330676293661) (lf 96718788228421268288241712) (lf 9076870067985174806694) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 5167980613) (lf 16175145129)) (node (node (lf 7379454313395251101828) (lf 12886237248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 385069) (lf 14832738445) (lf 2056419)) (node (node (lf 3691192343) (lf 126456722931776) (lf 3691192343) (lf 3691192343)) (lf 132503030800529) (lf 794713) (lf 3178773)) (node (lf 121506840682645) (lf 139101174472877) (lf 106389051217826615441096736) (lf 3375445))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (lf 1315075282931302404) (lf 127007083520135) (lf 1639370194860736556)) (node (node (lf 96217938927759) (lf 2031779) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 16040845519) (lf 16712122584)) (node (node (lf 18143619768341) (lf 16107724912) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 136354006106264) (lf 3309861)) (node (lf 105014166282391) (lf 69823350956063) (lf 1013430876934635680) (lf 3473761))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 88859811120685952352403462) (lf 119310502125705) (lf 140203907735759)) (node (node (lf 1543675923) (lf 16644374568) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 101553901283135817486237712) (lf 70927023595583)) (node (node (lf 119307280490633) (lf 15033262176) (lf 119307280490633) (lf 119307280490633)) (lf 1107989974220062870) (lf 12839366271999406604316) (lf 3473719)) (node (lf 18144022470673) (lf 105015642808479) (lf 1612349146718330950) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 109961766567966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 31338833174537) (lf 1925327) (lf 111225344864161882050265136)) (node (node (lf 10182728842672787832836) (lf 105565330604086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62125695639569) (lf 8855378520966094717072) (lf 70926084087873)) (node (node (lf 120407194820755) (lf 2064491) (lf 120407194820755) (lf 120407194820755)) (lf 16845856923) (lf 69825498701855) (lf 3162439)) (node (lf 53330676293649) (lf 96718788228420168508112928) (lf 57731273269289) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 16912613392) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 112713432342661) (lf 136905372803273)) (node (node (lf 42333143965709) (lf 13422362659) (lf 42333143965709) (lf 42333143965709)) (lf 1532077) (lf 5436465223) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 16644571200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855234388183685070992) (lf 6510288921) (lf 3424537)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 123710025212121) (lf 3359063))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 12148088997) (lf 1035941177349128326) (lf 139104396091565)) (node (node (lf 113811198828687) (lf 17046986878) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 1712209) (lf 16980599003)) (node (node (lf 84628054144109948558278664) (lf 2064579) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772698647) (lf 14832853203) (lf 3424553)) (node (lf 105014032031887) (lf 106115691405495) (lf 15906660517) (lf 3359079))) (node (node (node (lf 11208417415) (lf 10469859356) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 8560262142083443769540) (lf 140203773452463)) (node (node (lf 14161191059) (lf 12886376512) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 132506252353743) (lf 1720445434923302974)) (node (node (lf 972861642219094152) (lf 16913268832) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772715033) (lf 123709890863261) (lf 3326269)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 1612349146650951718) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 15771877406) (lf 92919001325703) (lf 92919001325703)) (lf 57728186064937) (lf 1679437) (lf 132507192107185)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849705) (lf 761925) (lf 3227907)) (node (node (lf 981886983952621714) (lf 16644964464) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221912093) (lf 8523603999) (lf 3408201)) (node (lf 123705863954589) (lf 106115624304800) (lf 16175145191) (lf 85771570872336)))) (node (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 303139) (lf 5302198343) (lf 893035)) (node (node (lf 112710479093893) (lf 15435874339) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064430754) (lf 7449862223) (lf 16712130791)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 53332287234073) (lf 3277083)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 123709890961617) (lf 3490135))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 44535120453641) (lf 1957999)) (node (node (lf 79724190736521) (lf 11274838056) (lf 79724190736521) (lf 79724190736521)) (lf 15906218125) (lf 62128917192783) (lf 139104127525053)) (node (node (lf 84628054252200188107194376) (lf 126457259802696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396146674501730326) (lf 16846119067) (lf 3195179)) (node (lf 7010483411371519295630) (lf 106115691372703) (lf 129757943185604) (lf 3506535))) (node (node (node (lf 1122313) (lf 16912711708) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 8560262142083443753096) (lf 8855513644349823500462)) (node (node (lf 14161240211) (lf 15033860192) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 114912724066449) (lf 1148555360443678910)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 1135028616763637916) (lf 3408193)) (node (lf 35736342732825) (lf 1581121) (lf 9076870068535266394278) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 139648580960286) (lf 110510650499205) (lf 110510650499205)) (lf 89464347826474012186542088) (lf 7315628109) (lf 8892402629997261095088)) (node (node (lf 702645114753925252) (lf 131953610063926) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751766697) (lf 6376071191) (lf 3350935)) (node (node (lf 33537319477269) (lf 17047683198) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472891) (lf 123710025097375) (lf 3539273)) (node (lf 106113677910161) (lf 1597507) (lf 136905372803303) (lf 92368640737296))))) (node (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 1728707) (lf 128108608430249)) (node (node (lf 110511187435657) (lf 12214255651) (lf 110511187435657) (lf 110511187435657)) (lf 1044928033423917192) (lf 15906480325) (lf 2023651)) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (lf 132503030833297) (lf 188022394503190) (lf 3383707)) (node (lf 121506572230805) (lf 106115557138589) (lf 1144036915530023070) (lf 3342667))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (lf 1859747) (lf 98531217785703672605851654) (lf 2056427)) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 7315234853) (lf 14966972615) (lf 136905775456473)) (node (node (lf 819742003801809042) (lf 1925187) (lf 819742003801809042) (lf 819742003801809042)) (lf 103366241173668) (lf 136354476007624) (lf 3522847)) (node (lf 88521357615255) (lf 35738356211743) (lf 1013431976714764448) (lf 3375457))) (node (node (node (lf 4765048839) (lf 12080873500) (lf 4765048839) (lf 4765048839)) (lf 56627600613383) (lf 99135754527527676485877768) (lf 140203907735783)) (node (node (lf 7674638256168252850312) (lf 11275165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 53331750363153) (lf 139104060407996)) (node (node (lf 119307280507017) (lf 16913072200) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220161190) (lf 6510321741) (lf 3359031)) (node (lf 8191210140077751713934) (lf 105015911309471) (lf 1892455) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 100066161770526) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 1925325) (lf 62129454063665)) (node (node (lf 1946361877) (lf 2031796) (lf 1946361877) (lf 1946361877)) (lf 62126769446957) (lf 132505178546321) (lf 70927023743073)) (node (node (lf 120407194837147) (lf 16108052592) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 6510338127) (lf 3547567)) (node (lf 35736342700049) (lf 96718788228421268288241696) (lf 1908841) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 15771762704) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 4899512325) (lf 16712016073)) (node (node (lf 7379454317793297612932) (lf 1597475) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876591) (lf 15906480269) (lf 2056403)) (node (node (lf 3691175955) (lf 12885778496) (lf 3691175955) (lf 3691175955)) (lf 132504104607889) (lf 729161) (lf 3211543)) (node (lf 121506572181645) (lf 139101174472861) (lf 106390194929471084095537184) (lf 3391829))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 1035941177416278210) (lf 16980517101)) (node (node (lf 113810124972175) (lf 2064419) (lf 113810124972175) (lf 113810124972175)) (lf 11879686285) (lf 14966972559) (lf 136905708339416)) (node (node (lf 13745439023113) (lf 2031683) (lf 13745439023113) (lf 13745439023113)) (lf 103366241058964) (lf 6376104027) (lf 3309863)) (node (lf 122606352326807) (lf 69823216705567) (lf 1892579) (lf 3490145))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 100617059377319) (lf 119311039013061) (lf 140203907735727)) (node (node (lf 1234000593027235859) (lf 16912810024) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040452263) (lf 123709085573321) (lf 69826438225983)) (node (node (lf 720660063086346376) (lf 15772418144) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653868811560468630) (lf 139103322218715) (lf 3506487)) (node (lf 35736342749213) (lf 140200551833775) (lf 1612349146718330918) (lf 3375473))) (node (node (node (lf 84122371432583) (lf 123155906297886) (lf 84122371432583) (lf 84122371432583)) (lf 57727112241161) (lf 1794243) (lf 111225898279995991730552880)) (node (node (lf 86321931657363) (lf 12214362166) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 14698569875) (lf 3162371)) (node (node (lf 120409073901723) (lf 2064619) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029082) (lf 8523604059) (lf 3211591)) (node (lf 88521357631641) (lf 106115691421873) (lf 62129453998121) (lf 3506559)))) (node (node (node (node (lf 873787397950718084) (lf 139647641436176) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624741008) (lf 13490495621) (lf 136905372803241)) (node (node (lf 86321394720901) (lf 13423108168) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 6376005711) (lf 1728691)) (node (node (lf 87421443301523) (lf 16913006656) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 5973286937) (lf 3473689)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 123710025212065) (lf 3408215))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (lf 11342749829) (lf 1646665) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 12080971816) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 53331750412361) (lf 16980598971)) (node (node (lf 84628054252200188107210772) (lf 17046683715) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638307581975) (lf 14832853147) (lf 3457321)) (node (lf 122606218076303) (lf 106115691405471) (lf 15906709701) (lf 3408231))) (node (node (node (lf 13355901063) (lf 15771861020) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 7969930299079227113608) (lf 131407143362735)) (node (node (lf 10403111059) (lf 1474627) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 123709085573265) (lf 14093889002892771967038)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953443865) (lf 139103322218653) (lf 3326271)) (node (lf 53328528793625) (lf 9371810785588751548590) (lf 131407277777063) (lf 3506545))) (node (node (node (lf 110511187370119) (lf 131951999451166) (lf 110511187370119) (lf 110511187370119)) (lf 89462576903014139050622984) (lf 6241787981) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783057) (lf 6241689621) (lf 3252619)) (node (node (lf 1286173) (lf 16913399920) (lf 1286173) (lf 1286173)) (lf 1423171021246398492) (lf 140202833862875) (lf 3424585)) (node (lf 88521357598865) (lf 869299194305052832) (lf 16712016103) (lf 86871082516496)))) (node (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (lf 319523) (lf 6912811079) (lf 909419)) (node (node (lf 112711552966797) (lf 15436374118) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 100949364644900102929432590) (lf 16712130743)) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (lf 12282388627) (lf 136904298930377) (lf 3375389)) (node (lf 8117414157133615890572) (lf 1564735) (lf 123709890961569) (lf 3539287))) (node (node (node (lf 1543577607) (lf 86871887822876) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 44535120437257) (lf 69826572574823)) (node (node (lf 6493974569610265067656) (lf 13087604776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 62127843418185) (lf 139105000063196)) (node (node (lf 88520954929301) (lf 13422649416) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835849238) (lf 9224371956933029675162) (lf 3244331)) (node (lf 8191075032088930599054) (lf 140200686117047) (lf 129757943185572) (lf 3539303))) (node (node (node (lf 22541666164743) (lf 139648446742556) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 12175328519692063703106) (lf 9372026984762365821102)) (node (node (lf 7748434236364146507923) (lf 15436513382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 132506252353741) (lf 1148555360443547838)) (node (node (lf 50029859676187) (lf 16644882534) (lf 50029859676187) (lf 50029859676187)) (lf 12685107379) (lf 1826911) (lf 3440961)) (node (lf 53328528777241) (lf 35738356228129) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678582280) (lf 14027432133) (lf 1085498367919390896)) (node (node (lf 810733704834072708) (lf 16644489270) (lf 810733704834072708) (lf 810733704834072708)) (lf 97318390276241) (lf 6375923735) (lf 3449251)) (node (node (lf 51131384602653) (lf 17047715966) (lf 51131384602653) (lf 51131384602653)) (lf 103916399665309) (lf 140202833862815) (lf 3162443)) (node (lf 123705863954577) (lf 565315) (lf 132506789404873) (lf 12080775184))))) (node (node (node (node (node (lf 1335429) (lf 109960827043856) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 1859779) (lf 16712081641)) (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915957384) (lf 13758931085) (lf 2023635)) (node (node (lf 30238247673863) (lf 109964048269376) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 188022797156374) (lf 3326217)) (node (lf 121506572230797) (lf 139101174472885) (lf 1843297) (lf 3359055))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 127007486189767) (lf 1941613)) (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 16040714439) (lf 136905708339416)) (node (node (lf 819738705199775878) (lf 1925315) (lf 819738705199775878) (lf 819738705199775878)) (lf 103366241173652) (lf 123159866572952) (lf 3195173)) (node (lf 105014166282395) (lf 69823350956087) (lf 1013431976714698912) (lf 3408225))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 99135754527527676485861384) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 15771959336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 62127843385361) (lf 2089087)) (node (node (lf 88520954912905) (lf 139651399532616) (lf 88520954912905) (lf 88520954912905)) (lf 1107989974220161174) (lf 6510321693) (lf 3408183)) (node (lf 1318945) (lf 140200551866551) (lf 61029942616135) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 105563719991326) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 1695939) (lf 111225898279995991999184976)) (node (node (lf 1677893637) (lf 2064564) (lf 1677893637) (lf 1677893637)) (lf 35737416572945) (lf 132506252353681) (lf 70927023743041)) (node (node (lf 120407060603027) (lf 2031723) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 8523620447) (lf 3178821)) (node (lf 53328528744465) (lf 96718788228421268288176160) (lf 62129454243913) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 131951059927056) (lf 1597575) (lf 1597575)) (lf 123705863905425) (lf 11953832472922519257092) (lf 16712016041)) (node (node (lf 15944059559941) (lf 1335363) (lf 15944059559941) (lf 15944059559941)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 3691241495) (lf 15772155968) (lf 3691241495) (lf 3691241495)) (lf 7084346957107568115856) (lf 729113) (lf 3375385)) (node (lf 121508719730837) (lf 103915996946589) (lf 106390194929471083827036192) (lf 3473749))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 11611218085) (lf 927851487757353094) (lf 16175177901)) (node (node (lf 96217938911367) (lf 2064547) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 16040714383) (lf 16712007896)) (node (node (lf 18143619751945) (lf 2031811) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 1558297154291458074) (lf 3326247)) (node (lf 105014032031895) (lf 69823216672799) (lf 15906709731) (lf 3514795))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 96218610196615) (lf 128107668906181) (lf 132507191861423)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 132505178595529) (lf 1720445434923434078)) (node (node (lf 7969714099905612644488) (lf 131956428636256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 139103053766813) (lf 3522871)) (node (lf 53328528793629) (lf 140200551833759) (lf 1612345848116068390) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 126454441230366) (lf 92918464454791) (lf 92918464454791)) (lf 57728185999397) (lf 1925339) (lf 111225898279994892218925104)) (node (node (lf 99516071190675) (lf 13087719478) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 119860928987282) (lf 3187075)) (node (node (lf 981886983952629915) (lf 17046683755) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 8523604047) (lf 3342663)) (node (lf 88521357631633) (lf 869299194305052832) (lf 1621357445551800392) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 8265006124671490523280) (lf 918844288368394372) (lf 132506789159081)) (node (node (lf 95118293082253) (lf 15033172003) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 7449747535) (lf 1126035161941164210)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 6510288969) (lf 3490073)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 123710025179345) (lf 3424599))) (node (node (node (lf 13221798021) (lf 16644243480) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 44535120453701) (lf 16980484269)) (node (node (lf 927837191354310790) (lf 100066832859176) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992653) (lf 62127843434569) (lf 17114816731)) (node (node (lf 84628054252196339615170568) (lf 17047249022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1396149973103861798) (lf 14967070875) (lf 3506473)) (node (lf 122606218043535) (lf 140200686117051) (lf 15906709669) (lf 3424615))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 8560226109437932765320) (lf 140203773255855)) (node (node (lf 14161207443) (lf 1597620) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 123709085556937) (lf 1720444884026638398)) (node (node (lf 972865490711117960) (lf 15435915366) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228358203) (lf 139103053652125) (lf 3350935)) (node (lf 35736342749201) (lf 9371810785588751483038) (lf 128108608413863) (lf 3539313))) (node (node (node (lf 110512261111943) (lf 16644292638) (lf 110512261111943) (lf 110512261111943)) (lf 89464347826477860678582308) (lf 7315529805) (lf 1085498367919587536)) (node (node (lf 99516071190661) (lf 12214689846) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 1531274456746983444) (lf 3293443)) (node (node (lf 33537319477275) (lf 139654083887216) (lf 33537319477275) (lf 33537319477275)) (lf 106115557187765) (lf 123710025195679) (lf 3457353)) (node (lf 106113677910169) (lf 106115624206496) (lf 15638257865) (lf 9663963152)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 1351843) (lf 4899528711) (lf 1941739)) (node (node (lf 774704907479523460) (lf 1925155) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 14027448519) (lf 17114783975)) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (lf 6863008549520194945170) (lf 123709622395033) (lf 3522845)) (node (lf 1302559) (lf 35738356244535) (lf 123709890896033) (lf 3391835))) (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 99135754527527676485877828) (lf 69826572574799)) (node (node (lf 7674566190327676371080) (lf 109962437656616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 44535388905489) (lf 139105000063164)) (node (node (lf 84122774184073) (lf 15772221512) (lf 84122774184073) (lf 84122774184073)) (lf 1396149973036613654) (lf 1810525) (lf 3260715)) (node (lf 8191210140627843104918) (lf 106115691307167) (lf 127558517031076) (lf 3178857))) (node (node (node (lf 22541666164741) (lf 10603487262) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298439) (lf 1695949) (lf 1974385)) (node (node (lf 1220629) (lf 1474667) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 123709085556881) (lf 1148555359906676926)) (node (node (lf 10404369013426501156891) (lf 16913317990) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685107355) (lf 6510338139) (lf 3473729)) (node (lf 35736342732817) (lf 70922862583865) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 11275624488) (lf 110511187370117) (lf 110511187370117)) (lf 89464347826477860678565896) (lf 14832771277) (lf 1085498367650955440)) (node (node (lf 1237015) (lf 16912924726) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 188022797303878) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 140202699612319) (lf 3244363)) (node (lf 123708011454623) (lf 581699) (lf 132506789404841) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fe0e683a507c9 0x260620e851109fd 0x260e210856509fd 0x261603680790029) (w 0xd0e1a186890695 0xd2e38987db0f51 0xcb23d4c315068d 0xa6a4c3c0f90462)) (q (w 0x521dbc3b70782 0x14024c4c07500fe 0x4e438787050f26 0x263624380a09317) (w 0x1e4a4c7c385064d 0x264e3b889918fca 0x10742f584430a02 0x1bfc3dc85ce932b))) (q (q (w 0x14044cbc7990dff 0x266620e85eb0486 0x1c3c4cdc7e50e89 0x1a2434985da933b) (w 0x42c2878134933f 0x1b9c31e86d09343 0x26964c8870e9347 0x1fa436949a78a06)) (q (w 0x11c237ec7970dfa 0x1af24d4c57b0aee 0x3dc00a49ab8d62 0x1f943f149ad81de) (w 0x5840788192935f 0x45408c80149363 0x26d608785049367 0x1bf428149b78a1a)))) (q (q (q (w 0x26ee08785731373 0x26ac47449bd8a1a 0x18b447349ab91ce 0x1a0c35e49bf91c6) (w 0x5524e1c6ab1383 0xefc14d49c583f2 0x7dc0aa49c7876a 0x148c29089389393)) (q (w 0x254428f89429397 0x147441649cb9396 0x27364e588371056 0x1aba4e7c6b10d81) (w 0x236445a89d18c32 0x1f943c549d391ca 0x275627f84f70f26 0x254443b81ff1225))) (q (q (w 0x8440fb886c93af 0x276e1c389ce93b3 0x1f8c4eec7e50f49 0x27860fc887693bf) (w 0x1e624f1c3d10535 0xd0a4f2c7b90fa6 0x274447849e7879e 0xd1a4f4c8b711fa)) (q (w 0x1e324f5c6a1079e 0x183441b478d8fc2 0x18b42dd49ed9056 0x27c64ee879293df) (w 0x27c427f49f38b16 0x1eb63d787ac93eb 0x27e62c789f78ec2 0x27ac47549fb87ce))))) (q (q (q (q (w 0x142c27b49fd922e 0x280635886be93ff 0x1d62501c3a70da5 0x1c340894a058fca) (w 0x1c364cd87588227 0xc9a503c6130d5d 0xbec14d4a098d12 0x236429188e49417)) (q (w 0x283e0f681bc941b 0x1b0a508c745066d 0x1f32509c53f0c4e 0x285e3d98a158fca) (w 0x186450cc69d0d59 0x287631686c49437 0xa6a50fc70d07d1 0x8cc1924a21856a))) (q (q (w 0x1d043d187829447 0xa6a512c28f08ba 0x1a743554a278c9a 0x28ae18c83269453) (w 0xfc224cc49909fd 0xe1c3604a2d8612 0x7dc1e183f6945f 0xa3c37d87429463)) (q (w 0x28ce35083468e87 0xfc251ac2530685 0x28de1c3822d076e 0xa6a51cc3930d81) (w 0xe741f44a3b8d6a 0x28fe4fb83e8947b 0x52520c2a90535 0x1b12521c8ab125e)))) (q (q (q (w 0xc9a522c5570c62 0x9341a14a478726 0x292e1e3829a9493 0x1aa2526ca050fc5) (w 0x8444694a4f8d32 0x7b44364a5191b6 0x8841424a53840a 0x1f943d94a55843e)) (q (w 0x2966316867694af 0x25ca52dc6a10691 0x1d041474a5d8dce 0x297e34c86aa8e83) (w 0x169250aca150fc5 0x155451c4a618a6a 0x2996155829a94c7 0x1294298848308e1))) (q (q (w 0x14f2533c5a90b56 0x140a276c4ed02ce 0x1e94534c7050f26 0x55a536c58f14d7) (w 0x291a537c20301ea 0x45c00a4a47862a 0x24dc4808a71823a 0x29d638683e494e7)) (q (w 0x55253bc085029d 0xe9c19b4a79810a 0xe9c53a833694f7 0x29f628b88be94eb) (w 0x29fe39987db0eb9 0x6ec25285370b05 0x76440c45838386 0x1c043cd84fe9503)))))) (q (q (q (q (q (w 0xe9c2b383370e9a 0x2a0e3ed87968e03 0x2a1e27f8a858fd2 0x2a260ec83ab07d1) (w 0x1b62545c7db0ee9 0x1f6c3a44a8d8d62 0x2a3e19b87498fd2 0x19c3f84a918da6)) (q (w 0x2a563ec86f29527 0x16ec2df82b50c71 0xabc15a8288952f 0xe4414d4a998c72) (w 0x1cce3ed87329537 0xc9c54dc37f1535 0x454a877e953b 0x1eb42c74a9588ba))) (q (q (w 0x27764ee8744953f 0xca2550c7d90efd 0x159c27f4aa3862a 0x2a9e31a85ba954b) (w 0xa6a554c6350b79 0x16f21cac381072a 0x277c3694aab8466 0x6f41b283d4955b)) (q (w 0x1bec37c43d58386 0x1bee158829a8df3 0x1ea41948327078a 0xc6c34b4aaf862a) (w 0x2ace3d7879a9563 0x3c45154ab58e9a 0x2ade0788a469457 0x291a55cc31b0535)))) (q (q (q (w 0x1ea44104abb81f2 0x1acc34b4abd9046 0x2b0634d86a8957f 0x27dc1f245d78bae) (w 0x27d42c64ac38b1a 0x2b16062880093eb 0x1632563c4c30b21 0x1ae414d4ac993e2)) (q (w 0x2b3655a833a9597 0x1cdc567c7af0ef1 0x130c13e844515a3 0x1c62569c2e90bda) (w 0xe244e347198e06 0x2b560f883f907ee 0x211256bc4c90b1d 0x12cc2c84ad981ca))) (q (q (w 0x1bd4379800095b7 0x1bd63828a108de7 0x284616482c107e1 0x2b7616482c107e9) (w 0xd1a56fc163037d 0x2b86110825b1572 0x1a5a571c3150649 0xa6c570831b06ce)) (q (w 0x1ce2572c25b0442 0x1c0c3a747398e06 0x1d3e128829a8e07 0x1112573c35114f5) (w 0x1a4574c4c30bda 0x2bb611b8ae295d7 0xa3a577c4c3087d 0x1a4221473d8e7a))))) (q (q (q (q (w 0x1dfe3bf845c95e3 0xa6a579c3770535 0x1f421bec38f06fa 0x2bd63d587d18fa6) (w 0x14f257bc5910cde 0x2be635b857f02ca 0x215a57dc0e51099 0xcc1934afd81ca)) (q (w 0x2c06014808c95ff 0x2342581c2b1064d 0x2c1e4698b0586a2 0x1c543bbc7d30eed) (w 0xc7e06c831e9613 0xfa2585cb090275 0x2c2c5744b0d8eba 0x18dc2de4ae980d2))) (q (q (w 0x7a40ee88489617 0x2c463c68710961f 0x1bb637786ed0001 0x1cd2377cacd0a09) (w 0x2c5638a8b138fa6 0x42c4d089a50a09 0x2b2e3128aca962f 0x22da083c1070271)) (q (w 0x22e258cc8eb06aa 0x2c6658c835106a6 0x1c4a58dc10b0675 0x2c763ae87138fb6) (w 0x2aec00a4b1f826a 0xe9419e4b21956e 0x159c5648aa49647 0x2c9635886da9593)))) (q (q (q (w 0x2c9e28584191549 0x2192594c39d0679 0x28143c94b2b820a 0x98418a8a9c940b) (w 0xf3c3714a9d8442 0x1c143a2833a965b 0x2cbe07f85828e0b 0x1404598c9f10b1d)) (q (w 0x2cd62b388ce9667 0x2cde432834f10c1 0x1a5a59cc54710b5 0x1f943984b3b89de) (w 0x219a3a2c745167b 0xebc4de4b3f821e 0x2d0629186ae937b 0x2d0e04281f502a9))) (q (q (w 0x1bba5a2c5230d59 0x27c42c44b4781fe 0xcfc55a85049693 0x2d360fa80c49697) (w 0x70c0e0811502e1 0x2bce1c18af2969f 0x19a25a8c0d709dd 0x20825a9c6cf142a)) (q (w 0x14743534b558a1e 0xba42f6827c96af 0x2d6e29086ac96b3 0x2d7607281db162d) (w 0x2d7258fcb1f07d5 0xeac3694b5d8a1e 0x46c1a34b5f8ae6 0x2d8e0878b4a96c3))))))) (q (q (q (q (q (q (w 0xcc00a4b65875e 0x2bcc5718327019e 0x100c110825b062a 0x2c5409d4b6780ae) (w 0x2da603485ed04fa 0x9f258bc50f162d 0x2db62f68b6b80d2 0x1aba5b7c38711fd)) (q (w 0x2dce28e8b718c1a 0x218a5bac51d0d55 0x3fc08283430776 0xc041ae829a96ef) (w 0xfdc1f9834505ea 0x2dee31e85ca96f3 0x84c5bc83bd11d2 0x1eec22284c70ffa))) (q (q (w 0x1e6c3f287af0ee2 0x238c5bb85050f26 0x1aa4284841d0c0e 0x23642f580690d56) (w 0x220c47088d311ba 0x2bb414d4b778d3a 0x1a5a5bfcaf316fb 0x11bc311892716a2)) (q (w 0x3409149278c4a 0x249c5bf8b518022 0x1a741dd83b30772 0x71c0634b7f862a) (w 0x33c07d8133004e 0xdf415582b701be 0x4a411b8ae31546 0x2dec48b4b8181fe)))) (q (q (q (w 0xa6a5c2c3c71707 0xf345c14b819702 0x131c4008b851702 0x111425986071222) (w 0x1ebc38787710f76 0x14143c9879b0fca 0x1aa43558509083a 0x243c44580ff0d3a)) (q (w 0x15cc2804b81920e 0x2e02280c515083a 0x242c48385eb00d2 0xc541a4834516fe) (w 0x2dcc094869d16ee 0xfcc17a8af29707 0x3944234b8587ee 0x71c1058133170f))) (q (q (w 0x2e2e2db83249713 0x1a0c3448b8d8d7e 0x3ea5c7c6af0d56 0x18dc1db4b91819e) (w 0xe1c35f83f31727 0x2cac5c44b958d62 0x2dec4804b2b83fe 0x2cac3038b9511f6)) (q (w 0x1f943d7870f0f76 0x23e444387930f36 0x2cae478841d0a2a 0x1afc34782a90649) (w 0xfe44e38b89855e 0x21940ff8b9787e6 0xe1c5958505020a 0x23e444386a911fe))))) (q (q (q (q (w 0x2cae478841d0a2a 0x14045ccc9a50265 0x271c43281050392 0x211c5c7859d07e6) (w 0xc942aa80df056a 0xe1c35f86c1064e 0x240428a88f9110e 0xfcc11b89c69737)) (q (w 0x2e6c47f4b9d864a 0x1a0c34486991737 0x23c42f580691656 0x2e0c4688b1911ea) (w 0x2e0e1a9826716e6 0x2b8a5cfc38712f1 0x31257fc31515fe 0x18f43674ba18156))) (q (q (w 0x3ec10583f29747 0xc9c57f80cf174b 0x2df25d3c3150686 0x2e7c5d383b30772) (w 0x244c45589690252 0x204427180c096fb 0x1a403180a51286 0x1c8409981a300b6)) (q (w 0x1e5c3f287db0e1e 0x57451247218f26 0x2854336415b82b6 0x23f45be88e482bb) (w 0x1fa25c1c3531706 0x2a1436b4ba78fb6 0x1c842814ba98a06 0x7445d5c50f0e43)))) (q (q (q (w 0x15cc0608bad9022 0x138c5d64baf81be 0x48c024804f175e 0xaa409480df019e) (w 0x21dc2b98ae30566 0xe741de897b0776 0xa6c579834901fe 0xecc45589690772)) (q (w 0x244c18a86a3068a 0x15cc0e48720975f 0x82c05e8bac8e43 0x13c28a872110b2) (w 0x2ebc09189430092 0xacc19380df019e 0x25ec2b98ae30552 0xef443b8af30536))) (q (q (w 0xe741dd83b30772 0x1a8c1a4834501fe 0x244c47288fd062a 0x1c8609489691156) (w 0x1aa25d6cb7f0689 0xc425d7c69b0bf6 0x2ec616183d70526 0x2ece148829307ad)) (q (w 0x1a6c2fa85ad0bbd 0x234c5518b18976b 0xca418c8124976f 0xc09141259546) (w 0x194c14d4bb9800a 0x16744e788fe9777 0x2eb65d68348977b 0x2ed43904bbf862a)))))) (q (q (q (q (q (w 0xcb2390c3531706 0xfe25c1c3f90552 0xaa406f8bab038e 0x15cc57183270566) (w 0x21dc4bd829b020a 0xeec1de83b315e6 0x25a4110839d0592 0xc9a5e0c8e5062a)) (q (w 0x2f0e0948123019e 0x2f0c5e2c1ff07e5 0x244c5cf8053062a 0x1e4a5e1c315068e) (w 0x2e941934bc7967a 0x2c001825915e6 0x244a5d2c3150442 0x2f261328b9f1422))) (q (q (w 0x2f045e186a3174a 0x99c4b4891311ca 0x2e9639082210252 0x2f060348063100d) (w 0x140c07285731079 0x1c543cc813312fa 0x2f0413c87350fa6 0x1b840678125044e)) (q (w 0x84c2cc80ff0246 0xe1c1c281c703fe 0xb2450883f7068e 0x8f409482cd0582) (w 0x142435485e5062a 0x49634e86ab0a3a 0x2f0e1c3896d15e5 0x99c5e5c5f504c9)))) (q (q (q (w 0x1a740928bcd8d52 0x11bc59d41258442 0x8dc2d8829b0c4a 0x1a74354831515c6) (w 0x11bc3118b3a8b63 0xecc2d88af30c4a 0x3c02982590f52 0x88418a81250016)) (q (w 0x1ebc3dd41258d3a 0x18f43cd85d10b63 0x218c47481050a02 0x140620e83bb077a) (w 0xc6c14d838b11cd 0x181c4718501068e 0x1aac2f2851d11b2 0x1a74110823d0d52))) (q (q (w 0x97c46e805311c2 0x2f3e2fa86a89677 0xe261bc83890535 0x15742b986dd11d1) (w 0x2f361108bcc97a3 0x2f325e9c57d0db9 0x2cee0928b3b0d3a 0x15cc2818ad91731)) (q (w 0x18c35588e90a12 0x218c3fe8b25020a 0x82c0ff82130736 0xb0416483f7038e) (w 0x2cec1488297059a 0x17021cdc1250d3a 0xabc46c89950812 0x18c284851d0552))))) (q (q (q (q (w 0x2f44355829b020a 0x1a4c18d88630ffa 0xd1c0ff82130d1e 0x238434e83f107e6) (w 0x181c471499591ba 0x147446c85011677 0x1a7435486ab0bca 0x23741328053132a)) (q (w 0x2844110823d04ce 0x1a74092839b179e 0x26564fe88668a03 0x174407f81050c7a) (w 0x242c488841d0a0a 0x1e643d985f50c0e 0x1cd439887d30fca 0x1474483806904f2))) (q (q (w 0x1aa435585e50a12 0xc5457182270d3a 0x1404469823d06a6 0x141239ac721174a) (w 0x107407f8279178e 0x241c3d4890b00d2 0x179428e82c904b6 0xe4435486ab0536)) (q (w 0x1a74110823d06fe 0x1ab24fec50f121e 0x27f448a4b998c1a 0x24524fec50111a6) (w 0x88412d8bcd9536 0x27942824bd1921e 0x107407f8bd58ba2 0x147416489070f52)))) (q (q (q (w 0xdfc1c886ab0536 0x243c34e8221047a 0x242c31e891517af 0x234c4fe826f17a2) (w 0x1de2137c50f0a02 0x181c35445b18b62 0x26524fec69d0ef3 0x14124cac0ff020a)) (q (w 0x242c20e8bd9932e 0x1a7435485e50a1e 0x14744ca85f5120e 0x244413786a90d56) (w 0x1a7411e835313fa 0x1cd428088d3062a 0x2842137c721174a 0x2344110826316de))) (q (q (w 0x1cd61a982671632 0x1cd45d2c69b179d 0x1c84137835311fa 0xd4c5b788d084df) (w 0x1a741cd8bac8e43 0x10ca1cdc3150252 0xb3412d86e1094a 0xef43d4834500a6)) (q (w 0x22ac4bd829b0d42 0xe0c1bb839b12d2 0xe6e3908403062a 0xc7402a8bd30245) (w 0x14041a283430d1e 0x2394474869d077a 0x9bc09487210736 0xc7402a80148737)))))))) (q (q (q (q (q (q (q (w 0x7fc1a283431772 0x1a741de83f30a02 0x4a4472888311d2 0xc761cd826f0806) (w 0x494390c69d177d 0x2d9c13241258252 0xfc41a280530582 0x25ec35083bd0f52)) (q (w 0xc5409289691156 0xe6c1378267063a 0x11145848132863b 0x41426380df03a2) (w 0x219447d832d0ffe 0xf0c18182a90602 0x2ef41f983f9076e 0x142422488f100d2))) (q (q (w 0x1a6435486ab0bca 0x221c46888f91202 0xd4c1cd831d11fa 0x23d218ec26f0832) (w 0x1aac22485e51656 0x23c403485f50d52 0x234435486ab0892 0x2e6a1cdc35311fa)) (q (w 0x1834224c8f100d2 0x23d434486830d8e 0x147422447358d36 0x1a6c47a87350d5e) (w 0x1b1c1cd86830d12 0xe6e1a988fd11a2 0x1a6c28e844911e9 0x1aa435786830d12)))) (q (q (q (w 0x15402b83488893 0x33c0198a428e6b 0x2c2618a832715c6 0x2c22595c4a70cb9) (w 0xd141a483b915e6 0xc5439a88ab12d2 0x2eaa5b3c39b024a 0x15cc0e482b30552)) (q (w 0xecc43b829b020a 0x37c3d4839d0776 0x2b8c5088b0910b2 0x25e41c38b21064e) (w 0xc54201873516ce 0xe6c09288ab12d2 0x2f22590c26f063a 0x22ac1338b7d00ae))) (q (q (w 0x2df635f897896cf 0x2c84351812516cd 0x496137831d0736 0x1a745ba850116ed) (w 0x2394137831d0736 0x1a745e74501824a 0x9bc18e839b1643 0x496280812511ca)) (q (w 0x176a18ec9930885 0x129c2fa839b8b5a 0x1cd42018435085e 0x244c34e88d3062a) (w 0x1ab2280c2671632 0x241a5b3c51d0c02 0x244c34e8b670a02 0x175c280c2671632))))) (q (q (q (q (w 0x2dde13781251226 0x10c6201851d0861 0x19a43e7c7db0f9d 0x10c43554b9b8f6e) (w 0x1a7418a873516ee 0x49448988d31632 0x19b2092c26704de 0x14d40b8426f8f9a)) (q (w 0x2dde5cd85cc8863 0x20945cdc5210d55 0xe4c48a4bad824a 0xca25dcc0f5064e) (w 0x2ef607b81570052 0x141a4d9c1f91366 0x1fa436b4bbf8f32 0x173436bc7b70fb6))) (q (q (w 0x15cc30389110c7a 0x26cc4338bc9875e 0x1794290888b120a 0x2f262f28bc897b7) (w 0x131c5eec6071221 0x241c2f28771088a 0x6f41b2843097bf 0x13fc2ae85a50386)) (q (w 0x10745ef87e50f26 0x11c48388010a1a 0x26b4077807500da 0x7e44e2815100b6) (w 0x2ee45ed8bc910ce 0x245c475824311a6 0x2eb434486990d3a 0x1484485888b120a)))) (q (q (q (w 0x26b2218c125104a 0x10c43574bad808e 0x10c609288250a42 0x2e745dcc3871071) (w 0x43c5e4c81903fe 0x20cc40e863d17aa 0x2f7e41182431076 0x271c5f0c2f707ed)) (q (w 0x7fc5ce838315e6 0x2f8c5b2881897c7 0x90c4108bdf106a 0x1a6434e883b1046) (w 0x20cc40e85090d12 0x161c4e6841d0bd6 0x2d9635786a90a42 0xfdc1fc83b90711))) (q (q (w 0xd141608a6497bf 0x1a3c35c83f707e6 0x20ec37086db0b32 0x20cc40e863b0c7a) (w 0x1fc41098b788d73 0x1f943b88445098e 0xd0c07f85050f26 0x2dea532c833103a)) (q (w 0x13fc3cd87af0f76 0x206441d857316f3 0x29925f1c3bb077a 0x2af2532c23d04d6) (w 0x1ae45328bd501fe 0xcbc303883517c6 0x10742848b650bca 0x1ae63558587139a)))))) (q (q (q (q (q (w 0x20640ff8bb907e5 0x14242f28bd9021e 0x90c2c389cd083a 0xabc35f883894cb) (w 0xe0c5ce83f90d1e 0x43c40c81ff138e 0x2084532839d1696 0x107435c88230486)) (q (w 0x161c3558509139a 0x1ae6419881d16ca 0x7fc4e383831739 0x2af62f285ce94cb) (w 0x2efe0878573177d 0x2af43dc87d31792 0x90c41d8833103a 0x18344154abd9046))) (q (q (w 0x1a744108abd083a 0x2d9435c86890d32 0x2af630689448d73 0x2f260dd857702e1) (w 0x16aa5ecc3871579 0x2d3a5f1c55109ae 0x271c1fb82c51352 0x23625a7c29b0422)) (q (w 0x2f665ec8be58c1a 0x2f645f28b8f1579 0x184c4ba4bd98a42 0xe1c5c74be5928a) (w 0x2f962908be517cf 0x2f9446c861311c5 0x2d9420e8bd897cb 0x23c25f4c1250d72)))) (q (q (q (w 0x2e9c3db4beb8c1a 0x14845f388d0974f 0x49435c869d11fe 0x143427f4bed8862) (w 0x1ee43e9879917b2 0x2f662f2863d0ba2 0x27240a88bad0385 0x2efc43c89b314ca)) (q (w 0x239c457896d1266 0x2efc43149c98422 0x220c46b88e1169e 0x1afc1c3838b06f6) (w 0x272423f85550a9a 0x189c5ec855d0b4a 0x84429084b30cd6 0x1ee43e986890d06))) (q (q (w 0x17443d987e50f9a 0x218a4e4c5e50c7a 0x2f9c46b88e11352 0x1ee43e98521177e) (w 0x15442f2863d0ba2 0x120c19185c094cb 0x2e744d481510912 0x24cc5df88791366)) (q (w 0x299447388af12da 0x1f4c4e485a90b56 0x179431e85d10f72 0x1a2434282110a42) (w 0x23a45f3897c9353 0xfe418189c69393 0x2f9c59d4a6587e6 0x2d3e3e987b89677))))) (q (q (q (q (w 0x2cec5cec60712e9 0x1a6429089c91352 0x179437f8bbe9353 0x134c2d446ff8486) (w 0x2fb412189a89393 0x49435c8b6517d2 0x2cf43d949a98862 0xc21984549677)) (q (w 0x3f422f84610826 0x14c4067818f0ab6 0x16a42d5815502ae 0x1aaa0c7c4e3010a) (w 0x49435c85211352 0x2f9c46e44138862 0x104c417852112be 0xd12209c1250862))) (q (q (w 0x10c61de86db0baa 0x10ce4be857310f1 0x140c11e80ff0691 0x1f6c398879704f2) (w 0x11863f187e90fca 0xd2402580270115 0x1aaa2adc15502a2 0x1e5e29086b98d36)) (q (w 0x1f8e0aa802702a1 0xcb24d4c7970825 0x3bc4c24b3d81ea 0x2d96107815502a2) (w 0xfda3bac7cf0ee9 0x2bcc4e387cf8582 0xc044e34bad8706 0xb525ecc3f307f2)))) (q (q (q (w 0x271c17a82d58156 0x2f641c18af3175a 0x2bcc18083f8975b 0x84c5c283c1076e) (w 0x2fb6347832697d3 0xecc1dc83030535 0xd125f7c3f307f2 0x2e942094bf184b6)) (q (w 0x1b042aa80fa8827 0xa6a5f9c0030016 0x58c1b64bf58766 0x2fe6542850297ef) (w 0x2fee35083bd0689 0x2ff601380290659 0x1ea25ffc63b0bb1 0x20da600c6a3019e))) (q (q (w 0xfca601c413024a 0x982602cb9f0422 0xc9c0a683150096 0xfe41578b7c980f) (w 0x2bcc34783170536 0xcfa5bec21112d2 0x140c3cd87af0e9a 0x21dc4bd810f0ae6)) (q (w 0xfe415489c7076e 0x2df41928969073a 0x14244b48af311fa 0xfe23cdc21102aa) (w 0xecc14d8c098552 0x26b4025879b15c6 0x8f41088267180e 0xb244b48af3125e))))))) (q (q (q (q (q (q (w 0xd0402982608f37 0x18b435f43418592 0x187c35f896c980f 0xfe4154829b0c4a) (w 0x1e6a605cbc315c6 0x1e6e1338c050682 0xa6c5798c0915c5 0x8441dc83b312d2)) (q (w 0x5045cf83269813 0x1e6c18a8c090686 0x11c405480be8f37 0x15342cd80a30626) (w 0x2902604c6350c5a 0xefc5be4a418586 0x303e02685de981b 0xd9c3608c090d7d))) (q (q (w 0xc941618b891482 0x8444bc838707f2 0x26b40a580f701ea 0x30341ec4c09925e) (w 0xc5c19083f90586 0xc8610882671812 0xfe41548b7d0649 0xc841db83c10706)) (q (w 0xc5c52043218422 0x2df61fc8327065a 0x25a41088321173e 0x302a190c79b180a) (w 0x2fa3cdc3b90766 0x13c316831309aa 0x4fc4d684710146 0x15442a682c3055e)))) (q (q (q (w 0x1afc1fc83f316fa 0x8441c38a630d82 0x18b45b28312827f 0xa6c1b3813f0d7e) (w 0xfe407b82c31712 0x25e41c383f316fa 0xc841088267125e 0x4fe1ed841312d2)) (q (w 0x177a190c6930649 0x131c22344138d3e 0x30263498328980b 0x16aa606c2c707ed) (w 0x138433f4c118902 0x1be40004c138c12 0x604048815a8df3 0x2bca048c1cb02fe))) (q (q (w 0x1f3c1a2415b85ee 0x1e6c1f9417f8772 0xd220e5c979070e 0x28a44b4479b84be) (w 0xddc1c183b90536 0x55a3e7c3f907ee 0x47408b89ad130a 0x8443e7498596ca)) (q (w 0xee457947cf85ae 0x72a60ac3f907ee 0x4fc10887cf0a42 0x25dc17588148f9f) (w 0x306620e8b4a982f 0x306e48089470a1a 0x307647d810f10e9 0x197c5f2841d0dfd))))) (q (q (q (q (w 0x1b5c20e85d08dff 0x1bfc4ba863d157a 0x25f443c843312be 0x1aac1db89c70d36) (w 0x23fc4bc896d0d5e 0xfdc1c38383073a 0x9cc16b821107f2 0x10ce3e7813f04d2)) (q (w 0x70a36bcb9f07f1 0x29c06246ff8156 0x10cc29086d68f9f 0x4fe09f82d70422) (w 0x292a219c35b07ad 0x8e419446d7879a 0x2f9616683449497 0x1a8435883cd0db6))) (q (q (w 0x30865258a70983f 0x308e18a892f027a 0xc543d482c90691 0x13402384b0984b) (w 0x11c406e864f002a 0x15342cf859502de 0x11e31686bd0aa2 0xf9c06eca4d0da9)) (q (w 0x11a526c6e70c7a 0x7e40a983290052 0x19f2014c29b040a 0xb4431686bd0b3e) (w 0x26b412c83430586 0x15cc52689730052 0x1a0c34386a312ba 0x25ec1d58c23184a)))) (q (q (q (w 0xe441bf829b183e 0xc54497896906de 0x4fc489834f11fa 0x7e443b81c712f2) (w 0x1ea434186be8053 0xa6a023cbb30c66 0x81634186b5184a 0x11e023862d0d7e)) (q (w 0x167c2ca84b108e1 0xd9c36085510a9a 0x97c02883d70cb2 0x1ea41a48c250e6a) (w 0x285436a459f862a 0x17a431e85730cd2 0x1a8c35f895d0c4e 0x25cc373859f0d06))) (q (q (w 0x244c36383ab008e 0x167e43b892f12d2 0x1ea435f83c71441 0x25ec35086b1183e) (w 0xc9409e89ad0b3e 0x25a40fc8029064e 0xd3c47e8315125e 0xa64bc813f1226)) (q (w 0x12e42d5853f0121 0x1dc422284b3097e 0x13fc3c987e50e3a 0xaf41e588770ae6) (w 0xdbc1c8837f0536 0x22a4496896912ce 0x19b43ba84448123 0xf1e263863d057b)))))) (q (q (q (q (q (w 0x1afc31689730dce 0x10742f5850d0122 0x1a84351897b12ba 0x250c2ad83430d06) (w 0x204442c89890096 0x3d407789ad00b6 0x5440aa8b6501be 0x25e40148bbd14e2)) (q (w 0x23f418a892f04ce 0xa609f8913069e 0xb9c408820f1309 0x24bc1a788fd0052) (w 0x1ea2014c13f1226 0x309421940918d46 0x2c0c19444338f52 0x23ac1348bda8973))) (q (q (w 0x12fe4d489171216 0x1b543f68ab30a0d 0x23c4373863d083a 0x156e303860d11f6) (w 0x167e1b78b8f11fd 0x2cdc2b983ab0ab5 0x23bc48088f51366 0x99c07f84bf069e)) (q (w 0x1a6434486af027e 0xa4355869d0d36 0x20041758bdc897f 0x4fc48289a916ca) (w 0x156e25f80290d5e 0x15cc1d58a4d11f5 0x7e41b78b370c0e 0x19660a88327038e)))) (q (q (q (w 0x167e355869d0b3d 0x1c762b983ab1499 0x107428684c70579 0x271402d898911e2) (w 0x18f42cf871d166e 0x77c30388fb0dce 0x196407a80ef108e 0x23d45b287ff05ce)) (q (w 0x156c1a788ef1202 0x1a6434d869d097e 0x1abc35585e50d12 0xd0a014c2670052) (w 0x203a15ec23d073a 0x23f225fc2e905ce 0x1d8a2adc913069e 0xe741a2459f8eca))) (q (q (w 0xd0c16581c28cb3 0xb041a147638796 0xa429089128f27 0x8dc192480f827e) (w 0xf1454d829b130b 0x262618a87a9184a 0xad44d9c6d70f51 0xc9c1928a010282)) (q (w 0x1a8418a8c1f1536 0xc540a08c20942b 0x166c33e4a21925e 0xb04538c62d0d7a) (w 0xb445384b03859a 0x29c658183430586 0x16c2b989e10299 0x1cc43cc827909fe))))) (q (q (q (q (w 0x1ecc3dc87e50fa6 0x73438e42798ba2 0xd0c3dcc3cb10ee 0xba431e8279047a) (w 0x9e4538897284f3 0x1a8c4ae841d0bd6 0xdbc54d8c250d06 0xca41938859044e)) (q (w 0x288418a8509148e 0x25e44b48a1512f6 0x14840948587139a 0x169c35d867c84f3) (w 0x164216849f094a 0xd0c16782c305a2 0x2a6c61282590d46 0x27863418c068fa7))) (q (q (w 0x11e3e980471312 0x1a8c1a187b912b9 0xdbc54d8c2504b2 0x1fa44d1425992d2) (w 0x18f42e887b70fb6 0x8f412f895d083a 0xc543d48349073a 0x1f943d985ca8f6f)) (q (w 0x107431e86690f9a 0x1a8c35f895d0c4e 0x96437387b70d06 0x11c4b982e90bda) (w 0x3d40a589ad10b2 0x25ec51082790292 0x25a428f8979142a 0x4a42c389cd125e)))) (q (q (q (w 0x2fe45af40478a42 0x2abc21942598ae6 0x9e618a8327184a 0x203a3d9c6a11365) (w 0xa4290855b008e 0xcc5c84029827e 0x305419383250416 0x20d2023c315070e)) (q (w 0x1ea209fc7f105d6 0x12c23dbc3bd0d42 0x14045da44b1815a 0x1ee651489128a03) (w 0x2f44485863d17ad 0x14045c0890a8fa7 0xc543e98501868a 0x10745ea47d38d3a))) (q (q (w 0x1f4c48a47db8c7a 0x9cc13889fd1222 0x142401488251806 0x1f4e48987b90a3a) (w 0x203e18a8c1f1535 0x165c2cc82eb1589 0xb2c4fe86e11222 0xb5c1338265059a)) (q (w 0x2b2c36d42cb8d3a 0xb2c12d85d5125f 0x99c5db84b91602 0xa441283151806) (w 0x244c34e86a90a3a 0xb2c2ea86e09313 0x5409180270afa 0x14c1a08989019e))))))))) (q (q (q (q (q (q (q (q (w 0x24140148c0304ce 0x244c34e86a90f72 0x300c13982710a02 0x1a740148825062a) (w 0x9c648987b90a3a 0x242c02980551769 0x244406787db002a 0x1f4c4fe8aff064e)) (q (w 0x14744838271122e 0x241448987b90a12 0xa4601826904e6 0x25d2138c0ff062a) (w 0x181c165c81305d6 0x2dfc35483f70426 0xb5c1c38b9f0d3a 0xd0613880291806))) (q (q (w 0x25e2280c2d707e1 0x11e16b8969008e 0xd040238b7f07e1 0x9c40148c0305ae) (w 0x1a746128bcc808f 0x34c34b4271921e 0x242c12f85ad002a 0xf5c08283670fb6)) (q (w 0xd06363890510ce 0x1f4e1e282370535 0x241c4fe89110682 0xc943dc85090a3a) (w 0x1b1c13c827115fe 0x2094601826904e6 0xd243d4890f0052 0x244c34e8c25062a)))) (q (q (q (w 0x243c5e64271808e 0x9c448b87b3130a 0x243c489869d184a 0x72a138c047062a) (w 0x37c2b98bab038e 0x41419282b3064e 0x21dc1ce82d7062a 0xee41d9829b0776)) (q (w 0x2e7c41b89690a02 0x201a0e5c7b712f6 0x2f2a159c94105d6 0xfe410580fb0016) (w 0x30945e18aff064e 0x72c390869d0d52 0x99c18a804704e2 0x11e0148c0305ae))) (q (q (w 0x23f20e5cb191049 0xfda138c83706a6 0x27321a0c1ff138e 0x181c35785091832) (w 0x4fc0878baf105e 0xe740ff82131032 0x208c5dc83f107f2 0x23ea280c2d70b0e)) (q (w 0x1ffc17587218c0e 0x1aa45b783f90426 0x2f9c47f47b985ae 0x1ee434c84490d4a) (w 0x72c138850106a6 0x99c6018269008e 0x1de441a40478052 0x208c41b869d05d2))))) (q (q (q (q (w 0x11c1aa8029069e 0x14062fa882e8893 0x1ee6005800301f5 0x48c4c4c0530689) (w 0x26ce3bc8836935b 0x20ec0e6871d0a01 0x20cc1c9880f102e 0x20e41b7869d0d52)) (q (w 0x112440c89b3106a 0x20dc1a788230d3a 0x26ce014804706aa 0x3fc3ed825b105d) (w 0xf2c612883b068a 0xc544198a9b101e 0x142435485e51072 0x20e250ac69d0d56))) (q (q (w 0x288641983cb1536 0x28841a2823d1429 0x273430388351366 0x1a7435486ab0b0e) (w 0x20dc1a78823062a 0x26ce02383550052 0x174450acba70da9 0x1404510c41d0c7a)) (q (w 0x17941d585730dce 0x140640c869d0d52 0x140441d85b71401 0x2b8c41a869d0d52) (w 0x1b5c06789ac8a03 0x20e24d6c3150f66 0x11845af45018a02 0x118618a85730dce)))) (q (q (q (w 0x26b415a8a011071 0x140413584611076 0x179422488331032 0x161c4e68607106a) (w 0x1a7435486ab0a12 0x26cc1938ae3044e 0x20dc1a78823062a 0x9ae014804706aa)) (q (w 0x112608f81210029 0x112461287d30f51 0x26cc57f8ae304d6 0x20dc34e88331052) (w 0xd54014834f1046 0x14342814029808e 0xc941c388ae808f 0xa4445821f0446))) (q (q (w 0x11262908a2884d7 0xd3c455881d110e 0xa6014826b06aa 0xa6a135c2c71595) (w 0x2ffa230c38b06f6 0x118447345018832 0x11841638b248fa7 0x26ce34786da935b)) (q (w 0x29c61dc879307ed 0x2392562c41d09fd 0xbac4884b018052 0x2c062248b009607) (w 0x1aba392c7650e49 0xa44728b378c0e 0x314167846096cb 0x180404284e3031e)))))) (q (q (q (q (q (w 0x148435783f907ee 0x237408787da831f 0xedc34d886311d2 0x23841c586ab0682) (w 0x63c46c850d11ce 0xb5c1fc83f711c2 0x238c17587fd11a6 0x2944139826916ca)) (q (w 0xd3c4d485210b0e 0xa458088e511a2 0x9a628e8a06831f 0x1ff4175877911c5) (w 0xd5446981250426 0xa41a988d10d3a 0xfe41dc87d284e7 0xd4c46888e107ee))) (q (q (w 0xd54469812505ae 0x9cc014818f1042 0xa40c788e51042 0x2b2a014c0291106) (w 0x49637086dd0c9a 0x103c22e8aa10ed1 0xc5408d89ea831f 0x1da64f1812484e7)) (q (w 0x1f4e43c810f11fd 0x56e60a815b17dd 0x26a61c1830307f1 0x2b2c14d83c90db9) (w 0x1a3c30f86be93c7 0xe1c1f9832716fa 0x1b7c34186e094a3 0x21bc08788f48dbf)))) (q (q (q (w 0x2e2451d86c08dc3 0xc6018898c9543 0x196a131c22104c5 0x100c216465b8c42) (w 0x10be201842e885b 0x105a277c40509dd 0x88413044178802 0x996110826484c3)) (q (w 0x18e232ec6210cb9 0x87c11d46398c3e 0x263634e87a88477 0x1aa218fc369063d) (w 0x87c5204b018d3a 0x2cae3108b2a9483 0x18aa4c7c0f5131d 0x874125462b8c36))) (q (q (w 0x103e1fe840e8497 0x190a212c3ff0849 0x86c11446438c3a 0x8ae10d822a8453) (w 0x2a92539c8b314e5 0x1a745b04b658a16 0x2d9e34d8b6696c3 0x2c8a575c51b15d5)) (q (w 0xe445c44b23821e 0x274e4e589d296df 0x2b82533c40114cd 0x187c54c4ae18d46) (w 0x265608589949533 0x12625bec1fb17b1 0x1a8421844998ade 0x28862f38a208863))))) (q (q (q (q (w 0x2eb23edc5e70fb5 0x87c51b4b7f83f6 0x2b963518ae4946f 0xf1a557cc25155d) (w 0x1bdc00043c78bce 0x637880008def 0xa3a066c7090199 0x1cfc14746f18e76)) (q (w 0x1c263be845c851f 0x117239dc78108b9 0x1e1422e473f8f06 0x12763c3849c88bb) (w 0x1272297c79f0a5d 0x1f84297449d8fca 0x1c5e3d787168a5f 0x332391c7af0e45))) (q (q (w 0x1d9438f40cd8f5e 0x1d963ee876a8e3f 0x1c9a384c7dd0e11 0x1f7c00047278fbe) (w 0x1bc63ef86f08003 0x1f02394c7d90e51 0x1f24147476b8fb2 0x1cee3e4873a851f)) (q (w 0x1cfa37bc7a30ded 0x1d5c3aa473f8f46 0x1cbe3ab872e8eab 0x1d4a383c7570e0d) (w 0x119c00a47538eae 0x1016202801488cf 0x52200c4010029 0xfec00a4757911a)))) (q (q (q (w 0x100e201801487f7 0x52203c4070029 0x22f400a446d88da 0x1e0648d80148efb) (w 0x523c1c9050029 0x24dc00a47859266 0x1e7e49580148f0f 0x523d1c8ef0029)) (q (w 0x20a400a47af9246 0x1f2648f80148f83 0x523ecc8d70029 0x4c2384015900a) (w 0x1f7644884708027 0x11c2004c00908e1 0x228c3ee400f801e 0xc7e111831e88e3))) (q (q (w 0xfea3abc2190ead 0x89420343fb911e 0x101e43f877c844b 0x1e0a3bec8950f01) (w 0x22bc3c247819116 0x1e1645987868f07 0x1e8a3c3c8a70f3d 0x22743d7479f910e)) (q (w 0x1ebe40e87c08f47 0x1f623e0c8990f91 0x1fe400a47c99106 0x1f665708342802b) (w 0x290a1f6c3ed1359 0x25a4004800f0026 0x138420a845a8fbb 0x45c52147df8c12))))))) (q (q (q (q (q (q (w 0x43c19c47e1823a 0x1a8c2ef47e5874a 0xce2402c2550ff3 0xbfc1cb48298e06) (w 0x1b1435e86810d6a 0xe621cbc60b0c5a 0xca42de83170c5e 0x182c1198c09065a)) (q (w 0x15d42bc800e8733 0x8cc18c83288c5f 0x224636b8a32911b 0x228e270861708b1) (w 0x22f646c841d11b9 0x2a3436e82d107a5 0x18f446e43d38d62 0xe9448048d791c6))) (q (q (w 0x8c419448ef8756 0x45c2034905862a 0xaac135491b823a 0x9ae1f986dd0dbe) (w 0x11841f683c107ed 0xbd41808bf48783 0xfda1f6c3f907e6 0xfb423082f50772)) (q (w 0xf061e083f2923f 0x2b1a491ca7f04ed 0x1bac0f4892b8a36 0x24de1b783ea9267) (w 0x13da4d6c0330649 0x2b1e09d8a339622 0x1b1436082af1475 0x2b8635886dc9477)))) (q (q (q (w 0x2c46313863b0cd1 0xa6a5c0c23d04ed 0x1172180c30105ea 0x19ba5c4c4bb0982) (w 0x16325cfc5911426 0xc5c5fb45638ac6 0xfd418086b51757 0x4e419a827c975b)) (q (w 0x18ec2ae86d8976f 0x186c30e86689773 0x87410d82769797 0x25a41808810979b) (w 0x1c645db4bd19156 0x1f143154bb78e72 0xeec1a347c58e7e 0x15042b0858c97af))) (q (q (w 0x24041e188648ac3 0xeec1de887a97b3 0x15042b14bd997b2 0x2f6e113832a8ac7) (w 0xa3e1ba828f0ea1 0x1b523a8c2430b9d 0x1b025eec3af0ad6 0x4c3c04bef8912)) (q (w 0xcea5fac009001e 0x3c3c24bff8482 0x31a601c9710012 0x1f3a03dc09500f6) (w 0xeec1f747cf80e2 0x308e26085909843 0x290a1d6c3ad0da5 0x1e2203dc07b0f9e))))) (q (q (q (q (w 0xc9a265c4cb0e12 0xf2c16a4789862a 0x1f3e1e78ae085ab 0x88431082cd1535) (w 0x17c073813a984f 0xe1c1c2885a9853 0x30b61c387889857 0x1bca617c38715c5)) (q (w 0x1b02618c77f01c2 0x1b3a619c32b0d1e 0x1a42224c358c3a 0x30e601b8400986f) (w 0x41a61dc0690275 0x2c4c13e410780ba 0x9fa61fc715187b 0x1b4a620c13b162a))) (q (q (w 0x87c61c4c43873a 0x2fd64878bf49873 0x31161c886331401 0x311e16c82e10e81) (w 0x3126324825b0bb5 0x9f203dc1ef00f5 0x280a53fc3e914fe 0x1d741f24c4b93be)) (q (w 0x2c7409d4c4d8e26 0x37606e83e8989f 0x31462ab854f0fb9 0xce2629c6b50d85) (w 0x2cec13e4c559336 0x1c543bb844698af 0xbdc1db892e98b3 0x26bc369492f8606)))) (q (q (q (w 0x317631d86ce98b7 0x317e26784d90fb9 0x1afa630ca450fb9 0x313c1f44c638d6a) (w 0x319e58a827a98cb 0xa6c54d86330d7d 0x31ae0078c3898d3 0xcf2636c7030f79)) (q (w 0x1b424cec139133a 0x1bd43984c6f8fde 0x25c40098c028deb 0x31c64fb858c9807) (w 0x2bca639c3931489 0x2df45bf8b8505a2 0xbdc14d4b7f83f6 0x87c19243038606))) (q (q (w 0x31141db4b858446 0x31de0c580fa98eb 0x163a63cc0fb0651 0xfe263dc13b0696) (w 0x3c3c34c7d861a 0xcaa63fc9650026 0x2afc2384c81862e 0x11c611284030446)) (q (w 0x98255fc3a718a9 0x320e2ef85d9059a 0xfa2586c7131619 0x32161d38abf0eb2) (w 0xcf2581c2e71605 0x90c53f4c879336 0x2b8c1c980fa94ff 0x26b41934c899546)))))) (q (q (q (q (q (w 0x322e3758974935b 0xb4432d4c8d922a 0x2fbe5f78a00991f 0x211a648c7ad0b19) (w 0x324e29f85471472 0x277e2c689df0d9d 0xbe617c80ab0185 0x325632683d10db5)) (q (w 0x3725f8c3cb17e1 0x1a9a64bc56b0756 0x61c05f4c998d32 0x326e3a2827a830f) (w 0x40c64ec3a50671 0xe8c12383368207 0x327e1e68344848f 0xffc1fe843f1231))) (q (q (w 0x328e12683449943 0x176a652c63b0b99 0x1a642ebc5d90bae 0x154252842e994f) (w 0x4645de84069953 0x163a655c1f9022a 0x2322656c1e7098a 0x29e445f4caf8c0e)) (q (w 0x13fc281841d01fe 0x21405180c69963 0x143445f84e317c6 0x1fec1078bbd1962) (w 0x293454182d705da 0x1b541b783910fd2 0x1abc657863d171e 0x1a6c46186890a42)))) (q (q (q (w 0x298c34e88b7074e 0x16a2063c6831196 0x32c62bd8a4d899a 0x6fc0de82cf0169) (w 0x2dc205ac4690aee 0xe1c4664cb38a3e 0x12b402780b6996b 0x122c0c680a2809f)) (q (w 0x2fc06282ad005a 0x18b41b386be805b 0xb0c5b783130536 0x21fc463838707f2) (w 0x1fc07b8156816f 0xedc1c18b82831b 0x2e0e3508b248917 0x1b02659ccb31195))) (q (q (w 0xad450045958b2a 0x32de57183151122 0xd1a65ccb8f1195 0x1a0c35a8c2507ae) (w 0x52465c4cbb862a 0x246a65cc315064e 0x32f618a813d1496 0x309465fc69d1195)) (q (w 0x231c65c8a9b197a 0x13bc34b4cb990fe 0x3bc2a685b3197b 0x9e457186bf0d82) (w 0xc5443f88c70866 0x67c1ed8cbf1976 0xc5465f83488867 0x55429088ca8b67))))) (q (q (q (q (w 0x3dc20385b30096 0x2aba2d9ccb901de 0x10cc43085b3197e 0xc4a219c87f118e) (w 0x305453883ed16de 0x21fc463838702b6 0x10cc4078cb682b7 0x21fc463815b1172)) (q (w 0x3dc525415b9972 0xc540ad891b0867 0x16ce31686bc82b7 0x3f607e800b0115) (w 0xf061de86a10781 0xb20adc15b1169 0x3c03680a909aa 0x3dc1f98407016e))) (q (q (w 0x231c528838701de 0x22d42a8854d10fe 0x1e645a785ca9237 0x10745bc88c8982b) (w 0x230c33a855d0a1a 0x16ac2d288cf0bca 0x297c35789c30d36 0x232c45f85210d56)) (q (w 0x199a48dccb31236 0x1b9c31e87990fa2 0x157431388c909fe 0x169435e84b30cea) (w 0x1b5233ac5e50b56 0x2acc2b989c38fda 0x3fc655850510c2 0x1aec2e0832302a2)))) (q (q (q (w 0x23245c786e70c7a 0x143452f88cf0d0a 0x22fc34d88c3083a 0x1a245de8551082e) (w 0x19d430385210d56 0x230c1d3850d083a 0x1abc34d8683119e 0x22d429086ab14be)) (q (w 0x22fc48d88b91196 0x56e0ad88b71966 0x15cc06386e7195d 0x1aac52f86af119e) (w 0x22e446588b50a42 0x71c0fc821110c2 0x24ba063c8cd02b6 0xf1a0adc69f0c8a))) (q (q (w 0x12c60743c7883a 0x246e2908a5e8ceb 0x27d2497ca6b0b19 0x118435f4b79883a) (w 0xfc43398a00981f 0x19ce592864d08c2 0x24ba655c07902ad 0x2602659cb350a16)) (q (w 0xcc43694cb79322 0xcc64c889af0a06 0x2ff42038319131d 0x29bc1c281510092) (w 0x2bda537c0f50406 0x1a644674cb98992 0x32ca65dc6e90d56 0xe4c4664cb38d32)))))))) (q (q (q (q (q (q (q (w 0x15a420e8b32997f 0x232443084c31983 0x181c08c88bf14fa 0xc6435684070c1a) (w 0xcb419382390d12 0x29bc45c81eb197e 0x3d435c88c301fe 0x31c46088cb1976)) (q (w 0x330e45a8a6f1172 0x1a2465fccbf064d 0x43c6604cc581ea 0x8dc36b4cc1917e) (w 0x22dc4c68aa304f2 0x29f446484c31982 0x1ab43068607117e 0x1ae44618cbb198a))) (q (q (w 0x22e40f5887f118e 0x5440f6886114de 0x230466188cb01ea 0x32fa537c8b5018e) (w 0x12403c84070632 0x1fec100815102ae 0x29be45a80f514de 0x1b40fa811902a9)) (q (w 0x32fe31e86d494fb 0x101a660c3ab0ad6 0xccc5104cc381de 0x22dc4678b35074e) (w 0x1a6465988bf1192 0x1aac30686070d3a 0x288635c88c30d5e 0x1642659c63d13bd)))) (q (q (q (w 0x2882662c66d15ea 0x31c46081e30a8e 0x28864658a6f1086 0x23045108cbb1195) (w 0xb1c1894a21818e 0x26a41db83f294df 0x331e59a892e9977 0x33264658be71199)) (q (w 0x288645a8a211172 0x10744c08bb90b95 0x332e20c85d89773 0x103a666cc090b7d) (w 0x2182207c6ed0ece 0x1d9e59a856904e6 0x232a667c6370d85 0x302a668ca210a46))) (q (q (w 0xecc45a8c2d0292 0x1ea2605c87f0772 0x1a7445a8c2d0282 0x23345108c0b1196) (w 0x288434c85249817 0x28c2669c0c719a2 0x7dc1e18cd304d6 0x230443f856910c2)) (q (w 0x230459a855d018e 0x32d445a426b818e 0x16dc0a4832c99a7 0x335635886bf172a) (w 0x233446586990d52 0x334c510887f118e 0x23241068c7c99af 0x31f626284c30ff6))))) (q (q (q (q (w 0x210c37281cf198d 0xc3407a810f1192 0x2df41fc8a5110c2 0x233c43f88c7041a) (w 0x2de05b83f2861b 0x43c663c991008d 0x7dc2c588610f4a 0x233418680b7038e)) (q (w 0x302c45b826b0a12 0x334c63e8cd71442 0x31c4608cd1117e 0x151c4c7884284d7) (w 0x233429f86c10d1e 0x334c06388c104d6 0xc3631688c884d7 0x230a135c26b1169))) (q (q (w 0x2a0c4c0858b8bea 0x233c37486d30fd2 0x302e34186b10d52 0x260463ecba51185) (w 0xc32669c7a51322 0x230466bc5890986 0x22fc5108509018e 0x1bac1864cd999a2)) (q (w 0x1b0429f8cd319b2 0x31c4608c0b0d7e 0x9ac45c8cd1117e 0x28840638525073a) (w 0x19c43544cd999a2 0x232434c8a010db6 0xf7c37588cf1816 0x22fc06388c10dd2)))) (q (q (q (w 0x336413588b919a2 0x14fc6698cd687bf 0x22da669c6bf0d82 0xeac1d3886116c2) (w 0x1a3c3588c0b119e 0x31c46083df19a6 0x334445f8a210a12 0x149466c826b1172)) (q (w 0xf7e6688a21018e 0xf241e886370535 0x1a6450086dd10c2 0x231c59a85690d62) (w 0xf7c465855d10fe 0x1e921efc0c71182 0x2acc4e143318662 0x163a4e1c9810c7a))) (q (q (w 0x2d82605c1d90ad2 0xccc45b4cd38796 0x260428285cf0ece 0x16b4461841d0bce) (w 0x16443d2899114ae 0xe4c421854703c6 0xf7c5108509116a 0x130c13588b90dd6)) (q (w 0x31c4608cd1117e 0x1d9e1e886dc8667 0x15a4358869910c2 0x233a66bc55d166a) (w 0x194c16685df164e 0x230c34d85f50bae 0x1e944c88cd71302 0x78c45a85911536)))))) (q (q (q (q (q (w 0x2c9e43f88c70a8e 0x2c9c42183931169 0x288429283df0a12 0x130c13588b90dd6) (w 0x31c4608cd1117e 0x1ba456443338666 0x230c467841d164f 0x181c354869b0d32)) (q (w 0xe4c421854703c6 0x149419988c9116a 0x288428480c71182 0x9ac45c8cd1117e) (w 0x16b42de40c787be 0x17d42d685ba84d7 0x31e06388cc8667 0x24ba1efc2d117c9))) (q (q (w 0x309407f81e90a32 0x231c18a83271536 0x2c6434e887f119a 0x207c45a88cb07b6) (w 0x291c4218547018e 0x22d41ed8b191443 0x2f9646680c7103e 0x30942c680ff14d5)) (q (w 0x2bfc4218a9b0a8e 0x7a443f88c71576 0xf6c58c88cb0d3a 0x207c45a8519119a) (w 0x1b4c4674a6b818e 0x8dc2d68ae499a3 0xd2454d826515c6 0x101c06780d3184a)))) (q (q (q (w 0x21fc4638be514d6 0xf6c58c83150d3a 0x31c40f88cb116a 0x97c5da4a6b919a) (w 0x1ecc1ce8cd095cb 0x26bc43f88c7131a 0x140a5f2c58d0f4a 0x264411b8be501fe)) (q (w 0x14640f4858d0f4a 0x23341ed8b191912 0x29ac00580031196 0x2f96063881f116a) (w 0xc5434e89891319 0x130c22b88be9313 0x1fb43d6858f0966 0x18b42dc88c91982))) (q (q (w 0xf1436188610b6e 0xd2414d804b06ce 0x233c18a8735184a 0x231c43f82370dae) (w 0x18ec3038a588097 0x330436a84b31192 0x2acc3d287ed0b1e 0x48443085031322)) (q (w 0x230c467804b01fe 0x14fc11b8ae50dae 0x21fc463832317ca 0x1a7418a873503d2) (w 0x322428c8989073a 0x23341ed8b19116a 0xc063881f1196 0x2c645108a6b0016))))) (q (q (q (q (w 0x31c40f88b507b6 0x203c360404b919a 0x32bc35445b98d62 0x232c34e804b0dd6) (w 0x31c40f83db1632 0x288629386aa8097 0x29ae16685d50cb5 0xb1c15783010625)) (q (w 0x21fc4638b2507e2 0x21fc46383171726 0xe1c5008b8b070e 0xabe34c86a9119a) (w 0xabc4668c750ce5 0x231c46588b50d32 0xabe02588b910fe 0x96c32989b317f5))) (q (q (w 0x2e2e02982649367 0xde61bc830115a9 0x2f960638513103d 0x101a644c3871169) (w 0xd1c1a280cf00a6 0x3346556858c995f 0x1a6c2fa85ad0bad 0x1a0c17b8c0e99af)) (q (w 0x18b430387790cf2 0x231c31d863d1192 0x42c28142f790fe 0x31f417b86ce981f) (w 0x16343d289af119a 0xabc467804b1172 0x126424e42f79196 0x12664c8863f0836)))) (q (q (q (w 0x1de224ec5270d5d 0x12724e0c62d1382 0x1e944c889810b16 0x270446484c30b1e) (w 0x161c0638435119a 0x31f617b853f1196 0x32263418c890d81 0x322466cc60d0d51)) (q (w 0x14fc465804b1172 0x233463e88bf05ee 0x161c063852685ef 0x232435486130d56) (w 0xabc46788cb0dca 0xe1c6034c7d85ee 0x31f434188b51913 0xbdc37288cd1192))) (q (q (w 0xabc467804b1172 0x210c1bc8b7c855f 0x21840f387fb03ba 0x207c5f282af03aa) (w 0x22e4463887f018e 0xb1c1c4404b8096 0x7c41e183f30dbe 0x15a402542af95aa)) (q (w 0xde634c8ae085ef 0x1b7c36e83df1595 0x17541324ad58dae 0xf3c36f8989068a) (w 0x2b5414882f710c2 0x157443f88c71602 0x1a7445a83150096 0x31c40f8b191196))))))) (q (q (q (q (q (w 0xfba17bc04b166a 0x12a2eac1fb0602 0x2b844664ad5966a 0x15742b488610786) (w 0x2b5434c82f70096 0x26b465787888097 0x12c46542f7862a 0x2b5603283c68097)) (q (w 0x1b7a5bec9910a09 0x331c3874be5858e 0x37c08281d10266 0x15f41f9848b10c2) (w 0x143c65a855d0b32 0x1fec063881f00ca 0x230443f88c717d2 0x2e4c35f41d18096))) (q (q (w 0x74446686b115c2 0x22fc34c887f118e 0x32d44658a5f0a3a 0xfe20e8c04b1182) (w 0xa4c5b783d903fe 0x39409943d98522 0x82c3fd884300ca 0x31c40f81c70426)) (q (w 0x68a245c04b1182 0x23405f81c9014a 0x2fcc4d680a31086 0xd8c2a8859b0aaa) (w 0xb0c1808aa106ce 0x122c52883f9016e 0x11c3ce87190e4a 0xf644e388610ae6)))) (q (q (q (w 0x32d443f88c7073a 0x233c28e88bf0a12 0x2304085832f03a2 0x236063881f0096) (w 0x21843878573198d 0x12c46081ff0916 0xfcc04688cc814b 0x31c40f810b014a)) (q (w 0x147445f8509196a 0x744467804b1182 0x41405283f8811b 0xeec1d988611482) (w 0x22dc34e8ae305ee 0x231c28e88bf011a 0x12c46080c7103e 0x14240e888cf196a))) (q (q (w 0x2961d98a40811b 0x236664808d1195 0x1112052c0a515c5 0x138434040b78ee2) (w 0xd0c02881c283a3 0xbde109891e80a3 0x2a32046c08d1169 0x18f446785b90b26)) (q (w 0x231c2e588cd0c76 0x181c464841d10fe 0x1a74355851d117e 0x2c042f2804b1182) (w 0x23446588b51632 0x2bb21ecc0c7103e 0x2d3c1ec438f871e 0x107428485050f32))))) (q (q (q (w 0x1a74355851d117e 0x207c04688cb1632 0x12e02588c1018e 0xc14d838f01f5) (w 0x9941e28aaf0016 0x2634612834910c2 0x171402580ff020a 0x1a7418a887f118e)) (q (w 0x23446588b51632 0x2c042c580c7103e 0x207c04688cb1632 0x87419b404b818e) (w 0x31e0858504811b 0x139c22080651005 0xf661fe83ff0966 0x4d2222c5ad0d2d))) (q (w 0x7742a385191466 0x4a4510448b81ca 0x7a409a45198b0e 0x12cc2d3458b86a2) (w 0xffc034891f8882 0xa3387fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(20,15099961385),(22,66800826099900788803485832),(24,108313439240333),(35,188022797180950),(37,11274756136),(39,1004398385019674767),(40,67102393575606632236368007),(61,614081131044552415654418989201),(70,1396149973103861795),(72,1040435979809628310),(82,70729281750959153810415793),(90,557139212270719285252192338054),(91,124523196739434889154707464),(99,1540279455770402841),(102,1932058535269662739),(110,2596462899286320620911296640319520),(126,495230423574843420504071676036),(129,11437274090465717903385),(131,693273020434127532562464317447),(137,118476722705714804257079302),(146,77078097884006443725979810),(159,8855121781692070961176),(173,77077913385045457242562722),(174,115759370103550851135701040),(191,9076667379610442653856),(195,547232367410423296172934414472),(198,7969898762884168753285),(199,262470492037476336092465086468),(229,7084369471805827055673),(232,8892393620598513279152),(258,626473528607483721824894992534),(274,124804368744580),(276,1315075283132653572),(277,160531650748420),(285,810742502202318980),(291,11437445232199427612719),(293,10847144912193109417990),(300,4722938488405195218966),(304,819750800968704134),(305,1035927981531660455),(306,1035923583082487942),(308,136905372737737),(309,129757943226532),(311,124524082295756912652320816),(312,1116992773347024937),(313,1148518522441425049),(316,5152341176556097516216211867877524),(327,32038784983798735803007004),(343,77077655076564336978944157),(345,8855337954475728314409),(350,100615380787239),(357,1135039057156775977),(362,71937838568131166416920721),(379,76473192180267822683013265),(380,72845455265533977341075596),(384,8633945523490613641361),(385,8892384591956164354210),(390,1139541009127833640),(398,103669226351078687398985736),(399,100067639189659),(400,124807187701924),(408,106692426519482729941639223),(409,136905037242564),(416,70730462351580472668340383),(417,104465886920854),(421,2892057),(444,1148557009912316094),(446,8633927506343123763357),(452,8633945525139679756445),(455,100617462063261),(458,9335106447525364908189),(459,626470505776538447226625925276),(460,76171218831155811610493076),(461,1108016365787996326),(470,14093889002891697938463),(475,9408893426020367302818),(480,77078356106882334879662240),(483,2596462900193347130604433499627528),(489,631425893670432554441829171358),(490,5152281742740121736583994464714894),(492,812161511853817375616431317017),(495,1108016912255041711),(502,70729281737445604739776657),(509,80273342496835),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,756685010740740136),(519,188188649182078803550041849860),(521,9408884439714182512806),(523,112163609419908),(530,12027736546106405347334),(534,126457663258823),(535,113263121064070),(536,77078245421935184387170482),(537,99517748945029),(546,1126035162276708530),(548,136904298651801),(558,15053020595190753755202),(560,9335106449725394895010),(563,932334193106534532),(566,986377388634980484),(568,5132058759699407531524040141357188),(581,3578974625862586146838),(588,1022576860013884418950186000457),(590,1121523865598099608),(600,71939277558301698171330705),(604,99517749108884),(607,1080943079768596521),(613,2271892346101135253292025345753104),(630,9224371956933029240979),(631,14631461010),(640,9076843046387409870919),(652,1121531560568037401),(663,1878052727834763290),(685,1116998272918429737),(688,106390195064580722116984864),(689,106390194929469434559201311),(705,628941247145531512119742349454),(709,693275741697858329887904022548),(714,9335178524913900683425),(719,3547457),(728,2941257),(729,139105000104156),(732,77078356106897178286792866),(746,579414276066963901515499298961),(747,9187586565073144701154),(789,200118431744044),(791,9408893443614701092999),(796,1135039063399170220),(801,13503584176538181550126),(812,1107986125593821247),(813,1080995317645164718),(814,1144046262788145326),(825,631425893670518145924963221666),(826,9076843046387410083975),(860,16711999704),(875,9408893424920318804130),(879,140203706269886),(880,1035927980457377815),(886,14351864145614343290884),(887,3246942239736813895702),(888,14499618255385133416482),(889,14647012050793696116740),(890,1337603177948045350),(891,14942159955973048942596),(892,15089733908562725355524),(893,8633927509091902857378),(894,1544805049455853630),(895,67102393539577835217404049),(896,314466089676554489266547646502),(897,3547447),(898,1860017436120891414),(899,3350793),(900,14352044320389790793794),(902,2629943),(905,3449113),(907,3514649),(908,3547417),(910,314470925933212749247080038431),(911,3547421),(912,1121524412534620214),(913,3514655),(914,3547423),(915,3219749),(916,3252517),(919,3350823),(921,3449129),(922,1107994922022486151),(924,3547433),(925,14794766178158820032578),(926,14610298719827390726178),(927,14942340130748496445506),(928,14905446625006743552034),(929,15089914065743839068194),(930,2548009),(932,3137847),(935,70730683680981960566825122),(936,13208337187766832390185),(937,3350845),(938,3350847),(939,80273342496803),(945,8191178623676855869590),(946,3187015),(947,9408965512753543766175),(948,5172623588276919073111086694940831),(949,3252585),(954,3023177),(955,3481929),(956,16712122609),(958,900800198816596040),(959,14610298737421724516418),(960,864771401797632064),(961,138548264091780),(962,1143994578694602878),(963,1080944183911415920),(964,103366375415956),(966,3416405),(969,855784546394038422),(971,136904701649049),(973,9076838516396282527879),(975,819735405523927094),(977,1035908187637710950),(980,1107989974220185750),(982,3514721),(983,684627416702812184),(985,77077654900917355112841366),(987,1148524020133961878),(988,85772108734599),(992,1008886589873487968),(994,32947139699609123953328172),(996,98965845491844),(999,9408979023552425943199),(1000,3481969),(1001,138550680207383),(1004,8634116662475879710870),(1005,38387564200844279685627926),(1006,136354073264332),(1007,8892344072204908036229),(1008,1116993323170717828),(1009,972865490711134341),(1010,1396151622371303455),(1020,8560329705973257527462),(1026,8560329705973257527465),(1031,77078356106880135856562338),(1044,1950092727270432790),(1094,99517144924307),(1096,77077654900915705845399702),(1105,72846082639502610793832584),(1118,126457260441671),(1131,1080990366486749295),(1143,1144014365272825887),(1154,824258248953725061),(1165,140204444491929),(1167,54502911919054246681043584753991188488),(1169,97020134199069293020495908),(1171,135255702257815),(1173,871548477452536442067221741593),(1175,38689205319407381657157654),(1177,106389641527147772022104089),(1179,96721039014926686376820768),(1215,792320313167218020418930860061),(1216,1540287703919870025),(1217,1540287703919820879),(1218,103366241173677),(1219,846776247090651269),(1220,1121500773102297223),(1221,232759326336479403015212810248),(1222,1121500773102297238),(1223,869294245831483545),(1224,3383639),(1225,2810185),(1226,7084351434311667490839),(1227,1544791853705510950),(1228,31133308239319461718728726),(1229,3383607),(1230,1785005566613209172068741805162504),(1231,1071984270166614182),(1232,10330428913095199105044),(1233,14093884491596093202494),(1234,2810137),(1235,154487692656662),(1236,1085473625216491680),(1237,129757137502334),(1238,103366241173637),(1239,3383679),(1240,56826191963905616159858828),(1241,77078097838954504533762223),(1242,1540279455770402847),(1243,1540271209433194527),(1244,4722938491705273860118),(1245,4722938488404994088991),(1246,576530576191184927),(1247,15906275440),(1248,139104932995292),(1249,316951037621258199603073327166),(1250,8302007698110253547656),(1251,8633945526239057166495),(1252,8892344075504450134176),(1253,119307280056392),(1254,119303454654488),(1255,140204712886460),(1256,136903694819497),(1257,810732052009254952),(1258,3468402265406323589140),(1259,1116981224716894238),(1260,869283249036984350),(1261,1148557007965921461),(1262,2892087),(1263,316951037510550711913650257952),(1264,139104798777532),(1265,631423777607526361175199858847),(1266,2941271),(1267,1148518521434792086),(1268,972877579902435368),(1269,1148518522240098454),(1270,128103305773080),(1271,1139543212446990532),(1272,2892119),(1273,103668968123693699798007840),(1274,38689205319407381657468960),(1275,2892097),(1276,97021019827457707723063328),(1277,21269615559049534883946869228933873696),(1278,16712081591),(1279,1531277205794488340),(1280,140204713017532),(1281,14093889002891697987639),(1282,2810177),(1283,136905372664009),(1284,135802303979668),(1285,70729281728435107755532450),(1286,119309092462664),(1287,67101249760377172994998414),(1288,106115489980583),(1289,1139548157295566941),(1290,13245338775502132592702),(1291,3023207),(1292,136904768684215),(1293,1121515067961434281),(1294,139104395952316),(1295,93998705134288352376651808),(1296,1121531562179494040),(1297,103366241173673),(1298,2150158270771006118241827568320546),(1299,77077913407565104177053858),(1300,16711876791),(1301,103366241001619),(1302,1085473625820594345),(1303,1139548159443738805),(1304,1148524019664019609),(1305,54502911919054246681043584753789640729),(1306,855784545856962695),(1307,631425893227580086235621040293),(1308,1139548159443640477),(1309,76473192157747075364536482),(1310,96721112801902981215027232),(1311,106692426240241958711066656),(1312,1053947328648847525),(1313,136349240836228),(1314,1139543210634739869),(1315,1139511323186667668),(1316,855784546259771542),(1317,99517748904069),(1318,8302034751047723458720),(1319,17114800360),(1320,9334921795541790883988),(1321,725165861937872926),(1322,127554691555464),(1323,3383655),(1324,1139543212849692880),(1325,1148518522240155798),(1326,1117024657641300033),(1327,17114800344),(1328,8302034752697594544283),(1329,1139548159779184797),(1330,72846414577305996894666911),(1331,70730462455180858096132256),(1332,227055460089878),(1333,1080995317846491303),(1334,38689205319405182097031190),(1335,8855513613009849483408),(1336,869295345141809302),(1337,9371635123209427206198),(1338,316951035850177091200373538848),(1339,65289410570967669760229521),(1340,7969898751338826875025),(1341,11437553318590484504614),(1342,972864940955279495),(1343,174241853916714837321241188686530951249928),(1344,5829855727766254919704),(1345,3449175),(1346,3137879),(1347,210562785673286),(1348,792320315454780923692997541919),(1349,3449161),(1350,1148557009711120606),(1351,1724912745901908006),(1352,38690312124035309408542758),(1353,5608458756888971116553),(1354,2150158270771006118228631549427716),(1355,76171182126846889913057476),(1356,76171182140357687318487176),(1357,9335106447525834768546),(1358,626468388717354948293882445958),(1359,129662016957052695440130080),(1361,100617461989524),(1362,1540300898059354182),(1363,1139538264241840324),(1364,1139538264241840292),(1365,1062977070576345257),(1366,1589841045729558590),(1367,609137228241178122638452768916),(1368,9224480046622017282231),(1369,3514711),(1370,2810167),(1371,1139511323186667667),(1372,8633900483645847994530),(1373,1139511323186667653),(1374,138555177115720),(1375,15237582597774652137494),(1376,16712007911),(1377,21269615559050744104914389037461471264),(1378,1540287703718494281),(1379,227807566105550905620778090504),(1380,38690312137562603112677408),(1381,1148555905367113890),(1382,1544765462204956694),(1383,3514697),(1384,2695465),(1385,18777313052093003310069228058712522760),(1386,2596462900193347130604433499693073),(1387,871548477452536443167740002321),(1388,98966515687445),(1389,106393183441624262758826016),(1390,869298093920936096),(1391,67102393593621030745907350),(1392,1148557009710989502),(1393,103366375415972),(1394,1121523314097315975),(1395,11437553318590417256473),(1396,18777313052093003310028687415124893716),(1397,99136086609449551411879961),(1398,103366375415981),(1399,812122821762973238486863757380),(1400,812120101089475198925517692953),(1401,8633945525140149616802),(1402,3023201),(1403,21269940112270350741253668589885849632),(1404,9408830389920510238877),(1405,900805692213108757),(1406,1080949679992283157),(1407,103366375415941),(1408,16712007863),(1409,1080969466973855761),(1410,819754092590473241),(1411,864791196093325337),(1412,9150431837907345137798),(1413,1139538264241578148),(1414,84931761487178633566355488),(1415,864776896871931929),(1416,111229994015636605253779504),(1417,3481897),(1418,2433305),(1419,2582796402137187426324),(1420,864791195288018969),(1421,1396146674501730329),(1422,2629913),(1423,21269432945554116374103402128552935444),(1424,16711999671),(1425,11437274090465717960735),(1426,1148557009711120574),(1427,38386973855494324877795360),(1428,11437841544018766643222),(1429,1144046262788087982),(1430,77078245480485829779841183),(1431,628941247145531512119742283799),(1432,103670111835338168183947296),(1433,316941969976567251741429727254),(1434,1144006670839177256),(1435,16712081624),(1436,138548934877277),(1437,2941225),(1438,846776246755106969),(1439,864777994169147415),(1440,136904768561305),(1441,7969898750789071061137),(1442,1121531562716373145),(1443,5571313065514158710822),(1444,103670111835338168452448336),(1445,3246942243035348779030),(1446,62870636590031125970272392),(1447,3481959),(1448,89620802109591),(1449,316951037621289730848450134064),(1450,12080840793),(1451,1121531562716569801),(1452,732894658104866635540917960712),(1453,1121531562716569753),(1454,2582836935085133111321),(1455,1720445434923065375),(1456,9187334333253817720985),(1457,3246942243035348779039),(1458,188025011970118),(1459,136904701649097),(1460,18777130473263230519975806581998821396),(1461,732891938021731965830582026265),(1462,732894658104826098746225115161),(1463,139100369068205),(1464,16711876809),(1465,16711950537),(1466,136905708282057),(1467,316946806270231605805735870502),(1468,316943783476004166323491381280),(1469,13208440776058102145094),(1470,227055057289238),(1471,8633945520740827914385),(1472,89466672332408328712167460),(1473,1148557009173856439),(1474,12617949347),(1475,819740897712480277),(1476,123314603042287727034376258),(1477,1035923583082487959),(1478,9335178529309598326962),(1479,1139547609419448501),(1480,702645114888167556),(1482,77078356106882334745444512),(1483,626468389160139863604185006239),(1484,136905708208329),(1485,136905708282009),(1486,138555177115760),(1487,33618462934173006020625617377416703085905617223712),(1488,62870636662092569238446216),(1489,14093889002892973367390),(1490,2040039),(1491,3137895),(1492,4685968442364189458454),(1493,75564874335441879479607453),(1494,344404639157841961360110348317109100191889),(1495,16712081639),(1496,76775644847480476873851038),(1497,1144019871287582878),(1498,136904701427878),(1499,589386341256018665118200357433842335948808),(1500,7261949466172414692293301475483721),(1501,77077839598069161934553250),(1502,7969808689242353901701),(1503,1909596065691525151),(1504,900799093062967305),(1505,869298644079460514),(1506,1013416031782666399),(1507,2810153),(1508,37389060829265809130654960225495433358),(1509,13577380161132121882672),(1510,10920940896786848227363),(1511,16712122599),(1512,1116998822943662096),(1513,9408965512753745215647),(1514,33249297426088778719870998),(1515,9076667379610442522774),(1516,869299739899117598),(1517,846776247694557221),(1518,115457138711697588155244575),(1519,70729281714923758312226973),(1520,1085473625820487840),(1521,9335065929974206242976),(1522,1148539963522293935),(1523,1139547609419489461),(1525,1121524412534292534),(1526,138001327235220),(1527,1148557009979285692),(1528,9076838516396282732703),(1530,981897982156210240),(1531,75564874335441879278280861),(1532,210562785673238),(1533,1148524020133937318),(1534,103366240837765),(1535,11437233557518376157191),(1536,8523251546600475107475),(1537,1144034165945630846),(1538,812122821762932697843544236040),(1539,139105000104124),(1540,124806717800596),(1541,106390194929467784755159071),(1542,1076466426565746848),(1543,1540282755513245721),(1544,8744770121815262077088),(1545,1085498367181136048),(1546,1544795152307773510),(1547,9372026932528314458153),(1548,31133086810830535479574550),(1549,628933992963136264119825776662),(1550,1080963976731164695),(1551,1148557005482770607),(1552,7121289989798958989471),(1553,871548477452536442068228743200),(1554,1107986125795221654),(1555,1139542110049312935),(1556,84628054252205136379322373),(1557,106115557138460),(1558,1139516820879220884),(1559,1139516820879220900),(1560,17614096554156082120528953502209196036),(1561,9335043396581295685780),(1562,1720445434923409502),(1563,812120101089506725772310945817),(1564,108312969494662),(1565,693273021061321334668216442900),(1566,128452205509049651562856456),(1567,84930876002923001273434120),(1568,17281748935912820717339926705188536328),(1569,1720480069606957150),(1570,1148557009375109293),(1571,122105418783587037975224354),(1572,74357830281905344559374511),(1573,13023977846616543993911),(1574,84931761487178633834856480),(1575,97019543903250137147932680),(1576,1139547059999326365),(1577,1139540462862303419),(1578,1860020734723022870),(1579,108504929485408270180204552),(1580,84930876147055783683063816),(1581,1860057023371788350),(1582,1720506457886023774),(1583,1117025213370474697),(1584,76473708761173226027450525),(1585,139104060145851),(1586,21269432945554720837013209443140272136),(1587,84930876002919152781393928),(1588,626473226634512921529914081442),(1589,70730204155725630730969234),(1590,2941239),(1591,1945625416291958846),(1592,97021019827457707991564320),(1593,1139543210634682525),(1594,631425893486019157450353451170),(1595,8154186043692512592004),(1596,54710461117128321753301124),(1597,21269615559049534883906320337264082952),(1599,8855419053362740494448),(1600,846779546430898324),(1601,609136625549358428175966994566),(1602,316951035850159076251638431766),(1603,15237289858851003482134),(1604,1139548160853024949),(1605,1135039056150536257),(1606,1135039060378656865),(1607,1080995317645164735),(1608,129662016957052695708631072),(1609,76473782282416794570039350),(1610,9408965512754818834591),(1611,2596462899286431301372439825743903),(1612,140204444549336),(1613,93997819650028871591690248),(1614,11437274090465717903382),(1615,9408947463717465219238),(1616,12101964889459450839107),(1617,9076653868811560542377),(1618,1612420065218322470),(1619,9408961004756541432034),(1620,122608969900183),(1621,7969714099905478402181),(1622,871548476862227118710610665489),(1623,609123930057148854216512536616),(1624,8302007724501753921695),(1625,2596462900193347171148377971425312),(1627,1860043277463175241),(1628,21269940112270350741253668587738234897),(1629,631422266450121246196723105952),(1630,9224480046622554079378),(1631,115457138711699237825658942),(1632,945824880326240156267999404063),(1633,54710092132703402162421800),(1634,21269940117222110898395189689482346528),(1637,9076870068535266394183),(1638,1044942877837525140),(1639,1139548159443697837),(1640,316951037030921854098539528224),(1641,9187302805307445731481),(1642,42374274394700283642732855587497066649),(1643,16712057063),(1644,16712122569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247e1fe83ff123d 0x8f4119860f0509 0x247c02d81310dde 0x42c0e38a331176) (w 0x145406387990eee 0x40c481413187fe 0x21a41fd8987070a 0x394425816502ce)) (q (w 0x84c5284103826a 0x40c1a889031262 0x1a403288bb1006 0x17943544103911e) (w 0xff41ff844302cf 0x240c5178930923f 0x40c06f8b1706a2 0x14dc29d8131123e))) (q (q (w 0x1c64381810b0a6a 0x31c3cc87770f3a 0x235448e83ff0a2a 0x1692081c9190a32) (w 0x1692098c51d038e 0x146629b85350a3a 0x212c46a8a631261 0x14ec1ff8b1701ca)) (q (w 0xd4429b85350262 0x28ce4e888ba923f 0x212c0728b1706a6 0x146448f89030416) (w 0x14dc1ff851d0262 0x151c27b41318a6a 0x28e446a451981ca 0x1e3428c89311096)))) (q (q (q (w 0x247428980c70f2a 0xff41ff81030262 0x2e62081c5350a76 0x1d4445d41318a46) (w 0x24a42fd86151242 0xffc2f2843f0986 0x247e5a7877707fa 0x246428887990d52)) (q (w 0x1d9c4344aa18262 0x1414552810f126a 0x4c448c85111542 0x1b0415c835f0536) (w 0x249444783ff0d7a 0x24c429a85370a76 0x4c64768103104e 0x24723b3c63b19ad))) (q (q (w 0x40c41385210262 0x1692081c6ab11da 0x143c063413183f2 0x14840984aa187fe) (w 0x247455088270263 0x16325c9c3ff16ca 0x159c374854703c6 0x3944d04be98a16)) (q (w 0x4c4413835103b6 0x1c643d28be9123a 0x212c5c9879d1322 0x4c629a853702ca) (w 0x247441385210b49 0x6840e381d903a6 0x15cc283879d0e4a 0xffc0988869021e))))) (q (q (q (q (w 0xe9c29a853702b2 0x5661c388d48263 0x240c4988a2f11a9 0x40c34c89350262) (w 0x40e29a853b11da 0x70a29ac64d0dbd 0x24ba29dc6df05a6 0x43c5c9c569039e)) (q (w 0x40e081892c97e7 0x26d263ec4e11231 0x8e419549b587fe 0x194421385d8996b) (w 0x8cc1964cc78d3e 0x1a7c32286d89993 0x337626685a299b7 0x337e009800907f5))) (q (q (w 0x15444984ce189a6 0x339615a823a99c7 0x212a673c38d0d89 0xffc3a84ce982c2) (w 0x338626e8ce08ea3 0xc9c11c831907f5 0xe2c35f4ceb865a 0x31f2676c6370d62)) (q (w 0x1ac453143d987b2 0x33be414879c98fb 0x2c5a674cce910d1 0x2d744254cf181ca) (w 0xd7c4d688d499e7 0x3e465a4cf582e2 0x33d446a839319ef 0x674012814e99eb)))) (q (q (q (w 0x198c36a40f381e6 0x1e943f683e90b1e 0x1e744c88ab30b3e 0x198e5b2850b0ace) (w 0x1a6467cc6b11929 0x1ba437589351252 0x40c67a83fa99f7 0x1ac41e88bd299eb)) (q (w 0xe4c46a4cfd8d32 0x2c9e1ff8b2699ff 0x5c407c839319d5 0x40c67a831f06d2) (w 0xc9c46a431f87f6 0x54206cc0d901a2 0x14121b4c5210422 0x142c48e43fb87fe))) (q (q (w 0x29de0fa8a7699d7 0x33a60ec81e319d1 0x148c18082ef0115 0x7dc0a883f7029a) (w 0xe2c230816f138e 0xd7c492888f071a 0x2a6c67d83ea99eb 0x11043bd88d50b3e)) (q (w 0xffc26282e700ce 0xdbc1fe8925111e 0x340e1e881c29a03 0x27d4564855d126a) (w 0x33ee1ff8cfb0156 0x7d467d8a9b11a9 0x223c1a78d011006 0x22ea67dc547124a)))))) (q (q (q (q (q (w 0x1a643548cfb0c1e 0x33a42a38b27126a 0x1484291891d1232 0x58442580d50a12) (w 0x142c2a38b2699d3 0x69c48e8379126a 0x5440e381f90352 0x212c06a80d119d2)) (q (w 0x1a6c35341a782c2 0x69e0d38902964f 0xd7c0d38cff02dd 0x354068800519ea) (w 0xe4c679416f81b2 0x69e1a883ff11aa 0x209c0d381591205 0x23b418f80d902de))) (q (q (w 0x1d4206cc92d0206 0x223c3b441038bd6 0xb9c1f44159924a 0xc7e3bc892882df) (w 0x33823b4c6990bce 0xd9436e4ce1924a 0x1484357436b86d6 0x268c5d385ca99d3)) (q (w 0x1a9a5d3c3ff0c7a 0x22ea679c69b0bf6 0x30541fd4af195e2 0x248408585150c7a) (w 0xfee1ff86ab0d36 0x33d61ff810b0a0d 0x24c267dcacf0885 0x145c57740d981b2)))) (q (q (q (w 0xfa2577c3fd07fe 0x2e9a67fc3a503b2 0x18b42de4ba78bd2 0x2aa420b85be9a03) (w 0x110c4c980c69a0b 0x1692684c5151a0f 0x298c63c4d0b83e6 0x8cc35486830d12)) (q (w 0x235445d89310c1e 0x2a843cc8b4f0206 0x148428e88271232 0x2a8648e80030016) (w 0xe1c0b881311205 0x2e3c49a835f0726 0x2354550800b14be 0x1b72098c9311242))) (q (q (w 0xd7e34c86d9191e 0x4c2550c3a7174d 0x4c647680d9174a 0x2e9e1ff8513018d) (w 0xd7c131842900b1 0xde435883d10366 0x13fc552855d126a 0x46403a8ba507fe)) (q (w 0x23b40988ba7104e 0x1eec559850b01b2 0x184c30c88bb0ea2 0x23b449886af0bca) (w 0x6ce0988ba51242 0x2d3c3a885e50d5d 0xffc2b485070f32 0x6cc4348a33021e))))) (q (q (q (q (w 0x4c45d2892111da 0x28e40c283268367 0x186435486830d12 0xd4c37741858726) (w 0x212c0c288bb0486 0x1e3428c893111aa 0x209c08580c70f2a 0xffc0d985090a46)) (q (w 0x2e9449088ed07fa 0xab40ac41858262 0x7d405f80c506d6 0x200c4948699014e) (w 0x15744348827126a 0x12cc26284c300b6 0x26044da8ba7154a 0x2b3c559843f0886))) (q (q (w 0xffc2f581030f76 0x2d320acc51107fa 0x200c494830b014e 0x1cc25984c50986) (w 0x2ee435889308367 0x10fc3b8826394ae 0x24d434c81b302ce 0x2e9c5528869104e)) (q (w 0x14441fe83ff136a 0x24a4185867e8367 0x1314261863b1006 0xffc21f85cb0966) (w 0x42c09c436b87fa 0x174c11e82868853 0xc2c037867f0c76 0xffc25984c51006)))) (q (q (q (w 0x247c1b585e71252 0x6cc3cc8777169e 0x1ba42c7406f8a22 0x7ac3b489350ace) (w 0xc2c18488031206 0x174e2f389290a22 0xa2433fc23311a9 0x1bc220805b0ba6)) (q (w 0x2d3c48f87a506d6 0x6cc3cc89910eee 0x246428881591176 0x3641fe83ff030a) (w 0x4c45d2892111da 0x3662a3859080df 0x104a037c06f1259 0x4c621585ad04ae))) (q (q (w 0x29820accc110d89 0x3c67041858a6e 0xdae0078cde8367 0x6ca209c62d18c5) (w 0xdaa0d9c4d3124a 0x1fc3ef436b924a 0x174e2a6853c8883 0x29423b4c5ad0b7d)) (q (w 0x15dc1b547df8422 0x338c2d0491f8af6 0x16ac0fc8584936b 0x26d452f846308be) (w 0x42c6774a3399c6 0x297c2c24a6199ea 0xe9c530458583fe 0xe945304c118aba))))))) (q (q (q (q (q (q (w 0x304449a857d10d2 0x16162ae85851206 0x117c2c28ce30b55 0x117e519882708c6) (w 0x185448c83fb1251 0x22ec2f2893513a2 0x117c1a986af14be 0x23b44da8a33104e)) (q (w 0x17d4490445f925a 0x26d6355892c8b0b 0x1a6c49a8b7b1241 0xffc2f289b50d32) (w 0x24b43578a57125a 0x2986357892c9467 0x30464968a5f1269 0x21a40ff891f0b51))) (q (q (w 0xffc5508903177e 0x131c373866c923f 0x844401890305da 0x15ec43444c7841e) (w 0x14c4283836b021e 0x131c2d485ab0aba 0x274448c83fb104e 0x2d3c559891f1176)) (q (w 0x304431e85cb0f76 0x117c49688ed07fe 0x29842f28a330f9a 0xfee4968a610b0a) (w 0x24b41fd8b371251 0x117e15c863887f7 0x18f40818a170cd5 0x246440185ed05d6)))) (q (q (q (w 0x6cc26684d51252 0x1af429e862706d6 0x1be259806f11da 0xbac081806718ad) (w 0x24a448c88030bda 0xdac0d984cd09aa 0x2484121806f0a9a 0x1a1c34c869b126a)) (q (w 0x23b449889b50d06 0x1be01483fb125a 0x43c1d78cef0a0d 0x15d42bb893510d2) (w 0x1bc2ae84a106d6 0xfec47683ff0052 0x6ce30186ac80df 0x24b4175c60f0d4d))) (q (q (w 0x32821b5c06f1176 0x172c3dd8acf0a1a 0x18f41ff84350bce 0x1a6c4908699126a) (w 0x185448c8929098f 0x22ec1b586af13a2 0xfec259892d00de 0x24b426386aa80df)) (q (w 0x24a426b89190966 0x1be1fd806f09ba 0x1a2c154c2a91615 0x2a6c20986bf0536) (w 0x181c33b8681058e 0x249444783d90c5a 0x24842f38b7a86d7 0xffc34c869b126a))))) (q (q (q (q (w 0x17943078af087b3 0xdac49483d90d52 0x1ddc5a788d51262 0x209c48c80c70f32) (w 0x1bc28485210a3a 0x23b41fe83ff125a 0x1bc577891c80df 0x24821b5c7770bca)) (q (w 0x186430088bb0ea2 0x23b45a7836b1232 0x2b3c577436b8bca 0x17d449081030f76) (w 0x183448c85e511da 0x98a1fdc06f123a 0x328449a87710d32 0x180c4908511154a))) (q (q (w 0x246426183fb1176 0x17941b587990c1a 0x98e037891d07fe 0x98c52b83d90d51) (w 0x179c560892086d7 0x14441b587711942 0x1bc48e89190986 0x1fb4367436b84c6)) (q (w 0x23b45d383d99566 0x1bc48e86e50ace 0x248434c89350c7a 0xfee13186a90d36) (w 0xfec263cb41104d 0x19b2131c26306d6 0xe740df436b85d2 0x14f652b85ce87f7)))) (q (q (q (w 0x16161318a071251 0x1bf23a8c6b1180d 0x200e2b383a70dd2 0x69c40187511269) (w 0x16142918827174e 0x1bc48e88ed1262 0x1aa20d3c2631252 0x98c49485858c26)) (q (w 0x14fc06f89fe8ea3 0x212c5178385064e 0x1a0c344851911aa 0x1e543c689310ea2) (w 0x23b41fe8ba70a26 0x69c481806f123a 0x98c4948613098e 0x98c3038928834f))) (q (q (w 0x98c18f44c78d5e 0x18b433f85bc8a33 0x2d3c08189311176 0x24d44908aa50f32) (w 0x1a1434c869b0d4a 0xffc26385090a32 0x24a4037891d11da 0x1be0d3891904c6)) (q (w 0x301a081c3931439 0x19e20d3c6b10726 0x19e2131c6810946 0x1d40a744c78c9e) (w 0x19fe2b4858c8a33 0x9f2037c06f1259 0x33942dd4751847a 0x116a348c6910b7e)))))) (q (q (q (q (q (w 0x1d40aa445b89c2 0x28a40374869823a 0x22ee31e80dc911f 0x16ca476ca3d0699) (w 0x9541a449038d62 0x24b42248cea923f 0x2bbc18f492580de 0x223c290891d063f)) (q (w 0x2464037869d159e 0x17d45dc8920911f 0x24d449886b10d52 0x1a7449283ff154a) (w 0x223c3dd891900de 0x2476224891c911f 0xc7a447c06f111e 0x1ddc48e806f0d3a))) (q (q (w 0x2464037888f0f32 0x148c34e8b98863f 0x59c037831f111f 0x10ba18fc06f0d3a) (w 0x24662ef85db094e 0x247611980ef0651 0x24b2490c08902a9 0x1a84596431f863e)) (q (w 0x1a841e7834c924b 0x24d61198aa29253 0x25124dac0810509 0xf245d54a338a1a) (w 0x154c04c819494c3 0x8cc18b83249543 0x282e1778a0a95df 0xe5432482f30cf1)))) (q (q (q (w 0x1a8c1a24af18d8a 0x2d1634d8b44965b 0x2ac25bdc69f0bb1 0x1ad437d4ab18d46) (w 0x105c24186bd143a 0x16ec2de82cd006e 0x16b45da862d0bb2 0x17ec34d86a70a3a)) (q (w 0x212451c88d28df7 0x2edc3ce4b9981ca 0x42c121899d0a06 0x2b5e3728ad6974f) (w 0xac411dc0370475 0x21225d5c5bd0b76 0x3945048bb78726 0x8cc1944bb981be))) (q (q (w 0xb041424bbf8d12 0x304654d83230512 0x3044587805b0265 0x1c645df8a230726) (w 0x2ee42b385030f3a 0x1a6458381cb122e 0x222c344869d0d4a 0x24240948509121e)) (q (w 0x13442584b078a3a 0x1afc2db8ae28963 0x2ee658086b1101e 0x314a540c1e91501) (w 0x1eba5dfc29b072a 0x20cc004800f0026 0x2a6c667829a9823 0x5c2629c3cb078a))))) (q (q (q (q (w 0x135c0074c5786ca 0x1b5c5c14c63899a 0x303e4c88c0e9707 0xae463cc35b0535) (w 0x31fa647c6c10d7a 0xa0263fc9650012 0xa02012c02f004a 0x6f2017c033004e)) (q (w 0x3dc25c4c5798ae 0x4445ff82289943 0x1d0439e86f70e52 0xb4c257865a8453) (w 0x1cc44cd8b1a8cb7 0x22941748bcd0e53 0x1cf610e85e50c26 0x2f3258dc5231036))) (q (q (w 0x107417485cf1676 0x17d4303889b114a 0x1c025ffc21d0bca 0x1a6c458889b083a) (w 0x1aa2667c21d0d32 0x148444b8ccf17fe 0x2acc0634bff8a12 0x1074290874d1036)) (q (w 0x22c444d889714f6 0x87434c869b199e 0x33c3ab4ccf8a12 0x93454d8aff064e) (w 0x8644c68989068a 0x337e34e8315113e 0xa1a670c02f1209 0x1aaa024c0490c1e)))) (q (q (q (w 0x33c4464ce38a12 0x12667080490eae 0x47408b84330ead 0xe6c44d4ce1862a) (w 0x1ccc5e685e50bd2 0x74c1aa83e90eba 0x1b9c1748ce11036 0x21f434e8779114a)) (q (w 0x222442f88b10092 0xf2c16482c3079a 0xc541dc8c2507be 0x226a024c39d0d3a) (w 0x1cd45728c970c7a 0x1d5c44b835503a6 0x3d455b8a631036 0x217c1b3832715fe))) (q (q (w 0x1b5c45886e7078a 0xa6c1d9888905d2 0xc94119887d046e 0x86444f80491536) (w 0x1a743bc88a5062a 0x111406980fa956f 0x1ccc5e685e91136 0x206c1aa83e90eba)) (q (w 0x26bc660473385d2 0x97c2c6889b0f4a 0xd242b585470a2e 0x338444b87571126) (w 0x1ccc22480ef111e 0x1b9c55b883f039a 0xd9c458885f1112 0x1b5c43e83c50766)))))))) (q (q (q (q (q (q (q (w 0x8dc11988a50536 0x2bfc19383250ef2 0x8641ce80491536 0x12634e8315113e) (w 0xba41aa8ce3163d 0x20fc44481db0dce 0x2bfc55d836f070e 0x262406f80cf0eae)) (q (w 0x229466f887d01fe 0x338440d869d0ef2 0x217a399c049131a 0x226c0ed811f0e3a) (w 0x96c41f875705d2 0x291c525836f1112 0x1ccc1938c2d153a 0xc541a28989113e))) (q (q (w 0x1de44528cdf10fa 0x2634670881b0d3a 0x2ee445840498092 0x12644f82190092) (w 0x328a399cc4d0269 0xb9c63247578772 0x30241fc35500c6 0x173a060c0c50312)) (q (w 0x22b20c4c21d083a 0x62444d40498092 0x3dc4824ab79126 0x12602488a89773) (w 0x9e11880270509 0x313612980d50245 0x4ea1cdc25b0735 0x2d3c2e64c6580c6)))) (q (q (q (w 0x184c4524ca38e96 0x17340c4863d1126 0x268a66fc5e5043a 0x2e3c1c38889074e) (w 0x2d3c3f58607114a 0x1a6c458889b19be 0x22143558a5f0d5e 0x22a266fc8a90092)) (q (w 0x306266fccdf0a42 0x42c1f98893073a 0x226c284859d0a3a 0x1a0c34d86af145e) (w 0x221410e83870d52 0x22a466f881b0092 0x1474667889299c3 0x22241a886af0d52))) (q (q (w 0x22142f28ccf99c2 0x22a466f881b0092 0x124667888499c3 0x333e4548cdf1036) (w 0x14745f3873d1111 0x206c1a98ccf1152 0x1cf6024888519be 0x224c034872904f5)) (q (w 0x86c10e83530e7a 0x337c40d8049110a 0x183c43e472999c2 0x1ca64548ccf0e52) (w 0x10d4094860f0939 0x28b4452449d8e52 0x2c1c1ce863d070e 0xcec19f8ae70b9a))))) (q (q (q (q (w 0x1e743cc8703169e 0x22c444d85670a06 0x142434c869b0216 0x224c30c89d10d52) (w 0x124442821d093a 0x288a39ec729112e 0x2b9c5838a23870e 0x140c3ce87030676)) (q (w 0x159c085849d1126 0x1a2434c85091162 0x1cf42f286a90d5e 0x225c0248885043a) (w 0x3404452449d8e52 0x2d3c0c485e70466 0x159c20e84ff0f32 0x148c458889b1126))) (q (q (w 0x1a1434c869b0a12 0x206c30786a90d5e 0x12763948897093a 0x6243dd8ab316c9) (w 0x140a0c4c5eb083a 0xd4c085873d959a 0x62444985231036 0x1a6c458889b0ace)) (q (w 0x1abc35485090d32 0x8dc5854189843a 0x1240c488849137 0x127443e8729112e) (w 0x1a430688928313 0xcec3a58b1304f6 0x86c10e83530216 0x6242f2849d10fa)))) (q (q (q (w 0x68a573c049110a 0x1fdc08785690172 0x71c0fb820d10be 0xe1c1f883f9073a) (w 0x1ca444b8049110a 0x184c55b40b985ae 0x222417488a50bf6 0x1c8c13d8bcd0172)) (q (w 0x1d2c3a68b13169e 0x127443e821b043a 0x2b9c40d81890bca 0x2c6c5ff88928173) (w 0x29ec45886990d56 0x7dc1f941a3843a 0x217c0d18889070e 0xcec046810f073a))) (q (q (w 0x127443e821d0172 0x206c02488850312 0x7dc5cb408d95ce 0x2e61c3889f0432) (w 0xebc4588cd514bd 0xe1c0c4889f0432 0xd3c44480b910be 0x21f40248885011a)) (q (w 0x68e573881b093a 0x2acc30680471125 0x15a40d1833f0e9a 0x222405c885f021e) (w 0x2b9c40d808d069e 0x225c0248885043a 0x62424e887d0e52 0x23634f8b248093)))))) (q (q (q (q (q (w 0x12445440b98c8a 0x62650a85cc8093 0x105a0d1c6150d51 0xddc5774219890a) (w 0x2bcc1db8be08437 0x22b210eccbb1352 0x75433f40498092 0x17363b68424893b)) (q (w 0x1b0233fc5451845 0x12444047298aaa 0x1db61788ba08093 0xe6a250c4a10b55) (w 0xc6c5fb439b8d46 0xde01b84168fef 0x301a0acc55102b1 0x139c2d4481b871a))) (q (q (w 0xc7c413485f841e 0x13e0db804e863f 0x2fc20dbc69b0bad 0x1a6436e48278d46) (w 0x111634d844490fb 0x2a82220c51f0881 0x18045a242098412 0x41e1a981069103)) (q (w 0x2fba442c6e71981 0x146c65648898d62 0x186e30d87c48a37 0x26ca3e2c1d9192d) (w 0x14343ed48938d46 0x20fe0f2883e912f 0x126244fc6e51385 0x159c53644998ade)))) (q (q (q (w 0x198e3758662914b 0x2eb2454c5ff15e1 0x1a142f048ad83e2 0x1a643bc45dd8bba) (w 0x22c618c891c8bc3 0x224a3e2c6e90f89 0x159c44f43cd879a 0x126625b84989127)) (q (w 0x22b244fc6e91149 0x21c40848a5871a 0x1dc52148ad9196 0x8b4617491d9196) (w 0xc0058c769367 0x15042a2845c9387 0x29b62aa8102942b 0x20aa550c01318d5))) (q (q (w 0x9da549cbc11526 0x17413d4ab78dea 0x1242074ae7848a 0x18cc1828680881f) (w 0x311467c89e2860b 0x15a448b88670d32 0x243c445855d0ace 0x72c121833a95e3)) (q (w 0x170c48582331172 0x13dc204862d0666 0x1e543c6879d0e06 0x23ac412810b0a06) (w 0x2bce34186a88f2b 0x14fc2a388491472 0x14744848af10f2a 0x184c58085090a46))))) (q (q (q (q (w 0x1acc2a78a38960f 0x3d457887949637 0x1abc2848a0901be 0xe4c3038b010d52) (w 0x40c29f85551212 0x1e5624286c48207 0x1aa4342862d1555 0x26940634b458c0e)) (q (w 0x42c034841d026e 0x2e5e27185aa934b 0x2b1a566c10b1599 0x14fc02d8409038e) (w 0x168422c84530b52 0x1574578890909c2 0x2b3406385030832 0x90c4d28907160e))) (q (q (w 0x22e4081884901ca 0x23ac0858b450396 0x209428786071602 0x31c20c86fa958f) (w 0x1a409b870f1322 0x1a9c5838527120e 0x143c563890b0d36 0x23ac487888b0216)) (q (w 0x2094081884901ca 0x2c045a281cb1172 0x120c01b41038c0e 0x18b44e085bb0b7a) (w 0x1abc34285230397 0x40e30381030d52 0x107428a81010a09 0x2b1e30a8b008df7)))) (q (q (q (w 0x16942d384e10a55 0x1f3e35087ce959b 0x172a4d3c9a70269 0x42c09b4af1883a) (w 0x18cc1c886c4960f 0x4042108a949743 0x2a56024850309fe 0x5c25d6c41d0a09)) (q (w 0x2f360e181c503da 0x3aa5f0c10d0675 0x3ae02486ed0e16 0x32aa14fc29f0455) (w 0x159c43d46ed81ee 0x194c371470b8ad2 0x178c3108bba97cf 0x4c00a4bbb8d3e))) (q (q (w 0x2fbe406800f0012 0x3aa250c4a10b49 0x2fc6085810d0222 0x2f4a5fbc5550d85) (w 0xa8430d4bd38786 0x31e2150c6670cda 0x6540cb82cf056e 0x1b520cac1bf141e)) (q (w 0x43c19e415d82ba 0x15b436741bf875e 0xb3e3b78424856f 0x1242b6856f1449) (w 0x4140e981388ccf 0x163c23a858c8edf 0x6024800097ff 0x1bca37cc0490df1))))))) (q (q (q (q (q (q (w 0x12437b46f38092 0x1d0602487408def 0x1bc23a1c0490e85 0x12451246f18092) (w 0x308e0248c46944b 0x30c2147c049051d 0x1241144c318092 0x1ab434d88f48093)) (q (w 0xb8c51242299432 0x1a6448042e38996 0x2a32623cb010d52 0x130c0ae4c6b8d32) (w 0x31e6261866c98ef 0x325e34c869b12c1 0x394655c10b134d 0x25543758976995b))) (q (q (w 0x1b9c374894e9977 0x3c3e04cbb9976 0x33064a680130012 0x333e31884d90ced) (w 0x1eba66ac6f908b9 0x2ff61928bfd0632 0x2b8429884ab1821 0x28044ed8489164a)) (q (w 0x1a6441b4cdf870e 0x33b41db4cdf99be 0x337e419881d19be 0x66e0cd81a90339) (w 0x15620d4c4830f29 0x1e5635f86c50d66 0x176a670c68f0d79 0x338e34986890c0a)))) (q (q (q (w 0x339615d82b90339 0x140a3a7c2210e9d 0x40894ceb8a1e 0x33d608289a68227) (w 0x32c0754d0183a6 0x15942af877e9a1b 0x2ae61268ab88eff 0x343e34e8343068e)) (q (w 0x2ae61a18ab91121 0x25fa688c6d70dc5 0x1c361d283390e1a 0x247a4bfc40b19a9) (w 0x189435f491f8d46 0xdc2de4d138c3e 0x188c30f84650b76 0x136026842e9a2b))) (q (q (w 0x55a68bc5f30bb5 0x16f268cc155019e 0x2db4113893f0c1a 0x2db6311861f04ee) (w 0x4da68dc40909ed 0x2cec5b64d1d8e32 0x2db631e85e90ba2 0x25b4689838711c1)) (q (w 0x25c434c86da9a3f 0xd145c583469a43 0x27964f289809a47 0xc543d48b8b0689) (w 0xb3e37c82ce9717 0x1af2692c419018d 0x14fc4b6861f0c4a 0x16f411d85ba9a4f))))) (q (q (q (q (w 0x34ae20c84fe9a53 0x34b6077811502a1 0x3212697c0290095 0x25c2642c1e90216) (w 0x187c5554d318ace 0x249c1a44aab8c46 0x34ce18c8324924f 0x2382493c315124d)) (q (w 0x1a744934aab9556 0x108c0888504924f 0x19dc2728d149a6b 0xa54555830f0622) (w 0x347c30f82990c42 0x2aae0f483e8861f 0x15f447c83a510e5 0xe7436d86df0d42))) (q (q (w 0xc4268ac6210c4a 0xa544b4860f0c0e 0xa561878d1f0532 0xc3e121834f0e01) (w 0x1f2a380c6890649 0xd545b547cb8e86 0xe741d38d2096d7 0x1b62690c6210c4a)) (q (w 0x188431286990afa 0x15745a484fe9a6f 0x224c4b886990db2 0x349c2618959083a) (w 0x148c4a6893f036e 0x259431186250a42 0x187c31082950cf2 0x2b0a693c6af0a12)))) (q (q (q (w 0xdbc29f86991a62 0x189468986bd0d52 0x7a435785090c3e 0x243c6908d271066) (w 0x2d72698c96d1a3e 0x256442a8b5d883a 0x189435e8ac10aaa 0x348469388330c3e)) (q (w 0x147449f8d1f121e 0x25b43578d31129a 0x1b9c52789709a43 0x347c4878d211a63) (w 0x188414a867912ca 0x2c0447c4d218c3e 0x349c4194d219a42 0x25c447c83a706a2))) (q (q (w 0x243c69086990d3a 0x243a690c6a91a3e 0x25946908d1f1a62 0xa5430f86210cf2) (w 0x349e52b8af09a43 0x42c401c8030a05 0x2892698c5670a26 0x26445d642e585ca)) (q (w 0x200e2b388029a73 0x34ee121810b112d 0x1a5c132800b09dd 0xa643128315124e) (w 0x17d4307862308de 0x183c69042999a42 0x14442b3858888df 0x285c57846238986)))))) (q (q (q (q (q (w 0x11be23788c6924f 0x231e4b286071a41 0x34824b2cc7107d5 0x6440614c718c1a) (w 0x2a3450086bd0372 0x187c3108625164a 0x21544b68699052a 0x7640f1880d10e6)) (q (w 0x27ea0c8c1c703d6 0x28041ce855d06de 0x187c3108b25151a 0x243c375846f05d2) (w 0x31c449f84c31a3e 0x145c4b68699118e 0x13a40c88c71127e 0x231c32f846518e2))) (q (q (w 0x347c487846b0b0e 0x31e465b87cc8323 0x17942fa89590c7a 0x1bac23782e91a42) (w 0x243c638893f118e 0x6444b885671a3e 0x6e651488f88323 0x21cc1f48b1d0edd)) (q (w 0x231c1748d371a2a 0x25346978d1f121e 0xa5623782670322 0x18f45b682bd01b9) (w 0x262c4b888f901fe 0x179420e8295174e 0x347c48788c705d2 0x99c0c8894d1a5e)))) (q (q (q (w 0x24fc03485f512b2 0xa562378d210c1a 0x1af452f859306bd 0xa54373896d12e2) (w 0x187c23586250bea 0x197c68f890f1a42 0xa560c8894d118e 0x197c235862506bd)) (q (w 0x90c0dc42bd918e 0x243c174841d16da 0x6444a68d2f1a3e 0x11bc306893f04ce) (w 0x256446382bd12e2 0x348414a855d0bea 0x119662783ea8373 0x34ec47c829911c1))) (q (q (w 0xaf44b881b90d4a 0x17d43068959127e 0x231c69082950aba 0x155435e41b988de) (w 0xa564b6861f0c4a 0x30da14cca871745 0xa5442a42bd8eea 0x347c48781b903b6)) (q (w 0x6e62878191129a 0x25340dc891b1065 0xdbc1f142958322 0xa6620e829888d7) (w 0x25340dc8b9b1065 0x11ac68944e98322 0x17443de896d0b3e 0x23e41d38243083a))))) (q (q (q (q (w 0x24fc31e84e90d3a 0x25c42fa860d12b2 0xba469085e5052a 0x34bc68f890f118e) (w 0x11bc1338191129a 0x1b9c52f8970852b 0x6e44198521052a 0x243c4638191129a)) (q (w 0xe9c53f41919a3e 0x18c0f384288373 0x6460c88968852b 0x168a214c069088d) (w 0x42437c446b89c6 0x11d4337446f8202 0xea41d0874088eb 0x145e31e85d089d3))) (q (q (w 0x285230fc55519cd 0xac20b46218976 0x5be0f5816e8c4b 0x152e38487a10a95) (w 0x125624d84950cd9 0xf8a24dc57d0f9d 0xa8c3a0417b82f6 0x257c63e89608eeb)) (q (w 0x2eda3d0c94910a2 0xcc07d480d870e 0x9ea419cc2d185e 0xa7c13e4045808a) (w 0x10e4207429f84f6 0x29bc1fa4855803a 0x69c67688a50dbe 0x6440f883c3070a)))) (q (q (q (w 0x236c24d88e887eb 0x21ce468886311ce 0x133427180090141 0xaec31a86b30a56) (w 0x1b042d3819d0b4a 0x82c2aa861f071a 0x3bc3e042bb8322 0x182434048a584be)) (q (w 0x3d452348c78c5a 0x103420d8cd491c3 0x243e1c383f891f3 0x24fe42e88e11201) (w 0x208441c8cdf1075 0x8160c88204929b 0x25663418c43068d 0xecc1dc82210535))) (q (q (w 0x25a60c883470692 0x25b600c801f04fd 0x25c6053806d00b1 0x262e0fc820f0fe9) (w 0x23cc1088b8514a1 0x27ee61683871046 0x114a537c211121d 0x29fe28f84e10c12)) (q (w 0x1b4a58ec3bb07e5 0xafc3354b6d86ae 0x2dea15fc2db04fa 0xb6e2f986450b5a) (w 0x19ae423838d11d5 0x6441de888b0dad 0x24e42aa884c96f7 0x18b430485c2974f))))))))) (q (q (q (q (q (q (q (q (w 0x1174397824a976f 0x300a397c41b083a 0x1aec2e04c378aee 0x31c632b8a8c989f) (w 0x238a0bcc17907c1 0x23ea40dc8451036 0x214a66fc387180e 0x23e2673c94b0aaa)) (q (w 0x289a47cc40b083e 0x1a140928a8d06b6 0x2edc2dd821f0562 0x1ac4603862d0c12) (w 0xfc02241258322 0x10401e827a808b 0x19ba01ec0450a0a 0x11ec23a404188f2))) (q (q (w 0x11624a852d0a96 0x1065c4804108b9 0xac635083bd15c1 0x11d611182210689) (w 0x11e647587cf10cd 0x345a23dc05b04f9 0x125634f85ad0c8a 0x1f02296c2430ba1)) (q (w 0xdbc5cf454b823a 0x2e7e08e8782944f 0x2a325dbc68b0b75 0xce2689c69f0ca6) (w 0x7413d4d15821a 0x765f086f90046 0x904282803f053d 0x639380010222)))) (q (q (q (w 0xa6a011c191076d 0x644533429b8322 0xede0c889c6853f 0x1f62393c191146d) (w 0x64455747d98322 0xe560c88394938f 0x2a5a1bec19106f9 0x6441c44a378322)) (q (w 0x299e0c88b948713 0x2f7a54bc1911539 0x6445324a9d8322 0x29060c88a4094cb) (w 0xd0236bc1910dad 0x64423043418322 0x2a6e0c88a9a88c3 0x9e24f1c19113c5))) (q (q (w 0x64440742798322 0x1ece0c887b2901f 0x22448c1911121 0x6441f640098322) (w 0x28ee0c88a3a87db 0x3a180c1910601 0x644009400f8322 0x18be0c8862e8027)) (q (w 0x19ca557c19118d1 0x6445bf46738322 0xc0e0c8830296ff 0x8722dcc1910b71) (w 0x64463a421d8322 0x56e0c8815a972b 0x17521e0c1910781 0x64415745d58322))))) (q (q (q (q (w 0xbde0c882f6855f 0x314a052c1910149 0x6446474bdf8322 0x2e0e0c88b8298a7) (w 0x22a2505c1911415 0x64463148a98322 0x2efe0c88bbe98c7 0x2a820cac1910329)) (q (w 0x6446874aa18322 0x31d60c88d1098d3 0x2ae23a7c1910e9d 0xa9411541918322) (w 0x2ae608b854a854b 0x323e18f80cb0225 0x9da152c2a504ed 0x2062687c22705ae))) (q (q (w 0x27664ec882d03fe 0x1f22688c0ff1759 0x4841a14d178012 0x3486174866e9a3f) (w 0x236a3a0c3a30e81 0x21924fdc95313f6 0x1e7a69bc8e103da 0x1e0a69ec0090026)) (q (w 0x318c0048d3f8026 0x300a631c4d7099a 0x1e8a6a0c4d7099a 0x350e0048013001e) (w 0xfdc1fc83830045 0x351601183f28707 0xe0c17782fb1786 0x22430b845a8707)))) (q (q (q (w 0x4c0078d1688b7 0x352607f81509a8f 0x2f1643d8bd91789 0x352e011870115c1) (w 0xc9c39383171415 0x1c9e1c38b85065a 0x101a516cb951459 0x28b2203c0090026)) (q (w 0x282a516c387170a 0x282a5cac90f0436 0x35361fc83f30766 0x14d26a7cc9513c5) (w 0xc9c29aca9b07a2 0x1ac46228d4f0d12 0xb1c61382809aa3 0x35561e8829a9aa7))) (q (q (w 0xf4a6abc80f0f11 0x70a6acc689062e 0x2c608c80b118ae 0xdb41a281a51899) (w 0x1a840c8829b0636 0xe604a80388323 0x69611986111999 0x34fa3b4c5f90ed1)) (q (w 0x228a626c009001e 0x2a6a451c51f0112 0x18b42e14c578c9a 0x107c28245c38c16) (w 0x88c10f8328999b 0x116e28f845a9a7f 0x35646adc3d115c1 0x33241948a9b0d12)))))) (q (q (q (q (q (w 0xa126aec2331a7e 0x196c0e14d5f849e 0xa6c34f83c90dbe 0xf4429d4d6193c6) (w 0x358e31b86be8a77 0x7e429d8a9b1ac2 0x2b644104d618d62 0x1a7c1e88be69acb)) (q (w 0x33360888ccc97cf 0x359e0f681f50fe5 0x359c41e82010fe9 0xc2c30b82868feb) (w 0x359e11987688617 0x8b41188ab90f65 0x2d441a4422d9132 0x94c52d42318442))) (q (q (w 0x1eec02d8cfa96a3 0x35a61ca89ce99f7 0xa6a51ac11d1469 0x2b2a6b5c2f305fe) (w 0x147c2354d6d85f6 0x35be1198ae288d7 0xf161e583c50535 0x35c6105838d1a99)) (q (w 0x26526b9c94d1049 0xbec0c849958f6e 0x6461de83f105de 0x2a6a6bac54f17e9) (w 0x1afc3408d77858e 0x136631884d9199e 0x2a6c6b5864d0cf9 0x1af435f847f06fe)))) (q (q (q (w 0x162667c6b10c62 0x208a6bcc24f015e 0xc544ca4b87970e 0x35b41f8499581fe) (w 0x9341c18bc30322 0x1a841de8bfb08ea 0x4144394191862a 0x6560b0819490e7)) (q (w 0x88c1108a5b110d 0x35b62be8d5094b7 0x205c07880f90f5d 0x1f445880149af7) (w 0x2712041c0730106 0xe441924d7d8a3e 0x226418a87b3045a 0xca4067854a9aff))) (q (q (w 0xc541168d7f1772 0x152e5cf88fe845b 0x2eea5cfcd3f1ad9 0xa6c3a78be70d16) (w 0x101e00784069777 0xa6a69ec00f1a79 0x291c42e43b38766 0x247a6b6c0df01ca)) (q (w 0x1a4c4024d7f862a 0x1172302c605123e 0x15845ff846f0926 0x159c09580e70b1e) (w 0x94c68f412b87fe 0xe1c5f68a2e97ff 0x2a6c1e28a489a3f 0x35ac1434a498722))))) (q (q (q (q (w 0x360e11e833e9b03 0x86c3088a0b0511 0x4640a6421b8466 0x4540ca4d8580e6) (w 0xece1dc83b2832b 0x23721dcc9b3146a 0x1a8c6124d87997e 0x146628f85189b13)) (q (w 0x1f024bfc40d12fd 0x1be26c5c11f0242 0x6526c6c0e101ce 0xb0c14041958022) (w 0x17e41424d8f9536 0x35f212bc2571b23 0x15ec6a34d7d8112 0xc6c6c04d938aee))) (q (q (w 0x954302891f0896 0x134c2d3444b8c2e 0xf1456f829a9b03 0x365e23083f29b2b) (w 0x2eda6ccc31d09fd 0x2ede2d9860b0c5a 0x5426cdc0730ef9 0x367e08d8d9d83f2)) (q (w 0x368610f8aa31105 0x368e090811f1485 0x2d5a48cc6031231 0x39441b4b578c32) (w 0x14744e84da590b2 0x369e3078a4e93a3 0x20ea57acaf50cd9 0x29cc6d4c85d01ca)))) (q (q (q (w 0x36ae06f832f04f2 0x21b26d6cbb90fc1 0x20b26d7c83d17d2 0x2caa6d8c84f01ca) (w 0x247c671834305a2 0x13fa302c2550c0a 0x2acc3d685030256 0x247e3f087b28257)) (q (w 0x338e41e80e51031 0xc5425c896904f1 0x1d5e3ab8bc29b67 0x290a5e1c3231b1d) (w 0x3dc07787e116a2 0x152e08b854a96a3 0x33c001811d01f5 0x1d5e18a87569b1f))) (q (q (w 0x2e8a4dac6191369 0x36d62818ab30fda 0xbfc225804d050d 0xb4459584a70536) (w 0x180c4cf88050d5a 0xd2418d86930686 0x148c490404d8d3a 0x112e18a8b5085ff)) (q (w 0x2042253c9d316a9 0xbc44ae897315aa 0xbc413860b05ae 0x20dc07d8123004e) (w 0xc546d680cf1b1e 0x2d7a017c24d126a 0x21dc20e8573150e 0xbc6bf8a4912ba))))))) (q (q (q (q (q (q (w 0x22ac6b78a9b0726 0xbe1198c2f1226 0xb0c48e80cf0685 0x18440138283050a) (w 0x934119893504ce 0x25ec3508c9e804f 0x9340138943005e 0x22ac4bc8d6f1536)) (q (w 0x180c560402f862a 0x1e645a78af08247 0x2c02301cbad0c7a 0xbe01788058c1e) (w 0x25f2490c63d0311 0x9c54d4b519b4e 0x22ac4bc89431ade 0x9c34e82ea804f))) (q (q (w 0xbe01785090a1a 0x2e8c367876711b9 0x8be1178b0a85d7 0xbe017880511c9) (w 0x290a185c0870615 0x298264fc1150232 0xa22530c29b1596 0x265c0634d7f85e6)) (q (w 0x15a40ec892e9b1f 0xbec1778a609b5b 0xe141e181f107de 0xbcc127828685df) (w 0xe160878dac85f7 0x7e46d6c18d193d 0x250c2c38837139a 0x36e65f988769b6f)))) (q (q (q (w 0x3182273c4e70b55 0x28a630c6b30af6 0x31405e802509be 0xe4405582f104a2) (w 0x36dc6be40259536 0x15ec3ee40a39286 0x298c6308acc817b 0x2b360f989790726)) (q (w 0x2d2630c57b1b01 0x4a405140b582d6 0xbcc327867c8147 0x290a0b5ca9b0d76) (w 0x360607780f70162 0x21626dbc57f0fb9 0x36ee29f85471472 0xa026dec2ed1021))) (q (q (w 0x8cc408808305e2 0x53403e8a428107 0x106c05b4d859b0a 0x225c4ae40b78932) (w 0x20440418025047a 0x28c0fc88ab1536 0x18b430585bc804b 0x154431a8ce08107)) (q (w 0x35742bc85750fba 0x2f92051c2330652 0x93c31782811786 0x273c35e8a9b0c6a) (w 0x2cf244bc6b10466 0x18dc14d4b3d8726 0x10b425281c299c3 0x93c0578d791786))))) (q (q (q (q (w 0x36043ee40af9536 0x1b042a685510b26 0x271405783250d1e 0x3dc521807304ae) (w 0x22ac6be81f91b0a 0x2be1198b3d1162 0x105a127cb0b0535 0x8445ca442d8906)) (q (w 0x8f46c8895c9abb 0x266c4c8833f175a 0x77c17683e70eb2 0xdbc0418973004a) (w 0x3dc03e832d1812 0x216405780ff193e 0x244c1d38233167a 0x962012c8ab1aba))) (q (q (w 0x244c0128877021e 0x2ba012c8ab1aba 0x1a141e940af993e 0x3564192837f189e) (w 0x154420b862f015e 0x3dc5218073112e 0x250c012897b0146 0x3574458823311fa)) (q (w 0xc8412740259156 0xa241608a9b15de 0x224308824f850a 0x1074564433f8466) (w 0x95c0aa895d038e 0x35e65218c9f00e6 0x55c07f81c7125d 0x35e407b807d02a6)))) (q (q (q (w 0x35e645882330ace 0x27fc282810d12fd 0x1e9c3d2878d1322 0x27d42c8855f0aca) (w 0x37c0e3841d098a 0x54c0aa895d1022 0xec039825714fa 0x1b8a6beca43193e)) (q (w 0x2a6c0d581ad1aa6 0xcb40a981570d12 0x35f407b8a4b00fa 0x22c46bc897b0d62) (w 0x151c455833f1286 0x36e41198b3d10b2 0x944a885250a8e 0x1bc59e8859067e))) (q (q (w 0x9611988ab11fa 0xd440ed83a70e65 0x244c42c8da502af 0x20dc1b783870726) (w 0xc6453180fa8357 0x6ac19683250d1e 0x20dc085823312f2 0x2a6c3448d5a835b)) (q (w 0x7126a9c32d0652 0xf4436f8d5b85a6 0x33c06883251536 0x298c6a980fb0632) (w 0x6b44bd86b10afa 0x35e611989791156 0x25cc2fc860312b9 0xc8401a80830b7e)))))) (q (q (q (q (q (w 0x42c11981ab065a 0x107458b4603906e 0x244c4ae81c706a2 0x2a6c1c38be70a76) (w 0x355229dc6b11156 0x1c045008ae10c6e 0x298c6d2853b15de 0x180c4bd86b10afa)) (q (w 0x35e40028003024e 0x8cc4bc88ab11fa 0x6b2093c943106e 0x6b64a189790c06) (w 0xe1c48983510e19 0x15e4638453b86de 0x154431b87dd0536 0x1c044e78a010a9a))) (q (q (w 0x298c42c853b15de 0x21dc0d6897b0d62 0x8cc4bc88ab024e 0x49e47e88370216) (w 0x100414d891d1abd 0x16fc5858319006a 0x2bbc1968321064a 0x184411988ab04ce)) (q (w 0x157461386de835b 0x2c7c16b8283073a 0xd440ed8733195a 0x244c42c8da512f6) (w 0xdbc1c383930356 0x25e40938611035a 0x23f441b810b0466 0x282c10383ee824f)))) (q (q (q (w 0x1b4c4898811073a 0x1fb407d858b0a36 0x37c18c87190f4a 0xc943ce89911566) (w 0x180c6758aef065a 0x8cc45585670356 0x25721f7c8370216 0x157420c841d1776)) (q (w 0x14ec6568cf110ee 0x244c587885906a2 0xe1c1c9839106fe 0x95a28dc10b1156) (w 0x10744ae85f90cea 0x244c1a881e9162e 0x22ac07d8a4305de 0xbbe06f88370466))) (q (q (w 0x257449589f11759 0x21642fc81dd0a8e 0xcb401a89870b7e 0x33aa29dc2330642) (w 0x21dc2b481d51662 0x25cc261853b05de 0x1c0419280830632 0x25ec28d832d0642)) (q (w 0x20dc085823307de 0x1ec456d845285df 0x33c438c84090832 0xd442c585470916) (w 0x244c58788591b4a 0x18440d683870726 0x254429482ef1286 0x9441b810b024e))))) (q (q (q (q (w 0x250a012c97911fa 0x143441b8127867e 0x22ac4bc80250a1e 0x4543cf4025805e) (w 0xbbe30a88fa822b 0x35fa1f7c6150d5d 0x34d437c451b8c2a 0x1e0a29dc98308ba)) (q (w 0x1aa2301c07d00e6 0x8cc30783290d12 0x1c3610c85bc8df3 0xdf4196492b8b7e) (w 0x183c674498381ea 0x434379877e9417 0x2eb427f840b081a 0x1eec3c68ab309ee))) (q (q (w 0x257c20e85cf0f6a 0x3dc3c1803b04ae 0x216c37c854701be 0x8f416089531306) (w 0x180c14482851416 0x251430782331162 0xbc03788ff115e 0x18645a04285804a)) (q (w 0xa1601282850513 0xe1c69f8d5307a5 0xca4344832d06fe 0x260e2cf87d68df3) (w 0x25244ad85470c45 0x93a56dc96110a2 0x105a127c23314aa 0x8946824aef9552)))) (q (q (q (w 0x22c4127807d00e6 0xa14012860f0466 0x366a142c0250512 0x183c3574b3180fa) (w 0xa14613c5091777 0xb1c2ee4285804a 0x2eb454289a298e3 0x33c668e879c950b)) (q (w 0x2fb20d9c69b0365 0x2134682ca630726 0xa6268ec0df01ca 0x68c31c4d358ace) (w 0x16f434482b9090a 0x3024194832d0b7e 0x86231cc2330c1e 0xd62df85bd006a))) (q (q (w 0x1aa434286890652 0x9410cc60f0466 0x354e58689a09813 0x357e21182491695) (w 0x14ea6bcc37d1991 0x1084599453b9322 0x1e0a599c5650976 0x24ba6bec0f901e2)) (q (w 0x293c4be4d7f83aa 0x2bce5798a2e9b03 0x16fc2de841108bd 0x2d5c13486850e02) (w 0x204a22fc2330c32 0x200c6c04b57810e 0x20e44a988ff0216 0x1e0a6c2c45f0c32)))))))) (q (q (q (q (q (q (q (w 0x86c4c38a2b00ee 0x22bc48a8c2b10b6 0x79c5ab4d918a8e 0x22bc48a892f0436) (w 0x23fc6c0810b0ace 0x361441c89531b22 0x1864142802f08be 0x2b0a22fc0251812)) (q (w 0x159c2a38be90662 0x20941d381df105a 0x22341b783871af6 0x20ec3d78bfd0fe2) (w 0x2422198c2331046 0xdbc1c3884f02ae 0x223419280df01e2 0x25543e0810b0632))) (q (q (w 0x10020abc23311e6 0x1ebe69f81a5111a 0x2d5e3cf80f1108d 0x200c3c280f110b9) (w 0x103a5abcb570216 0x60427b8093011e 0x1e9c084871f0f1a 0x159c5f4892f0f62)) (q (w 0x7a403789010ffe 0x15741fd408f8a8e 0x24bc401873310f6 0x23c085835117e6) (w 0x344067832506de 0x3ec10b80c90632 0x7a45ab81750a8e 0x1e02047c0df07b6)))) (q (q (q (w 0x2bcc40688491456 0x34ca049c53f0a8e 0x23ac3cf80c9870e 0x1fcc51580148303) (w 0x560ee81e7101a 0x159c48b80c90f09 0x6040858015125e 0x55c3d7808f0126)) (q (w 0x20404389d10662 0x117c1278a4f00ee 0x302421a86190466 0x23e1428025005e) (w 0x143441689d11055 0xa14047850f0a16 0xf0c43e4025804a 0x15a46bf408f90c6))) (q (q (w 0x32601288e68127 0x16ec4df863d15e1 0x296446b41818812 0x10fc2598af10c76) (w 0x1aa447486850302 0x1ddc5a7860f1b4e 0x282c41080c70f32 0x236409188dd117a)) (q (w 0x32401788d113a2 0x10b20c0c02511ca 0x1a1404185bb046a 0x238c4df89c10ef2) (w 0x48c45e42178c1e 0xa1647488e516ca 0xc6646e88d715e1 0xa1455987ed05d5))))) (q (q (q (q (w 0x239410b88e90ace 0x20843078a4f1682 0x60446d80c911ca 0x200c4694285804a) (w 0x24ba1fdc8d10216 0x270440d853f03ba 0xbac471440f8cbe 0x1aa43f68683081e)) (q (w 0x159c1fd8ceb1566 0x42c3078a4f11d2 0x3240c088db050a 0xbc01288d111ca) (w 0x142c28684a6805f 0x961338025005e 0x282017c5551599 0x2c3409c40c989aa))) (q (q (w 0xa1603282ed0303 0x1b8a175cc550e1d 0x2be43ee85810cae 0xc72207c6890d2a) (w 0x341a18ecccd083e 0xc746c6845d0836 0x10b662c8138863b 0x105a22fc9911a49)) (q (w 0x16ec2de847d046a 0x11f630786bd0d16 0x342a142c1e50509 0xb941f544a78aaa) (w 0x238c46e859f1666 0x33ac67c86530f3a 0x1b042ae836f072a 0x21143588379164a)))) (q (q (q (w 0x151c2a2854111ce 0x1a640f488830a7e 0x1a5660a84fe85cb 0x1906210856f0c82) (w 0x112e455844b1aad 0x94c0398bc31add 0x24d40778a43146a 0x20dc4bc8bb91156)) (q (w 0x2e6c4a7471f91fa 0xfba399cac70d3a 0x1ccc47988fb0a42 0x32ec22489008e67) (w 0x208a3c0c65f0dce 0x8b44a947f3900a 0x3532116c91b11e6 0x254c4fd83870292))) (q (q (w 0x1aac29088991212 0x357447f49c18d3a 0x270444388f311d6 0x8b6399822d0f02) (w 0x1cce07f8c251535 0x9438f822d0fe5 0x1c7e69c870e845b 0x16c2ff813312ba)) (q (w 0x812140c2810506 0x26b436080fb019e 0x21da141c3150f12 0x22ac07f81051492) (w 0x35ac11982808bff 0x22ac54d824d06fe 0x76c14180270bfe 0x2e8453688591b4a)))))) (q (q (q (q (q (w 0x22ac09486e712e6 0x35c4141428192f2 0x25ea141c3871366 0xa0c48982810b72) (w 0xa064bc88ab0252 0x244a0b5c4d302d5 0x5ac1c389730dce 0x1f746b7880f12f6)) (q (w 0x25e4140854d0aa2 0xa0647e88ab12a2 0x23cc141c9d10431 0x941168281100a) (w 0x250c19f8978845b 0x27a2140c8ab106e 0x143414086ab0d3a 0x99c11685090a1e))) (q (q (w 0xa060778a42845b 0x1ba44898c2d0772 0x25e45dc844b12f6 0x203c6b743b99156) (w 0x25e445586e912f6 0x1b9418489728897 0x6441d9897b07e2 0x112c48983871366)) (q (w 0x23f445583b912f2 0x311a1dcc8050323 0xbbe37586e905de 0x1b9447d89e10345) (w 0x23fc17788eb070e 0x1c9c0a485268897 0x240430c8a5f0706 0xbbc475844b188e)))) (q (q (q (w 0x6441dc888711fe 0x646012822d0b0e 0x228c10884e1053d 0x1cc112422d88b6) (w 0x182c127808300fa 0x16ca112c2331162 0xac20b868b0aa2 0x182c12785c30106)) (q (w 0x74214fc9790466 0x6b4316837f1ad6 0x2544455829f0c2e 0x1a7c54641d192f2) (w 0x2f0c36f429f8ca2 0x2d3c57883250c76 0x18bc3cc823d1ab2 0x154420e8bad1696))) (q (q (w 0x43c1d2889712ba 0x290c43b807304ae 0x22c405180f7015e 0x2544455832f0466) (w 0x25ec455812707b6 0x25e40e889730dce 0x28e2fc803480e7 0x250c20e895d0b5a)) (q (w 0x1b7c6ad8876815f 0x3441f0839d074a 0x20448e82ed019e 0x93c1b78a9b115a) (w 0x1be40578611035a 0x157438b87610466 0x76c6568b171342 0x1cc41b8da506a2))))) (q (q (q (q (w 0x2164455832f04ce 0x1b9c4bd86b114c6 0x25e44a881d112e6 0x22ac286812680e7) (w 0x25e4039850f106e 0x154432887dc80e7 0x276c35886d90a9a 0x15cc4ae897b0d3e)) (q (w 0x26442818bad0aba 0x143c03281330e1e 0x1940d6894280cb 0x84c0858da51022) (w 0x20dc0e389d70416 0x244c6ae8b95070e 0x644012897900e6 0x304a032c9511156))) (q (q (w 0x2682039c64d05e6 0x7460ed80d185d6 0x1cc12bca9b180d 0x16046db40738d62) (w 0xee6112897285df 0x9403289790dd6 0x2164204848a8897 0xd4411981a70b86)) (q (w 0x25ec22588370216 0x25e437586e912e6 0x112e012819100ca 0xc8666483210069) (w 0x116e1c382330c16 0xe1c3728973035a 0x8cc6768d4a8917 0x62c24485590a62)))) (q (q (q (w 0x276c1c187271402 0x244c1c3848b12f6 0x1942c389790896 0x2552032c0251156) (w 0x1aa435786990a42 0x8cc01a86388317 0x27440d186150d0a 0xe0e373895312ea)) (q (w 0x2d42225c69912f9 0x282c65d43838706 0x1b1c0328383044a 0x8cc041448b804a) (w 0x33bc5d645b98d0a 0x42c1a889410b87 0x256c41a89d10a1e 0x1b9c2458b451976))) (q (q (w 0xe0c09186c7074e 0x122e012819100ca 0x274442e8b5d128d 0x20ec4aa8a6306a2) (w 0x8945278683192e 0x1941c186150346 0x64624580250322 0x1920c5c60f0315)) (q (w 0x186429343838506 0x32ec52f8a4f0bf3 0x122c0c8818b0706 0x254a0c5c065004a) (w 0xa2410c41918706 0x1c02245c0650707 0x186435485ff8466 0x242430bc3870432))))))) (q (q (q (q (w 0x6440c580650506 0x16fc228821a8317 0x1a1424585270466 0x245430a86a90d5e) (w 0x1ba43728975115e 0x62c2c38065004a 0x114634c81a28323 0x1aaa245cc8b12fa)) (q (w 0x3602225c5270896 0x6441c1844b0c32 0x6460c5858700ca 0x68c08186831911) (w 0xe0c30b89108707 0x17fa1c1c6e90dca 0x16e465d8917070e 0x86430c86a9149e))) (q (q (w 0x62c2c381910706 0x23a032c02500ca 0x239a047c55d0ad2 0x274410b418b80ca) (w 0x293c47486e911b6 0x9447286150cbe 0x16ea0c8c0650316 0x18b41c1c681089a)) (q (w 0x1aa41f78685042e 0x18540c888d30612 0x194472818b0cbe 0x15342a88d468317) (w 0xfcc31b83b68323 0x3054063444b8d7e 0x2dcc67488bd1042 0x142446b86e511b6)))) (q (q (q (w 0x293c35788dd11d2 0x183c58088d10246 0x194472818b11c6 0x9540264025804a) (w 0x1960b08a42809b 0x2462091c56f12fd 0x62e34e85ad04aa 0x16fa226c3c518d1)) (q (w 0x17fe11a84150d0a 0xfaa08ac1190229 0x100a30ac59113ee 0x264c21f44038e6a) (w 0x18e611e833a8c2f 0x48608f81210f05 0x110a393c5691a01 0x26023f9c05b12fe))) (w 0x2b7a44bc4c31692 0xf2c1a648a38792 0x25444e6822c915b 0x116c943106e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,534980711300385830525860579191521970110468),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,5131897807544367752985053929676825),(14,556753465871342746781627295669425434574854),(17,1148524020670759074),(18,11342266472),(19,1116993325049913416),(20,15099961385),(22,66800826099900788803485832),(23,626472622171562579068424790168),(24,108313439240333),(26,1044959371787010197),(27,112163609419941),(28,59243416400319521383055493),(30,846840451219170705477801902087),(32,4549852937414294849610095199145540102765690928),(34,500916914047728736808634654312452399169564),(35,188022797180950),(36,421967748591690496642458664394039274651652),(37,11274756136),(38,76775977064509790529798294),(39,122607224676495),(40,67102393575606632236368007),(50,9150301219222755262596),(55,1491011),(57,631425893485978629451082440866),(61,614081131044552415654418989201),(65,1139543212043870372),(70,1148557009174192318),(71,77078245493971886831050847),(72,1040435979809628310),(73,38689205310397979553898518),(81,8523413685532104097941),(82,7121303503347090104497),(87,9150485873405151322183),(88,4503234736435614099234905578946695),(90,557139212270719283052967755910),(91,314470925970209831183125651464),(92,1148557009375518910),(94,9150598493086273863839),(96,62870636581021727692275848),(99,1540279455770402841),(100,68009789024702986265403524),(102,1932058535269662739),(104,18740416487078581047050260),(108,106390194929467784754888733),(110,2596462899286320620911296640319520),(117,19948309149407446254534660),(121,544758906216522944908151144581),(126,495230423574843420504071676036),(129,9335174030108285902912),(131,84628054247701536751951879),(137,163424406791147737239764647940),(138,6715330999293802741814),(144,1135007722082852996),(145,2576128491667399603041000524759046),(146,9408979020803647021252),(147,76473708490930307397263432),(149,8701470671003929588632694506594325),(152,9408884439712504553607),(159,8855121781692070961176),(171,2832539043190788857410946482561153824547602457),(172,9335065929974206136480),(173,9408924972108614082722),(174,2596462900193605457090606491222064),(179,16712122473),(181,5132046384833039917103665514881186),(183,792320314347832162433081090065),(188,6490532024114058090652241221607445),(189,6490688005465923810244328287346709),(191,9076667379610442653856),(192,21269432945554720837013209443140288520),(194,1013430327178428571),(195,547232367410423296172934414472),(196,316951037510582242058978181158),(197,9187518990184724373638),(198,7969898762884168753285),(199,262470492037476336092465086468),(200,1139534415615606964),(202,549711874266461908909560070291),(205,67405731857672160349945996),(209,136905708413097),(210,905331289389080724),(211,1148557009375109277),(212,139101979844796),(213,42041865872275714446446072066610749462),(214,9335169504518157541545),(217,136904701575337),(219,1121527164670107874),(220,174245675467579212907707511167640722997256),(223,11437553313642614931487),(229,9335174030110970626248),(232,160950945523586512668665757716),(258,76473819180408546650243222),(260,8301958157414907936913),(267,9335174007567492128880),(268,136902620913833),(269,7416460411876467294344),(270,9408924951217087725728),(274,1139543209023971481),(276,1121523865060425782),(277,160531650748420),(278,74962293016038180093755416),(279,1139538264241578153),(280,9076622340864383107224),(285,887308094182588581),(291,11437445232199427612719),(293,10847144912193109417990),(295,1139538261221646472),(299,9335178533707175018658),(300,4722938488405195218966),(304,819750800968704134),(305,1085497268139319472),(306,1035923583082487942),(308,136905372737737),(309,129757943226532),(311,124524082295756912652320816),(312,1116992773347024937),(313,1148518522441425049),(316,628947895979253461895951335572),(320,9150400296215131504772),(321,136904298635433),(322,21269940062743378814009697915707244561),(324,136902687924377),(327,3910984495092619116572),(330,693275741697817797492331454481),(332,38690312209626244867358793),(333,102266259734690),(335,1148557008704356559),(336,61147084234343095743252869734317260866),(338,6004316232610902867062874230276100),(340,1139538264241610925),(343,9408839382822892593309),(344,1148557008100139191),(345,8855337954475728314409),(347,1720445434923434075),(349,626472621581253264507772534932),(350,913631184310907908314039132185),(351,61150491679155904760929236365452058632),(357,1135039057156775977),(359,252563344724350999821138575364),(362,71937838568131166416920721),(365,140203907670214),(369,1248986025796747394734326425294449235749904430),(370,104913420680715093029532707610243576531535860230761492898795167766),(373,1265545583910117398),(375,1148554259388268703),(379,9335065917328345809041),(380,72845455265533977341075596),(381,8892375574860163776647),(383,9187383865151929393302),(384,869296994543485073),(385,1085473625552068770),(386,9335137996364538290321),(389,1085478022457639057),(390,1139541009127833640),(391,314467903397406372079757353001),(396,108207716328591570586370121),(398,1182081067942362129716570126092422166918373384),(399,548888),(400,8560190073492947148964),(408,190088477424180775484706644178943367639733007486222360),(409,136905037242564),(415,9334957824339279626393),(416,8301904124665948029087),(417,104465886920854),(421,2892057),(431,77078245493997728710770894),(436,9187491964736656031892),(437,911162558709727164256689332265),(444,1148557009912316094),(446,851279847053607069),(449,72846488539943571612573872),(450,38689205310397981835845663),(452,869298643609600157),(455,100617462063261),(458,1139514621251829917),(459,626470505776538447226625925276),(460,76171218831155811610493076),(461,1071984270166646959),(470,14093889002891697938463),(473,869299743725289634),(475,869299742987010207),(476,9335169493521765965936),(480,9408978994412750389408),(482,860288145685758111),(483,2596462900193347130604433499627528),(486,1148544911525994671),(489,631425893670432554441829171358),(490,5152281742740121736583994464714894),(492,1544805049455984734),(495,1108016912255041711),(502,7121289989798019465361),(503,136905372663977),(506,5172640913693558607593921521639581),(509,58035154767062789088018457),(512,887298196832829572),(513,74356280534697629862477956),(514,950348591616016516),(515,981897982156013608),(519,42374213582129864299169622234565435549),(521,139104395690171),(523,112163609419908),(530,12027736546106405347334),(532,812120101089506725772176728089),(534,17281748995341499385625023305551626248),(535,113263121064070),(536,77078245421935184387170482),(537,99517748945029),(544,1085491218744549509),(546,1126036811544150194),(548,136904298651801),(549,76473782331960243124437151),(550,75262384554053699334561942),(552,140204444623017),(557,9335137978771345678505),(558,15053020595190753755202),(559,1860096053417009177),(560,1139516821281816738),(562,21269432945554116374103402128552919048),(563,932334193106534532),(565,68010268698594047796912273),(566,986377388634980484),(567,1842008533156159492),(568,5132058759699407531524040141357188),(570,135252682399907),(572,77078356052838581608562718),(573,89465565527763906139070502),(574,76473745632144475022753961),(581,76171513875449609345310785),(586,140203907670182),(588,15237582624165078884425),(589,1148557008301383839),(590,106390194929469984315007001),(592,1013430876934627488),(595,9335065933273478979741),(600,71939277553794800009076881),(604,99517749108884),(607,1080943079768596521),(611,8892393620597305114799),(613,2271892346101135253292025345753104),(620,626473226634503924777362038946),(627,8892344074404938121361),(628,14905541226988472623148),(630,9224371956933029240979),(631,14631461010),(640,9076843046387409870919),(651,108203546837467972772610086),(652,68009493665100585403318407),(653,9187564012436163166344),(662,108202919607636518030991401),(663,1878052727834763290),(666,631425893485965112055130505375),(669,562164084513662868524632154956715679432708),(670,1860043827621445670),(677,9297983256004196859958),(685,1116998272918429737),(688,106390195064580722116984864),(689,106390194929469434559201311),(705,628941247145531512119742349454),(706,136905708413129),(709,693275741697858329887904022548),(714,9335178524913900683425),(719,3547457),(728,2941257),(729,139105000104156),(732,1139546511585484969),(737,31133086810830535546822678),(742,14462706763836066160646),(745,76473782476094126723580058),(746,58337681405932862709162129),(747,9187586565073144701154),(750,1071984270166769830),(752,17114800369),(764,9187528010580400349336),(767,1112516664799600773),(769,1135000025098764425),(770,76775645023126360302100630),(778,21269615554097774726805347029557313568),(779,103669226351082535891025988),(781,4021795574921199894572),(783,1139540463197888669),(784,123314603042287727235702850),(785,106390195064589518612693065),(786,112163609419913),(789,200118431744044),(791,1148541615004549255),(796,1396207697464320022),(800,572014334193631311),(801,13503584176538181550126),(812,1107986125593821247),(813,131957436235919),(814,1144046262788145326),(817,314470925711874341110421061664),(819,314468810017930061361778638892),(821,9334903781686459678748),(825,77078356160951919358492834),(826,9076843046387410083975),(831,106390195001530327132381216),(840,8560239617486827618436),(842,4058752127208505671750),(860,16711999704),(875,1148522920622260386),(879,140203706269886),(880,1035927980457377815),(886,7969808679346279424133),(887,3246942239736813895702),(888,1769972931565568044),(889,1787965337157812228),(890,1337603177948045350),(891,1823994134176776196),(892,77078356052833091903062164),(893,1540287702308691987),(894,1544805049455853630),(895,67102393539577835217404049),(896,135802303979684),(897,3547447),(898,1860017436120891414),(899,3350793),(900,14352044320389790793794),(901,139648580722783),(902,8560307173681402249348),(905,3449113),(907,3514649),(908,3547417),(910,314470925933212749247080038431),(911,1265568126046117910),(912,1121524412534620214),(913,3514655),(914,3547423),(915,29319698045376494552948756),(916,1139548159779242141),(919,17614096549203415453634293300499636230),(921,76473634739990507434557463),(922,1107994922022486151),(924,3547433),(925,14794766178158820032578),(926,3468384233414621184022),(927,14942340130748496445506),(928,122105418783589787358388268),(929,1842030525603495980),(930,2548009),(932,3137847),(935,1040433780048076967),(936,89466672332408328712167432),(937,3350845),(938,3350847),(939,74356059200793093166407842),(945,8191178623676855869590),(946,3187015),(947,16711999599),(948,127006747730084),(949,3252585),(950,62870599741582824055120008),(951,84628054292745779295756296),(954,14905446626656816316453),(955,3481929),(956,16712122609),(958,900800198816596040),(959,14610298741271156064322),(960,76775976713199329022058550),(961,138548264091780),(962,1143994578694602878),(963,1080944183911415920),(964,103366375415956),(966,3416405),(969,855784546394038422),(970,9335115473968086614172),(971,136904701649049),(973,9076838516396282527879),(975,819735405523927094),(976,8486317494715026243612),(977,1035908187637710950),(980,1107989974220185750),(982,3514721),(983,7416406362082459566212),(985,9408663735841026490518),(987,1148524020133961878),(988,85772108734599),(992,1008886589873487968),(994,38387453493345594139607071),(996,98965845491844),(997,1652879341253935148),(999,1148557008100057247),(1000,3481969),(1001,138550680207383),(1004,1040435979809554582),(1005,38387564200844279685627926),(1006,136354073264332),(1007,76472859994752709356101780),(1008,1116993323170717828),(1009,972865490711134341),(1010,1396151622371303455),(1017,3657508704910475407094557133119586041319276550),(1018,725163654659670032),(1019,75564874335441879613825181),(1020,8560329705973257527462),(1025,4685909892268955197462),(1026,16711606441),(1030,1139514621720789020),(1031,9408978992213727289506),(1037,9335178507318828335132),(1043,1040432131183337631),(1044,1950092727270432790),(1049,76471679358095995268432018),(1055,316939248823444847516824272913),(1066,22972210321121080456060934),(1071,8892344075504449691793),(1076,7969898763983680381063),(1081,6641395372868669480983),(1086,1148555360644874430),(1088,136904701452441),(1090,115457101755155197662339103),(1092,140204712763580),(1094,99517144924307),(1095,136902688039065),(1096,9408663734191759048854),(1097,4685981958111477964862),(1099,316946806011927643679605063753),(1101,1139538264241643693),(1103,38386973837475527985987606),(1105,77077212197062438848536726),(1106,4685791270896170439204197865914464),(1108,626470506366937855769185632413),(1110,74355690216367624021074070),(1112,99517144965267),(1117,21270224078383899915236427015643332640),(1118,126457260441671),(1123,1139543210836172976),(1131,1080990366486749295),(1136,1139511323186667673),(1142,435602307131793333694408686265691810431008),(1143,1144014365272825887),(1148,32039854962522750940889106),(1153,140204713058524),(1154,824258248953725061),(1159,1139516820744962208),(1164,616568497025439362126112407686),(1165,140204444491929),(1167,631424380188683624286507966596),(1168,316951037621262706501235490854),(1169,97020134199069293020495908),(1170,9408965508355497320607),(1171,1661888742619406409),(1172,9408663734191356371094),(1173,1044959371787010180),(1175,38689205319407381657157654),(1177,106389641527147772022104089),(1178,100617462030484),(1179,96721039014926686376820768),(1183,76776124413265903276703772),(1190,106113073659928),(1196,945862056861521402186974617694),(1202,21269615559050744104914387937681342496),(1204,9076667379610442629270),(1206,89464347826477860678443013),(1208,59847953106113079178043527),(1215,262470492037462823644113813510),(1216,1540287703919870025),(1217,3023169),(1218,103366241173677),(1219,846776247090651269),(1220,1121500773102297223),(1221,1013398437112299536),(1222,1121500773102297238),(1223,869294245831483545),(1224,3383639),(1226,77075773323984393665191959),(1227,1544791853705510950),(1228,31133308239319461718728726),(1229,3383607),(1230,1785005566613209172068741805162504),(1231,1071984270166614182),(1232,10330428913095199105044),(1233,14093884491596093202494),(1234,255042247154296725051111841812),(1235,28413003640119931483373588),(1236,1085473625216491680),(1237,129757137502334),(1238,103366241173637),(1239,3383679),(1240,56826191963905616159858828),(1242,9187383865152332136581),(1243,1540271209433194527),(1244,4722938491705273860118),(1245,4722938488404994088991),(1246,576530576191184927),(1247,15906275440),(1249,995384038536683655),(1250,8302007698110253547656),(1251,74355690229871275607769236),(1252,8892344075504450134176),(1253,119307280056392),(1254,119303454654488),(1255,140204712886460),(1256,136904298799273),(1257,810732052009254952),(1258,3468402265406323589140),(1259,1116981224716894238),(1260,869283245211238424),(1261,1148557007965921461),(1262,2892087),(1263,316951037510550711913650257952),(1264,139104798777532),(1265,77078097798411661318832287),(1266,1616848897585168457),(1267,1148518521434792086),(1269,1148518522240098454),(1270,128103305773080),(1271,1139543212446990532),(1272,2892119),(1273,103668968123693699798007840),(1274,38689205319407381657468960),(1275,2892097),(1276,97021019827457707723063328),(1278,16712081591),(1279,1531277205794488340),(1280,140204713017532),(1281,14093889002891697987639),(1282,2810177),(1283,136905372664009),(1284,135802303979668),(1285,136904298537113),(1286,119309092462664),(1287,67101249760377172994998414),(1288,106115489980583),(1289,1139548157295566941),(1290,15053020599040051101762),(1291,3023207),(1292,136904768684215),(1293,1121515067961434281),(1294,139104395952316),(1295,93998705134288352376651808),(1296,1121531562179494040),(1297,1139516820744978601),(1298,262470492037476332793191841836),(1299,33618462934173004803643900236796527154080021610528),(1300,16711876791),(1301,103366241001619),(1302,9408979020801700700329),(1303,1139548159443738805),(1304,1148524019664019609),(1305,16913072217),(1307,9298240004618700030148),(1308,1139548159443640477),(1309,9335043396581027332258),(1310,96721112801902981215027232),(1311,106692426240241958711066656),(1312,105015844151461),(1313,136349240836228),(1314,1139543210634739869),(1315,1139511323186667668),(1317,99517748904069),(1318,8302034751047723458720),(1319,17114800360),(1320,9334921795541790883988),(1321,725165861937872926),(1322,127554691555464),(1323,3383655),(1325,140198672515126),(1326,1117024657641300033),(1327,17114800344),(1328,631406246227570903356657623197),(1329,1139548159779184797),(1330,8892199941621052342431),(1331,9408978994412616171680),(1332,227055460089878),(1333,1080995317846491303),(1334,1139543211976859805),(1335,9335065917328211706009),(1336,869295345141809302),(1337,9371635123209427206198),(1338,316951035850177091200373538848),(1339,65289410566464070132859025),(1340,7969898751338826875025),(1341,11437553318590484504614),(1342,972864940955279495),(1343,8892344063958369992857),(1344,711652310518341665),(1345,3449175),(1346,314470925933316339186476236822),(1347,210562785673286),(1348,792320315454780923692997541919),(1349,3449161),(1350,1148557009711120606),(1351,1724912745901908006),(1352,38690312124035309408542758),(1353,900803498021822473),(1354,465523892308108917260798054164442099269636),(1355,76471236595698683505442950),(1356,76171182140357687318487176),(1357,1139514621721690274),(1358,7121267467951591915677),(1359,129662016957052695440130080),(1360,981897982156251301),(1361,100617461989524),(1362,1540300898059354182),(1363,1139538264241840324),(1364,1139538264241840292),(1365,792320314347832162433081147417),(1366,1589841045729558590),(1367,76473782548131927001776290),(1368,9224412492627606724791),(1369,3514711),(1370,2810167),(1371,257510268587846184557231783972),(1372,8264965587876461969504),(1373,1139511323186667653),(1374,138555177115720),(1375,15237582597774652137494),(1376,16712007911),(1377,21269615559050744104914389037461471264),(1378,1540287703718494281),(1379,136905372393641),(1380,38690312137562603112677408),(1381,1148555905367113890),(1383,3514697),(1384,2695465),(1385,18777313052093003310069228058712522760),(1386,2596462900193347130604433499693073),(1387,871548175221081539510446325777),(1388,98966515687445),(1389,7140037126569380650452825112625225),(1390,869298093920936096),(1392,1148557009710989502),(1393,103366375415972),(1394,1121523314097315975),(1395,732891939128536606404528775175),(1396,18777313052093003310028687415124893716),(1397,99136086609449551411879961),(1398,103366375415981),(1399,76473118397798976702414980),(1400,1612349146718330953),(1402,106692426456441132325404720),(1403,21269940112270350741253668589885849632),(1405,900805692213108757),(1406,1080949679992283157),(1407,103366375415941),(1408,16712007863),(1409,1080969466973855761),(1410,819754092590473241),(1411,84628054252212832490913800),(1412,9150431837907345137798),(1413,1139538264241578148),(1415,864776896871931929),(1416,111229994015636605253779504),(1417,3481897),(1418,2433305),(1419,2582796402137187426324),(1420,864791195288018969),(1421,139102919237789),(1422,869298094457749663),(1423,21269432945554116374103402128552935444),(1424,16711999671),(1425,11437274090465717960735),(1426,1148557009711120574),(1427,136904768807128),(1428,11437841544018766643222),(1429,1144046262788087982),(1430,1040435979809603750),(1431,628941247145531512119742283799),(1432,7379458821943284801608),(1433,316946806011927640380197306390),(1434,1144006670839177256),(1435,16712081624),(1436,138548934877277),(1437,2941225),(1438,1139510222534189209),(1439,864777994169147415),(1440,136904768561305),(1441,7969898750789071061137),(1442,1139547611097112745),(1443,5571313065514158710822),(1445,3246942243035348779030),(1446,62870636590031125970272392),(1447,3481959),(1449,316951037621289730848450134064),(1450,12080840793),(1451,345757128400062670611441887240753705615385),(1452,732894658104866635540917960712),(1453,1121531562716569753),(1455,1720445434923065375),(1456,9187334333253817720985),(1457,3246942243035348779039),(1458,188025011970118),(1459,136904701649097),(1460,18777130473263230519975806581998821396),(1461,732891938021772498227228360729),(1462,14093889002891697954875),(1463,139100369068205),(1464,16711876809),(1465,16711950537),(1466,136905708282057),(1467,316946806270231605805735870502),(1468,316943783476004166323491381280),(1469,1148522920622260288),(1470,227055057289238),(1471,869294244757758097),(1472,89466672332408328712167460),(1473,9408979019151762096290),(1474,12617949347),(1475,819740904289386517),(1476,123314603042287727034376258),(1477,74357424264358147300638888),(1478,9335178529309598326962),(1479,1139547609419448501),(1480,702645114888167556),(1481,38689205310397979553931286),(1483,8302025743848065728657),(1484,76473782453559625508921365),(1485,136905708282009),(1486,138555177115760),(1487,77078356138425124323057812),(1489,14093889002892973367390),(1490,2040039),(1491,9335047906772287815708),(1492,4685968442364189458454),(1493,8707908162161957306536),(1494,1540287703315718166),(1495,16712081639),(1496,76775644847480476873851038),(1497,1144019871287582878),(1498,136904701427878),(1499,1139543211641438377),(1500,824258248953766021),(1501,16711876777),(1502,7969808689242353901701),(1503,76473265944715673285705885),(1504,900799093062967305),(1506,76775091449660212523745310),(1507,2810153),(1508,37389060829265809130654960225495433358),(1509,13577380161132121882672),(1510,4503234731298638596562915014361230),(1511,16712122599),(1512,1116998822943662096),(1513,9408965512753745240223),(1514,33249297426088778719870998),(1515,9076667379610442522774),(1516,869299739899117598),(1517,846776247694557221),(1518,115457138711697588155244575),(1519,626473225859556014000868442271),(1520,1396146674501730323),(1521,9335065929974206242976),(1522,1148539963522293935),(1523,9408965504507206557855),(1524,1585336894332870685),(1525,1121524412534292534),(1526,138001327235220),(1527,981897982155816976),(1528,2435217931103872655364),(1529,38689205310397981164560413),(1530,981897982156210240),(1531,9335178530961348853917),(1532,210562785673238),(1533,1148524020133937318),(1535,855784545857036423),(1536,8523251546600475107475),(1537,1144034165945630846),(1538,812122821762932697843544236040),(1539,139105000104124),(1541,106390194929467784755159071),(1542,1076466426565746848),(1543,1860038329056550937),(1544,981897982155882520),(1547,9372026932528314458153),(1548,31133086810830535479574550),(1549,628933992963136264119825776662),(1550,1080963976731164695),(1551,1148557005482770607),(1552,7121289989798958989471),(1553,14905446628855839596585),(1554,1107986125795221654),(1555,16711491673),(1556,84628054252205136379322373),(1557,106115557138460),(1558,1139516820879220884),(1559,1139516820879220900),(1560,2150158270771006118223683948429316),(1561,9335043396581295685780),(1562,1720445434923409502),(1563,76775091584778102184861822),(1564,108312969494662),(1565,693273021061321334668216442900),(1566,128452205509049651562856456),(1567,84930876002923001273434120),(1568,17281748935912820717339926705188536328),(1569,1720480069606957150),(1570,1148557009375109293),(1572,74357830281905344559374511),(1573,13023977846616543993911),(1574,138553096519884),(1575,9335070436322008604836),(1576,1139547059999326365),(1577,9335178522162974015650),(1578,1860020734723022870),(1579,77078356138432821441503394),(1581,1860057023371788350),(1582,1720506457886023774),(1583,1117025213370474697),(1584,8892344074404334141599),(1585,1135030815786934473),(1586,693273020434064477219409002513),(1587,84930876002919152781393928),(1589,1148557009912447198),(1590,2941239),(1591,1945625416291958846),(1592,8560329690578685386918),(1593,1139543210634682525),(1594,631424986976139917556459077794),(1595,21270224078386015904499766872292966448),(1596,911162558709727164257830248496),(1597,21269615559049534883906320337264082952),(1598,1148557008301367453),(1599,1080983771162443888),(1600,846779546430898324),(1601,609136625549358428175966994566),(1602,316951037030791229915921776665),(1603,15237289858851003482134),(1606,1135039060378656865),(1607,16321605477540953281576964),(1608,129662016957052695708631072),(1609,76473782282416794570039350),(1610,9408965512754818834591),(1611,136905774579814),(1612,140204444549336),(1613,93997819650028871591690248),(1614,11437274090465717903382),(1615,1116980129031184516),(1616,815249400700018821),(1617,1400679964231917606),(1618,1612420065218322470),(1619,9408961004756541432034),(1620,122608969900183),(1621,28413003640132576336879636),(1622,28413003640132576336912409),(1623,609123930057148854216512536616),(1624,8302007724501753921695),(1625,2596462900193347171148377971425312),(1626,846776247694557317),(1627,1860043277463175241),(1628,21269940112270350741253668587738234897),(1629,1144046261780881473),(1630,9224480046622554079378),(1631,115457138711699237825658942),(1632,1008926177124515936),(1633,54710092132703402162421800),(1634,21269940117222110898395189689482346528),(1635,9408884439714182586569),(1636,103366241099924),(1637,9076870068535266394183),(1638,1540279455971729415),(1639,77078356138414129206861986),(1640,316951037030921854098539528224),(1641,9187302805307445731481),(1642,262470492037476332790507159556),(1643,16712057063),(1644,16712122569),(1645,1148555360108077278),(1646,68010268698602297288630432),(1647,76473782331956945864228918),(1648,1139541010336301218),(1649,711654513232298005),(1650,8744747577974843482260),(1651,1139532208941039644),(1652,136904768757913),(1653,188022796787734),(1654,140204712665261),(1655,1544768760807088150),(1656,103668635911126749116792840),(1657,136905372786904),(1658,28413003640119931886051348),(1659,846776247694631045),(1660,9408979023553700946079),(1661,108506147186711909504696388),(1662,9408979025201894645919),(1663,792320314347832159134479155231),(1664,28413003680665522671919124),(1665,77077212143019243320033422),(1666,1139534412930850964),(1668,31434764849904481139367944),(1670,19948309149408545967489028),(1671,89467041542035768988737574),(1672,1540314092601540681),(1673,1148557008704356527),(1674,1396149973103861779),(1675,8043708269822869651590),(1676,972865490711109768),(1677,1531332181376040980),(1678,76472860026277900706848789),(1679,1139531664957284500),(1680,911162558709718157057434591273),(1681,74357424264358147099312296),(1683,1860047126223708233),(1684,8707908162161353261224),(1685,188029843783768),(1686,7969808679346682142867),(1687,15100870713),(1688,572010483352526873),(1690,38690312209626245068685385),(1691,76471236537145840095379486),(1692,1860043276859023382),(1693,38387564200836032140484633),(1694,981897982156128310),(1695,12148039828),(1696,9371959419221405409406),(1697,1035947774888738918),(1698,9408708775685590892704),(1699,119860593524916),(1700,972865490711117847),(1703,631424986976153428354602909855),(1704,631425893485965107655808901268),(1705,2596309380212937400788362660618260),(1706,9408699767386824523935),(1708,631425892784853725417055871134),(1710,76472859994752709825937561),(1711,3800425630039927865351),(1712,42374274409553146446931572874376585366),(1713,139104999669933),(1714,98966516727829),(1715,127006747828393),(1716,9408979009255553384605),(1717,1085469776657326242),(1718,76776124422288495693996053),(1719,103366375415977),(1721,83571339952152),(1722,76472712479359561232523328),(1723,9335128965523971645602),(1724,6678505073937625620628),(1725,6678405983748827086872),(1726,1135006622436991110),(1728,138555177107582),(1729,1396207697866973206),(1731,945855709890062768314790953022),(1732,1040432131384664214),(1733,8264965591174996852832),(1734,1842008533156143110),(1735,31435871735614796516868121),(1737,1013432525396541599),(1738,4503148070659668846165739286274198),(1739,9334921800490398531744),(1740,31435539694223120019259400),(1742,8302007698110253547668),(1743,8302007711304795758740),(1744,12282257556),(1745,1116993323573371012),(1746,136349912072213),(1748,1144000077460652053),(1749,42207978814357867395904583626981883925),(1750,614083548896214163460795342999),(1751,106393736979086900808130590),(1752,1008892088639291413),(1753,76775866167871466177216660),(1754,38690312209626244867358742),(1757,9335178537555465085021),(1758,1116971880008917041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d248ec5750fb9 0x4743be499383a6 0x2ad43f249b3822e 0xf3c5b049b7936e) (w 0x27a630786a89383 0x23c248cc69b1231 0x33aa4fdc8f313a2 0x335251acad713e2)) (q (w 0x140a210c4230842 0x29663f28a49956a 0xbb41f44ab58ad2 0x43c55a4acd83d6) (w 0x4c6308813095bf 0x184620e8a87197d 0x2b32543ccef0a05 0x2b3626481eb13f2))) (q (q (w 0x13a2579cb890b1d 0x11644a14af98dee 0x16c20c84b30876 0x1e9c09d8b650b1e) (w 0x1e2c3c687191322 0x4a42c385290f22 0x15342a887dc961b 0x2d46259843e9693)) (q (w 0x1694658854d0fb9 0x2d764a189cd17c6 0x92612484230ddd 0x25444a189cd17c5) (w 0x32c42bb87dc972b 0x1d061cf87409743 0x1a7c32983d11649 0x2ff62aa8d689787)))) (q (q (q (w 0x254441b81f916b9 0x16cc345808296bb 0x2d745ca8ba08107 0x20dc0fc8943139a) (w 0x18dc5004b5d92a2 0xe546b584c69743 0x35ac13143818702 0x182c31683810826)) (q (w 0xe062b98d0084c7 0x1acc26984dd1541 0x16cc0418397176e 0x159c3e7897a872f) (w 0x131e2b488770aba 0x2b5a305c1190f09 0xbb457a87cf83d6 0x11244a44af58992))) (q (q (w 0x14842d44bb791ea 0x2df438781349813 0x264a609c1090846 0x158c2104993820a) (w 0x34f22b1c4ff0cfe 0x34d260ac57f0b02 0x155c6ba4c478dca 0x43c5fc8bdc98b3)) (q (w 0xedc1f94bdd8ace 0x2f7440c81f118d3 0x301c41a863d0dca 0x28a2644c81d071a) (w 0x6da2fccb010bf2 0x17e447941b798ba 0x1a0c6b18c888bf3 0x32261c689ed0d52))))) (q (q (q (q (w 0x3f2645c1110491 0xdec1c683410602 0x1e5c46040fd8716 0x2522180c8c3103e) (w 0xe34394437b974a 0x341e5d2885099df 0x20ac41786011581 0x90420f86ee9a17)) (q (w 0x8f420c86ee9a4b 0xf52699c5db0bb2 0x34d632a84ab095e 0x352e16985831769) (w 0x353632e82cd05a2 0x23d26abc9af1745 0x2b063548ac10d3a 0x30126adc5f511e9))) (q (q (w 0x1a744784c0580ce 0x358e35786a90a46 0x23cc423866b0e51 0x8a335c6830d3a) (w 0x80c6a24d6999da 0x251c4268ced071a 0x35163558523112a 0x251c6b5c52316e1)) (q (w 0x32f26a2cd450d32 0xfcc01180110446 0x273c35882030a9e 0x8c2988ae0997b) (w 0x16bc65e88410ab2 0x280444489cf19da 0xd7a2d7cb9b0d52 0x11a429886d90ce2)))) (q (q (q (w 0x280444489cf0ab2 0x5d42d746718d62 0x16be5cd86a90ce2 0x1ac436d84ab15c1) (w 0x1b741b186968db3 0x2fd414d85310a66 0x280444486c10c6e 0xd8e34c86b11116)) (q (w 0xc9c34785b70d7d 0x28341c38533865a 0x2dc265ec6ab0d52 0xc9c6b8c8d9141a) (w 0x35c61c38d709aeb 0x32e26bfc9ed0d51 0x112c3f8813f038e 0x1b945ee881916fe))) (q (q (w 0x189c4e688350c7a 0x208c5c78c070a7e 0x1a0c34e8a2f0d7e 0x20841c38d0b1afe) (w 0x4fe40e894d103e 0x1b9465ccbdd10d5 0x24ec1db8beb0c7a 0x17d45b780a51282)) (q (w 0xe1c1f983f90ef2 0x272c0a48895128e 0x1aa465e8523141a 0x148c5c74cbd8d56) (w 0x361649d88dd1aff 0x524372844b1971 0x25045c7863d1396 0x35ac46c889511e2)))))) (q (q (q (q (q (w 0x1a6c3418c071b0a 0x35fc4a34cb98d3a 0x1a246ba8cb911d2 0x9409f8d71197a) (w 0x1aac2ce8526827f 0xe1c5288d1f1412 0x238a65cc81d1042 0x32f646e88db188e)) (q (w 0x1aa43bc85f50a66 0x14cc4744d719736 0x23726b8c6a91ae2 0x1de42fa88e3188e) (w 0x35d61c388e911b6 0x35c63548b9b1ae2 0x1f6c46d80ff06d1 0x90c4df8369988e))) (q (q (w 0x22d447488dd11a2 0x1a6c3418a090d7e 0x34a26bfcd710d3a 0x33a446d8c47137e) (w 0x181c1b488e29a53 0x237446882431a52 0xe2c1c388b511d2 0x1a1434d869d1afe)) (q (w 0xda621a8cb91ae2 0x243c1f98b6f076d 0xe1c40e881913b2 0x15cc34a49d98b0e) (w 0x20bc31e841d13b2 0x149c3bc85f5106a 0x1a5621a86ab0d52 0x149c3ed810f13b1)))) (q (q (q (w 0x301c5c78243106a 0x1a6c34e882f1046 0x20841c386950d06 0x1a5621a894d103e) (w 0xa6c35a83171719 0x23a24a6cb8516de 0x1de42fa894d197a 0x1aa41f983f90586)) (q (w 0x1aa45cd81491aea 0x43c43149d98d56 0x90c10887db0896 0x237446889bf197a) (w 0x1afc45a88e91106 0x1b945f94b8d980e 0x214447a886f1973 0x2d2a6b8c37b12b6))) (q (q (w 0x232447d8c1d0486 0x90c08787da9aeb 0x311c47988c110da 0x35c66b8841d1aea) (w 0x90c60dc10f1835 0x233c64b890110f6 0x112c1f9839d1ae2 0x3d45c785210292)) (q (w 0x14fc6038b8d170a 0x1a6c34184350d82 0x218a0a4c9d90d3a 0x43c3f1815501fa) (w 0x32f43ed821101fe 0x34a4352860711c6 0x220c46e88d10486 0xe2c1c388b511d2))))) (q (q (q (q (w 0x1a1434d869d0292 0x10d41b4869513b2 0x19c207ec025027e 0x28340ba83870bea) (w 0x1aac29086c71a8a 0x16ba09fca4f0d32 0xda652786990bea 0x130c4c081c713e5)) (q (w 0xb1c47188dd07ee 0x151c36d86730ca6 0x21142308023011e 0xe341c3888311b6) (w 0x148409f83690716 0x1ac434c8d730d56 0x242a047c0fd0d8e 0x40c4888c470bea))) (q (q (w 0x2e6c48486a9120e 0x11a4298835e81fb 0x1b0429980f50ab2 0x4fe2fa86b11112) (w 0x18ec2ae89e50a59 0x107435886db15c2 0xf4459f8b4a86bf 0x23ac121835f073a)) (q (w 0x107409f8a9b101e 0x3f448b85f51216 0x22e43548b9b1212 0x3f648381031116) (w 0x27142b7856d0fe5 0x2b3c559886709fe 0x3fc0878111021a 0x14b45ea85210f76)))) (q (q (q (w 0x311c31e82431212 0x245c48588eb083a 0x3f434c869b0d3a 0x40c4888d6b120e) (w 0x23c41288b911a6 0x26ea047c31f004a 0x34d46a640fd875e 0x2c2c61c85ba8b5f)) (q (w 0x283c6ca81610c6e 0x17d432a84af0956 0x2ed2257c11b0b5a 0x12bc32e842f059a) (w 0xd0c1e58b2a895f 0x46c257825f15ca 0x4140ea89a6895f 0x1a560f38c648ce3))) (q (q (w 0x79c56b834b8696 0x42c121873c8d4b 0x1fce46e88d10f77 0x1aac4ddc60d0a4d) (w 0x161c09489d98d52 0x2cfe067834893cb 0x140a4f2c9e5011d 0x225417b4b8d99e2)) (q (w 0x2eb217bc0691782 0x15cc5c64bd599e2 0x11d46cb4c39820a 0x31961fe897e88eb) (w 0x7fc23aca7108e9 0x26fc30f4a718776 0x234446c8ad91a76 0x16743554cf191ba))))))) (q (q (q (q (q (q (w 0xe1c5c28a511a3e 0x2f52694c0df19e2 0x269446c4d4580d2 0x25324d2c8dd11a2) (w 0xe1c109890f05ea 0xacc61f81368427 0x23c449d810b0486 0x2532159c1291526)) (q (w 0x7fc48783f3077e 0x34ec43a43bf870e 0xacc1df886f10ca 0x1de41098a931872) (w 0x2f3c69489a50d52 0x243e0948cd91442 0x230c43083af0b85 0x147445f85f5077e))) (q (q (w 0x22dc354810b0d56 0xefe48788b51182 0x243e697835311e5 0x28ea1dfc3bf0096) (w 0x82c54e868f02fe 0x21141c687290aaa 0x37c0728c2d1b42 0x7fc07f84748e53)) (q (w 0x23644318bd50776 0x187c5c8447591ba 0x2bfc11b85b712d2 0xe1c18a8c2d185e) (w 0xbdc5e78c3908ea 0x1aac28e86a90252 0x8dc1d944758e52 0x30b46178aff195e)))) (q (q (q (w 0x22d443f8387062a 0x1ca469784748e53 0x944f283bf13b2 0x1fca1dfc08f0252) (w 0x71c22544758ace 0x1ca647a886f1956 0x21943528b7f0ffd 0x19c439487bb11f6)) (q (w 0x2e1419380df180e 0x1a243418475070e 0x11d62b3869d0d36 0x219422581c713bd) (w 0x18f437288870ace 0x24a3f9cc0711f6 0x23ec37287f3020a 0xe1c517853f180e))) (q (q (w 0x11d41a988d111ea 0x1a7434d8683011e 0x112c4304475877e 0x269c33887f3838e) (w 0xe1c193810b01be 0x22d4025887f116e 0x23c012856708ea 0xefc34e86890d06)) (q (w 0x15cc0e489a688eb 0x319c4d0494d820a 0x112c40481c700c6 0x1eec2b9886d16fe) (w 0xc9c19280df044e 0x252446d8243070e 0xebc5434a219132 0x30e44374a938ae6))))) (q (q (q (q (w 0x2e3c2ce80df0896 0xe1c517832700d2 0x2e4646e889d1276 0x21aa5e7ccf11349) (w 0x112c2b988751a76 0x2e3c603859d0f76 0x2f3c1c38b85145e 0x1a0c5108b731722)) (q (w 0x288634e869b0d12 0x2e3c2ce844b10c9 0xe1c51780e5129a 0x234433588f3110e) (w 0x1a74341808f1442 0x944878475077e 0x11d41df869d011e 0x112c4a688608cd7))) (q (q (w 0x2e3c2ce884301be 0xe1c5178a63064e 0x22d4025887f1182 0x1a0c34484750cd6) (w 0xefe0478025077e 0x112e1a28a111a45 0xc9a23ac5690ce1 0x1a3c35888e9070e)) (q (w 0x243e30085268cd7 0xe361c6838715b1 0x8c2a786d91a8d 0x2886474888315b2) (w 0x288435485b70659 0x1b0435f84890c6e 0xe361c680df0cd6 0x19ae35489bb171d)))) (q (q (q (w 0x19aa510c5311a8d 0x2c5413b4a2f870e 0x2dfc40a8c170d2a 0x89c06f847510f6) (w 0xe1c3808327180e 0x2404121835311d2 0x1a7464b88cf1166 0x279434186890d32)) (q (w 0x27961df808f004a 0xe2c23082c10681 0x2f645e2887b0686 0x25845ea80ff020a) (w 0x2dcc2fa894705ee 0x22cc4aa89010d52 0x153436c8d3c85ef 0x2b6644388f30046))) (q (q (w 0x14c436c85931981 0x2b6415883bd0d56 0x2f5256cc889139e 0x356c4328069020a) (w 0x2f544b04b1597d6 0x2dcc2fa8bc10566 0x23a435487790426 0x157465642b392aa)) (q (w 0x218c4228ae10392 0x220c5e98cef0046 0x299a5c8c6b111b6 0x2e3c335859d8b3a) (w 0x2e441c38b8513b6 0x42c1c682b319da 0xefc0478129065e 0x16641e042b393ca)))))) (q (q (q (q (q (w 0x2c541c382b11106 0x1ac46768bd315b2 0x1aa44ec838d05ee 0x23c09482b30d56) (w 0x2762158c9e5077e 0x9415882b39a5e 0x251a158c08f0252 0x21740728b731a8a)) (q (w 0x24046978cef0216 0x1a6434e8c9712aa 0x23c01282b10d06 0x1aaa158c9e5077e) (w 0x1a6445a89db0b3a 0xac4467887f1182 0xac601283bf13ca 0x1944329839506c5))) (q (q (w 0xbde44585ad19ae 0x24443728c5d19ad 0x298a1c6c5670206 0x203406f890917da) (w 0x234c04780e51092 0xe3448543bf8562 0x159c09587ed1746 0x244404783bf0dca)) (q (w 0xe3615888d30206 0x2e8c36787671215 0x159c2818ab30fda 0x18e45da43bf8dca) (w 0x1414580841911d6 0x242c4cd89910bea 0x1a409b8bd50e1e 0xefc4848b75120e)))) (q (q (q (w 0x9445c808f071a 0xac446981031222 0xefe54d8aec871b 0x26346128599878a) (w 0x41447588670b3b 0x23c1c680ff0216 0xe3615888d31116 0x15745a78ca51519)) (q (w 0xce41218a870e96 0x18dc4858b7b11d6 0x280436c839d05ee 0x2e64424880d18b2) (w 0x9445c808f01ca 0xe3448b86b111a6 0x2a6c1b142f78562 0x335c5e183638ca2))) (q (q (w 0x316231cc88b0b5a 0x1eec58784790b02 0x11e623a8867134e 0xf4454d8ba113c5) (w 0x28e4587466b95c2 0x19ac2ae89a708f2 0x11d443386391216 0x9445c808f05ee)) (q (w 0x245c35888d31116 0xd8a17bc2b1071a 0x15742d68a8d1a26 0x1a45ea8b8d1216) (w 0x21240728b75120e 0x23c17b890914c6 0x234c44580251172 0xac41c689170d62))))) (q (q (q (q (w 0x42c4ca88ea85ef 0x23c1c6891705ee 0x4a415982b111a6 0x30c2159c025011e) (w 0x19fc2b0805d0976 0x1c6407381390b1e 0x140c4c887a50f3a 0x159c39e42f78ace)) (q (w 0x90c58c8699122e 0x9445c869b1216 0xacc34e88eb0216 0x30f21b1c08f0562) (w 0x200438a80631606 0xe360e381fd026a 0x2fd42bb81850ba5 0x14741c68cb117c6))) (q (q (w 0x3944a6890710ce 0x298c48888491a76 0xd8c48488d30206 0x23ac58c82430216) (w 0x1a6c34e89171216 0xacc34186870d32 0x9404782b11172 0x1b942fd8962811f)) (q (w 0x1fb45788c3512ae 0x140c3cc8ab3169e 0xda20c2c61d0ace 0x25bc158c8df070e) (w 0x1aa4291893d030a 0x616047890d0d56 0x24340c28a2f11bd 0x258a0c2c587011e)))) (q (q (q (w 0x17d43bc8957188e 0xacc306893c8567 0x1aa2159c08f0d52 0x1b6c36c867314d6) (w 0x23dc4388bd913ce 0x3fc450810b020a 0x20c21b1c96f0d62 0xacc4b783630562)) (q (w 0x616047890d030a 0x41447b8a7110e1 0x2e6c41880ff0216 0x3946738d1e8563) (w 0x2f045ea42b381be 0x17d410988c512ae 0x147449e82b30432 0x2e6c41886a90d56))) (q (q (w 0x61446f894b0562 0x34ba109c08f121a 0x84c0c2894b13d2 0x52449e4185811e) (w 0xc9c3808d6b0466 0x237c1c386990d12 0x21c40e38c688293 0x84e45084751956)) (q (w 0x84c1a982331189 0x1c0441880df056a 0xe1c35f81491412 0x25bc341856711be) (w 0x52634e88f70d32 0x84e1c38521171d 0x2ea20ffc1ff18d1 0x7fc4388573075e)))))))) (q (q (q (q (q (q (q (w 0xad410988310216 0x237c1c387010d7e 0x25bc47b81491296 0x61434186990d3a) (w 0x23c450861d121a 0x52632385dc811f 0x23a0c2c6330045 0x12ac6ca416782ce)) (q (w 0xace12d8d4a8563 0xf1415982b10cb9 0x244408188d28563 0x147447841038bd2) (w 0x147446c42b391e6 0x207c29188be856b 0x2524674882e86c7 0x230c10c88dc86d3))) (q (q (w 0x24ec0e5895b0bda 0x17944178d6b071b 0x8ea23cc69b0d0a 0x16ec2de838b070e) (w 0x1a0c41a862d180e 0x72c4a0423b8d0a 0x17a42f5823b0a46 0x1794357868504ce)) (q (w 0x179c0e588c88477 0x179440f83630a46 0x18b418483828957 0xfdc18387f08707) (w 0xedc4ef81c703c2 0x1b9431e8bf31032 0x205c2a38383106a 0x159c21a822f1912)))) (q (q (q (w 0x2074411883b0a4e 0x161c34e86990d0a 0x283435741e18d5e 0x85a183c08f0bca) (w 0x148c10c83070bce 0x1abc11d84ab03c2 0x1a1404785e508f2 0x14844a741e182ce)) (q (w 0x10d42f381cb106a 0x7841b486af139a 0x1a6c342808f0bca 0x9a446c41e182ce) (w 0x1ca211dc8db11c6 0x230c372835301fa 0x301c06f823312b6 0x23741c38327064a))) (q (q (w 0x325c34486830ace 0x1a6c44e869d11ea 0x25245b9838c860f 0x1a6c34285e5060e) (w 0x159c0ee8cac860f 0x1a0c11d88e91036 0x159c4a7423b8d32 0x25044bb87bb0a3a)) (q (w 0xd4c11d8387180e 0x8ee35786990d06 0x17ac11d8cdf11a1 0x1a7434185e50bd2) (w 0xe0c0e5423b860e 0x1fcc65543698d5e 0x14744608b3508ea 0x37c46485e7117e))))) (q (q (q (q (w 0x22d41c38327180e 0x1a24341804b10fe 0xe0e2f286af0d32 0xe362b386e51b69) (w 0x179c46c851d11b6 0x1abc34c88e311d2 0xda4511810b0bca 0x1a1404785e50706)) (q (w 0x288c46843698d12 0xc1c11d8369116e 0x1a74344808f03c2 0x35ac48341e182ce) (w 0x179c488423b8bd6 0xc1e2f289070396 0x22e4183833f11a5 0x1a1404788250476))) (q (q (w 0x78434d890b1116 0x40c047423b82ce 0x59c0f0869b1216 0x37c00a81328207) (w 0xca402d808700ee 0x1c644698233049e 0x24242b385030f3a 0x22e418389d10bfe)) (q (w 0x23ac11d810b0206 0x1a740f089171216 0x1a1434486990d36 0x5604785e502ce) (w 0x1f72047c6470ced 0x273c24481038a62 0x1b6432984611402 0x33b40118ae1011a)))) (q (q (q (w 0x43c54940239156 0x15bc21b82a0811b 0x140c28286cd0d96 0x1cf20b3c40b0672) (w 0x290a0f0c1110482 0x151c42c423b84be 0x8e34f80228543 0x2942154c2a90765)) (q (w 0x25ca101c20301ea 0xedc20988771972 0xfe41618b6f0536 0xc1e1c388ab07e6) (w 0xda62dd84110f29 0xc1c5f981f710ed 0xe0e455820310b2 0x10cc21bc7e112d1))) (q (q (w 0xe0c47e83150d46 0x18b431b89730dca 0x80c42c854706d2 0x250c2fb88e5070e) (w 0x25ec2d688ab106e 0x161c00a895d0046 0x13144f9850288f3 0x83443b8811021e)) (q (w 0x159c18381c703ee 0x22ac10188590a8e 0x10cc11b8436860f 0x23f418a8c2f0d46) (w 0x20dc23c88e5060e 0x544ae802312f6 0xfcc15483f8886f 0xecc606839a8553)))))) (q (q (q (q (q (w 0x16b4154838b08c2 0xaa404688fc8553 0x250c5ae85f710ee 0x844011897b1156) (w 0x21da1c5c83712a2 0x7fc47e808d811a 0x29bc1f98b6f014a 0xa410888e5070e)) (q (w 0x8c4bd843712a2 0x232c4ae88ab106e 0x267a0ffc015004a 0x1e744c787031b06) (w 0x2fcc281863b10b2 0x23f443b810f17ba 0x22ac1ce83b3076e 0xe2e697838a886f))) (q (q (w 0x61433c446192a2 0x56e0ad86450172 0x161c2d6862d06d1 0x6161c388ab0406) (w 0x6144a8822d0715 0xaa20c2c943106e 0x10dc6168091027a 0x16b41c1889b11fa)) (q (w 0x80c42c85470ace 0x4f62f286e51156 0x4f44a88d5d08c1 0x22ac2f2818512e6) (w 0x8c4bd4185906e 0x16fa0c2c185045b 0x177a154c4150472 0x6140ff436980a6)))) (q (q (q (w 0x61600a88e512ba 0x16ec11c81a9082d 0x25cc2d6862d0b7a 0xe2e21a85e50bda) (w 0x254409e845b12e5 0x22ac1c588cb1aba 0xd209ec435070e 0x232c2d68cc90466)) (q (w 0x10de21a85e50bda 0x25cc0ad813d12f5 0x23941c38185086e 0x5441b88ab12ba) (w 0x1a0209ec1ff0bca 0xc0c2088aa1099e 0x1a2c2de85bb0d66 0x56e3168c070826))) (q (q (w 0x61644a808914a9 0x1da20ffc6530bb5 0x4f222dc415046a 0x56a09ec01512ce) (w 0x250c30489431156 0x1b942a3838288c3 0xe0e455820310b2 0x25445ae8d2f0119)) (q (w 0x259c01288370706 0xe0e230897311ca 0xd0c1068a110625 0x8dc1d983f107e6) (w 0x30b461780f70fc2 0x14c45f243439156 0x8341f885590626 0x33b46b4820d8422))))) (q (q (q (q (w 0x28044e7848914ce 0xd0c47e838312f6 0x9423088e50406 0xd0e455883712ce) (w 0x22ac2f4815b12e5 0xcfc47243838bca 0xd0c1c188cb08c3 0x250c4558837027a)) (q (w 0x2d7443b4343802a 0x12ae00a88e488f3 0x23f21a1c343070e 0x254411b83070766) (w 0x1a3c1f88a6f064a 0x22ac2098c070606 0x21dc08785c2860f 0x2941ce83b711fa))) (q (q (w 0x29bc69783f316de 0x25cc62389510422 0x29613388ab060e 0x35a460384890419) (w 0x28044e78a6719da 0x99c052897b0d62 0xee2052c8ab0406 0x29446580250bce)) (q (w 0x259c1a1813d11ca 0x2392052c015106e 0x54052813d870e 0x254423a8876814b) (w 0x26e2101c20b03e2 0x275a105c5670dca 0x71c65585670ae6 0xb1c21385dc841b)))) (q (q (q (w 0x18d451d87dd15ba 0x22ac58d861f0aaa 0x7c404643078bee 0x30b452888fd04e2) (w 0x7c645580df1b4a 0x30b441980cf0fb1 0xfcc101820d11fa 0x80e0528129002a)) (q (w 0xfe44a8830710b1 0x21dc1068475129a 0x80c1d983b711fa 0x2942fb85ad1136) (w 0x2c22101c0151156 0xecc4b48b2d00a6 0xc5461786a3046e 0x4a40f8820304e2))) (q (q (w 0x25744a188ab014a 0x2574116801511ca 0x6b44654203802a 0x544a188e50406) (w 0x1ea101c015027a 0x58404c87dd09a2 0x8360cb819d02ca 0xe7447e810b0415)) (q (w 0x22ac5e885d51842 0x3ea0fdc81103f6 0x26b4193816302d2 0x1ad41da831706da) (w 0x19c4352887703f6 0xaec6d241698252 0x18240ad41fb81be 0x82e651833a82b7))))))) (q (q (q (q (q (q (w 0x90c0ad89730c7a 0xe0c45580a50216 0x33d44eb422d802a 0xecc0b483f3038e) (w 0x22ac0ad823712e6 0x29409481f1185e 0x275c58e4169802a 0x5a4263857310ee)) (q (w 0x12ac00a822d11fa 0x1e946dd858c82d3 0x112c6ab81c70d06 0x25cc1d986e507e6) (w 0x30bc2b3815b046e 0x34bc1388951062a 0x22ac052812902d2 0x12ac00a82670b8a))) (q (q (w 0x8b63dd88fc82d3 0x1a841de8c1f1715 0x99c11682bb862a 0xfd443b422d8b8a) (w 0x36940fd89510ad2 0x82a183c55d1156 0x21dc1e186df0c76 0xd0e2ae810b0ad2)) (q (w 0x1d340e487171341 0xe741e1833d10ee 0x2164105863b0dbe 0xc1c1a1895118fa) (w 0xe0c094822d0aba 0xaec47e82430216 0xaec13885c504ce 0x99c255816912f6)))) (q (q (q (w 0x17140528129002a 0x232c0d688e482d3 0x544a1801502d2 0x138446341698406) (w 0x5409e81688393 0x24007877c827b 0x4a40f841698026 0xd4c0858069171a)) (q (w 0x13dc0b389728407 0x266c4c887d109a6 0x1c3c38a87dd0f1a 0x4dc29f854d0e22) (w 0x7ec0ac85a50b52 0x159c2b6895113ae 0x14ac101855d0ae6 0x12ac1c38129086a))) (q (q (w 0x4f40348015125a 0x56605283530216 0x59e2f5838b12b9 0x2c220fdc4130605) (w 0x2574596809104be 0x25440fd8973188e 0xb5c0e38c411a5e 0x8dc1d983f107e6)) (q (w 0x1a413388ab070e 0x7c46178227062a 0x4a40b3815911fa 0x12ac1c3813d014a) (w 0x8cc1904159802a 0x56446580250bca 0x12ac1c3813d086a 0x25720acc01512ce))))) (q (q (q (q (w 0x26620f8c4370bce 0x8c4ae8bd5060e 0x99c094810b06a6 0x2c22011c8e500d2) (w 0x30b43db83c11386 0x7ee4ed83871156 0x940f88a2d12e5 0x7ec47e80231196)) (q (w 0x259c4bd88e5070e 0x4f40528129002a 0x109c0a4402382b2 0xa6c3a781fe814b) (w 0x1044553413d8d3e 0x5401189128293 0x8e2a786c0802b 0x191c14d87dd0d6a))) (q (q (w 0x56652288ab0c92 0x6740b2809d0fb9 0xa6a04ecc51032e 0x14744aa41f18fee) (w 0x14744a441fb928e 0x163c1a58bee8407 0x8b625984cf09ca 0x2922101c2031275)) (q (w 0x6fe2b981bf021e 0x1b5c32581030db9 0x1b0431986311706 0x1a8435888ab1402) (w 0x1a145d58c068207 0x9c6303862d0d06 0xe5215dc63b0ced 0x18b43588a01192a)))) (q (q (q (w 0x9c61388778860f 0xc86359854f0d85 0x23921a1c2c10cf5 0xf246aa427184e2) (w 0xe0e20e830e8697 0xa6a1c5cbb7105d 0xece34586b51892 0x141427f81090245)) (q (w 0x23c0c8412391f2 0xda047c6bb0b36 0x1a2c2dd85bd0352 0xde303862d180e) (w 0x2fa135c5f304d5 0x1a2c0db43b589a2 0x1b143138b52836f 0xee611e8b76876f))) (q (q (w 0x33821e0c3c50fb1 0xf140f843f18d6a 0x1af20f8c6c30c6e 0x13a21fac6350aae) (w 0x335c41744378e7e 0x2be2225c63b0c7a 0x1b9c17483e91852 0x2e3223ac7190b3e)) (q (w 0x9d202ec10900ba 0x16bc66b44ab978e 0xd32262c1150977 0x11dc30d43b98772) (w 0x18f466b88f4898f 0x106464144cf8c76 0x166e5068a288ac3 0x18822e9c1e91955)))))) (q (q (q (q (q (w 0x30a42c6858f08de 0x1d8438987ad026a 0x288436045d58eba 0xdbc1bc86d91112) (w 0x1ac455583eb073a 0x293a2fdc1e90d32 0x17fe47488d90c1a 0x211431b81ef0561)) (q (w 0x277c29f85470d8a 0x1b1c4418cd70c76 0x161c00a88e30dce 0x14fc1db42b18ace) (w 0x235c46e89df0bd2 0x3fc1f5836f0562 0x269c2ea88630ffa 0xfec0f483810d4a))) (q (q (w 0xba446a88df07b6 0x159c00a88e30dce 0xe9c12181888563 0x235c46e88d10bd2) (w 0x208450688811452 0x238c37388d90562 0x92a158c567002a 0xa8c13a827f0bd2)) (q (w 0x1bdc1d4872d09d2 0x42409683e907d6 0x39c17b87610e6e 0x7a40958c8501c2) (w 0x159c00a86e705d2 0x3fc53b87fc8497 0x17a4401886315ea 0x235c46e88d10f8a)))) (q (q (q (w 0x208450688811452 0x236415880df0496 0x1b9c17488d511be 0xac62b3801511c6) (w 0xd54468859b1041 0x2f8c6c943b7869e 0x1ef42e544e98b4a 0x17a408084fd08ea)) (q (w 0x187e5b988da8b37 0x13a6658819109d1 0x17fc1db82b10c3d 0x22d413888d9002a) (w 0x17c4c88a948563 0xa8c3348c410f9a 0x1c3a1dbc28f054e 0x31ea2ffc95b196e))) (q (q (w 0x185a30fc1e900d2 0x225c20e898109ea 0x7a457446178986 0x111420b86908c43) (w 0x1e2fa8223000e 0x2ff41ca80231981 0x194435883f5000e 0x17d42d68ca70ca6)) (q (w 0x1b041f886c4800f 0x1ce423d4023872a 0x1116261861e87e3 0x22b223dc6271a41) (w 0x76c232463184b6 0x249c4ab446580d2 0x258230ec61d1796 0x106420e823d176a))))) (q (q (q (q (w 0xba40f4862116d2 0x19bc205861a8c67 0x18e63bb87d1087e 0x200a322c1ed095d) (w 0x191425d88fb01fe 0x229c00a83db03da 0x2d82322c94f19ae 0x191e1e2829b0636)) (q (w 0x9ba32ec98307c5 0x9be25b84990c7e 0x106421d87511769 0x2a0c3e884ff06d6) (w 0x1fbc3f487eb0e72 0xade17485ed056e 0x14fc3e8847b1355 0x17b427f88970f32))) (q (q (w 0x10d445e86eb0986 0x295c296443b91ba 0xdac46887cd08f7 0xde4431863b079e) (w 0x10ec2ae8569151a 0x17b421a88dd117a 0x1bac26188e90d32 0x126600a843b974a)) (q (w 0x26945ea832f10e5 0x18fe46e843500d2 0x23a431f891b1041 0x18bc217463f91b6) (w 0x8f431a8379176a 0x6445b489ab18a6 0x2084328865303b6 0x16b44228521194e)))) (q (q (q (w 0x18fc00386b90bea 0x10d424c88db1a5e 0x5447182e91106 0xac447486b1116a) (w 0x10ec471400784e2 0x303c3874191802a 0x15745c1876f11a2 0x33f4689865310c6)) (q (w 0x35940348bfd0522 0x1e5c44180151042 0x41438f876e8877 0x1a45fe8cfd10c6) (w 0x220c00a88211aca 0x34bc21d88dd1236 0x23a4003819111b6 0x1e1588271116a))) (q (q (w 0x23445f484af1089 0x1f541d381f50f5a 0x31e463b87fd10c6 0x335c31d8af50f8a) (w 0x220c21a861f1042 0x5437386c705d2 0x161c65e84c30ace 0x302a0c8c8e30bda)) (q (w 0x323a21dca8913ee 0x25b45528047083e 0x1f341d387391322 0x18ec63c8c770fae) (w 0x644125843b19ae 0x1b9c17488d511be 0x32f42618567002a 0x64647185ed0b0e))))))))) (q (q (q (q (q (q (q (q (w 0x31dc3ea83dd153d 0xf7626186e718f2 0x159c65e81910ece 0x238c17485ed0b0e) (w 0x15540114191802a 0x12be39c896c8933 0x16ac60485511b25 0xc6231fc1f90a42)) (q (w 0x4044bf84430b62 0x237c0348bd50212 0x237447185ed11aa 0xdaa18cc435117a) (w 0x2344259852d142e 0xdaa2d8c4490c7e 0x15542d384b3057a 0xc643fe8d6503fa))) (q (q (w 0x218c2d8882115aa 0xa642ae85730ada 0x2e9446b88dd117a 0x9bc0c888db1a5e) (w 0x17b417480070dce 0xac421a88e3116a 0xe6a003c271002a 0x26424741918ca6)) (q (w 0x18d4208855709b6 0xc6648e85a4857b 0x21644088555172d 0x74c0e681d7139a) (w 0xe6e4a88943038e 0x13240f589f907d5 0xaf4361881106de 0x16041778c510c6a)))) (q (q (q (w 0x136e37586b10aba 0x1cdc4c887ad0ac5 0x3722b1c5690e62 0x159c37386630a02) (w 0x53c01985be8a03 0xee2019c07f082a 0x7c45fb83cb0c4e 0x1554342868b0d26)) (q (w 0x187c27e8b1e80ff 0x130c17481e90c42 0x1a8c31843b98dd6 0x5ce29b81728b63) (w 0xdb406d853909dd 0x239206dc31b1562 0xc542194537800e 0x45608d81148a73))) (q (q (w 0x11aa052c5fd0149 0x144c24e446b841e 0x3ae18f80ea893b 0x188a2fec6a118e9) (w 0xc7c08946238dca 0x18c618f8d0c8227 0x2152167c3ff059d 0x88c118463f87fe)) (q (w 0x8c61be8a608447 0x35e205ac00b0169 0x17b460246639a7e 0x19ce69f89c68ce3) (w 0x32aa343c1d9113d 0xff40c746918a1e 0x1a4e18a8d58831f 0x34d2005c00b0161))))) (q (q (q (q (w 0x1ba424540b18ca2 0x1b2e3758acc8917 0x357a210c3ff0841 0x181c0e547018222) (w 0x9e669f82788397 0x3402388c50f134d 0x1b9463b471f8a1e 0x1cb634789588e53)) (q (w 0x2b7a39fc50b1005 0x144444b474f8a16 0x1da628a8bd48ea3 0x2da3bec6e915e9) (w 0x144c04940b7896e 0x6e61a781b88127 0x358220fc41f0e5d 0x1a3c20744b78afa))) (q (q (w 0x8360f7820c881f 0x112020c3fd0081 0xe4c51540459796 0xfe01f863e87fb) (w 0x652005c4690015 0x144462340ed81da 0x24e0828092832b 0x103a1ffc3ff083d)) (q (w 0xe540f8440f87a2 0x1065e5804083e3 0x25dc4a08601149d 0x1cd45724395975e) (w 0xff42fa8a4f0f0a 0x107e18a869b1576 0xd540ed80691881 0x1cbe5e18a9a8c7f)))) (q (q (q (w 0xce23cac59f1479 0x2b844cd8797873a 0x2c1a3ecc55d0e1e 0x182c2d747f380d2) (w 0xff459e81ed0472 0x17d45ad8cd7175e 0x1f645c6460b8d36 0x1fde034810b0fe6)) (q (w 0xff43c283c51311 0x20064598abb071e 0x3ec1e280cf068d 0x2b8c57f8327046e) (w 0x309207dc3150d3a 0xdbc54d8b1f01fe 0x21ec40080fb1007 0x20ec1aa81e90e4e))) (q (q (w 0x32ec4bb888f05d2 0x251c2c28b7512aa 0x1a7400a88b3119e 0x296c0a082229003) (w 0x1b5a111c32f1b42 0x88c406c80f1742 0x297c60f8d23079e 0x3ea111c3150d3a)) (q (w 0x309443d8a9b0932 0x25543b480ff020a 0x20ec1aa863300d2 0x1a743bc89771166) (w 0x2b8c11b86468c67 0x30943a88a9b0e16 0x1e044aa8a730a8e 0x18cc2248539127e)))))) (q (q (q (q (q (w 0x233c400877912ee 0x1a7411189611166 0x2e940038015065e 0x102420c84528c67) (w 0x71c2ae86908c8f 0x2c6c6a085ab0b42 0x1c1438748018aaa 0x1afa40dc58b0e0b)) (q (w 0x138434186771aee 0x206c4aa8b750392 0x183445989770c5a 0x19fc02f853a8d7f) (w 0x2c4c3d88be104fa 0x1c3c38a87191336 0x174c0f4858b0abe 0x90c4b789551976))) (q (q (w 0x17a432f810b069e 0x1c144d0405f85d2 0x1474400885d03b6 0x90c08586bf00be) (w 0x17e4a38015069e 0x14ee1c980f51411 0x251c02f8d6b1075 0x1a4085876880bf)) (q (w 0x1de434281ca8d7f 0x8045a3814c8397 0x14f43d2420181ea 0x20060f185470b22) (w 0x19c40a820110ba 0x32ec2618ad300b6 0x17ac20e824312aa 0x1afc41d81cb12ee)))) (q (q (q (w 0x17c21a8015069e 0x24044778c1a8403 0x169431a8c36902b 0x352240dc6bd0942) (w 0x105c2e086ef0646 0x2ef440d86bb0aa2 0x2e3c40a887b03f2 0x148434186850d12)) (q (w 0x1afc41d82011736 0xd3c02f8435083a 0x258446789010486 0x353a02fc06f002a) (w 0x184c62284d9182a 0x80644386b10d32 0x30542ea89371111 0xba4375866b0aba))) (q (q (w 0x1c9c432820111f6 0x1a64037801503d2 0x162a100c8f7110e 0x544a485d30fb2) (w 0x2ca235dc10b0d32 0x15743878ae11336 0x42c00a85d30b16 0x157431d8c6a8fb3)) (q (w 0x90c08587bb0416 0x253c32682569037 0x206c2ae85e918d6 0x1f6444c86b10f76) (w 0xf4a12bc6990486 0x1f662ae87bb8cd6 0x24ea12bc2570d75 0x222235dc69916ea))))) (q (q (q (q (w 0x15fc1e88c111536 0xd54100457f8b02 0x5447888230566 0x95c40d86ba8403) (w 0x541a78a4f0bca 0x297c527820113da 0x157433588608403 0x542e9872704af)) (q (w 0x230235dc87f0096 0x22dc40f86bb16ea 0x17c34c8201117e 0x8060038ba50c66) (w 0x213240dc3c9155d 0x209629f85471472 0x19ac3b0855d1921 0xe140f1886b07d6))) (q (q (w 0xe4c17486eb109a 0x178409f894106de 0x23c444a834f104a 0x293c4e5852306c6) (w 0x804094891b14be 0x17c3588699002a 0x8060038ba50c66 0x149c47d86070d4d)) (q (w 0x107421a85870c42 0x20ce00a83550252 0x23cc424c57d0cd5 0x1da408288651066) (w 0x1a6400a835500d2 0x1f643a84833910e 0x178409f86eb06fe 0x293c4798c930e42)))) (q (q (q (w 0x221c41988231236 0x1a6400a83db11ea 0x1a643fb47d98d62 0x1fde00a87d9069e) (w 0xfac3b087ad01b1 0xdbc1c9885103c6 0x4fc17486eb0986 0x293c4a485e112b6)) (q (w 0x541a7882f1236 0x20642bf866a81b3 0x18522bfc699103a 0x78c17486eb0986) (w 0x1d4230ac841114e 0x21d42ae88338dd6 0x2a6c16883d1151a 0x18561c9836f0c2a))) (q (q (w 0x210441e83d11535 0x4fc1c986150a8e 0x43c2bf8a4f0bc2 0x161c1af839d1696) (w 0x107400a834f0d32 0x15fe06c82430bd6 0x206230ac3a516c5 0x20f640e882d1092)) (q (w 0x215631d8b4f0a59 0xf445628b250f32 0x4fc3358a9b0aba 0x293c2f0889910da) (w 0x15fc30a883d1236 0x364121841d0bd6 0x1a6400a87d90fee 0x298c42140d980be))))))) (q (q (q (q (q (q (w 0x1aec58b88c103b6 0x12c3588699002a 0x95e1c282568aff 0xe4c42185470ea2) (w 0x1784464813f0dd6 0x207c48d8a4f1182 0x22dc43f841d0afe 0x1a6410080d91186)) (q (w 0x545d2863300be 0x243c355405f800e 0xb3a06cc69d1602 0x30a45b2858f0926) (w 0x1fb438c8a830f5a 0x4fe2b387ef0fd2 0x22ea100c9cd0d55 0xf14437887505d2))) (q (q (w 0x2a6c5718779046e 0xd244c68221073a 0x1c9c38880ff184a 0xc5434e835503d2) (w 0x88600a86e90ace 0x124e6ab87a517d1 0x15fe49d888f105d 0x2a41e28bb10181)) (q (w 0x35ec608898900e2 0x291c1c782bd0642 0x205c31384b30726 0x1fc45f4866906d6) (w 0x355c3be87a50f9a 0x20d42f482e90896 0x1b1c1ed882b103a 0x1de400a86e90ace)))) (q (q (q (w 0x124c42640718d3a 0x1c444788e11282 0x1ba411087790afe 0x1c634e80150ace) (w 0xe3c6c583c51319 0x200a054c8991576 0x213c07d80c183b6 0x253c43682e90152)) (q (w 0xd5409488991976 0x1b12054c69d0ef2 0x155457182218b6e 0x30442644938726) (w 0xba4373849301f6 0x2c0444a886b1282 0xe043bc80a916ea 0x1b1c00a812906aa))) (q (q (w 0x1c410080710d3a 0x17c003869d1642 0x18ec64989de80e3 0x40409f81b719ae) (w 0xd540f4805d0e22 0x23cc41185670dd2 0x17143008b671102 0x277a060c8f1002a)) (q (w 0x2c6c29f822d0576 0xe4c3168a1d18e6 0xe841d483b6827f 0x3741f585450a82) (w 0xba431e85d513be 0x5d409f88fb0bd2 0x1bc1aa81e900ba 0x23dc00a86e90ace))))) (q (q (q (q (w 0x19dc27287fe827f 0x1c6447d86950c5a 0x277c3d8863b099e 0x4fc423854717d2) (w 0x23c41aa81e917d6 0x1ba42b380c111ea 0x2fac6b140c1802a 0x23ca060c0c11046)) (q (w 0x30647880c116e6 0x2ed464180530b5d 0x180434d84270962 0x14c0de413f8b5a) (w 0x11b421580a7176a 0x1acc2a7816509da 0xaf40f7813f1982 0x354a029cb671132))) (q (q (w 0x1574029884f03b6 0x20fc4dc82e91012 0xaa45d78cbb129e 0x18045b3886d0b5a) (w 0xe041d386c707b6 0x3041a7810b0e7e 0xb1c14d413f802a 0xe4c20986810cee)) (q (w 0x213c31684e5060a 0x7940ed894f1012 0x1c5c3f789a11346 0x90c19e874d0e06) (w 0x1cfc1d389491132 0x183400a834f0216 0x4fe060813f16e6 0x2c6c6398c6102d1)))) (q (q (q (w 0x13540b441b783e6 0x201c2ae85a70902 0x2504373883f1372 0x2c6c0f986c5036e) (w 0xe9c4268ba70726 0x1cfc49c838110d6 0x74400a834f0216 0xe9c1a7810b027e)) (q (w 0x140209fc0150182 0x16bc41a81c705d2 0x20642d68cd7175e 0x20b439f80ff021e) (w 0x1a6c3008b671102 0xe9c1a786c707b6 0x1ba454841b7802a 0x1aba0dec3a70ace))) (q (q (w 0x90c0de8201939a 0xd3c3098b41105e 0x30409f81b7002a 0x6f6003805f00e2) (w 0x1b9c2f485670311 0x90c10081898c7a 0xe9c5a0882f106a 0x6dc0de860d002a)) (q (w 0x17c03880c1027e 0x2d0c40541b7800e 0x1cfc365852301fe 0x20bc4ad886f0ace) (w 0x72a0dec3a71292 0xdbc32e422d836e 0x16a42598b8f06d6 0x273449c855d03f2)))))) (q (q (q (q (q (w 0x17a431e81891242 0xe9c5d2893b0486 0x21ac174813f1056 0x8b44a086e701fa) (w 0x1c40608015069e 0x1c60db800700be 0x42c39f82691181 0x3063098b01116e)) (q (w 0x7a438880ff0b39 0x1a745ba88c10ace 0x210a09fc87f0096 0x157428e84a703a2) (w 0x42c39f89b91182 0x1b9c09f88b7074e 0xe0443080c11192 0x2d02060c04b002a))) (q (q (w 0x35ac40f413f8c26 0x1c03888bf0182 0x10d40e5407180be 0x23ec2b384448183) (w 0x1b1c65d835511e6 0x4ec26185fe8313 0x2a42b381e90c3e 0x62434e86ad0bea)) (q (w 0x10d436385271976 0xd541c080690252 0x1ccc07d40a9802a 0x256c45388750ed2) (w 0x11920c4c69d0252 0x21bc68380fb06de 0x6de1aa8129113a 0x8f43bd873916d5)))) (q (q (q (w 0x42463283490886 0x1da42b680ff0202 0x18740db841d0532 0x62417486e7016e) (w 0x2c042f28b210926 0xe04034869d062a 0x304054801506aa 0x169c24f85d88313)) (q (w 0x18d469e857b0caa 0x155424c81f30d8a 0x16b444383931636 0x1f4458885da836f) (w 0x89c38a823d0b7a 0x76c31f813b16d2 0x17d42d681b7108e 0x17b403483550d36))) (q (q (w 0x349c3b841b785d2 0x4040848c650886 0xa643b4863d0ada 0x2dc0db88f5083a) (w 0x219447d85ed0dce 0x304054818911ee 0x541aa838100d2 0x42c17587f28153)) (q (w 0x541aa80a9074e 0xd2465088a48153 0xc5408d83c104f2 0x18ec4ef41899132) (w 0x159c66b81e30a8e 0x1b1c65d894f10ae 0x2a5c0a08346836f 0x1ca457285df073a))))) (q (q (q (q (w 0x335c31d83df1656 0xc5434e86c70ace 0x74635c85ad0bea 0x2644116cd2b0bb1) (w 0xfa406e87590c76 0x21b40e685730756 0xba40e8884f0312 0x149c47081b70bda)) (q (w 0xf6c2fa85ad0d72 0x543638cbb086a 0x65441a42698d3a 0x2de215dc82d105e) (w 0x256c2b381e30a8e 0x1b1c65d894f10ae 0x78c3ca87b0860b 0x21bc4288adb16c2))) (q (q (w 0x32ec26181950876 0x16621a3c3050d8e 0x21b41dbcb6119a6 0xe2c44c82990ae6) (w 0x238418282e9068e 0x32ec18a82690576 0x5436380a90182 0x2cf411c84c484d3)) (q (w 0xa6447a83db1a6e 0x32ec47d88f30ace 0xd1e43280150d8e 0x11962a384cf13bd) (w 0x10ec1a3884703c6 0x23ec2b384c305d2 0x32ec134882311e6 0x2a436380150182)))) (q (q (q (w 0x3fc11e87da84d3 0x2a6c1e28c25068a 0x206407d843b8722 0xe2c24982990ae6) (w 0x30441a86e71642 0xc542248b01103a 0x161c05480150d3a 0x2c233446d84d2)) (q (w 0x15440a88d3d01de 0x2ef42d281150a9a 0x15742b9886503f2 0x181c47d86e70532) (w 0x1a6c29d86af11ea 0x208c5cd85210d12 0x54134846d110e 0x33cc417400b8152))) (q (q (w 0x10d4293882d0706 0xba4225815c84d3 0x20d42b384c30bda 0x1b1c65d83a7105a) (w 0x119e0308cd482bb 0x191443a446d897a 0x1d9c39444818d8e 0x19d40a644a78ace)) (q (w 0x21b452987c10232 0x12042f682e9094e 0x3d459e83fd0472 0x17d434d8435002a) (w 0x1ce45c044818b5a 0x280c31d87ef0bb6 0x31942df82b7044e 0x16b42fa869b0812)))))))) (q (q (q (q (q (w 0x44417485ed04de 0xade1d389b9021a 0x1e341f1817d09ed 0x3743f787e70b3e) (w 0x150c23344b18daa 0x10644ea8d990a92 0xadc258863b0bb2 0xe9c4dc8111021a)) (q (w 0x9bc2d685f50d36 0x319215bc2e90bda 0x1ce44c88d15007a 0xf63eb87cd0e06) (w 0x264468a8ccd18c9 0x10f413f87311336 0x189c113803d1a42 0x17b420485bb0b7e))) (q (q (w 0x131c336403d85d2 0x13dc3c787d10cd2 0xf8c1f4837302fa 0x1d644d786d0887b) (w 0x71c597443d887a 0x167c38183e9067a 0x202402d8b4c88cf 0x119c3bd86710886)) (q (w 0x127c25482c10592 0x8f402b842f04c2 0x18ec2ec85db0832 0xadc2b6803d087a) (w 0x129c4a5886d109e 0x6dc2f682e904de 0x1a6c2fa85ad0902 0xe9c197831f086a)))) (q (q (q (w 0x5743638cbb137a 0x54054800b0182 0x253c1c1895a80af 0x8e403687a284c3) (w 0x3d459e83fd029a 0x2b6c0f18a3e856f 0x202c0fa82b710a2 0x1cfc365886f01fe)) (q (w 0x26f41d383830ace 0x98417486c71976 0x11427b42b7802a 0x31943c687cd087a) (w 0x15b408687b514ae 0x184431e87db0ba2 0x10be121841d0e02 0x9bc30e82b71292))) (q (q (w 0x15c13082e90bda 0x1b1c0608cbb02ba 0x2c1d380a9063e 0x9bc2174057802a) (w 0x20bc2f682e90dce 0xe9c18f8831106a 0x3fc1f889c482bb 0x2b144cc8d750f3a)) (q (w 0xcbc4ad8243083a 0xf8c62d875884c3 0x9861d382610dce 0x2d421f8c61d12c5) (w 0x14fc19c85a109fa 0x33341f88c6509ee 0x26443c68a8b1a2a 0x1d643ad875d1336))))) (q (q (q (w 0x33ea1f8c55d07c6 0x4342e8815518ca 0x107438081f901fe 0x256c43a85c30486) (w 0xfc437386c912c6 0x9842b9856d0ade 0x3bc3c34261874e 0x35d407f8a7d02a2)) (q (w 0x1bb4121841d1696 0xba425f895b041e 0x2e3c2f2836f04c2 0x2e940ae85210d5e) (w 0xe9c02b85870182 0x2a400a800b065e 0x23cc0c4886c8017 0x15e36385670ae6))) (q (q (w 0x5447d88e1036d 0x5043cd87c082bb 0x36ca0a0c31501de 0x226429c81411572) (w 0x133c1ee414191e6 0x17b4174814103a2 0x1ae4293805702ba 0x10d436383db0d36)) (q (w 0x2c1a78d2f0182 0x17ac4ad4057802a 0x238418241418bda 0x2b6a0aec01511f6) (w 0xa6447a88e1155a 0x57400a86c71976 0x313 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,534980711300385830525860579191521970110468),(3,1139547607003365464),(4,119860593524869),(5,42041886134874347538119286711124303892),(7,119860593524871),(9,119860593524883),(10,16979263552),(14,556753465871342746781627295669425434574854),(17,1139531663682060445),(18,11342266472),(19,1116993325049913416),(20,15099961385),(22,66800826099900788803485832),(23,626472622171562579068424790168),(24,108313439240333),(25,574472490507123425440391413893),(26,1044959371787010197),(27,1139547611097268412),(28,59243416400319521383055493),(30,1422324986894276929040636726287500263710298550284350578729),(31,342312608973602825),(32,67798092028711659381631302289832058928),(34,61147084234341282059398067755359272988),(35,188022797180950),(36,421967748591690496642458664394039274651652),(37,11274756136),(38,76775977064509790529798294),(39,122607224676495),(40,67102393575606632236368007),(41,1557204809343132010776290540494960339359919180683978768480),(43,42041886258672281988379724422983262228),(46,28413003640124879285682183),(47,9335173989971681542164),(50,9150301219222755262596),(55,1491011),(56,9335173989969131274260),(57,631425893485978629451082440866),(61,614081131044552415654418989201),(63,1551055369477039965647509340690218122699031938304790290480),(65,1139543211641217188),(70,9150296699125956542519),(71,5132046386949029117393128656445620),(72,1040435979809628310),(73,576514084791640089),(78,5132063710249974631010828966666388),(81,8523413685532104097941),(82,1085494517682479270),(84,5132066178572015943549148855476244),(87,9150485873405151322183),(88,591805161882311353947127013526),(90,68010157747890537482051728),(91,38387564205347879715938312),(92,1148557009375518910),(94,9150598493086273863839),(96,139104932995145),(99,1540279455770402841),(100,68009789024702986265403524),(102,1932058535269662739),(104,18740416487078581047050260),(108,1121523315842146456),(109,75566387139594359240351927),(110,2596462899286320620911296640319520),(117,1033125766064871882756),(118,67103500276667713489936531),(121,544758906216522944908151144581),(125,616550965829964836052338442392),(126,576530577197817887),(129,9408979024653212680375),(131,84628054247701536751951879),(137,16321605477540953080250372),(138,716156463525953590),(144,1135007722082852996),(145,56827072948295309735179298246202957842),(146,9408979020803647021252),(147,76473708490930307397263432),(149,8701470671003929588632694506594325),(152,1148544912062750855),(158,631419546256495266526410383522),(159,136905372541081),(160,1080990361453142057),(164,1139538264241840329),(171,2832539043190788857410946482561153824547602457),(172,626472622171625656952944951453),(173,9335137979321101549730),(174,344405636829372133188144878071036955402294),(179,76473708522462098032762921),(180,981897982156275784),(181,5132046384833039917103665514881186),(183,792320314347832162433081090065),(185,1004404982089474194),(188,6490532024114058090652241221607445),(189,6490688005465923810244328287346709),(191,9076667379610442653856),(192,21269432945554720837013209443140288520),(194,1044928033222500424),(195,547232367410423296172934414472),(196,2821370976906216515077282841076869945362989110),(197,9187518990184724373638),(198,7969898762884168753285),(199,32039854985043498058162180),(200,1148545463831945391),(202,572019281996030025),(205,67405731857672160349945996),(209,136905708413097),(210,905331289389080724),(211,1148557009375109277),(212,139101979844796),(213,42041865872275714446446072066610749462),(214,9335169504518157541545),(217,136904701575337),(220,21270224056100978138143382098443239432),(222,22747295633483000367545991460905379429695290064920),(223,4685869342279451590687),(228,1139543211977023664),(229,139104932995272),(240,3468384233414621208583),(248,626473225859519980254772060317),(253,9372067505057135591496),(255,77078097843478997297914022),(256,1121523857007116312),(257,9187514495925509423176),(258,76473819180408546650243222),(260,8301958157414907936913),(261,33249297426071185527193622),(262,5030582336078359036587660882903185),(265,9335174021312259989657),(267,9335174007567492128880),(268,136902620913833),(269,7416460411876467294344),(270,9408924951217087725728),(272,1139538813594861733),(273,77078356174456670255489192),(274,1139543209023971481),(276,1121523865060425782),(277,160531650748420),(278,846825344590801548933302304856),(279,1139538264241578153),(280,77075699505508196780597405),(285,9150625492690382504068),(291,11437445232199427612719),(292,3800425626741392982023),(293,344386859110597568385082759062444241526805),(295,1139538261221646472),(299,190836766507801031673058572163290983090442333330006056),(300,4722938488405195218966),(305,9335137982618025607325),(306,1035923583082487942),(308,338961284990263853576750995277445501100056),(309,132506990731428),(311,316951037621262698253891739696),(312,139104395624616),(313,1148518522441425049),(316,76775866208404963610247316),(320,9150400296215131504772),(321,136904298635433),(322,21269940062743378814009697915707244561),(324,136902687924377),(327,3910984495092619116572),(330,693275741697817797492331454481),(332,38690312209626244867358793),(333,102266259734690),(335,1148557008704356559),(336,136349911621725),(338,6004316232610902867062874230276100),(340,1044959371854258309),(343,9408839382822892593309),(344,9335173996571569881160),(345,9187455929888497270838),(346,1121520016837476424),(347,23112671042815725691513101034212399056855461453865),(349,72544035688041544814239768),(350,1139523419156750481),(351,61150491679155904760929236365452058632),(357,1135039057156775977),(359,30830486416546749686530052),(362,71937838568131166416920721),(365,140203907670214),(369,1248986025796747394734326425294449235749904430),(370,104913420680715093029532707610243576531535860230761492898795167766),(373,1265545583910117398),(375,1148554259388268703),(379,11693429349792574127018930751070377024992095420437),(380,72845455265533977341075596),(381,8892375574860163776647),(383,9187383865151929393302),(384,9187235209526290743320),(385,1085473625552068770),(387,77078356160951917277864093),(389,1085478022457639057),(390,1139541009127833640),(391,314467903397406372079757353001),(396,631424381738385791055786770592),(398,1182081067942362129716570126092422166918373384),(399,548888),(400,1139540462795194525),(408,190088477424180775484706644178943367639733007486222360),(409,136905037242564),(415,9334957824339279626393),(416,8301904124665948029087),(417,72846562344937562890952871),(419,23112771409780413776506519798341120085701794643998),(421,1148522919883980959),(431,42374274424397844463651590261598249001),(433,9187455922190305001496),(436,74357498236005667501695111),(437,911162558709727164256689332265),(444,1148557009912316094),(445,136904230879328),(446,851279847053607069),(448,38386641692486213363245076),(449,314467903397406373729024794665),(450,38689205310397981835845663),(452,869298643609600157),(453,9187514432703187828760),(454,4685981958111478087702),(455,100617462063261),(458,1121523309264896072),(459,626470505961059931159249887388),(460,76171218831155811610493076),(461,76473708108071006246281247),(470,14093889002891697938463),(473,5132071149981424160061995609325730),(474,62569327476830355533693064),(475,626472922262997010142740078745),(476,18777313052093003125579269323480047636),(479,9334876759546322591906),(480,8523220015354494574742),(482,860288145685758111),(483,2596462900193347130604433499627528),(486,1148544911525994671),(489,631425893670432554441829171358),(490,5152281742740121736583994464714894),(492,1544805049455984734),(494,172882219972599778625873682478959998476336),(495,1108016912255041711),(502,7121289989798019465361),(503,136905372663977),(504,808893027826672458821239990385246263219720816260290256898962084986900),(506,139104999809181),(509,58035154767062789088018457),(510,139100368904339),(511,262470491963675848447982157863),(512,887298196832829572),(513,74356280534697629862477956),(514,950348591616016516),(515,981897982156013608),(519,631424381553846272381607469213),(521,139104395690171),(523,112163609419908),(527,76473745609606134041387134),(528,32040334654432609967423492),(530,12027736546106405347334),(532,812120101089506725772176728089),(534,17281748995341499385625023305551626248),(536,77078245421935184387170482),(537,99517748945029),(539,2576128490155799620174094575067180),(541,23112737889238200814932127521877911941215129632841),(544,1085491218744549509),(546,174243349176587446110611796815724488630292),(548,136904298651801),(549,9187163165677289594904),(550,75262384554053699334561942),(552,140204444623017),(557,127007083274373),(558,15053020595190753755202),(559,1860096053417009177),(560,9335169504516882317465),(562,338951479986621716638755467318056005664797),(565,8302034753246343667857),(566,153825243944825769812522872142641324171270),(567,1842008533156159492),(568,5132058759699407531524040141357188),(570,324020668919094565459398793444552623322336026849067014),(572,9335169446786011217944),(573,124825649627337669183201321),(574,76473745632144475022753961),(576,189339823388930684541862174335795762976064258242322462),(581,9298280502374219653185),(585,9335101963717550973085),(586,140203907670182),(588,1139534412461129885),(589,1148557008301383839),(590,12987084341976315977753),(592,1013430876934627488),(595,5050891957994979986602696081129520),(597,103667455283486031853420552),(599,130870057148278909912129541),(603,5172640919134905387477171482861718),(604,99517749108884),(605,42208039780443430818702850032521175190),(607,1080943079768596521),(613,2271892346101135253292025345753104),(615,9187298273666110709814),(620,626473226634503924777362038946),(621,23295503726826043675810134296388381910831936766000),(627,8892344074404938121361),(628,76472860098346497109917855),(631,14631461010),(651,108203546837467972772610086),(652,68009493665100585403318407),(653,9187564012436163166344),(662,108202919607636518030991401),(663,1878052727834763290),(665,1139538811447320724),(666,631425893485965112055130505375),(667,139100301885528),(668,100617461899397),(669,1139546507558756505),(670,1860043827621445670),(677,9297983256004196859958),(685,1116998272918429737),(688,609136625549358419378934169671),(689,3311834905331156687936238983956703413318860804),(705,628941247145531512119742349454),(706,136905708413129),(709,693275741697858329887904022548),(714,9335178524913900683425),(717,6378228133458794849262609258503692231361671497943108932526086),(719,3547457),(728,8523220018653901873302),(729,139105000104156),(732,1139546511585484969),(737,31133086810830535546822678),(742,14462706763836066160646),(745,240188780625044438854712631316),(746,29322804000469189843177311743502112157948658786324),(747,9187586565073144701154),(750,1071984270166769830),(752,17114800369),(764,9187487447942821576758),(765,435603803933233055696389729024348334194713),(766,77078245444448234050519202),(769,1135000025098764425),(770,76775645023126360302100630),(773,345768926677932154485839736882811762843774),(778,3246942244684616220703),(779,2596428235152164086367764884299797),(781,4021795574921199894572),(783,174240690659733789769587914137205035180052),(784,18777313052093003310069228058712416276),(785,12987079847173117673545),(786,112163609419913),(789,200118431744044),(791,1148541615004549255),(792,1033125767164584837124),(796,38822564643119726362510592003747767508667147354156),(800,572014334193631311),(801,13503584176538181550126),(803,8560262142083442729029),(812,1107986125593821247),(813,131957436235919),(817,815247201408360596),(819,314468810017930061361778638892),(821,77078356160941473192493215),(824,99136086568917154631327761),(825,9076622342513382047892),(826,9076843046387410083975),(831,106390195001530327132381216),(835,38386973837475527985979414),(840,3468240117675245903892),(841,77078356052838589461323934),(842,693275741697817789794676277265),(850,21103786585559532746109741331061571601),(860,16711999704),(863,31132533331943281297399828),(869,279803768798005835247582117905),(875,1148522920622260386),(876,1148557009710866622),(879,140203706269886),(880,1035927980457377815),(886,7969808679346279424133),(887,3246942239736813895702),(888,1769972931565568044),(889,1787965337157812228),(890,1337603177948045350),(891,1823994134176776196),(892,77078356052833091903062164),(893,1540287702308691987),(894,1544805049455853630),(895,67102393539577835217404049),(896,463919144291983367),(897,3547447),(898,1265542285307985942),(899,3350793),(900,14352044320389790793794),(901,139648580722783),(902,8560307173681402249348),(904,3468240105030392397844),(905,3449113),(907,3514649),(908,3547417),(910,314470925933212749247080038431),(911,3468280650621580943380),(912,1121524412534620214),(913,3514655),(914,3547423),(915,29319698045376494552948756),(918,115461676862963292151210078),(919,77078356093369336840077471),(922,1107994922022486151),(924,3547433),(925,14794766178158820032578),(926,3468384233414621184022),(927,572010483352526870),(928,14905446628856175190060),(929,1842030525603495980),(930,2548009),(932,3137847),(935,436884901741387807),(937,3350845),(938,3350847),(939,74356059200793093166407842),(945,8191178623676855869590),(946,3187015),(949,3252585),(950,62870599741582824055120008),(951,84628054292745779295756296),(954,14905446626656816316453),(955,3481929),(956,16712122609),(959,14610298741271156064322),(960,76775976713199329022058550),(961,138548264091780),(962,1143994578694602878),(964,103366375415956),(966,3416405),(969,855784546394038422),(971,1396220891603853334),(975,819735405523927094),(976,8486317494715026243612),(980,1107989974220185750),(982,3514721),(983,7416406362082459566212),(985,9408663735841026490518),(987,1148524020133961878),(988,85772108734599),(989,5172640920948183485987464571953314),(992,1008886589873487968),(994,38387453493345594139607071),(996,98965845491844),(997,1652879341253935148),(999,871548175221081539510446596113),(1000,3481969),(1001,138550680207383),(1005,38387564200844279685627926),(1006,136354073264332),(1007,76472859994752709356101780),(1008,1116993323170717828),(1009,972865490711134341),(1010,1396151622371303455),(1017,693273021061321342365401817108),(1018,725163654659670032),(1020,8560329705973257527462),(1024,21269757558202401531086278295665557533),(1026,16711606441),(1030,9408978993313238917282),(1031,9408978992213727289506),(1034,628933992963136264120027103263),(1037,5172640922157810277370545766154399),(1042,76473782363481587862708296),(1043,1040432131183337631),(1044,1950092727270432790),(1049,34155954870293305429139521),(1055,316939248823444847516824272913),(1060,77078356160943122459934879),(1066,128457186346152573771636777),(1071,8892344075504449691793),(1076,7969898763983680381063),(1086,1148555360644874430),(1088,136904701452441),(1090,115457101755155197662339103),(1092,140204712763580),(1094,99517144924307),(1096,9408663734191759048854),(1097,4685981958111477964862),(1101,1139538264241643693),(1105,77077212197062438848536726),(1108,626470506366937855769185632413),(1112,99517144965267),(1131,1080990366486749295),(1136,1139511323186667673),(1142,435602307131793333694408686265691810431008),(1153,140204713058524),(1154,824258248953725061),(1164,75264155684696198229573766),(1165,140204444491929),(1167,631424380188683624286507966596),(1168,316951037621262706501235490854),(1169,97020134199069293020495908),(1170,9408965508355497320607),(1172,9408663734191356371094),(1173,1044959371787010180),(1175,38689205319407381657157654),(1177,106389641527147772022104089),(1178,100617462030484),(1202,21269615559050744104914387937681342496),(1206,89464347826477860678443013),(1208,59847953106113079178043527),(1216,1540287703919870025),(1218,103366241173677),(1219,846776247090651269),(1220,1121500773102297223),(1221,1013398437112299536),(1222,1121500773102297238),(1223,869294245831483545),(1224,3383639),(1225,84628054292745779295756308),(1227,1544791853705510950),(1228,31133308239319461718728726),(1229,3383607),(1230,1785005566613209172068741805162504),(1232,10330428913095199105044),(1233,14093884491596093202494),(1236,1085473625216491680),(1237,129757137502334),(1238,103366241173637),(1239,3383679),(1240,56826191963905616159858828),(1241,7379521872338403491912),(1242,9187383865152332136581),(1243,2693539922473396920351),(1244,4722938491705273860118),(1245,1121524415354052760),(1246,576530576191184927),(1247,15906275440),(1248,9408960974516347199641),(1250,8302007698110253547656),(1252,8892344075504450134176),(1253,119307280056392),(1254,119303454654488),(1255,140204712886460),(1256,136904298799273),(1257,810732052009254952),(1262,2892087),(1263,316951037510550711913650257952),(1264,139104798777532),(1269,1148518522240098454),(1270,128103305773080),(1271,1139543212446990532),(1272,2892119),(1274,38689205319407381657468960),(1277,9187298296754713722934),(1278,16712081591),(1279,1531277205794488340),(1280,140204713017532),(1281,14093889002891697987639),(1282,2810177),(1283,136905372664009),(1284,135802303979668),(1285,136904298537113),(1286,119309092462664),(1287,67101249760377172994998414),(1289,1139548157295566941),(1290,15053020599040051101762),(1292,136904768684215),(1293,1121515067961434281),(1295,93998705134288352376651808),(1298,262470492037476332793191841836),(1299,33618462934173004803643900236796527154080021610528),(1300,16711876791),(1301,103366241001619),(1304,1148524019664019609),(1305,16913072217),(1306,2576145823432560149658404070277137),(1307,9298240004618700030148),(1308,1139548159443640477),(1309,9335043396581027332258),(1312,105015844151461),(1313,136349240836228),(1315,1139511323186667668),(1317,99517748904069),(1318,8302034751047723458720),(1319,17114800360),(1320,9334921795541790883988),(1323,3383655),(1324,28413003680665524282581014),(1326,1117024657641300033),(1327,17114800344),(1329,1139548159779184797),(1330,8892199941621052342431),(1332,227055460089878),(1334,1139543211976859805),(1335,9335065917328211706009),(1338,316951035850177091200373538848),(1339,65289410566464070132859025),(1340,7969898751338826875025),(1341,11437553318590484504614),(1342,972864940955279495),(1343,8892344063958369992857),(1344,711652310518341665),(1345,3449175),(1346,314470925933316339186476236822),(1347,3468384236713223315478),(1349,3449161),(1350,1148557009711120606),(1351,1724912745901908006),(1352,38690312124035309408542758),(1356,76171182140357687318487176),(1357,1139514621721690274),(1358,7121267467951591915677),(1361,100617461989524),(1362,1540300898059354182),(1364,1139538264241840292),(1365,792320314347832162433081147417),(1369,3514711),(1370,29319698045376496163610646),(1371,257510268587846184557231783972),(1374,138555177115720),(1375,15237582597774652137494),(1376,136904767750198),(1377,21269615559050744104914389037461471264),(1378,1540287703718494281),(1379,136905372393641),(1380,38690312137562603112677408),(1381,1148555905367113890),(1383,3514697),(1384,2695465),(1385,18777313052093003310069228058712522760),(1387,871548175221081539510446325777),(1393,103366375415972),(1395,732891939128536606404528775175),(1397,99136086609449551411879961),(1399,76473118397798976702414980),(1401,555399311443214344427040748572495107866656),(1403,21269940112270350741253668589885849632),(1405,900805692213108757),(1406,1080949679992283157),(1407,103366375415941),(1408,16712007863),(1409,1080969466973855761),(1410,819754092590473241),(1413,1139538264241578148),(1414,3802614655007665157245513259118265942071779348),(1417,3481897),(1419,2582796402137187426324),(1420,864791195288018969),(1421,139102919237789),(1423,21269432945554116374103402128552935444),(1424,16711999671),(1425,11437274090465717960735),(1427,136904768807128),(1432,7379458821943284801608),(1433,316946806011927640380197306390),(1435,16712081624),(1436,138548934877277),(1437,2941225),(1438,1139510222534189209),(1439,9076622340864584360083),(1440,136904768561305),(1442,1139547611097112745),(1444,1139547060267884750),(1447,3481959),(1450,12080840793),(1451,345757128400062670611441887240753705615385),(1452,732894658104866635540917960712),(1454,9335169481422238449688),(1455,1720445434923065375),(1456,9187334333253817720985),(1459,136904701649097),(1460,18777130473263230519975806581998821396),(1462,14093889002891697954875),(1463,139100369068205),(1464,16711876809),(1465,16711950537),(1466,136905708282057),(1470,227055057289238),(1471,869294244757758097),(1473,9408979019151762096290),(1475,819740904289386517),(1476,123314603042287727034376258),(1478,28413003640116082991333384),(1479,1139547609419448501),(1481,38689205310397979553931286),(1482,76473708599011746221981720),(1485,136905708282009),(1486,138555177115760),(1487,77078356138425124323057812),(1490,2040039),(1494,1540287703315718166),(1495,16712081639),(1497,1144019871287582878),(1498,136904701427878),(1500,824258248953766021),(1501,16711876777),(1502,7969808689242353901701),(1503,76473265944715673285705885),(1505,1148557008703971487),(1507,2810153),(1508,37389060829265809130654960225495433358),(1510,4503234731298638596562915014361230),(1515,9076667379610442522774),(1517,846776247694557221),(1518,38690312196112147047440415),(1519,626473225859556014000868442271),(1523,9408965504507206557855),(1524,1585336894332870685),(1525,1121524412534292534),(1526,138001327235220),(1528,2435217931103872655364),(1532,210562785673238),(1533,1148524020133937318),(1535,855784545857036423),(1536,8523251546600475107475),(1537,1144034165945630846),(1539,139105000104124),(1540,9187491980683265704089),(1541,106390194929467784755159071),(1543,1860038329056550937),(1544,981897982155882520),(1545,31133086734252847126446087),(1548,31133086810830535479574550),(1550,1080963976731164695),(1553,14905446628855839596585),(1554,1107986125795221654),(1555,16711491673),(1557,106115557138460),(1560,2150158270771006118223683948429316),(1561,9335043396581295685780),(1562,1720445434923409502),(1565,693273021061321334668216442900),(1568,17281748935912820717339926705188536328),(1569,1720480069606957150),(1570,1148557009375109293),(1571,4685981958111478087753),(1573,13023977846616543993911),(1574,138553096519884),(1575,9335070436322008604836),(1576,1139547059999326365),(1577,9335178522162974015650),(1578,1860020734723022870),(1579,77078356138432821441503394),(1583,1117025213370474697),(1585,1135030815786934473),(1586,32039854985041848588976134),(1590,2941239),(1591,1945625416291958846),(1592,8560329690578685386918),(1596,911162558709727164257830248496),(1599,1080983771162443888),(1600,846779546430898324),(1601,609136625549358428175966994566),(1603,15237289858851003482134),(1605,463919143889330183),(1606,1135039060378656865),(1609,76473782282416794570039350),(1611,136905774579814),(1612,140204444549336),(1613,93997819650028871591690248),(1614,11437274090465717903382),(1615,1116980129031184516),(1619,9408961004756541432034),(1620,122608969900183),(1625,2596462900193347171148377971425312),(1626,846776247694557317),(1627,1860043277463175241),(1629,1144046261780881473),(1631,115457138711699237825658942),(1632,1008926177124515936),(1633,54710092132703402162421800),(1634,21269940117222110898395189689482346528),(1635,9408884439714182586569),(1636,103366241099924),(1637,9076870068535266394183),(1638,1540279455971729415),(1639,77078356138414129206861986),(1640,316951037030921854098539528224),(1643,16712057063),(1645,1148555360108077278),(1646,68010268698602297288630432),(1649,711654513232298005),(1650,8744747577974843482260),(1652,136904768757913),(1653,188022796787734),(1657,136905372786904),(1659,846776247694631045),(1660,9408979023553700946079),(1662,9408979025201894645919),(1663,792320314347832159134479155231),(1665,77077212143019243320033422),(1666,1139534412930850964),(1667,136899667476508),(1668,31434764849904481139367944),(1669,1121479876944658456),(1671,89467041542035768988737574),(1672,1540314092601540681),(1673,1148557008704356527),(1675,8043708269822869651590),(1676,972865490711109768),(1677,1531332181376040980),(1678,76472860026277900706848789),(1680,911162558709718157057434591273),(1682,26599061508388421892227079),(1686,7969808679346682142867),(1687,15100870713),(1688,572010483352526873),(1689,4990062092083231716574319801196566),(1692,1860043276859023382),(1693,38387564200836032140484633),(1694,981897982156128310),(1695,12148039828),(1697,1035947774888738918),(1703,631424986976153428354602909855),(1704,631425893485965107655808901268),(1705,2596309380212937400788362660618260),(1714,98966516727829),(1715,127006747828393),(1717,16711753881),(1718,76776124422288495693996053),(1719,103366375415977),(1723,9335128965523971645602),(1726,1135006622436991110),(1728,138555177107582),(1731,945855709890062768314790953022),(1732,1040432131384664214),(1734,1842008533156143110),(1735,31435871735614796516868121),(1738,4503148070659668846165739286274198),(1742,8302007698110253547668),(1743,8302007711304795758740),(1744,12282257556),(1745,1116993323573371012),(1746,136349912072213),(1748,1144000077460652053),(1749,42207978814357867395904583626981883925),(1750,614083548896214163460795342999),(1751,106393736979086900808130590),(1752,1008892088639291413),(1753,76775866167871466177216660),(1757,9335178537555465085021),(1758,1116971880008917041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22644368315076d 0x6de2b3857311e6 0xeac18a8b6110dd 0xa640c488f5073a) (w 0x15c15d815d036e 0xd3c69780c11976 0x1b1c00a80a90016 0xa640e588c88017)) (q (w 0x10d400a85670dd2 0x3ec21d88c880af 0xe0443081cb0926 0x230422486a9103e) (w 0xc545d288c300ae 0x10d400a88b70d3a 0x2a6005887f0096 0x169c31a84d5080d))) (q (q (w 0xe4c2aa8b1b0d8a 0x2e9402b88c28183 0x2a1418640578016 0x210c1c985550d8a) (w 0x12c0858b1703b6 0x107400a80a9074e 0x15c4608ba51186 0x1b466140fb8016)) (q (w 0x27145de81510ff6 0xfc407f81f905da 0x26f42b685c310c2 0x23241b786e70532) (w 0x179432081cb171e 0x14845cd86af0d12 0x15c46080fb103e 0x2a41d38ba51186)))) (q (q (q (w 0x1c421a800b0096 0x2e00a800700be 0x9202bca4f11d1 0x17e2f28619127a) (w 0x17c47482b51931 0x2c02f805680e3 0x1ad4117829a8153 0x27ea07dc1f10d16)) (q (w 0x19620aec5871602 0x198414d86d50636 0xa1c2c782fd05e2 0x2acc04387a50fda) (w 0x28d428187fd1322 0x1b1c12a860501fe 0x237c01285671106 0x8d44da418991c6))) (q (q (w 0x11345ff811f0f92 0x3ec14883cb049a 0x4145fc40fb9106 0x211208fc567110a) (w 0x47c2a3886301f6 0x237446b89df0a7e 0x2b1c34e88e30312 0x23442b386e903d2)) (q (w 0x17c0ae88db11b2 0x283450d40fb802a 0x3ec41088d911a2 0x321a07dc0a90016) (w 0x268458b870f0b92 0x9446e84e9038e 0x23644318b670a3a 0x1cfc1c088db11be))))) (q (q (q (q (w 0x541d3810b06a2 0x3fc3fa82fe823f 0x1eb42818be90f9e 0x2f743f487ed1506) (w 0x159c47188d70daa 0x283444083ef1976 0x208446c8a0b13a6 0x1b1c07d83a7023e)) (q (w 0x2c13380150152 0x293c40289008153 0xe4c6b740fb80be 0x24bc2a38857023f) (w 0x2ebc47d860501fe 0x171c56441b7949e 0x9464981d193be 0x68c56088f70d06))) (q (q (w 0x543748567158e 0x215c2a381d0845f 0x258c4ad8025023e 0x1ba42b381b711f6) (w 0x9208fc22f002a 0x163c61a86d50cc2 0x264455987a50fda 0xd1407f839d0a06)) (q (w 0x159c18a82550c0a 0x1e7c03b824e836f 0x7461c983fd130e 0x6dc0e88465108d) (w 0x1ba42b38a4f0d36 0x1eba0e8c22f002a 0x93c03b808116ae 0x23d431e89df0a8e)))) (q (q (q (w 0x293c08f81d11602 0x540f486e90ace 0x23c42938a18823f 0x74408f85f883a3) (w 0x17c0ae812901f6 0x47e580882281f7 0x57608f8185067d 0x26cc6d9814b049d)) (q (w 0x20ac5dc869d1432 0x3ec0ae889511e2 0x2c054805f149e 0x5762e4833a81f7) (w 0x616527839512c2 0x1dac0ae82670be1 0x614375867f0efe 0x1c3c38c899b0f62))) (q (q (w 0x7a42c58b170d22 0xcbc037810b06a2 0x25544b7802501f6 0x17c527894713a2) (w 0x20ea0aec00b002a 0x293c4a3815d1682 0x55a0aec00b00be 0x32ec12780770102)) (q (w 0x17c52789d1168a 0x42c00a873f065e 0x20419841578432 0x93c043808900ee) (w 0x1ba42c3805f149e 0x22c45984185802a 0x17c0c2882b049e 0xcbc0ae81570402)))))) (q (q (q (q (q (w 0x2c02f80a901f6 0x13408e818a8153 0x2c3078056809b 0x11f4179868080af) (w 0x1db42cb81c281f7 0x176c33a805505a2 0x9440558919176a 0x1560fe85ad0d36)) (q (w 0xfbc11485e711f5 0x72c47d41579432 0x945808ac10bce 0x2c0447b415d886a) (w 0x22a41cb415d82ba 0x23e4418b27011e 0xda0c2c10b0b85 0x23e4df88e3011e))) (q (q (w 0x34cc381863b18dd 0x16b404786e70672 0x236c0c288dd0d36 0x42c1a883a707f6) (w 0x10d41ed815d065e 0x85a047c0150c1e 0x34026415d886a 0x179c46e800d8316)) (q (w 0x55c293815d009b 0x234436384350c1e 0x574290811e82bb 0x47e047860f02ae) (w 0x252c0068c4712ad 0x23dc563844912c6 0x10d408f80251062 0x20d2006c08f0d8e)))) (q (q (q (w 0x6cc1f7882f0bce 0x238a08fc4350a4e 0x12ea0abc4350396 0x2fa407f815d8fea) (w 0x2a0c3d680470f9e 0x1b5443187e90fda 0x237466b863b17ba 0x1b1c1ed8567030b)) (q (w 0x1b9c32f83a7065e 0x47c0ab85e711b6 0x15c00a800d011e 0x92006c00b0152) (w 0x36005800d11be 0x23c0068ce91041 0x2c054860f00ae 0x15e1a885d2801b))) (q (q (w 0x2a421a82190019 0x18344a3400b8016 0x23e5b9882a801b 0x236a054cb550015) (w 0x2364306850b19d2 0x2a6005850d0152 0x142c416850d011d 0x24e208fc00b0a1e)) (q (w 0x142c286850916e2 0x1d620c5cb7302af 0x24841f184f908f6 0xdbc31e86e705d2) (w 0x90c0e58b8f1282 0x251c478893b074e 0x297c286818b117e 0x1aac34d84491a5e))))) (q (q (q (q (w 0x14240ab86af0bca 0x2dcc10989068317 0x2a408f81570316 0x14245dd800b0a1a) (w 0x195c3ee400b8016 0x59436181f10c6a 0x22ac0e181c50306 0x2a63588925079e)) (q (w 0x47e341868f0699 0x314205ec5770179 0x60e455890304c6 0xbbc26d82bd1b79) (w 0x6ce00588e48317 0xecc1e280db0535 0x1a8c2d8889b1536 0x2b220e2c3150b5a))) (q (q (w 0xd0a100c9ff0c8e 0xf1414d811f059a 0x1b0c34586b51136 0xc8462f82010a7e) (w 0x6cc00588ab0726 0x182431680150dd2 0x1c6434a88108427 0x2fa410087b109ca)) (q (w 0x2c3410988590a8e 0x1ba42b388fd0c12 0xd541c0887703d2 0x712100c00b002a) (w 0x2604109c95d0be6 0x1a409d870f1322 0x6cc45582011286 0x21dc0f4856711fa)))) (q (q (q (w 0x2c00a83550702 0xdcc23a87b08277 0x8061aa81e917d2 0x47c4ae8dbb1965) (w 0x1ec14d82c10b62 0x2b40dd816102c6 0x22ac15e87dd09a2 0x47e58d81ef062a)) (q (w 0xa7408f84451285 0xea41008859051e 0xfac408839d06ae 0xba435285d507d2) (w 0x3fc080813b12e6 0xe0402e871110ee 0x20dc29481e906aa 0x23f40d9892d12ce))) (q (q (w 0x25ec4a886e90ace 0x27ba08fc0150016 0x18f44a189730c12 0x244342895d1302) (w 0x1b4c204839d0f52 0x1e344c889af13fe 0x24bc3d387a501fe 0x151c0f18be913be)) (q (w 0x159c0d988e110b2 0x54005897b0dd2 0x58e21a80268277 0x2bc1c982a11591) (w 0x1ba411989351ade 0x4ec41b81e912f6 0x58c0d980150016 0x254409d811f1196))))))) (q (q (q (q (q (q (w 0x2be00588fd0366 0x76c43b802f10b1 0x226a017c83703a6 0x104c603829b0d16) (w 0x182433b82c71536 0x138408fc1c90c5a 0x2bc0d9800b1156 0x232c6978c3a8277)) (q (w 0x7be41b802f02c7 0xd244d680ef0475 0x36243518a9b04f2 0x140c56280ff12ba) (w 0x84a100c3151156 0x22ac2818ac501fe 0x1bec09184428427 0x48e034841d0bd6))) (q (q (w 0x8e42f98da30389 0x15b4091895d04d6 0x21dc4c887770426 0x7bc1c0870f0e2a) (w 0x24b44b388cb1a5e 0x25ec0d980151156 0x4ec4a180af11fa 0x48e00588370c5a)) (q (w 0x35bc041816b1691 0x812041c8ab0466 0xc546038325046e 0x19f4520879282d7) (w 0x1f742e084d30c9e 0x16cc2a8854d082e 0xe4461282050d0a 0x1f840b58a9b06fe)))) (q (q (q (w 0x18b404181230a72 0x23f40d988ab0276 0x36a041c0af0016 0x2a6c1e2829b0d6a) (w 0xc542d685b11136 0xa9c33441238bee 0x11d43e8813b87d6 0x1b3c3f787eb0b3e)) (q (w 0x48c4ae863d0bd2 0x259c38880ff0202 0xba437388ab125a 0xe0443b808312e6) (w 0x232c02e897b002a 0x23f421a80271a5e 0x2c41b80af0366 0xf1437f8d9480bb))) (q (q (w 0x226c22785c08203 0x1fc08082370c6e 0x48c4ae863d0bd2 0x2f42d183931156) (w 0x1fe2aa84e3057a 0xe4c03f8cf71b45 0x76c0f288591022 0xba43738315038e)) (q (w 0x167c3e6813a80ff 0x166c2e587bd14ae 0x304c17486e709fa 0x10da080c5e90c7a) (w 0x19a41f48477054e 0x1c5c3e8876106d6 0x40409a8b1f0e2a 0xba4373863d0bd2))))) (q (q (q (q (w 0x368a080c56d0ade 0x16b42fb81230552 0x1fc02e810112ba 0x232c697838110ee) (w 0x24b44b38435004e 0x25ec0d980151156 0x20c4b980af11fa 0x23b202ec00b106e)) (q (w 0x2da407f8761047a 0x58c17487110e2e 0x24d203fc8cb1a5e 0x1a8c03f82330146) (w 0xc5414c895d0b5a 0x1fe4a1897b0dce 0xa8c1b584bd0ccd 0xfac1d083a90d9a))) (q (q (w 0x31043e8876107d2 0x1a42f687150e2e 0x232c697816305d2 0x28e373892d12ce) (w 0x179c54d882712b9 0x21dc05180251ade 0x22ac4b3807f0ae6 0x23f418a897b002a)) (q (w 0x20c4b980af0366 0x2c02e8943106e 0x3fc2d8849880ff 0x22ac14c8b8d12ba) (w 0x20c4b986e7062a 0x34bc0e9887712f6 0x35bc4658069015e 0x1fc0ed88590726)))) (q (q (q (w 0x250c0d988fd002a 0x28e005883700ba 0x2f7c0f880ab0381 0x137c3ee86b302ca) (w 0x28c2ae85a309aa 0x21dc42c88110aaa 0x71c0e981db03ca 0x20dc02e852b00fe)) (q (w 0x23f40d980151156 0xa0202ec0af0016 0x7e46cf87e310d2 0x8b203fc51f0236) (w 0x26442d685f70d46 0x18ec31e875912ba 0x34bc17480dd07d2 0x25cc37380271196))) (q (q (w 0x25ec1d584350106 0x2bc03f8877039a 0x23f402e88e110b2 0x15cc00a800b0366) (w 0x25ec0d9807f10ee 0x174057800b11fa 0x3bc12f84048147 0x1cb413c83490d2e)) (q (w 0x1a8c29c85ad0fc2 0xa64559895d0fda 0xc541ed88ab0402 0x5404189730dce) (w 0x6cc47e805d12f6 0x20e00580a31286 0x290c11b83c500a1 0xc9419389ad01de)))))) (q (q (q (q (q (w 0x46c0fc87631536 0x20c2ae857310ee 0x23f418a80af00ba 0x2c4bd81b31156) (w 0x26e40178a5c80a3 0x25441d381b30d22 0xd444bd810b0e7e 0x2c0288015106e)) (q (w 0x20e1a88d5280bb 0xe9c0d9802f01a1 0x25ec085873f12a2 0x14400a883706a2) (w 0x97463840a38016 0x226c52183110856 0x2be2d685f70552 0x90c31e85e90415))) (q (q (w 0x28ac03d80af12ba 0x20440ed84e310b2 0x232c174883f0106 0xe0443b83a707b6) (w 0x6ac1a8873f12a2 0x5405189730dce 0x20dc08581b312f6 0x6ac0d680510016)) (q (w 0x42c05189730dce 0x5402881b3106e 0x65a03dc00b12f6 0xe4c079851900ca) (w 0x7e428f80f50aaa 0xa5c1618bc88147 0x2fc156831108d6 0x290c05380c5005a)))) (q (q (q (w 0x29dc27180ef01ee 0x2be0fc851f010a 0x29440882bd0fb9 0x90c2cf895d02de) (w 0x280c54887ef047a 0x156c1d383930642 0x22ac0d9833f1196 0xf6c028832f00f6)) (q (w 0x25ec37485670c5a 0x2fa2079c0150016 0x1ba407988591896 0x2c4bd80150ace) (w 0x2d7404640f380a2 0x4a421a897b01e6 0x6cc19f88cb0ab6 0xcbc005807b1156))) (q (q (w 0x23600a83db00a2 0x2c6c15e80b10fb9 0x17dc20c88590bba 0x1eb44ae84ff17d2) (w 0x1fb411e82431506 0x7d45018a910fd2 0x1cfc36580ff1022 0x21dc1d389510ace)) (q (w 0x2344b986e701fa 0x6cc19f88cb0ab6 0xf6c197807b1156 0x2c028897b002a) (w 0x26c66e800881e7 0x65c64f81b102ca 0x15541c980a3033a 0x260fc851f01ea))))) (q (q (q (q (w 0x10442a884d7091d 0x290c05a80130c6a 0xcc213842b013e 0x16b42fb85dd1136) (w 0x1b4411e895d0c76 0x266c4d783371346 0x20440ef83e90eb2 0xcbc2ad83a7015e)) (q (w 0x25cc17486e707b6 0x147c455833f1196 0x36b4004885903f2 0x21dc079851f03f2) (w 0x2344b986e701fa 0x5402881b300f6 0x562019c00b12f6 0x16b41c985dd1136))) (q (q (w 0x10644ae88590be6 0x1eb427f8ac517d2 0x1fa43f6823d1506 0xe9c0d98a031522) (w 0x1ba4019894300a2 0x25ec4a88567002a 0x894465407b8016 0x1440d9807b069e)) (q (w 0x25442b3805d002a 0xcaa03dc00b12f6 0x3d41c985df0442 0x36ec42c86830d1e) (w 0x188c5f484190a7e 0x16b454187ad09fe 0x280c11e87e90fda 0x17437481b31522)))) (q (q (q (w 0x25cc449895d0ace 0x1441d3895100f6 0x25ec0198943002a 0x2aa4312408d8016) (w 0x8cc04dcd67049e 0x232c01285e50b5a 0x224c4ae808d069e 0x259c4a8807b12e6)) (q (w 0x5402883a70366 0x2c019894312f6 0xbc08580d080f7 0x1441d381b3106e) (w 0x1ec005897b002a 0x19dc3248a9a805f 0x8e420b84dd0352 0x17cc2d6826b0b76))) (q (q (w 0x31b42e7408d8c5a 0x17ac1218337013f 0x234465895d083a 0x22ac4b9802f044a) (w 0x5402883a70366 0x2c019894312f6 0xd643ba402f80f6 0x10e429786f704fe)) (q (w 0x28e279840d18ca 0x58404a89711485 0x216407a8197033a 0x19c429f817d1022) (w 0xdbc20c80a309ee 0x2a2c1f483e309fe 0x167c39c878d1506 0x1f9c3f4823d047e)))))))) (q (q (q (q (q (q (q (w 0x7e407f810d0fde 0x26e40f08a031522 0x6cc496896700ba 0x26f443b807b074e) (w 0x1b9c174826f00a2 0x250c01785ed002a 0x176005897b0066 0xfa41f1817d0089)) (q (w 0x1f443ac804589ee 0x1d1c3a5899b0f1a 0x10fc23684428147 0x1f5402240b58bda) (w 0x1dcc567859f0f1a 0x13f463280b50ef6 0xba42f6810d0222 0x5dc1ac815e808b))) (q (q (w 0xf8c39d80cd0e36 0x1d642058c6507d2 0x34943a6899b0146 0x1742b680450672) (w 0x259c2f682e904de 0x1ec2c383a7125a 0x5401786e7137a 0x25ec019894300a2)) (q (w 0x16b404d40458016 0x8cc2f285e712ba 0x114465802500bb 0x250c0d98967005e) (w 0x2bba017c00b0066 0x93c2d68d6700fa 0x25cc2f3895d0466 0x20dc01285e5044a)))) (q (q (q (w 0x1ec01783511a5e 0x259c02880331286 0xbe0d980150016 0x22ac0818c571705) (w 0xc8c6a84033988a 0x1a143168c070b7a 0x136462282ef1a9e 0x1ac445585e5008b)) (q (w 0x23f43a7801480a3 0x2c0d9802f0066 0x43c52c801480f7 0x23f44a1805110ee) (w 0x2c0d9802f0066 0x1e3429f8d1a80fb 0x2c8c3a38903024a 0x157466d895d0486))) (q (q (w 0x54028887700fa 0xbc01988fd0d62 0x14600589430366 0x1ac445586090089) (w 0x1ec03ec877008b 0x250c0d9802f12e6 0x42c23c409b8016 0x1f9403e40a3821e)) (q (w 0x28c281879d0e06 0xcc47e80150136 0x250c0d9802f12e6 0x43c03e409b8016) (w 0x250c0d9803311fa 0x1b7a03ec00b005e 0x82c43b863b0696 0x23f462288ab0ad2))))) (q (q (q (q (w 0x336c4ae81b30066 0x2c01786b10aba 0x1160228942819b 0x14fc27b840914fd) (w 0x268441b89cd0b42 0x1d3420c878d0e2e 0xe6c59186150e8e 0x2544270804510ee)) (q (w 0x2574121807d019a 0x14404d855d19b6 0x23f435880151286 0x6cc01789730066) (w 0x1cbc4ae40518016 0x1f645585eb02ce 0x1ac45e1881b0171 0x90c4cb8ac4819b))) (q (q (w 0x1f4066895d083a 0xbc01988fd1156 0x257203ec00b0366 0x1ec4cc8951011a) (w 0x22ac03e8877021e 0x6cc017803311fa 0x301a03dc4350016 0x90c30a88770a6a)) (q (w 0x157466d895d083a 0x54455805100f6 0x25cc01988fd0d62 0x14600581b3005e) (w 0x6cc017804512e5 0x327443b40458016 0x15a4039895080f7 0x250c04d804510ee)))) (q (q (q (w 0x6cc01789731156 0x11600580511196 0x353a039c225106d 0x311435882ef0b72) (w 0x1ca03ec8ab199e 0x5403e88770e3e 0xbc4b980511196 0x26da04dc00b0366)) (q (w 0x157466d895d083a 0x11403e88770136 0xcc47e80511196 0x6cc00a800b12e6) (w 0x2612022c02f0d62 0x1a8461287b31536 0x22ac47e8051862a 0x3fc01781b30016))) (q (q (w 0x2cc1e88bcc80fb 0x59431b87dd0462 0x1b0c45180ed091a 0x7b40c5819d032e) (w 0x151c42c80f50726 0x26e35888ab0a7e 0xf2418b816d06d9 0x2f9c54d829b0167)) (q (w 0x226c0a482ef0fba 0x17a44ae85ad198e 0x33635888ab0bca 0x13dc19a803f04f9) (w 0x167c39c878d07d2 0x27d42c687b10f4e 0x62c239885903c6 0x1bac08682e905de)))))) (q (q (q (q (q (w 0x33400a80ff0136 0x43c43b810b106e 0x2c0d9802f008a 0xa6c05987dc807f) (w 0x331c44d81491536 0x22ac2fb85ad17ce 0x6c02440b38d62 0x9f413b839f06e6)) (q (w 0x1ce41f483eb048e 0x16343d8859f0e06 0xa3a024c24303c6 0x91c13b839f0546) (w 0x1c0c39c83e907d6 0x90c2c687b10b3e 0x13440c38a0e81a3 0x2140f68c51015a))) (q (q (w 0xc441628d0281db 0x3b4361820d0c6e 0x7b406881eb1022 0x12442c80f50726) (w 0x33401f80b312ba 0xf6c49689670136 0xba432f86b10366 0x21dc08680ff1196)) (q (w 0x1bac0858837021e 0xbc4a1807d0146 0xfe00a80450016 0x1f3427b801d0081) (w 0x295c38187390f1a 0x90c2e787bd0f6a 0x26c06680b312ba 0x157427e85650abe)))) (q (q (q (w 0x20dc05186eb007e 0x43c085811110ee 0x6cc49680ff00fa 0x232c1748943005e) (w 0x7602280150016 0x1d4c1d8828b06e9 0x151c2a08b890eaa 0xfe1ab858d0b1e)) (q (w 0xa2c31580cd0cd1 0x18ec3aa87c30762 0x157c492845d0e12 0xd5c01f855d0aca) (w 0x1d843d88aab0cfe 0x1c5c38c8b1f0fa2 0x7a409a86eb0e2a 0x9cc24d883712a2))) (q (q (w 0x6cc4968967033e 0xba401786b10d8e 0x2c47e8045002a 0x2c38f8836807f) (w 0x8dc3d9407d802a 0x14e440787e1064a 0xc5400588ab00fa 0x1b7203ec02f0366)) (q (w 0x21dc03e855d101a 0x23f4350803f00fb 0xbc35881b31156 0x7400588cb1286) (w 0x18d42078230807f 0x8e43618ce50656 0x327c1c981ed01ea 0x14fc2a3809b10b2))))) (q (q (q (q (w 0x257204dc6b11156 0x3b612180d18166 0x78c42c873d0316 0xbc0d9809b125e) (w 0x15c41b80450dd6 0x21da079c00b002a 0x1e742cf80f319fe 0x1bac174800b0a06)) (q (w 0x9da079c015008a 0x2f9c4ae82430bd2 0xdcc15188590462 0x1ec433f8a25053a) (w 0x1c641cf83a31626 0x162c0418b1f0e2a 0x22ac496896703d2 0x19fa041c6eb05d2))) (q (q (w 0x1c1c0c7806b03d6 0x9f413b80410036 0x2c4c3e887ad09ee 0x1d1c3a5874d0f1a) (w 0x2574121833b0492 0x20dc066809b0166 0x15942af88770106 0x1bac079855d0ad2)) (q (w 0xbc35881b312ce 0x2c46582e91286 0xfc00e8045002a 0x1ae0ed81348037) (w 0x1c640358b5d00f5 0x54281879d0e06 0x298c42c803f003a 0xbc00d89510d62)))) (q (q (q (w 0xcea066c00b0366 0x1ac387899b01da 0x232c4a1801516ba 0x298c42c803f003a) (w 0xbc00d89510d62 0x3342ae800b0366 0x20dc175899281db 0x1732080c3a501e7)) (q (w 0x904121823f0de2 0x2c8c282837106e6 0x167c381899107c2 0x40e1d287910f16) (w 0x16a42db81470df1 0x1024266845308aa 0x15342a884f70fba 0xdbc4e78a010a7e))) (q (q (w 0x1d6428283e10832 0xce43a6899b1566 0xe6c08089cb0206 0x3b443b83a50ae2) (w 0x298c42c80cd0aba 0xfc197801b12a2 0x259c46582e9003a 0xbc35881b3002a)) (q (w 0x6e0058943008a 0x42c00ec33f106d 0x9c47e89431156 0x7201fc00b0366) (w 0x23f44a188ab00ae 0x2c0d98015004e 0x172438240578036 0x25740f4858b162e))))))) (q (q (q (q (q (q (w 0x21dc19f80b3106e 0x22ac02b855d0ad2 0x9401388fd1286 0x6cc0178967002a) (w 0x15e00d803f0016 0x1e7438c806b0039 0x544a188ab0a06 0x298c42c801b007e)) (q (w 0xbc02b89510d62 0x342066c00b0366 0x1c3c4cd833b0b92 0x2d740ed806b162e) (w 0x9401388fd1286 0x6c01f8967002a 0x25443588a6310b2 0x2c0d9802f00ae))) (q (q (w 0xcfa02bc0cd0aba 0x21dc1d280f31156 0x9c47e803f00ae 0x5400589430036) (w 0xefc3d9401b8366 0xfe35088ab184a 0x3fc01781b30016 0x106c3e5864280af)) (q (w 0x3484153839f0746 0xfa44c084ff18f2 0x167c4c887d107d6 0x163c3d887a50f56) (w 0x130c37582e90bda 0x2ec1778a0e80d7 0x290c4d881610132 0x3d40a7806d00f2)))) (q (q (q (w 0x7ac42c88110726 0xfaa036c1c703c6 0x167c3ea87ab144e 0x2d43bd8acf0eee) (w 0x13f42b2855f18ca 0x130c292806d00d6 0x24b44b385870dd6 0x17b421a86b10d8e)) (q (w 0x43407f801505d2 0x20dc08788770222 0x12dc4a840bb8216 0x42c43b88370176) (w 0x3fc02b88fd021e 0xbc0d9800b1156 0x15e00d80450cbe 0x1f441ff861b057d))) (q (q (w 0x1c5420582a31626 0x15942af842d1882 0x1a409a862116d2 0x17b40f4861f0772) (w 0x33626186eb05d2 0xfe01f85390fc1 0x24b44b380cd106e 0x11401781b3002a)) (q (w 0x2c47e80570036 0x254424d807c819b 0x22ac47e86a1019a 0x232c01786b10366) (w 0x20c43b407d8016 0x1c9c2ae85650abe 0x20e26186eb0c3e 0x34842c483931425))))) (q (q (q (q (w 0x78c3e887a510b2 0x140c03587991322 0x5437585ed12ce 0xe8c3a140cd8986) (w 0x27fc02082a7073e 0x1e343e883eb07d2 0x1ec43d387ab0b3e 0x106375859115ee)) (q (w 0x2f9c3e68d3912b9 0x339431382310cde 0xe4c07a81ed0d86 0xa84068c6b11156) (w 0x130c00a86eb0a7e 0x1b8c3448cb481db 0x2b40d780bf0946 0x1e404a8c510326))) (q (q (w 0x327c1c980f501a2 0x7ac03688591022 0x3b402081c703c6 0x15a42b2855f10ee) (w 0x20c41b80cd0aba 0x161c37584c30a4a 0x1ac436381b312ce 0x6c2f68435005e)) (q (w 0x15c022801505d2 0x10603e800b1196 0x1c0c34f884900f5 0x140c4cc879d12ba) (w 0x15c00a801b1156 0x1044a8807d1196 0x1b600581b3005e 0x266c34f87970db9)))) (q (q (q (w 0x1fcc35f870f12ba 0x1f446580570036 0x1574005802f0d62 0x10cc64f407980da) (w 0x22ac42484b70d12 0x20e62a875880f7 0x257420e82430c29 0x15342a887dd053e)) (q (w 0x20c1f0836f139e 0x1ec43b83a5039a 0x1b42ae8079106e 0x1044a88a6310b2) (w 0x232c174805700fa 0x1ac40d980150016 0x6c022865f005e 0x4f41bf8c808083))) (q (q (w 0x8cc2d68b0b006a 0x942f285e712ba 0x11400d84350082 0x6cc00588ab12ce) (w 0x1442ad401b805e 0xf6c00588ab1196 0x6c01781b3002a 0x20dc21987e08083)) (q (w 0x1042ad8355062a 0x541ed800b1196 0x1ca020c01b0366 0x25cc01988fd06a2) (w 0x23f41a8801c808b 0x6cc4558943004e 0x2c00a80410036 0x9e21a805c803b)))))) (q (q (q (q (q (w 0x104012801d008a 0x540d9802f0036 0x19da00dc00b12ce 0x18b40e4816b1aee) (w 0x138405188fd0c12 0x250c28589511156 0x6c07f800b0a1a 0x26bc501401d8366)) (q (w 0xe9c0ef83e90eb2 0x2bc47e88591022 0x143c41b807f0012 0x2544697850d1286) (w 0x13ec07f83db0a16 0x25ec37381b30036 0x232c00e897305d2 0x3dc11d40098016))) (q (q (w 0x1a8c6d9834901de 0x73406e863d12ba 0x23f418a88e110b2 0x2443b83ab021e) (w 0x744b986e705d2 0x22ac07f84fb0366 0x34bc465850f106e 0x25ec00d850b12a2)) (q (w 0x12b45a440098016 0x83c42f84e7018a 0xb5c1738811010a 0x47c0d9401d89c2) (w 0x142c4a888ab09c2 0x2c00d850d1286 0xce43a48a02805f 0x20dc03f88fd074e)))) (q (q (q (w 0x250c28589510a1e 0x2c4bd801b0a1a 0x17dc66585068083 0x25744c886a30b5a) (w 0xfa431d863d0eb2 0x238442c81cd01ba 0x1164bd83ab0dce 0x25c2da8297177d)) (q (w 0x115422c80d502e6 0x11ac0cb819d029e 0x155407a808509c6 0x7340eb88591022) (w 0xfa420c836f038e 0x1bf43ac850707c6 0xeac02288fd157e 0x1424455804110ee))) (q (q (w 0x142c4a8850f106e 0x1b9c00d850d1286 0x11e2020c00b12f6 0x1434287850b0ae6) (w 0x6cc020800b0036 0x24017897305d2 0x142c4a88d2f1196 0x26005897b0036)) (q (w 0xb40aa804f0b51 0xc4c51d807509c6 0x3bc0ad82c31486 0x29440c68b6f07e6) (w 0x8444728a6f070e 0x142445580091226 0x142c4a8850f106e 0x2c00d850d1286))))) (q (q (q (q (w 0xb625083188013 0xb45a485791499 0xb64a88943172a 0x2c4c13b82270649) (w 0x90c2f48b230e96 0x1a4c5a4829f12ba 0x301c2ca89cf12e6 0x204417388770d62)) (q (w 0x23f41088913041e 0x17dc0ff402f807e 0x90c4ae869f0b5a 0x1d644cd8b23047a) (w 0xdbc54d804187c2 0xfc47e83a5005e 0x204448982e70366 0xb40e3820f0422))) (q (q (w 0x34bc0048b5d10ee 0x20dc28488ab1196 0x250c28589510a1e 0x26005801b0a1a) (w 0x20dc455833f0365 0x6c28689430a1e 0xbda004c0090016 0x212c429884306aa)) (q (w 0x546b680e510ae 0x24ba005c0df148e 0x20ec40b85670a8e 0x2e06f8a470016) (w 0x2c0f181e9102d 0x291c07f8cbb1b62 0x368434e8db30b0a 0xac400a800901be)))) (q (q (q (w 0x2fc439f400b886a 0x39c037884710ba 0x78c53a401b81ca 0x205c1a786e90486) (w 0x6c40f883b1a16 0xdbc1c98b871b62 0x10d406f85851412 0x23ea01fc509002a)) (q (w 0x240447b88b70496 0x541ed8b1900de 0x2bdc39c82a4808b 0x1514027c72b0f62) (w 0x108437b867f0982 0x2ed2028cd8f0846 0x9da02bc42b04ba 0x17a402ec33b0e8a))) (q (q (w 0x1e1402b89610486 0x89c11b82390536 0x28ac193832d062e 0x233c459897705d2) (w 0xe4c022810b0e7e 0xf6c06f8b190036 0x15e2848015007e 0x1ce40de85e912d9)) (q (w 0x78c3f784bb01d6 0x112c06e86d5038e 0x159c41a82e907b6 0x44406580ff074e) (w 0x20ec07e88190e7e 0x1b665d8823069e 0x5401f8057103e 0xa8c11540578a12))))))))) (q (q (q (q (q (q (q (w 0x2c4c3ac827707c6 0x1bdc3a5899b0e56 0x90c2f48701067a 0x90c16740739292) (w 0xfa409782750482 0x2c4c5598759018e 0xce43a5874d1336 0x26e42b7832d044e)) (q (w 0x42c1c982e9074e 0x253c0738b1901c2 0xacc6d888c112aa 0xfc65d8057105a) (w 0x5415883db0016 0x10d400480df0a12 0x143c285882c807f 0x184c4f086a680af))) (q (q (w 0x1f600d80798726 0x26442a087a515e5 0x41a03fc503125e 0x1fc3ce8d8d0e32) (w 0x19fa03fc10b0a06 0xb3c22e80c713e2 0x25607080e71b1a 0x41c641845f0e1d)) (q (w 0x325c2d680950076 0x1fc2af856512c2 0x25603788cf12de 0x25412185e900a1) (w 0xba4006807f0abe 0x1cfc467896f12ee 0x1f465d80450216 0x39c58c81e901c2)))) (q (q (q (w 0x1bc21a801507b6 0x207c503806c80a3 0x14602b801500a2 0x18e03181e50301) (w 0x18342d682a900a5 0x1574031880900e6 0x3f44dc82e910da 0x42c03c8cbb129e)) (q (w 0x39c58c80e1074e 0x36c4460895511e6 0x2c0378051105a 0x2421a803f0562) (w 0x2e02b801507b6 0x5400d8393006d 0x13d43d889328037 0x130c09c842d0e32))) (q (q (w 0x251c4bb85ed00d2 0x114085873f119e 0xf6c58c81e90036 0x17b4253401b802a) (w 0x20bc134883505d2 0x20ec4118383074e 0x5400d882b103e 0x6e2938a2900ae)) (q (w 0x12f421488290ef5 0x16b401ec03d063a 0x2dc2b689490bea 0x253c4dc85ed1a76) (w 0xe9c08580371976 0x23cc58c80690726 0x252c6d888c112aa 0x1bc00d882d1272))))) (q (q (q (q (w 0x2c00385271452 0x2402b801507b6 0x6e113805c8017 0x35ac0054037967a) (w 0xf6c29c8daa807f 0x11606f8d3f11c2 0x302c42684c310ad 0x26443d28be91b5e)) (q (w 0x27f465d80450a06 0x46c07f88e10e16 0x1a7400a83db04f2 0x14e43e0404581be) (w 0x9e408b811d008a 0x37c00a800707b6 0x2c34e803f0012 0x142c2868938808b))) (q (q (w 0x10741218ad280a3 0x182c318896100c2 0xd3c1ed812902ea 0x2404087887b0222) (w 0x1eac314863880a7 0x1dfc2b2855f09fa 0x1bcc035859115ee 0x217407481e30a8e)) (q (w 0xc7c065811100a6 0x24041a7896f0252 0x233c17485ed0986 0x182c43d4053802a) (w 0xdc1218961156a 0x240400a834f07b6 0xe8c3e38642806f 0xfa45d6800118f2)))) (q (q (q (w 0x167c39c89910fa2 0x15943d887a50f56 0x78c2a3806b0b22 0xdc42e80e901c6) (w 0x130c2f682e900a6 0xd3c0e58cbb12ee 0x233c4a3896f1202 0x14400a8129063e)) (q (w 0x1eb45f488468003 0x31e43e287d5068e 0x133c2f682e907ba 0x1ba42b388f111f6) (w 0x248201bc051002a 0x12ec49d82430bd2 0x2504365880703ea 0xe9c37483db10d6))) (q (q (w 0x5746d74053869e 0x167c3d6816f17d2 0x18ec36a87ef0fda 0x14c15b848119ae) (w 0xd3c4dc80fd01fe 0x159c1ed8037074e 0xde02880150dd2 0x1b2c25d81f50ff5)) (q (w 0xe9c43080ff1186 0x22dc4de873f0532 0xdc45f804b1192 0x42b386e90396) (w 0x6028801507b6 0x2ada01bc17b07d1 0x120411389490486 0x17b41a783a7167a)))))) (q (q (q (q (q (w 0x12e00a894f05d2 0x14e20e82430a2d 0x1d6452b8ba51292 0x3f4025884f006e) (w 0x253c65d85ed05d2 0x23cc1d3834f0396 0x449c88c112aa 0x14400a8007008a)) (q (w 0x6004800b007e 0xb641708b6d051d 0x7a43748aab07ca 0x308c13a400b86aa) (w 0x4241a686f7047a 0xfe1aa80ff025a 0x9d429f85c91591 0x1bdc3418c230d86))) (q (q (w 0x1ba40968109007e 0x1b1201fc35503d2 0x1ba42b3892f0a7e 0x116285801503d2) (w 0xfc37b8c2304fd 0x2574022812d0212 0x38407388ab0246 0x21dc1d0839d0e6e)) (q (w 0xe9c47e83150756 0x4ac3b087ed0016 0x23942b380e50dd2 0xd5412589730c5a) (w 0x259c4968009002a 0x12d450a403f8a16 0x4e42c7858d08de 0x1e744c887190f4a)))) (q (q (q (w 0xfc4a180690426 0x23f443b82391b46 0x89c00583a70756 0x1fb41c98973065a) (w 0x4ac472824b0ec2 0x39c0f480e506aa 0x2406f88371b4a 0x159c465892d12ce)) (q (w 0x2e28580150dd2 0xeac1d68c2307cd 0x26bc02181130dee 0x1e94564892f0b3e) (w 0x78c2a3836f0f62 0xc9c07480e317d2 0xcbc470831510b2 0x24b44b3800901be))) (q (q (w 0x142c00a86e90ace 0xb5c255403f8252 0x109433d823d154a 0x1d9424880b1014a) (w 0x17bc0a487bf0fba 0x197c2ad85c50b5a 0x317c30484350c5a 0x171c54786d48087)) (q (w 0x10c4ae8243061e 0xe9c4dc811101fe 0x3f443b81ed0ace 0xf6c2ad86e911fa) (w 0x18b4190850b002a 0x29411e8a908087 0x159c2d681490fba 0x142c00a83a70dd2))))) (q (q (q (q (w 0x11631683210c12 0x257412186f504f5 0x7c00c8043008a 0x240ba83930c62) (w 0xe9c4dc81110252 0x156c37488fd0ace 0x142c00a83db007e 0xdc46118036803f)) (q (w 0x1bdc3d88ac30b3e 0x3a45f481e30a8e 0x10e37485670a16 0x105c2ab84870339) (w 0x25742f985ad0b76 0x18b400f89430706 0x21640f6839301be 0x18c400b80fd10ee))) (q (q (w 0x259c49680cb0086 0x26e400481110252 0x1ba42b388fd074e 0x541ed803f0ab6) (w 0x164032401f8a16 0xb0c16085830376 0x2fc06280970622 0xaf43ee80ad09a2)) (q (w 0x25b2022c1ed010a 0x130c2f6844715a2 0x2c6c40880451286 0x7c4b982e90d96) (w 0x18c400b80210032 0x44443b804310b2 0x26e407e80ff0196 0xfc47e855b074e)))) (q (q (q (w 0x1ba4005812911ca 0x142c2b3801507b6 0x24b4465895112f6 0x6004800112ce) (w 0x2102005c50b150d 0x19aa00bc81d01ca 0x163443280198aba 0xfa43b087ad093a)) (q (w 0x1bac17486d9073a 0x1a6444388fb1a7a 0x28e429f83f51636 0x7e1aa81e90d62) (w 0x86363841f0445 0x7e010801f1045 0x2e1a010c0d90445 0x14dc00a8009003e))) (q (q (w 0x19ac43a401f8a16 0xe74005855d0ad2 0x1a6463f88a70db2 0x1ac41fa8b1b069e) (w 0x2e085850b002a 0xcf409c826d0cd1 0x1d7c4cd87130fa2 0x18ec1f487590eba)) (q (w 0x15741bc8a8d073a 0x1a6437582e9125e 0x2c08581e9069e 0x14fc28580150bc2) (w 0x280431386b11472 0x1604335400b8726 0x304437583851032 0x14fc005881d106a))))))) (q (q (q (q (q (q (w 0x1ac458d8a3907ea 0x178434c850b002a 0x15a43358ce28017 0xfe00b86990aba) (w 0x214c42b86eb00fd 0x10e28581e901ca 0x78c03589ed149d 0x10c4188817106a)) (q (w 0x7c1a7800b007e 0x242f0802100de 0x1b1c2858537002a 0x1a643dd400b8002) (w 0x2fac41988f4803f 0x142c00a8c9311f6 0x1bac1748048807f 0x20944a0884d1276))) (q (q (w 0x142c00a834f127a 0x256c0f1806a8087 0xd7c022c95710a2 0x541a786990d8e) (w 0x38c02140498a16 0x1bac30b4043909a 0x12e28586e1183a 0xf4402589990089)) (q (w 0xfc1a780430092 0x2a6c407801f0aba 0x14cc2fa837f0726 0x34fc2f285230bc2) (w 0x4a418f86a914be 0x1ac400480df0016 0x142c29b801507b6 0x2e00086990d8e)))) (q (q (q (w 0x23243758257125d 0x210c51c853f0bc2 0x22dc0f480e50216 0x1ac40048021103e) (w 0x1a642858537002a 0x86005887f0002 0x1bac00f855d0c2d 0x23241bf880f1186)) (q (w 0xd8c2f085330bea 0x4a43548a5f0bca 0x1a64005887f0042 0x541ed800901be) (w 0x2e000850b0a6e 0xd342f18ca90bf9 0x64412d86530bee 0x1a842d680db0536))) (q (q (w 0xb4c05440218dae 0x62c1188da30dc6 0x69c4b983930d62 0xfe45586d70d42) (w 0x15042a28ae71861 0x41404985631666 0x17a407080e70a16 0x1a420e8ad28087)) (q (w 0xfc4948943047a 0x257402188771b46 0x1ac400483150042 0x7a4455892d12ce) (w 0x25cc375839306aa 0x862858015034e 0x195c2398c51081d 0xf446c686e308ba))))) (q (q (q (q (w 0xc5c43b803b0536 0x15a42b2855f1486 0x282451583270aba 0x1bac01088fd00fe) (w 0x69c11b823912e6 0x7a41c9832d044e 0x2406f88371b4a 0x142c29b80150d62)) (q (w 0x22ac49689670002 0xfa2010c00b1196 0xe940878503140a 0xda01dc56903b2) (w 0x1ec41b9859f0e82 0x1bdc3bf858d12ca 0x125201fc1e30de6 0x1b7a021c0b90592))) (q (q (w 0xb0c62f80458a62 0x17ac33c86771286 0x112024c64d0bca 0x136433c85590586) (w 0x69c2d9862d0c12 0x1ac46038a9b0c9a 0x313c687867c808b 0x32dc241847f0e62)) (q (w 0x1a1436f855d05de 0x185443b8cf907a2 0x1240228943083a 0x1934021895d0486) (w 0x16cc47e855b1536 0x1ac4019862d180e 0x22ac285801507b6 0x14e425c891e8067)))) (q (q (q (w 0x2ca021c8ab062a 0x6406640458316 0x1ac402289430176 0x23f401989731156) (w 0x37c01080430ab6 0xf6c00588cb0012 0x1b1c2858537002a 0xea00cc0010d3e)) (q (w 0x12bc3d8403b8a16 0x116497858d17e2 0x13f44b6853d0e61 0xc42024c24317e2) (w 0x2fc0628097058e 0x12cc2648811010a 0x17a431d865b198a 0x12e4b988cb12ba))) (q (q (w 0x1b8c19d839d143d 0x6c19540518d12 0x114024804b00a2 0x24b41ed850b01be) (w 0xec43b81ed02ea 0x17a412186eb05d2 0x6e4b988cb12ba 0x27404b80ad0769)) (q (w 0x105411c8038808b 0xf4405581c3193e 0x204404280450462 0x1ac40c5801b03d6) (w 0x21dc0f683931156 0x23f41ed855b0076 0x2406f85370086 0x25cc37588cb05d2)))))) (q (q (q (q (w 0x1bba00dc50b002a 0x90c285841d0176 0x250c04d801a8073 0x21dc00c895d0072) (w 0x23f41ed855b0076 0x2406f80210086 0xcc4b986eb05d2 0x5400085371196)) (q (w 0xbba00cc00b0a16 0x16b405985f70292 0x1b8c1ce80368037 0x15743d8863b0b3e) (w 0x130c0358591198a 0x1a7c00d89430bda 0x259c35886c70012 0x1bac174803b10ee))) (q (q (w 0x151c285801503c6 0x19fc260804e8037 0x1bac285803f0dee 0x78c07180e905d2) (w 0x90c2f48c8b0a8e 0x6442c801b12ba 0x25cc02188fd0ab6 0x24b446580210066)) (q (w 0x14dc1ed800b12ce 0x2406f850b002a 0x2c84111400b8002 0x17d43288ca68033) (w 0xc5c5ed401b8b5a 0x1574589801f04ee 0x17a419e873d0e96 0xe7400d89490486)))) (q (q (q (w 0x2c6c1fa8cc10db2 0x20b46d8810b0726 0x1a6444c86b101be 0xba4479834f07b6) (w 0x8600a85e1129e 0xf443cc88550db5 0x18542ae886d158a 0xdfc54d841d003e)) (q (w 0x179429982431396 0x84354837b14be 0x14dc1ed801911e6 0x1ac400480df002a) (w 0x254434c88c11132 0x25440ab80010016 0x347441540018016 0x20aa005c69d16ea))) (q (q (w 0x394421401f95f6 0x1cc413f4021903e 0x215c20e82e916fa 0xce07280691a0e) (w 0x15b401ccc650169 0xa6413782450ee2 0x1b9c17487db16fa 0xe2c41a80e3083a)) (q (w 0xcc18f8831102e 0x89c2f285f501fe 0x2c040058db30ef2 0x845c3869d1546) (w 0x37c68280171b52 0x2e00a8d2f0b0e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980377768),(3,1139547607003365464),(4,2072596),(5,42208120932362951157263875598363050005),(6,1144051210187161672),(7,119860593524871),(9,119860593524883),(10,16979263552),(11,89620667891733),(12,9408979025199076122792),(13,140204444541135),(14,42041866001034779077653400076769697833),(15,900805697582202901),(16,756690509506084885),(17,1139531663682060445),(18,11342266472),(19,76473708490930304108535881),(20,15099961385),(22,631425893744192491540676411416),(23,347130056125318642246607337149973628649513),(24,108313439240333),(26,1044959371787010197),(27,792320313167227027617715822613),(28,3657476037802967038312830869599825920841105414),(30,52474530045762037222743861493664400488332414938094225789612548627417947873288),(32,23295447910981984241493244047938066167900892561439),(33,9408956470916921106580),(35,188022797180950),(38,42208039681393718942619975266551537737),(41,886403455692537632953423290409),(42,41376927459829861965656104542026326161),(47,136904835407944),(49,21269432945554720837013214390942613521),(55,1491011),(56,9187491957590903996488),(61,631425893744300613671566172313),(65,1445689569004937238),(70,76473450461724045708009634),(71,1121520012474515480),(72,1040435979809628310),(79,1400676665629655078),(91,38387564205347879715938312),(94,1117016417612955807),(96,5132006769843612505041670100885544),(99,1540279455770402841),(100,68009789024702986265403524),(125,5132066196709925276575826275852457),(126,576530577197817887),(138,716156463525953590),(144,1135007722082852996),(147,76473708490930307397263432),(149,8701470671003929588632694506594325),(152,1148544912062750855),(159,136905372541081),(160,1080990361453142057),(173,9335137979321101549730),(180,981897982156275784),(181,76473450268046170711670934),(183,792320314347832162433081090065),(188,6490532024114058090652241221607445),(191,9076667379610442653856),(193,9408979024653212524701),(194,7013013515420751054372276825320273336543943708131342619104027136271826999),(196,184100979336862745234516319644131044851320880548282393),(202,572019281996030025),(205,67405731857672160349945996),(209,136905708413097),(210,905331289389080724),(219,190087838195687103470195434142772160367326743738646560),(220,21270224056100978138143382098443239432),(223,4685869342279451590687),(228,1139543211977023664),(229,139104932995272),(232,75264192569177145252315190),(253,9372067505057135591496),(257,9187514495925509423176),(258,76473819180408546650243222),(260,8301958157414907936913),(268,136902620913833),(269,7416460411876467294344),(270,9408924951217087725728),(274,1139543209023971481),(295,1139538261221646472),(300,4722938488405195218966),(306,1035923583082487942),(311,316951037621262698253891739696),(312,139104395624616),(316,76775866208404963610247316),(321,136904298635433),(322,21269940062743378814009697915707244561),(324,136902687924377),(330,693275741697817797492331454481),(332,38690312209626244867358793),(333,102266259734690),(335,1148557008704356559),(340,1044959371854258309),(343,9408839382822892593309),(357,1135039057156775977),(359,30830486416546749686530052),(362,71937838568131166416920721),(365,140203907670214),(369,1248986025796747394734326425294449235749904430),(370,104913420680715093029532707610243576531535860230761492898795167766),(373,1265545583910117398),(380,72845455265533977341075596),(381,8892375574860163776647),(384,9187235209526290743320),(385,1085473625552068770),(387,77078356160951917277864093),(389,1085478022457639057),(391,314467903397406372079757353001),(409,136905037242564),(415,9334957824339279626393),(416,8301904124665948029087),(436,74357498236005667501695111),(444,1148557009912316094),(446,851279847053607069),(452,869298643609600157),(453,9187514432703187828760),(454,4685981958111478087702),(455,100617462063261),(460,76171218831155811610493076),(461,76473708108071006246281247),(470,14093889002891697938463),(480,8523220015354494574742),(482,860288145685758111),(483,2596462900193347130604433499627528),(486,1148544911525994671),(489,631425893670432554441829171358),(490,5152281742740121736583994464714894),(492,1544805049455984734),(495,1108016912255041711),(502,7121289989798019465361),(506,139104999809181),(509,58035154767062789088018457),(512,887298196832829572),(513,74356280534697629862477956),(523,112163609419908),(528,32040334654432609967423492),(536,77078245421935184387170482),(544,1085491218744549509),(548,136904298651801),(552,140204444623017),(557,127007083274373),(560,9335169504516882317465),(568,5132058759699407531524040141357188),(581,9298280502374219653185),(588,1139534412461129885),(604,99517749108884),(607,1080943079768596521),(613,2271892346101135253292025345753104),(628,76472860098346497109917855),(631,14631461010),(653,9187564012436163166344),(662,108202919607636518030991401),(668,100617461899397),(669,1139546507558756505),(677,9297983256004196859958),(688,609136625549358419378934169671),(706,136905708413129),(719,3547457),(729,139105000104156),(737,31133086810830535546822678),(747,9187586565073144701154),(752,17114800369),(765,435603803933233055696389729024348334194713),(769,1135000025098764425),(791,1148541615004549255),(817,815247201408360596),(825,9076622342513382047892),(831,106390195001530327132381216),(835,38386973837475527985979414),(860,16711999704),(879,140203706269886),(886,7969808679346279424133),(887,3246942239736813895702),(902,8560307173681402249348),(907,3514649),(908,3547417),(910,314470925933212749247080038431),(912,1121524412534620214),(913,3514655),(914,3547423),(922,1107994922022486151),(927,572010483352526870),(932,3137847),(939,74356059200793093166407842),(945,8191178623676855869590),(951,84628054292745779295756296),(955,3481929),(956,16712122609),(960,76775976713199329022058550),(961,138548264091780),(964,103366375415956),(976,8486317494715026243612),(980,1107989974220185750),(982,3514721),(987,1148524020133961878),(988,85772108734599),(996,98965845491844),(999,871548175221081539510446596113),(1001,138550680207383),(1006,136354073264332),(1007,76472859994752709356101780),(1008,1116993323170717828),(1010,1396151622371303455),(1017,693273021061321342365401817108),(1018,725163654659670032),(1020,8560329705973257527462),(1024,21269757558202401531086278295665557533),(1026,16711606441),(1034,628933992963136264120027103263),(1060,77078356160943122459934879),(1071,8892344075504449691793),(1086,1148555360644874430),(1092,140204712763580),(1094,99517144924307),(1096,9408663734191759048854),(1101,1139538264241643693),(1112,99517144965267),(1136,1139511323186667673),(1153,140204713058524),(1154,824258248953725061),(1165,140204444491929),(1168,316951037621262706501235490854),(1169,97020134199069293020495908),(1173,1044959371787010180),(1175,38689205319407381657157654),(1216,1540287703919870025),(1220,1121500773102297223),(1221,1013398437112299536),(1222,1121500773102297238),(1223,869294245831483545),(1224,3383639),(1227,1544791853705510950),(1229,3383607),(1230,1785005566613209172068741805162504),(1233,14093884491596093202494),(1236,1085473625216491680),(1237,129757137502334),(1239,3383679),(1244,4722938491705273860118),(1245,1121524415354052760),(1246,576530576191184927),(1247,15906275440),(1248,9408960974516347199641),(1250,8302007698110253547656),(1252,8892344075504450134176),(1253,119307280056392),(1255,140204712886460),(1256,136904298799273),(1257,810732052009254952),(1262,2892087),(1269,1148518522240098454),(1278,16712081591),(1280,140204713017532),(1284,135802303979668),(1285,136904298537113),(1292,136904768684215),(1300,16711876791),(1304,1148524019664019609),(1305,16913072217),(1307,9298240004618700030148),(1308,1139548159443640477),(1315,1139511323186667668),(1317,99517748904069),(1319,17114800360),(1323,3383655),(1327,17114800344),(1329,1139548159779184797),(1330,8892199941621052342431),(1332,227055460089878),(1334,1139543211976859805),(1340,7969898751338826875025),(1341,11437553318590484504614),(1342,972864940955279495),(1344,711652310518341665),(1349,3449161),(1356,76171182140357687318487176),(1357,1139514621721690274),(1358,7121267467951591915677),(1361,100617461989524),(1369,3514711),(1374,138555177115720),(1378,1540287703718494281),(1379,136905372393641),(1381,1148555905367113890),(1385,18777313052093003310069228058712522760),(1387,871548175221081539510446325777),(1393,103366375415972),(1397,99136086609449551411879961),(1406,1080949679992283157),(1407,103366375415941),(1408,16712007863),(1409,1080969466973855761),(1410,819754092590473241),(1417,3481897),(1421,139102919237789),(1425,11437274090465717960735),(1435,16712081624),(1436,138548934877277),(1437,2941225),(1439,9076622340864584360083),(1440,136904768561305),(1444,1139547060267884750),(1447,3481959),(1450,12080840793),(1452,732894658104866635540917960712),(1454,9335169481422238449688),(1455,1720445434923065375),(1456,9187334333253817720985),(1465,16711950537),(1466,136905708282057),(1471,869294244757758097),(1475,819740904289386517),(1481,38689205310397979553931286),(1485,136905708282009),(1486,138555177115760),(1487,77078356138425124323057812),(1490,2040039),(1494,1540287703315718166),(1495,16712081639),(1497,1144019871287582878),(1498,136904701427878),(1502,7969808689242353901701),(1505,1148557008703971487),(1507,2810153),(1515,9076667379610442522774),(1524,1585336894332870685),(1525,1121524412534292534),(1526,138001327235220),(1533,1148524020133937318),(1536,8523251546600475107475),(1537,1144034165945630846),(1540,9187491980683265704089),(1541,106390194929467784755159071),(1543,1860038329056550937),(1544,981897982155882520),(1548,31133086810830535479574550),(1550,1080963976731164695),(1554,1107986125795221654),(1555,16711491673),(1557,106115557138460),(1561,9335043396581295685780),(1569,1720480069606957150),(1574,138553096519884),(1577,9335178522162974015650),(1585,1135030815786934473),(1601,609136625549358428175966994566),(1606,1135039060378656865),(1612,140204444549336),(1613,93997819650028871591690248),(1619,9408961004756541432034),(1629,1144046261780881473),(1631,115457138711699237825658942),(1636,103366241099924),(1638,1540279455971729415),(1640,316951037030921854098539528224),(1643,16712057063),(1649,711654513232298005),(1653,188022796787734),(1657,136905372786904),(1662,9408979025201894645919),(1666,1139534412930850964),(1668,31434764849904481139367944),(1672,1540314092601540681),(1673,1148557008704356527),(1675,8043708269822869651590),(1676,972865490711109768),(1686,7969808679346682142867),(1687,15100870713),(1688,572010483352526873),(1695,12148039828),(1697,1035947774888738918),(1714,98966516727829),(1715,127006747828393),(1717,16711753881),(1718,76776124422288495693996053),(1719,103366375415977),(1726,1135006622436991110),(1728,138555177107582),(1731,945855709890062768314790953022),(1732,1040432131384664214),(1735,31435871735614796516868121),(1742,8302007698110253547668),(1746,136349912072213),(1748,1144000077460652053),(1752,1008892088639291413),(1753,76775866167871466177216660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xce60186550bad 0x157424f81f30b4d 0x3f44dc85d910d6 0x25040b486e70caa) (w 0x71c4ce403b874e 0x129424f823d0b4e 0xfe32a85d90bb6 0x3c00984711905)) (q (w 0xe9c01d8069007e 0xcbc00a8d2f0066 0x363a007c10b0aaa 0x504019c243083a) (w 0xcf201dc1fb0f42 0x250412189a30e92 0xcf201fc3a70406 0x13542d340459936))) (q (q (w 0x202c437855d03fa 0x1b9c14289bd1372 0x114121895b1a86 0xe9c01f80690282) (w 0x161c085800f0076 0x15540ba80151a5e 0x1a9c346868b1636 0x169a007ca630d06)) (q (w 0x7cc2bd819d0192 0x304437389bd1032 0xee41d88351056 0x21842ae81fd0181) (w 0xa144de89b90ff6 0x22fc46483a70dce 0xec085800f119e 0x2dd431a85b70932)))) (q (q (q (w 0x87c11382370472 0x2c6c61986830d8a 0x15545318a6d0726 0x3062007c0151a5e) (w 0x15b401e403b8486 0x1b9c2f689b9016e 0x2342d685f510ae 0x7c034803b10a2)) (q (w 0x394085885316e6 0xe9c00b832f00de 0x14c417403d802a 0xdc3ac8a57174a) (w 0x20d437382e90bda 0x205c04784350396 0x36a401083a7007a 0x2406f800b001e))) (q (q (w 0x1c00a80011a5e 0x7e408a81508017 0x1e0414c857310ca 0xe2c480872117d6) (w 0x1abc22481290b0e 0x34440a8400f8a42 0x21ec39881f91322 0x90c174881504ee)) (q (w 0x233c006896112ee 0x362f285211a5e 0xba41218923006d 0x21344a0893b0dce) (w 0xf1a01ec3a7117e 0x21bc60e84bf0dce 0x16c0fc820f1316 0x3fc087815302a2))))) (q (q (q (q (w 0xba40418036807f 0xec428895b0dce 0xfe1d380df007e 0x170c43080ff1b39) (w 0x232418086e7137a 0x341d3803d007e 0x292c1948227001e 0x1ae4344853b0bca)) (q (w 0x1aac3578d6b0396 0x2c09485210892 0x34bc2c3800901be 0x2e00380150002) (w 0x153434b801309dd 0xa6c4e78889062e 0x329c44d86531536 0x1ac42d685f50036))) (q (q (w 0x394417400d8d32 0x43c01d800d0f42 0x7c4248ce3074a 0x161c00b8021170e) (w 0x1ac453186c7002a 0x6448d869916ea 0x400480070016 0xb3a003c00909e2)) (q (w 0x141412082430ae2 0x266c4c88b230a06 0x2e1b783e10eb2 0x15445a480bd1391) (w 0x169426e80bc801b 0x360fc800d0b56 0x1d64007c1790341 0x7343a6899b0e46)))) (q (q (q (w 0x232c697801d0fca 0xebc08785731286 0x7cc05e85a6802f 0x7608282588033) (w 0x23941c98bed1471 0x2406f8da50aaa 0x1d8a00fc0070002 0x81454d85b30b26)) (q (w 0x14e43f084b9064e 0x860fc88ab062a 0x23f4121809f14f5 0x10745cf897b0042) (w 0x234006895d0bd6 0x34bc00480df04e2 0x5421a88cb1156 0x42c38b5d0a1a))) (q (q (w 0x3600f8129000e 0x2010c00711c9 0x1f7201ec00700f6 0x18d4050801909aa) (w 0x30cc362819d0472 0x12641c98b1b0522 0xa6200cc8ab0aaa 0x2a6c4ae87630aba)) (q (w 0x46c25c83270782 0xe201fc8ab062a 0xce4369856d09fa 0x26444d78a8b199a) (w 0xdc3ac875d1336 0x38c01f88fd074e 0x1b9c137801910b2 0x17b4010803d12f6)))))) (q (q (q (q (q (w 0x54006897305d2 0x37c0fc8b5d0a1a 0x469785870012 0x1c465892d12ce) (w 0x1b7a006c01f0252 0x134c325867d0586 0x28045a48a9b0af2 0x6631688ab1206)) (q (w 0x1f841638a9b02d5 0x110427088fd0cee 0x272c00b86090392 0x18b445585871286) (w 0x644bd8a6d10b2 0x2d24269867c802f 0x8141f085b305ae 0x12e419387e106de))) (q (q (w 0x18b445583150a72 0x23f412181be806f 0x2d3c2e5863b006e 0x2b143ce87990b3e) (w 0x2344ae85eb083a 0x15cc1d58017086a 0x21640e6801912f6 0x34bc00480df14da)) (q (w 0x7c46588ab0002 0x84003800d10ee 0x2c0174019802a 0x4a42c389cb005a) (w 0x2e43b83a5021e 0x1e742cf8725001d 0x314a007c1cd008e 0x344c14f86dd1692)))) (q (q (q (w 0x257434f800f0aba 0x38c0e6800b0076 0x216408783a501d2 0x1ac40218a6311fa) (w 0x4697800901be 0x3443b801f1156 0x644b982e90042 0x2e00a80071196)) (q (w 0x73438e8d8912b9 0x21643f0836f1536 0xc544708539064e 0x25ec37380fd11fa) (w 0x644b982e90016 0x22ac00480df002a 0x3443b801f1196 0x244a005c021000e))) (q (q (w 0xb1c00b8a9b02b6 0x18240e484e10cee 0x22ac00080090c5a 0x840068877003e) (w 0x1c005850d1286 0x2c0c1d28040801f 0x2044489836f1536 0x71c1078211005e)) (q (w 0x161c021802d11fa 0x250c43b81291156 0x1d644d78b5e802f 0xeac17486e707d2) (w 0x244a00cc5870736 0x5c4bd80190fbe 0x1424286800f12e6 0x3443b80210016))))) (q (q (q (q (w 0x34bc00480df003e 0x1c46588ab0002 0x237c172892e8003 0x4a003c1e90216) (w 0x2f0c3e480230a9e 0x220c22d81310036 0x1082005c6b107ea 0x140c063867f0abe)) (q (w 0x1d643b089910f5a 0x27742c8400d8216 0xdbc360853f0672 0x1574003400f87ca) (w 0x3c1ce839f06f2 0x342fd82df0cca 0x238c375800b11ba 0x23a43588699060e))) (q (q (w 0x23441fd8b050216 0x39c1ed8d65100a 0x2354070801503d2 0x237c00080251106) (w 0x23a2003c8210012 0x3264410800b87f6 0x183c00385271432 0x236c00a83db0002)) (q (w 0x942f28a4e800f 0x361a006c8df0002 0xeac0c488e30fda 0x1a7456386e90256) (w 0xf6c006800b11d2 0x218c2b480151502 0x942f288db000e 0x2441088df0002)))) (q (q (q (w 0x286464c800a800f 0x942f280070a4e 0x446d882111be 0x13a2003c01507b6) (w 0x1b9c07e886303e6 0x1a9c34186bd137e 0x155421a851d00e2 0x179458088d11aca)) (q (w 0x400488df004a 0x345a005c015000e 0x15e42ba862f0026 0x1a6467e83d30c6a) (w 0x3614b88e91356 0x155447189bf01f5 0x3e6b288830932 0x1ae443180550ff9))) (q (q (w 0x1b9c46e80fd050a 0x341d3800f0bce 0x42c00588d90932 0x179458088d1160a) (w 0x446f8883004a 0x1c2aa801507b6 0x2d5441080091aca 0x2e0008289000f)) (q (w 0x3602f8a4f128d 0x2364563804d11c5 0x612007c5e5149e 0xe9c0e588e30bce) (w 0x159c374800f11a2 0x23642f28a4f11d2 0x2c46d88df004a 0x541ed8001000e))))))) (q (q (q (q (q (q (w 0x2e00080071416 0x2c285850d13a5 0x1e0008267000e 0x2e41d8d6d1201) (w 0x16145c383931411 0x2bf2007c0df158e 0x37c47d8835148e 0x6dc043880a8027)) (q (w 0x2a0414387cf197e 0xf2c16187a50fda 0xd144c88ab3073a 0x3fc12685670a06) (w 0x291c13c8a9b1b62 0x34fc34e8789062a 0x32ec1ed800901be 0x40038a4f002a))) (q (q (w 0x2e1c1c98cc8802f 0x2c0078013002e 0x293c00480df03a2 0x2e000800700be) (w 0x93c20a80770801 0x34fc007c1a5111a 0x1c02f800901be 0x34c400640138002)) (q (w 0x2c009882b1272 0x862005c0150002 0x4003800b086a 0x86469f833e8017) (w 0x1c00480df0002 0x400382830016 0x2394003c001184e 0x34c452388fc8017)))) (q (q (q (w 0x2406f88371b4a 0x37c007400d800e 0x942f288ab0012 0x1c4a189670002) (w 0x894006400f8016 0x23944a88001002a 0x60c6d2400d800e 0x2394006897b044a)) (q (w 0x3600380010012 0x344b980270015 0x259c0008025001e 0x37c682400d800e) (w 0x36005800d0012 0x346d282250001 0x3e003800b0012 0x3c4b98027024d))) (q (q (w 0x94005800d1b4a 0x22ac4b380010012 0x11844a14009800e 0x24287850d106e) (w 0x600080071156 0x70c0e080d502e1 0x303c387876e800f 0x2e28a80328013)) (q (w 0x2a006c5730011 0xddc181400b8bd6 0x3e4d48a650682 0x4e14982970625) (w 0x5616e82df0995 0xa6c565835d0861 0xf341fb83f30556 0xac54c4017877a))))) (q (q (q (q (w 0x6e3ab8d6e8033 0xe2200fc0010f05 0x1074377402185ea 0xda464140238486) (w 0x9f459d852c804f 0xb600088e68057 0x17a41d382431241 0x16fc2428018805f)) (q (w 0xfb200cc2350b7a 0x1b52010ca9d0042 0x2b5a019c56b0756 0xe9c0b7403783ce) (w 0x16f415c8ae28073 0x24ac2fb85ad046e 0x1e2201ec5ad046e 0x35c048403f86b6))) (q (q (w 0x1e2201fc0d3007e 0x1a5c1b083671802 0xc542d686a3007e 0x96c01e829a807f) (w 0x1601f8011000a 0x1a8c0028315167d 0x16f415c832a807b 0xf7c14d4041846e)) (q (w 0x142ed803d0082 0x16b43518011007e 0xd45254005862a 0x1fe2008c2390552) (w 0x16b4351825f0e6a 0x40028783062a 0x1618a85ad0022 0xc5425c889104f1)))) (q (q (q (w 0x142fa89788023 0xb1400340058002 0xa52003c0130626 0x1a745eb401386a6) (w 0xce3748032806b 0x4a017c6e7005d 0x34fc6d940138a26 0xfe1a987f2807b)) (q (w 0xe2006c3510019 0x34fc0084039869e 0x10617380628023 0x56171828d0029) (w 0x16b46b382330e19 0x257c01789748087 0x21e2017c6b9166e 0x27444664045806a))) (q (q (w 0x11c10c88e6808f 0x14540044047919a 0x2e6c41c400980d2 0x1a642be88790012) (w 0x1262ae80470052 0xec025c6b912bd 0xbc023403b8a1a 0x1484024897d0aba)) (q (w 0x25d437383e2805f 0xdf406182f905ae 0x154c0cd81b506de 0x216c26f80990412) (w 0x7940ed8c4d1026 0x15dc2bd80df038e 0x1c3c43c803f0272 0x145460780090eb2)))))) (q (q (q (q (q (w 0x20e4473810b00d2 0x1244be83a7005e 0x11c01488af0aba 0x204c37380408013) (w 0xa426e84df12ea 0x120c2448332805f 0xfe023800b12be 0x2ed44ba823d16b1)) (q (w 0x1a4063841905b6 0x2644005895f0a2a 0x10638a8b130e1e 0x1a408582eb0271) (w 0x71c2d340498a2a 0xa41d3802f0092 0x11c28a810b0012 0x204a017c839007e))) (q (q (w 0x71c0f285a709be 0x12402081388093 0x145401f802f12fa 0xa441c810b00d2) (w 0x12a017c009008e 0x25d42f686e70372 0x11c173806709ba 0x1061e3804a807f)) (q (w 0x3f443c81f90b51 0x2429084351466 0x1365ce86ae8093 0xfc024804f8dce) (w 0x34b400f403f8a42 0x7e07e887914fa 0x148410784df0b51 0x216c2a985a48093)))) (q (q (q (w 0x204c01f81c703be 0x148452f897d0092 0x102017c009005e 0x11c02682e700ce) (w 0x13c21a8a330a42 0x217c4ba403f8a42 0x83c376801f0dce 0x25f4519803f1026)) (q (w 0x2421a852114be 0x34240018560803f 0x17d451b8409082e 0x33cc4ba85ed0b5a) (w 0x10d41978267005e 0x2c4af869b00d2 0x7c4734003808e 0xf52001c0031072))) (q (q (w 0x9c5da80a704ba 0x79420c88131906 0x2acc09c80c7038e 0x42c1ed832f0e2e) (w 0x7e2fa85ad0d36 0x1b1c00f874d0671 0x3443c810b074e 0x20e4005806912be)) (q (w 0x99c00185090a42 0xe00480470052 0x5c0bf826517f5 0xc48a4009823a) (w 0x2f1c13e400d91fe 0x12c00bc243158a 0x19c2ae844911fe 0xb2c40985a50bda))))) (q (q (q (q (w 0x137426f847f12ea 0x7e429080470052 0xaa00fc9451466 0x23fc121863d083a) (w 0x19c35c844912be 0x13544ba82cb1026 0x7c2f28c4d09a6 0xa463189450d5e)) (q (w 0x246c4be8521008e 0x9e59b84ea803f 0x24540138b7f11cd 0x25f445789450006) (w 0x7c23184691236 0x23fa00fcd6b0a42 0x7e290801f1452 0xb2a013cd6b0115))) (q (q (w 0xc00b8915001e 0x9c03a89451466 0xa413388af00b6 0x157448d897d008e) (w 0x1abc2f2801f1812 0x1a245de844911fe 0x1aac34d895f03f2 0x1e0a001c52111ce)) (q (w 0xc68c89c50232 0x239c3558689177a 0x32001c1f90a42 0x25140168a2916fe) (w 0x246c4be8521115e 0xea001cd6b0006 0x21e447f87d3075e 0x246c4be80470892)))) (q (q (q (w 0x35ac4a285210006 0xc00588388007 0x2dcc4a2400d808e 0x2e944af400d801a) (w 0x1ee2006c00d001f 0x99433983c5071e 0x1ea4612834910f2 0x20e445780ff020a)) (q (w 0x21e200bc005062a 0x8f43b7881305aa 0x24541ef82d705ce 0x30ac1be827f04f6) (w 0x2a8c193885b044e 0x1cc409b80df01ca 0x5c5d689910e1e 0xc54002895f0bd6))) (q (q (w 0xa413388af005a 0x1a400688ff0d3a 0xc41c8047128a 0x3447f8a290a12) (w 0x3fc08280448007 0xe5b98002801b 0x302c4be89c110f1 0x254c2618511032a)) (q (w 0x2d8443c40178006 0x239a00fc39d0756 0x6e34e88af0036 0x25e2013c9eb10f1) (w 0x1447340038006 0x179452789788053 0xbe2f089788057 0x23342f489fd12e9)))))))) (q (q (q (q (q (q (w 0xa44af403b92f2 0xd201dc8ff0076 0x2ebc4bc40358242 0x204c3fa8a78807f) (w 0x167c3d6803917d2 0x1b5429187ef0fda 0xc3c2f585c7128a 0x20e407f803f12be)) (q (w 0x34c41d3873f01fa 0x159c4bc850b0dd2 0x204a01cc00312a6 0x1c3c43c801316fe) (w 0xd4c60781bf0027 0x90c4a2813f1072 0x24545d2895f0bd6 0x22bc4ba88e70072))) (q (q (w 0x159c46689790a16 0xc4a9802b12fa 0xf6428140398076 0x1ae429188390216) (w 0x25e466b863b0ace 0x254c4be86e50a16 0x17a44a2895f0006 0xac01d80390bda)) (q (w 0x3c4bc402b919a 0x3604085838c8073 0xc4a9850b12ea 0x2c4a289790c1a) (w 0x2452005c039119a 0x34c40df8a690026 0x2c017897d0ace 0xc4a9850b115e)))) (q (q (q (w 0xd4c085824311ce 0x3342005c039119a 0x142c07a885b03c6 0x3d459c800312a6) (w 0x2c6b588388027 0x265c4c0402f92f2 0x254c0178945083a 0xe4121802b0006)) (q (w 0x3fc011403b919a 0x3d4400885a8047 0x204c0fa8023029a 0x1bac569805b00ce) (w 0x251420e802b0986 0x15a443c834f005e 0x90c00588390076 0x142c46688e70072))) (q (q (w 0x25d2011c00312a6 0x25f44bc80230bc2 0xc4a9803b0ace 0x1adc15580068047) (w 0x28c4157821d07e6 0x7dc1e1887d16fe 0x21e44be8023122a 0xec2ae85690ace)) (q (w 0x22bc473800b1072 0x1e4bc800312a6 0xc543db81430011 0x239c34e8b011452) (w 0x1c47f8979115e 0x1aac4dd8b008013 0x23fc4bc869d0006 0x2648a8009000e))))) (q (q (q (q (w 0x1e9410380371025 0x140c2a3899110b6 0xb418a800d125e 0x23fc4bc850b038e) (w 0x1b942b38915000e 0x254c4ba800912fa 0x8442d400b8006 0x142c457892f0a8e)) (q (w 0xd2010c00312a6 0x754615887915fe 0xdc409802103ba 0x3428189910f4a) (w 0x25e4285802d062a 0x254c4ba86e50ace 0x23fc48a800b0006 0x2e004897d000e))) (q (q (w 0x310a006c3bb16c1 0x3fc3d2898d135e 0x21e40e78b930b1a 0x263c42d8547001a) (w 0x25e4285802d062a 0xc4a9897d0ace 0x25f4372800b1072 0xc4a989750012)) (q (w 0x1de448a800711fe 0x25e400388ff0d3a 0x1c4fe88fe8013 0x5c41c400b92f2) (w 0x26443bb87a515d6 0x23fc46689790f32 0x2c6468975000e 0xc4a9800907b6)))) (q (q (q (w 0x15a40134009883a 0x245d6898101fe 0x23fc00189530a16 0xc544be8abd000e) (w 0x1c47f8979005a 0x23fc002895e8013 0x16004802d000e 0x26003802911fd)) (q (w 0x244af81951579 0x144a9897512f2 0x25e2002c0030016 0x1400388ff1602) (w 0x25142f3800e800b 0xfe2003c8390512 0x260e381dd1856 0x22bc099805b0435))) (q (q (w 0x39461583268017 0x1c64004800b01be 0x42c2938ceb0f3a 0x6c47f850b0252) (w 0x254c527897d0ace 0x179435783090006 0x68c344896b004a 0x264bc802d000a)) (q (w 0x2441c8b410431 0x942f28979005a 0x10a004c96b000a 0x179c4af85ad0032) (w 0x2e4ba85e5128a 0x3645780890435 0xdc40980870435 0x42c67589910f4a)))))) (q (q (q (q (q (w 0x25d4005800d1072 0x25f447f85670012 0x142c4578a4f0036 0x25e4016800312a6) (w 0x25ac00280250bca 0x23fc698897c8013 0x1aa458080070d32 0x17944bc800312a6)) (q (w 0x24544b58005004a 0x180a003c9750012 0x245469888391162 0x1c228897d0012) (w 0x254c4bc8005005a 0x52c008400b8006 0x7443c400d828a 0x122c285803d0242))) (q (q (w 0x20e4003845112fa 0x149c0408953122a 0xb4004869d001a 0x2c47f8a190006) (w 0x25e44b580250bca 0xe74668400f800a 0x33c42d87a90a8e 0x1dc3c1800f01e2)) (q (w 0x20e429381e90102 0x23fc34e8a19001a 0x942f2850b0016 0x2448a848b12d6) (w 0x1c228897d0ace 0x254c4bc8005005a 0x142c668400b8006 0x35f442d400d8ace)))) (q (q (q (w 0xe74129800d0a8e 0x245424587a90692 0x25f400189530012 0x1a74002800708a2) (w 0x364bc802d062a 0xd9401882150331 0xf5c22b830b06fa 0x262412982fb1766)) (q (w 0x1e0c09084030966 0x216c3d280f90b1e 0x33ac29f85471322 0x3407f80cf125e) (w 0x159c245850b115e 0x2c003845112fa 0x7a401683150d3a 0x149c4a98009122a))) (q (q (w 0x179450c80030252 0x144bc896b004a 0xf9c24b8014801b 0x1a1c1d58033075a) (w 0x15042a2859f0fda 0x24bc3ce8ab310f2 0x3fc1b78ceb0242 0x3401e8789120a)) (q (w 0x4a40f48527086a 0x2454245850b1262 0x25f42b3865f0012 0xc4a9800708a2) (w 0x179450c802d0d3a 0x144bc896b004a 0xf4482854a801b 0x20e400f8013065e))))) (q (q (w 0x122c34e8315001a 0x25f42b38009122a 0x14016800708a2 0x36001895312f2) (w 0xe9c2b3848b0025 0x3447f8d311072 0xb4003845112fa 0xc4a98979000a)) (q (w 0x146a001c009122a 0x198c1cc400d8466 0x1c0058003001a 0x25e4002802d0012) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h43 h58 h59 h62 h92 h114 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z814,(R u101 (R u65 Z1692 65) 101),Z2681⟩,⟨⟨Z183,(R Z3983 u26 26),Z183,Z183⟩,(R Z1036 u92 92),(R u101 Z1934 101),(R Z2911 u128 128)⟩,⟨⟨(R u43 Z516 43),Z4064,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1222,(R u43 (R Z2192 u41 41) 43),Z3337⟩,⟨Z697,Z1536,Z2428,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3923 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z868 65) 85),(R u43 Z1782 43),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4007,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z3038 121)⟩,⟨⟨Z555,Z4089,Z555,Z555⟩,Z1320,Z2268,Z3463⟩,⟨Z747,Z1557,(R Z2482 u128 128),Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,Z1840,Z2823⟩,⟨⟨Z402,Z4025,Z402,Z402⟩,(R u85 Z1156 85),Z2025,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z595,Z4110,Z595,Z595⟩,Z1384,(R u42 Z2330 42),Z3524⟩,⟨Z774,Z1588,(R (R u114 Z2592 114) u122 122),Z3795⟩⟩,⟨⟨⟨Z157,Z3963,Z157,Z157⟩,Z983,(R u101 Z1890 101),Z2865⟩,⟨⟨(R u42 Z463 42),(R Z4045 u26 26),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1193,Z2054,(R Z3262 u128 128)⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,(R u85 Z1482 85),Z2385,Z3618⟩,⟨Z792,Z1627,Z2645,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,Z818,Z1712,(R u114 Z2685 114)⟩,⟨⟨Z187,Z3987,Z187,Z187⟩,(R Z1041 u92 92),(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨(R u43 Z521 43),Z4070,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1226,Z2223,Z3408⟩,⟨Z708,Z1540,Z2456,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z906 u50 50),Z1798,Z2769⟩,⟨⟨Z333,(R Z4011 u60 60),Z333,Z333⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2272 u106 106) u107 107),Z3491⟩,⟨Z754,Z1562,(R Z2486 u128 128),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,(R u65 Z116 65),(R u65 Z116 65)⟩,Z956,Z1852,Z2839⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,(R u85 Z1166 85),Z2031,Z3219⟩,⟨⟨Z604,Z4134,Z604,Z604⟩,(R Z1391 u92 92),(R u42 Z2347 42),Z3575⟩,⟨Z778,Z1595,Z2604,Z3823⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,Z994,(R u101 Z1895 101),Z2881⟩,⟨⟨(R u42 Z477 42),(R Z4049 u26 26),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1200,Z2058,Z3274⟩,⟨⟨Z656,(R Z4157 u60 60),Z656,Z656⟩,(R u85 Z1490 85),(R u43 Z2389 43),Z3635⟩,⟨Z796,Z1631,Z2654,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3915 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z822,(R u114 Z1750 114),(R u114 Z2689 114)⟩,⟨⟨Z261,Z3992,Z261,Z261⟩,(R u85 Z1060 85),Z1958,(R u121 Z2942 121)⟩,⟨⟨(R u43 Z532 43),Z4075,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1230,(R u43 Z2228 43),Z3433⟩,⟨Z717,Z1544,Z2461,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,(R Z1815 u107 107),Z2793⟩,⟨⟨Z344,Z4015,Z344,Z344⟩,(R u85 Z1107 85),Z2009,(R u121 Z3132 121)⟩,⟨⟨Z582,(R Z4099 u62 62),Z582,Z582⟩,Z1347,(R u101 Z2304 101),Z3508⟩,⟨Z763,Z1579,(R u114 Z2571 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,Z1859,Z2849⟩,⟨⟨(R u65 Z437 65),(R Z4034 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),Z2044,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z614 u92 92),(R Z4138 u60 60),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1400,Z2369,Z3602⟩,⟨Z782,Z1599,(R Z2619 u59 59),Z3829⟩⟩,⟨⟨⟨Z174,Z3975,Z174,Z174⟩,Z1006,(R u101 (R Z1904 u69 69) 101),Z2886⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,Z1214,(R u58 (R u42 Z2133 42) 58),Z3319⟩,⟨⟨(R Z669 u69 69),Z4161,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1503,(R u43 Z2400 43),Z3652⟩,⟨Z806,(R (R Z1654 u92 92) u128 128),(R (R Z2671 u50 50) u60 60),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,Z830,Z1765,Z2693⟩,⟨⟨Z288,Z4000,Z288,Z288⟩,(R u85 Z1068 85),(R u37 Z1971 37),(R u121 Z3026 121)⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,(R u121 Z1271 121),(R u42 Z2236 42),Z3439⟩,⟨Z721,Z1550,Z2468,Z3721⟩⟩,⟨⟨⟨Z87,(R Z3938 u62 62),Z87,Z87⟩,(R u114 Z929 114),Z1822,Z2803⟩,⟨⟨Z359,Z4019,Z359,Z359⟩,(R u85 Z1111 85),Z2018,(R u121 Z3144 121)⟩,⟨⟨Z590,Z4105,Z590,Z590⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2320 101),Z3515⟩,⟨Z770,Z1584,(R u114 Z2586 114),Z3789⟩⟩,⟨⟨⟨Z139,(R Z3958 u60 60),Z139,Z139⟩,Z979,Z1869,Z2854⟩,⟨⟨(R u65 Z449 65),(R Z4038 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,Z2049,(R Z3258 u128 128)⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R u21 Z1455 21),(R Z2377 u106 106),Z3614⟩,⟨Z787,Z1605,Z2641,Z3854⟩⟩,⟨⟨⟨Z178,(R Z3979 u62 62),Z178,Z178⟩,Z1012,(R u37 Z1911 37),(R Z2907 u128 128)⟩,⟨⟨Z502,Z4060,Z502,Z502⟩,Z1218,(R u43 Z2175 43),Z3327⟩,⟨⟨Z677,(R (R Z4165 u60 60) u62 62),Z677,Z677⟩,Z1529,Z2416,Z3658⟩,⟨Z810,(R (R Z1658 u92 92) u128 128),(R u114 Z2677 114),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,Z815,(R u101 (R u65 Z1698 65) 101),Z2682⟩,⟨⟨Z184,(R Z3984 u26 26),Z184,Z184⟩,(R Z1037 u92 92),(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨Z518,Z4065,Z518,Z518⟩,Z1223,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3339⟩,⟨Z701,Z1537,(R Z2429 u107 107),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z873 65) 85),(R u43 Z1785 43),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4008,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u121 Z3040 121)⟩,⟨⟨(R Z560 u107 107),Z4090,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1331,Z2269,Z3465⟩,⟨Z749,Z1558,Z2483,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,Z945,Z1842,Z2832⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R u85 Z1157 85),Z2028,(R Z3209 u122 122)⟩,⟨⟨Z598,(R Z4111 u60 60),Z598,Z598⟩,(R Z1388 u92 92),(R u42 Z2336 42),Z3525⟩,⟨Z775,Z1589,(R (R u114 Z2593 114) u122 122),Z3810⟩⟩,⟨⟨⟨Z158,(R Z3964 u26 26),Z158,Z158⟩,Z984,(R u101 Z1891 101),Z2869⟩,⟨⟨(R u42 Z466 42),(R Z4046 u26 26),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1196,Z2055,Z3263⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,(R u85 Z1484 85),Z2386,Z3619⟩,⟨Z793,Z1628,Z2646,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,(R u42 Z1723 42),(R u114 Z2686 114)⟩,⟨⟨Z190,Z3988,Z190,Z190⟩,(R u21 Z1044 21),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨(R u43 Z522 43),Z4072,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1227,(R u43 (R u42 Z2224 42) 43),Z3412⟩,⟨Z710,Z1541,Z2457,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3928,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z908 u26 26) u50 50),Z1801,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z334,(R Z4012 u60 60),Z334,Z334⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z566,Z4096,Z566,Z566⟩,(R Z1339 u122 122),(R (R Z2273 u106 106) u107 107),Z3495⟩,⟨Z756,Z1563,(R Z2487 u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,Z1853,Z2840⟩,⟨⟨(R u1 Z408 1),(R Z4031 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),Z2034,Z3221⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,(R Z1392 u92 92),(R Z2353 u62 62),Z3577⟩,⟨Z779,Z1596,(R (R Z2615 u49 49) u59 59),Z3825⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z997,(R u101 Z1896 101),Z2882⟩,⟨⟨(R Z480 u26 26),Z4050,(R Z480 u26 26),(R Z480 u26 26)⟩,Z1201,Z2060,Z3284⟩,⟨⟨Z657,(R Z4158 u62 62),Z657,Z657⟩,(R u85 Z1493 85),Z2392,Z3642⟩,⟨Z797,Z1632,Z2657,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3916 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z823,Z1751,Z2690⟩,⟨⟨Z262,Z3993,Z262,Z262⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z533,(R Z4076 u60 60),Z533,Z533⟩,Z1231,(R u43 Z2230 43),Z3434⟩,⟨Z718,Z1545,Z2462,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z924 114),(R Z1817 u107 107),Z2794⟩,⟨⟨Z346,Z4016,Z346,Z346⟩,(R u85 Z1108 85),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z587,(R Z4100 u62 62),Z587,Z587⟩,Z1349,(R u101 Z2307 101),Z3510⟩,⟨Z764,Z1580,(R u114 Z2574 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,Z1865,Z2850⟩,⟨⟨(R u65 Z441 65),(R Z4035 u26 26),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),Z2045,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R Z615 u92 92),(R Z4139 u62 62),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1402,Z2370,Z3604⟩,⟨Z783,Z1600,(R (R Z2620 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨Z175,Z3976,Z175,Z175⟩,Z1007,Z1905,Z2889⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,Z1215,(R u58 (R u42 Z2134 42) 58),Z3321⟩,⟨⟨(R Z670 u69 69),(R Z4162 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1514,(R u43 Z2401 43),Z3653⟩,⟨Z807,(R (R Z1655 u92 92) u128 128),(R u114 Z2674 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z836 1) 21),(R u43 Z1770 43),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z291,Z4003,Z291,Z291⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u121 Z3027 121)⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,(R u121 Z1274 121),Z2241,Z3446⟩,⟨Z722,Z1551,Z2472,Z3722⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,Z930,Z1825,Z2806⟩,⟨⟨Z380,Z4020,Z380,Z380⟩,(R u85 Z1112 85),Z2019,Z3204⟩,⟨⟨Z591,Z4107,Z591,Z591⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2322 101),Z3519⟩,⟨Z771,Z1585,(R (R u114 Z2588 114) u122 122),Z3791⟩⟩,⟨⟨⟨Z141,(R Z3959 u62 62),Z141,Z141⟩,Z980,Z1870,Z2855⟩,⟨⟨(R u65 Z450 65),(R Z4041 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1189,Z2050,(R Z3259 u128 128)⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,(R u85 Z1475 85),(R Z2380 u106 106),Z3615⟩,⟨Z789,Z1606,Z2642,Z3861⟩⟩,⟨⟨⟨Z180,Z3980,Z180,Z180⟩,Z1013,(R u37 Z1913 37),Z2908⟩,⟨⟨(R Z507 u106 106),Z4061,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1219,(R u43 Z2177 43),Z3328⟩,⟨⟨Z683,(R Z4166 u60 60),Z683,Z683⟩,Z1530,Z2417,Z3660⟩,⟨Z811,Z1659,Z2678,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z816,(R u101 (R u65 Z1703 65) 101),Z2683⟩,⟨⟨Z185,Z3985,Z185,Z185⟩,(R Z1039 u92 92),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨(R u43 Z519 43),Z4066,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1224,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3341⟩,⟨Z704,Z1538,(R Z2434 u107 107),Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3925,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z875 65) 85),Z1788,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z300,Z4009,Z300,Z300⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3086⟩,⟨⟨(R Z561 u107 107),Z4092,(R Z561 u107 107),(R Z561 u107 107)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2270 u106 106) u107 107),Z3467⟩,⟨Z751,Z1559,(R Z2484 u128 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3944 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,Z946,Z1843,Z2837⟩,⟨⟨Z404,Z4028,Z404,Z404⟩,(R u85 Z1158 85),Z2029,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z600,(R Z4112 u62 62),Z600,Z600⟩,(R Z1389 u92 92),(R u42 Z2340 42),Z3572⟩,⟨Z776,Z1591,Z2594,Z3816⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z985,(R u101 Z1892 101),Z2878⟩,⟨⟨(R u42 Z472 42),(R (R Z4047 u26 26) u60 60),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1197,Z2056,Z3272⟩,⟨⟨Z648,Z4155,Z648,Z648⟩,(R u85 Z1487 85),(R u43 Z2387 43),Z3620⟩,⟨Z794,Z1629,Z2647,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,(R u42 Z1727 42),(R u114 Z2687 114)⟩,⟨⟨Z191,Z3990,Z191,Z191⟩,(R u21 Z1052 21),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨(R u43 Z528 43),Z4073,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1228,(R u43 (R u42 Z2225 42) 43),Z3424⟩,⟨Z715,Z1542,Z2458,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3931,(R u65 Z66 65),(R u65 Z66 65)⟩,Z920,(R Z1812 u107 107),(R u114 Z2790 114)⟩,⟨⟨Z335,(R Z4013 u62 62),Z335,Z335⟩,(R u85 Z1105 85),(R u101 Z1999 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z567,(R Z4097 u60 60),Z567,Z567⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),Z3505⟩,⟨Z757,Z1569,(R u121 (R u114 Z2516 114) 121),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,Z1855,Z2841⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R Z4032 u62 62),(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1168 85),Z2042,Z3231⟩,⟨⟨(R Z612 u92 92),Z4136,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1393,Z2358,Z3578⟩,⟨Z780,Z1597,(R (R Z2616 u49 49) u59 59),Z3826⟩⟩,⟨⟨⟨Z172,Z3972,Z172,Z172⟩,Z999,(R u101 Z1898 101),Z2884⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,Z1202,(R u121 Z2109 121),Z3317⟩,⟨⟨Z660,(R Z4159 u62 62),Z660,Z660⟩,Z1496,(R u43 Z2394 43),Z3644⟩,⟨Z804,Z1634,Z2666,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3917,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z828,(R u114 Z1754 114),Z2691⟩,⟨⟨Z284,Z3994,Z284,Z284⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨Z539,(R Z4077 u62 62),Z539,Z539⟩,(R u121 Z1265 121),(R u43 Z2232 43),Z3436⟩,⟨Z719,Z1546,Z2465,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z925 114),Z1818,(R u114 Z2796 114)⟩,⟨⟨(R Z349 u69 69),(R Z4017 u26 26),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),Z2016,(R u121 Z3138 121)⟩,⟨⟨Z588,Z4101,Z588,Z588⟩,Z1358,(R u101 Z2311 101),Z3512⟩,⟨Z765,Z1582,(R u114 Z2579 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,Z971,Z1866,Z2851⟩,⟨⟨(R u65 Z443 65),(R Z4036 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,Z2046,(R Z3236 u59 59)⟩,⟨⟨(R Z616 u92 92),Z4140,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1411,Z2371,Z3612⟩,⟨Z784,Z1601,Z2627,Z3831⟩⟩,⟨⟨⟨Z176,Z3977,Z176,Z176⟩,Z1010,(R u37 Z1907 37),Z2897⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1216,(R u42 Z2135 42),Z3322⟩,⟨⟨Z671,(R Z4163 u62 62),Z671,Z671⟩,(R (R Z1525 u26 26) u62 62),Z2411,Z3654⟩,⟨Z808,(R Z1656 u128 128),(R u114 Z2675 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z842 1) 21),(R u43 Z1773 43),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z293,Z4004,Z293,Z293⟩,Z1076,Z1983,(R u121 Z3029 121)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,(R u121 Z1277 121),Z2266,Z3451⟩,⟨Z723,Z1553,Z2474,Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3940,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1831,Z2811⟩,⟨⟨Z400,Z4021,Z400,Z400⟩,Z1129,Z2023,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z592,Z4108,Z592,Z592⟩,(R Z1366 u59 59),Z2325,Z3521⟩,⟨Z772,Z1586,(R (R u114 Z2589 114) u122 122),Z3792⟩⟩,⟨⟨⟨Z149,Z3960,Z149,Z149⟩,Z981,(R u37 (R Z1888 u5 5) 37),Z2856⟩,⟨⟨Z455,(R Z4043 u26 26),Z455,Z455⟩,Z1190,Z2051,(R Z3260 u128 128)⟩,⟨⟨Z622,(R Z4151 u60 60),Z622,Z622⟩,(R u85 Z1478 85),Z2382,Z3616⟩,⟨Z790,Z1612,Z2643,Z3866⟩⟩,⟨⟨⟨Z181,Z3981,Z181,Z181⟩,Z1014,(R u101 Z1932 101),(R Z2909 u128 128)⟩,⟨⟨(R Z510 u106 106),(R Z4062 u60 60),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1220,(R u43 Z2188 43),Z3333⟩,⟨⟨Z687,(R Z4167 u62 62),Z687,Z687⟩,Z1532,Z2418,Z3661⟩,⟨Z812,(R u37 (R u1 Z1666 1) 37),Z2679,(R Z3901 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,Z817,(R u101 (R u65 Z1704 65) 101),(R u114 Z2684 114)⟩,⟨⟨Z186,Z3986,Z186,Z186⟩,(R Z1040 u92 92),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨Z520,Z4067,Z520,Z520⟩,Z1225,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3359⟩,⟨Z706,Z1539,Z2435,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1797,Z2753⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z562 u107 107),Z4094,(R Z562 u107 107),(R Z562 u107 107)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2271 u106 106) u107 107),Z3489⟩,⟨Z753,Z1560,(R Z2485 u128 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3945,(R u65 Z115 65),(R u65 Z115 65)⟩,Z954,Z1844,Z2838⟩,⟨⟨Z405,Z4029,Z405,Z405⟩,(R u85 Z1159 85),Z2030,Z3211⟩,⟨⟨Z602,Z4113,Z602,Z602⟩,(R Z1390 u92 92),(R u42 Z2342 42),Z3574⟩,⟨Z777,Z1592,Z2600,Z3820⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,Z989,(R u101 Z1894 101),Z2880⟩,⟨⟨(R u42 Z474 42),(R (R Z4048 u26 26) u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1199,Z2057,Z3273⟩,⟨⟨Z651,(R Z4156 u60 60),Z651,Z651⟩,(R u85 Z1488 85),(R u43 Z2388 43),Z3632⟩,⟨Z795,Z1630,Z2653,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,Z821,(R Z1735 u50 50),(R u114 Z2688 114)⟩,⟨⟨Z258,Z3991,Z258,Z258⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u121 Z2941 121)⟩,⟨⟨(R u43 Z531 43),Z4074,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1229,(R u43 (R u42 Z2227 42) 43),Z3432⟩,⟨Z716,Z1543,Z2460,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z922 114),(R Z1813 u107 107),(R u114 Z2792 114)⟩,⟨⟨Z343,(R Z4014 u62 62),Z343,Z343⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z576,(R Z4098 u60 60),Z576,Z576⟩,Z1341,(R (R Z2299 u41 41) u61 61),Z3506⟩,⟨Z762,Z1572,(R u114 Z2568 114),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,Z968,Z1858,Z2842⟩,⟨⟨(R u65 Z434 65),Z4033,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),Z2043,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z613,Z4137,Z613,Z613⟩,Z1399,Z2365,Z3579⟩,⟨Z781,Z1598,(R (R Z2618 u49 49) u59 59),Z3828⟩⟩,⟨⟨⟨Z173,Z3974,Z173,Z173⟩,Z1004,(R u101 Z1901 101),Z2885⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,Z1213,(R (R Z2112 u106 106) u107 107),Z3318⟩,⟨⟨(R Z668 u69 69),Z4160,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,(R u43 Z2399 43),Z3651⟩,⟨Z805,(R Z1653 u92 92),(R (R Z2668 u50 50) u60 60),Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z829,(R Z1760 u106 106),Z2692⟩,⟨⟨Z287,Z3999,Z287,Z287⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,(R u121 Z1268 121),(R u42 Z2234 42),Z3437⟩,⟨Z720,Z1547,Z2466,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3937 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),Z1819,(R u114 Z2797 114)⟩,⟨⟨(R Z352 u69 69),Z4018,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1110 85),Z2017,(R u121 Z3143 121)⟩,⟨⟨Z589,Z4102,Z589,Z589⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2317 101),Z3514⟩,⟨Z768,Z1583,(R u114 Z2580 114),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3957,(R u65 Z130 65),(R u65 Z130 65)⟩,Z972,Z1867,Z2852⟩,⟨⟨(R u65 Z447 65),(R Z4037 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,Z2048,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z617 u92 92),Z4148,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1449 21),Z2375,Z3613⟩,⟨Z785,Z1603,Z2630,Z3832⟩⟩,⟨⟨⟨Z177,(R Z3978 u60 60),Z177,Z177⟩,Z1011,(R u37 Z1908 37),(R Z2906 u128 128)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1217,(R u42 (R Z2139 u41 41) 42),Z3325⟩,⟨⟨Z674,Z4164,Z674,Z674⟩,Z1527,Z2412,Z3656⟩,⟨Z809,(R (R Z1657 u92 92) u128 128),(R u114 Z2676 114),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z862 65) 85),(R u43 Z1774 43),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z294 u69 69),Z4006,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨⟨Z550,Z4086,Z550,Z550⟩,Z1282,Z2267,Z3458⟩,⟨Z724,Z1554,Z2476,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3941,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1839,Z2814⟩,⟨⟨Z401,Z4022,Z401,Z401⟩,(R u21 Z1142 21),Z2024,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z593,Z4109,Z593,Z593⟩,(R (R Z1367 u25 25) u59 59),Z2329,Z3522⟩,⟨Z773,Z1587,(R (R u114 Z2591 114) u122 122),Z3793⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z982,(R u101 Z1889 101),Z2859⟩,⟨⟨Z459,(R Z4044 u26 26),Z459,Z459⟩,Z1191,Z2052,(R Z3261 u128 128)⟩,⟨⟨(R Z642 u5 5),(R Z4152 u62 62),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1481 85),(R u43 Z2383 43),Z3617⟩,⟨Z791,Z1613,Z2644,Z3868⟩⟩,⟨⟨⟨Z182,Z3982,Z182,Z182⟩,Z1015,(R u101 Z1933 101),(R Z2910 u128 128)⟩,⟨⟨Z512,(R Z4063 u62 62),Z512,Z512⟩,Z1221,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3335⟩,⟨Z694,Z1533,Z2424,Z3665⟩,⟨Z813,(R u37 (R u1 Z1672 1) 37),Z2680,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
