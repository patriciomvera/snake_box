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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 7315497029) (lf 16980598973)) (node (node (lf 92919001391241) (lf 2031683) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 1777753) (lf 3375401)) (node (lf 1677910023) (lf 1396149973036613654) (lf 12986944727638820388896) (lf 3424615)) (node (lf 86441664369572614550798358) (lf 11806208975238779502624) (lf 1941739) (lf 16644243480))) (node (node (node (lf 4630814725) (lf 1597620) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 7449731143) (lf 17114833089)) (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 123159866572952) (lf 3326269)) (node (lf 1253401) (lf 16845889723) (lf 1044961022799544484) (lf 3539313)) (node (lf 53328528793629) (lf 11953832472922519257092) (lf 69826572574823) (lf 131951865233436))) (node (node (node (lf 4764917767) (lf 15302311990) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 62128917192783) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 6241755165) (lf 3457353)) (node (lf 972865490711134356) (lf 139100905906333) (lf 8781695141208057757862) (lf 10939924496)) (node (lf 88521357631633) (lf 1035941177349128326) (lf 13577312605488510992464) (lf 16644292638))) (node (node (node (lf 40134925950981) (lf 131954281152576) (lf 40134925950981) (lf 40134925950981)) (lf 1532067) (lf 123709085524113) (lf 3178773)) (node (node (lf 10182728842672787832836) (lf 17047683198) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550856883) (lf 69825498701903) (lf 3424599)) (node (lf 1286173) (lf 106115691372703) (lf 132506789404873) (lf 86871619387416)) (node (lf 1335331) (lf 8560226109437932765320) (lf 17114800375) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 14027432077) (lf 2089087)) (node (node (lf 15944059559941) (lf 17046683715) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 6510288969) (lf 3522857)) (node (lf 3691175943) (lf 1107986125593821334) (lf 15101304993) (lf 3178857)) (node (lf 105014032031895) (lf 12953575585) (lf 1941613) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 15436513382) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 14027448519) (lf 16980582641)) (node (node (lf 113810124955783) (lf 16644833376) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688745) (lf 1558297154291458074) (lf 3440961)) (node (lf 31337759301641) (lf 35738221912093) (lf 61029942616135) (lf 3219847)) (node (lf 53328528793617) (lf 1026932878448541828) (lf 140203907735783) (lf 10603487262))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 53331750363153) (lf 3293443)) (node (node (lf 10134659219) (lf 16107044971) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 139103322218701) (lf 3244363)) (node (lf 1269787) (lf 69823350956091) (lf 1908841) (lf 105562780467216)) (node (lf 106113677910169) (lf 44535120437257) (lf 13577312604388730732592) (lf 11275624488))) (node (node (node (lf 40134926082057) (lf 13422362691) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 119860928987282) (lf 3424537)) (node (lf 86321931657349) (lf 103366241173652) (lf 8523603999) (lf 3391835)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 136905372803301) (lf 12080840728)) (node (lf 1368227) (lf 12175328519692063703106) (lf 17114783927) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 15771959336) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 15906611405) (lf 210015244501054)) (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 6510288921) (lf 3326251)) (node (lf 87421443301511) (lf 35737953558553) (lf 8634112179769926238370) (lf 3211631)) (node (lf 7010483411371519295630) (lf 581699) (lf 132507057823917) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 2031796) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 16040714439) (lf 16980517057)) (node (node (lf 82209907429036952849055752) (lf 1867883) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 14698569883) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 1612349146718330918) (lf 3408255)) (node (lf 35736342732817) (lf 4899528711) (lf 140203773452463) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 123709085573321) (lf 3482023)) (node (node (lf 14161207443) (lf 2064491) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320616) (lf 1008927827197264028) (lf 3359055)) (node (lf 120407194837147) (lf 69823350956079) (lf 62129453998121) (lf 15302000656)) (node (lf 106113677893785) (lf 99135754527527676485861384) (lf 2056439) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 1867843) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 6376071239) (lf 3277083)) (node (lf 702645114753925252) (lf 1499191) (lf 140202699514015) (lf 3408225)) (node (lf 121506572181645) (lf 140200551833759) (lf 136904835899561) (lf 13087473688)) (node (lf 10773096719422698307588) (lf 1794255) (lf 136905708339416) (lf 16107462768)))) (node (node (node (node (lf 1409359877) (lf 139649252048936) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 1695823) (lf 9408965512754617893054)) (node (node (lf 774704907479523460) (lf 16644636744) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 123709622395033) (lf 3473719)) (node (lf 100615985488007) (lf 4094124059) (lf 128108474179749) (lf 3441009)) (node (lf 8191210140627843072142) (lf 1859779) (lf 8855504637150434525356) (lf 15302098972))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 89464347790445215167578120) (lf 8781650092566125265038) (lf 16711950529)) (node (node (lf 7674566190327676371080) (lf 2064612) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695639569) (lf 6241869853) (lf 3342663)) (node (lf 119307280507017) (lf 139101174472885) (lf 127008828350631) (lf 3539327)) (node (lf 53328528744465) (lf 127007486189767) (lf 9372026984762365821102) (lf 15302115358))) (node (node (node (lf 40133852209159) (lf 15302393920) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 123709085556937) (lf 3326217)) (node (node (lf 1946329107) (lf 16644964464) (lf 1946329107) (lf 1946329107)) (lf 8855301943827363070096) (lf 53332690034719) (lf 3473749)) (node (lf 120409073901723) (lf 96114251522628260181950494) (lf 136904835916005) (lf 16644177936)) (node (lf 123705863905425) (lf 128107668906181) (lf 2056371) (lf 1335363))) (node (node (node (lf 110510650499205) (lf 1925187) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 1540282755513368598) (lf 3227941)) (node (lf 17044108140551) (lf 1396149973103861798) (lf 12986944728738600517712) (lf 3514795)) (node (lf 8117414157133615939724) (lf 1581121) (lf 132506789159081) (lf 126454038577176)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 17114816731) (lf 2064547))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 7315628109) (lf 16980484317)) (node (node (lf 110511187435657) (lf 2031811) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 794713) (lf 3424553)) (node (lf 3691192343) (lf 855784546461073558) (lf 123710025212121) (lf 3457383)) (node (lf 122606352326811) (lf 11806208975238511067168) (lf 1958123) (lf 16912678936))) (node (node (node (lf 9463472261) (lf 13423247432) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 5302181903) (lf 17114800369)) (node (node (lf 96217938927759) (lf 15033262176) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 136354476007576) (lf 3326271)) (node (lf 18143619768341) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 3252619)) (node (lf 35736342749209) (lf 125907840344261) (lf 69826572574799) (lf 16644276252))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 62127843418185) (lf 3195139)) (node (node (lf 1204243) (lf 16644882534) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 12839366271999406604316) (lf 3490121)) (node (lf 972861642219094152) (lf 9298023808194401632412) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 106113677910173) (lf 1646665) (lf 13577312605488510992432) (lf 16912728094))) (node (node (node (lf 22541666230281) (lf 16644571200) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 132505178546321) (lf 3211543)) (node (node (lf 86321931657363) (lf 17047715966) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 69825498701855) (lf 3473751)) (node (lf 33537319477275) (lf 106115691307167) (lf 136904835915977) (lf 10200834072)) (node (lf 303139) (lf 8560262138234951729288) (lf 16712130791) (lf 1867811)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 30239321546759) (lf 14832738501) (lf 69826438225983)) (node (node (lf 42333143965709) (lf 17047249022) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 6510288921) (lf 3244331)) (node (lf 84022336846697872777953286) (lf 1107989974220062870) (lf 15101272273) (lf 3228009)) (node (lf 122606218076311) (lf 869299194305052832) (lf 62129722466349) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 1474667) (lf 10000375941) (lf 10000375941)) (lf 6715398561535624495238) (lf 14966989007) (lf 16980582625)) (node (node (lf 113811198828687) (lf 16913268832) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622097) (lf 14832853203) (lf 3473729)) (node (lf 84628054144109948558278664) (lf 1423171021246398492) (lf 57731273252903) (lf 3416479)) (node (lf 53330676293663) (lf 1630279) (lf 132507192058063) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 16644489270) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 62127843385361) (lf 3326211)) (node (node (lf 10403094675) (lf 16108052592) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 123709890863261) (lf 3260747)) (node (lf 10404369013426501156891) (lf 35738356211759) (lf 62129454243913) (lf 13087408144)) (node (lf 123705863954585) (lf 99135754527527676485877828) (lf 16175194349) (lf 1474595))) (node (node (node (lf 79791760533807327459983364) (lf 13423370312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 761925) (lf 3473689)) (node (lf 99516339658901) (lf 99517749035156) (lf 123710025195679) (lf 3178845)) (node (lf 121506840682651) (lf 140200551866527) (lf 132506789388489) (lf 100065759117336)) (node (lf 1466531) (lf 1695949) (lf 16577781943) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 14832738445) (lf 1720444884026638398)) (node (node (lf 95118293049477) (lf 13422649416) (lf 95118293049477) (lf 95118293049477)) (lf 11879702671) (lf 5973286937) (lf 3359031)) (node (lf 100615985504407) (lf 31339772715033) (lf 130307497681093) (lf 3285391)) (node (lf 8191075032088930599054) (lf 1614019) (lf 139104127590605) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 2064564) (lf 13221666949) (lf 13221666949)) (lf 57727112241161) (lf 13893165199) (lf 16980385985)) (node (node (lf 79724190736521) (lf 1925348) (lf 79724190736521) (lf 79724190736521)) (lf 62126769446957) (lf 9224371956933029675162) (lf 3178821)) (node (lf 84628054252200188107194376) (lf 139100906021021) (lf 1612345848116068390) (lf 3441023)) (node (lf 53328528777233) (lf 6912860231) (lf 131407143362735) (lf 10603749406))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 132505178595529) (lf 3514795)) (node (node (lf 14161240211) (lf 2064619) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 1826911) (lf 3178833)) (node (lf 120407060603027) (lf 69823350956063) (lf 1621357445551800392) (lf 126453501706256)) (node (lf 123705863938201) (lf 119310502125765) (lf 2023651) (lf 12885426211))) (node (node (node (lf 110511187370119) (lf 1867971) (lf 110511187370119) (lf 110511187370119)) (lf 11879686309) (lf 6376071191) (lf 3522845)) (node (lf 1237015) (lf 34638441930775) (lf 1144037465621479630) (lf 3440993)) (node (lf 6936696433977169445004) (lf 140200551768223) (lf 128108474212521) (lf 109961363914776)) (node (lf 1315075282931302404) (lf 1925327) (lf 17114833147) (lf 2031651)))) (node (node (node (node (lf 2483101701) (lf 12215287862) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 5436465223) (lf 17114833145)) (node (node (lf 918828891648401540) (lf 16913072200) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 136904298930329) (lf 3506487)) (node (lf 711652314142883974) (lf 12819341499) (lf 130307497435301) (lf 3457393)) (node (lf 8191210140077751713934) (lf 1613893) (lf 9298240007368015970476) (lf 126454307012636))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (lf 89464347826474012186542088) (lf 1712209) (lf 1144052859925168320)) (node (node (lf 7674638247921714299016) (lf 17047519358) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446929) (lf 6510321741) (lf 3375433)) (node (lf 119307280490633) (lf 103915996946589) (lf 131407143297191) (lf 83572547584016)) (node (lf 53330676293657) (lf 127007083520135) (lf 1974385) (lf 126454441230366))) (node (node (node (lf 13745036271621) (lf 126456722931776) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 132505178579145) (lf 3457297)) (node (node (lf 1946361877) (lf 16913399920) (lf 1946361877) (lf 1946361877)) (lf 12282405043) (lf 6510338127) (lf 3539285)) (node (lf 981871590655615122) (lf 106115691405495) (lf 128108608659657) (lf 16912613392)) (node (lf 123708011454617) (lf 119310502109321) (lf 1859763) (lf 13422362659))) (node (node (node (lf 92919001325701) (lf 1925315) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 188022797303830) (lf 3309861)) (node (lf 30238650343447) (lf 1396149973103861782) (lf 106389051217826615441096736) (lf 3539297)) (node (lf 8117414155484147122316) (lf 35738356228129) (lf 136904835670185) (lf 10201423896)) (node (lf 125906229469349) (lf 1679437) (lf 17114816699) (lf 17046683683))))) (node (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 14027432133) (lf 16980484285)) (node (node (lf 110512261177481) (lf 2064451) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 729161) (lf 3457321)) (node (lf 3691175955) (lf 1107989974220161190) (lf 15101321433) (lf 3506535)) (node (lf 105014166282391) (lf 11806208974138999439392) (lf 1925347) (lf 139648178307096))) (node (node (node (lf 10000343173) (lf 15033860192) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 7449862223) (lf 17114800353)) (node (node (lf 113810124972175) (lf 15772418144) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 136354006106264) (lf 3350935)) (node (lf 13745439023113) (lf 1548349) (lf 1062977070777794724) (lf 3449251)) (node (lf 53328528793625) (lf 125907571875973) (lf 69826438291535) (lf 16912711708))) (node (node (node (lf 10134560903) (lf 12214689846) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 62128917192781) (lf 3227907)) (node (node (lf 1543675923) (lf 16913317990) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 139103322218715) (lf 3539273)) (node (lf 972865490711134344) (lf 1564735) (lf 9076870068535266164902) (lf 12080775184)) (node (lf 123705863954589) (lf 40136939708425) (lf 111225344864161882050265136) (lf 139648580960286))) (node (node (node (lf 40133852274697) (lf 16913006656) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 8855446076609906966672) (lf 3375385)) (node (lf 99516071190675) (lf 103915996881045) (lf 8523604059) (lf 3490135)) (node (lf 33537319477269) (lf 140200686117023) (lf 136904835915945) (lf 10939990040)) (node (lf 319523) (lf 8560262142083443769480) (lf 16712130743) (lf 1867939)))) (node (node (node (node (lf 1335431) (lf 15302197288) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 15906480325) (lf 210015244632158)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 5973286937) (lf 3260715)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 8302034753247350751392) (lf 3178861)) (node (lf 122606218076303) (lf 1597507) (lf 1639370194860736556) (lf 12080873500))) (node (node (node (lf 11074117765) (lf 1925300) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 16040730831) (lf 16980582593)) (node (node (lf 927837190414786694) (lf 139653010145376) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446959) (lf 14967070931) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 106115557187765) (lf 61029808136231) (lf 3359103)) (node (lf 35736342732825) (lf 5302198343) (lf 132507192058031) (lf 12080889886))) (node (node (node (lf 11208417415) (lf 16912924726) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957384) (lf 62128917192721) (lf 3350935)) (node (node (lf 14161191059) (lf 2031723) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 139103322218653) (lf 3293515)) (node (lf 87421711769747) (lf 35738356211743) (lf 62129454243881) (lf 109960827043856)) (node (lf 106113677910161) (lf 99135754527523827993837576) (lf 16175177905) (lf 1474723))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 6241689621) (lf 3490073)) (node (lf 99516071190661) (lf 846776247694688404) (lf 123710025097375) (lf 3318163)) (node (lf 121506572230797) (lf 105015642808479) (lf 132506789388457) (lf 105563317338136)) (node (lf 1859747) (lf 1925325) (lf 16712130777) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 16644374568) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 15906480269) (lf 17114718431)) (node (node (lf 112710479093893) (lf 15772221512) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 53332287234073) (lf 3408183)) (node (lf 100615582834823) (lf 35737953443865) (lf 130307766132933) (lf 3342703)) (node (lf 8191210140627843104918) (lf 1630403) (lf 139104127590573) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 17047126142) (lf 13221798021) (lf 13221798021)) (lf 89462576903014139050622984) (lf 16040845519) (lf 16712081633)) (node (node (lf 114908697043081) (lf 16107995248) (lf 114908697043081) (lf 114908697043081)) (lf 35737416572945) (lf 1810525) (lf 3227973)) (node (lf 119307280507029) (lf 106115557138605) (lf 13208364209916567142438) (lf 3473791)) (node (lf 53330676293661) (lf 6912794631) (lf 140203773255855) (lf 109961766567966))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 114912858284177) (lf 3547567)) (node (node (lf 1220629) (lf 17046683755) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 6510338139) (lf 3375445)) (node (lf 102815008776339) (lf 69823216705567) (lf 1621353597059530792) (lf 9664552976)) (node (lf 106113677893777) (lf 119310502125705) (lf 2023603) (lf 12886237248))) (node (node (node (lf 110512261111943) (lf 15435874371) (lf 110512261111943) (lf 110512261111943)) (lf 12685025453) (lf 6375923735) (lf 3522847)) (node (lf 17044108140563) (lf 31339772698647) (lf 1843297) (lf 3473761)) (node (lf 8117288054694580748428) (lf 9371810785588751548590) (lf 136905372803273) (lf 123155503644696)) (node (lf 99517413531813) (lf 1794243) (lf 16980599003) (lf 2031779)))) (node (node (node (node (lf 4630585349) (lf 12886376512) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 6376005711) (lf 17114833137)) (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 136903761928345) (lf 3522871)) (node (lf 819738705199775878) (lf 16845873339) (lf 1062977070778040516) (lf 3482023)) (node (lf 1318945) (lf 5167980613) (lf 9298226494919463764140) (lf 10469859356))) (node (node (node (lf 4764803079) (lf 109963377180726) (lf 4764803079) (lf 4764803079)) (lf 89464347826477860678582280) (lf 53331750412361) (lf 1144050660901912768)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 6510321693) (lf 3408201)) (node (lf 720660063086346376) (lf 139100905971885) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 53330676293649) (lf 1035941177416278210) (lf 62129856913489) (lf 15771877406))) (node (node (node (lf 22541666164741) (lf 12885778496) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 114912724066449) (lf 3391763)) (node (node (lf 1677893637) (lf 139654083887216) (lf 1677893637) (lf 1677893637)) (lf 12550840499) (lf 8523620447) (lf 3359063)) (node (lf 981886983818403986) (lf 106115691405471) (lf 128108608659625) (lf 139647641436176)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 1728691) (lf 13423108168))) (node (node (node (lf 110511187370117) (lf 16107044931) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 188022394503190) (lf 3309863)) (node (lf 2080579607) (lf 1396146674501730326) (lf 12986944728738600517664) (lf 3359079)) (node (lf 8117414157133615890572) (lf 11806208975238779568176) (lf 893035) (lf 15771828248)) (node (lf 125905424130181) (lf 6241787981) (lf 9372081034554964132026) (lf 17046986878))))) (node (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 15906513101) (lf 1139548160517701820)) (node (node (lf 110512261243017) (lf 2064579) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488437388) (lf 729113) (lf 3506473)) (node (lf 3691241495) (lf 1107989974220161174) (lf 15101305049) (lf 3539303)) (node (lf 122606352326807) (lf 12953575601) (lf 2056427) (lf 86871887822876))) (node (node (node (lf 11074084997) (lf 1867956) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 100949364644900102929432590) (lf 17114800321)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622121) (lf 6376104027) (lf 3375425)) (node (lf 31338296188951) (lf 35738222026781) (lf 1892455) (lf 3187075)) (node (lf 35736342749201) (lf 918844288368394372) (lf 110621361574202983892762670) (lf 139648446742556))) (node (node (node (lf 11208302727) (lf 15772074038) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 62128917192777) (lf 3252619)) (node (node (lf 1234000593027235859) (lf 139653412798566) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318390276241) (lf 139103053766813) (lf 3162443)) (node (lf 972865490711117960) (lf 35738356244535) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 88521357598865) (lf 44535120453641) (lf 13577312605488242360368) (lf 11274616867))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 14698569875) (lf 3408153)) (node (lf 99516339626131) (lf 103366241173668) (lf 8523604047) (lf 3539287)) (node (lf 51131384602653) (lf 105015911309471) (lf 128108608430249) (lf 92369177608216)) (node (lf 1351843) (lf 8560262142083443753096) (lf 17114783975) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 126455112319016) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 13758931085) (lf 210015244632126)) (node (node (lf 95118293082253) (lf 15302459464) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 6510288969) (lf 3309867)) (node (lf 100615582834835) (lf 35737953558569) (lf 15504023779) (lf 3309933)) (node (lf 122608365592731) (lf 565315) (lf 139104396091621) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 16107602032) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 14966972615) (lf 16980517089)) (node (node (lf 1187857) (lf 15436906598) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 14967070875) (lf 3522881)) (node (lf 84628054252196339615170568) (lf 103916399665309) (lf 1612349146718330950) (lf 3383707)) (node (lf 53328528777241) (lf 6912811079) (lf 140203773452495) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 139650191573046) (lf 13355901063) (lf 13355901063)) (lf 1044931881915941000) (lf 101553901283135817486237712) (lf 3449251)) (node (node (lf 10403111059) (lf 2031851) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 139103053652125) (lf 3342667)) (node (lf 102815008792731) (lf 69823350956087) (lf 57731273269289) (lf 123154966773776)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 8892402629997261095088) (lf 12214255651))) (node (node (node (lf 110510650499207) (lf 15033983072) (lf 110510650499207) (lf 110510650499207)) (lf 7315234853) (lf 1531274456746983444) (lf 3522841)) (node (lf 99516339626117) (lf 103366241058964) (lf 140202699612319) (lf 3375457)) (node (lf 88521223348365) (lf 140200551833775) (lf 136904835899593) (lf 10201096216)) (node (lf 1351717) (lf 1695939) (lf 16712016089) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 16912810024) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 8707854109071898083468) (lf 17114718399)) (node (node (lf 112711552966797) (lf 131954818023496) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 136904298930377) (lf 3424567)) (node (lf 100615985488019) (lf 4228358203) (lf 130307766132901) (lf 3375473)) (node (lf 8191210140627843104910) (lf 1728707) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 105565330604086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347826477860678582308) (lf 16040714383) (lf 16712081601)) (node (node (lf 6493974569610265067656) (lf 2031844) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446953) (lf 6510321755) (lf 3162439)) (node (lf 119307817394327) (lf 106115557138589) (lf 128108608413863) (lf 3506559)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 8855513644349823500462) (lf 123155906297886))) (node (node (node (lf 22541666164743) (lf 123158187999296) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 123709085573265) (lf 3383707)) (node (node (lf 1677893651) (lf 17047576702) (lf 1677893651) (lf 1677893651)) (lf 8855301943827497287824) (lf 69825498701915) (lf 3391829)) (node (lf 120407194820755) (lf 69823216672799) (lf 132506789404901) (lf 131951059927056)) (node (lf 123705863938193) (lf 119311039013061) (lf 2056419) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 188022797303878) (lf 3195173)) (node (lf 1677910035) (lf 34638307581975) (lf 53332690051153) (lf 3490145)) (node (lf 8117414157133615939732) (lf 9371810785588751483038) (lf 136905372803241) (lf 15302066200)) (node (lf 125905692598437) (lf 1925339) (lf 16980598971) (lf 2064419)))) (node (node (node (node (lf 2483200005) (lf 1474627) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 7449747535) (lf 17114833121)) (node (node (lf 87420906365063) (lf 15302656096) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 136354476007624) (lf 3277117)) (node (lf 819742003734659206) (lf 12819325083) (lf 1062977070778040484) (lf 3506545)) (node (lf 35736342749213) (lf 4899512325) (lf 1957999) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 89464347826477860678565896) (lf 62127843434569) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 53332555702301) (lf 3424585)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 9076870068535266394278) (lf 86871082516496)) (node (lf 88521357631641) (lf 927851487757353094) (lf 62129856716849) (lf 131951999451166))) (node (node (node (lf 40133852209157) (lf 15772155968) (lf 40133852209157) (lf 40133852209157)) (lf 1925295) (lf 123709085556881) (lf 3490067)) (node (node (lf 1946329093) (lf 2064632) (lf 1946329093) (lf 1946329093)) (lf 12148170899) (lf 6510338079) (lf 3408215)) (node (lf 981886983952621714) (lf 106115691372719) (lf 136905372803303) (lf 85772107743256)) (node (lf 8265006124671490523280) (lf 7969930299079227113608) (lf 1126035161941164210) (lf 15033172003))) (node (node (node (lf 110512261111941) (lf 16107724912) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 188022797156374) (lf 3326247)) (node (lf 30238247673863) (lf 11437260579666835849238) (lf 12986944728738332016672) (lf 3408231)) (node (lf 1302559) (lf 11806208975238779568160) (lf 909419) (lf 131951596797976)) (node (lf 99517413499013) (lf 7315529805) (lf 16980599021) (lf 12080971816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23960cf834d06fd 0x239e1d7848908ed 0x23a61d984db08ed 0x23ae03680770029) (w 0xc0e18185d50615 0xc2e33487250de5 0x3bc0ff833b05dd 0x23b616d830683ff)) (q (w 0x23be07781f905dd 0x13b40cc804f0871 0x974148829502be 0x23ce2b383e091e3) (w 0x23d6039807d0029 0x11e247bc40f0135 0xba247cc4df0916 0x1cbc36e48fb866e))) (q (q (w 0x14ca47fc6bb11fb 0x194637186510e06 0xebc2a7820d08f2 0x240e39786929203) (w 0x24162ea85db0a7d 0x241e08184870259 0x1992484c5a10c1d 0x243623d890b91fa)) (q (w 0x1b8432787330c21 0x3940768014921f 0x244e397872c9223 0x24560a680e702e5) (w 0x245e08681110029 0x13a448cc90f08f5 0x2476242891b820e 0x20d247cc0fd11f1)))) (q (q (q (w 0x18ac42b491f8c36 0x18e443249218c5a 0x249649088ab1247 0x992493c1cb0289) (w 0x5121b1c35d06c6 0x126c44649298392 0x126444c492b893a 0x1dd2495c92b1152)) (q (w 0x24ac3c08773092e 0x209431588329257 0x1cbc36a492d9062 0x24be23b846f0dba) (w 0x24c6313861b10c9 0x24c4471862d10cd 0x24d639786ee9267 0x24e627f89378e5a))) (q (q (w 0x218a49dc1cb0f81 0x24cc46f88e10c42 0x1c0c38e86e2927b 0x25061b88302927f) (w 0x250e2f48371060d 0x1bc436bc72b0dad 0x13ee24184fb08de 0x1b724a2c58f0a39)) (q (w 0x252623b8947926a 0x1ab437bc6f90ded 0xe044a6c4ff1297 0x2546241846e929f) (w 0x7d40fd88b304c9 0x18424aac1e712a7 0x1cbc3534957869e 0x42e331810a92b3))))) (q (q (q (q (w 0xba2331c9030d4d 0xb14132495b8baa 0x208c24e883092bb 0x25860df819292bf) (w 0xbe24b1c4150c0d 0x162430349658d26 0x1cbc38b4967896a 0x17c24b5c6fd12d3)) (q (w 0x25be2bd896d8bca 0x13fa4b8c6630705 0x1bb436649738dde 0x25d612a83e90d1e) (w 0x11da4bbc2df05d1 0x15ec2f844238846 0x954326869092f3 0x25ee2f483068d23))) (q (q (w 0xe0a4bec3450705 0x10141f2497f9296 0x220c00a498187c6 0xb8c00a49838fea) (w 0x261e19f82e8930b 0x9924c4c2170605 0x2564396436986d2 0x74c0df87b69317)) (q (w 0x79c0f4824a931b 0x264639786fc931f 0xfe24c9c5e90611 0x1a3c12a4995898e) (w 0x25a64b4872c8d1f 0x265e2b382210499 0x54e23381530965 0x1bbc32b86dd08f5)))) (q (q (q (w 0x51a4ccc4ff08cf 0x261a4cdc1d101d6 0x43c00a498785b6 0x222c427899d822a) (w 0x2686331837e933f 0x2da4d1c083027d 0x20c0a249a5811a 0x26a60e38198934f)) (q (w 0xbe22cec59d0b9d 0xa3c1c549ab869e 0x268417c49ad852e 0x123c40449a1869e) (w 0x26c60748146935f 0x26ce34187250d51 0x166a4dac237070a 0x12bc27949b7881a))) (q (q (w 0x26e60cc8191085e 0x8da4ddc1ab0ec1 0x1b9423b49bd83de 0x137417c869b0ca6) (w 0x1c9437049bf869e 0x11dc4e1c7331383 0x271e1a98382938b 0x1c9435f49c98356)) (q (w 0x1a5a4e6c6f31397 0xbe434bc7330e4a 0x19124e8c611139f 0x9fc2cd49d38e46) (w 0x93a4eac51d0a42 0x275e2cd827904fe 0x9922fec5fd0bbd 0x1c9434149d9867a)))))) (q (q (q (q (q (w 0x172411b87190d07 0x1474290858903de 0x276619889d893b7 0x274c36449dd85d2) (w 0x13fa4e9c3e90002 0x24d434949df8dee 0xd3426f830109fe 0x1c8c36449358356)) (q (w 0x278e16d82ea93c3 0x17c24f2c4dd08ed 0x14dc27a85e30942 0xb7413249e78786) (w 0x27ae2c9851c93d3 0x9924f6c5930a3d 0x2652199c3330682 0xcc20b4341899e))) (q (q (w 0xfe413280150b2e 0x5e40a8814f0196 0x165e1a0833302fa 0xfe400a85f502a5) (w 0xd042cb8091011a 0x18424cac1c10683 0x138c27f89ef926e 0xc7c1ba49f186a6)) (q (w 0x192a4f9c1990326 0x17344db464b8c9a 0x147c127852104f2 0x9ec132427983f6) (w 0x23b417582e906ce 0x39c00a464d85b6 0x27d617085de936f 0x1b924fbc62d0f05)))) (q (q (q (w 0x27ee34d89f98df2 0x26e40cb80cf0239 0xd0414c8297044a 0x6ac39d875f0ec2) (w 0x10ec226819d036a 0x13d41ca84f909fa 0x13743be805103d2 0x39c4bb411d8f0a)) (q (w 0x25de47780150683 0xc3c3b38769067e 0x27f61d58395137e 0x1da44ffc0e7130d) (w 0xb841324a018ed6 0x281607789869407 0x1dac50080150ed2 0x47425e875f13fa))) (q (q (w 0x11dc36e86570dde 0x1e0c30d878509ba 0xe543bf89f70eda 0xee4028820703d2) (w 0xeac24189e70ee6 0x4743148782823b 0xb6c4ab876a823b 0x17d432785df0e66)) (q (w 0x11dc27986e1095a 0x186c3b6878509a6 0xeac3b487830c5a 0x13d42f1811d085e) (w 0x177a08ec4830a72 0x12b627984ad0bea 0x193e27e894b06fd 0x1d224a4c94909f9))))) (q (q (q (q (w 0x111c28049e7817e 0x27f64a384fc93ef 0xe0a500c1a511f2 0x17ec1324a07856e) (w 0x28264fd82fc8bf7 0x1a1c361c6f90d85 0x111c11e83cf1417 0x19ba506c2b70aa2)) (q (w 0x3cc098466f8caa 0x284622684fe941f 0x2509c43b0a01 0x2592322c6470c8a) (w 0x53c0ca46478cae 0x2856031813092cb 0x7a41128a03060d 0x286616d82e6942f))) (q (q (w 0xb8450dc3210bbd 0x8940f48265142e 0x1a2632a8688943b 0x5232ac6550d39) (w 0x86c132469d85be 0x111c2a883ce943f 0x2862511c0691443 0x10341d34a258402)) (q (w 0x9e428f85210052 0xc545064a2783f6 0x28ae22383ca9453 0x213a345c68b04a9) (w 0xc541888819043e 0x1b2636483e8945b 0x992517c33712ed 0xcbc1324a31865a)))) (q (q (q (w 0x7e434e432f8676 0x1e4234ec2ef05d2 0x1c6a519c85f065e 0x28d637a871b8e3a) (w 0x22ea51bc5010b92 0x28ee45c8a398c36 0x186c51ec62311b5 0x238c31488dc947f)) (q (w 0x5442594a3f947e 0x28a2259c5f909de 0x36c3d04a2980d2 0x290e01882e89483) (w 0x206a522c27b05d1 0x1b02523c81d0622 0x4cc33586c18e3a 0x292e35483829493))) (q (q (w 0x29260348a491441 0x1e42526c5950a3d 0x199a527c1bb035e 0x18fc00046678dae) (w 0x5440cd463f8c82 0x213410f88168c83 0x294e504847c94a3 0xeac4268a558206)) (q (w 0x26b41154a57840e 0x21943d28337145e 0x7a40ce81bb035e 0x295e2418a5694b3) (w 0x28641748031136d 0x22e24dbc2db065e 0x3340648a1d0402 0x28641748031002a))))))) (q (q (q (q (q (q (w 0x234c2f182db0a72 0x296e1ca81e900a2 0xc7447680d10bbd 0x80400a82650636) (w 0x296c45c85210406 0xb6c2f884a107a6 0x13d42f18395044a 0x14e429b805103d2)) (q (w 0xf4e08e8a5711a6 0x19ac342c71d0d09 0x241c485847c94af 0xf4c419490b8206) (w 0x1e9425e84fc87a7 0x21944998a2f09ba 0x87c4268a590622 0x13f2517c83303d2))) (q (q (w 0x1e9452cc4bd035e 0x213426e8225136e 0x205c18a83131266 0x20cc46981e9145e) (w 0xc4418a8a50945f 0x195c36e89e51266 0xe541e98a2f0dde 0x47424180510756)) (q (w 0x3cc1a288ec87a7 0x280626f8a00945f 0x26da2fdc5870bf5 0x4c2528c1e9044a) (w 0xc5440040ff81fe 0xc4c4014a5b906e 0x24ca52dca5b0622 0x26dc3c84a2d945a)))) (q (q (q (w 0x6ec0d7885f103a 0x1bbc26e839509fa 0xeac4f286dd0cae 0x1e44528881c936f) (w 0x1e2a52fc85f14bb 0xc5440887ff14a2 0x26da528c21f14be 0xe541128a51097a)) (q (w 0x26de241805103d2 0x12f43c7833312ed 0x1b7432b86ef09fa 0xc4442384dd13ca) (w 0x29461d583950376 0x29643c88a3312ed 0x279436e86570dde 0x296c10d8a5109ba))) (q (q (w 0x186c51689b7148e 0x7a41d583950c5a 0xbf24dbc48300a2 0x26dc10388370206) (w 0x1b94329869b023a 0xf4c316893313ca 0x2972516c3ab0906 0x217c0288395097a)) (q (w 0x13f40d78a5c9467 0x195c3778a2d1466 0x217c26e89e50dba 0x1441d583951266) (w 0xf4c316811d0906 0x11740a883f8945b 0xccc0e0859702f2 0x19a639286688b2f))))) (q (q (q (q (w 0x291e0968a338d52 0x265404689850959 0x1eb43c687450b2e 0x12f421d844d0772) (w 0x13fc4118353096a 0x28a415b838309fa 0x195c3ff86a70dde 0x206c36e821f044a)) (q (w 0x20bc4df84dd13ca 0xeac1ca8835105a 0x14410381e909ea 0x52256c1bb0a72) (w 0x4b22cbc9ff140a 0x23b417480f301aa 0xe0c1c28345064a 0x1b7432b86650d4e))) (q (q (w 0x1e9c3d082b713ca 0x87c16d85970f16 0x7a42f183ab072a 0x165e0dd848300a2) (w 0x26163c789bf0f4d 0x2fc4dc8055141d 0x10ec22687470382 0x195c33286ef09fe)) (q (w 0x279442487af0dba 0x13d41d584dd137e 0x295442749958376 0xbfa4cac3ab132a) (w 0xd4c5034a0f869a 0x283c42788491002 0x195c32986a70d36 0x23e407e86dd0dca)))) (q (q (q (w 0xa5c14789950376 0xcfc4bb822b0532 0xeac1ca8597130a 0x12b4028820703d2) (w 0x26dc30d8629145a 0x178c241811d07a6 0x13744fe89e48b2f 0x4b451783828ca7)) (q (w 0x22ea47cc6650d4e 0x99419e8a190402 0x11f407988ed06ce 0xadc47c86570dba) (w 0x1f1410f82251032 0x194c51f88d7109e 0x12f406d8a011216 0x6ec0f483ab0b2e))) (q (q (w 0x186c3148a2d095a 0x120c08e83d3136e 0xeac4f2411d8bc6 0x12f43c743d38906) (w 0x165e4ac86dc895b 0x7a410d89d90d39 0x8ac16d89dc8d3b 0x80c2ce48f983d2)) (q (w 0xb7c30c80150c76 0x167617482ef0bb2 0x18624acca330261 0x1a4c17e497786e2) (w 0x3cc4dc46578cae 0x26560e08746930b 0x11e44dbc94709fd 0x27f626e881893bb)))))) (q (q (q (q (q (w 0x209c1e5839b13b5 0x1aec3ff82b70aa2 0x1b7440d872f043e 0x20d44f28447137e) (w 0x18b430d882f103a 0x81c4af88330c52 0x17c424185390756 0x276e08e85370bc6)) (q (w 0x1bbc05f819d09fd 0x154033872f0e8e 0x27942238a0d0dba 0x137441e88491002) (w 0x41c49a4a01937e 0x1d7405f81c70f8a 0x111c506805500ce 0x213c51f889d1032))) (q (q (w 0x186c314849d1402 0x19c0ce89e6926b 0x1bbc51084ff00aa 0x111c36e872f0d76) (w 0x215443089e509ba 0x24d44f3c9331006 0x1a7447c828f044a 0xeac10386290c5a)) (q (w 0x10cc21483f30906 0x178c2f8849d077e 0x1440f489110a6e 0x26b249ac395023a) (w 0x289c3d2822b066e 0x13fc45c84bd033a 0x1b7439786ef09f2 0x24cc43284dd13ca)))) (q (q (q (w 0x280644d844703d2 0xd0c3ad81cf017d 0x28342ce805500ce 0x95c12e828f052e) (w 0x13d4103822b102e 0x16761bc81e91222 0x1674503ca271171 0xe541d585e31402)) (q (w 0x14ec29c853700a2 0x167644d811d0906 0x28fc31b89bf10c9 0x81c426859d11b6) (w 0x11a22cec4830756 0xc7447685df021e 0xba413d82650636 0x289e16d822513c6))) (q (q (w 0x276c48889350b3a 0xfc421784290866 0x12741df83f307d6 0xe542f181e90be2) (w 0x47429c853700a2 0x13fc1bd86108b3b 0x1cbc39286ef0e66 0x13744f286dd0dc2)) (q (w 0x20bc40e8835088e 0x20cc314862d0c36 0x17c424183ab12be 0x47429b85e30b3a) (w 0x1ebc18787aa926b 0x6740d589b913b7 0x111c4ee4a2989ea 0xc3c08388091026))))) (q (q (q (q (w 0x279447f8a20945b 0x28b441e88491002 0x26e409e805513b6 0x28a426e84f50756) (w 0x279422389b69443 0x28be26e883d1092 0x6fc32984bd0f15 0x28bc1878a2d0f56)) (q (w 0x13741d58a291442 0xdec18087469443 0x5f425a84fd037a 0x57419f82ef005a) (w 0x81c0cb8917021a 0x28ba48bc0f303d2 0x245c4ed81ab145a 0x1cbc37c86ef0d36))) (q (q (w 0x11e405f86dd0dca 0x288407981370272 0x10bc1f883ab09ba 0xa3c12e84330852) (w 0xefc1f988f9052e 0x1441ca81e91222 0x213c187881888f3 0x10a41d589e708f2)) (q (w 0x186c31686290866 0xefc1f988f9051e 0xe540f48911093a 0x1a7447c822500a2) (w 0x12741df83f30906 0x14dc2f1859d0be2 0x1440f489351222 0x205a23cc395023a)))) (q (q (q (w 0xfcc29c830f140e 0x24d40288395077e 0x16742f88479093a 0x167608e85370bc6) (w 0x2194500863711b5 0x14e41d5884d0b3a 0xe541df83f30906 0x11e449a8051093a)) (q (w 0x47429b85e30be2 0xfc449a8911144e 0x17c424e83bf07e6 0x1441ca85e303d2) (w 0x47608e85390a6e 0x1e9223cc4bd0ca5 0x1cbc3404537897a 0x24722cec6930a73))) (q (q (w 0x71c0a2469386ae 0x12742f8469d8106 0x245e0798a528dcb 0x51a48ec94709f1) (w 0x27ec23e4935810e 0x71c05f49db8602 0x280619a8a3093cf 0x11a213dc27b0685)) (q (w 0x121c3b44a0781a2 0xe0c33182fe9443 0x28a631588e2944f 0x17c2516c11d115a) (w 0x282c1e64a2f8936 0x28c652383849417 0x28b430d86251155 0xd4c3084a2d823a)))))))) (q (q (q (q (q (q (q (w 0x44c1834a4789d2 0x8f452b813294a3 0x242a52ac0690aa2 0x1a411e490b890e) (w 0x24844914a598aa2 0x281c2ef492389ea 0x161c1fb858510f6 0x29764908864940f)) (q (w 0x148a52fc0db0f1d 0x112c1e74a618bb6 0xb6c5218a1894c7 0x29962d0860c9487) (w 0x22da533c63311bd 0x218a534ca190402 0x1c5c2e14a6b94ce 0x25a42e34a6d8e5e))) (q (q (w 0x29ae4918a6a94df 0xb42538c7250e65 0x29ce148837704b6 0x29d612b825b06ed) (w 0x178c2ac850f0a85 0x29e62d8826494ef 0x280229cc5390db9 0x297236ec33911a6)) (q (w 0x15bc2f84a0189ea 0x219253dc49714bb 0x24fc23e4a7d93b2 0x814173493f8a6a) (w 0xc2253fc25b05ba 0x16e2540c04f00a2 0x18e45334a838862 0x2a1647f83cc94cf)))) (q (q (q (w 0x17c2543c50f0a7d 0x1c62544c4970ac6 0x1c042e187198e4a 0x2a3638b85c69517) (w 0x512545ca8b0a61 0x9c1754a8f808e 0x22e2548c0ed028e 0x2a5644d8a938ade)) (q (w 0x6460c884eb02b9 0x2a5e41e856f1081 0x1c0a538ca710e01 0x15a445c4a998e3a) (w 0x26c603e89b09537 0x2a7647184e90f85 0x11ec10380f30611 0x1c9434086e10472))) (q (q (w 0x1b8639687330e5e 0x2a7e0a280250281 0x2a862f185590be1 0xbac174831b04f5) (w 0x2a8e07582ee84f7 0x5140a080e511d5 0x1c6435f48eb83b2 0xa8e05182a28d7f)) (q (w 0xc8a38cc2250609 0x270c23d4aa5829e 0x9401382ee9387 0x2aa62cf853c954f) (w 0x2aae2f580c911d9 0x17f2556c8871221 0x17f61cb839907ea 0xb9a557c0490a85))))) (q (q (q (q (w 0x112c1e84ab18bb6 0x2ad62ed82ea9567 0xc22325c64b0001 0xebc4ed4ab78452) (w 0x212408387be9573 0x2af605181989577 0xdda55fc09f017d 0xdbc1b44ac18636)) (q (w 0x2b0e10182ea86d3 0x22da562c29b0609 0x2b264ce8ac79586 0xb6c47682970611) (w 0x262e4c586129597 0x992566c5a10702 0x2b3e2e885f71596 0x2b462e189690c25))) (q (q (w 0x16842e386bf079d 0x17ac47646bf8896 0x23b45658ac095a7 0x291652282ea9583) (w 0x2b5627483531599 0x5040e58ac105d1 0xb6c5634ad785b6 0x220c08a8911133a)) (q (w 0x2b6e2cf861895b3 0x2b76470861f11bd 0x237c56fc62f11b1 0x230c1928ad515c3) (w 0x182456b85eb05d2 0x72c3e0819d05b6 0x2b42571cadd0282 0x23642c485a10a9a)))) (q (q (q (w 0xc8446f862f0c0e 0x1f04560837709d2 0x51449388c30a12 0x2b2c1a280470452) (w 0x244416d88ed0612 0x23ac3ac82b515c6 0x1824431888315b2 0x1cb42c48a6c95a3)) (q (w 0x153419286130c0e 0x18bc46c8ad50b42 0x1f0446f835309d2 0x1e8c0d881cb0a12) (w 0x1d6415a8ae301d6 0x218c4418ad911d6 0x2b442f588c30ba2 0xebc35f8ae08a13))) (q (q (w 0x23d444c84850a9e 0x230c284814500aa 0x2b8c0728ad10bd6 0x2b644758759056a) (w 0x299c56e88631106 0xadc15a87568a13 0x8b42ac88b88e5b 0xd0c12e831b060a)) (q (w 0x17c4315823103a6 0xba452281150bca 0xc742ef48f585b6 0x21ec1cb83990bfa) (w 0xba447a8a91133a 0x1794315862505b6 0x299c08a862b155a 0x1b8430948f58a12)))))) (q (q (q (q (q (w 0x226c2d0848500ce 0x231454e88db0eb6 0xb9c10281ef0ade 0x1cb44938ac114ea) (w 0x244447580470452 0xb6c18485f10a92 0x2b5c07688ed068a 0x17f2370c2310bca)) (q (w 0x21ec1cb83991436 0x17f437088e28bfb 0x299c47a88ed1246 0x18d4315862505b6) (w 0x212a284c5090bca 0x28042fec863061e 0x1aba370ca670a12 0xc3c42646af8d62))) (q (q (w 0x14242fe862b0dc2 0xd14182450994ce 0xc0c14c81988dc3 0x126c43148eb86da) (w 0x23b247aca670a12 0x4d4564499d86d2 0x4f2500c88305b6 0x11dc02a84e91276)) (q (w 0x1c7434086e30472 0x14d437e87030e5e 0x24ee0cf8ad48e07 0xc0c50dc36d0f82) (w 0xadc2d08703040e 0x230c1d7854f15be 0xc944ec8acb0bd6 0xbac17487a303de)))) (q (q (q (w 0x280416d8481130e 0x237c467861f11c2 0x126c09084f51256 0xc0c50d88c28e07) (w 0x276456582230bd6 0x242250dc8cf064a 0x14d438087250e66 0x8a446183af0b42)) (q (w 0x23b41848345040e 0x1bf42974a6d85b6 0x16842e187170e5e 0x181c4618589075e) (w 0x141c53685d10bd6 0x236415b85511436 0x3ac48887a30c5e 0x187c4708a010e06))) (q (q (w 0x13d4495888311be 0x291a283c49b0242 0x2b0237ec4e91386 0xb6c1748acb0c9a) (w 0x220e2f4899c8e07 0x126c2fe850711e9 0x10e2283ca670a12 0xebc49f4509814a)) (q (w 0x12c05b48f58b42 0x80442c4911808e 0x267642f8a7c927f 0x28063c083131095) (w 0x286e005800301e1 0x184a533c04d0609 0x168429a8a6d94e2 0x121423d4a7d875e))))) (q (q (q (q (w 0x1c063928700955b 0x1e04392c62b0f05 0x141e53583150a0e 0x7ac17383390ff1) (w 0x29ae28387d503ce 0xbac075862b0685 0xc543fa876505ce 0x79c1308a6b06f2)) (q (w 0x966283825903d6 0x2c2283c3ab1551 0xebc23b40b18116 0x298e0338a6294d7) (w 0x2182554c2591061 0x96441942b98572 0x19d6358867484b3 0x966554862b04b1))) (q (q (w 0xe841f489e10d69 0xb6c08989428d6b 0x1f0c083884c93c3 0xb6c16f811e9553) (w 0xb413e8204823f 0x23de01788f69593 0xf02564c1e71591 0x160c2db43c1872a)) (q (w 0xef61ca83bc8b6f 0xefa288c3990a21 0xe5c23443bf872a 0xea61c983a888d3) (w 0x8aa1d3c393074d 0x7a4117422b83d2 0x8b60f4822c845f 0x16622dcc5830b71)))) (q (q (q (w 0x16042cd45998b02 0x8160f382048b37 0x2a0a568c5e511d9 0x3ac47d4a838b06) (w 0x16362be858c91f7 0xe8210ac1e50429 0xe441db43a1871e 0x169e2bf85a6876f)) (q (w 0x7ca0f8c1e303e1 0x1d44cb41f383c6 0x267e3fe899e932f 0x294256bc48313c9) (w 0x178c5444a518bca 0x288e24a8a229513 0x275a50bc5eb142d 0x98453f49d78b02))) (q (q (w 0x108e273842284c3 0x23d253ec54b14f9 0xa4c47848f58a96 0x28762f58a1c91e3) (w 0x1afa326cacb0c99 0x192400046bf8a96 0x632180008c93 0x31a321c65d018d)) (q (w 0x1a3412a40c78cbe 0x197636383e884ab 0xfa232fc6cb07d1 0x1b3c1f4468d8d9a) (w 0x109e368842687d3 0x109a254c6e90951 0x1cac32144278e5e 0x12a639584a88c87))))))) (q (q (q (q (q (q (w 0x19b232dc71d0cb5 0x1be4063466d8df2 0x19ce3588672818f 0x1972358c7270d6d) (w 0x1ca433b465d8e4e 0x639480008cef 0x1c2a33cc7230cf1 0x1c4c12a46b78e46)) (q (w 0x197e389865e84ab 0x1a32324c6ed0c91 0x1a94351468d8dda 0x19fe352867e8d47) (w 0x1a8232cc6a50cb1 0x21ec00a46a18d4a 0xfbe1f780148d4b 0x521cbc3970029))) (q (q (w 0x1f5c00a43938726 0xe361c680148d8f 0x521cac3950029 0xfd400a43998732) (w 0x1b2e403801487eb 0x52366c8730029 0x214c00a46cf90d6 0x1ba644380148da3)) (q (w 0x52376c88b0029 0x20ec00a46f990fe 0x1c4e43b80148e17 0x5238ec7710029) (w 0x208400a472390de 0x563a580148e4f 0xfe2009c01307f1 0x3c1fc40098012)))) (q (q (q (w 0xfe63f686a4801f 0x1b1a288c1ed0a21 0x1f641c646a583c2 0xe660f68398871b) (w 0x1b32363c7c90d95 0x1f7436746cb8fca 0x1b3e3ea86d08d9b 0x1bb2368c7f90dd1)) (q (w 0x1fc437c46e98ffa 0x1be63e8870a8ddb 0x1c72385c7e90e25 0x1f8439147138eca) (w 0x1c8e3e687268e3b 0xc0a00ac7410029 0x6ac4f84727942e 0x1cae00588f08e53))) (q (q (w 0x1b3a13cc57104f1 0x812397c115021e 0x9e1758a45004e 0x2400780131305) (w 0x43c1c94741919e 0x43c4c1474b822a 0x41c17d4771822a 0x17ac2a147d1869a)) (q (w 0xbea3f6c21f0faf 0x16441a148078caa 0xbbc175851f05ba 0x20862b681fb156a) (w 0x20ee0fd82df05d5 0x20a2429c36912f5 0x20a2435c823075e 0xbaa437c82f0b42))))) (q (q (q (q (w 0x1c8a439c2db03f2 0x27da43bc115021e 0x21fe0dd887b892a 0xb74443c03105cd) (w 0x199c237426184c2 0x222e10382368ccf 0x98616e826105d1 0xb0e16582c304c9)) (q (w 0xfa2478c4d70c21 0x17224f8c441088a 0x13f24fbc50112ce 0xb7455244d989b2) (w 0x29fe17b823c942f 0x15fc2e14ad98262 0x78c11b4add8afa 0xb0c3ac41e383ca))) (q (q (w 0x2b6256fc7f5119e 0x163256cc6890cde 0x13f2387c68d0e1e 0x12dc26b88f1126e) (w 0x2b861b0830691e3 0x135e25b84d709f9 0x4b226cc4b709b1 0x1a7a07ac0d701ea)) (q (w 0x1e4212ac32b04aa 0x184a34fc7490382 0xbf2571c35709c6 0x1e40604ae58416) (w 0x1bc55f4079811a 0x24464888052957f 0x1402573c3610715 0xd543084ae9888a)))) (q (q (q (w 0x15c07c813086ab 0x2bae0f78a1881f3 0x1e603c8abf1305 0x113e227865d0da5) (w 0xa8a369c2db05d1 0xa6c4ec42a386da 0x4ca55fc1e90b06 0x1e92576c05d01ba)) (q (w 0x1b4a577c339066e 0xce450c4af18672 0x1b2406b864495e7 0x2bde2bf860c95eb) (w 0x138427f841f0c19 0x2be601a839289c3 0x3fa57dc0690265 0x295c11f40ff80ae))) (q (q (w 0xd143084afd8266 0x2be60f38af895ff 0x2c0615382af0d1d 0x2c0e2d682250a7d) (w 0x1e24e6c9cd07a1 0x26cc11e40798382 0x175c30c49b38706 0x2c1e49b8956960b)) (q (w 0x2c2633486a906fd 0xe0a519ca330265 0x131c3a0498b9316 0x17dc3034b0b899e) (w 0x2c3e48182fa961b 0x2c4633586c107a1 0x1d02589c9130c21 0x812229c45308b6)))))) (q (q (q (q (q (w 0xe0a22dca191486 0x2bb43224b159466 0x116a07ac0f901ea 0x3e65688ac114ea) (w 0x183a560c6550e0d 0x191c3404b178e72 0x2c664a584fc8c8f 0x4c258dc5511169)) (q (w 0xb9a52bc23d14ae 0x13fa58ec1eb03ce 0x13e258fc1330616 0x3c37649cd939a) (w 0xbb2590c8cb0026 0xea41f14b2385ba 0xd3c5874b259302 0x14f414d822a964f))) (q (q (w 0x19a45254b298a86 0xf944c084649497 0x14462c2851088cb 0xd3c59386a70705) (w 0xae615a82b89657 0x26f2596c20d1365 0xcfc07849bd8d06 0xba2597c9e31432)) (q (w 0x24dc3064887910e 0xdb438c493789fa 0x138c1a9898a8e33 0x5b60b680b89663) (w 0xbe2599c42d0b71 0xc12108c34b0422 0xf2c434436f86de 0xc1259ac391071e)))) (q (q (q (w 0x3ec5074b37842e 0x14f4516853e81f7 0xefa507c5e10c12 0x57a516c04f085e) (w 0x3442344b39819e 0x2cf6083847a9677 0x2cfe0dc844909fd 0x205a5a0c0eb05d1)) (q (w 0xa740564b438c56 0xfc427581950326 0x104c0b8809c815b 0x2e405f82770056) (w 0x1f407681468057 0x104e5a1881482e3 0x1afa5a1c7370c25 0x11c55746bf875e))) (q (q (w 0xc240238142955f 0x2d1e23384fc968b 0x8b25a4c3af1291 0x14ee028829b0a76) (w 0x1b1a5a5c077028d 0x23f44734b4d80da 0x11ec1798610969f 0x23ea5a8c8fd1226)) (q (w 0x11455386c705be 0x7444cd83370282 0xcfc40b499b81d6 0x137c1d789dc96a7) (w 0x204c3d5844716ab 0x15a40888809135e 0xb7c2f886c70ade 0xbbc17482030baa))))) (q (q (q (q (w 0x266c40181bd16a6 0x3ac550880f01e6 0x1ffc209880b102a 0x2d4c1744b57901a) (w 0x2d6607585d516a7 0x2d56404810716a9 0x278c381820106d1 0x111c5aa880115a2)) (q (w 0x15a440489af1026 0x203c5ac85f10ade 0x6f43e488111542 0x6fc3d5899b1006) (w 0x2d5c40a80eb0282 0x1ffc40684131016 0x1b1c16f8b529337 0x5040a3804500ee))) (q (q (w 0x3ac4cd8743039e 0x4440a2499b8ffe 0x1ca24d7c06d038e 0x16843094729888e) (w 0x2d561a984e316a7 0x1b1a5abc61b102d 0x168449b4b5981ca 0x186c409881913fa)) (q (w 0x203c40b84830c52 0x14025adc80d1542 0x2d6a5aec5c7146a 0x104c40581b5097a) (w 0x266e40a899b0f16 0x205a5adc50f155d 0x2d8640a8b5f8c5a 0x8124cdc99b1006)))) (q (q (q (w 0x51a5b1c0350a32 0x14f25b2c141008a 0x2ad42904b678756 0x2dae21d83e096d3) (w 0x1acc1d04b6d8736 0x27843d543a18c7e 0x302359c9fd09be 0x16543034b6f811e)) (q (w 0x266c24e881496e3 0x1644100851e96e7 0x2dd647e8aac8b23 0x127a5bbc2e90ffd) (w 0x2de65b9899b0826 0x2d663ff8a4316b1 0x6f409e80770e85 0x2d645bb4b7b833a))) (q (q (w 0x81c53e880f0452 0x27f41838309068a 0x2dcc40488131032 0x25ca53ec4131016) (w 0x11ec3d588fd0356 0x1ffa4b9c0f30226 0x47429f4b5985b6 0x2d6453e411d8a7a)) (q (w 0x2d84401848112e6 0x266c30d89fd0bda 0x2de43148813088e 0x104c4058b731012) (w 0x2dec5a6813c92e7 0x6f43c5874301d6 0x203a53ec19d036a 0x239c23b86130a0e))))))))) (q (q (q (q (q (q (q (q (w 0x13fc37788fd1226 0xd3c2ed82df14fa 0x2d665a886ee969b 0xba40728a7d09fe) (w 0x1204209880b169a 0x1ffc5b988091336 0x203a53ecb611006 0x81c2cf85a10a7e)) (q (w 0x195439b83010c26 0xba437389f90bb6 0x29f4079813508f6 0x266c240834f0ffe) (w 0x20242238b611006 0x29f6209880b16e6 0x239c2d089f91685 0x29f44b988009687))) (q (q (w 0x18a440c89fd1026 0x2de430d85ef0bda 0x25ce4cd84131016 0x29f60d584df09fd) (w 0x20025a6c36d14a1 0x11f429986b305ea 0x203c1d7854b11ce 0x23f44c8880d0a1e)) (q (w 0x12f40da85010dde 0x12043ff833f0f16 0x2d8440189731336 0x202c5b98809088e) (w 0x186c4fe42f58826 0x150c1e988188d67 0x156408e85b10536 0x1acc473880f0bc6)))) (q (q (q (w 0x14044ec86ef11fa 0x204425e81b50ffe 0xcfc3ff43d38f92 0x25cc24083d30f16) (w 0x2d84401899b093e 0x202c5b98809088e 0xbd640682f50826 0xbd41e9c6291025)) (q (w 0x2dcc4cd8413093e 0x1ace287851e85eb 0x25ce2ac850f0a39 0x2b1217ac2f5102d) (w 0x12445a3499b853e 0x276456580f30376 0x205c40882db05d2 0xde452d85e50f92))) (q (q (w 0xbd43b387ff102a 0x2b164c3878b097a 0x1d9c3ff837914b6 0x119a5b0c81705ea) (w 0x12f456584fd01e6 0x2814521878b13b2 0x17940dd87c91022 0x205c1bc8a5b102a)) (q (w 0xbd43b387ff0922 0x2dce308881888cf 0x2034100850f1439 0xc244ec822d1432) (w 0x1b1c06480cd1596 0x1f244088b6108ce 0xde452d82db0bca 0xbd43b388150ffe))))) (q (q (q (q (w 0x8a453b4467902e 0x220c1a28b728d8f 0x244c3e4881115a2 0x11ea50ec4fd0dde) (w 0x23f41008a1d01e6 0x6ec40684fd0dde 0xde452d8b2f0922 0x2c0018815102e)) (q (w 0xbd43b387ff08ce 0x17945338ad0943b 0x29c42984a6785b6 0x111c1f0880894e3) (w 0x1cdc37b84ff0876 0x163c28d881316aa 0xd9c30387ab0a2e 0xc2413280470642))) (q (q (w 0x206416d8a811596 0x20443e4820106d2 0x1cdc5aa83d28a37 0x4643d5847b13f2) (w 0x203c40c851b01e6 0x203410086c706d2 0x20441728a1d096a 0xb6c54081bb0f92)) (q (w 0x2cbc2488a670bca 0x205c1bc8a5b0ffe 0xc17a8767102a 0x296c56284670016) (w 0xbd43b387ff06f2 0x13411642f5902e 0x146e4f784fc88cf 0x178c2ac850f0239)))) (q (q (q (w 0x2b16081847a943b 0x168c1d68423084d 0x2d7c401442391fa 0x170217ac81505ea) (w 0x2d5c40a442792d2 0xe2a17ac2f513fa 0x1afa161c1cd0586 0x23f423e406580ca)) (q (w 0x4ac5ba866492d3 0xf3e35d83ce93fb 0x2cbe181804b0331 0x2b0a19dc33b1449) (w 0x104c4054b5781de 0x40c23e42f585ea 0x2d7e28785de8827 0x1244333c6670259))) (q (q (w 0x124606d81af097a 0x2d8618881bb0259 0x21b45b9c62b1109 0x13741a7890e96eb) (w 0x222430d888496ef 0x22245bb89e496f3 0x2214316861b10a2 0xe445b9886d0906)) (q (w 0x167c50e48399072 0x21d4309887110a3 0x2dee4fc8b430e6e 0x2df625e81b50ca5) (w 0x137425e81b509f9 0x23f44f24b7f8906 0x137c0d08b469703 0xbb25c2c1071707)))))) (q (q (q (q (q (w 0x20e44404a6194c2 0x2e1e10182ec9073 0x179c2d783b90a79 0x2e2e0fd82ee9713) (w 0x56e0e981cb02b5 0x1b9a5c6c4510a19 0x36c4854b8f900e 0x5f4011813e9723)) (q (w 0x16fc3094b9381d2 0x1bbc39b838309fe 0x1b9c47e89f90d5e 0x16fe56b848309ba) (w 0x268a5cac48310d9 0xdcc0cc49a3838e 0x2e1e0778b86972f 0x28aa5ccc2b50705))) (q (q (w 0x28ae1c78391091e 0x2e6e1a681ab0705 0x2e764f683a70a41 0x2e7e1e688ff0825) (w 0x18a44424ba1891a 0x56c08881989747 0x12744bc415b8016 0x2e9625e850092f3)) (q (w 0x14825d3c1a306fd 0xa0c2cd4ba98a1e 0x2eb62b285f09757 0x2ebe4fc87370c19) (w 0x21a25d8c2b70b8d 0x120424e847716f6 0x2cd25bdc4dd0722 0x1224473854b11fe)))) (q (q (q (w 0x65247fc869088e 0x26442994b35868a 0x2ed604380269767 0x4fa5dbcba310f9) (w 0x8841254bb980e6 0x2ef6103823c9777 0x5125dfc21f0495 0x22025e0c11500e6)) (q (w 0x23fa5e1c83912da 0x186c436888909ba 0x4545a24bc58c56 0x2f165e28884968b) (w 0x21d25e3c5a11315 0x2a842b7887d178a 0x15a64408bc30ad2 0x14825e1c97d0619))) (q (q (w 0x21d4402850f03fa 0x28ac47f85490aa2 0x137c442862910fa 0x126c24e886d10d2) (w 0x11f437186c11102 0x15a407984810722 0x1ecc08a810f071a 0x1c9a1c6c8390226)) (q (w 0x20e443c87d906d2 0x2f1413f8520978b 0xe34440855912e6 0xd145bd4bc58a1e) (w 0x9fc2e5872710fa 0x25cc290886d023a 0x15a443c849b0ab2 0x143c41c85eb071a))))) (q (q (q (q (w 0x2dee4408bc51112 0x14ca5e2c54b176d 0x1ecc4c88941040e 0x137426f86bb1112) (w 0x2e8c43e88ff1456 0x12744368869178a 0x2dec43a88810936 0x20e41c88569071a)) (q (w 0x87c184438d90e2 0x22045b98b948ad3 0x1ece5158bb68d77 0x1aec1c889e516f1) (w 0x1ecc5ba46bb96ea 0x21a435d86e30d82 0x12742f28a5c8d77 0x20e435d88710f67))) (q (q (w 0x15244b688388d77 0x2efc40248898d76 0x147c2e5887d0aa2 0x152441c8029006a) (w 0xa7c132487d8a1e 0x7dc184830305c2 0x20e443c87d9043e 0x20142a88bb690f3)) (q (w 0xe9c206851f10f2 0x2874287887d0e96 0x21a45e2887510e2 0x222424d849d10da) (w 0x1f642f286bb0a92 0xefa1c6c38d1072 0x1aee2a1853f0862 0x1d2e0fd80e505d5)))) (q (q (q (w 0x22023ecc0870289 0x2ed40a1438d871a 0x21a62f48976900b 0x21b62f483710619) (w 0x92a438c1fb13c5 0x121444d487580fe 0x21f61b58a1690f3 0x2226265809102e9)) (q (w 0xb9a47fc2950b71 0x25724a0c1fb05ba 0x178c372495d857a 0x27d62f589f492ef) (w 0x1fb250bc33f0f21 0x11542844a2b8a1e 0x26ee0dd89ba8a13 0x2c3613283331619))) (q (q (w 0x2400780130e25 0x2dc41324b738efa 0x2dc61b6836713b2 0x3a5bac31f02b9) (w 0x2b125bcc45108b2 0xc6c1324ac591fa 0x232c0048b2096f7 0xb401182469643)) (q (w 0xc401282468047 0x2dd65ba8192972b 0x28aa5d1c0ed1489 0x2b940f84a2b8aba) (w 0x1a2c32486790212 0x10dc2db41f18d1e 0x186c3fb46798542 0x18b43e9468b8ff6))))))) (q (q (q (q (q (q (w 0x1ce426e89570fee 0x2b42345c68b0caa 0x3243524ae5868a 0x85c4ec8a4305d2) (w 0x7845688a67060a 0x2ed62f282db0fd6 0x1f8a5dbcb9510e5 0x2efe022824d0ae2)) (q (w 0x2f16245862b0fbd 0x1a94064883b0fc5 0x2b0a5dbcbb7177e 0x43c3528bbf81da) (w 0x1f9a5e4c2db022a 0x78c2a4854d150e 0xc541c186a90d06 0xadc5e487630346))) (q (q (w 0x1f8c2f286290fde 0x1f4c3d48bb70f8e 0x266c1b682970522 0x179416d835f1596) (w 0x16843f34bb7868a 0x68c54086c71662 0x1d8c35287df062a 0x290c07589ff0c56)) (q (w 0x1fec1b387a905d2 0xd6c3e982b706d2 0x7ec3e3820104ca 0x1fac5db89d905ce) (w 0x18a43f782db03c2 0x3c25e5c5e50fc6 0x15343f38b5f019a 0xe0c354868303c6)))) (q (q (q (w 0x78e15b8763062a 0x1f9c377891316a9 0x12f4247822909fa 0x1a943ed830909c6) (w 0x3943d98bc90fbe 0x1e240cf81e30c56 0x1fec3d487d31796 0x1f1c1b3835b0642)) (q (w 0x7ec3f7826506d2 0xb9c3f186290402 0x2edc4ec8a4305d2 0xb6c3f581e1068a) (w 0x2f1451841e38bca 0x1f4c0d682b7062a 0x281419283390f12 0x35406486a51486))) (q (q (w 0x2ed43e380f314ce 0x2f243b186290fde 0x1ea2247c1e315a2 0x1f9c0d6811715aa) (w 0x8943c486a5056e 0x261c56183250fa6 0x123c1748af111f2 0xb6c1828a670fd6)) (q (w 0x18a43f78bb50f8e 0x2b445e487630bca 0x186c3fd41e383c6 0x4b20f1c7e303c6) (w 0xd7c59b448f9612 0x18c15a8b148f53 0x5bc05d4b09862a 0x78c3fb416f817e))))) (q (q (q (q (w 0x2c56076887283c7 0x1a920f1c1e30fe5 0x92a352c0e501da 0x2a1a012c1f9004a) (w 0x18c0994a87844a 0x1a6454c8530966f 0x2ed631587f296bf 0x2932504ca0908f5)) (q (w 0x7d44f44bb78402 0x1fac0f082ef05d2 0x78610d82210d4a 0x2742352c62d0fe5) (w 0x168453847eb89ba 0x1fca4f4c1e51212 0xa545414bc58c36 0x7843f18a1d14ee))) (q (q (w 0xc4418787630f8e 0x2ed43ef81e30f9e 0xd3c4f487e70fd6 0x7945e287fb0c7a) (w 0x2ed43ef81e30f9e 0x2f2635287d30b76 0x78c3e781e50fd5 0x1f8a5e5cbb50fbe)) (q (w 0x15940f0824903f6 0xc4418787630f8e 0xd3c4f487e71796 0x78c3e787fb0c7a) (w 0x2f143e985bb176a 0x2dfa0f0c6a51792 0x1fec4d084dd16b2 0xcfc3c481b5178a)))) (q (q (q (w 0x1a943e981e1064a 0x1f7c0f187cf03ca 0x18a43f941e1976a 0x1f7a0f0c1e10fde) (w 0x7944d58bb50d16 0x1fec3f981e30f9e 0xe9c07682ee83cb 0x147c29089ed0c0a)) (q (w 0x1f8c345c50f03f6 0xb9a3c4c54912ee 0x174c2ea851f0c0a 0x1f6c3f1897903f6) (w 0x1fbc3c487e70a96 0x1fcc3b187c70c52 0x1f3c0f28311061e 0x2f140f0854903c6))) (q (q (w 0x1f7a0f0c6a50fa6 0x7860f08bb50906 0xe9a0f1ca6d0a61 0x1a9601481e5881a) (w 0x1fda196c32d1281 0x126449a41e183c2 0x1e2625d8ae88ec7 0x2a1a0f0c1e10f95)) (q (w 0xb8455247c78bd6 0x1f3e01a83a68f97 0x1dba3e9c5f713e9 0x178c08e438d871a) (w 0x3ee18880fa823b 0x222238cc5eb0e31 0x158c4bb41d783ae 0x3fe18980fe8edf)))))) (q (q (q (q (q (w 0x1caa24ac495167d 0x15f4387472b87e2 0x1f6e0d58b308e1f 0x2c223efc48511e9) (w 0x139c21147e3836e 0x1f9e1898ad88847 0xb623f7c4dd1331 0x151216bc2d704ae)) (q (w 0x1d2a16cc5410ba6 0x13745a1454185be 0x108e21f84228a8b 0x2c9207cc5e501f1) (w 0x260a3a5c3e30066 0x5e23f9c81500ea 0xfa23fbc40b081e 0x8da3fdc4b70976))) (q (q (w 0x15c11d48898c8e 0x7841d0420f841e 0x2436486812c8743 0x4ba49ac3af0a5d) (w 0x17a42ef49778206 0x27843e149a18be6 0x20cc3c1884d11c6 0x1c410e824a9357)) (q (w 0x3dc1d989d293d3 0x274e0f0847b08ee 0x572536c3af08f9 0x5760cc819b037e) (w 0x382543c10505f9 0x3860f0863f0cc2 0x2d2a134c26903e5 0x13743e2463f81da)))) (q (q (q (w 0x16c430c466189be 0x151c2c18a78954b 0x4240704a798bce 0x181a56cc103020a) (w 0x9ac3874ae9899a 0x2992135c5c10b8e 0xa045bd45c19272 0x25840ba8177053a)) (q (w 0x29bc3094281832a 0x24e6272860c853b 0x25d235cc6b9076d 0x29be0f084e509ce) (w 0x2c2607e81a30261 0x2cc627f83fd09f9 0x192a000c1e10001 0x784322464b83c2))) (q (q (w 0x19260f086488c8b 0x1a42347c1e10d1d 0x7844ba469183c2 0x2c060f08b0092eb) (w 0x3d212ac1e104a9 0x78457a40f583c2 0x7860f081f095eb 0x22ba0f8c353174d)) (q (w 0x210a59fc5650ae2 0x2d0e4b685f10bc6 0x25d25a5cb810ddd 0x93a158c44f0562) (w 0xa725bdc57b010e 0x111c2e34b81888e 0x17842f188c6974f 0x2f16081890c976b))))) (q (q (q (q (w 0x3c38e4bc981b6 0x2f2e45280130012 0x1c4a5e6c64b07d1 0x2a9e1738aa705be) (w 0x5ee0bd818302f9 0x176c2ea85670a7d 0xa14141817c8307 0x287e0f48a1e850b)) (q (w 0x42a5e7c48708f5 0x3f4486410b8002 0x3140704bd18346 0x136c26a86c897a7) (w 0xc1c10b8a0297ab 0x1862501c5e50606 0x198c4724bd786d2 0x2f32331c34d05f6))) (q (q (w 0x17ac2b448e5873a 0x14743e7851e8ad3 0xfb62c2858107da 0x234a3e7c049077d) (w 0x19bc0974bd98c5a 0xc14233830697b7 0x1ae632586b888cf 0x234a5eec3ab0825)) (q (w 0xeac23b4bdf8c56 0x394086814097c3 0x2f9612c82f497c7 0x2292547c04d151d) (w 0x40c5954bdf97be 0x255428f4b2b8376 0x1604131825f1166 0x27405c45818b0a)))) (q (q (q (w 0x2f9e02783c092ab 0xb9a503ca070611 0xb6c5034be985be 0x18a44694a078bca) (w 0xed4084847c97d7 0xfb61f688b297db 0x22ca5f7c1bb0705 0xc3c4df4bf18ae2)) (q (w 0x6741c149bf841a 0x2fd62ea82e697e7 0x90e02382430459 0x149238ac6910e29) (w 0x2f12120c2450482 0x1cc1fc42458622 0x5040a28a9f0196 0x1e7c3de81bf032a))) (q (q (w 0x11ec5bf80f3020e 0x1ccc39b89c10dee 0x211c1ba834f0c26 0xfb424e85f10bca) (w 0x217c131825f0906 0x47445f85a117b2 0x18a446585850b06 0x13741fb83f309e6)) (q (w 0x18ac452861b11ae 0xdd64c8893484c7 0xfb626e84470b81 0x40c1f9cb7708f5) (w 0x8b21fcc4dd0916 0x177c234800b0b02 0x97c2c382db140e 0x18ac452811d07ee)))))))) (q (q (q (q (q (q (q (w 0x20b42f285850b06 0x186c46b83f9108e 0x2f6442f82630efa 0x29b212fc62b114a) (w 0x13741f9426391fa 0x97e12f88d287e7 0xfde10681030fbd 0x13e22c0cbf104bd)) (q (w 0x160e223848909ba 0x234a2c2c96b1269 0x160440845878c36 0xfb624483ec8b03) (w 0xe122e0cbeb1195 0x15bc459477d9632 0x2d3c38b479f84be 0x156445f85a1174e))) (q (q (w 0xadc12f85491166 0x1e7c44a85c10b02 0x235c26e8bd910be 0xe1212fcbdf0b0e) (w 0x271453245819466 0xd3c5964587875e 0x1e7e51a8ba68b83 0xf4212fc25f119d)) (q (w 0x118428643d180d2 0x3dc080864a8f7b 0xff61fe85c89023 0x20b61a883490d1d) (w 0x2cf2423c5a10a69 0x11043fd485f89be 0xa241468530912b 0xa3601483a68513)))) (q (q (q (w 0x130a452c1bd1731 0x171a261c65d0dd6 0x1b2a20ec425083a 0xdf2212c0ef01ce) (w 0x9b4347416582ca 0x22ce19c8a168dd7 0x8f2021c0430475 0xe82134c23b04d2)) (q (w 0x1c7245fc01d078a 0x1b42465c22901ca 0x261a467c0e500e6 0x8411d48d381d6) (w 0x22fc1d7820d0742 0x25ae24c89a291af 0x281e3d388d3109d 0xc1a50bc25f159d))) (q (q (w 0x992519c5d115fe 0xc241ad835f03d2 0x8fa567c25f060e 0x14a58cc019003e) (w 0x264a596c09f00da 0xc5c308499385b6 0x8f414585c4967b 0x19fc10a428b8552)) (q (w 0xaa61d683af07d2 0x8ea021c03d0085 0x10c23e803f0076 0xfe20085c88077) (w 0x129c261840307f9 0xfc1f44043883a 0x83429a403f93e2 0x100608a871c87fb))))) (q (q (q (q (w 0x1b42201c32513ed 0x41417d441d822a 0x8400e823a894f 0x9a2010ca870c96) (w 0x424105847d007a 0x992000c6770002 0x97c1b1426584be 0xd8e12f872684d3)) (q (w 0x9e2261c25f0c99 0x97c199427984be 0xcbe12f832e8667 0x23e22e2c25f13a9) (w 0x97c1b4464d84be 0x19de12f89d886d3 0x220a33fc25f0e05 0x97c429470384be))) (q (q (w 0x2612f80088e4f 0x4a007c25f001d 0x97c161401384be 0x214e12f8b708587) (w 0x2de2441c25f12b9 0x97c58648f984be 0xa0612f828092bb 0x2f5a4eac25f1405)) (q (w 0x97c50f49d984be 0x9be13781f284bf 0x42a200c10f0801 0x8da4fbc38d018a) (w 0x464181426f84de 0x287e15b85c89407 0x1b3a586c34b0d1d 0x6fc3d74b7181ca)))) (q (q (q (w 0x4c3684b7791a6 0x7340e1873c96f3 0x2afc123469f8d3e 0x2dd40cc4bd7852a) (w 0xda5bac1110152 0x15cc5b44037811a 0x15745d44b6983f6 0x240078b7897b3)) (q (w 0x2de60e98762801f 0xbaa5efc3b108f9 0x92a0f5c1eb03ce 0x2442cc4beb8432) (w 0x16660be8607011e 0x2a962f383731549 0x1cf25efc10917bd 0x1cfa5f8c1bf038e))) (q (q (w 0x1cfe5f88787039e 0xb3e16785790499 0x50a5ecc1fb17b1 0x21aa5fbc0870932) (w 0x9925fcc3ab1456 0x1ef25fdc2c10592 0x7ec50c47bd8932 0xdb41b3826497fb)) (q (w 0x17640fd859886cf 0x2ffe19f82e905de 0x166430384150135 0xbbc2ec81f50c5e) (w 0x23bc5a08b8b02fa 0x1ffa2ccc33f01d6 0x3006400878b11a6 0x14a601c1f51431)))))) (q (q (q (q (q (w 0x301610c8053814e 0xa0252fca5f0ed5 0x101c1f04281829a 0x39c0778712880f) (w 0x150400a4c078ebe 0x1c4040807b0ea2 0x1d4624c89268103 0x91a20ec41d1099)) (q (w 0x175c53c4045808a 0x29e6132825f154a 0x1e9a1adc35b04c9 0x302606a80db130e) (w 0x1fb2605c2db0ad1 0x30362b385690bb6 0x2cc4408841b07d1 0x48c06e84ff09ae))) (q (q (w 0x1e42091c39109ba 0x303e41b8865130e 0x7d404d85d912c5 0xbbc0be82e917fe) (w 0x2bcc3fc496391de 0x8745014bff83ce 0x19dc1b389889407 0x2fec1264c11867a)) (q (w 0x304e103830097f7 0xcb42b98883049d 0x44409e4c1583f6 0x4341404c1780e2) (w 0xd6e1af835a8503 0x2ee21afc5eb1595 0xe7c4724bb98932 0x45c08c871c91cb)))) (q (q (q (w 0x35c06e864a9833 0x22e44c387989837 0x307e6088bfc983b 0x2ff2140c0110501) (w 0x22bc3f488c50cee 0x19dc14882468fd3 0x308e2ae824a9843 0x21c3a84c258442)) (q (w 0x2ea60fd8ba88ea3 0x15a41ea82e117f5 0xf562bc821f181a 0x2fee1b3896504c9) (w 0x1b32613ca8508ed 0x3ac5bc4c2980e2 0x44c0e5814096f3 0x79c4f187cc9857))) (q (q (w 0x46408b8982985b 0x1aee2b286ba985f 0x30c62bd84970be1 0x30ce3d180db0f01) (w 0x186423483f10b6d 0x28d42e34c358bbe 0x1e9c06d8784946b 0xbc433f899f186f)) (q (w 0x2c543b84c3981aa 0x43c31586d09877 0x2dfc4554c3d822a 0x2dfc3db4c3f8f4a) (w 0x36c3ba47878f0e 0xa7c5414c418f2e 0x30342b481830606 0x48c23b4183843e))))) (q (q (q (q (w 0x48e4fc86f708f6 0x243a2b4c7710e05 0x19fa606c47b068a 0x2b3e16d8a45159e) (w 0x300a3d4c7a90db9 0x300e1b68367065e 0x1072172c2e51841 0x7e45658c21821e)) (q (w 0x2d0461689e3065e 0xb6c17880eb11a6 0x11408d4c438bca 0x85c1828c030522) (w 0x1162f282db065e 0x324001811501e1 0xba433b827a988b 0x93c1ed84a084f7))) (q (q (w 0x15c431285250be2 0x1b741ad8988988f 0x85c4ce4335866a 0x1ea616d87a88dbb) (w 0x65a2e6c5cd0c75 0x15ec43a49898cf2 0x27e439b8a6490eb 0x2d4a625c47b1893)) (q (w 0x1f3c1264c4d9386 0x10c413282c907aa 0x1fb42f8829f1506 0x176c1818565120a) (w 0xb262f2830905c2 0x1d621eac49d0fb1 0xafc46188d900ca 0x2e5438c856d054a)))) (q (q (q (w 0x1e04078811b004a 0xb6c61d80c9188a 0x291a032c21710e2 0x1f041d784e9138a) (w 0x1946058c111186 0x1fd45fe8677067e 0x1960fd8af310c6 0xa443f980c90605)) (q (w 0x15cc01282490496 0x85c0fd88710462 0x23842f4836e8f9f 0x85c3e7889900ca) (w 0x237c45b8bfd0cee 0x3072032c2db0fea 0xcfc3fc436f90e2 0x1160fd8bfd008a))) (q (q (w 0x1ee444f87291169 0x1b2c08c862b0c52 0x3bc07380451172 0x1092394c16106de) (w 0x7a410e832f17fa 0x1ca43eccacb0612 0xb6c0b08c4306de 0x2a6449a47298bca)) (q (w 0x1fb653685a10dc6 0x1fa249ac62b1171 0x81c10b821f0fbe 0x18ac07888db004a) (w 0x15c44388a2f0192 0x3cc2f28635126a 0x12f40da8b46972b 0x30463cc889f09ba))))))) (q (q (q (q (q (q (w 0x21c42f881350941 0x3cc5ca8c110ae2 0x1efa5cac0650bca 0x307645a88db183e) (w 0x30743148635187d 0x1bdc39a8a471212 0xebc29987051532 0xd143f4820703d2)) (q (w 0x302c5688acb0612 0x179416d8729172a 0x27a41cc472980ca 0x128428f8b150a82) (w 0x2ff42f8862b0c0a 0x223c44d857103f6 0x1ca603285e50e52 0x109426e8c0d14cd))) (q (q (w 0x39c0798045113e 0xdbc3ec816106de 0xdbe2f282db02c2 0x93c12086770b99) (w 0x9403f8033042e 0x2ff406480f1000e 0x3cc608887103f6 0x78a2e6c3790c12)) (q (w 0x137445a87d98b42 0x27a645c889f0c52 0x22ac37784dd1625 0x27a45fe8677187e) (w 0xd143f4820703d2 0x302c5688acb0612 0x30c44bc836f0b9a 0x179416d87290af6)))) (q (q (q (w 0x18b442c436f80ca 0x1b72394c8b90b9b 0x3c400380250f52 0x17c40648135008a) (w 0x1ca42b8887117fa 0xcd44ce46dd8bca 0x81c0f489e917fa 0x2b2c18483450fd2)) (q (w 0x248c36e8c0b15a2 0x1942f282db06de 0xdbe3128a28866b 0xfac22e83c107c1) (w 0x19dc13a82d50b36 0x85c10f824f0482 0x1c012807f0066 0x16ec2508c4501e2))) (q (q (w 0x32451f8135008a 0x21c40fd8bfd0be2 0xdbc2f28a3b0ae2 0x93c09d8c46800f) (w 0xd0c47182750506 0x17c418d8677065e 0x15c443881fb17fa 0x2b2c18481e91476)) (q (w 0x179416d800715a2 0x1ea45fe8a3a800f 0x179419a800717fe 0x1f3c33b402580ca) (w 0x237c45b889917fa 0x15c444740458fea 0x1142f285f112de 0x960128481090a))))) (q (q (q (q (w 0x299430688511051 0x7de0fb8a4c80cb 0xc2418183670bb6 0x14c407e82070f5a) (w 0x25e4414886f0ed2 0xeac5fc80f31456 0x2704380847708f6 0x20d426e80650e66)) (q (w 0x1204315861b104a 0x18a42b8882f0be2 0x1f3441988270bca 0xb3a012c0251062) (w 0x4444c14241810a 0x17ec43e42cf821a 0xb0412742d584ca 0x104a1b7c579066b))) (q (q (w 0x6ac5a345318ca2 0xaf416a457989be 0xd940e1838b058a 0x86412641c3866e) (w 0x5c416742bd8582 0x1e0449581cb0583 0x1f02162c89909ea 0x117c04e4337970a)) (q (w 0x86c05f80b70046 0x19dc19e80a3057e 0x226416287508047 0x2de2768740813b) (w 0x2b2162c62f11bd 0x48404e40ad82ae 0x3b45ba8982813b 0x13bc3a0415781ca)))) (q (q (q (w 0x13be15d875886cb 0x1d6404082bf048d 0x260a040c8b703f6 0x17ee60b813d00f6) (w 0xf3e21183ad079d 0x8c10387df1185 0x1fd433b87590102 0x147a011c09d0396)) (q (w 0x230a040c58f0ada 0xcfc551409d94da 0xef421781988dbb 0x8640538c0505ca) (w 0xa440cc42e58cee 0x99410c80a7048e 0x86630385950a0a 0x132428181570e81))) (q (q (w 0xb9c2ec8219098a 0x309449382e51282 0x17ec076898300e2 0x15043fa87510396) (w 0x99210cc1fb0dba 0x187c4704247949a 0x159c4618ad505cb 0x13446c82bb0496)) (q (w 0x76408f836f0eb2 0x1d8c17583250cee 0x21c3fa82ef17ee 0x1f045bc87a3033e) (w 0x2c941d5847e86df 0x230c353856711fa 0x230a1decacd0702 0xc0453682071846)))))) (q (q (q (q (q (w 0xe04353890311fa 0x236401181b10576 0xbbc55a83250102 0x3cc16780ed00f6) (w 0x7ec36e87a30432 0x18cc431834f116e 0x1f0408386fc8047 0xb9431988630046)) (q (w 0x91a011c84b1132 0xa3c33b89411562 0x15cc10cc24b049e 0x194a123c1fb010e) (w 0x514461819d075e 0x260c1678071184a 0x3cc0ce8b468603 0x3b403d8143028e))) (q (q (w 0x15040fd84dd0602 0x10be08288e48603 0x1b5c47e895108fa 0x135426d86f10dde) (w 0xebc22489490a02 0x230c3ac80d5033a 0x30944d78143028a 0x260c167803900e2)) (q (w 0x61c5eb86188a07 0x51c2ea8677030a 0x2b0c03d82ef0286 0x23842f9850301da) (w 0x91c44c85410602 0x1b743d184bd0fea 0x127c25e833703f6 0x1e8c12380231152)))) (q (q (q (w 0x1fd442588390dba 0x123a011c8b703f6 0x61618881ad069e 0xcfc43187a31866) (w 0x61e3c083250672 0x1a6c2ae89f90139 0xd3c1d382fb0a42 0x2ba443185930622)) (q (w 0x176416f80f10c66 0x61c1778ab105ce 0x40c45b81fb11be 0x237c17288990f02) (w 0x15743f688c2813b 0xcc040852111b2 0x7ec0c382ef1562 0xb94180c7810206))) (q (q (w 0x22dc46f884b013a 0xc44331409d9132 0xcde192833910c6 0xe4c13287f317d5) (w 0x148452682df0066 0x25041778ab105ce 0x15cc0fd87f50462 0x140c0c382e48a07)) (q (w 0x40c45b88df013a 0xe2a04ec84b0f02 0x1d641a2888303aa 0x2d8424a861110c6) (w 0x19bc377873701e2 0x23f44fc80d505be 0x250417782e70dce 0x13740c38301179e))))) (q (q (q (w 0x1e0408181fb0fea 0xebc53c88c28603 0x2e443e084d30756 0x1e8c18883371792) (w 0xcf41988863149e 0x40c3fa8339067e 0x15745578c24866f 0x6ec48583af1186)) (q (w 0x260c0e188630622 0x1e040fd87f501e2 0x251c53641c381aa 0x6bc25e88c310f6) (w 0x23bc29087a30aba 0x7ec55882ef0066 0x6944db8bce892b 0x12540e187c109be))) (w 0x20416f88d9088e 0xbbc5588bf505ce 0x7ec18088e1066e 0xe1c7810206)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,534980711300385830525860579191521970110468),(3,9187343340453273870462),(4,119860593524869),(7,138553096519884),(9,119860593524883),(10,657604719426961424),(16,556753465871342746781627295669425434574854),(17,626472619994648613389620559960),(18,12282306664),(19,8412530547011919970441),(21,66800826099900788803485832),(27,59243416400319521383055493),(29,846840451219170705477801902087),(31,555401969594952438438998576675246869856304),(33,61146779980866066734346384698002243612),(34,1116993325049913416),(41,59848285179034901876375687),(50,945861454095721044207530156126),(60,614081131044552415654418989201),(64,9335137994716478775460),(78,614086268278332026522807631960),(86,557139212270719283052967755910),(88,673463562728653939856134774792),(91,9150598493086273863839),(99,1932058535269662739),(112,19948309149407446254534660),(122,8052809885670516225224695043317785),(124,5152348602382944499075917903282326),(125,11437274089914821238809),(127,84628054247701536751951879),(133,163424406791147737239764647940),(142,9187550532977523703905),(143,815249949449183366),(145,1062190941012775684812977676309),(169,9224371956933029240979),(171,41210571104068828448885010119166992533),(173,4564091872092536202133049573490823),(174,4503234731298638596562915014361230),(178,792301272474860606769139523605),(182,547232367410423296172934414472),(183,62870636581021727692275848),(184,7969898762884168753285),(189,67405731857672160349945996),(193,76775645023126360302100630),(194,2576083916757934796510176496238612),(195,5132063705111781548637884158238742),(200,37389060829265809130654960225495433358),(225,344406966036979042030173112827435949826103),(235,8301958157414907936913),(240,421967748591690496642458664394039274651652),(241,38387453524891684802379814),(242,130305551278212),(245,12148039828),(248,96718751334932021088870425),(249,160531650748420),(251,9335097462319832473769),(255,99517413433477),(258,1026915284316102788),(263,732891939128536606404528775175),(264,11437445232199427612719),(266,10847144912193109417990),(268,626467786025364097802358243464),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652230),(288,1085478022457639057),(289,1035925232752582793),(290,28413003680664972983214100),(291,76473007604734096521314457),(298,3910984495092619116572),(300,15099961385),(303,1040433780048076967),(304,1026924081684324520),(305,1860043276859023382),(306,102266259734690),(308,869299742987010207),(309,7464206541841990579492301730054210),(311,6004316232610902867062874230276100),(316,76171514145718916993065096),(317,475426707971995715189270085780),(320,549711874266461908909560070291),(322,8744747577974843482260),(324,1612345848116011055),(325,61150491679155904760929236365452058632),(326,112163609419913),(334,314470926191642825358326612016),(337,71937838568131166416920721),(340,17614096549203415453634293300499636230),(344,1248986025796747394734326425294449235749904430),(348,1080969466973855761),(350,8892375574860163776647),(352,614083548896214163460795342999),(353,58337681405932862709162129),(354,16644972769),(356,628948804112464204020376158358),(359,1116980129031184516),(362,631406246227570903356657623197),(363,1080969475564830864),(364,1071984270166769830),(370,139104865755262),(378,11274756136),(385,104465886920854),(389,2892057),(406,1031430430090764457),(407,851279847053607069),(409,1139514621251829917),(410,8892375574860164006024),(413,1031424932129906845),(416,103366241001619),(426,1720444882952609823),(429,869299743725289634),(431,1040432131384664214),(433,1040435979809554582),(434,9408956492908831801503),(435,860288145685758111),(436,1148522920622260386),(439,344406965955898924844542764734553668091969),(442,1860047126223708233),(454,548888),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(464,22972247214609227875139588),(467,112163609419908),(468,125358017388676),(475,12027736546106405347334),(478,12455167640589195400705318844305340319521672001878280582201366),(479,113263121064070),(480,126457663250566),(487,314470925970209831183125651464),(488,812120101089506725772176728089),(489,1139547606197600296),(490,9187383865151929393302),(500,15053020595190753755202),(502,4685981958111477964832),(503,932334193106534532),(505,4685909892268955197462),(506,986377388634980484),(507,38387564200836032140484633),(508,572010483352526873),(510,108202919607636518030991401),(512,8264965587876461969504),(513,4103816276144165588303890520674081078094725152),(515,71637415024765417651994760),(521,1540279455770402841),(526,9297848146915528572982),(529,15237582624165078884425),(530,1026920231380099206),(531,14130714927699797540944),(535,2150158270770895451292582843441158),(551,2271892346101135253292025345753104),(553,1117025213370474697),(557,8412562074958963245224),(562,4868352776762445137906007257776264),(563,74357424264358147099312296),(564,14631461010),(572,4685909892269290553373),(583,1785012996067018162277865350152212),(584,3578974625862586146838),(595,1396149973103861779),(596,1878052727834763290),(598,819740900598718518),(601,9408830389920510238877),(609,74355690229871275607769236),(619,12987079838376621965344),(620,12986944727089064181791),(624,115465402853035462605004832),(631,1116971880008917041),(637,29319919527915765629190164),(641,76473708707120683442151593),(643,9076843046387409870919),(644,71939277553794800009076881),(648,15436906723),(653,38386973864503724363726880),(664,31435871735614796516868121),(667,138548934877277),(668,2810153),(669,131404995559591),(672,1031423831812808851),(674,4685981958111477964862),(692,631424380188683624286507966596),(700,3579082729848245051414),(704,1785012995462407642489164067405832),(705,12987079847173117673545),(706,1661888742619406409),(707,4685981958111276761161),(710,200118431744044),(712,8892375604550803300525),(715,2810177),(716,626465670073138378874262102169),(717,1135039063399170220),(718,2548009),(723,13503584176538181550126),(731,1080995317645164718),(732,1144046262788145326),(735,314470925711874341110421061664),(736,21103604058719614459712162575398731784),(738,76171182117838041390874820),(742,139104932888640),(766,1116998272918429737),(799,7969808679346279424133),(800,67103463518287554891923598),(801,1878015339741216787),(802,1787965337157812228),(803,1337603177948045350),(804,1823994134176776196),(805,1842008532686258180),(806,76471236595698683505442950),(807,1967626492090138453476072975958048),(808,1544791853705510950),(809,4685909894469522079776),(810,3547447),(811,1860017436120891414),(812,3350793),(813,3481873),(814,14352044320389790793794),(815,14794766178158820032578),(816,139648580722783),(819,227807566105550905620778106900),(820,3449113),(822,3514649),(823,3547417),(825,3547421),(826,3547423),(827,1139514621721690274),(828,131957436235919),(831,628947895979253461895951335572),(833,3449129),(834,3481897),(836,3547433),(837,626467786099367263922881372313),(838,14942340130748496445506),(839,1819512527466643500),(840,1842030525603495980),(841,69823887761439),(843,3137847),(846,7969898750789071061137),(847,725166955476254736),(848,3350845),(849,3350847),(850,130305551278217),(855,3547457),(856,3187015),(857,1062977070912282788),(858,262470492037476336092465086468),(859,3252585),(860,252563344724350999821138575364),(861,616568497025439362126112407686),(863,314470925933316339185335017480),(864,3481929),(865,3514697),(867,9187519006128649724039),(868,14610298737421724516418),(869,125354124558468),(870,900800198816596040),(871,864771401797632064),(872,138548264091780),(873,103366375415956),(875,3416405),(878,1139510222534189209),(880,1107986125593821247),(882,1121531562716373145),(884,1143994578694602878),(885,14905446626656816316453),(886,1080944183911415920),(891,3514721),(892,819735405523927094),(894,572005535550005270),(897,9408663735841026490518),(901,1035908187637710950),(903,4021795574921199894572),(905,684627416702812184),(906,1652879341253935148),(908,1040432131183337631),(909,3481969),(910,1008886589873487968),(913,98965845491844),(914,136904298397720),(915,9408663734191759048854),(917,557135889458790364289495687303),(918,1080943079768596521),(919,7084373967159050666048),(927,725163654659670032),(928,136354073264332),(933,70126110225834137407889544),(945,8301940149613870915732),(951,136904701452441),(952,1116993323170717828),(958,1967626492090138453474973195829280),(963,106393736979086900808130590),(964,12987016787981637361696),(975,106691873040604823152042032),(980,74356059200793093166407842),(985,1121522214787014809),(990,68010268698594047796912273),(995,8781695141208258961583),(997,75564874335441879613825181),(1000,1396151622371303455),(1001,9335092957069864034487),(1003,8560329705973257527462),(1004,38387564205356127059689510),(1005,38387453493345594139607071),(1009,26598766387497142648471569),(1011,71946574860353840919886549875855400968),(1013,4685909877974700056614),(1015,4685909892269961642006),(1019,7564052382712339865754),(1021,15053020599040051101762),(1026,564565947324798962360032346260),(1027,1950092727270432790),(1032,1842008533156159492),(1040,623994626029937016361509421204),(1046,14905541226988472623148),(1052,1491011),(1053,1031423831812767891),(1059,108203546837467972772610086),(1064,1121523316177100897),(1065,5132068668962635908014202881851551),(1071,1540284404780687391),(1076,9408965508355497320607),(1077,126457260441671),(1078,9408663734191356371094),(1079,1080990366486749295),(1080,1031424932129874068),(1081,824258248953725061),(1082,9187383865152332136581),(1083,824257698124193924),(1084,16913072217),(1087,106389641527147772022104089),(1089,869296994543542434),(1091,103366241173637),(1092,257510268587846184557231783972),(1093,89466672332408328712167460),(1098,123314603042287727235702850),(1106,96717644530288698027483153),(1113,1139514621720789020),(1119,22972210321121080456060934),(1125,4685791270896170439204197865914464),(1127,76169743042074924440166532),(1129,1139511323186667673),(1131,3300651863962523420017098442912185947722498054),(1138,262470492037462823644113813510),(1139,1540287703919870025),(1140,1540287703919820879),(1141,8191178623676855869590),(1142,1107989974220185750),(1143,846776247090651269),(1144,4685909893919766200352),(1145,69823140833611887920095368),(1146,38387564200844279685627926),(1147,108313439240333),(1148,1013429776953188487),(1149,869294245831483545),(1150,3383639),(1151,1144046262788145329),(1152,31133308239319461718728726),(1153,3383607),(1154,1071984270166614182),(1155,10330428913095199105044),(1156,1720444884228038718),(1157,2582796402137187426324),(1158,28413003640119931483373588),(1159,188574767759422),(1160,4016352904779426658705620790739079),(1161,3383679),(1162,56826191963905616159858828),(1163,5571313065514158710822),(1164,572008835628646422),(1165,572005535348875295),(1166,12654903335411828588624),(1167,139104932495486),(1168,139104931807296),(1170,16710893632),(1171,8302007698110253547656),(1172,7969862721992052097160),(1173,119303454654488),(1174,1474656),(1175,3468402265406323589140),(1176,17114800192),(1177,16711139392),(1178,16711975137),(1179,38387453493361539474456608),(1180,210015244632155),(1181,314470925933212749247080030237),(1182,1032256),(1183,864790645868634176),(1185,1148518522240098454),(1186,9335137996365948010692),(1187,2892119),(1188,3579091739248066871328),(1189,2892097),(1190,11843246596168339816480),(1191,1967626490880917485956264448360480),(1192,1531277205794488340),(1193,6863004042621361627298),(1194,4219246329085289787507094672441476),(1195,1720444882952658999),(1196,97019543903250137147949064),(1197,135802303979668),(1198,76473265944715673285705885),(1199,119309092462664),(1200,67101249760377172994998414),(1201,5132043907440586469611377580548244),(1202,67102393593621030745907350),(1203,1139548157295566941),(1204,227055057289238),(1205,68009493660596985775947921),(1206,136904768684215),(1207,1121515067961434281),(1208,11474167581911739138080),(1209,1121526065091354820),(1210,262470492037476332793191841836),(1211,84628054252212832490913800),(1212,1121531560635736217),(1213,1148522370866495638),(1214,11806776430440827191328),(1215,13023694084103341473824),(1216,8560262140434176327816),(1217,136349240836228),(1218,628941247145531512119742283799),(1219,1139511323186667668),(1220,594283460661206683532781674650),(1221,314470018906806646048475709472),(1222,725165861937872926),(1223,127554691555464),(1224,3383655),(1225,1148518522441482390),(1226,6715340009791994380304),(1227,1040442026653720711),(1228,3579091737048506433558),(1229,1108016912255041711),(1231,9371635123209427206198),(1232,9408979012556504359090),(1233,65289410566464070132859025),(1234,53198639728292136364343429),(1235,7969898751338826875025),(1236,67102393467516392284758158),(1237,1134976378954039320),(1238,869298093920936096),(1239,972864940955279495),(1240,7969898751339095335045),(1241,2109531549725297279084583350173704),(1242,2109531549120834369277268762853408),(1244,628941247145531512119742349454),(1245,711652310518341665),(1246,127245530408389195583528998),(1247,314467903397406372079757353001),(1248,3449175),(1249,210562785673238),(1250,210562785673286),(1251,96718751334929821528752159),(1252,96718751479049957943935007),(1253,3449161),(1254,2109610787560546446077945300156424),(1255,1724912745901908006),(1256,4685896367175817945126),(1257,465523892308108917260798054164442099269636),(1258,75262642858011976906588310),(1259,76171182140357687318487176),(1260,631424986976139917556459077794),(1261,3246942243035348779030),(1262,29319919509901367253925910),(1263,15827743316089602965536),(1264,1148518522441425049),(1265,100617461989524),(1266,1540300898059354182),(1267,62870636590031125970272392),(1269,9335097462319832735940),(1270,9335097462319832735908),(1271,194072325898302),(1272,123314603042287727034376258),(1273,5152281742740121736583994464714894),(1274,9224412492627606724791),(1275,16321605477540953281576964),(1276,3514711),(1277,2810167),(1278,232759326447051777217921187848),(1279,1139511323186667667),(1280,1116992773347024937),(1281,855784545857036423),(1282,1139511323186667653),(1283,76776124413265903276703772),(1284,3468384233414621184022),(1285,89766579425510451889864712),(1286,18777313052093003310069228058712522760),(1287,9408961004756541432034),(1288,106389641527148872540094481),(1289,12987449133546133454880),(1290,693273020434064477219409018897),(1291,76473819180408546650243222),(1292,103366375415972),(1293,85772108734599),(1294,1121527164602982497),(1295,111225344855152482161532969),(1296,12080840793),(1297,99136086609449551411879961),(1298,1031427681043259565),(1299,160950945523586523114898718742),(1302,122608969900183),(1303,1121531562716569753),(1304,1785012995462407642489164067422228),(1305,115461676862978686790393950),(1306,13023910283276955811888),(1307,2292179711696774792755625400336416),(1308,139104932888702),(1309,16711975038),(1310,140204646015088),(1311,16711139440),(1312,1080949679992283157),(1313,103366375415941),(1314,99517749108884),(1316,18777313052093003310028687415124893716),(1317,10367362937489166041120),(1318,9335097462319832473764),(1319,864776896871931929),(1320,9187334333253817720985),(1321,3246942239736813895702),(1322,18777130473263230519975806581998821396),(1323,17281748935912820717348933904443293704),(1324,732894658104826098746225115161),(1325,864791195288018969),(1326,1121531562515169481),(1327,819740904289386517),(1328,71335072848857773487980692),(1329,812122821762932697843678650385),(1330,1720444884228038750),(1331,1121500773102297223),(1332,1116996073963298989),(1333,1540287703718494281),(1334,1540287703315718166),(1335,314468810017930061361778638892),(1336,1724939137402593318),(1337,76775644847480476873851038),(1338,1144019871287582878),(1339,1121523316177813670),(1341,1121531562515243209),(1342,12986944725439260139551),(1343,6003850753251713746576600905998344),(1344,1107994922022486151),(1345,1144046262788087982),(1346,103669226351078687398985736),(1347,1396146674501730323),(1348,136904701649097),(1349,34156213174255431560069158),(1350,15200626083974682902576),(1351,972869339471618183),(1352,7969808689242353901701),(1353,138555177115849),(1354,138555177115720),(1355,1121524412534292534),(1356,3481959),(1357,138555177181417),(1358,139654889455711),(1359,972865490711134341),(1360,136904701681880),(1362,9408965504507206557855),(1363,56826191981916165036359704),(1364,138550680207383),(1365,8523251546600475107475),(1366,188022797180950),(1367,9076843046387410083975),(1368,124807187701924),(1369,812122821762932697843544236040),(1370,124806717800596),(1371,9076838516396282527879),(1372,31133086810830535479574550),(1373,1080963976731164695),(1374,67102393539577835217404049),(1375,1139542110049312935),(1376,2941239),(1377,1031423832416747653),(1378,1860038329056550937),(1379,1116992225336787077),(1380,125355601207437),(1381,1107986125795221654),(1383,76775866167871466177216660),(1384,1121500773102297238),(1385,1040435979809628310),(1387,188025011970118),(1388,2435217931103872655364),(1389,9408965512753543889007),(1390,1657386792460812336),(1391,1116998822943662096),(1392,9076667379610442522774),(1393,14093884489946423025695),(1394,1121496924677128255),(1395,7121289989798958989471),(1396,9335178530961348853917),(1397,103366375415845),(1398,84628054252205136379322373),(1399,106115557138460),(1400,1139516820879220884),(1401,1139516820879220900),(1402,2150158270771006118223683948429316),(1403,210015244607582),(1404,108312969494662),(1405,693273021061321334668216442900),(1406,17281748935912820717339926705188536328),(1407,210019539738718),(1408,14905446628855839596585),(1409,74357830281905344559374511),(1410,9408947493957323702462),(1411,1589840493758914615),(1412,84628054292745779295756296),(1413,1139547059999326365),(1414,122105418783589787358388268),(1415,1860020734723022870),(1416,84930876147055783683063816),(1417,227057674731582),(1418,824258248953766021),(1419,237503035326526),(1420,89464347826477860678443013),(1421,1080989261941514281),(1422,12617949347),(1423,1967626490880917445407372778569736),(1424,1080983771162443888),(1425,846779546430898324),(1426,70126110225834137407783044),(1427,15237582597774652137494),(1428,609136625549358428175966994566),(1429,38386973733879541745975321),(1430,59847953106113079178043527),(1431,67102393575606632236368007),(1432,12986944728738331992096),(1433,1144046262788169902),(1434,8191075032088930598975),(1435,693273020434064477219409002513),(1436,981886983952621719),(1437,14631461015),(1438,1720444882952626235),(1439,136904835407974),(1440,846776247694631065),(1441,1121523865060425782),(1442,74356907723996135383269511),(1443,3579091739248066560022),(1444,31133418946815949315579936),(1445,1589840493960429638),(1446,9187302805307445731481),(1447,1860043277463175241),(1448,15237582613719718240311),(1449,14093884491596093440062),(1450,115457101755155197662339103),(1451,1031423832416821381),(1452,13023973324874572046391),(1453,9076843046387611410567),(1454,2292184663456931934276724996833312),(1455,1400679964231917606),(1456,693275741697858329887904022548),(1457,1049447026616762533),(1458,972865490711117959),(1459,9076870068535266394183),(1460,8449514117048363720852),(1461,8560194582591139020881),(1462,8560194582587112038469),(1463,62870636653085369849487496),(1464,58035117751989548841205824),(1465,981897982155882520),(1467,76471236537145840095379486),(1469,9187383869000824160409),(1470,4685909892269290823709),(1471,1585336894332870685),(1472,2576145827361938038853907807453232),(1473,3579082729845963333654),(1474,3579082729847573962781),(1475,8449455562006669271173),(1476,9408884439714182586569),(1477,1031427680908943508),(1478,68010268698602297288630432),(1479,1544768760807088150),(1480,2582796402137187459097),(1481,544758906216522944908151144581),(1483,77077212143019243320033422),(1484,96716463925153882192478225),(1485,96717644530285399425548319),(1486,76473118411324069437014148),(1487,257518127232930543143458381832),(1488,31434764849904481139367944),(1489,815249400700018821),(1490,12986944725439259869213),(1491,111225344864159682557190192),(1492,8560329707622390735017),(1493,1135039063399170237),(1494,1121531562649387177),(1495,188574767890526),(1496,111225344864159681416273961),(1497,1860043827621445670),(1498,136905774579814),(1499,9335097462319832539309),(1500,68009493665100585403318407),(1501,8560329674634894049415),(1502,89466672332408328712167432),(1503,1031423832416788613),(1504,7969898763983680381063),(1505,53174109757298990929493213199947137056),(1506,28413003640132576336879636),(1507,2576145825245948775514051157819424),(1508,28413003640132576336912409),(1509,1008926177124515936),(1510,262470492037476332790507159556),(1511,188022796787734),(1512,28413003680665522671919124),(1513,19948309149408545967489028),(1514,14610298741271156064322),(1516,1040457421158785193),(1517,130869466852455905547681800),(1518,1540340479873703961),(1519,1540279455971729415),(1520,188029843783768),(1521,7969808679346682142867),(1522,15100870713),(1523,126457663250583),(1524,103366241058963),(1526,1540287703315570695),(1527,96717644530288698027540505),(1528,725166961448943632),(1529,11806641322452408795184),(1530,135802303979684),(1531,8301940149613401129108),(1533,4503148070659668846165739286274198),(1534,1031427681043259561),(1536,9334809190150695092252),(1537,57732960210173972947656861),(1539,6678405983748827086872),(1540,76776124422288495693996053),(1543,7084364957205177745436),(1545,1396207697866973206),(1546,69218419633349396719222920),(1547,6235720160275651002503),(1548,8264965591174996852832),(1549,1842008533156143110),(1552,9297983256004196859958),(1554,8523427179288220205191),(1555,31435539694223120019259400),(1556,60452526669359389095264328),(1557,8302007711304795758740),(1558,12282257556),(1559,1116993323573371012),(1560,1121531562246611113),(1561,136349912072213),(1562,347129557624292554592411806440089823068306),(1563,1144000077460652053),(1564,42207978814357867395904583626981883925),(1566,9187491959239097901188),(1568,1008892088639291413),(1572,1544804498760589406),(1573,4685981958111276761110),(1574,38387564200847579227340822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac37d8a1307b9 0x12445c8866f0736 0x30cc1888b61097a 0xcfc4318a4f0f46) (w 0x22642b985030672 0x27445484a30386 0x212c01187810206 0x2262011c8b711be)) (q (w 0x121c2428781048e 0x1fd446f88b70046 0x43437c4023804a 0x70e2bb8334813b) (w 0x23a41f48bed0c95 0x1ec03886d08603 0x99416e8b40866b 0x305c3dc4337865e))) (q (q (w 0xd0c31b859a892b 0x147c16e8283081a 0x2e2c55a82eb0a42 0x147a282c1fb0ae2) (w 0x17ee290857783ca 0x198e075832f05dd 0x15c451785d304f1 0x4143228bd48e03)) (q (w 0x29b423b839d073e 0x1c1436b89f908de 0x23141d785330dfe 0x3b43688039184a) (w 0x1e9428284bd01aa 0x81c14788ab0cc6 0xcd4127824b0e02 0x22e42b881fb0a82)))) (q (q (q (w 0x20e442687f91136 0xf9a282c023004a 0x14411743e78752 0x92c175828f0e96) (w 0x1274043857b16f6 0x1c064bc85e30baa 0x2c941f5842907cd 0x174c13c88b887cf)) (q (w 0x1414382c979010e 0x1c435d45058046 0x10ba394c21b0496 0x23a453683cb09aa) (w 0x10be5ef83af11ce 0x10bc59f8729115d 0x1bbc37988fd1396 0x12f40da84470a02))) (q (q (w 0x18ac314889f116a 0xce433b85d510b2 0x223c1778ab505d6 0x1ca636e87990fca) (w 0x1d2e59f8bbb115d 0x1bcc47e89cb085d 0x111c0da85010dde 0x18a431688b510b2)) (q (w 0x1e64315889f097a 0x1b2c038874b0dba 0x210439480e501da 0x932217c839111e) (w 0x14fc35d829500e2 0xcdc5a0821b0bb6 0x15940fa81e7067e 0x230425e8582866f))))) (q (q (q (q (w 0x1bce463879b1142 0xfb41ab819d0929 0x22bc45d86cb0a8a 0x2d0419b861b05be) (w 0x227c44781f9067e 0xcde31488b50c56 0x160a1f6cb4b0b05 0x28ec42c84dd160e)) (q (w 0x18a445a84bd0c5a 0x1e640758336892b 0x223c315889f092a 0x18ac5be889e866f) (w 0xce419f88590f32 0xebc2f088bb12b6 0x22d224ac5e3115e 0x12f41f687298c52))) (q (q (w 0x3ac3cc862b113e 0x22ec45783af092a 0x210419b85e10bc6 0x8c012842f111e) (w 0x181428f43ed8a0a 0x862217c2ef156a 0x2e7210cc1fb131e 0x86403d80710732)) (q (w 0xfb42b881fb0a82 0x1e621f6c5050046 0x67445d889f08f2 0x13c402814501d6) (w 0x2c941f383ab0782 0x864380862b03f2 0x12743b785d50bc2 0xfb42bd8979010e)))) (q (q (q (w 0xfb601180250a0a 0x21e223cc07b1851 0x18ac44644958e0a 0x1c16315889e8a0b) (w 0x14142bd80870432 0xfb42418485092a 0xa5416c43ed8046 0x1d4660d83e8892b)) (q (w 0x2eb23e7cbdb0dcd 0x13742c347df8bc6 0x1fb645a88af0fd3 0x186c31487df1176) (w 0x223c31584a1113e 0x1fce1f680231172 0x2ea413c86a50a3d 0x1a960fd85710a1e))) (q (q (w 0xa0c20686350b35 0x2ad417785210a3e 0x7922cdc1fb0ae2 0xce290851f0066) (w 0x154097831110c9 0x2a6429982070496 0x104c37386e30cde 0x23141d7884d0206)) (q (w 0x226c06a81fb0f06 0x1a942b8859b0c72 0x175401982ea83cb 0x18ac0f2459b8ba6) (w 0x7ec2cd85f10942 0x8c01287f30ae2 0x292c48341e587da 0xed410989da8d4b)))))) (q (q (q (q (q (w 0x201649a80228fe7 0x19dc55f82950491 0x21ee55a82ef023a 0x2ccc1f583a911e5) (w 0xeec16c829511fe 0x88603a8221132e 0x254a43ec3ed0eed 0xcbc17482ef05ba)) (q (w 0xc0647e830091d3 0x136c22083b313b9 0x3bc07386d091e7 0x248e0d28b4691ff) (w 0x24d6432862711c5 0x8844248a651085 0x23bc1a086f90c52 0x18242bd8a5f067e))) (q (q (w 0x250408183f29283 0x227c26e81230e6e 0x6ec12288409283 0x22ec4a0889f09ba) (w 0x21f445c85cd0c36 0x7941f68025100a 0xe8c5d542458046 0x174c5fa85210a3e)) (q (w 0x7ec2bd8c310c6a 0x20161ed82788b9b 0x17c40fd8b69156a 0x20145d4487d8af6) (w 0x21f2402c57b0a1e 0x21f60fd82eb0baa 0x1d41a28b0504f1 0x167c29686d105fe)))) (q (q (q (w 0x1e9413580e701de 0x178426984bd09ee 0x13de042875a84d7 0xe6c21d844d07c2) (w 0x231413586670a02 0x17c446d88050f12 0x1c6c37d85e10c46 0x136c26a83ab1206)) (q (w 0x1994335866f11c6 0x2d841f98bc51216 0x6ec42681030622 0x15ec41c87831156) (w 0x9ae43e80d50b9a 0x23bc1a080750da1 0x219457787a5182a 0x13da296c4bd0ff2))) (q (q (w 0x21945a38c150372 0x24d408184dd0ff2 0x1e0c455852d109a 0xfb401285cd04d6) (w 0x9ae122802303ca 0x12f45bf8b590c9d 0xd3c0d8877509ba 0xc9419c8c070eda)) (q (w 0x1c4c553873b1076 0x13de0fd876b0f0a 0xce43cb818510ad 0xb9c06a80e7064a) (w 0x1c7408182df1076 0x6160fd883f115a 0x7ac5b4883b0725 0x1be4073878e8a5b))))) (q (q (q (q (w 0x1ba407387a68ccf 0x199e333810307e6 0x11bc04580890741 0x40433986d702d2) (w 0x2dfc5a386fb0de2 0x20e4427874709ba 0x2cd2044c4bd0376 0xfcc24787c509a6)) (q (w 0x40c1888b85168e 0x32417383250112 0x77c06182df0196 0x199c0b084bd01e2) (w 0x22606a83790376 0x22cc3c883410d9d 0x2fa2045c4bd0c5a 0x20dc37c80c38672))) (q (q (w 0x1cf41a0801482d3 0x560d781b91166 0x137443380c30dd1 0x5a40818015168e) (w 0x61429680890116 0x1fc042862b09ee 0x9ac10c861b00ea 0xf0c2bd824503f6)) (q (w 0xfb4011802503ca 0x120c39287748113 0x8c1f68089090e 0x22626f89228047) (w 0x18ac061c0231065 0x209a0b4c0231062 0x18a441741df8046 0x71c15d874483cb)))) (q (q (q (w 0x10dc1a789f31702 0x18b42dc881d086a 0x28743d6821b0b3e 0x21ac079810714ee) (w 0x206c56b847b0756 0x20c40f285bb1046 0x19210dc83509ba 0x86c4fc80658e6e)) (q (w 0x20c40f2883509ba 0x5140df87ac8437 0x2dfc07981070f1a 0x1cdc4e086f708f6) (w 0x20741a78b530e66 0x18a4414862d105e 0x1374043849d0ede 0x77c30d88350436))) (q (q (w 0x9440d88310ed2 0x8c0b488250186 0x40c1f9881c83bf 0x306c4f8421b9036) (w 0x20d4316821a84d7 0x5a441281df0c36 0x9401188310186 0x30e241892c804b)) (q (w 0x4c2011c023004a 0xab41c140259496 0x77e587866482d3 0x1d0427885b50c31) (w 0xe862ea85dd0966 0xfb65ef83b11509 0x306c1f483ad173d 0x2c4409843ed87da))))))) (q (q (q (q (q (q (w 0x12ce47e8bdc891f 0xbea2eec3a70b89 0x3944c146738206 0x1ec03883988e27) (w 0x15042b682190102 0x1ee45b807183f6 0x22641ccc247116d 0x15762ae80328adb)) (q (w 0x22641d788c30a1e 0x140e28188b68e4b 0x29b21b2c4f106c9 0x5240c0473d971e) (w 0xb2610f82c88303 0x15cc0fe83a50a49 0x1e460a689828ae7 0x1794287821f0d75))) (q (q (w 0x21ae1b389d48d77 0x7f41d285d30a41 0x276088809c90fb 0xbf21caca810729) (w 0x46436848b3840e 0x137c5e84923822e 0x111c48e88e6926b 0x25062268500923b)) (q (w 0xdac4b249538372 0x265e1b6830c92cb 0x1b3608781150d99 0x2f3a4cec37114a1) (w 0x2f324dbca11128e 0x11ea4eac3b50766 0x137c3e889e993f6 0x6f415d838293f7)))) (q (q (q (w 0xebc4e28b529427 0x28a65c7847a938b 0x11340de894d1425 0x28ae4f884fe9427) (w 0x24f431984dd1151 0x19244164a4790c6 0xf1c1f288989497 0x13fc02a83ab0876)) (q (w 0x23f4378813315ae 0x1b6c36a86d70cde 0x1b6e09084f50946 0x131626284c90e81) (w 0x293e10983b514a5 0x2c3253cc3bf0a8d 0x13a45e84a85868e 0x2a8e08886e89533))) (q (q (w 0x28d4553c1bd1421 0x1b3a566c44d0576 0x2282367c10d0222 0x19940964ad58c56) (w 0x25a608083b512d2 0x11dc3c484d913a9 0x15162a288b489b3 0x2060f380810fe1)) (q (w 0x137408389c315c5 0x2b8e0848a4e83cf 0x202a586c46d09f1 0xec45294b118c56) (w 0xeac5294b338416 0x2cd629f853d040e 0x16cc21a843713e5 0xa844dc8a7693e7))))) (q (q (q (q (w 0x2cfe2dc829b053e 0x2aca5a0c91314c9 0x1fa44174ab380ce 0x246a5a5c829104a) (w 0x27cc59f491b86ae 0x293457c851c967f 0x25845fd814d0b2a 0x15642d98437086a)) (q (w 0x29da21ac1130a1e 0x10d42dc83bf0536 0xc0c1b68a82886b 0x44c21a82290d8e) (w 0xae438d8ba6886b 0x20722d9c7490dea 0x80c2174af98c5a 0x1ec459f81350d9e))) (q (q (w 0x18ac314883703ce 0x156449889330c5a 0x248450e859f1542 0x19fc3638b7096b3) (w 0x2efc4cd872f1506 0x16ca397c7d505b6 0x6743d884ff038e 0x1cbc41b8b5903ce)) (q (w 0x111c42c8a1d0b3e 0x2184498876f10aa 0x137431688030c52 0x21622d9c9331242) (w 0x215424e85f10ade 0x2be42d9885b0fd2 0x18b43b6862910c2 0x16ce49989210046)))) (q (q (q (w 0x5140a0807316e1 0x2842367c1710d9e 0x1d2415c844d146a 0x2074367819d038e) (w 0x16840f388550f62 0x17b442d88370fd2 0x13742d985e30bca 0x24cc430876d1006)) (q (w 0x8c314862d1242 0x16ce0dc8a148573 0x17b607e81a51219 0xc2c367c1b9166d) (w 0xc22185c1b91422 0x1f3c23d472f8192 0x1f3e3e78a6c8e93 0x227a472c38f11c9))) (q (q (w 0xd5c5144a158ade 0x137c2f6435789d2 0x1834428885a9453 0x11ec4fc873714ca) (w 0x22cc53b4a3589ba 0x19dc49f8a189167 0x2b44565893f86ce 0x15c2208af495f3)) (q (w 0x4c427f878909ae 0x1bbc373866f01ba 0x110626e847b11fa 0x40c26bca3510b1) (w 0x218406a80db181e 0x28d649989210c52 0x135e31484d710c1 0x2cde49989210c5a)))))) (q (q (q (q (q (w 0x3cc0818af9106d 0x28d451487b1166e 0x18b440e87d50572 0x36c6074a359242) (w 0x24fc3d84af981aa 0x3cc07e8acb11da 0x207451a8a5b166e 0x18b43ea82b90046)) (q (w 0x219c26e8a08927f 0x216c1068a5b0bc2 0x40c01188030bc6 0x18b449f85e5106e) (w 0x232215cc9210572 0x217249fc8bd0fd2 0xb6215cc2b90c5a 0xcc43d45ab8b56))) (q (q (w 0x216442d81fb0a1e 0x21542a8854b1006 0x18a42f88861093a 0x1db440e87d50a92) (w 0x135a42ec62d0572 0xf6c10c44d78206 0x217251ac8591752 0x27d226bc62d09ae)) (q (w 0xfc447685f71676 0x8042dc836704ca 0x19dc50c850f143a 0x216459bc2db0e32) (w 0x20dc57c8a290f62 0x182442e87d509ae 0x18b442d881d0c52 0x152451a8a5a89af)))) (q (q (q (w 0x13d4250885b0572 0x290c0454a298242 0x19dc36380fd0112 0x2cdc4cd8a830f62) (w 0x28a416d8859143a 0x152442d84d70be2 0x182442e87d50572 0x22e316881d0c52)) (q (w 0x148429286051561 0x7ec10c85f107b6 0x152c401885510b2 0x18a4430808b0a9a) (w 0x18b415c8549103a 0x153431488608117 0x2484045893289af 0x1d9c24e88088117))) (q (q (w 0x217626e8c4a8f63 0x2154314854b10c1 0x2154123881c90ab 0x1db442c84d71006) (w 0x178c42d87d50572 0xae23b6c08b0c5a 0x18b42f1885b09ae 0x5409544d78116)) (q (w 0x154042807501aa 0x20740fd821905d6 0x137423d86e70cde 0x2154315887d10ae) (w 0x40c26b880310b2 0x219c42d88370eda 0x17842f185e50c5a 0xae42a4808b0baa))))) (q (q (q (q (w 0xb4301817c802b 0xd5a045c5210a3a 0x82c50442b9820e 0x8a44c1420b8212) (w 0xd5e25e87a285d7 0x22e1d280e90115 0x260c16780730279 0x7fe075834103fe)) (q (w 0xeec039822700a5 0xb744c18265059e 0x23ec1a081ff0116 0x156c28783390fea) (w 0xb4c14782d880a7 0x147c2e382010b3e 0x1bd41d585890e36 0x6cc27c8653146e))) (q (q (w 0xa9428780af089a 0x10ac1f58954815f 0x260c04f819909e6 0x221c17480cb059e) (w 0x17dc16e832302b2 0x1d6456f80830596 0x188402987a3015e 0x18cc454863111b2)) (q (w 0x2be1c3855b0672 0x2b7c08381a9168d 0x23ec46982dd1096 0x212c0798ad28197) (w 0x1e8c0d4cb851706 0xe1c05787c10196 0x2412057c6331152 0x1b9c47d86551826)))) (q (q (q (w 0x2e1423d859f0f46 0x212c3e0810703ce 0x1fd41a2835b04d2 0xce4057838a83ff) (w 0x41c569884a815f 0x7245a387c101e6 0x22a40ff80af033a 0x143c2ad8bb70c66)) (q (w 0xeec1138542815f 0x175416e898304ca 0x23ec0e883410116 0x2edc05784bd0f46) (w 0xce445b850f0ab6 0x1e0401188991062 0x291c49e88c30fea 0x22e00a86331152))) (q (q (w 0x1541528b5114fd 0x2b4c0a2838b1096 0x11ec30880f3068a 0x1bbc34488fd1226) (w 0x260a057c5830df6 0x1b741a08b650406 0x2bc25e87a301d6 0x12f40d440af8672)) (q (w 0x7241c487a30f82 0x22dc05781a983a2 0x22c1e1849f1062 0x24f452388d91152) (w 0x230c40a86310c66 0x22e00a80230f02 0x22a402980cb0f81 0x1cc4c140538c66)))))))) (q (q (q (q (q (q (q (w 0xba409e820305be 0x80c29040af85de 0x16f430640cb874a 0x27e4377873709f2) (w 0x744a841d191fa 0x7bc34486d7046a 0x1ae45fa86fb0de2 0xbdc179853d09f2)) (q (w 0x18442cf85bd0b46 0x4144f285490c1a 0x13e200ec1d108f6 0x1b5c37b895116da) (w 0x1cc00e87310e6e 0x3944c180390776 0x1f0416780af01aa 0x143c06588a9170a))) (q (q (w 0x152444c88b71186 0x212c3b88ad2803b 0xa9402987a3003a 0x22a419c81ff0716) (w 0x143c0658bb70c66 0x18c446c88b71186 0x150a00ec5491132 0x260c1dd8053809a)) (q (w 0x3ac1a085d5015e 0x7425e87a311f6 0x32c31988a90672 0x226445b88c30a1e) (w 0xe6440a401d8a92 0x291c45481a9003a 0xe3444c8633127a 0x20c446187f50116)))) (q (q (q (w 0xca00ec0150f02 0x22dc2878b8b03f6 0xf0c2a48551102a 0x6a431888d88353) (w 0x230c4188339003a 0x263a00ec08b002a 0x14fa045c7dd010e 0x97c12441d18b62)) (q (w 0xcb40fd81f71106 0x233400e41ff8a1e 0x91c418401d802a 0x171a124c815116e) (w 0xa9412183ab16d6 0x31241c589ad13ca 0x149c08983610606 0x90e5a087170b42))) (q (q (w 0xc0c15282070471 0x2dbc1ad42398716 0xbcc46b4269870e 0x254427c844503c6) (w 0x2d0434086d50dde 0x35407587a3097a 0xed40798105015e 0x72462489e508f6)) (q (w 0x8340f387c1116e 0x233401188150b42 0x145c0158606815f 0x804121809f142e) (w 0x10ec45b87c10eb2 0xe6c0ce81a10366 0x254427e84f900e6 0x1bbc3b88983097a))))) (q (q (q (q (w 0x3b407287a30daa 0x2bcc4698b4101aa 0x20c4057884b15e2 0x22643fa8781071a) (w 0x18cc454863111b2 0x2bc2a68248815f 0x18c449e8a4711b2 0x543c087f51132)) (q (w 0x5441840af803a 0x2be05783390367 0x22a2121c3391061 0x18cc49e88d90fd2) (w 0x2bc00e80150c62 0x2be26e8918803b 0x1e2124c5031029 0x534048874108aa))) (q (q (w 0xb2e0bb817d02a2 0xd140dc82c30eb1 0x246c48c84410f82 0x212c50082dd0206) (w 0x48406a8af105d2 0xb4e3fa8881119a 0xd144258103015d 0x1fd456f82c315ce)) (q (w 0x3c2057c759039a 0x221c174814f02aa 0x17dc1ae82dd0646 0x17b418587c1015e) (w 0x30bc56940af8242 0x5243fb415586c2 0xf7c321855b0752 0x27c41dd864b07ca)))) (q (q (q (w 0x15402e80570876 0x75409584ff1306 0x1d6433786ef13fe 0x1b9c36f88fd0f46) (w 0x11ec25e84b7136e 0x1f0407e8089034a 0x2bc4579803102aa 0x6cc16980af1402)) (q (w 0x230c44c8881119a 0x22a431888d9148e 0x7409086330946 0x22da095c93d002a) (w 0x20542b3883103fe 0x4aa0a4c0150fea 0x226446181490486 0x2d7c17e412b802a))) (q (q (w 0x205428188308293 0x92416980ae839b 0x291c49e801d0366 0x18cc454863111b2) (w 0x8e2057c0151132 0x1f0425e869f06c2 0x49c07e84fd1422 0x1bbc62580f30252)) (q (w 0x2bcc5a081ef0d02 0x4842a681b31402 0x2364523893d003a 0x5431988a90c62) (w 0x5444c80af039a 0x2be00a82430256 0xf42093c4ab08d1 0x23f436086ef161a)))))) (q (q (q (q (q (w 0xc4c55687490dc6 0x27f2094c0690206 0x5543e080fd034a 0x212c16d82d3110e) (w 0x15442c388c30252 0x4a6223833900d2 0x8c0d4854b1185 0x23644548129102a)) (q (w 0x23343188633148e 0xce4057801d002a 0x16aa00ec93d0366 0x97c0e840af8772) (w 0x27aa094c5e704ca 0x74431412b8746 0x16b44ae4015802a 0x25c3a0401d8b96))) (q (q (w 0x2c2c0bb817d02a2 0x6a63e5826482ab 0x6ce44e84971159 0x7362fa84c70c0d) (w 0x20c20e8c28f0b9d 0xebc4df41ff8c52 0x17dc58182648473 0x155c35942438bae)) (q (w 0x97e08989a28493 0x2a2a161c4550171 0xd9c1b142d3840e 0xc0e089814485e7) (w 0x181c2ca83670351 0xcb6346882c8353 0x167c2d08a1d0ef1 0xe0c5768a4a8673)))) (q (q (q (w 0xd6e33786af056e 0xd7608080570e91 0x28721b1c5390469 0x27604e8387967e) (w 0x1c3a169c2d30619 0x2874421438987fe 0x2ca21c5c59f0b42 0x6ec5e243a98756)) (q (w 0x13fc40888948857 0x1bdc0968aed09fa 0x125e35486ad0cd2 0x78a255c0570261) (w 0x85226bc34f041a 0x9b411a823f0a9a 0x19241a8867d105a 0x4040928383070a))) (q (q (w 0x37422086ad0d0e 0x6ec0918b2b01ae 0x85626e8015056e 0x13ce07989a30e89) (w 0x14ba26bc4d71035 0x3dc23a835b0e0e 0x99c17945178a9a 0x20ac3e684bd04aa)) (q (w 0x28744134539904a 0x14e449b85678b3e 0x20d4315882509ba 0x23f44e945398c36) (w 0x170c57e871700ba 0x160e12a827104da 0x153425e84bb096e 0x14e44378829126e))))) (q (q (q (q (w 0xe0c1c2834906a2 0x243424b87ad01e6 0x86c0dd8a9906ba 0xadc40f882b06f2) (w 0x209426e882f002a 0x86e30d88350c56 0x135a29cc76f0ed1 0x1d1404181c70606)) (q (w 0x1f6c2a687ad159a 0x257c29c886f1052 0xadc411821b0ed2 0x209426e882f002a) (w 0x86e30d88350c56 0xfcc50984f30f59 0xc0e26e834f1236 0x2b343d6825f0e89))) (q (q (w 0x17c443785490fb6 0xc0c40d85e50ede 0x35410a876912be 0x207c41588230436) (w 0x13744178015056e 0x186c41a862b104a 0x26c443b81448437 0x20c5bf878d039e)) (q (w 0x2b345a087450dde 0x17c443788290a92 0x1da42f2876f12be 0x86c18783151036) (w 0x186c412883509ba 0x208c41787ff0c56 0x199210dc1ff002a 0x2c7a12fc8c1169e)))) (q (q (q (w 0x2922181c1bb00d2 0x111c18144d78376 0x14e6112899689e7 0x160603481ad0b01) (w 0x15fc56e85851179 0x81c53b88c68b0b 0x135c52a83ab075e 0x1c3a2d5c2b70376)) (q (w 0x1c6c1e585c9073a 0x6fc21a45ed8d82 0x212407983f28c43 0xde40df8621070e) (w 0x229c50e87f1002a 0x9941708a508c43 0x168c546463186ce 0x29da211c43f0846))) (q (q (w 0x2ec41d583c7177a 0x1a244e0871b08ee 0x24e439c87330e6a 0x1e321e3c2b70aa2) (w 0x1bdc40d8b7f086a 0x1eb438f834f038e 0x1f6c5d38b810e8a 0x209c50e859f159a)) (q (w 0x1f341e183030ed2 0x137400a8609056e 0x154427a8b4b088e 0x252c53e4435905e) (w 0xec44fb45a39392 0x23f458c89e5155a 0x1c8438b834f0d12 0x28742cf8ba71702))))))) (q (q (q (q (q (q (w 0x10d410a85a3104e 0x5415b881f1056 0x13d45a5844709ba 0x277a21ac82f0aa2) (w 0x2e9c5c0871f06f6 0x10d42b3837b888e 0x154427a84dd1696 0x10d600a882f056e)) (q (w 0x20922b3c6891631 0x247c21a86438c56 0x7fe0ff821b0ffe 0x105a21ac5b10f8d) (w 0xe8c267845d0122 0x25341c2467d8b26 0x1d64192844d037a 0x2c2c2c9867d0c0e))) (q (q (w 0x17cc26984f106ca 0x23f437b84d889e3 0x136626f86810d0e 0x13742df85071315) (w 0x4fc01885208a0f 0xb4a018c07d074a 0x6a4574836d0b12 0x13342e985d70bb6)) (q (w 0xc0c23a8a3085a7 0x111c15b81bb09ae 0x14e62f585388b7f 0x9f404983a70a45) (w 0x12bc0af4093812e 0x34c2588468812f 0x34e17089f50646 0x14e413285ff0125)))) (q (q (q (w 0x20c20afc50f0bb2 0xa8453c44b183fe 0x2efa34fc0ab014e 0x158405746b385b6) (w 0x15860ec87bc815f 0x382040c1ed0101 0x17a44ec40e1871a 0x42e1c6810a83db)) (q (w 0x1ae236ac38d17a5 0xe4445f46b98722 0xb5619782d48dbf 0x2b22ccc1d30b31) (w 0x18ac2e640ad8016 0x1db60f588e88b9b 0x130a3dec5511565 0x6ac3f744c383d6))) (q (q (w 0x1f562438bc88f97 0x1ad23f7c4871789 0x16bc4f946b5871e 0x200e1c889d48fff) (w 0x1a7a3f9c1090fe5 0x7ac33f469f8532 0x2076243890c8cff 0xfca40fc5d91465)) (q (w 0x7ac13d43f38906 0x20b619f896284f7 0x1f3a41bc4891239 0x10fc1e747cf891a) (w 0x2262458088879f 0xaa221fc30f0b81 0xfc40ab42a98762 0xe862ec83a082af))))) (q (q (q (q (w 0xfa165c1c10595 0x2b74021403f871e 0xe3e19f83408087 0x166201ec03d0dbd) (w 0x38c14043b1899a 0xa0624487e881c7 0xaa2044c0fd0111 0x3ac0ab42a98722)) (q (w 0xe462b2887a82af 0x6a21d0c3730741 0x2b7401f41a98666 0x18a430d88dc807f) (w 0xc2408c83768667 0x1ba412b822914ce 0x178c130861b08b6 0xcfc1c78a0505b6))) (q (q (w 0x1ba454086c684c3 0x28141c782610c36 0x1f4a130c2db0bc6 0x266c0788265019a) (w 0x6cc44e8a1d0f66 0x143c1008aa10c36 0x221c50c8b1d1472 0x98416d85e305d2)) (q (w 0x1ff20d9c01506f2 0x266c3e345998c36 0x6cc51c86770ab2 0x6ce2cc82db0bc6) (w 0x111c2cf879f0a01 0xadc0da8a1d097a 0x28fc3d388ad0aa2 0x98451c861b0c56)))) (q (q (q (w 0x186c40c426186f2 0x540d982610b33 0x1abc4be41b383fe 0xeac48188b284c3) (w 0x40c483890b0cca 0x1dbc45687850376 0x213c44e830f0c56 0x166430d8a39002a)) (q (w 0x1b7e03489768b83 0x18a446e82b714b1 0x104c1d58a77040e 0x199433588fd0d0a) (w 0x2cfa3cfc30f0dbe 0x1b740df82031546 0x22b450e8629071e 0x1f1e2f18559145e))) (q (q (w 0x1f1c3d381b51749 0x23f437b885f0f8a 0x167c5d887170e3e 0x23742238a1d0aa2) (w 0x1e145178629115a 0x213c45d85590f3e 0x17042f1801506f2 0x7fc0d985990c36)) (q (w 0x1ba41b38a668367 0x1ff4502833b071e 0xd9c06483068b33 0x290c174820101e2) (w 0x170616d85e51432 0x19dc51880f31595 0x16642e0879f864a 0xc540dd89350f8a)))))) (q (q (q (q (q (w 0x23743d982b70f0a 0x18a431588ad1176 0x543fe8819113a 0x18ac45645998bca) (w 0x23743c283150b56 0x80431845ab8c52 0x20dc33b86611432 0x22b44cf84bd1596)) (q (w 0x16ac31586b3140e 0x166445d862911ba 0x186c46387fd1032 0x7fc00a82f10bca) (w 0xeac1ee45998366 0x195c33243dd8736 0x1e2402e83008b57 0x1a1437d8a87047a))) (q (q (w 0x1994335866f1206 0x10ac0dd8b6109aa 0xc3c10688d5115a 0x18ac15b854d0206) (w 0x256a180c015147e 0x1d72318c33f01d6 0x1a1c4d786f71282 0x7bc07282370dd2)) (q (w 0x1aa232bcbf512b6 0xe14374c51f137a 0x1f1432b83250c0a 0x1e9c0da84bd170a) (w 0xadc45680cb0c62 0x28fc31585d30a9a 0xc043c2849d0be2 0x83444e88bb0ade)))) (q (q (q (w 0x1f3a180c015061e 0x4f232bc0690206 0x1f3e07581cf122e 0x12f42808bb30ddd) (w 0x1f3c3d387d3836a 0x283402a80670eba 0xebc10688ad088e 0x1e1431488dd0a9e)) (q (w 0xc0400a830f0cae 0x231c40c884f0c56 0x1bdc5d243019072 0x166430d83008caf) (w 0x1ae20d9c1ff0366 0x2bb456b84ff0836 0x1cdc33789c10dee 0xc0626e87390e66))) (q (q (w 0x3dc56983450c22 0x6ec1ae881d01e6 0x5426e8527062a 0x1ddc3b7888e8b33) (w 0x27d406683ee8f9f 0x2afc1328a430bee 0x1b1c53b81e90c9a 0x2edc4cd8a830b72)) (q (w 0x1f3c2ac850f143a 0xb6c2f286090b32 0x306417943ef8c52 0x22343f087b70196) (w 0x15642878bb70c56 0x5418a8a990e0a 0x158c446459987de 0x166449585f10c56))))) (q (q (q (q (w 0x17940ff81b307de 0x10ec05d875487df 0x2b5c59884ff1006 0x19bc4e086f715da) (w 0x1ce439987370602 0x73423485df103e 0x116c564827304fe 0x11c18a84dd0a22)) (q (w 0x2b441a288f10096 0x7a433b8a190376 0x19fc090800b01e2 0xc304801506f2) (w 0x2b2c16d8309045a 0xadc5e340bb8bca 0x8041b387bb0f7e 0x1f8c50c80bb0c52))) (q (q (w 0x2b440f483450cee 0x3cc07b8acb0612 0x6ec49a835d103a 0x137416d85e5062a) (w 0x1bbc5bf40bb802a 0x22d43cc80f19682 0x22bc3bb88d30c52 0x1de20f4c01509ba)) (q (w 0x5ba180c8910f66 0x1bc050836714e6 0x7346038b7314ce 0xcfc4c3833b0cfa) (w 0x2ec43af85890876 0x1c5c39d8b7f0b86 0xce45a08acd0dde 0x1d943bf854d056e)))) (q (q (q (w 0x137430483790ee6 0x1e52050c629002a 0x1ecc469889701e2 0x7a431483010142) (w 0x28600a84dd0176 0xd9c56840bb8e0a 0x1f84502833b1832 0x17040d6879e81e3)) (q (w 0x1edc15b80f10f2e 0xc5409087e1114e 0x18ac078c5e50c52 0x5418a8a990176) (w 0x28542f840bb8142 0x24ec3db416f8bca 0x7a61928677169a 0x24ac315816f1119))) (q (q (w 0x7fc1f780a10176 0xc2c4ca40a18366 0x1e3c3148849070e 0x28742cf8937097a) (w 0x20743d780f31082 0x137418a81bb126a 0x18ac3b7883f0ed6 0x20f4304801506f2)) (q (w 0xd241a885828177 0x262c1c284bb096e 0xadc2d08497126e 0x58431488490a9a) (w 0x20e418a81bb06ba 0x5be422801509ba 0x24dc1c586291091 0x21040b7878f097a))))))))) (q (q (q (q (q (q (q (q (w 0x137405d88430376 0x12f449b416f802a 0x21243c785a1036a 0x2a5c2f886290c62) (w 0x13740b7876b093a 0x2ec421883d002a 0x2ec315883e8177 0x40c1f987048177)) (q (w 0x13459f416f802a 0xee42848a771652 0xc0628785630bc6 0x27c53b804d0325) (w 0x5440a983f50776 0xc045e585f5098e 0x18ac3f0867d0382 0x1e5c0d686a4809b))) (q (q (w 0xadc3a784d3009a 0x18a445387e31232 0x1edc0b7850f0196 0x18241bc85630c56) (w 0x40c1f98a99069e 0x54e00a80bb061e 0x229a0b7c3f3113d 0x195439c89090c52)) (q (w 0xd3c450820d05fe 0x54187810307e6 0x54e05d81530c56 0x5408183f30a09) (w 0x141a0a9c0bb02a6 0x2cfc3bf819d056e 0x1ddc2878a1d0c52 0xfcc07981070ec2)))) (q (q (q (w 0x158c315876f0eea 0xc3c30483790bc6 0x1faa0c9c015069e 0x8341878301869e) (w 0x834180889e8617 0x54187862b115e 0x153426e81e28603 0x1a743a941e38b42)) (q (w 0xfcc509849d01e6 0x1de446087bb09ba 0x1dd21f7c34f1142 0x5121fac77f03c6) (w 0x1cc08886ab17e6 0x39411b871d0d0a 0x116e5fa895b03de 0xc9430286e906f9))) (q (q (w 0x1edc2a682b708b6 0x174c065830b114e 0x8341fa849d0be2 0x15bc315891b07de) (w 0xc3c0c986290602 0x54c00a80bb069e 0x64e0ff81b30142 0x18241bc8387111d)) (q (w 0x1d340e383f301e6 0x223426e834f1426 0x225c48d87b50c56 0x8340f14301802a) (w 0x18ac44683011122 0x64c3b98629112e 0x2ec187834f02a6 0x6cc0ff80150142))))) (q (q (q (q (w 0x2864100880c8143 0x2b2c568867706ce 0x13740dd881d01e6 0xbd42f2862b1016) (w 0xfcc58840bb8f92 0x1eac05d88010206 0x2ee17a80151532 0x54e40087b31019)) (q (w 0x284c079869d0e85 0x18ac40584dd07e6 0x18a4409891b0f56 0x1d9c3d88153069e) (w 0x28440482f50176 0x2860d981ff002a 0x20fc42484dd09e5 0x111c45a40bb862a))) (q (q (w 0x227c18a84dd0606 0x4cc223825e82a7 0x3c426e81bb0606 0x17942f881530ab2) (w 0x4841e184a10176 0x5418a8a9900d2 0x1b7a05dc6290c56 0x2ec1a7810303be)) (q (w 0x232a05dc015062a 0xbcc33f83091746 0x3c63f082db0226 0x1ee4357897d14a1) (w 0x6d45bf85a30df6 0x22d43cc8447056e 0x2ec3bb88d3113e 0x24da0a9c2db002a)))) (q (q (q (w 0x28740da84bd0b3e 0x64e45387a109ba 0xd143268135060d 0x2a0c5c086c70a86) (w 0x137450e859f1336 0x156416d85e50c12 0x14f20f1caa10a1e 0x167c47e825f97c2)) (q (w 0xd4c1c1898b0d4e 0x3c43db819f09d2 0x154415b81e30f2e 0x2a8425088d30326) (w 0xf0c1bc85590a1e 0x54c2f280150c12 0x1de4140877e8603 0x12f45a4430b8eea))) (q (q (w 0x1e8446084dd036a 0x98437d43f5914e 0x1e6c3798a51036a 0x111c14085a30f76) (w 0x2892130c3f50c12 0x29445a683670cee 0x161c27487b708b7 0xadc1308ad50fc2)) (q (w 0xc0418588d307ea 0x2ec31482db02a6 0x80c04e4153802a 0xde45bb86dd1082) (w 0x20fc26e85871086 0x1ebc00a86091092 0x12f41c58936813b 0x2743c78841036a)))))) (q (q (q (q (q (w 0x137422382b70b46 0x54c3b5883f1092 0x18ac05d80150c52 0xa7419c877682a7) (w 0x13742238551056e 0x9861a787750efe 0x167c0a085ef0239 0x284c5c080f30e7e)) (q (w 0x541a784dd07e6 0x176c45a82b7113e 0x58419f80eb05d2 0x2c6c00a82610d26) (w 0x47605d81530c52 0x1e640da897f16fd 0xc0615b834f053b 0x110c263c0611799))) (q (q (w 0x22d4180889e89e7 0x540a98629023a 0x182431087be823b 0x13744288b808603) (w 0x444557813c8a0f 0x141c3db898d0e3a 0x80c1808551056e 0x5407586dd071e)) (q (w 0x143c2ac85e30786 0x14fc344888a8603 0x7bc4ab859f0e72 0xe6c4728521078e) (w 0x108c28785590bc6 0x41408482b70aa2 0x11ba1e3c34f1232 0x1abc36b837d02ce)))) (q (q (q (w 0x184c4c587390e62 0x130425c84c68b07 0x14f41d5892f184e 0x4141e385830b3e) (w 0x178c1a789190212 0x1544211850f0ab2 0xec47243c7856e 0x195434488fd094e)) (q (w 0x239201dc7210e2e 0x240c47e84a717be 0x287c1e4823f0d02 0x14842c481ef0076) (w 0xadc2a8839b0a3a 0x170c1c485c68077 0x59c23786d90e36 0xe261be83830652))) (q (q (w 0xe2435389130c1d 0xbfc0ce89848713 0xf2635786550706 0xf343a7805513cd) (w 0xa5c1e486c50f7a 0x8ac2148433051e 0xeac1038051077e 0xe242cf853d0a7e)) (q (w 0x1e5c1e384e50076 0x108c28388a30f6e 0xc040c98551056e 0x178c08e85590a1e) (w 0xd3c178838d0786 0x18a413086090d26 0x14600a80bb02a6 0x47645382391181))))) (q (q (q (q (w 0xa5e44f8239115d 0x4f4101806d0e15 0xf1e07586dd071e 0x1e6c37981b512fd) (w 0x3cc3a981c7078e 0x13741f98a130f76 0x1824349834f0472 0xf1e00a811d056e)) (q (w 0x1c5c1c4804308dd 0x1bfc4c888e50dae 0x23d429a84e5020a 0xebc3f989c50b42) (w 0x16141e388a1041a 0xadc14b85510846 0x18a41308051023a 0x54c1a780bb071a))) (q (q (w 0x1c3a028c62b002a 0x23c44a78a370652 0x111c21181b5097a 0x234c44f88b50f32) (w 0x47600a8841073a 0x1e640da84bd09f5 0x227c45a88d3088e 0x47600a811d1082)) (q (w 0x13a441f80f10f6d 0x2942078c60909ba 0xd4c42087b905b6 0xc3c05d8777068a) (w 0x22d20a9c01500a2 0x3c40a9811d056e 0xe341bc85e30eee 0x2f943148b1b0176)))) (q (q (q (w 0x47600a8051061e 0x18a408e87ed113d 0x64a08ec05117ca 0x54e00a884911a6) (w 0x39409a8ab70e39 0x1004567413585b6 0x20fc3f086b3026a 0x78c1c5837a826b)) (q (w 0x54c2a882b7026a 0x178c55084a101e2 0x18a41e1860906f2 0x54028830f17ca) (w 0x234c1fa40f1823a 0x1bca09ac0151092 0x161c42188d313de 0x116a0a9c1350c12))) (q (q (w 0x20fc3f087b705b6 0x1eea0c9c4dd09d2 0xd141a982db14a2 0x64c2c381531086) (w 0x474078830b026a 0x1441878be50c52 0x2032028c0150176 0x2ee1e184a11542)) (q (w 0x12f44068851126d 0x137405d8c01036a 0x14431580151016 0x13742c383d28177) (w 0x2ec4078b1101e3 0xe1c40640bb80a2 0x204c5098743038e 0x41c3b387ab0c52))))))) (q (q (q (q (q (q (w 0x13741f9842b01e6 0xbd430483791016 0x2ec1a782f100a2 0x203a05dc62b002a) (w 0x2c4402880bb01e2 0x7fc0d980a100a2 0x15ec449802280a3 0x7dc13240a18a92)) (q (w 0x2ee0d485d70bee 0x99430982e10dc1 0x13fc16382bf0b7a 0x2143778737049a) (w 0x11ec3a288fd13f2 0x87c0c180f3136e 0x8c26e87cd0c12 0x21d2078c82f1056))) (q (q (w 0x280c08b872303fa 0x95c1b6821710d6 0x270a05dc7cd0176 0x45e26e8b5501fa) (w 0x12f43d680bb0f19 0x24dc41384b5022e 0x20bc078882910de 0x13740dd86290bca)) (q (w 0x18ac41288231036 0x2b5a05dc0150142 0x3c61d587331382 0x208c40d895f12dd) (w 0x247c02880bb0ed2 0x40c1f986428177 0x1cfc1ea411d802a 0x11ec5bf8aa701e6)))) (q (q (q (w 0x1ccc39b89c10dee 0x20bc437861303ce 0x24b43b7862909ba 0xd3c08e87691046) (w 0x14400a891f0176 0x300c110811a8177 0x46e0c18a05071e 0x186c1bc8007109d)) (q (w 0x2ff408d4007802a 0x2d1c25e87a1067e 0x87c0c1830501e6 0x18a442487f105b6) (w 0x194a08dc61b0bc6 0x22d208ec9370a52 0x47209ac33f17fa 0x8c09a87a1097a))) (q (q (w 0x46c42488c91182 0x8a08dc62909ba 0x13fc57b86130b7a 0x23f44fc86ef0e6e) (w 0xc14079834508f6 0x137416d821f0306 0x1d410c8220823b 0xcfc1c788ef0df2)) (q (w 0x24dc1c58840826b 0x47409a878f097a 0x18a426e861b0bc6 0xcfc5fe88ae826b) (w 0x109408c886a82a7 0x7d40a981170f72 0x261c50c8b1d17fa 0x1e6208bc015067e))))) (q (q (q (q (w 0x22bc2d08937097a 0xf6c292411989ba 0x2ff410c81fb0c0a 0x25b408b811902a7) (w 0x14b208bc0150376 0x86403a807f0cce 0x168449b8841097a 0x46c09a81171086)) (q (w 0x6ec26e81210c36 0x12844b64117802a 0x54c44f4119907a 0x46408b883f12da) (w 0x2843158121000e 0x25b40a98776800f 0x179442041178ed6 0x45c0458979048e))) (q (q (w 0x2b3c09d82188117 0x17944b686cd111e 0x1f7441e8773162a 0x28430d80070116) (w 0xbf2003c0510176 0x8c42aa408b8a56 0x1e245ea86b70116 0x19bc48186fb0666)) (q (w 0x2d8448587ef0cca 0x20e408183110376 0x2354011800705e2 0x5430d862b115a) (w 0x91c51d408b80a2 0x1ff444e808b0f0a 0x22e02880bb0c36 0x45e081816f0029)))) (q (q (q (w 0x86403a807f0309 0x28430d862b022e 0x40c00a83f305e2 0x5408183f30a0a) (w 0x1d403f84f6822f 0x20412380850237 0x28430d87290432 0x3c45a9408189ea)) (q (w 0x1c040fc88af164a 0x1ddc3b7849d010e 0x21c08d40f189ba 0x2040788219010a) (w 0x20627a80a10c36 0x223c10c854108f1 0x20605080810ee6 0x1f843ba8247113d))) (q (q (w 0x204078c62b111a 0xbc4045834f022e 0x14400a80bb000e 0x2064588022800f) (w 0x22e16481150d75 0x2062a485710101 0x212205dc62b0941 0x25b43148b430a96)) (q (w 0xf0c01180bb022f 0x2ec4b6411b8242 0x4841e1811b108a 0x4d6081873c8237) (w 0x2cd432a859f162d 0x20a42f1850f05f6 0xc441a78827026a 0x54040811b0206)))))) (q (q (q (q (q (w 0x44c3e587b88237 0x111c45782c901e6 0x18a426e88b50b0e 0x18243f28841113e) (w 0x1aec006808a826b 0x7942a58829001b 0x20408b84a1026a 0x206c00a86090786)) (q (w 0x1fa445e408b8c56 0x22c446488a3001a 0x1dec42286290c56 0x18241e1808b0046) (w 0x152c3bf408b8236 0x12843ef86290ef2 0x1d2c36541538786 0x60e39f838682df))) (q (q (w 0x2ab45538b7f01e6 0x1ccc39b89c10dee 0x167c0f386130f5a 0x6164138829143a) (w 0xbc4304837909ba 0x152c41285bb069e 0x22c08d815303ca 0x144003891f002a)) (q (w 0x22c41580228117 0x2ea045c62b00a2 0x166c21785f10276 0x128205dc21903f6) (w 0x46e1e18117026a 0x5ba0c9c3110855 0xe4407680e50276 0x22bc2f187df066e)))) (q (q (q (w 0x152c394416f8fca 0x46c0c9815302de 0x227c45884dd0046 0x186c1e180bb1176) (w 0x22c31580150102 0x22ea003c051000e 0x2092028c89d0ade 0x22e003862b0906)) (q (w 0x11c417f8ac107f9 0x1dd208dc7d908e6 0x1c24384830c56 0xb6c3f081e882a7) (w 0x46a0d9c8d30f2e 0x20fc187820d069e 0x16842a6889f0f66 0x1dbc4508629114e))) (q (q (w 0x186c4568485111a 0x120c40589250906 0x1c0a9862b0237 0x54c078808a82a7) (w 0x1c24284870906 0x164c2da8740800f 0x5ac0a886070352 0xdc43fa81990336)) (q (w 0xc32045c5f310d2 0x2da0a9c5d10bb2 0x19f427740b789d6 0x20c20b5c36509e2) (w 0x34c13241e3800e 0x2edc33b824306ce 0xb6c28785eb0a72 0x25441ee865283cb))))) (q (q (q (q (w 0x54c14d81d083d3 0x17dc5db836704ca 0x7a425a86070bae 0x1fd419f81cd08a6) (w 0x15ac2c781e3000e 0x19bc367875883a3 0x2dfc0f486fb08c6 0x1b6c0e887a3097a)) (q (w 0x137442588b70ad6 0xc5454c87c10376 0x7920e8c007002a 0x22dc0f2c8c30aae) (w 0x4cc33288fd11ce 0x1fd40e8889900d2 0x6ec26e884b03c6 0x5418a8a990f82))) (q (q (w 0x2074079863d000e 0x1e0425181bb062a 0x238445484dd06f2 0x25120e8c015000e) (w 0x168444c88d90ad6 0x2b4c2e988c311ce 0x18441cd834511da 0x1b5c47e891312a2)) (q (w 0x1bc437788b701e6 0x6d45bf8937168e 0x78c46987a3097a 0x5400388e109ba) (w 0x7d61e1804483d3 0x1c9419f83570ca5 0x22dc0fd887117fa 0x7a43c081bb11c2)))) (q (q (q (w 0x7d40f18015000e 0x22a40f481d1102a 0x746003884b03c6 0x7a640a8be515f5) (w 0xc2444380e505d5 0xd7c2f586770cfe 0x11ec53580f31186 0x7920fac2db0fea)) (q (w 0x1fd423d8a6b01e6 0x7de31781d083cb 0xd9c13285f701a5 0x143c29c8bb70cee) (w 0x170a10fc55b05b6 0x1c6c110c38504e2 0x1ce439a86af06b6 0x230c2d0854d0c1a))) (q (q (w 0x207407980f7043e 0x22dc3fa8881119a 0x1f040fb88d9056e 0xd7447080151532) (w 0xf0c0228be5102a 0x1e040e881e31096 0x2af45fd4243800e 0xf64291426186ce)) (q (w 0x9841008595176e 0x230c2d0854d05a6 0x143419f87f5043e 0x1334230867d016e) (w 0x9845c38c2e84c3 0x6dc3d18759067e 0xadc16d819d035a 0x1abc38b8220852f)))))))) (q (q (q (q (q (w 0x145c29787071322 0x16844b482b708ea 0x9c419642218a9a 0x2ec42e1838307fe) (w 0x19ac336871b0d5a 0x1534110812d1462 0x139427382b70b42 0x87c0658c2e8443)) (q (w 0x884461850f0ab6 0x2a643e082970486 0xf0c022881517ca 0x543fa8881119a) (w 0x74442588e103c6 0x22dc3c081f711b2 0x81c5e14221800e 0x19b452a80f30d5a))) (q (q (w 0x2f940f482b7103a 0x15744384243902a 0x143c2f5824303f6 0x238416d85871186) (w 0x110c53742439132 0xd44305826d1762 0x1ab41c183850692 0x19ac3368afd0e36)) (q (w 0x7a415b80690aa2 0x2204466881517ca 0x19dc38c88c283d3 0x7a40118bfd0a96) (w 0x233412184e90f82 0xb6c47080150fea 0x23640e881e31096 0x226445b878103ee)))) (q (q (q (w 0x14320f4c0070442 0x8a4202830d031e 0x3bc2918983074e 0x24540be81790402) (w 0x17dc2ff815f04ca 0x143c2f585390352 0x161c3a488c301e6 0x7dc46c82db0fea)) (q (w 0x1f040ce84a511c2 0x7445f284cd0346 0xcfc5fe881500d2 0x540f481ad0f46) (w 0x22640f188b71096 0x57e00387810442 0x214c0d480a3032d 0x117c3a085f502a2))) (q (q (w 0x57c269850d08ae 0x1f043d18759099a 0x6740d181ad036e 0x22dc11084a503d2) (w 0x78c00a87f50f02 0x57e0e880071096 0x30ac54f8bc10e25 0x63e24c81130396)) (q (w 0x143c2ad85eb04bd 0x168435388c311fa 0xadc4c583830b3e 0x22dc022881517ca) (w 0xd4c1e181f711b2 0x63c3e0819f11c2 0x57c46987a303a2 0x5400381e31096))))) (q (q (w 0x78c0c787c109d2 0x744003884b11c2 0x8a41cb41e982be 0x19fc18485df01ca) (w 0x1acc2878771103e 0x230c39b85eb116e 0x1fd40fa858713f2 0x7dc46c82db06f2)) (w 0x212c0af88e1002a 0x1c0f4889903c6 0x3d3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,534980711300385830525860579191521970110468),(3,16980582420),(4,119860593524869),(6,628948804112671386646806339737),(7,138553096519884),(9,119860593524883),(10,16979263552),(14,626470506477618320211644268701),(16,556753465871342746781627295669425434574854),(17,11342266472),(18,1785012996066870552296478654775304),(19,8412530547011919970441),(21,66800826099900788803485832),(24,4706086072897458949499553295024261),(25,8560320698774136848533),(27,59243416400319521383055493),(29,1422327240712489397959299461144972916308250237189323415593),(30,342312608973602825),(31,8276134276314787336632057165553712),(33,7464206540028306724690322772066332),(34,1116993325049913416),(38,12756621798138937432288903503414556761882821950144126141890656),(40,1144051210187161672),(41,74357498236005667501695111),(50,1059751937709976029498249584734),(56,9335137994713458876569),(60,614081131044552415654418989201),(61,9335169526507920236697),(64,16712016041),(68,53332488216601),(69,347130056125328556043049440413294567538830),(73,71335072983972358841933965),(75,1004404982089474194),(78,23112771409780413776506519798341120085701794643998),(80,136904835407944),(86,68010157747890537482051728),(87,1085494517682479270),(88,673463562728653939856134774792),(91,1117016417612955807),(93,76473745614135023711461545),(97,1474649),(99,1932058535269662739),(101,8560320698774204096645),(105,75566387139594359240351927),(112,1033125766064871882756),(113,67103500276667713489936531),(120,76473745384418450386518040),(122,8052809885670516225224695043317785),(124,5152348602382944499075917903282326),(125,11437274089914821238809),(127,84628054247701536751951879),(133,16321605477540953080250372),(139,76473745614127870509654070),(140,75264192569177145252315190),(141,9335174020760826224729),(142,23204081810996960872826591081881362721042407817248),(143,815249949449183366),(145,1062190941012775684812977676309),(147,14832787602),(148,631419546256495266526410383522),(149,9335097462319832735945),(154,344407132170302568384421095149002597867574),(164,33249297426071185527193622),(169,1130507972356915350),(170,5132063710249974631010828966666388),(171,614085362506304514289072021653),(173,4564091872092536202133049573490823),(174,4503234731298638596562915014361230),(175,9372085483718966689812),(178,792301272474860606769139523605),(180,96718234826099056733184032),(181,23295503726827041043123971833016076384402613477432),(182,547232367410423296172934414472),(183,42041886251250384630115145099040792631),(184,7969898762884168753285),(189,67405731857672160349945996),(192,86443915016481287933517846),(193,1557201815365583730013160969119699643010740808719817474064),(194,856080751394134650191928323403353512339856434676262025268831864733751),(195,5132063705111781548637884158238742),(199,74961702756264320693428377),(200,37389060829265809130654960225495433358),(201,29319919509893119910027284),(212,5132068668962635871980456785469597),(217,23112771387996526941367307523507748129518180114480),(225,9187564012436163166344),(230,1139540462795194525),(232,9372085523301385289748),(235,8301958157414907936913),(239,1265545583910117398),(240,421967748591690496642458664394039274651652),(241,16980017172),(242,465548319813844854004682360803807961219145),(243,4685968444013456842783),(244,9372085451833129484308),(245,12148039828),(246,77078245444448234050519202),(248,96718751334932021088870425),(249,160531650748420),(255,1139547607003365464),(258,1026915284316102788),(261,3468384233414621208583),(263,732891939128536606404528775175),(264,11437445232199427612719),(266,344386859110597568385082759062444241526805),(268,9335097462316812542088),(269,9335173996571569881160),(271,5132021627240442051259057946484886),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652230),(284,314467903397406373729024794665),(288,1085478022457639057),(290,8412530542059956535384),(291,76473007604734096521314457),(292,1085497268072390820),(298,3910984495092619116572),(300,15099961385),(304,12706374319377879409773809670598865079469275604769285503057961),(305,1860043276859023382),(306,102266259734690),(308,4219219100147671729567771219075208),(309,2292174757820739162940198594191366),(311,6004316232610902867062874230276100),(316,76171514145718916993065096),(317,58035486812987758201766036),(320,572019281996030025),(322,8744747577974843482260),(324,1612345848116011055),(325,61150491679155904760929236365452058632),(326,112163609419913),(334,564547810707008255516184346672),(337,71937838568131166416920721),(340,262470491963675848447982157863),(344,1248986025796747394734326425294449235749904430),(348,572005534946222111),(350,8892375574860163776647),(352,614083548896214163460795342999),(353,62569327476830355533693064),(354,16644972769),(357,5030582336078359036587660882903185),(359,1116980129031184516),(362,77075699505508196780597405),(363,1080969475564830864),(364,1071984270166769830),(370,139104865755262),(373,9150625492690382504068),(377,8523220015354494574742),(378,11274756136),(384,1551071833202120174579727357842693949795382824920815050782),(385,16118796213296476340115132139710914580),(407,851279847053607069),(410,1135000025098764425),(412,616563356175674532110252384280),(413,1031424932129906845),(416,103366241001619),(426,1720444882952609823),(427,136349911621725),(433,103667455283486031853420552),(434,1148554259388268703),(435,860288145685758111),(436,1148522920622260386),(439,344406965955898924844542764734553668091969),(442,1860047126223708233),(445,172882219972599778625873682478959998476336),(451,2832533601332368070894810387689540121688981601),(453,616563357282479176532825481270),(454,548888),(457,887298196832829572),(458,74356280534697629862477956),(460,76473708581008897484275865),(464,631424381553846272381607469213),(467,112163609419908),(468,609136625549358419378934169671),(472,9335065910730336477337),(475,12027736546106405347334),(478,12455167640589195400705318844305340319521672001878280582201366),(479,113263121064070),(480,126457663250566),(483,189339001182753237657382191636311622791582728300453929),(487,38387564205347879715938312),(488,812120101089506725772176728089),(499,70126110225837436143992964),(500,15053020595190753755202),(502,1182081067942362129716570126092422166918373384),(503,22747295633483000367545991460905379429695290064920),(505,572010483352526870),(507,38387564200836032140484633),(508,572010483352526873),(513,4103816276144165588303890520674081078094725152),(515,71637415024765417651994760),(521,1540279455770402841),(526,9297848146915528572982),(529,38387564205347879715938352),(531,14130714927699797540944),(535,9335097462316812501140),(538,9408884439714383716527),(543,2576123542324171682469133957726216),(544,1416251145350781389452089340112867744635076629),(551,2271892346101135253292025345753104),(553,1117025213370474697),(562,4868352776762445137906007257776264),(563,74357424264358147099312296),(564,14631461010),(583,17281748995341499385625023305551626248),(584,3578974625862586146838),(586,8560329690578685386918),(587,3579423429608251849042983944994642986839253012),(595,1396149973103861779),(596,1878052727834763290),(597,693273020434064477219409018887),(598,819740900598718518),(600,139100301885528),(601,1860096053417009177),(609,9076622342513382047892),(610,1139547060267884750),(619,18777313052093003310069228058712416276),(620,404274229397705819486061703045604991713284),(624,115465402853035462605004832),(633,153825243944825769812522872142641324171270),(641,9335169504518157541545),(643,41376907172438875636908445297187209264),(644,71939277553794800009076881),(648,15436906723),(653,38386973864503724363726880),(662,69218419579299602711494788),(664,31435871735614796516868121),(667,138548934877277),(668,8523220018653901873302),(669,131404995559591),(672,1031423831812808851),(674,72543961464189146072948798),(688,8302034753246343667857),(691,130870057148278909912129541),(692,631424380188683624286507966596),(694,76473708490930307397263432),(697,1062975419631083653),(699,70126147164357731277897860),(700,3579082729848245051414),(704,14622988730485482234528012566452707348),(707,4685981958111276761161),(710,200118431744044),(712,8892375604550803300525),(715,2810177),(718,2548009),(723,13503584176538181550126),(725,1265542285307985942),(729,693275741697817789794676293649),(731,1080995317645164718),(732,1144046262788145326),(735,18777313052093003125579269323480047636),(738,76171182117838041390874820),(742,9187509996730573037737),(750,623994323909329235074046558340),(758,4739062179599395261731688884988080740077273132),(765,8560320698774136848516),(766,1116998272918429737),(792,1139546507558756505),(799,7969808679346279424133),(800,67103463518287554891923598),(802,1787965337157812228),(803,1337603177948045350),(804,1823994134176776196),(805,1842008532686258180),(807,1967626492090138453476072975958048),(808,1544791853705510950),(809,4685909894469522079776),(810,3547447),(811,15827743312790530818077),(812,3350793),(813,3481873),(814,14352044320389790793794),(815,14794766178158820032578),(816,139648580722783),(817,6678505071188846551193),(820,3449113),(822,3514649),(823,3547417),(825,1396149973103861785),(826,3547423),(827,1139514621721690274),(828,131957436235919),(830,9335083938325132976273),(831,76775866208404963610247316),(833,3449129),(834,3481897),(836,3547433),(837,626467786099367263922881372313),(838,14942340130748496445506),(839,1819512527466643500),(840,1842030525603495980),(841,69823887761439),(843,3137847),(847,74357461319985226751139983),(848,3350845),(849,3350847),(850,160950945523586523114496008212),(855,3547457),(856,3187015),(857,1031424932129742981),(858,32039854985043498058162180),(860,30830486416546749686530052),(863,314470925933316339185335017480),(864,3481929),(865,3514697),(868,14610298737421724516418),(872,138548264091780),(873,103366375415956),(874,1033125767164584837124),(875,3416405),(878,1139510222534189209),(879,693273021061321342365401817108),(882,1121531562716373145),(885,14905446626656816316453),(886,1080944183911415920),(891,3514721),(894,572005535550005270),(896,616563055752248283043288350873),(897,9408663735841026490518),(903,4021795574921199894572),(906,1652879341253935148),(909,3481969),(910,1008886589873487968),(915,9408663734191759048854),(917,557135889458790364289495687303),(918,1080943079768596521),(919,9076622340864584360083),(927,725163654659670032),(928,136354073264332),(936,262470492037476332790977044486),(945,8301940149613870915732),(950,815247201408360596),(951,136904701452441),(952,1116993323170717828),(958,1967626492090138453474973195829280),(963,106393736979086900808130590),(964,12987016787981637361696),(968,9150301219222755262596),(980,74356059200793093166407842),(985,1121522214787014809),(990,99136086568917154631327761),(995,2832539047345620301158584383203739315689693310),(997,38386973837475527985979414),(1000,1396151622371303455),(1001,2109625643747564625365331180044317),(1002,3468240117675245936665),(1003,8560329705973257527462),(1004,38387564205356127059689510),(1005,38387453493345594139607071),(1007,136904701575337),(1009,26598766387497142648471569),(1011,71946574860353840919886549875855400968),(1015,3468240117675245903892),(1017,463919144291983367),(1019,7564052382712339865754),(1021,15053020599040051101762),(1023,591805161882311353947127013526),(1025,32040334654432609967423492),(1026,623997043955529874894266736809),(1027,1950092727270432790),(1032,1842008533156159492),(1038,3468240105030392397844),(1040,623994626029937016361509421204),(1046,626470203544961933733667250324),(1052,1491011),(1053,1031423831812767891),(1059,108203546837467972772610086),(1070,4685981958111478087702),(1076,9408965508355497320607),(1077,75262384554053699334561942),(1078,9408663734191356371094),(1081,824258248953725061),(1084,16913072217),(1087,106389641527147772022104089),(1091,103366241173637),(1092,257510268587846184557231783972),(1106,96717644530288698027483153),(1127,76169743042074924440166532),(1129,1139511323186667673),(1138,32039854985041848588976134),(1139,1540287703919870025),(1141,8191178623676855869590),(1142,1107989974220185750),(1145,34155954870290006021505046),(1147,108313439240333),(1148,1013429776953188487),(1149,869294245831483545),(1150,3383639),(1151,1135006622436991110),(1152,31133308239319461718728726),(1153,3383607),(1155,10330428913095199105044),(1156,1720444884228038718),(1157,2582796402137187426324),(1159,188574767759422),(1160,4016352904779426658705620790739079),(1161,3383679),(1162,56826191963905616159858828),(1164,572008835628646422),(1165,69824894394399),(1169,1135007722082852996),(1170,16710893632),(1171,8302007698110253547656),(1172,7969862721992052097160),(1176,17114800192),(1178,29319698045376494552948756),(1182,1032256),(1183,72544035251167639934533705),(1185,1148518522240098454),(1187,2892119),(1188,3579091739248066871328),(1189,2892097),(1192,1531277205794488340),(1193,106389641527147773028409361),(1195,1720444882952658999),(1196,97019543903250137147949064),(1197,135802303979668),(1198,76473265944715673285705885),(1200,67101249760377172994998414),(1202,77077212197062438848536726),(1203,1139548157295566941),(1205,68009493660596985775947921),(1206,136904768684215),(1207,1121515067961434281),(1208,11474167581911739138080),(1209,1121526065091354820),(1210,262470492037476332793191841836),(1212,1121531560635736217),(1213,1148522370866495638),(1216,8560262140434176327816),(1217,136349240836228),(1218,628941247145531512119742283799),(1219,1139511323186667668),(1220,594283460661206683532781674650),(1221,314470018906806646048475709472),(1224,3383655),(1225,1148518522441482390),(1228,3579091737048506433558),(1229,1108016912255041711),(1230,9408960974516347199641),(1232,9408979012556504359090),(1233,65289410566464070132859025),(1234,53198639728292136364343429),(1235,7969898751338826875025),(1236,67102393467516392284758158),(1237,1134976378954039320),(1239,972864940955279495),(1241,2109531549725297279084583350173704),(1242,2109531549120834369277268762853408),(1244,628941247145531512119742349454),(1245,711652310518341665),(1247,314467903397406372079757353001),(1248,3449175),(1251,96718751334929821528752159),(1253,3449161),(1254,2109610787560546446077945300156424),(1255,1724912745901908006),(1256,4685896367175817945126),(1259,76171182140357687318487176),(1261,3246942243035348779030),(1262,29319919509901367253925910),(1264,1148518522441425049),(1265,100617461989524),(1266,1540300898059354182),(1268,170980367073302),(1270,9335097462319832735908),(1272,123314603042287727034376258),(1276,3514711),(1277,29319698045376496163610646),(1281,855784545857036423),(1284,3468384233414621184022),(1285,89766579425510451889864712),(1286,18777313052093003310069228058712522760),(1287,9408961004756541432034),(1288,106389641527148872540094481),(1289,279803768798005835247582117905),(1292,103366375415972),(1293,85772108734599),(1294,1121527164602982497),(1295,111225344855152482161532969),(1296,12080840793),(1297,99136086609449551411879961),(1299,160950945523586523114898718742),(1301,67797767473017683897890857455637250080),(1302,122608969900183),(1304,1785012995462407642489164067422228),(1307,2292179711696774792755625400336416),(1310,140204646015088),(1311,16711139440),(1312,1080949679992283157),(1313,103366375415941),(1314,99517749108884),(1318,9335097462319832473764),(1319,3800425626741392982023),(1320,9187334333253817720985),(1321,3246942239736813895702),(1322,18777130473263230519975806581998821396),(1323,17281748935912820717348933904443293704),(1324,732894658104826098746225115161),(1325,864791195288018969),(1326,1121531562515169481),(1327,819740904289386517),(1328,71335072848857773487980692),(1329,812122821762932697843678650385),(1330,1720444884228038750),(1331,1121500773102297223),(1332,1116996073963298989),(1333,1540287703718494281),(1334,1540287703315718166),(1335,314468810017930061361778638892),(1336,1724939137402593318),(1338,1144019871287582878),(1339,1121523316177813670),(1341,1121531562515243209),(1342,12986944725439260139551),(1344,1107994922022486151),(1345,1144046262788087982),(1346,14905446628856175190060),(1348,136904701649097),(1351,972869339471618183),(1352,7969808689242353901701),(1353,138555177115849),(1354,138555177115720),(1356,38386641692486213363245076),(1357,138555177181417),(1358,139654889455711),(1359,972865490711134341),(1360,136904701681880),(1362,9408965504507206557855),(1363,106389641527148872540364817),(1364,138550680207383),(1365,8523251546600475107475),(1367,9076843046387410083975),(1368,124807187701924),(1370,124806717800596),(1372,31133086810830535479574550),(1373,1080963976731164695),(1375,1139542110049312935),(1377,1031423832416747653),(1378,1860038329056550937),(1379,1116992225336787077),(1380,125355601207437),(1381,1107986125795221654),(1382,279807698175895012607900786705),(1383,76775866167871466177216660),(1384,1121500773102297238),(1385,1040435979809628310),(1386,1139547610358268000),(1387,188025011970118),(1388,2435217931103872655364),(1389,9408965512753543889007),(1392,9076667379610442522774),(1393,463919143889330183),(1394,1121496924677128255),(1396,9335178530961348853917),(1397,103366375415845),(1398,84628054252205136379322373),(1399,106115557138460),(1402,2150158270771006118223683948429316),(1403,210015244607582),(1406,17281748935912820717339926705188536328),(1407,210019539738718),(1408,14905446628855839596585),(1410,9408947493957323702462),(1411,1589840493758914615),(1412,84628054292745779295756296),(1413,1139547059999326365),(1415,1860020734723022870),(1417,227057674731582),(1420,89464347826477860678443013),(1421,1080989261941514281),(1423,1967626490880917445407372778569736),(1424,1080983771162443888),(1425,846779546430898324),(1426,70126110225834137407783044),(1427,15237582597774652137494),(1428,609136625549358428175966994566),(1430,59847953106113079178043527),(1431,67102393575606632236368007),(1433,26599061508388421892227079),(1436,981886983952621719),(1438,1720444882952626235),(1442,74356907723996135383269511),(1443,3579091739248066560022),(1449,14093884491596093440062),(1451,1031423832416821381),(1453,9076843046387611410567),(1454,2292184663456931934276724996833312),(1456,693275741697858329887904022548),(1457,1049447026616762533),(1459,9076870068535266394183),(1460,8449514117048363720852),(1471,1585336894332870685),(1473,3579082729845963333654),(1476,9408884439714182586569),(1478,68010268698602297288630432),(1481,544758906216522944908151144581),(1483,77077212143019243320033422),(1484,96716463925153882192478225),(1485,96717644530285399425548319),(1488,31434764849904481139367944),(1489,815249400700018821),(1491,111225344864159682557190192),(1495,188574767890526),(1496,111225344864159681416273961),(1497,1860043827621445670),(1498,136905774579814),(1499,9335097462319832539309),(1500,68009493665100585403318407),(1511,188022796787734),(1514,14610298741271156064322),(1516,1040457421158785193),(1519,1540279455971729415),(1521,7969808679346682142867),(1522,15100870713),(1523,126457663250583),(1527,96717644530288698027540505),(1528,725166961448943632),(1531,8301940149613401129108),(1534,1031427681043259561),(1540,76776124422288495693996053),(1546,69218419633349396719222920),(1549,1842008533156143110),(1552,9297983256004196859958),(1555,31435539694223120019259400),(1558,12282257556),(1559,1116993323573371012),(1561,136349912072213),(1562,347129557624292554592411806440089823068306),(1563,1144000077460652053),(1564,42207978814357867395904583626981883925),(1566,9187491959239097901188),(1568,1008892088639291413),(1574,38387564200847579227340822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc1008367165d 0xba444380e51306 0x72c475867705ce 0x134c27487c10226) (w 0xb6c0e8815f03d2 0x23840f187f51096 0xd3c48c415f800e 0x543c088e10206)) (q (w 0x1a920e8c00702be 0xb1445441e98622 0x1e04470810307e6 0x7d6003815f002a) (w 0xb441dd82270929 0x156c0658bb71306 0x15340a441f78a1e 0x7dc461820d0b42))) (q (q (w 0x11843d1834100f2 0x1f8c0f48759035a 0xd3c1bc8815056e 0xfcc4548a990f82) (w 0x23640c388b70622 0x78c470801503ea 0x57c00387810206 0x1e0408181870a06)) (q (w 0x1c470815f03c6 0x2ee43c8817680f3 0x3ac266833f1726 0x6420a4c1cb0932) (w 0xb442b0825d0522 0x2fc01580b904ee 0x3940768983013e 0x126404189a308c2)))) (q (q (q (w 0x19f43a0402b8396 0x230c45280af0eb2 0x1ce4103820d0d5e 0xcfc0e6895713a2) (w 0x91c40a85fd069e 0xbc403c87f503c6 0x22dc2c7837902be 0x5400388e109ba)) (q (w 0x1e8c5838b7e830f 0x238400a84dd030e 0x22a20c3c15f000e 0x1c0c381918c5e) (w 0x541bc863d030f 0x2e3400441f5800e 0xb3c0c58151012a 0xcfc0a4817d02ee))) (q (q (w 0x72c24c80eb099a 0x132422c84168013 0x2b400985930746 0xee41dd80991306) (w 0x156c16c8bb70062 0x81c461859f0a1e 0x244c17c89090c1e 0x6c41c186a71206)) (q (w 0x17f41a7802b0eb2 0x236415b837905e2 0x12643fa8247102a 0xb0400487a30396) (w 0x1f040fa84990396 0x1e445b81871236 0x238400a815f03c6 0x2c2c00e4031800e))))) (q (q (q (q (w 0x143c16c8bb70ffe 0xeac46187a30aae 0x11dc5358b7f0e7e 0x270437b8815114a) (w 0x1cdc10380710d5e 0x274445b87390e66 0xfcc3e080f312ae 0x78c1bc87f50d26)) (q (w 0x22640af834f05e2 0x13740e880150062 0x7600388e11152 0x74187807b1029) (w 0x74400a815f03c6 0x1c47088a909ba 0x741bc863c803b 0xa3200ec007002a))) (q (q (w 0x1c65ec821913da 0xb1203cc50f03f6 0x1c46c801d000e 0x8fc18c86ea812b) (w 0x23941e284a90c92 0x260a04cc46b073e 0x5f40a6808d165a 0x1d643d180eb02ee)) (q (w 0x11bc3de84b502ce 0x11dc19283ab0132 0x27044e5838306fa 0x82435786890dae) (w 0x1ce43988733040e 0x27440e580f3020a 0x74448c820b12ae 0xd3c0f18881119a)))) (q (q (q (w 0x57c34987c1003a 0x154400a82b70846 0x23840188899012a 0x59c0214099800e) (w 0x10e237838306fa 0x240c36b871b0d4e 0xf320a4c6950d32 0x59e2a883cb09e6)) (q (w 0x1abc36b871f0085 0x59c36286bd0d86 0x414084847511ca 0x52a021c2b70aa2) (w 0x31c33881630632 0x23941c1837d0cbe 0x240c0a486a7073a 0x10c17d8b330d36))) (q (q (w 0xadc211809909ca 0xd3c44088cd0aa2 0x254349801d09ea 0xc444c815f002a) (w 0x1c2021c00711c2 0x15242a588c30a1e 0x10c40a802303f6 0x78c4668095116e)) (q (w 0x10e00380311132 0x152c45b868b1185 0x8c2a4807b11b2 0x10c1888be50f02) (w 0x57c0188899003a 0x78c00a8007119a 0xc630e88d8803b 0x21a2021c01d000e)))))) (q (q (q (q (q (w 0x1e8c0d4816b0536 0x17cc3fa84b5097a 0x1baa038c61f1152 0x2bb411b82890c92) (w 0x1bbc33786891322 0x153403884fd0df6 0xc5c45b821f1186 0x233424b8bef070a)) (q (w 0x81c15b87f51102 0x1e040dd82db10da 0x187c45481e313c2 0x10c003801d1096) (w 0x144c3034071802a 0x11c26883df186a 0xfc4216808b0016 0x16dc33c822d07d6))) (q (q (w 0x2afc29d88b7043e 0x1c426988690536 0x1e0425180f70202 0x27841b8861f10da) (w 0x20542dd85f30fea 0x78c16d80f30086 0x74003884b0bd2 0x144409389a080e3)) (q (w 0x80413f82290c0e 0x2e8c07282e71306 0x1c0c4bd827b0cee 0x1e0446989931596) (w 0x17a403887c101fa 0x1c3fa884b05b6 0x17cc0f1801506f2 0x22a2038c0f3003a)))) (q (q (q (w 0xdcc0ae40958c3e 0x16543a082d50156 0x2594071841502a2 0x5ac0be81770c0e) (w 0x1e8c075833f037e 0x17cc3fa84b5097a 0xb740ac83228133 0x19dc13280c786d6)) (q (w 0x4ac1b28741154a 0x230c2878b89176e 0x17cc3fa85490a9a 0xbdc01e823c81c7) (w 0x1a2436b838308de 0x13f437d86f10d5e 0xfec3d181b51292 0x41415b836502d6))) (q (q (w 0x38c00a80f30132 0x1f040818781116e 0x78c00e8043020e 0x31c3a0403d800e) (w 0x2edc095867704ca 0x156c2878aa51712 0x782063c5f30fea 0x8dc1a383290036)) (q (w 0xe0c1c28211047a 0x1bec35786550d12 0x49e10681b509fa 0x8dc1a3826d04a9) (w 0x1a241c183850422 0x13f437d86af0caa 0x5b44b04149841a 0x6fc58580a508aa))))) (q (q (q (q (w 0xa4c5cb414b8106 0x181c165859505a2 0x5240de87590296 0x1e8c075833f037e) (w 0xf406388c3024e 0x233445b809901c6 0x17cc0f183791102 0x3cc40a82b70b76)) (q (w 0x1e0408387c1020a 0x226403880950206 0x540218007003a 0x11bc010803e807b) (w 0x195434486d70e2e 0x14cc38386ff1322 0x38c06388c3041a 0x136c26a88b70132))) (q (q (w 0x25401e84d308ea 0x40c08487c10f02 0x22040798071020e 0xadc44c801d03c6) (w 0x10c00a8007102a 0xd64128832a8043 0x12dc4f886a30d42 0xc5c27e84ff097a)) (q (w 0x163407185c2807b 0x1c341ac8251116e 0xfa432e859f0d46 0x134c26d84d510d2) (w 0x2fbc3c48317007a 0x28c438d86ad0df6 0x4b4335866d0cde 0x187c3c088a90376)))) (q (q (q (w 0x2204466817f13c2 0x742f9860903c6 0x212c0218015056e 0x24d43c0403d800e) (w 0x2e0a038c015000e 0x1c446987a3097a 0xf43e0884b03c6 0x1c44c88150042)) (q (w 0xf6003801d012a 0xbb42c983a105a9 0x3ac1018607050a 0x1e8c167833f037e) (w 0x1fd425a84bd0132 0x31c46140718be6 0x1e8c504816b041a 0x22dc0388b47036a))) (q (q (w 0x1e04021801d03c6 0x26600380150326 0x1abc04c8b9b0f81 0xadc003847b0dce) (w 0x8da04cc0150086 0x2a94461820d0a9a 0xca413687a305aa 0x1bec3c4897504ce)) (q (w 0x19bc1a3834b0d0a 0x2d840f48a310cd6 0x1fd444088cd0376 0x6f43c44127856e) (w 0x6c32c86b500d6 0x11bc11e8237007e 0x1b5c342871b0dee 0x293c34a86990d36))))))) (q (q (q (q (q (q (w 0x31c461820d05fa 0x1e0445b80e300e2 0x136c26a87c1024e 0x233404c84d309be) (w 0x226400e85f303c6 0x540038815056e 0x25401e80210086 0x1e0200dc007003a)) (q (w 0x1fd408180218732 0x78c022884b1132 0x64c010403d800e 0x11442588990fea) (w 0x6c00381e3002a 0x242c29585aa80d7 0x1e0446181bb16c2 0x1f0445b8247018e))) (q (q (w 0x1fd403584d309be 0x8c022884b1132 0x78c00e88cd002a 0x25400d803d000e) (w 0x29a200dc007003a 0x1fd456587030cee 0x78c003803d8bd2 0x169a035c0f3003a)) (q (w 0xd1c1a583ad0e2a 0x11dc5d38a1f04e2 0x1c6c1c2838311ce 0x1bbc37a86af11fa) (w 0xadc2a884ff0df6 0xd944b04099888e 0x24540a680910166 0x4fc03680771306)))) (q (q (q (w 0x1e8c3ac833f01d6 0x2ce0ce81b5037a 0x1c7c37a84030709 0x1b1436186c10d5e) (w 0x136c26a88e502ce 0x127c059809908ea 0x220446684f5088e 0x15441e185f30c12)) (q (w 0x4140798015056e 0x1e0408387c10212 0x212c04a80e38206 0x740f1800700d6) (w 0xa2a035c01b0086 0x1a1438d82a90e1e 0x2bf4335839d04da 0x295426d84d5091e))) (q (q (w 0x16fc034812d09ae 0xadc2a881bb0606 0x1acc45b4105888e 0x4143c0803d0ee2) (w 0x78c00a8881119a 0x1ac00d8043003a 0x7404a80071096 0x1f0201ec007102a)) (q (w 0x134c26d84d5024e 0x4162238303126a 0x287c27c833f12cd 0x6d438d86ef0f46) (w 0x11ec04c86e311fa 0x111c00a8551119a 0xd1c1a58690824f 0xe0c4a8803f04e2))))) (q (q (q (q (w 0x1abc36b871b070a 0x28dc37d86f10dea 0x98c461403f8a02 0xb542e48aa50e2e) (w 0x6fc30382850b12 0x17cc3fa833f01d6 0x111c25a83570293 0xbb410188b68297)) (q (w 0x2e421686190baa 0x2c2c0b980a50312 0x3ac0a48077011a 0x1e8c3ac82cf067e) (w 0x6740da81bd0166 0x13543e0814b007e 0x49c26984df09b6 0x111c24f81050f02))) (q (q (w 0x18240f188cd09ea 0x15441e1801d0be6 0x10c00a82b70036 0xf4003881500d6) (w 0xfe58786a6807b 0x74003803d0129 0x4a41988b22807b 0x7ec2878a4d0066)) (q (w 0x15242a588b71186 0x6c1e1803d0046 0x1c3fa88cd0086 0x29a200dc01d03c6) (w 0x20542fe8703067a 0x541bc80070fea 0xf600d801d03c6 0x1e043b880ed158d)))) (q (q (q (w 0xf42fe831505b6 0x541bc8007102a 0x8201ec01b03c6 0x2264022884b0622) (w 0xf400d81e30fea 0x230a00dc007002a 0x15242a588b700f2 0x6c01880218786)) (q (w 0x78c00e803d0046 0x64200dc007119a 0x7600d80070906 0xe0c353891312ad) (w 0x1e8c3ac834f0362 0x63c004802b1096 0x121444c84870f02 0xde424188a917ca))) (q (q (w 0x78c00d847301e6 0x7446c82b711c2 0xbaa018c007102a 0x2b3c18480e501da) (w 0x262c2d088c30bd6 0xb6c46987a3033e 0x1f041a981071096 0x7446c82b70062)) (q (w 0x1fd4079847303c6 0x2f9440a84870f02 0x238400d84831152 0x1a5c4ab4031800e) (w 0x63c425834f05f6 0x120c45484870f02 0x238400d84851132 0x2d9c23f403d800e)))))) (q (q (q (q (q (w 0x23f42f5850f0ab6 0x167c2d086a71186 0x1e8c0cf898b0706 0x10e470835311a6) (w 0x23c28a825d12b9 0xf7c1f280cf012e 0x15840bb817d027e 0x1334075808308c2)) (q (w 0x67c0d387a30eb2 0xe0c1d58325033a 0x243c353847f06fa 0xd4c021884b164e) (w 0x12043fa803d0f82 0x120c45484870f02 0x238400d84851132 0xfc1c1403d800e))) (q (q (w 0x2f9401587590362 0x205446c82b706f2 0x1f040c7884b069e 0x2982015c7a309d2) (w 0xac16783a50406 0x134c30184c502ae 0x13a43e080090396 0x121c3c084831152)) (q (w 0x1c00d84851132 0x2c4537402b864a 0xbfc50f82090466 0x240c32d871b0b12) (w 0x17d435386ab0c0e 0x11440d887410706 0x14343ac843b08b2 0xca4193802b0ac2)))) (q (q (q (w 0x120444088cd064a 0x205446c82b717ca 0x243d181cb09a6 0x1f040c7884b069e) (w 0x1e04242889909d2 0x6c24188a9090e 0xfc1be402b800e 0x63c425834f0056)) (q (w 0x78c01e84e90f82 0x7446c82b7116e 0x226424387810062 0x22a45f28815090a) (w 0x1c470801b0906 0x743198862803b 0x1c00d84831152 0x6c24188a90c3e))) (q (q (w 0xe640f1401d800e 0x226424387810fea 0x74003801b090a 0x1e2c18a8440800f) (w 0x36c3d087930f3a 0x3544c380151812 0x137425e8b468037 0x261c00d87850ebe)) (q (w 0x6ec3af401b81aa 0x310400d801d836a 0x2b3c314898701e6 0x6e06a8c2d0bca) (w 0xf0c10d8015000e 0x200410a88488057 0x296c41c884f108a 0x9ba018c01506f2))))) (q (q (q (q (w 0x19ec37d8a370d12 0x1e2422284bb007b 0x14c41da88030c92 0xbf42ce8236807f) (w 0xfbc2a68b188087 0x1ce41c380e10d12 0x262c309819d036a 0x1dfc15b83790672)) (q (w 0x314079834f09ba 0x246c3b083f30212 0x1ddc3b5830f0f0a 0xdf413681f2808b) (w 0x19ec34286a7046e 0xbfc32486991206 0x2284106854d0fe6 0x121c241877480d7))) (q (q (w 0x12dc3778a2a80f3 0x25623d8b4711fa 0x1b9c60d866f01fd 0x256081847b012a) (w 0xfa420989470f11 0x35c06e8c1b0d72 0x2ca42598664812f 0x143c04b803901fe)) (q (w 0x135426d88c7176a 0x20e440c88d5012a 0x8342a6803e812f 0x14404a84d5012e) (w 0x235446e82b71176 0xc408183f31032 0x296c0dd80d70c52 0xf0c00a837901ba)))) (q (q (q (w 0x18a4022403f9072 0x1e400a803f0ece 0x18c0db8024807f 0x143c065804c804b) (w 0x943a7806b0ade 0xadc3db84d3113e 0x18a4453891b1232 0x296c06b834f0206)) (q (w 0x202c456883f01ba 0x20e401f87751882 0x1c1e1821b0056 0xae03c801506f2) (w 0x6e03c801b0029 0x19bc23686fb10fd 0x1a42238131091e 0x206444e88dd0aa2))) (q (q (w 0x18a4018810307e6 0x541bc8a5b0376 0x154428387768063 0x1de4314877f056e) (w 0x1e143b58239069e 0x5401887730ece 0x1b12018c01b00f2 0xfb422183d1100e)) (q (w 0x227c2ac850f0076 0xfdc1e784e51142 0x18a445389190aa2 0x296c034834f0206) (w 0x228c40588ad107e 0x20e40188775111a 0xde401581ff0036 0x6e0038079002a)))))))) (q (q (q (q (q (q (q (w 0x6ca015c6611331 0x22b456a88a7056e 0xf7c21d802b1016 0x67423483f10782) (w 0x2d8c30081470bbe 0x2d14079810f0226 0x19fc52282e9004e 0x540ff82db13c6)) (q (w 0x18b44b6800701aa 0x1dbc28885e50c52 0x9e00d849d0f66 0x1ecc0138483113d) (w 0x113432b40278036 0x8f43ae87a70d0e 0x154041819d037e 0x41c0a181410f8a))) (q (q (w 0x7bc021402b81e6 0x26d201dc6dd0063 0x10bc4ad81ef064a 0x6d445d80510be2) (w 0x1534015803b0f4e 0x231c18782b7041a 0x35440c88dd109e 0x18a400a849d0786)) (q (w 0x12b45a3402b8ede 0x51c079819d039e 0x2b343a380830286 0x210c424854d0b42) (w 0x262a01fc4dd1002 0x674396843f0a52 0x5044df80550106 0x246c07983ef0286)))) (q (q (q (w 0x1274090830f07e6 0x502021c34f09ba 0x3cc3d58743038e 0x204c1f9891b1426) (w 0xfc1a7804305ea 0x127406a802b09ba 0xae00a86290ede 0x50402a819d087d)) (q (w 0x15bc1f1403f8286 0xeac44f807d074a 0x44408689db0e3a 0x246c3db803f01e6) (w 0xd3c10682b70a9a 0x22b441f88a1114e 0x18a43b7802b1016 0x1c06a801503fe))) (q (q (w 0x46c013801b093a 0x1acc45d40278036 0x7ac46983791872 0x111c3d0402b81aa) (w 0x2dfc3c38a7d0f2a 0xac23d88fd0dde 0x3cc46986610c52 0x541bc867f0226)) (q (w 0x227a015c0d50bca 0x454015871d0d66 0x7fc1bc867f021e 0x9c00380d5002a) (w 0x2232015c01b0bca 0x283201fc483090a 0x231c03083af041a 0x4840b087c70daa))))) (q (q (q (q (w 0x1f14084830f06f2 0x17b2021c84f020e 0x135423a86f50b16 0x140451b8bd509b6) (w 0x6d425e86450132 0x22ec02187a701be 0x4841c680c50212 0x111c427830f11aa)) (q (w 0x5440c82b70aa2 0x27ec3e387c48087 0xde401d820d118e 0xee4278015061e) (w 0x2e9c1a587110b4d 0x1c6c1c18a6d0002 0x1bd4357868911fa 0x140426d86fb0dde))) (q (q (w 0x3640da84bd0132 0x22ec01d87a701be 0x111c2a882b70086 0x213c187862911ba) (w 0xe3440c889d11aa 0x601f80150242 0x2fc4054806d1221 0x2c843768abb0eae)) (q (w 0x133c4e684470892 0xeac30381cd096a 0x814613827304fe 0x5c1cf80610bb2) (w 0xd0436a82e91592 0x3540b0833f0dba 0x2c6c08480f30242 0x22d415b829c8077)))) (q (q (q (w 0x13741a789190076 0x21044478015061e 0xee4068629007e 0x27437b8b7f0f1d) (w 0xdec5d387db0e3e 0x21241c58551056e 0xfc00a84dd107a 0x8342a687d88087)) (q (w 0x1d340e383871122 0xde43da88971426 0x1e1a022c30f069e 0x1bdc4528b7f0306) (w 0x184c39c87370d5e 0xf1c1808a1d0b3e 0x246448d80f3008a 0xde4021834f061e))) (q (q (w 0x10e01f801509ba 0x284c1c381c70e85 0xd3c3d580f3101e 0x200434983f30b0e) (w 0x10c40482f51026 0x426e86290076 0x601f801506f2 0x222201dc1650705)) (q (w 0xc040f788a1041a 0x1544187834f0dba 0x10e00a88a7056e 0xa7c0e3898508f9) (w 0x1d3c1d58a830542 0x81c0338a770a7e 0x10bc0f78237047e 0x15442f1850f0ab2)))))) (q (q (q (q (q (w 0x8344234045914e 0x1a0c02288a1075e 0x1a9c35488fd1322 0x227c02187970076) (w 0x154415b891b0f6e 0xd3c1878629114e 0x223440588ad107e 0x540ff802b0002)) (q (w 0x35400d8027007e 0x2cf412a4001800e 0x2fbc1bf82a7055e 0x8d200dc3150376) (w 0xc3432482071602 0xc5407981250202 0x12d42958652804f 0x17445808607046a))) (q (q (w 0x49408080270c92 0x113a013c3150376 0x18342d984ff0b4a 0x12dc25d866f0dde) (w 0x11ec5a386e711fa 0x5418a81bb09ba 0x2c0411f402b8906 0x49408080270c92)) (q (w 0xf0c10f88c30056 0x1a1c06b80dd0fea 0xd4c3e08349068a 0x6c1a7884b05b6) (w 0x36c09186ad0e6e 0x23642c7883109ba 0x1c00a8315042a 0x9e24188cd1102)))) (q (q (q (w 0x13f4408843d0ff5 0x19bc377813109fe 0x1a40f286e711fa 0x80c61780271132) (w 0xd4c42587c1116e 0xbbc0f7801b069e 0x1ab439b833f11b2 0xc540918831042a)) (q (w 0x30cc06e81bb01b6 0x233400380d50f02 0x5426e88151102 0x2c041c040278906) (w 0x42c324835306aa 0x2d1c35789130082 0xc9437d86ef0ca6 0x3645bf81b5097a))) (q (q (w 0xb6c3d182e901be 0x1c06a82f111a6 0x5426e8881119a 0x22da015c1210906) (w 0xa941b1403f8002 0xedc2e7820713ca 0x1ac420c87ff015e 0x154c09587090e82)) (q (w 0x16ec2fe85270a1e 0x114c2b583c30b1e 0x14a44e786128083 0x104461820d137e) (w 0xd3c48c810901e6 0x246c3e081bf09ba 0x541bc85fd1096 0x1062c781cd0906))))) (q (q (q (q (w 0x1d04057820713a1 0xd3c26e850f0256 0x7342b58483002a 0x191c11d40438b1e) (w 0x10402188c3041a 0xcfc36a801f0032 0x424090800702c2 0x212c26e834f1232)) (q (w 0x541bc802b0bfa 0x2c0401d401f8906 0x1bec32786af064e 0x2dfc0da84bd0c92) (w 0x10626e848301be 0xe9c267840f02f9 0x230c2ab850f0a3a 0x163c00f88990472))) (q (q (w 0x1e8c0df833f01aa 0x1b5400b891b0f82 0x233444080c50082 0x246400381090242) (w 0x17f426e884b069e 0x120c00a83790056 0x9c418803f0c7a 0x2384241801506f2)) (q (w 0x600088151152 0x9e45b801f8c36 0xc342a38a2d03d9 0x10d411285b10ab6) (w 0x17a428780d304ca 0xa84045402b86d2 0x5ac16a8c2f0c32 0x187446c833f0be6)))) (q (q (q (w 0xfe3fa83690bd2 0x12dc25d820f15e9 0x3f404484d911e6 0x153406b80dd0906) (w 0x1a41d78a0c8083 0xfc4368899040e 0x230c02087c1185e 0x17cc00382db0056)) (q (w 0x6ec3fa8881119a 0x187446c833f062a 0xe82015c483002a 0xfa42da83fb1616) (w 0x9941b98c1b0c32 0x260c16e87c10072 0x134c26f84db09aa 0x2544ad834105d2))) (q (q (w 0x80c46c802b1096 0x7bc013861d0402 0x30cc0dd833f05de 0x17cc00380d50f02) (w 0x424184b1002a 0x20543fa8881119a 0x165c1c1402b803e 0x6ac1a6810708f6)) (q (w 0x2a1401d403f89be 0x1df437d83290d5e 0x19143248bd509fa 0x29142b44041836a) (w 0x10e3fa82db0d66 0x4fa022c16b018d 0xe9c16b818900ee 0x148c14381730c32))))))) (q (q (q (q (q (q (w 0x180c10080930b5e 0x52416a8b0b099e 0x38c09384d3154a 0x226424f8551088e) (w 0x1fd42f981bf008a 0x212c30e88d9056e 0x35401580430bfa 0xde400f8815000e)) (q (w 0x120c258833f002a 0x143c00085e70c12 0x120c01f4045804e 0x2b642b386fa807f) (w 0x1a02026cb4709fa 0x2b6423a8b191766 0xa541684051841a 0x20c05c80bf011e))) (q (q (w 0x2d7421d844d0eb2 0x230c2a6859f0cf2 0x25c2030c8d9102a 0x175430c82fd068a) (w 0x1ac01882ec80d7 0x354026805100c2 0x58444083790906 0xadc01f87c1037e)) (q (w 0x2054461854d041a 0x294161403191b2 0xda026c155011e 0x66416783a50406) (w 0x13416a83730146 0xc40de87590106 0xcfc3fa85f302d6 0x17f401f87c1037e)))) (q (q (q (w 0x12c4021884b06f2 0x205415b800701aa 0xc6241801511b2 0x120c1d780e314a5) (w 0x1c40184037841a 0x11446180371132 0xde42fe803f0f82 0x35401580431096)) (q (w 0x187446c82b7000e 0x42588815004e 0xc600f8483002a 0x31c2ad812b06c9) (w 0xd1401d40378a1e 0x1bec2cf86af0c32 0x2642808b5d09a6 0xdc44c8551088e))) (q (q (w 0x17cc30480070bce 0xadc01f87c1119a 0x12f42418015036a 0x1e24222803c806f) (w 0xadc24180410c92 0x12f40da80d901be 0x230c106854d15c6 0x17f401887a3006e)) (q (w 0x187446c80431096 0x220440a802b004e 0x12c41bc801f119a 0x1c06a8483002a) (w 0x16bc507401f8002 0x22a2013c50f0ab2 0x6000801f0c36 0x14c200fc8e502cd))))) (q (q (q (q (w 0x2ae2015c20d075e 0x18ac0004031841a 0x1bf201ec8b7006f 0xdc418404181fa) (w 0x11626985868087 0xbcc33b88c311d6 0xb6c0898a4505d2 0x11d400f404d8fea)) (q (w 0x2f7c17d861109ca 0x240c47e89131396 0xd3c01d86a70d52 0x2ba200fc04d1096) (w 0x9840a9809b0b26 0x1fd461783670446 0x1d02026c1c5067e 0x1d6433e82cb0e56))) (q (q (w 0x212c1a78103004a 0x260c13288f9009a 0x5f40a8814d029e 0xadc3fa81c502ee) (w 0x2f3a026c33f099a 0x13a41a983830b2e 0x230a028c0fd0346 0xd9c29c8199008a)) (q (w 0x1163fa82db185e 0x114425834f0ce5 0x8fc05386811206 0x1a42a8898304ca) (w 0x5dc44c814d029e 0x1443e081c5009a 0xbbc0f782010406 0x1e0461984cd067e)))) (q (q (q (w 0x1fd45f2800701aa 0xadc30f88e1007a 0x236440a863310c6 0x10c01b80010c5e) (w 0x2c645898680808b 0x1362a8891915b2 0x1a62028c5950125 0x162417d8a1f0e36)) (q (w 0x2b643ac85230896 0x5c101808d005e 0x5e2a881611102 0x239400c8a0b1631) (w 0x660628ad908ea 0x298a017c6310a8d 0x2fc37187590d82 0xbc1d5804908fa))) (q (q (w 0x23642a881d30a16 0x102404d402f8c5e 0xbc09f850d016a 0x56c14f82910032) (w 0x260c01c80a7044e 0x1441328017059e 0x5f401e87f50a1e 0x5dc0a7814d02a2)) (q (w 0x133406a833f03a6 0x139426985510846 0x1f040048899009a 0x234c425834f1236) (w 0xadc0218161008a 0x18bc46c863310c6 0x2f944668881102a 0x430f88e1000e)))))) (q (q (q (q (q (w 0x640184017806e 0x139400b88c30fe6 0x22642a88423009a 0x246c1a787c10012) (w 0x1c0b088d31096 0x238444088cd17ca 0x18cc43182b70c3e 0x431788d9102a)) (q (w 0x5e0228043006e 0x10e416c80ab0455 0x4c22887ff0772 0x25ac5dc8983015a) (w 0x32c09582cf016e 0x63c0e5850f0ab6 0x4c48488c28027 0xd3c01d86a71226))) (q (q (w 0x2f9406a818f1096 0x4e40a8863056e 0x22642a88423003d 0x2f9406a81cb0026) (w 0x238401e8881119a 0x18cc43182b70c3e 0x431788d9102a 0x1e8c06c80450086)) (q (w 0x660038037002e 0x230c00fc5eb0cfd 0x212c2d086b30ee2 0xd4c48d819f1316) (w 0x1e8c00c87c109d2 0x1c06a8045002e 0x187c470803d17ca 0x20543198863056e)))) (q (q (q (w 0xdc000862f11b2 0x4c3d140178086 0x146459140098012 0x4fc1f283df1672) (w 0x11842b08083095e 0xe0c1d581a70eb2 0x2c9c48786a708fe 0xcfc4258177020e)) (q (w 0x13a426688d303a6 0x7a009c7c106a6 0x1f44065884b0ee2 0x240c461850f0ab6) (w 0xec4c586a70b42 0xd4c00987a3033e 0x226400487c109d2 0x120424384850f02))) (q (q (w 0x218c15b8043002e 0x18bc31988e111b2 0xdc40a803d0c3e 0x1c06a800117ca) (w 0x2fbc56286a68003 0x137409180648013 0x186c3148835105e 0x209c3b480071056)) (q (w 0x4e510862b104a 0x206c26e834f1899 0x20944148835105e 0x18a42f2814301e6) (w 0x25e4043876f0c36 0x4c00380d5093a 0x227200bc0150002 0x109c57b40198c36))))) (q (q (q (q (w 0x228c46484dd088e 0x7e011857d0afe 0x152c414800d104d 0x186c4118629105e) (w 0x20bc2a58184801b 0x3440d834f0c52 0x208c30d883509ba 0x5c412882b0046)) (q (w 0x541bc80010026 0x213a006c0c30c56 0x2902009c7851812 0x354424877f130e) (w 0x4740428752802f 0x26ec1268aa716a6 0xdb414886ef0e6e 0xc1447e89f9068a))) (q (q (w 0x3cc10b84dd08f6 0x261c33f86771882 0x7ac2f286d305b6 0x541bc800701aa) (w 0xbe000800d0c36 0xcfc17781fb1081 0x18a400b802f14be 0x1c06a81190026)) (q (w 0x400680a10c36 0xbbc0fd88ba802f 0x1c06a8c37067e 0xbe000800d0c36) (w 0xc644f83f90eed 0x8641d280750725 0xc401bcb691076 0x1c06a81eb005e)))) (q (q (q (w 0x400680150142 0xfe400c402f802e 0x5c0178773111a 0x152408b4017802a) (w 0x18a40038013003e 0x5c1e184a10c36 0x22ea009c001001a 0x186c00a80bb0062)) (q (w 0x400680170786 0x24fc45140138026 0x15242b882451176 0x186c3ef86290026) (w 0x3400b83c30942 0x2f9c59240138002 0x50c38081f907ce 0x1dbc043824712de))) (q (q (w 0x223a00bc1eb093a 0x405080170176 0x4c006800701aa 0x4c09a8014802f) (w 0x5c1e180bb1176 0x66000800d0c36 0x5c1e180bb02de 0x1514000800d0026)) (q (w 0x22ec3148019069e 0x5400b83c30176 0x227c000800d0c36 0xf0c000800d0176) (w 0x18ac0008081002e 0x120c24280f08027 0x40068013090e 0x212a009c831001b))))))))) (q (q (q (q (q (q (q (w 0x1e0461983f9130e 0x5e006800701aa 0x1c06a8037116d 0x401185490fea) (w 0x4c0068899119a 0x5403d80168033 0x3441888a90002 0x5c30e88e0802f)) (q (w 0x840094017801a 0x8c00c801711b2 0x5e00688cd0002 0x18bc3e081c51059) (w 0x212c18888e10572 0x13344c387810c3e 0x400380d50762 0x4c00b8015001a))) (q (q (w 0x30cc03d8000802b 0x340098007002a 0x2364010856c802f 0x4c00a8c33002e) (w 0x233400080070046 0xef2009c00d0fea 0xba419282e509d2 0x13c15d834d023e)) (q (w 0x1dc459288d91096 0xdbc2a481f90c5e 0x1f044188023048e 0x72c079875910c6) (w 0x2fdc0ce81d903b6 0x22a444c80870ec6 0x121c24184850f02 0x23343fa80130902)))) (q (q (q (w 0x1c06a8001001a 0x174c2ed83068003 0x361488264800f 0x4e19383290d1d) (w 0x2e200ac1010955 0x19945844017813e 0x12340154019958a 0x862748018803f)) (q (w 0x140200fc54f003d 0xacc542402b897e 0xaa017c38506fe 0xd2c0b4402b888a) (w 0xac346802f0026 0xae0838b268027 0x236a017c5a106e9 0x14c2018c8ab0c6a))) (q (q (w 0x30201bc213076a 0x113a01cc463059a 0x275a01dc2ab055a 0x6dc1c240298052) (w 0x374324403d8576 0xa6c2dc404381ae 0x2ff2022c5430a7a 0x158c59440498f52)) (q (w 0x14600086d0809b 0x132030c56f0b89 0x446f404d8bc6 0x1ae22e83e080cb) (w 0x294a038c06f002d 0x2ca203bc20d075e 0x2a24462405380a6 0x1ee0d38b9880f3))))) (q (q (q (q (w 0x4fa040c0011065 0x8343ec408381d2 0x271a045c54d069e 0x1034014408d8346) (w 0xa60fe851f0a42 0x1912049ca710c1d 0x186202cc05f00b2 0x252c01e405f9312)) (q (w 0xf6245831112a6 0x25627183530c25 0x60204bc1b91421 0xd3c45240998cea) (w 0xc6c13a800c8137 0x147c1418a18801b 0x17ec2ad850f0402 0x1b4a04ec50f0402))) (q (q (w 0x344569409f8636 0x1b4a04fc0cd013e 0x177c18e83211556 0xb6c28785eb013e) (w 0x89404e8264813f 0x1604f8011000a 0x17ac00282db0e5d 0x147c14182ec813b)) (q (w 0x266c13240a18402 0x1429f809d0142 0x143c2f58011013e 0xcc561400585b6) (w 0x1f5a008c2030196 0x143c2f582291502 0x400286d105b6 0x1616d850f0022)))) (q (q (q (w 0x19fa008c4e91315 0xce16d8a450e4e 0x27607380ef00a1 0x23604681a312b1) (w 0x4002855911bd 0x27e0da8b5c800b 0xeec1d1840712e5 0x143c2ac85e3155e)) (q (w 0x28e0a781968143 0x2b3a052c5e515c1 0xc4c36f40a783d6 0x8618880208153) (w 0x26a017c54b005d 0x7ac019409b861e 0x9615a80248067 0x48a01dc2530075))) (q (q (w 0xc542c040ab8906 0x261888008815b 0x4a01dc03b0561 0x7ec2bb4013836a) (w 0x2d1a057c50f17b2 0x7b2058c1bb0206 0x2ce12d825d0b6e 0x2d602e80dd025d)) (q (w 0x236a008c3530021 0x2a8431a88c50116 0x2ee05287c2816f 0x2fe468854b0045) (w 0x205c45c85cd1065 0x2fe05f889a8183 0x143c01480af1065 0x2fc46285651172)))))) (q (q (q (q (q (w 0xc406088170b76 0x123400c40bf89ea 0x2dc45c401980d2 0x189447184d3017e) (w 0xa941be40b78936 0x5ec0c68325017a 0x117c04881d70996 0x6b4007875b0f4a)) (q (w 0x13b406a819d036e 0x1f0c054813109d6 0x2b1400c86a70cca 0x1e0c0818069091a) (w 0x1894471834f016e 0x6605f825909a6 0x129c5ef80b50c95 0x240c47e866907d2))) (q (q (w 0x246435386a909ca 0x154415b83cf06fa 0x13d444288d10062 0xd3c08183fb04b2) (w 0x2a605f8069091a 0x96422f80250eb5 0x10444b988b8804b 0x2fc00f88c50816)) (q (w 0x2de31288e2816b 0x4c2054c7830152 0x1234034810303be 0x5c5ad88b8817b) (w 0x17bc048817d013a 0x6b4286875b0f4a 0x1f0c05e819d036e 0x9641a78021004a)))) (q (q (q (w 0x123403481030032 0x2fc00f88c50bc6 0x2a41928783016a 0x2a844624017816e) (w 0x13d401888b90d7e 0xf0c43c82b500ce 0x14200cc0bf0936 0x246c3e189af17c6)) (q (w 0x189447181d90c7e 0x643ad40218936 0x238c43c80210033 0xf0c00b80218c4a) (w 0x861e18020802f 0xe9c5d080030751 0x143c2ac85c50736 0x18d446d85511172))) (q (q (w 0xbc41188081002e 0x23142f180690786 0x20ca00bc0bf003e 0x5e00b87830042) (w 0x1cc03680191135 0x50454f80e50da2 0x1894471849b028a 0x6604084f5124a)) (q (w 0x5c04580791135 0xc088841d153a 0xc449280bf0016 0x2e31288e309ea) (w 0x23140868a9d0115 0x2fc0b88a890da2 0x13d401889250936 0x2e005862511c6))))) (q (q (q (q (w 0x2c00bc0171135 0x2a42005c4f5124a 0x20424d8c3d05b6 0x84005884c8043) (w 0xac353400b8102 0x238c1a9807b0043 0x96427a89250c4a 0x1acc45c4025817e)) (q (w 0x1d6c012884d187a 0x2c0e581d90f86 0x1f4041400b8102 0x1f0c2d08010804b) (w 0x8a4493819d118a 0x3b43688047151e 0xb6c019830901ca 0x18e424d82590bca))) (q (q (w 0xc415b862511c6 0x2c05f84f5124a 0x843e140118102 0x9640ce81cb0706) (w 0xd3c05f8031056e 0x13d44928011109a 0x2c00c862511c6 0x16842a680928017)) (q (w 0x2fc03c834f041a 0x5c27a8031016e 0x286a008c4f5124a 0x8b426183670676) (w 0x23b456583090f86 0x1e0c3fc80f301fa 0x1f0a00bc00505b6 0x81c584875b0546)))) (q (q (q (w 0x21944cd82a5056a 0x2bbc197823f0476 0x278c17487a503de 0x1a0409780d501b6) (w 0x5c53688fd0cca 0x22e400288c50a9e 0x8c43fc808105b6 0x4442685e504b2)) (q (w 0x1e0c05f889b00d2 0x296200cc4810016 0xc24103802f0d02 0xc945754021856e) (w 0x36c056808115fa 0x124c03487a5035a 0x35401988328057 0xb6c419402f8bca))) (q (q (w 0x1b6008884d008f 0x238c55080211189 0x226c2f280bf04b2 0x213400c88b9124a) (w 0x2c3c184f50022 0x2da00cc62500da 0xadc0348259011a 0x124c05f84f5124a)) (q (w 0x3cc00587831136 0x2d5c01540218032 0x1f0c491883305b6 0x154415b80190042) (w 0x2c3c180bf04b2 0x213445c89251136 0x13d401884f50022 0x3cc07e80ba8017))))))) (q (q (q (q (q (q (w 0x860a686d08033 0x21342f28a7b1171 0x1d6a005c00b0022 0x26743e1401180c6) (w 0x12241408a7d11c6 0xae00588ab088e 0xd141a98a510f85 0x22e402488328063)) (q (w 0x1f0a024c5e50ff2 0x1cdc27040699286 0x13fc20d8ad713f2 0x1084306406d89ba) (w 0x1bbc47e891315ae 0xe2036c4dd00da 0x124435863b011e 0x205c3ad88df0382))) (q (q (w 0x16402e805b1136 0x1b43fd86c91022 0x12dc25e84bb0f4a 0x1543fc888511a2) (w 0x3dc0798907109a 0x121c09680fd0f86 0x20201cc4f511c6 0xe4032851b15ca)) (q (w 0x3cc483884d09ba 0xe64718487025a 0x652005c00b11bd 0x860df80250042) (w 0x104c012c6e50f05 0x178400588ab0906 0x185c010405991be 0x3cc0818783093a)))) (q (q (q (w 0x543c487508043 0x136c24181bb16c2 0x84012830f09aa 0x19bc37780130f4a) (w 0x16437388fd0d5e 0x2214468804d0756 0x236c28785e10906 0x28742d484d509b6)) (q (w 0xc3c00588ab11be 0x4e426881710ca 0x127423286171351 0xd1432040218b52) (w 0x6ec2488a270f4a 0x12c01087830206 0x14c2a1839b040e 0x2841dd8061001e))) (q (q (w 0xc3c15b8013155e 0x9c2f0881710ca 0x28742d488db0a1e 0x213400588ab11be) (w 0x5443ea87a48027 0x6640cd8783033a 0x14c2a1804b0042 0x2abc05083bb001e)) (q (w 0x2c4558a1d0bc2 0x213428788df004e 0x277425b826a8043 0x2c40dd87ef002a) (w 0x9418784830206 0xeac02c86e70cde 0x22144688021009a 0x16a446d850f0bc2))))) (q (q (q (q (w 0x2c45588df143a 0x205c432830f0026 0x237c50e8617109a 0x20ca009c00b1156) (w 0x189c0098021800a 0x287430a889b11be 0x4e46f800b1156 0x9646f862710c9)) (q (w 0xc5401f80211099 0x236c3c18025056e 0x22ac46f8a1d0b52 0x1f0c37280278016) (w 0x236c2a8889b0026 0x2c4558a1d0b52 0x237c2f08549102e 0x27a407d404b9172))) (q (q (w 0x136081848309be 0x153446d862311bd 0x12e40b804b118a 0x10ec2318011163d) (w 0x248c0f887c28023 0xba456186ad064a 0x207406a80ab005e 0xc5441982db002e)) (q (w 0x1e0c31b88650376 0x236c45c889b0f66 0x205c468854d0a9e 0x22ac02588e309ba) (w 0x14e46f85e50016 0x2314010c0211171 0x292029c84d00a6 0x53c3fb40599246)))) (q (q (q (w 0x2dfc39f87a5065e 0x1abc37b83a70136 0x92439c8737006a 0x1274309826512e6) (w 0x167c2d685910b96 0x1fe450e850f1542 0x120c48d834f09ba 0x1e0c17883f31552)) (q (w 0x237c00588ab07f2 0x1d6c39f89a6806b 0x1abc37b809b16fe 0x184c24e87390e6e) (w 0x26fc2a785291136 0x1e0c0798035118a 0xfe41a783f31236 0x13742a488df0906))) (q (q (w 0x219202dc00b1156 0x22e4419805b0c6e 0x238c40b88df11b6 0x11ea02dc0530096) (w 0x12743c18103175e 0x28742cf84dd1542 0x22ac471848311be 0x22e446280618016)) (q (w 0x16c2a8854d1136 0x12e40b804b00a6 0xa7c1df804f1371 0x13e54184310d3e) (w 0x2ca41f580030bb9 0x22e2001c50f008a 0x238c31b8865006a 0x157c41988170c46)))))) (q (q (q (q (q (w 0x219201ac8c511be 0x22ac51f863707f2 0x1162dd88df0016 0x1bbc02b864b1455) (w 0x12dc3f380dd01ae 0x243f786e711fa 0xc3c2418bcf0162 0x260dd8103056e)) (q (w 0x14e16a82010cc5 0x14c3d284bd013d 0x18ec01f85b10f86 0x1fe41bc830f056e) (w 0x167c02588170906 0x226c22388b9143a 0x237c41988c50ede 0xd446d800b1156))) (q (q (w 0x1f0c0e4804e807f 0x24f449881e70006 0x120c3b7803f10ca 0x156401a85e305e2) (w 0x22e450e859f0a1e 0x2c45588c511be 0x9c00987c28007 0x156440b83c300c2)) (q (w 0xc46f88c51172 0x4c2508aa08027 0x2c46288b90006 0x19bc483400391be) (w 0x2d7439084bb15ea 0x14c41d980371762 0x2344442800909aa 0xadc0dd8a5700ba)))) (q (q (q (w 0xc10681030626 0x2c45584830096 0x17e456d4013902e 0x10ec22a800f0026) (w 0x18c4c083e50eb6 0x17841a28a5700aa 0x244718a2709a6 0x219415b83f90376)) (q (w 0x40c46f888511a2 0x14c41d5801f1136 0x83400588ab0906 0x205c189804b0006) (w 0x2174471402791b6 0x22ac24180270c4e 0x40c00188df0016 0x40c42e402791b6))) (q (q (w 0xde1d1806a806b 0xfe2fc815100bd 0x2e4051808f04c9 0x3c28484370b6a) (w 0x12443d281c1007e 0x3e3fc83e10736 0x4c2e2859f1609 0xdc007843b07ae)) (q (w 0xd1402a80630eb6 0x289c52b84d30f86 0xadc0dd8009009a 0x238c2f0862710ca) (w 0x234446d8027006a 0xeac0818527110a 0x2c45584830a62 0x15bc189804b041a))))) (q (q (q (w 0x205c00f889b11be 0x2645c80450006 0x72449488cf0281 0x1e940da851a801f) (w 0x2c455848301d6 0x67415a89b28027 0x50c0a0875b00aa 0x14dc009401f9346)) (q (w 0xd3c00f802781d6 0x238c0078865061e 0x17c42e985e10196 0x2c455849d0ade) (w 0x205c001820d0096 0x20cc46f80090f06 0xbc455480f31172 0xebc32888e6801f))) (q (w 0x2c455800f1136 0x205c001820d0096 0x24f453288da801f 0x1cdc46f88650c6e) (w 0xc007847b13f2 0x7e00588ab0906 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,253),(1,138549740224567),(2,127008962437301),(3,124807321936022),(4,138549739839513),(5,2064609),(6,105016045478050),(7,1134999471382781975),(8,2810221961946728694912320985846328831827451924),(9,5111615400661352556496588083044414),(10,84628054252205136379322375),(11,623996137187171002251264327703),(12,76171513983565690705223703),(13,520004628351153861078962603206410842112025),(14,702645111263600673),(15,1134999471382855735),(16,16913326263),(17,11342266472),(18,17114824768),(19,5111615400661352556498237484703806),(20,76171182117838041390588037),(21,58491143598305873116811094657073750081),(23,9298280515022227685397),(24,623997042184412725047814791231),(25,9076662876011016405140),(28,5679703638728330248175989771370505),(29,152464114477142015958780081212701322723377),(30,279803768724115273412065304593),(32,572005535550005273),(33,1823994134646661126),(35,16912933043),(36,1135044008248533161),(37,16912810089),(40,9798992004),(44,76171513983565690706321540),(52,9408974485315229237278),(56,62871558931741709610090631),(59,31133086810827236944715798),(64,180),(68,53332488216601),(74,14093884489946423107615),(75,106389641527148872540037137),(76,130871938887318910103969814),(78,99516339626118),(83,9372053975570247237780),(85,129661980104098594337005589),(87,70126220964844823924514948),(89,5172633491494854327308035040927906),(122,8052809885670516225224695043317785),(124,5152348602382944499075917903282326),(225,9187564012436163166344),(279,1035927981531652230),(288,1085478022457639057),(308,4219219100147671729567771219075208),(316,76171514145718916993065096),(320,572019281996030025),(350,8892375574860163776647),(407,851279847053607069),(410,1135000025098764425),(426,1720444882952609823),(435,860288145685758111),(458,74356280534697629862477956),(505,572010483352526870),(508,572010483352526873),(526,9297848146915528572982),(563,74357424264358147099312296),(653,38386973864503724363726880),(662,69218419579299602711494788),(672,1031423831812808851),(697,1062975419631083653),(700,3579082729848245051414),(823,3547417),(855,3547457),(864,3481929),(868,14610298737421724516418),(872,138548264091780),(873,103366375415956),(897,9408663735841026490518),(950,815247201408360596),(997,38386973837475527985979414),(1001,2109625643747564625365331180044317),(1007,136904701575337),(1009,26598766387497142648471569),(1026,623997043955529874894266736809),(1038,3468240105030392397844),(1040,623994626029937016361509421204),(1081,824258248953725061),(1139,1540287703919870025),(1142,1107989974220185750),(1145,34155954870290006021505046),(1147,108313439240333),(1149,869294245831483545),(1150,3383639),(1151,1135006622436991110),(1152,31133308239319461718728726),(1161,3383679),(1169,1135007722082852996),(1182,1032256),(1185,1148518522240098454),(1206,136904768684215),(1212,1121531560635736217),(1234,53198639728292136364343429),(1237,1134976378954039320),(1259,76171182140357687318487176),(1265,100617461989524),(1276,3514711),(1281,855784545857036423),(1286,18777313052093003310069228058712522760),(1292,103366375415972),(1293,85772108734599),(1297,99136086609449551411879961),(1310,140204646015088),(1311,16711139440),(1313,103366375415941),(1320,9187334333253817720985),(1323,17281748935912820717348933904443293704),(1326,1121531562515169481),(1331,1121500773102297223),(1334,1540287703315718166),(1338,1144019871287582878),(1353,138555177115849),(1354,138555177115720),(1357,138555177181417),(1368,124807187701924),(1370,124806717800596),(1381,1107986125795221654),(1384,1121500773102297238),(1399,106115557138460),(1407,210019539738718),(1408,14905446628855839596585),(1443,3579091739248066560022),(1473,3579082729845963333654),(1511,188022796787734),(1546,69218419633349396719222920),(1552,9297983256004196859958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x226c2f0849d14b9 0x7c1f9890111c6 0x22ac24188b9001e 0x1e0c00188170016) (w 0x17c2007c8df0012 0x243c1849d1526 0x3c26e88e30bc2 0x7e46f800b1156)) (q (w 0x1e9201ac0f300ed 0xd409e80eb0fa6 0x154033875b038e 0xebc0258447141a) (w 0x1f0c187801f1136 0x243c1800f09be 0x205c4198003041a 0x28f400588ab0906))) (q (q (w 0x3c26e88e311be 0x137449e800b1156 0xe00588ab001e 0x1bbc0ea80970eb5) (w 0x11ec25e88fd0f4a 0x20416d8019168e 0x213446f8483033a 0x238c26e88650006)) (q (w 0x2c45588db004a 0x299c03782688013 0x2bbc44d86d3013a 0x12f421d84470f4a) (w 0x237c3fc8b4709fe 0x11ec47e86ef11b6 0x3e00588ab0906 0x2bbc3e18a4300b1)))) (q (q (q (w 0x1d6c00781af034a 0x11ec47e86ef012e 0x120c04082db0032 0x22ac46d84dd11be) (w 0x213443280090016 0x2601288e30006 0x2bfa007c36114a1 0x3cc3778ad11226)) (q (w 0x1f0c0d08b8309fa 0x23ec3d284bd001e 0x237c241808105b6 0x2c45588e309ba) (w 0x213401280090f06 0x237c31b88650006 0x2a6c46f400990ca 0x1b9c0d58098801f))) (q (q (w 0xb423d87c302ea 0x44c087841d026e 0x3ac01989e301e6 0x120c25a84bd0f4a) (w 0xde42f2800b1156 0x237c001884d0012 0x44c2bc87c28033 0x64009803301e6)) (q (w 0x3c2f884a10062 0x241bc85e50906 0xc426808105b6 0x237c2dd8a3f09ba) (w 0x4ca007c00b1156 0x3cc337802f0072 0x120c27e8b470df6 0xde4001884d11be))))) (q (q (q (q (w 0x1e0c0dd8817062a 0x4e00588ab0012 0x1d6c13e81c100e1 0x1f8c00886d11432) (w 0x39c1a28367065e 0x2b2c01780f901de 0x3cc00b803315a2 0xc541bc84830ff2)) (q (w 0x243c181bb102e 0x127400984bd0f4a 0x179404085750be2 0x13740078003109a) (w 0x237c31185bb147e 0x2c02008c00b1156 0x541c283490086 0x1cdc33783250036))) (q (q (w 0x2ac37382e90d5a 0x4440e8bcf01aa 0xc540dd8013097a 0x15d42f8849d0f06) (w 0x188c51f84dd001e 0x2214468808105b6 0x205c00588ab0906 0x237c001884d0bca)) (q (w 0x1e0a007c5bb0012 0x1b043778a230056 0x205c46f86e311fa 0x3c46d8003109a) (w 0xebc00588ab0012 0x3cc26f80688023 0x120c0088a6d11ce 0xc426800b1156)))) (q (q (q (w 0x1d6c0e089a48023 0x290c02a80630686 0xa3c14c820714ae 0x3cc491825704ba) (w 0xc540dd8467060a 0x1f0c4d583711286 0x238c1bc85e5102e 0x4e426808105b6)) (q (w 0x2a5200ac31501e9 0x20416d88e30022 0x5e001884d11be 0x213446280051171) (w 0x5c002c0810006 0xc010884c802f 0x23141408a948033 0x22ac46d88df0032))) (q (q (w 0x5e005800f002e 0x2c1bc86090c75 0x4200dc009001e 0x213400d88e3008e) (w 0x52002c0050006 0x12ec37386c90cde 0x22423d88f3096e 0x231400984df01fa)) (q (w 0x12743c181bb0032 0x120c44288d10be2 0xc42685e50096 0xadc00588ab11be) (w 0x2440b800f11b6 0x1444d801b002e 0xb8c01486d08007 0xdc44a18a03000e)))))) (q (q (q (q (q (w 0x1607980fd0f86 0x237a004cc151171 0xa4057400f8c6e 0x152c46288b90a1e) (w 0x4646d85491136 0x4e3fc80870011 0x25c3ad80850011 0x40c5e788fd0dde)) (q (w 0x236c00880130f06 0x238c42684dd001e 0x120c3fc86270092 0x237c040800b1156) (w 0x2646880030046 0x443ef88051171 0x237c04088d10046 0xfac4eb400f8006))) (q (q (w 0x248c26985730166 0x1400387c3168e 0x286c25e822f0112 0xd0c3c187a5003a) (w 0x25e4197800d04ea 0x17842eb8ab51562 0x120c3fc863b04f2 0x2c455800910ca)) (q (w 0x93c125828f0022 0x20400788b903f6 0xc011854911be 0x1c0c426400591a2) (w 0x12f41928283007a 0x3243d2852505ce 0x1e0c3ad83db05be 0x17c4028852d013a)))) (q (q (q (w 0x1fc03a8087010a 0x7ec31d80050bc2 0x1fe446d80111172 0x219446880230a92) (w 0x20400588ab0012 0x22e2002c8df0006 0xfe43c183350a82 0x188c471800910ca)) (q (w 0x237c0018081000a 0xca003c00b1156 0x1f0a006c1390276 0x120c05389230082) (w 0x1e0c002862311c6 0x128403f88ab10ca 0x20400485e5001a 0x1c426896d0016))) (q (q (w 0x237c46880230a92 0xd1428d400f8006 0x3243d288ed097a 0x1d4368800f01ce) (w 0x1e0c25081bb00fe 0x21342f2896d001a 0x8c2a48483000e 0x1374004886511a2)) (q (w 0x204002862311c6 0x2c45588df0006 0x1374241851a800f 0x12f447f87a4801b) (w 0xc241a2821d001a 0x238c00588ab11da 0x179400180050c46 0x3646f808105b6))))) (q (q (q (q (w 0xc7c47b81dd02f1 0xddc1f08241065e 0x299c10e82bd14ea 0x1b4449183950876) (w 0x1e9437780ef09fe 0x2f3c25a84bd11fa 0x3407980c9168e 0x238c26e84830ff2)) (q (w 0x179400380050c46 0x21940dd808105b6 0x48425088ab0012 0x8c2a4896d0016) (w 0x3600188df11a2 0xd541c0841f0075 0x1cdc3e58353012a 0x1f0c25b84bb0d5e))) (q (q (w 0x248c5a386e713f2 0x21cc0798325179e 0xf0c00680a70da6 0x221409081bb0942) (w 0x16ec00488650906 0x1431188e309ba 0x2042f2800b1156 0x2344011854912da)) (q (w 0x3082006c00311be 0x9c17880a710e6 0xb6c00687830062 0x137400488650bca) (w 0x204002862311c6 0x2c45588df0006 0xd3c26e8026801b 0x3442683f90f06)))) (q (w 0x204002862311c6 0x219400588ab11be 0x7ec45c400b8012 0x208445c400d8386) (w 0x1c005800d0eda 0xc0408009000a 0x111be 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  intro h42 h43 h58 h59 h62 h92 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,(R u37 Z1911 37),(R u128 Z3188 128)⟩,⟨⟨Z184,(R Z4097 u60 60),Z184,Z184⟩,(R u85 Z1110 85),Z2223,Z3508⟩,⟨(R u43 Z521 43),(R (R Z1367 u25 25) u59 59),(R Z2461 u64 64),Z3787⟩,⟨Z747,(R Z1630 u64 64),(R u101 (R u85 Z2736 85) 101),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4037 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u37 Z1970 37),(R u128 Z3294 128)⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,(R u85 Z1171 85),(R (R Z2271 u106 106) u107 107),Z3604⟩,⟨Z565,(R u85 Z1488 85),(R Z2591 u122 122),Z3832⟩,⟨Z781,(R Z1735 u50 50),Z2811,Z3957⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4057 u50 50),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,Z2019,Z3318⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,Z1215,(R u42 Z2347 42),Z3656⟩,⟨(R Z614 u92 92),Z1546,Z2643,Z3899⟩,⟨Z805,(R Z1817 u107 107),(R Z2880 u64 64),(R Z3978 u60 60)⟩⟩,⟨⟨⟨Z157,Z4075,Z157,Z157⟩,(R u85 Z1069 85),Z2055,Z3412⟩,⟨⟨(R Z480 u26 26),(R Z4166 u60 60),(R Z480 u26 26),(R Z480 u26 26)⟩,(R u121 Z1274 121),Z2390,Z3719⟩,⟨Z671,Z1585,Z2679,Z3919⟩,⟨Z830,Z1867,(R u121 Z3026 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u101 Z1935 101),Z3211⟩,⟨⟨Z258,Z4101,Z258,Z258⟩,(R u21 Z1140 21),(R u43 Z2228 43),Z3515⟩,⟨(R u43 Z532 43),(R Z1391 u92 92),(R u128 Z2477 128),Z3793⟩,⟨Z762,(R u128 Z1642 128),Z2753,Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4043 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1985 101),(R u128 Z3301 128)⟩,⟨⟨Z344,(R Z4138 u60 60),Z344,Z344⟩,Z1189,(R (R Z2299 u41 41) u61 61),Z3616⟩,⟨Z573,Z1514,Z2600,Z3868⟩,⟨Z786,(R Z1763 u106 106),Z2837,Z3961⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),Z2029,Z3325⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2369,Z3665⟩,⟨Z618,Z1557,Z2647,Z3903⟩,⟨Z809,Z1831,(R Z2885 u64 64),Z3982⟩⟩,⟨⟨⟨Z161,Z4079,Z161,Z161⟩,(R u21 Z1077 21),(R (R Z2112 u106 106) u107 107),Z3434⟩,⟨Z496,(R (R Z1337 u92 92) u122 122),(R u43 Z2401 43),Z3735⟩,⟨Z697,Z1592,Z2684,(R Z3923 u26 26)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3038 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u101 Z1939 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,(R u85 Z1157 85),(R u42 Z2236 42),Z3525⟩,⟨Z543,Z1400,Z2537,Z3820⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),Z2792,Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4047 u26 26) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u101 Z1996 101),(R u128 Z3305 128)⟩,⟨⟨Z379,(R Z4142 u50 50),Z379,Z379⟩,Z1196,(R u101 Z2320 101),Z3620⟩,⟨Z590,Z1533,(R (R Z2616 u49 49) u59 59),Z3882⟩,⟨Z791,(R u43 Z1774 43),Z2850,Z3966⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z2042,Z3335⟩,⟨⟨(R u65 Z447 65),(R Z4158 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1230,(R Z2377 u106 106),Z3680⟩,⟨Z648,Z1562,Z2666,(R Z3910 u50 50)⟩,⟨Z815,Z1844,(R u121 Z2935 121),Z3986⟩⟩,⟨⟨⟨Z175,(R Z4087 u50 50),Z175,Z175⟩,(R u21 Z1085 21),(R u43 Z2175 43),Z3446⟩,⟨(R Z507 u106 106),Z1341,Z2428,Z3759⟩,⟨Z715,Z1598,Z2688,Z3927⟩,⟨(R Z906 u50 50),(R u101 Z1895 101),(R (R Z3102 u92 92) u122 122),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4033,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,Z1958,Z3263⟩,⟨⟨(R Z294 u69 69),(R Z4111 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),Z2267,Z3577⟩,⟨Z555,(R u21 Z1455 21),Z2583,Z3828⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z2802,(R Z3953 u50 50)⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1012,Z2009,(R u128 Z3309 128)⟩,⟨⟨Z401,(R (R Z4146 u50 50) u62 62),Z401,Z401⟩,Z1201,(R u42 Z2336 42),Z3651⟩,⟨Z600,Z1539,Z2636,Z3886⟩,⟨Z795,Z1797,Z2856,(R Z3973 u50 50)⟩⟩,⟨⟨⟨Z150,(R Z4071 u50 50),Z150,Z150⟩,(R u85 Z1061 85),Z2048,Z3359⟩,⟨⟨(R u42 Z466 42),(R Z4162 u60 60),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1234,Z2386,Z3712⟩,⟨Z660,Z1579,Z2675,(R Z3915 u60 60)⟩,⟨Z821,Z1858,(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨Z180,Z4092,Z180,Z180⟩,(R u85 Z1106 85),(R u43 (R Z2192 u41 41) 43),Z3491⟩,⟨Z517,(R (R Z1363 u25 25) u59 59),(R Z2456 u64 64),Z3763⟩,⟨Z721,Z1606,Z2692,Z3933⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),(R Z4014 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,(R u37 Z1913 37),(R u128 Z3198 128)⟩,⟨⟨Z185,(R Z4098 u60 60),Z185,Z185⟩,(R u85 Z1111 85),(R u43 (R u42 Z2224 42) 43),Z3510⟩,⟨(R u43 Z522 43),(R Z1388 u92 92),Z2462,Z3789⟩,⟨Z754,(R Z1631 u64 64),(R u101 (R u85 Z2742 85) 101),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4038 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u37 Z1971 37),(R u128 Z3295 128)⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,Z1180,(R (R Z2272 u106 106) u107 107),Z3612⟩,⟨Z566,Z1496,(R Z2592 u122 122),Z3854⟩,⟨Z783,Z1750,Z2814,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z2023,Z3319⟩,⟨⟨Z406,(R Z4151 u60 60),Z406,Z406⟩,Z1216,(R Z2353 u62 62),Z3658⟩,⟨(R Z615 u92 92),Z1550,Z2644,Z3900⟩,⟨Z806,Z1818,(R Z2881 u64 64),(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z158,(R Z4076 u60 60),Z158,Z158⟩,(R u85 Z1073 85),Z2056,Z3424⟩,⟨⟨Z486,(R Z4167 u62 62),Z486,Z486⟩,(R u121 Z1277 121),Z2392,Z3721⟩,⟨Z674,Z1587,Z2681,Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),Z1868,(R u121 Z3027 121),(R Z4001 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,(R u101 Z1936 101),Z3231⟩,⟨⟨Z262,Z4102,Z262,Z262⟩,(R u21 Z1142 21),(R u43 Z2230 43),Z3521⟩,⟨Z533,(R Z1392 u92 92),(R u128 Z2478 128),Z3795⟩,⟨Z763,(R Z1653 u92 92),Z2769,Z3943⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z983,(R u101 Z1986 101),(R u128 Z3302 128)⟩,⟨⟨Z346,(R Z4139 u62 62),Z346,Z346⟩,Z1190,(R u101 Z2307 101),Z3617⟩,⟨Z587,(R (R Z1525 u26 26) u62 62),Z2604,Z3875⟩,⟨Z787,Z1765,Z2838,Z3963⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),Z2030,Z3327⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2370,Z3666⟩,⟨(R Z642 u5 5),Z1558,Z2653,Z3905⟩,⟨Z810,Z1839,(R u128 Z2887 128),(R Z3983 u26 26)⟩⟩,⟨⟨⟨Z163,Z4080,Z163,Z163⟩,(R u21 Z1080 21),(R u58 (R u42 Z2134 42) 58),Z3436⟩,⟨Z497,(R (R Z1338 u92 92) u122 122),Z2412,Z3742⟩,⟨Z701,Z1595,Z2685,Z3924⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R u121 Z3040 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R u101 Z1940 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z290,Z4108,Z290,Z290⟩,(R u85 Z1158 85),(R u42 Z2238 42),Z3572⟩,⟨Z544,Z1402,Z2573,Z3823⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),Z2796,Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4048 u26 26) u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z999,(R u101 Z1997 101),(R u128 Z3306 128)⟩,⟨⟨Z380,(R Z4143 u50 50),Z380,Z380⟩,Z1197,Z2325,Z3632⟩,⟨Z591,Z1536,(R (R Z2618 u49 49) u59 59),Z3883⟩,⟨Z792,(R u43 Z1782 43),Z2851,Z3967⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,(R u21 Z1052 21),Z2043,Z3337⟩,⟨⟨(R u65 Z450 65),(R Z4159 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,Z2382,Z3689⟩,⟨Z651,Z1563,(R (R Z2668 u50 50) u60 60),Z3911⟩,⟨Z816,Z1846,(R u121 Z2936 121),Z3987⟩⟩,⟨⟨⟨Z176,(R Z4088 u50 50),Z176,Z176⟩,(R u85 Z1103 85),(R u43 Z2177 43),Z3458⟩,⟨Z512,Z1347,(R Z2429 u107 107),Z3760⟩,⟨Z718,Z1599,Z2689,Z3928⟩,⟨(R (R Z908 u26 26) u50 50),(R u101 Z1896 101),(R u121 Z3132 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4034 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 Z1959 37),(R u128 Z3291 128)⟩,⟨⟨(R Z296 u69 69),(R Z4112 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),Z2268,Z3578⟩,⟨(R Z560 u107 107),(R u85 Z1475 85),Z2586,Z3829⟩,⟨Z776,Z1712,Z2803,Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1013,Z2011,(R u128 Z3314 128)⟩,⟨⟨Z402,(R Z4147 u50 50),Z402,Z402⟩,Z1202,(R u42 Z2340 42),Z3652⟩,⟨Z606,Z1543,Z2639,Z3895⟩,⟨Z796,Z1801,Z2859,Z3974⟩⟩,⟨⟨⟨Z152,Z4072,Z152,Z152⟩,(R u85 Z1062 85),Z2049,Z3395⟩,⟨⟨(R u42 Z472 42),(R Z4163 u62 62),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u121 Z1265 121),(R u43 Z2387 43),Z3715⟩,⟨(R Z666 u69 69),Z1580,Z2676,(R Z3916 u62 62)⟩,⟨Z822,Z1859,(R u121 Z2943 121),Z3993⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,(R u85 Z1107 85),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3495⟩,⟨Z518,(R (R Z1364 u25 25) u59 59),Z2457,Z3764⟩,⟨Z722,Z1612,Z2693,Z3934⟩,⟨Z924,Z1905,(R u121 Z3144 121),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u101 Z1932 101),(R u128 Z3199 128)⟩,⟨⟨Z186,(R Z4099 u62 62),Z186,Z186⟩,(R u85 Z1112 85),(R u43 (R u42 Z2225 42) 43),Z3512⟩,⟨(R u43 Z528 43),(R Z1389 u92 92),(R u128 Z2467 128),Z3791⟩,⟨Z756,(R Z1632 u64 64),(R u101 (R u85 Z2745 85) 101),Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u37 Z1972 37),(R u128 Z3296 128)⟩,⟨⟨Z335,Z4136,Z335,Z335⟩,Z1182,(R (R Z2273 u106 106) u107 107),Z3613⟩,⟨Z567,Z1500,(R Z2593 u122 122),Z3861⟩,⟨Z784,Z1754,Z2823,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4059,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,Z2025,Z3321⟩,⟨⟨(R u1 Z408 1),(R Z4152 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1219,Z2358,Z3660⟩,⟨(R Z616 u92 92),Z1553,Z2645,(R Z3901 u26 26)⟩,⟨Z807,Z1822,Z2882,Z3980⟩⟩,⟨⟨⟨Z159,(R Z4077 u62 62),Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),Z2061,Z3432⟩,⟨Z488,Z1331,(R u43 Z2394 43),Z3722⟩,⟨Z683,Z1589,Z2682,Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),Z1869,(R u121 Z3029 121),(R Z4002 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,(R u21 Z1144 21),(R u43 Z2232 43),Z3522⟩,⟨Z539,Z1393,Z2483,Z3810⟩,⟨Z765,Z1659,(R (R Z2778 u50 50) u62 62),(R Z3944 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4045 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,(R u101 Z1987 101),(R u128 Z3303 128)⟩,⟨⟨(R Z349 u69 69),Z4140,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1191,(R u101 Z2313 101),Z3618⟩,⟨Z588,Z1527,Z2613,Z3880⟩,⟨Z789,(R u43 Z1770 43),Z2839,(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4063 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1040 u92 92),Z2031,Z3328⟩,⟨⟨(R u65 Z441 65),(R Z4156 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,Z2371,Z3668⟩,⟨Z645,Z1559,Z2654,Z3906⟩,⟨Z811,Z1842,(R u128 Z2900 128),(R Z3984 u26 26)⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,(R u21 Z1081 21),(R u42 Z2135 42),Z3437⟩,⟨Z499,(R Z1339 u122 122),Z2417,Z3756⟩,⟨Z706,Z1596,Z2686,Z3925⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u128 Z3084 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4031 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,(R u101 Z1941 101),(R u128 Z3245 128)⟩,⟨⟨Z291,Z4109,Z291,Z291⟩,(R u85 Z1159 85),Z2241,Z3574⟩,⟨Z546,Z1411,Z2579,Z3825⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),Z2797,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4049 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1010,(R u101 Z1998 101),(R u128 Z3307 128)⟩,⟨⟨Z392,(R Z4144 u50 50),Z392,Z392⟩,Z1199,Z2329,Z3635⟩,⟨Z595,Z1537,(R Z2619 u59 59),Z3884⟩,⟨Z793,(R u43 Z1785 43),Z2852,Z3969⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),Z2044,Z3339⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,Z1232,(R u43 Z2383 43),Z3707⟩,⟨Z656,Z1569,(R (R Z2671 u50 50) u60 60),Z3912⟩,⟨Z817,Z1853,(R u121 Z2938 121),Z3988⟩⟩,⟨⟨⟨Z177,Z4089,Z177,Z177⟩,(R u85 Z1104 85),(R u43 Z2188 43),Z3467⟩,⟨Z513,Z1349,Z2435,Z3761⟩,⟨Z719,Z1601,Z2690,Z3931⟩,⟨Z920,(R u101 Z1898 101),(R u121 Z3137 121),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4035 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u37 Z1960 37),(R u128 Z3292 128)⟩,⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),Z2269,Z3579⟩,⟨(R Z562 u107 107),(R u85 Z1482 85),(R Z2588 u122 122),Z3830⟩,⟨Z777,(R u42 Z1723 42),Z2804,Z3955⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4053,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1014,Z2016,(R u128 Z3315 128)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1213,(R u42 Z2342 42),Z3653⟩,⟨(R Z612 u92 92),Z1544,Z2641,Z3896⟩,⟨Z797,(R Z1812 u107 107),Z2865,Z3976⟩⟩,⟨⟨⟨Z155,Z4073,Z155,Z155⟩,(R u85 Z1066 85),Z2050,Z3403⟩,⟨⟨(R u42 Z474 42),Z4164,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u121 Z1268 121),(R u43 Z2388 43),Z3716⟩,⟨(R Z669 u69 69),Z1582,Z2677,Z3917⟩,⟨Z828,Z1865,(R u121 Z2944 121),Z3994⟩⟩,⟨⟨⟨Z182,Z4095,Z182,Z182⟩,(R u85 Z1108 85),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3505⟩,⟨(R u43 Z519 43),(R (R Z1365 u25 25) u59 59),(R Z2458 u64 64),Z3784⟩,⟨Z723,(R Z1628 u64 64),(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨Z925,(R u37 Z1907 37),Z3155,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u101 Z1934 101),(R Z3209 u122 122)⟩,⟨⟨Z187,(R Z4100 u62 62),Z187,Z187⟩,Z1128,(R u43 (R u42 Z2227 42) 43),Z3514⟩,⟨(R u43 Z531 43),(R Z1390 u92 92),(R u128 Z2473 128),Z3792⟩,⟨Z757,(R u128 Z1641 128),(R u101 (R u85 Z2746 85) 101),Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u26 26) u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,Z1983,(R u128 Z3297 128)⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,Z1187,(R u37 Z2278 37),Z3614⟩,⟨Z571,Z1503,Z2594,Z3866⟩,⟨Z785,(R Z1760 u106 106),Z2832,Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),Z2028,Z3322⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4153,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1220,Z2365,Z3661⟩,⟨(R Z617 u92 92),Z1554,Z2646,Z3902⟩,⟨Z808,Z1825,(R Z2884 u64 64),Z3981⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,Z1076,(R u121 Z2109 121),Z3433⟩,⟨Z491,(R (R Z1336 u92 92) u122 122),(R u43 Z2399 43),Z3724⟩,⟨Z687,Z1591,Z2683,Z3922⟩,⟨(R u85 (R u65 Z862 65) 85),Z1870,(R u121 Z3036 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,(R u101 Z1938 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z287,(R Z4106 u50 50),Z287,Z287⟩,(R u85 Z1156 85),(R u42 Z2234 42),Z3524⟩,⟨Z541,Z1399,(R u121 Z2516 121),Z3816⟩,⟨Z766,(R u37 (R u1 Z1666 1) 37),Z2790,Z3945⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z988,(R u101 Z1995 101),(R u128 Z3304 128)⟩,⟨⟨Z353,(R Z4141 u50 50),Z353,Z353⟩,Z1193,(R u101 Z2317 101),Z3619⟩,⟨Z589,Z1532,(R (R Z2615 u49 49) u59 59),Z3881⟩,⟨Z790,(R u43 Z1773 43),Z2849,Z3965⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1041 u92 92),Z2034,Z3333⟩,⟨⟨(R u65 Z443 65),(R Z4157 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,Z2375,Z3670⟩,⟨Z647,Z1560,Z2657,Z3909⟩,⟨Z814,Z1843,Z2908,Z3985⟩⟩,⟨⟨⟨Z174,Z4086,Z174,Z174⟩,(R u21 Z1083 21),(R u42 (R Z2139 u41 41) 42),Z3439⟩,⟨Z502,(R (R Z1340 u92 92) u122 122),Z2424,Z3758⟩,⟨Z708,Z1597,Z2687,Z3926⟩,⟨Z883,(R u101 Z1894 101),(R u128 Z3095 128),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4032 u62 62),Z35,Z35⟩,Z967,Z1957,(R u128 Z3246 128)⟩,⟨⟨Z293,Z4110,Z293,Z293⟩,(R u85 Z1166 85),Z2266,Z3575⟩,⟨Z550,(R u21 Z1449 21),Z2580,Z3826⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),Z2799,Z3952⟩⟩,⟨⟨⟨Z87,Z4050,Z87,Z87⟩,Z1011,(R u101 Z2000 101),(R u128 Z3308 128)⟩,⟨⟨Z400,(R (R Z4145 u50 50) u60 60),Z400,Z400⟩,Z1200,(R u42 Z2330 42),Z3642⟩,⟨Z598,Z1538,Z2630,Z3885⟩,⟨Z794,Z1788,Z2855,Z3972⟩⟩,⟨⟨⟨Z149,Z4070,Z149,Z149⟩,(R u85 Z1060 85),Z2046,Z3341⟩,⟨⟨(R u42 Z463 42),Z4161,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1233,Z2385,Z3708⟩,⟨Z657,Z1572,Z2674,Z3914⟩,⟨Z818,Z1855,(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨Z178,Z4090,Z178,Z178⟩,(R u85 Z1105 85),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3489⟩,⟨(R u43 Z516 43),Z1358,Z2437,Z3762⟩,⟨Z720,Z1603,Z2691,(R Z3932 u50 50)⟩,⟨Z922,(R u101 Z1901 101),(R u121 Z3138 121),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4036 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u37 Z1961 37),(R u128 Z3293 128)⟩,⟨⟨Z331,(R Z4133 u50 50),Z331,Z331⟩,(R u85 Z1170 85),(R (R Z2270 u106 106) u107 107),Z3602⟩,⟨(R Z564 u107 107),(R u85 Z1487 85),(R Z2589 u122 122),Z3831⟩,⟨Z780,(R u42 Z1727 42),Z2806,Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1015,Z2017,Z3317⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1214,Z2344,Z3654⟩,⟨Z613,Z1545,Z2642,Z3897⟩,⟨Z804,(R Z1813 u107 107),Z2869,Z3977⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,(R u85 Z1068 85),Z2052,Z3408⟩,⟨⟨(R u42 Z477 42),(R (R Z4165 u60 60) u62 62),(R u42 Z477 42),(R u42 Z477 42)⟩,(R u121 Z1271 121),(R u43 Z2389 43),Z3718⟩,⟨(R Z670 u69 69),Z1584,Z2678,Z3918⟩,⟨Z829,Z1866,(R (R u121 Z2945 121) u122 122),Z3999⟩⟩,⟨⟨⟨Z183,Z4096,Z183,Z183⟩,(R u85 Z1109 85),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3506⟩,⟨Z520,(R Z1366 u59 59),(R Z2460 u64 64),Z3786⟩,⟨Z724,(R Z1629 u64 64),(R u37 (R u21 Z2716 21) 37),Z3936⟩,⟨Z926,(R u37 Z1908 37),(R u128 Z3186 128),(R Z4017 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
