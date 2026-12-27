import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1524031 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 11879686309) (lf 8043744303020015894674) (lf 3178765)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421721) (lf 139103322218715) (lf 3375445)) (node (lf 7895918115861830975622) (lf 69823216672799) (lf 876643) (lf 98965710602256)) (node (lf 106113677910173) (lf 963883583311200390) (lf 2105561) (lf 123155906297886))) (node (node (node (lf 11074084997) (lf 12885491776) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 103367511432038939215151126) (lf 3326241)) (node (node (lf 14295670931) (lf 917611) (lf 14295670931) (lf 14295670931)) (lf 12685107379) (lf 53332689936415) (lf 3440993)) (node (lf 50029859676187) (lf 140200551833759) (lf 110016824868412175078228012) (lf 10200834072)) (node (lf 8264866511433774596240) (lf 1925327) (lf 14020088513050675216444) (lf 1335363))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 48934106505241) (lf 3522869)) (node (lf 17044108140563) (lf 68723570810925) (lf 9371950412022486253726) (lf 3342703)) (node (lf 52231030431771) (lf 1153027620231151792) (lf 13577312605488510795824) (lf 138548666662936)) (node (lf 99517413499013) (lf 6375989319) (lf 14093884494345342271550) (lf 16912449571))) (node (node (node (lf 83572078723204) (lf 819272) (lf 83572078723204) (lf 83572078723204)) (lf 12148170917) (lf 14967087323) (lf 3547567)) (node (lf 100615582834835) (lf 139101174472861) (lf 1859683) (lf 3441021)) (node (lf 53328528793629) (lf 55531042054213) (lf 2056419) (lf 10469859356)) (node (lf 1433773) (lf 62127843418185) (lf 17249050817) (lf 917544)))) (node (node (node (node (lf 1335429) (lf 12214403126) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 12544308438262711230546) (lf 3522833)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362510377) (lf 139103053717661) (lf 3490133)) (node (lf 1677910025) (lf 106115691405471) (lf 1925347) (lf 13087408144)) (node (lf 106113677910161) (lf 99135164195684672269221896) (lf 8389615707) (lf 10604118046))) (node (node (node (lf 1613957) (lf 12885721152) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 122609976533143) (lf 3457321)) (node (node (lf 12147957893) (lf 17046683755) (lf 12147957893) (lf 12147957893)) (lf 12819325083) (lf 69825364418591) (lf 3539297)) (node (lf 981886983952621714) (lf 1581121) (lf 69826572574767) (lf 100065759117336)) (node (lf 303139) (lf 1679437) (lf 141304224768221) (lf 14228414548))) (node (node (node (lf 13745036271623) (lf 1925187) (lf 13745036271623) (lf 13745036271623)) (lf 1466419) (lf 53332287234073) (lf 3309881)) (node (lf 30238650343447) (lf 95509714830349899919622172) (lf 106389051217826615441096736) (lf 3457393)) (node (lf 105014166282391) (lf 1597507) (lf 1007733) (lf 10940022812)) (node (lf 10846928735012479320070) (lf 7449731087) (lf 1153061709118554334) (lf 12080021544))) (node (node (node (lf 95118293049477) (lf 16912449608) (lf 95118293049477) (lf 95118293049477)) (lf 4228309015) (lf 1810525) (lf 3375433)) (node (lf 118208171548823) (lf 139100905906333) (lf 13134604257418382426148) (lf 3359103)) (node (lf 53328528793617) (lf 55531042021381) (lf 1859763) (lf 139648446742556)) (node (lf 1433763) (lf 62127843385361) (lf 3195139) (lf 105565196386356)))) (node (node (node (node (lf 1597575) (lf 12214632502) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 14832804051) (lf 3424537)) (node (node (lf 1466515) (lf 15033303136) (lf 1466515) (lf 1466515)) (lf 1405158271735988264) (lf 9298167940976408625308) (lf 3424599)) (node (lf 14563877015) (lf 140200686117047) (lf 62129722662989) (lf 123154966773776)) (node (lf 106113677893785) (lf 12101460473106039078920) (lf 17114833147) (lf 1335336))) (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 999917878962077846) (lf 3244331)) (node (node (lf 14295474309) (lf 139654889193596) (lf 14295474309) (lf 14295474309)) (lf 33539064504349) (lf 140202699612375) (lf 3424613)) (node (lf 10478164998020239958028) (lf 11806208975238779502624) (lf 17114718415) (lf 10201137176)) (node (lf 1351843) (lf 7315628109) (lf 1153060609606779068) (lf 15033720928))) (node (node (node (lf 40134925950981) (lf 1597552) (lf 40134925950981) (lf 40134925950981)) (lf 12550840499) (lf 123709622509721) (lf 3211583)) (node (lf 47832447000599) (lf 103916399665309) (lf 12986944727638820388896) (lf 3506547)) (node (lf 105014032031887) (lf 811075) (lf 974931) (lf 105563585773596)) (node (lf 819750800901554310) (lf 14966972615) (lf 1148555359906676926) (lf 1597480))) (node (node (node (lf 87420906365063) (lf 14227898452) (lf 87420906365063) (lf 87420906365063)) (lf 100617327796375) (lf 68725718605909) (lf 3490121)) (node (lf 100615985488019) (lf 69823350956091) (lf 1958087) (lf 3473791)) (node (lf 35736342732817) (lf 1630279) (lf 8389566549) (lf 98966650126366)) (node (lf 1925307) (lf 5839167571) (lf 3326211) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 47834326425623) (lf 3277083)) (node (node (lf 12147957907) (lf 1925220) (lf 12147957907) (lf 12147957907)) (lf 4228358203) (lf 53332690001999) (lf 3359067)) (node (lf 972865490711134344) (lf 105015911309471) (lf 62129722466349) (lf 138548129792016)) (node (lf 106113677861009) (lf 1794253) (lf 9372081034554964132026) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 48934106603593) (lf 3326257)) (node (lf 954848893111255172) (lf 68723839311925) (lf 140202699579551) (lf 3178861)) (node (lf 8117414157133615939724) (lf 141300197744801) (lf 62129856946257) (lf 10201366552)) (node (lf 1351717) (lf 14027432077) (lf 14093884496544902529118) (lf 1335403))) (node (node (node (lf 40134926082057) (lf 17047249022) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 15101272217) (lf 3375425)) (node (lf 47832447049751) (lf 106115557138589) (lf 123709890961617) (lf 3219847)) (node (lf 8191210140627843072142) (lf 1859779) (lf 811091) (lf 116558702215196)) (node (lf 3288670217) (lf 1712209) (lf 17249067233) (lf 15033172008))) (node (node (node (lf 927837191354310790) (lf 138552693194836) (lf 927837191354310790) (lf 927837191354310790)) (lf 100617260679318) (lf 68725987057741) (lf 3260747)) (node (lf 118208171532423) (lf 69823350956063) (lf 130857051930790) (lf 85771570872336)) (node (lf 53330676293657) (lf 14430101703) (lf 7852433461) (lf 13087522846)) (node (lf 4094042157) (lf 5839151123) (lf 3482023) (lf 12080472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 1744981) (lf 3293453)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362526761) (lf 139103053766869) (lf 3391829)) (node (lf 7896026205551489900690) (lf 69823216607263) (lf 1007723) (lf 100065222246416)) (node (lf 88521357598865) (lf 40136939708425) (lf 2097368) (lf 10604019742))) (node (node (node (lf 1155205) (lf 116561118134336) (lf 1155205) (lf 1155205)) (lf 12819226791) (lf 103367511405016791359471638) (lf 3309863)) (node (node (lf 10537345157) (lf 1925232) (lf 10537345157) (lf 10537345157)) (lf 12685107355) (lf 69825498701855) (lf 3473761)) (node (lf 50029725442067) (lf 140200551768223) (lf 130307833036972) (lf 10939990040)) (node (lf 8265006124671624773784) (lf 1794243) (lf 14020088513050138345532) (lf 589859))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 53332287332425) (lf 3506487)) (node (lf 30238247673875) (lf 68723570810909) (lf 1843297) (lf 3375473)) (node (lf 86441664369572614550798358) (lf 1153027620231151776) (lf 1657386792661942320) (lf 139648178307096)) (node (lf 94569074278532) (lf 7449731143) (lf 141304358985951) (lf 16912769148))) (node (node (node (lf 1155085) (lf 876616) (lf 1155085) (lf 1155085)) (lf 12685058213) (lf 16846135515) (lf 3227973)) (node (lf 118207768879251) (lf 103915996946589) (lf 13060772240729089523746) (lf 3473789)) (node (lf 18144022437905) (lf 46734143692805) (lf 2056403) (lf 15771861020)) (node (lf 1417379) (lf 62128917192781) (lf 141304224555201) (lf 16912449576)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 12544308436063486623812) (lf 3211543)) (node (node (lf 1204243) (lf 15033204832) (lf 1204243) (lf 1204243)) (lf 4362510361) (lf 139103053652125) (lf 3539285)) (node (lf 2214797321) (lf 140200686117051) (lf 2056427) (lf 9664266256)) (node (lf 123705863954577) (lf 12101424440460528091144) (lf 8389615675) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 12885778496) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 999917878962176198) (lf 3522857)) (node (node (lf 14295441541) (lf 17047576702) (lf 14295441541) (lf 14295441541)) (lf 16845889723) (lf 140202833862871) (lf 3342691)) (node (lf 1286173) (lf 4362592289) (lf 69826438094895) (lf 105563317338136)) (node (lf 319523) (lf 6241755205) (lf 141304224768189) (lf 14362001443))) (node (node (node (lf 40133852209159) (lf 1597547) (lf 40133852209159) (lf 40133852209159)) (lf 3691421747) (lf 14564384981) (lf 3326265)) (node (lf 47830836387863) (lf 106115557187765) (lf 12986944728738600517664) (lf 3482023)) (node (lf 122606352326807) (lf 565315) (lf 958547) (lf 10469310492)) (node (lf 100617059360903) (lf 100949364644900102929432590) (lf 1153061709118554302) (lf 12214255656))) (node (node (node (lf 918828892453707908) (lf 17046683720) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307680279) (lf 53332555817045) (lf 3408201)) (node (lf 100615582834823) (lf 7084401006900703232156) (lf 13134604253569890156580) (lf 3383707)) (node (lf 53330676293663) (lf 97926681079912863791333380) (lf 1728691) (lf 10603487262)) (node (lf 1532079) (lf 62128917192721) (lf 3227907) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 12214689846) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 14832836821) (lf 3473689)) (node (node (lf 1728659) (lf 138553498501216) (lf 1728659) (lf 1728659)) (lf 1405158271735889944) (lf 1826911) (lf 3473751)) (node (lf 119307817394327) (lf 106115691307167) (lf 62129722662957) (lf 9664495632)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 16980599003) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 139650862661696) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 999917328870719638) (lf 3309867)) (node (lf 14295670941) (lf 68723570860085) (lf 122610245099679) (lf 3457381)) (node (lf 12684894365) (lf 106115691421873) (lf 17114718383) (lf 116558433779736)) (node (lf 1368227) (lf 7315496973) (lf 1139548160517701820) (lf 819235))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 12148170899) (lf 14564384921) (lf 3244351)) (node (lf 47830836371475) (lf 139100906021045) (lf 141302345490653) (lf 3252619)) (node (lf 7010483411371519295630) (lf 1614019) (lf 974899) (lf 10469531676)) (node (lf 3288670245) (lf 13893165199) (lf 17249067261) (lf 589864))) (node (node (node (lf 96217938927759) (lf 14227955796) (lf 96217938927759) (lf 96217938927759)) (lf 105015642742935) (lf 53332555767885) (lf 3162443)) (node (lf 118208171532435) (lf 69823350956087) (lf 1958055) (lf 3506559)) (node (lf 53328528777233) (lf 47834058006599) (lf 8389566517) (lf 100066161770526)) (node (lf 1053944579064430754) (lf 6107603027) (lf 3350935) (lf 117659824472116)))) (node (node (node (node (lf 872488965) (lf 139650191573046) (lf 872488965) (lf 872488965)) (lf 7449468943) (lf 52232641372183) (lf 3440925)) (node (node (lf 14295441555) (lf 917604) (lf 14295441555) (lf 14295441555)) (lf 8254890043) (lf 69825498701911) (lf 3318163)) (node (lf 1269787) (lf 140200551866551) (lf 68726792429645) (lf 139647641436176)) (node (lf 123705863905425) (lf 1925325) (lf 2072701) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 48934106603545) (lf 3424565)) (node (lf 954862087250788484) (lf 35738221912093) (lf 9371954918371161194702) (lf 3309933)) (node (lf 1302559) (lf 141300197728433) (lf 62129856716849) (lf 10201423896)) (node (lf 55528894308389) (lf 15906480325) (lf 14093884496544902529086) (lf 1925283))) (node (node (node (lf 84122371432583) (lf 14227767368) (lf 84122371432583) (lf 84122371432583)) (lf 4094074917) (lf 1008925627905638552) (lf 3408193)) (node (lf 47832446984199) (lf 139101174472885) (lf 123709890961569) (lf 3375485)) (node (lf 1318945) (lf 1613893) (lf 811059) (lf 117658213859356)) (node (lf 10920688686960707141640) (lf 53331750412361) (lf 17249067201) (lf 819240))) (node (node (node (lf 26939175837705) (lf 139652204838996) (lf 26939175837705) (lf 26939175837705)) (lf 104465886920854) (lf 68725987057693) (lf 3293515)) (node (lf 118209782210711) (lf 69823216705591) (lf 1925227) (lf 86871082516496)) (node (lf 53330676293649) (lf 118211393151111) (lf 8523800663) (lf 10603790366)) (node (lf 7315234853) (lf 14430150867) (lf 3514795) (lf 15772057652))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 102762974726248130400632900) (lf 3244303)) (node (node (lf 7674638256168252850316) (lf 14362214486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4362526745) (lf 139103053766813) (lf 3424597)) (node (lf 1253401) (lf 96111964126363120197550110) (lf 1941739) (lf 105562780467216)) (node (lf 106113677910169) (lf 44535120453641) (lf 2056315) (lf 10604077086))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 103367511432038939215052822) (lf 3375401)) (node (node (lf 12147990681) (lf 16912449643) (lf 12147990681) (lf 12147990681)) (lf 16845873339) (lf 69825364451415) (lf 3490145)) (node (lf 10404369013426501148690) (lf 9371810785588751483038) (lf 1957999) (lf 10200875032)) (node (lf 8265006124671624773776) (lf 1925339) (lf 114852565098911132447113276) (lf 1335368))) (node (node (node (lf 7305658333200028598407) (lf 819267) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 105564995961004) (lf 53332287332377) (lf 3211577)) (node (lf 47830433718291) (lf 68723570745373) (lf 53332690051105) (lf 3408241)) (node (lf 86441664369572614550798350) (lf 1153027620231053472) (lf 1657386792527724592) (lf 86871887822876)) (node (lf 98967120789636) (lf 5302181903) (lf 141304358756543) (lf 17046683683))) (node (node (node (lf 9887797121270329483268) (lf 1925192) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103366241173668) (lf 14967070875) (lf 3211591)) (node (lf 87421443301511) (lf 139100905971885) (lf 55531981545509) (lf 3506557)) (node (lf 35736342749209) (lf 55530236715013) (lf 2056371) (lf 10469900316)) (node (lf 1532077) (lf 62128917192777) (lf 17248821441) (lf 17046683688)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 12544308438262509879364) (lf 3375385)) (node (node (lf 1237139) (lf 15033262176) (lf 1237139) (lf 1237139)) (lf 3557105689) (lf 8265136760400524181660) (lf 3359063)) (node (lf 10330573015638421454856) (lf 106115691372719) (lf 1941613) (lf 116557896908816)) (node (lf 123708011454623) (lf 12101460469257547055112) (lf 8523833435) (lf 139648580960286))) (node (node (node (lf 1543626759) (lf 15772155968) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 999917878962176150) (lf 3162411)) (node (node (lf 14295670937) (lf 16912449648) (lf 14295670937) (lf 14295670937)) (lf 1548349) (lf 123710025162911) (lf 3375461)) (node (lf 10478164982626875817996) (lf 4362575921) (lf 13503521126143666798638) (lf 10201096216)) (node (lf 417827) (lf 7315497029) (lf 1153060609606910172) (lf 14362632278))) (node (node (node (lf 40134925950983) (lf 1925315) (lf 40134925950983) (lf 40134925950983)) (lf 3557187603) (lf 119311441764505) (lf 3178813)) (node (lf 30238247673863) (lf 106115557187741) (lf 12986944728738600452128) (lf 3506545)) (node (lf 105014166282383) (lf 581699) (lf 1007735) (lf 98966515908636)) (node (lf 12282355879) (lf 14027448519) (lf 1153061709118423230) (lf 12885426216))) (node (node (node (lf 9961593105863934074886) (lf 117661971955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 93696104730988573316399126) (lf 68725987057755) (lf 3424585)) (node (lf 118207768879239) (lf 9298023808194401632412) (lf 13134604257418382180388) (lf 3408255)) (node (lf 18143888220177) (lf 112163408068740) (lf 137454121795762) (lf 10940039198)) (node (lf 1925295) (lf 123159329751244) (lf 3252619) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 15772074038) (lf 1597587) (lf 1597587)) (lf 3288719375) (lf 990910679573217476) (lf 3490073)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 1405158271601672216) (lf 53332690034775) (lf 3490135)) (node (lf 10805780617) (lf 140200686117039) (lf 68727060930637) (lf 15771762704)) (node (lf 106113677893777) (lf 1695949) (lf 16980598971) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 589891) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 1777753) (lf 3326251)) (node (lf 14295670917) (lf 68723570860061) (lf 140202699579599) (lf 3506533)) (node (lf 14832378013) (lf 141300197744829) (lf 140203773255855) (lf 117657945423896)) (node (lf 1466531) (lf 14027432133) (lf 1153060608667254972) (lf 1335396))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 12550856883) (lf 15101272277) (lf 3309887)) (node (lf 47832446984211) (lf 139100906021021) (lf 123710025179297) (lf 3449251)) (node (lf 8191075032088930599054) (lf 1630403) (lf 1007715) (lf 13087506460)) (node (lf 26940786647049) (lf 16040845519) (lf 141304359002337) (lf 14227767336))) (node (node (node (lf 113810124972175) (lf 15772319828) (lf 113810124972175) (lf 113810124972175)) (lf 104465887019174) (lf 68725987057749) (lf 3195211)) (node (lf 118209782145171) (lf 35738356146207) (lf 1630375) (lf 3539327)) (node (lf 53330676293661) (lf 47833655336967) (lf 7852564565) (lf 105563719991326)) (node (lf 1417261) (lf 5704933395) (lf 3416479) (lf 123157382692916)))) (node (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 103367511432038939215151174) (lf 3522845)) (node (node (lf 12147990675) (lf 16912449636) (lf 12147990675) (lf 12147990675)) (lf 4228341787) (lf 53332690001951) (lf 3375457)) (node (lf 17044376608787) (lf 105015642808479) (lf 68726792429613) (lf 85772107743256)) (node (lf 123708011454617) (lf 1695939) (lf 14020088513050675347548) (lf 12886237248))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 53332287348809) (lf 3473717)) (node (lf 954862087519223940) (lf 68723839311917) (lf 8265145767599913156766) (lf 3211631)) (node (lf 34636831121431) (lf 141300197630113) (lf 1657386792662171728) (lf 15771828248)) (node (lf 55528088969221) (lf 15906611405) (lf 14093884496544902398014) (lf 917539))) (node (node (node (lf 84122371432581) (lf 14362001480) (lf 84122371432581) (lf 84122371432581)) (lf 11363716799950764785700) (lf 6241869907) (lf 3506497)) (node (lf 84022336846697872777953286) (lf 106115557073053) (lf 141302345474209) (lf 3391869)) (node (lf 18144022470681) (lf 46734412161093) (lf 679987) (lf 123155772080156)) (node (lf 483373) (lf 62127843434569) (lf 141304358772929) (lf 876584))) (node (node (node (lf 44531361882121) (lf 123159664394326) (lf 44531361882121) (lf 44531361882121)) (lf 4362526773) (lf 68725718556749) (lf 3342667)) (node (lf 118209782145159) (lf 69823216705567) (lf 893035) (lf 10939924496)) (node (lf 87045020344130017658339344) (lf 13893165191) (lf 8523800631) (lf 116558836432926)) (node (lf 7315365933) (lf 14698602707) (lf 3547567) (lf 12080513076))))) (node (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 12544200349672429731908) (lf 3293455)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691323417) (lf 139103053717709) (lf 3473749)) (node (lf 2214797335) (lf 106115691405495) (lf 1958123) (lf 9664225296)) (node (lf 123705863954585) (lf 12101460473106039095364) (lf 8523849851) (lf 15771877406))) (node (node (node (lf 1351813) (lf 123158187999296) (lf 1351813) (lf 1351813)) (lf 12819226767) (lf 122610110881943) (lf 3408169)) (node (node (lf 14295474329) (lf 16913358972) (lf 14295474329) (lf 14295474329)) (lf 12819325107) (lf 69825364418639) (lf 3514795)) (node (lf 981886983818403986) (lf 9371806279240076607646) (lf 69826572574799) (lf 98966247473176)) (node (lf 1335331) (lf 1053962173398220994) (lf 14020088509751603462204) (lf 14227767331))) (node (node (node (lf 1122313) (lf 1597540) (lf 1122313) (lf 1122313)) (lf 97318457409680) (lf 48933972287513) (lf 3227961)) (node (lf 17044108140551) (lf 95507501207548606221221916) (lf 12986944728738600517712) (lf 3441009)) (node (lf 86441664369572614550765582) (lf 1153027620096835744) (lf 974965) (lf 10469269532)) (node (lf 1368103) (lf 7449862223) (lf 140203773386943) (lf 17046986878))) (node (node (node (lf 95118293082253) (lf 917576) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 9224371956933029675162) (lf 3227975)) (node (lf 100615985504407) (lf 139100905971869) (lf 13134604257418382426180) (lf 3539325)) (node (lf 53328528793625) (lf 55531042086981) (lf 1859795) (lf 138548935098396)) (node (lf 1925293) (lf 53331750363153) (lf 1157564759124213952) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 12544308438262711230532) (lf 3408153)) (node (node (lf 1269907) (lf 15772418144) (lf 1269907) (lf 1269907)) (lf 4362412057) (lf 9298167940976811344028) (lf 3408215)) (node (lf 10805780631) (lf 106115691372703) (lf 68727060930661) (lf 117657408552976)) (node (lf 88521223381137) (lf 12101460473106039095304) (lf 8523833403) (lf 327715))) (node (node (node (lf 2617368583) (lf 12885819456) (lf 2617368583) (lf 2617368583)) (lf 62125695688745) (lf 972895731106496662) (lf 3195179)) (node (node (lf 12147990661) (lf 17046683760) (lf 12147990661) (lf 12147990661)) (lf 35738222026781) (lf 140202833862815) (lf 3391845)) (node (lf 10478164998020239958042) (lf 4362477601) (lf 13503584176538449985582) (lf 13087473688)) (node (lf 811043) (lf 5167947789) (lf 1153060609606910140) (lf 15033172003))) (node (node (node (lf 40133852209157) (lf 917571) (lf 40133852209157) (lf 40133852209157)) (lf 12282405043) (lf 15101272279) (lf 3326269)) (node (lf 47830433718279) (lf 139101174472891) (lf 12986944728738332016672) (lf 3359091)) (node (lf 122608365609119) (lf 680003) (lf 974947) (lf 100066027552796)) (node (lf 12282290311) (lf 14966989007) (lf 1153061708313116862) (lf 548904))) (node (node (node (lf 9961593105864873598982) (lf 123159530176596) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 105015642841255) (lf 53332555816989) (lf 3457353)) (node (lf 118209782161559) (lf 1564735) (lf 1859751) (lf 3441023)) (node (lf 53328528777241) (lf 116561454579844) (lf 8389566565) (lf 10603528222)) (node (lf 1532067) (lf 1728595) (lf 3293443) (lf 12080185396)))) (node (node (node (node (lf 873787397950718084) (lf 12214730806) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 1761367) (lf 3522841)) (node (node (lf 10537345171) (lf 876644) (lf 10537345171) (lf 10537345171)) (lf 1531963) (lf 69825498701915) (lf 3539287)) (node (lf 14563942553) (lf 140200686117023) (lf 68727060930605) (lf 9664593936)) (node (lf 123708011454621) (lf 1679555) (lf 17114816699) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 1597512) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 53332287348821) (lf 3211569)) (node (lf 810733705035399300) (lf 35738221977629) (lf 122609976598687) (lf 3539301)) (node (lf 12684861581) (lf 141300197744817) (lf 1144045712696787118) (lf 123155503644696)) (node (lf 1859747) (lf 15906513101) (lf 2089087) (lf 1925155))) (node (node (node (lf 40134926016521) (lf 17046683715) (lf 40134926016521) (lf 40134926016521)) (lf 12282388627) (lf 14564368537) (lf 3350935)) (node (lf 47830836371463) (lf 106115557138605) (lf 141302345490593) (lf 3187075)) (node (lf 8191210140627843104918) (lf 1728707) (lf 1007699) (lf 10469572636)) (node (lf 2751766537) (lf 16040714383) (lf 141304359002305) (lf 14362001448))) (node (node (node (lf 113810124955783) (lf 14227996756) (lf 113810124955783) (lf 113810124955783)) (lf 104465887019158) (lf 53332555767837) (lf 3244363)) (node (lf 100615985488007) (lf 69823350956079) (lf 15235342503) (lf 83572547584016)) (node (lf 53328528744465) (lf 12027664488512300269574) (lf 7852564533) (lf 10603749406)) (node (lf 3288703013) (lf 6107619411) (lf 3449251) (lf 12080414772)))) (node (node (node (node (lf 1122437) (lf 13087801408) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 103366625961301253300994070) (lf 3522847)) (node (node (lf 14295474323) (lf 17046683748) (lf 14295474323) (lf 14295474323)) (lf 12819341499) (lf 69825498701903) (lf 3408225)) (node (lf 32437673631771) (lf 140200551833775) (lf 110016824881924623630434348) (lf 86871619387416)) (node (lf 123708011454609) (lf 1794255) (lf 14020088513050675347516) (lf 1597475))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 91880723694654925561987088) (lf 53332287348761) (lf 3506485)) (node (lf 1237015) (lf 68723839311901) (lf 9371954918371161129118) (lf 3285391)) (node (lf 34636696870935) (lf 869299194305052832) (lf 1657386792662171696) (lf 10201464856)) (node (lf 55528894341157) (lf 1695823) (lf 14093884496544365527102) (lf 1335408))) (node (node (node (lf 79174032212100) (lf 15033172040) (lf 79174032212100) (lf 79174032212100)) (lf 12685058227) (lf 104576584825608357357961242) (lf 3522881)) (node (lf 87421443301523) (lf 139101174472877) (lf 9445746397716005191840) (lf 3416479)) (node (lf 35736342749213) (lf 55530505183301) (lf 111830139851395718072385586) (lf 10469802012)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 17249050849) (lf 1925160))) (node (node (node (lf 82209907429036952849072136) (lf 14362116182) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691421737) (lf 68725718556701) (lf 3359055)) (node (lf 6715326495144419672198) (lf 69823216672815) (lf 909419) (lf 9664004112)) (node (lf 88521357631641) (lf 14430036103) (lf 7986667575) (lf 117658348077086)) (node (lf 7315234829) (lf 14430134419) (lf 3383707) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ce02d805d002d 0x184630886d50d41 0x16f245ac24f04ed 0x15f418088b78b0e) (w 0x22ee1f884209173 0x1a1c2ce85570809 0x1acc2fb85f90dc2 0x143c1b084ed0d62)) (q (w 0xc2c18a81f28bf3 0x15442ab85bc8617 0x22fe36f86ae917b 0x8ec2a284ed0d8a) (w 0x154420f48c18376 0x127421f841f884a 0x230e375868c884b 0x128c45c48c58cd2))) (q (q (w 0x232636f86dc918f 0x23362ce88cb8d3e 0x146c23c88cf8996 0x234e2c885ac91a3) (w 0x23561f884390811 0x235e04c80a9002d 0x1b6c46cc6eb0dd1 0x12a42d085bd11b7)) (q (w 0x5a46ec5870af6 0x1b1206fc0df01ca 0x14f42ce88df9192 0x1096065842491c3) (w 0x1d0439585d711a5 0x174c46948e38e86 0x23963ff880111a7 0x239e2f085df104d)))) (q (q (q (w 0x239c44985e51061 0x23ae0c3811891d3 0x23b6184831303e5 0x216a477c1850231) (w 0x23ce39888f188ae 0x23d6398845910bd 0x23de2c885d70b61 0x23e634686eb0d01)) (q (w 0x23ee2ed85d31061 0x23ec45885e11065 0x23fe2c885b091fb 0x1a72480c2db11ed) (w 0x241637489038dd6 0x1b3c2af4907899e 0x1b5431d45ff8bfe 0x242636586928d9f))) (q (q (w 0x13aa485c32104f5 0xc8413b490d8ab2 0x244636f8682921f 0x132420389138d3e) (w 0x1a3248ac3f1086e 0x1a9c35249039206 0xcc4267865d0d4b 0x20cc48788028cbb)) (q (w 0x246636a8684922f 0x107448dc5570b71 0x247e2fd86f2923b 0x16f2490c5910b5d) (w 0x175447f492385e6 0x23bc0bf875091ff 0x6443a249258232 0x249608c89250eea))))) (q (q (q (q (w 0x1d6206ec60b01b9 0x1f22305c74d015a 0x1fba493c7d5015a 0x1b0a494c85b015a) (w 0x2b4405492b8dd6 0x2b443d492d8fce 0x1a6c33d492f9002 0x24c60ef83930c66)) (q (w 0x2472499c0a1002d 0x16c21e4c3c50792 0x152c207491d85b6 0xc5c1a24407880e) (w 0x17cc31a4935830a 0x24de33e863583be 0x7ca49cc31702b1 0x29c3f8493b8b2a))) (q (q (w 0x7ca305c60b014a 0x1a9c31f493d8402 0x114c42e493f8d12 0x250e18f81f29283) (w 0x251635986cb0d0d 0x252627589478816 0x7ca4a5c91309a1 0x1574206431b8636)) (q (w 0x252c207455d84ba 0x25363538688881f 0x9e24a7c58d0b79 0x11a42d849518ad6) (w 0x18ce31981de92a7 0x16ec495c92b0dd1 0x634257893892ab 0x255e45e84209273)))) (q (q (q (w 0x256607680e3002d 0x256e3b68779002d 0x257607480ed01c6 0x1eb441f80df0efd) (w 0x9e43cc495d92ba 0x5a4afc1b3036a 0x206c4b0c0eb01c2 0xb841a3496390b2)) (q (w 0x1b3c37049658322 0x259e36a86e08d9f 0x1682499c0b51265 0x5cc266496988f6) (w 0x25b6362854492d7 0x25be434844310f1 0x25c63f784430fe1 0x202a4b9c8db0b3d))) (q (q (w 0x1cca4bac8090886 0x5a4bbc7310886 0x21ea4bcc0a3012e 0x1f524bdc8230bb6) (w 0x12ea4bec7d30886 0x17f4373497f88ca 0x1b5434849818b42 0x19b24c2c6ef1307)) (q (w 0x262635089878daa 0x2636267898b871e 0x1bda4c7c5910b91 0x1b4c2f5499180ae) (w 0x26562cc856c9327 0x265e16982e503e5 0xe4c00189930ced 0x266635284ce9327)))))) (q (q (q (q (q (w 0x17424cdc8cd098d 0x1b742d045d18aca 0x232c2d0499d8bea 0x10724d0c4d1133f) (w 0x26962bd89a38936 0x269e34186df0cd5 0xb5616a82e903e5 0x16f24d4c1bb09d5)) (q (w 0x128c26789ab920a 0x17cc2f849ad85f2 0x17ce2ac84e68be3 0x17d434186af080a) (w 0x26be15f83308beb 0x2bc4d8c09d002d 0xae415f87270e3a 0x1bcc35284c69367))) (q (q (w 0x26de46384a3136b 0x16f234ac6a70d29 0x7ca4dcc2ef0b0a 0x22d439349bb84aa) (w 0x11dc20449bd8e52 0x16824e0c579137f 0x232c26849c38b0e 0x20824e3c59d138b)) (q (w 0x132a4e4c82906c2 0x1b842ce49cb9226 0x10244e6c6850bee 0x27461f284d0939f) (w 0x132a4e9c3f10811 0x240c265499f933e 0x275e2cb81f293ab 0x185a338c6a70ce1)))) (q (q (q (w 0xb7447649d98bfa 0x276e0c08347068a 0x10124eec3eb099d 0x246437049df86c2) (w 0x278e2ce840713c3 0x27962d085570811 0x17dc2fd86e10d12 0xa2fbc63b0c7e)) (q (w 0x17da2f6c5ed0bd6 0x269c1c445f78ae2 0x23e44d14389880e 0x17ee1f8857b0812) (w 0x18ee111821d0681 0x268e430850f10cd 0x279e24983ef0859 0x27a63f783610fed))) (q (q (w 0x27ae40883611011 0x6cc0e689bb04ed 0x27b61b087da9377 0x15b24f7c24f04c9) (w 0x26ec12a89f18556 0x27ce0e681b303e6 0x1ff2315c5fd0c55 0x1f824fac7f70a1e)) (q (w 0x27e63ed89f78a1e 0x1644fdc3e5071d 0x19062fe864093fb 0x27fe1b4836310c1) (w 0x1f9a500c98909a1 0xf941c34a03850a 0x18c631881de940b 0x139a503c9e10811))))) (q (q (q (q (w 0x19dc1c94a098aaa 0x283616581f29417 0xb4617182d103e5 0x1b22507c82d0ea2) (w 0x284e3518a118d96 0xe1a50ac4d10a8a 0xf941b084d11312 0x28661b08386942f)) (q (w 0x11dc2074a1b87ca 0x287e45f866a943b 0x182510c28f1041 0x1b2c33740218042) (w 0x102a512c6131447 0xfac3854a27934e 0xa3c3e54a2987ca 0xfb40444a2b9006))) (q (q (w 0x5e40b78750945b 0x28c6488860e945f 0x1d9a519c4730809 0x9c4d849bf937e) (w 0x18a24d8c2d113de 0x22d251ac6130d96 0x275a51bc0bf05de 0x7344d849d78a16)) (q (w 0xa1c3e64a398366 0x1fa2142ca2b050a 0x20b43a8828d1472 0x28e43a54a2b8f9a) (w 0xa2c14787df0f92 0x27544d24a2b9456 0x17f434549d58936 0x28ee2c885ca8bfb)))) (q (q (q (w 0x10b251ec0cb0ee5 0x260432f4a3f87f6 0x290602380869303 0x290e20f8903099d) (w 0x29163eb849b0fc9 0x291e3b982830edd 0x20922fdc4770bf5 0x292e3eb8a498512)) (q (w 0x1f522fdc5790bf5 0x1f2a526c8230512 0x252c4e04a4f84fa 0x972528c3f108ee) (w 0x5844cf45f78bee 0x1672529c5730586 0x115c51f4a558a1e 0x167a52bc8751106))) (q (q (w 0x131a52cc5170582 0xa0c3f34a5b9206 0x283616b8a0c94bb 0x266a52fc0950801) (w 0xf94287858708f6 0x21ec43b87590936 0x2986436885b10e2 0x8bc2dc892b0a7d)) (q (w 0xbe42de4a638a52 0x39c13b4a658952 0x29a64f085a094cf 0x15cc161847f11aa) (w 0x2bc10081c294d7 0x65c16c8265068e 0xd040c6832694db 0x8040f081e5068e))))))) (q (q (q (q (q (q (w 0x14fa537c0270386 0xc3c3b84a7192aa 0x29ce05f80cb04f6 0x90412182a103e5) (w 0x29d61a2834304ea 0x23453bca6d0171 0x93c50689ef004e 0x213452f856c94f3)) (q (w 0x297e28583a50a12 0x29ee009800f0201 0x113c22a8a5f14f2 0x1794187830d0b06) (w 0x9045064a79849e 0x43253ec3450686 0x11fc46a4a7f82b6 0xd1c121830a9503))) (q (q (w 0x113c2c14a838686 0x63451e8a7e950b 0x185c2fe8a80947b 0x11040cb8a3d0e9e) (w 0x80413245fd8ae2 0x8142d785650c2f 0x19ac1f4838e947b 0x90436f8703102e)) (q (w 0x102253fc3450d06 0x4844984a8788fe 0x24ac2a14a89823e 0x28c6518810c9257) (w 0x93c545ca7904e9 0x2043808705151b 0x2a3e082815b02c6 0x1794548c4550b05)))) (q (q (q (w 0x2ee3f480bb1527 0x247c45b4a95849e 0x239c08688310c2a 0x20842c180590882) (w 0x18562bd84c308aa 0x183408680591041 0x10ec45d868d0dd6 0x2fc54786151046)) (q (w 0xe401984a90af6 0x2ec54a827514f2 0x2340818101000a 0x247e082813b082e) (w 0x87c19281e50489 0x7840f28324952f 0x2e40ae86149533 0x70c4f781370ea2))) (q (q (w 0x29e454b891f1532 0x1454a82750176 0x2340818101001e 0x4ec05f8417020a) (w 0x40209bc4a90b6e 0x4da30ac007000a 0x2a5413a4137851a 0x247e30a808d0206)) (q (w 0x4ec146813705de 0x7ca09bc105082e 0x250c4194a958a66 0x27bc53c829f105a) (w 0x23448f81030176 0x41430a8a7b0386 0x1b7c307810c9287 0x8041038683151e))))) (q (q (q (q (w 0x15d402c89ef0816 0x208417183f11392 0x10d422a80b91046 0x2a6441485d90b06) (w 0x2ec019803914f2 0x23448f81030202 0x105c09d8615017e 0x4ec09b8943020a)) (q (w 0x1dd205dc417051a 0x40e3b98771151a 0xd0c1108203048d 0x63453a8137868a) (w 0x13e43fd87e90bca 0x9d40da8569049e 0x247e335839085c7 0x1c0c34183e90dbe))) (q (q (w 0x9042ba80591502 0x20244f588190e9e 0xb6c16c8a0d1016 0xd141a1843508aa) (w 0x205c2f2818d0b06 0x1f9c14288151022 0xa1c14682e30f32 0x250e4d3839085c7)) (q (w 0x1c0c1f48a758816 0x90c1f8857500b2 0xd1c405880913d6 0x160c16b843508aa) (w 0x204440b85e511da 0x1e643f38285102a 0x273a546c287051a 0x2a3e23f850f0b0e)))) (q (q (q (w 0x20c41f8843b0aea 0x27bc49982e51046 0x26c40f981c10ea2 0x20a44178833002e) (w 0x207c3ce87e9105a 0x3c407b8319063a 0x524546830f0642 0xa1c05d810305c6)) (q (w 0x2a3205dc105051a 0x1fa2081c285031a 0x40c1878279049e 0x52614680bb05c6) (w 0x1a3437586810815 0xfc44f485750383 0x15ec25487f11176 0x160c400844108aa))) (q (q (w 0x1dc42f283110fde 0x93c3f48a730fee 0x102a171c27b04f2 0x1c0c0b18a8d9462) (w 0x23fc40c4a9b8486 0xd1c54ec5fd09b6 0x7cc50683271536 0x15a415384f90452)) (q (w 0x1dcc06588150f32 0x2a32153c3f1086a 0xa9c1a14a8d82ba 0x1d3c0cb82d914da) (w 0xfc42ba8059151a 0x1154405880913d6 0x17940658583086a 0x1f9c14288110ee6)))))) (q (q (q (q (q (w 0x2ec0a482e30f32 0x2a1205dc287051a 0xa1440681498bca 0xb8e5458278854f) (w 0x2a143f98a8b849e 0x259c3584a9f8bca 0x2a86276859f12cf 0x27bc551c29f05d9)) (q (w 0x5c54c8027015e 0x176407e80fb01ea 0x2a1413c827511ce 0x1e743f48825049e) (w 0x4142618a9f103e 0x2a7e1468287054e 0x5243f94aa58176 0x2340804aa78fd2))) (q (q (w 0x2832555c1051553 0x6341a28343043a 0x6cc01f82731556 0x2aae2f28a851106) (w 0x1a1c443847f080d 0x18a426d86cb0b6a 0x76c1a3875b06c2 0x6e41008a6d10fe)) (q (w 0x28340f989ef0412 0x2aac45a8223060e 0x1154436885d00b2 0x2a142c18883086a) (w 0x93c0d981c70bca 0x9c0e780169557 0x88c192829f13de 0x10c445a83ff095a)))) (q (q (q (w 0x113c40f81b3085e 0x27ba556ca850bb2 0x111c0864aaf804e 0x1b7c307882100b2) (w 0x57423f85a10dba 0x2bc41187510ae2 0xab42c3881f1266 0x3d400b8775155e)) (q (w 0x2ab405f803f01f6 0x239c2ec88311066 0x2aac40f8825150a 0x6cc14684c3154e) (w 0xffc2174aad954a 0x11fc4e74ab181ea 0x22ec47c84089567 0x164029870a91f3))) (q (q (w 0x2a062b88a80956b 0x21342b680930801 0x27bc506850b074a 0x229c5064401849e) (w 0x32c3c54ab785b6 0x56c26d810d0b6a 0x82445a8347061e 0x2e40e1808d0402)) (q (w 0x4145408ab7155e 0x29b42c18455086a 0x102a55cc5e5049e 0x1d7c55dc57506c2) (w 0x1b2c34386131572 0x71c02c81db0c52 0x6e41278a6d086a 0x11540e684ef0802))))) (q (q (q (q (w 0x6cc20b85e50b06 0x28d40864ab987e2 0x1dec55a80cb03b6 0xd1c187815b033e) (w 0x70c0468201116a 0x21945068aaf0172 0x10d40e381051572 0x10040dc824f14da)) (q (w 0x160c22a81cd09de 0x28d60d984170bca 0x56c08680cb0ef9 0x22d41a38613061e) (w 0x18a404682010d96 0x2abc0ed80b90386 0x21d442d8a0d00b2 0x29b420081b9146a))) (q (q (w 0x71c08281cd09de 0x10d412784170366 0x10062f2858308aa 0x143c2ba83f11565) (w 0x11543fe87f70fe2 0x1ffc2c38583086a 0x7cc16e82df0e9a 0x179418883071002)) (q (w 0xb743a64a358ff6 0x15d41f88a8d03e6 0x1fc402c8361054a 0x11543f7856d0fee) (w 0x6cc2c184ef086a 0x7ca536c7fb0bca 0x29b255cc2cd05ba 0x41409d8101012a)))) (q (q (q (w 0x173204ac0bf082e 0x15d45594a6d895e 0x1fdc3f8850f07de 0x10d422a87fd0ada) (w 0x20042c3858309de 0xa9416787ff14da 0x6341a2820303e6 0x179413b80950ee2)) (q (w 0x1fec55c874d146a 0x2a3a04ac4010366 0x1ffc400857507e2 0xb7c2e587f70fe2) (w 0x13cc21a84550ffa 0x15ac138858313e6 0x1d3404a85650ad2 0x6cc0e78a351572))) (q (q (w 0xa3420087fb0bca 0x9c64ec810c812b 0x1c0204ac1cd0129 0xd1c1c8824307d2) (w 0x1d3437581970cd2 0xfc445d8a8d0d1a 0x1fc402c83610aea 0x11543fe87ef0fee)) (q (w 0x15ec2548583086a 0x1dc440081f30196 0x17941878311060e 0xfc454642a58ff6) (w 0x1fdc3f883610aea 0x160c21a84550fde 0x1dc438080530196 0x65c0c6819f0e9a)))))))) (q (q (q (q (q (q (q (w 0x25431d82a50686 0x6cc14685e50802 0x27242ba840a80a7 0x245c3ba468d9052) (w 0x1b2c343868c951f 0xfc402c81db0c52 0x10d422a88231042 0x18a64f781b90b06)) (q (w 0x11fc4e7850f1051 0xfc42b881cf1456 0x20cc2c3882f103e 0x18a447388310bb2) (w 0x130c0e3828d0fd2 0x18a65528aad00a6 0x6cc559c1cf1265 0x10ec3144abd903e))) (q (q (w 0x14c3f48abd1046 0x18a61468aa5155a 0xb4c17281cd03e5 0x2b0641681b3157f) (w 0x281e23f8a070b41 0x15c42c381cf1456 0x2b0640f8ac11062 0xab414680530fd2)) (q (w 0x281a561c43b07e2 0x2b02503c5710b0e 0x32c5474ac1855a 0xc842e74a8f817e) (w 0x15d45468775095e 0x28ac27988291392 0x208402c8a8f039e 0xa1c56188330bb2)))) (q (q (q (w 0x14c3f4824f103e 0x2b0e21d83f1051a 0xa343f48abd1045 0x2ab402986291586) (w 0x281c3a74629954a 0xab416d82d91032 0x9440e18264955b 0x40c1934abd83ca)) (q (w 0x2e2561c287054e 0x2af45618343032e 0x18ec0e8800d000a 0x115440583f1155a) (w 0x4142db8583086a 0xa343f382a70366 0x2b0e14382850bca 0x2a6c3a78197068d))) (q (q (w 0x7cc3b980cb151a 0x27ac55e89390aea 0x1401f803b1022 0x20540d9863b03a2) (w 0x115440583f1086a 0xd1231dc5e50b06 0x206410e82230bfa 0x16431d82db141a)) (q (w 0x160c22a880b1012 0xa9c2f28ac31036 0x18a43f38285102a 0xa1c1468aa50366) (w 0x2a042fe8a7e8c53 0x1154404880b00b2 0x1d3c18a8583086a 0xb6c16c8a0d1032))))) (q (q (q (q (w 0x2054153881b0bca 0xa1c14687990fce 0x254555463b86e2 0x18ec127810505c6) (w 0x1045368100812b 0x9d413d856504ae 0xc44553841700a6 0x18ec04a88010bca)) (q (w 0x256314828d020a 0x185412b8041002d 0x14c0c6827504f6 0xc445538343082e) (w 0x4143ca88010bca 0x2543148355051a 0x2a2c2008aaa85c7 0xb8e1718401820a))) (q (q (w 0x58c1c78a250219 0x205c38180cb07d2 0xc2c18b82430ee6 0x16454e8343068e) (w 0x10d422a88091016 0xa9c40d85e50b06 0x2541718799102a 0x2563148371050e)) (q (w 0x108a171ca6f04c9 0x32c31dc66f1212 0x40c4f58773071a 0x2024405805907e2) (w 0xdc42c1843508aa 0x15ec14382a70bca 0x2062081c287054e 0x159426d85fd0b62)))) (q (q (q (w 0xfc455682e30686 0x1154404880b00b2 0x17940818583086a 0xa343cc87e7054e) (w 0x9e2081c5b7050e 0x40a171c0410086 0x100631480950802 0xfc42fec63b0719)) (q (w 0x29cc3fb87f106c2 0x160c029844108aa 0x2540818371154e 0xa3420085e50c52) (w 0x28d4152405380b2 0x14a081c30d0f2a 0x100455387ef0af6 0x17f2029c28d012a))) (q (q (w 0x208a04ac3f11392 0x1e7404a82a59266 0x1fa41278279017e 0xdc402c8441050a) (w 0x1fa412782e306aa 0x2aa204ac285051a 0x2542bd88330642 0x20841718105082e)) (q (w 0x1fa4127827904ea 0x25654f8285051a 0x14e314805309ea 0x2082200c6d50d8d) (w 0x1bac361854307d2 0x1c1425485b90dd2 0x464475819b0eea 0x150a2fec58708b2)))))) (q (q (q (q (q (w 0x1c141f482ef12aa 0xd402d882104f6 0x17f62c380eb0bfa 0x22e2314c6c30a85) (w 0x2a406f463b8952 0xb0c23f855c8cdf 0xd1c1868ab88abb 0x27842d248b9868a)) (q (w 0x1b543584909881a 0x24e64a284e68d63 0x102a4aac6930839 0x28961f889e90872) (w 0x200251ac0ef12bd 0x1fda536c81b04fe 0x2372537c81104fe 0x167a539c2c308fe))) (q (q (w 0xdc427c4a7f8a1e 0xe2c0e38a9b8a4a 0x15c1f481db0a82 0x172c27982748717) (w 0x143c55045418622 0x90c45c4a9d86c2 0x18f42ae4a9f83e6 0x13d413c455d8d0e)) (q (w 0x2a960778aa1885e 0x10840e380bf04f1 0x1b54312869103b6 0x189637486ef0dd6) (w 0x1164555c5e50b05 0x2b0e22c8582955b 0x1574562c6cb0d65 0x25e44e4875109da)))) (q (q (q (w 0x9e41fd81cf1046 0x15cc3ce881f154a 0x462563c0ef1052 0x135c00b8ac9803e) (w 0x95c217842d06fe 0x207c0778ac70ad6 0x2ac5264ac78f3a 0x2b240c9875114d6)) (q (w 0xfa41ad88c09597 0x137405e8705082a 0xdc08c81930336 0x73c2fe852509f2) (w 0x1e7440f8acb002e 0x143c2b982590b0e 0x116426188e71062 0x1764419857b1042))) (q (q (w 0x15ac2b48aad1586 0xd8441144dd84ae 0x208c53587508bfb 0x2584460c0ab12f2) (w 0x207c26e8acb81d6 0x176441985870f3a 0x130c56188e71062 0x230226ecaad1042)) (q (w 0x2b2a460c79d103e 0x2b363ce8acb903e 0x5c535809b1499 0x73c4bc88c10ea2) (w 0x209426e8acd04f2 0x6ec2878821158e 0x1e7440f84591052 0x20c42ec88330b0e))))) (q (q (q (q (w 0x2ab42618ac311ce 0x9e40e788d689bb 0x2a44b048c1849e 0x13743f488c112f3) (w 0x2ab4417879d103e 0x2566054895889bb 0x1dd4376863b104a 0x2b1e40f879d0cde)) (q (w 0x6e405685fd09d9 0x17f62cf82ad04ca 0x2b1c36f86af0dba 0x2b1e2c3850f0ade) (w 0x208c23f80a50ea1 0x15bc36e859d015a 0x10427c4acd9052 0x14fc29288d7007e))) (q (q (w 0x15a456686df0d8a 0x20843ce881f158e 0x2b1e2c388290a1e 0x1c140cd88b30231) (w 0x1b7c362854507d2 0x1e7440f8253159a 0x2b36414850f1042 0x66c08c80991165)) (q (w 0x1b8c35785fc959f 0x1b2436286cb0dbe 0x2b3c38283e90a8a 0x143c2c38ac7159a) (w 0x176441888330ade 0x1fa42c1882111ce 0x20bc26e880304fe 0x2ab440f879d1052)))) (q (q (q (w 0x19b226ec4c308b2 0xfa41c885450802 0x75c1c8440180ae 0x1b54357866d09da) (w 0x151436286c70dbe 0x1b2c343840a8bfb 0x102a336c5750d92 0xd12364c5750d06)) (q (w 0x28344768ac7843a 0x90c4764acd85ae 0x8aa568c343068e 0x23b4120822b80e6) (w 0x2b4416b8a0d159a 0x16f451b8420959b 0x1c7c31d84a90e52 0x1b7c34786ed159a))) (q (q (w 0x19b429f85250d92 0x1cf439185870af6 0xd1a336c50f07e2 0xc541858a0d0486) (w 0x19b43a186c994fa 0x1c8c20086f7033e 0x19b628783610e7a 0xd1a364c19f0d91)) (q (w 0xef426d8523040a 0xd1a51bc5af0b62 0x143410085b509b6 0x6e401384ed0386) (w 0x1ad451b856504ca 0xb6c20586890d4e 0xd842ba866d0e82 0x1cfc39983f10e72))))))) (q (q (q (q (q (q (w 0x10d422a88f50e6a 0x1c8c2618583150a 0x16f2336c5e50e7a 0x1b7c38f86ed0952) (w 0xd0c34182ef061e 0x10d423484db080a 0x2b4e2bd857507e2 0x143456ac94709d9)) (q (w 0x16443a18ad30b6a 0x10d439e8a370b0a 0x6ec2ba836107e2 0x143c56a4ad38e72) (w 0x15d40dd8ad30e82 0x1ccc1f8873906c2 0x115447a87350e7e 0x130c2c18a85086a))) (q (q (w 0x1ca433687270bca 0x2b4e336872704fe 0x156c31fc63f04b9 0x1acc34489a90d4e) (w 0x157423f86cb080a 0x9d2359c1bb06c2 0x15a41c546cb839a 0x19ac36282750dee)) (q (w 0xccc0e682410c4e 0x65c45c8ab90dbe 0x1acc276871d0d5e 0xab439e87230a1e) (w 0xe2e1b081bb0aea 0x1a2412486a70c7d 0xc340e6840b04ea 0x1d0416f82cf03e6)))) (q (q (q (w 0x15d40dd83610716 0x1cd439983f10e72 0x2a1421a845511ea 0x2b4c156873f0b06) (w 0x19b4393827f0e52 0x1c8c39e872b0bca 0xe2e02984c309ba 0x22ea31fc30703e5)) (q (w 0xc4413a466d930a 0x5c04688b495a7 0xd641d1899495af 0xfc0e8499586ae) (w 0x229a139c22304e6 0x7cc28585050b5e 0x2adc4f783470402 0x24f610f893c95b3))) (q (q (w 0x364254866d0c75 0x20fc4b0463b8afe 0x237c2a2466d81de 0xab44b948df8b3a) (w 0x27364e6840492c3 0x172a56dc3e90721 0x2b7618583450442 0x18ea2f8c5f10005)) (q (w 0x161c46f4adf8872 0x2b8e02b839095c3 0x2b961868ac704e9 0x14f2573c1cf04f1) (w 0x1b7c29383dd0d8a 0x11f423886af0726 0xd8428785f909da 0x8ec38744718ae2))))) (q (q (q (q (w 0x1abe2bd8a6488fb 0x2372574c29f0649 0xc7c18d48dd85f2 0x29a62c38a688637) (w 0x10e41b081c10841 0x9d20e0c57507e2 0x164418f85cb044a 0x22d4111827895d7)) (q (w 0x2bbe0f98aed849e 0x2ba2578ca991169 0x1c12574c8b515da 0x207c4bc4af38476) (w 0x8dc38b4979955a 0x15c446e4af58472 0x1de442a82bf08fe 0x2b446b87551076))) (q (q (w 0x3ac07385df014a 0x1de442c88d68ef3 0x160c2ec80eb12f2 0x20bc5678af28ef3) (w 0x25e6556881f09ba 0xd5c1ac89f11329 0x230645a88c1109a 0x177c2ec824f0ef2)) (q (w 0x2a433647798b06 0x17642ef88c10ef2 0x2082336c583049e 0x1dd4056882315be) (w 0x207c4ac88250cde 0x200c4bc88331062 0x2ab433685df0bb2 0xafc46e466f8b06)))) (q (q (q (w 0x2374523477988fe 0x37c2b8847f057e 0x294054892d0e9e 0x176440d880704b2) (w 0x177c33782831032 0xcc206fc5830cda 0x1d3c15f847f1302 0x23062b8815b0326)) (q (w 0x201c06f89591019 0x37e337866d0506 0xcc432fc6610cbd 0x281a4acc6f511bb) (w 0xfc415f88090872 0x964052892d0e9e 0xfec460880a92f3 0x135c523842d05f2))) (q (q (w 0xcc2460c587030e 0x1b7c523865b05f2 0x168421886dd095a 0x11fc01b82bf02e2) (w 0x24b446b874f0ae2 0x20344608119014a 0x37c567870312f2 0x206440b85870472)) (q (w 0x19bc14188071036 0x160c33685d90bbe 0xbbc13a40df84b2 0x87413d4171839a) (w 0x29944c284208cdb 0x19be2bd85870952 0x16d206fc45901bd 0x8ec39f48c18412)))))) (q (q (q (q (q (w 0xc4445a48d78dee 0x3f407a801692f3 0x26161f88ac09303 0x207c01f82a50876) (w 0x25604a80ba854b 0x1764419872b054a 0x2082152c0df0b06 0x1b7c307810d088e)) (q (w 0x11fc0ae85a10dba 0x208c05785710ea2 0x3ec49980170eea 0x234152882501fa) (w 0x1cac05f81d9055a 0x177c4188587103e 0xe2c2c185d91066 0x2ec41242a581be))) (q (q (w 0x5c01f80fd0082 0x1cac1528aaf011a 0x252152c81f01be 0x10d406f872b130a) (w 0x113c41284551046 0x2bac4cb4985854a 0x13cc2e74995849e 0x23408084af13e3)) (q (w 0x113c06f803f04e6 0x1cac04a85d9054a 0xa94227882501be 0xfc02080ba812b) (w 0x2614557808d002e 0x113c41280951066 0x37c395881f054a 0x22b205dcaab012b)))) (q (q (q (w 0x21da152c7190476 0x22124c2c70d0476 0x7345064a4788fa 0x113c22a8a5f1583) (w 0x93c06f80bb1516 0x29e41a040bb812a 0xe2c11680bb0bca 0x281a04ac09501be)) (q (w 0xec04040bb87e2 0x111c2fc403b806a 0x20a4410857108fe 0x62c01d89331046) (w 0x8b4417823b0e0a 0x20c41058a5f903e 0x265c50782d105da 0x9e445a8ae9053e))) (q (q (w 0x20b42db8aed049e 0x297c01d8a2a8417 0xc640c581f3040e 0x20c441688b5103e) (w 0x20bc11d87050bbe 0x1cac10582650b06 0x93c13c8aed03a6 0x37c1c5822d012a)) (q (w 0x28ae54c81c2941f 0x2abc2db88b5141e 0x254395820b04ca 0x93c06f838b03a6) (w 0x28ae2db8a2a941f 0x22436f83d9123d 0x272434680610d06 0x62c0f982070076))))) (q (q (q (q (w 0x8ec3828a2b0632 0x208c41083f1105e 0x10d42278455104a 0x82c5578265141e) (w 0xe2c0e981d9045a 0x22d441680df0e56 0x254576824f04f2 0x82e5188a8080c3)) (q (w 0x2a343a881cf1361 0xfc441489c90aea 0x10d422a8a8f1046 0x1dd45428583104a) (w 0x18441989170bb2 0x207c416827915da 0x37c1c581d90e56 0x18604a824f04ce))) (q (q (w 0x245e0ae80cb1461 0x21d443287871502 0x2adc39e87631106 0x1c2a48fc2d9141a) (w 0x1e224d8c8670476 0x43427680cb0a1e 0x1b7c353860f0d6a 0xd8420586830d12)) (q (w 0x1c4a307c3f10ae2 0x291a507c89b0476 0x235c4d88a0f0c1e 0x70c10485b5054a) (w 0x56c0cf84db130a 0x247c5578265068e 0x2bb421a8455061e 0x17945558a85116a)))) (q (q (q (w 0x8b4127809500c2 0x37c1c581d303b2 0x256142872a80c3 0xa960c688ed0689) (w 0x235c364863b0e85 0x160c21a84550e66 0xa9438f82db0e82 0x1cd4116873d05ae)) (q (w 0x235a307c5e5150a 0x183c1a3891f833e 0x183e2f2822d0e52 0xa9454089170ee5) (w 0xb6416b88190e9e 0x205a152c81505b6 0xd1c0cf87030476 0x11544058809054a))) (q (q (w 0x17941168583086a 0x2543078287054e 0x37c1c581d900c2 0x37c11c873e80c3) (w 0x1ce204ac061051e 0x12a457480bf0382 0x1c7c19485b70af6 0xa9e18f86ca854b)) (q (w 0x404307c03f04e9 0xb4404e831f15da 0x4fc45d4917849e 0x168409781410a9a) (w 0x1a3c370861b0662 0x1a1436f86d50cb6 0x57c23f8a870d06 0x1d042b889170e3a))))))))) (q (q (q (q (q (q (q (q (w 0x1cf41528743132a 0x23d421a8417012a 0x115439983f10986 0xab414187290b06) (w 0x37c030828f0e3e 0xa9618e86ca8283 0x186e127873d132e 0x9d2342c5711539)) (q (w 0xc84257891793e2 0x1c724d8c7290e86 0xb443a089f1940e 0xab439e831d132e) (w 0x27c651c89f0941f 0x9d407b861b0e82 0x5044d88a0f137a 0x1cf43978259055a))) (q (q (w 0x10d422a873307e2 0xa0c394824f0b06 0x506030828f01be 0x2bc413a803f15ad) (w 0xca42db81c31532 0x93c4f78aaf0e5e 0x8241de85228c37 0x186c3a1892111fe)) (q (w 0x2b5230dc9ef0e7a 0x15c439c850f06c2 0xfc421a861b0e82 0x1cfc2c184550e66) (w 0x130c47a89ef0372 0xa0c39481410b06 0x186e06f8061051e 0x23fe07880f7002d)))) (q (q (q (w 0xdd42f580510005 0x19dc36981c703b6 0x12942538393070e 0x16f42dd85110a72) (w 0x1bb435a858509da 0x1a9c2b686270cd6 0x1a2404580930dbe 0x13bc20580170d06)) (q (w 0x1ce41b08575039e 0x23fc45a827905de 0x6e430d89b10af6 0x1cfc0a08aaf13de) (w 0x115447a873307e2 0x1cbc2618583086a 0x93c390873b0e5a 0xa3c06f82830e52))) (q (q (w 0x22ea0a0c09500c2 0x2cc39945eb8872 0x2fc0af871d0bd6 0xca41568ae90662) (w 0x1c7c25482f90af6 0xe0c205461b8e86 0x10e42b8841d0c4a 0x1ba4375868107e2)) (q (w 0x189637786d50d22 0x2cc38e815f135d 0x27bc0dc86250e66 0x1b5432c86910c36) (w 0x299437486ef0dd6 0x93c38f82f90952 0x186e3a185870af6 0x26f413a80f713e1))))) (q (q (q (q (w 0x9641f88439141e 0x1ca4127873d0e5e 0x3dc4994625855a 0x2acc13c46278e5e) (w 0x1ccc313824f0e5e 0x18963a187290c4a 0x24cc4d986850e65 0x6e413c8739039e)) (q (w 0x189455789ef11fe 0x1cfc2c387310c36 0x17642ef87430e82 0x1ca4127872f0282) (w 0x18414780df0506 0x57c1984141812a 0x2bc32d871d02bf 0x15c42cf86dd0dbe))) (q (q (w 0x24cc399461b8a1e 0x3d400b87390c36 0xca41568ae901fa 0x1c7c17c85870e5e) (w 0x2af4192461b8e86 0x2abc4c08aed116a 0x176439783290c36 0x2a1439f85df0e82)) (q (w 0x189627a84308c37 0x186c07d84ad04f2 0x2540a08735089e 0xa3c1418729049e) (w 0x1e72030c0df00c2 0x1e6204ac061155a 0x25439182871516 0x25603081b30f3a)))) (q (q (q (w 0x160c05285df05d9 0xa3c391845904ca 0x6c40f780950652 0x18603081e3036a) (w 0x5a04ac22113ad 0xb3c0f940df806a 0xdc00b414185be 0x186e2b58257085e)) (q (w 0x37e08c8ac901bd 0x2a1a313c2050b5d 0x88451d46598af2 0x15942e546778282) (w 0xc3433683448d07 0x1a261f888f88cdb 0x37a348c57314e5 0x1a9e13b827b04ae))) (q (q (w 0x172a36ac52509f1 0x8ec41746e989e6 0xa2426e870511f3 0x161c4ac8a6491ff) (w 0x2bd415f857b05f2 0x1dc43a687ff1002 0x17642ef88ff0fd2 0x64c0cd819d1586)) (q (w 0x23fe030815b030e 0x187a499c5870d09 0x25cc45b461f8cc2 0xfc415f8a0692b3) (w 0x39c337877092e7 0x143c2fe466f817e 0x1fbc2b887f713d2 0x25c459870107d2)))))) (q (q (q (q (q (w 0x25cc3a6866f0232 0x1ff411c87ef0872 0x1fa43f687ff1002 0x179447f845900c2) (w 0xfc456185df0bb2 0x11c415989368bfb 0x10e441485870d0a 0x74c11782331042)) (q (w 0x20ac4188833105e 0xa2426e879b103a 0x177c2ec85e50bfa 0x26c45944719586) (w 0x1c0407388eb0bfb 0x151435783e90ee2 0x19be3f686c50dda 0x167c357c2bf0c15))) (q (q (w 0x143c33786df0dba 0x1fdc2c387f10ade 0x20043fe82390fde 0x116403087e90ffe) (w 0x2b0c2ef85d90bca 0x17f408c466f88e2 0x8ec38288211596 0x20c4419882f0b0e)) (q (w 0xa2452684dd103e 0x17642ef84710cde 0x116447f8ac30bca 0x17f627a895088e3) (w 0x1164337c431085a 0x13dc4f946dd81de 0x9e406f80931562 0x2b24353861b1532)))) (q (q (q (w 0x1b7425684d70232 0x1fcc0778a850bb2 0x116403087ed0ff6 0x1a1441440df88e2) (w 0x26c3a88a4d0586 0x1c144598821012e 0x20bc08c85870476 0x177c26b88331062)) (q (w 0x2a1436e81d30bb2 0x292c26e881f01de 0x11c422c80df0512 0x1fa206fc4591556) (w 0x1f9c14184591556 0x200a238c06101be 0x9fc06f8289155a 0x8ec3fe40df88e2))) (q (q (w 0x1fa4029819f0e02 0xd12238c061051e 0x8b414387e70206 0xa3c3f485e500a6) (w 0x11c403080df0e4e 0x2a9c03080df0e4e 0x18406f8727051e 0x1cac48f838a80a7)) (q (w 0x37c029828d0512 0x50434887408207 0xc3438e87430e3e 0x22e41778311061e) (w 0x1cf40818345068e 0x2a44399838b045a 0x1cac2f2827f0e52 0x14c06f828d0512))))) (q (q (q (q (w 0x40c54287348207 0xa24146872b0bca 0x1c8a029c0df00a6 0xa24146879d155a) (w 0x14e03080530f2a 0x243a030c58714c9 0x40e12780df81ce 0xe2e43483611139)) (q (w 0x70a238c4a9116d 0x9ca012c025040e 0x6c401242078366 0x9ce2858598804b) (w 0xdb21c0c3550701 0xd4c1b7436d86a6 0x7460d981d086df 0x148a26ec5070a6d))) (q (q (w 0x6c40e144f78a0a 0x7160d881c48387 0x1482291c1b11279 0x13f428f452189fa) (w 0x7260d581c88a3f 0xdda1b5c34b06d5 0x13fc2974377869a 0x14b627f852c8a5f)) (q (w 0x258a271c50109c5 0x15f449145378f8e 0x186e2bb89a88b33 0x2a1a342c44913f9) (w 0x15ec03046918ae2 0x15762b8855c80c3 0x11c2172c2e51479 0x7bc55e44718af6)))) (q (q (q (w 0x1b7621b8a508d4f 0x2ea364c5dd0d91 0x62456840bb8876 0x22ce2b788d08dbf) (w 0xf222fcc56f0bf1 0x110c50b43c9894e 0x23ae23d8a5291a3 0x100247fc571139d)) (q (w 0xcec33b44018476 0x247e0c48acc8cef 0x2a7a359c5730d65 0x178c51b4923832a) (w 0x17be2f78002926f 0x77a001c5e90005 0x18bc0ef45e98c5a 0x18b6339839283bf))) (q (q (w 0xe4a317c6750725 0x19ec1c946738cf2 0xe4e33e83928ceb 0x117a1e5c67f0795) (w 0x1aac271445f8d32 0x157e368855e89c7 0x117a1e5c6eb0795 0x198430e445f8dd6)) (q (w 0x182633086088c3b 0x18b22f4c6d70bd1 0x1b64001462d8dae 0x77e36c81de8007) (w 0x191a317c6d90c5d 0x1b4c33146478da6 0x198e36986668cc3 0x180a333c6bf0ce5))))))) (q (q (q (q (q (q (w 0x1a6c30346038d36 0x17be34d85ee8c0f 0x193a339c69b0ce9 0x195c310464f8cae) (w 0x18e632b86388c43 0x5a325c6570c95 0xe7400b4657909a 0xd5e1ab8016873b)) (q (w 0x5a1a9c353002d 0x212c00b46758f3e 0xd261a480168cf3 0x5a1aac355002d) (w 0xe5c00b435986b2 0xe8e1d18016872f 0x5a33dc7d1002d 0x20dc00b467d908e))) (q (q (w 0x1a6641d80168cff 0x5a34dc81f002d 0x216400b46ab90aa 0x1b4642880168d7f) (w 0x5a369c83f002d 0x1cbc00b46d7900e 0x1bae42180168db3 0x5a397c7ed002d)) (q (w 0x1d5400b47098e12 0x5600a83a6802f 0xe9a005c00b074d 0x1eec32b40118022) (w 0x195e0d38674874f 0xd2233ac7b90cf1 0x6dc1ac43498f42 0x138e0d784e286b3)))) (q (q (q (w 0x19f233cc7910cf5 0x1e9433f467b8f6a 0x1a663d486988cfb 0x1aaa34dc79d0d35) (w 0x1f1c35f46ab8f86 0x1b463df86d08d7f 0x1b5a369c7ad0da5 0x1c8c36c46d78f32)) (q (w 0x1bae3d886ea8db3 0x1c22397c7950e5d 0x1d2400b46fd8dfa 0x1c264dd827a802f) (w 0xf222fdc4370bf5 0x5ac4d643c98af6 0x19de19986768eab 0x13b2359c2c30d65))) (q (q (w 0x15bc53f479f8376 0x13dc10685b08fa3 0x26c05586788fdb 0xfe41ba85ec900f) (w 0x21aa40fc421083e 0x16b241bc89f06c2 0x38433c47ed8fda 0x80c04a483b81d6)) (q (w 0x2561a185cd0b9e 0x13a241fc317068a 0xc541a24843958a 0x18fa423c1410cee) (w 0xd1c1a182410486 0x90418683448c7f 0xd0a425c63f0282 0x11244e8484d908e))))) (q (q (q (q (w 0x20242ac17910a3 0x99242cc21f044e 0x1a9c128893d804e 0x87c4b1c1f30d4f) (w 0x25ce1a3834305ca 0x232427485550b39 0x264a4c0c56f117e 0xe424c9c3f507e6)) (q (w 0x28041c849a987ca 0x26be4888406935b 0x24ea4d8c4930865 0x24ee2da85b1040a) (w 0x17324d9c44b0b05 0xb6c4b949bb8b22 0x9c10481c292e7 0x16d42d8856504ca))) (q (q (w 0x90c12081f2804f 0x30e06185ec937b 0xe4a4e7c497129d 0x117a1efc3df07c6) (w 0x158c21749d18b1a 0x20543cc89bc93e3 0x1a9c4de47998e06 0x19cc35d852093e7)) (q (w 0x11cc24f83928a43 0xf7e1ef84d1099e 0x125c4e789050995 0xc3c13b46bb88d6) (w 0x93c500c0fb13fb 0x283e2358404940f 0x285e23584970995 0x28ae40d83170ee5)))) (q (q (q (w 0x28ac18783110f19 0x236445e84089457 0x132c34f869d1222 0x28de2ca85b09463) (w 0x26ea1efca1707bd 0x285e2eb84b9062e 0x28e618084a30b81 0x1a6a51ec3bd0b61)) (q (w 0x291e0058011002a 0x149c2c784731261 0x273c2e085bd098e 0x1641b0839094a3) (w 0x297e2eb89ba94a7 0x1342532c30f067d 0xbf42de43e387c6 0x6bc27487b285fb))) (q (q (w 0x3340614a738352 0x29e60dc89ee8187 0x2114429850f09cd 0x229253fc34b06a2) (w 0x2a0627e85030b3e 0x21c4543c5870fa1 0x19341634a8b90f2 0x1674281829b0bd2)) (q (w 0x162c2d0429b8b4e 0xf9450a42c7856a 0xd2c202464d8892 0x175c4904a8d869e) (w 0x18b435c851e951f 0xc741154a9d89fa 0x2a7e28084e88457 0x2a9e0d988ab157d)))))) (q (q (q (q (q (w 0x2ace07e80f50d55 0x264a31cc6390725 0x2a34204840706ce 0xb6c16c8766957b) (w 0x140c27f85b8957f 0x84c10a81469587 0x84e27e8a9e828f 0x85628e81f90b3d)) (q (w 0xe3a504ca090b3d 0xf9c1c84a9f87b6 0x54008867a9597 0x2d43554acd8016) (w 0xb6c3e18ab6959f 0x2b4617785bc956f 0x291a56ac4930861 0xdc456a4a47905a))) (q (q (w 0x13f428084e695ab 0x2c00886d295af 0xe4256fc883002a 0x2bc626789899312) (w 0x94044803b0041 0x262e4c584d08043 0x16fa4b1c99712c5 0x139a2dfc5c10a9a)) (q (w 0x128c45845c192ce 0x2abc0e14af38f16 0x161c4cf41c393de 0x2a640e14af58946) (w 0x19ca574c8b515d2 0x282a57bc49f092e 0x28c257cc49f092e 0xfcc5074afb88ee)))) (q (q (q (w 0x2bf607d890e941f 0x26ea57fc5d31241 0x11a42fa4b018ba6 0x164457f85b10a1a) (w 0x2c1628785449607 0xfb2583c36115e1 0x8a45064b09879a 0x62436f891f14fa)) (q (w 0x2c2e23a84ca923f 0x22aa586c47b0995 0x992587c50b0b92 0x2c3a588c1b50362) (w 0x4d405c4b0f8a0e 0xc2c29985ce9627 0x7ca58ac2d7141a 0xd0429985650c2e))) (q (q (w 0x2c5658a85cf0b9a 0x10ba58bc4a315f5 0x2c6e07c8b1986fe 0x131a58ec69f0991) (w 0x143c2fa49899312 0x5a58fc57508ea 0x266a590c0b3016a 0x22fc2734b238b0e)) (q (w 0x2c0e2ba8b02964b 0x2c9e3a482d91621 0x2ca62a28a130999 0x2c82595c5890b39) (w 0x244c2034b218142 0x8de11b88f8965b 0x10ac1ac85c30ad9 0x244c20445c39562))))) (q (q (q (q (w 0x2e2597c4cb11f3 0x2bfa598c9ef05ce 0xffc1ab4a3d947a 0x132c48285b89667) (w 0x2cd62c385b8920b 0x70a57ec24f15f9 0x8244f74b37932a 0x16444ca8b370b5e)) (q (w 0x11d42fc4b378ba6 0x2b2e02a8aca9673 0xf061c383c1099d 0x1f5459dc0b30e95) (w 0xf061ed83c0967b 0x15bc1af851b09cd 0x2d065468838967f 0x20d21ddc3bb06d9))) (q (q (w 0x2d0e1a6834b070e 0x160a5a2c2b90b3d 0x27b42024b4788a6 0x22ec3478b499222) (w 0xe642474b4b87e2 0x12743b7448f8922 0x5dc1f384ce8923 0xc7452787cc969b)) (q (w 0x177c2c143138626 0x1f44196853e949f 0x1de43f24b4f8a1e 0x2d462ef85d90fc6) (w 0x29c25a9c5d90b05 0x14fa538c50f0b0e 0xc9413b4b558a4a 0x2d5e127859515da)))) (q (q (q (w 0x2645acc0350cf1 0x114413c80a90232 0x93c13c4b5b849e 0x2d7e22c8a4e96bb) (w 0x201a426c3111099 0xfec08c842f006e 0x1de43eb4b6181de 0x15c45a98a850fca)) (q (w 0x1dbc5af87e308b2 0x1f340c9874b030e 0x2a443ea4779833a 0x1f443ed47798ef2) (w 0x8f4198865b1192 0x1f943f0858705f2 0x1f3415f87790bb2 0x6743b7874b0dfe))) (q (q (w 0x56c0c381930336 0x16620c3cb5f0fc6 0xdc3e584310926 0x1f5c076811916b6) (w 0x1b8446c891911aa 0xafc23f89c30db6 0x2a42b8874b0cf2 0x1f2449380a50132)) (q (w 0x1f6a0cdc7e50b0e 0x2d4c0cd45998a1e 0x29ac3eb419b88b2 0x1f5404b8ab10e96) (w 0xd4403867909ea 0x29c232dc83b04f2 0x1de627c87db0a4a 0x1de246aca110a85)))))))) (q (q (q (q (q (q (q (w 0xbbc11e87d70af6 0xdc13d86ff085e 0x95c33c803500b6 0x1f8432d85690ad6) (w 0x11645a987e50b0e 0x116441d81191076 0x143c504465b8336 0x1f545a885828ef3)) (q (w 0x1dbc05180ab0e96 0x2b2407780e70fae 0x9f42b987cb0cb6 0x1f8c3e984590336) (w 0x24220c3c18716be 0x1f320cdc5550ab2 0x10320c3c187155a 0x139c2ab86b5129a))) (q (q (w 0x66e2b7819b0b4a 0x9ec32dc25716b1 0x3bc484cac904ee 0x2d4622c8b5294e3) (w 0x5525adc64104b9 0x4bc266811b0926 0x1f4c37f817307ce 0x39408c803100b6)) (q (w 0x236435288c70ede 0x1b9c36d86e50c3a 0x46e23d85870b42 0x46a5b1c5db0b05) (w 0x1bfa08dc5730586 0x11c02d838f07ce 0x2d9e2f0858296cb 0x1f9408d8b698fc6)))) (q (q (q (w 0x1f6413e87cd16c6 0x29c3a58807030e 0x46401a827896d7 0x2db640380ab1076) (w 0x1a7446c86d50b7d 0x1b5624d843d099e 0x127432e823d0fc1 0x242c3e6876f056e)) (q (w 0xf9c36a87e50622 0x1bfc21e82ef02e6 0x16c01b87d304f6 0x1f5c08c8569006a) (w 0x1f2c5b0883b16da 0x2ac0c387d916d6 0x2d86053874b100e 0xfac2d088cb0999))) (q (q (w 0x1f842b985870586 0x1f943a586ff0fc6 0x2d8c0c881990bc2 0x2d8c3e648cb82b6) (w 0x1f2c251827d0fca 0x10b407480ef0ede 0x124c0c387d907f6 0x15dc15c877896d7)) (q (w 0x132c48184208ef3 0x87c58480829207 0x694192839900d6 0x17140a784bf1532) (w 0x10c01e825504f6 0x10bc21682e306f6 0x24c41b98a42807b 0xecc0ff82f5027e))))) (q (q (q (q (w 0xf9421e8b290cba 0x7400d8af0827f 0x1f8c2e983248037 0x1de40a6822704aa) (w 0x1f6c022827b04f2 0x1f341c38371039e 0x8c411a8632803b 0x48408e813f0bde)) (q (w 0x10f41f2801b023e 0xbbc0e7827a8037 0x1bfc11e865d023b 0xf9400d876f0306) (w 0xac3ee87cf0f1e 0x4bc3f0815b087a 0x132c354861d0262 0x1f4c15b815b087a))) (q (q (w 0x9f43e5803d0fae 0x61c3ec88cb0f9a 0x2ac5b0810f022a 0x6e053874b100e) (w 0x1f2c08fc1cf12a1 0x232c00d87cd04fa 0x43c0c387d90b06 0x242a00dc80716c2)) (q (w 0x1f3413e87cb039e 0x291424e8b630ede 0x61c3ec8b6b0fae 0x4fe4038b61021e) (w 0x7201ec3fb0079 0x1a8445f88c9130e 0x1054267835b0d3e 0x1f4c4a8843d07ca)))) (q (q (q (w 0x1f8401e87d7039e 0x56c3ec85830bc2 0x9f45b387cc803b 0x11ec3f1801d0f96) (w 0x61c3ec801b08d2 0x2ac5b0810f022a 0x4fc053874b100e 0x1f5c077842c8037)) (q (w 0x23aa00ec493093a 0x1bb2087c4a30b0e 0xb0c45b8587133a 0x155c4cf411588f6) (w 0x24442bc86590586 0x4fe23a84cb0d3e 0x5360778a710231 0x5340d2c9d30fad))) (q (q (w 0x19641f7801c83ff 0x6440c2874b0ede 0x7fe23a857903fe 0x2132118c4910fad) (w 0x175c51d42358bae 0x464564865a85eb 0x1dbc073890f1216 0xdee3eb8a45093a)) (q (w 0x1d2a1d9c9090231 0x39c3b781610146 0x56c1d984919076 0x10dc2bd89028cb7) (w 0x3bc3eb8a4507e2 0x7fa3bcc7e5017e 0xecc34f88cb1222 0x1f843ee87cf07be)))))) (q (q (q (q (q (w 0x11d43bc87e50b06 0x232a0ffc65b16c6 0x1f5c0a6842d0926 0x9dc2b581ff086e) (w 0x196c23a85830ef2 0xa4c3258b6916c6 0x1f540c387d9020a 0x53619482670036)) (q (w 0x7fe23a85791461 0x7fc49181690dfd 0x1f7c4be810f0e96 0xbbc00d87d50f22) (w 0x1dbc2518307061a 0x1f645b387e3061e 0x53418887e5030e 0x196e04b86788767))) (q (q (w 0x46456486ff00b6 0x7fc3a5849102d2 0xbbc00d87d5021e 0x1f8c187876f0946) (w 0x1f940c387d916ce 0x5341d983390622 0x6c0c387d912fa 0x7fe57d874a829b)) (q (w 0x102a1d9c3e50fc1 0xecc267449193da 0xae44f247798886 0x1242403c57908ea) (w 0x174c3f282f9117a 0x15e440387e30b06 0x1a7c46489110886 0x5ac3bc869d11b2)))) (q (q (q (w 0x61c3ec801b0faa 0x169a248c14d0f9a 0x12443e9477993ee 0x3bc4a8842e8923) (w 0x3bc2fe8430900f 0x124c24e801d0fae 0x760c387d90922 0x53c5648b590231)) (q (w 0x2ac4217856b14ce 0x124607384f50862 0x2b2408c80370cf1 0x9ec2168257029e) (w 0x1244403895104f2 0x2d9433c449181ce 0x288c56481190fa6 0x10743a5869302fe))) (q (q (w 0x10dc1f880e70bf6 0x5fc0ff45fb8af6 0x1b520ffc57902b6 0x1f4c37f83e702f6) (w 0x2b2408c867900b6 0xbbc2fd837103fe 0x1f94522856904ae 0x39c485827904f6)) (q (w 0x5ee24887d7086e 0x5d41778a310fc9 0x1d2c533890f08ee 0xd433c80970122) (w 0x39c1bd8ac90232 0x1f4a048c7d7086e 0x1d2c37f86dd07ce 0x2440ad817f0306))))) (q (q (q (q (w 0x1dbc24887d702f6 0x1f640a687cd003a 0x6c3ea8579030e 0x2465b18a44803b) (w 0x236421082690b79 0x10220a6c57f1186 0x161c0a6817b8d02 0x10dc1f8857908ea)) (q (w 0x2d8c3f28b6903ff 0x1f6413e87cd0122 0x1f5c00d87d5030e 0x1512048c01d0f96) (w 0x1bfc116826987d6 0x1e443ef8a83068e 0xb7456e8ab886f7 0x10bc01b865a8923))) (q (q (w 0x64407488ef1592 0x1f4c4be8a1a8bf7 0xffc21783710fb6 0x3a408d8ac90cf2) (w 0x261c463876f030a 0x168436d86e111b2 0x1f5423a85790586 0x176c3f285870fc2)) (q (w 0x46e5b387e30b06 0x1a7c2188493098d 0x10241ab8911006e 0x23bc56483ef07fe) (w 0x26dc3b780e90bf6 0x1e443e9897d07ca 0x1d2c0c887d508ea 0x176c3f287e10236)))) (q (q (q (w 0x2445b387e30b06 0x743e5827d0f9a 0x1f6400d87d50af2 0xd843e9401b830e) (w 0x127421687d6803b 0x2943e440918926 0xffc3eb411b8036 0x4622fdc49d0122)) (q (w 0x17f602d818301ca 0xd8459683b309a1 0x11dc3ea87d312fa 0x46c3a587db02ea) (w 0x196e3ea81870fb2 0x17f405480990cf1 0x150c50984d08dab 0x7600e87da9077))) (q (q (w 0x1f5c1ab82e30861 0x124c24e80910bf6 0x1b5437f40918f22 0x17ee0b081730ede) (w 0xab416d89c30fc5 0x2bdc29489048dab 0x167416285150c62 0x1a7c46482c70b42)) (q (w 0xb1e2c3847707be 0x1a7c2a889110811 0x1f3c3c783df058e 0x1f842b884770fba) (w 0x25f45b187e50bf6 0x191c5b487cd0faa 0x1f3414a86490c96 0x41408d874b0cb6))))))) (q (q (q (w 0x6c3e481870fb2 0x1e41f680828237 0x1f24056811a80f3 0x27142d3401b8036) (w 0xa56170874a8237 0xf0c294858f1261 0x236420e85bf0b7a 0x24ec45c43c39186)) (q (w 0x1e443ef830d0bc2 0xd0a1efc2e10322 0x6441ef85158bc2 0x64428a43df85c2) (w 0x163c2de451585c2 0x19143eb81df0af6 0x16fc294829308a6 0x7d4263869d11b2))) (q (w 0x1dbc0f987e50946 0xc3c18683070622 0xf7c234851505de 0x1e443ee878f0fbe) (w 0xca400d8435020a 0x1f643e983e504ce 0x1df830e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019703812),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(13,14496768040),(14,5704818728),(16,62870636626066521065717905),(18,1351821),(19,1153060607593250997),(29,6494006103054195196039),(30,23477868027129555896144761539579971186864231080068),(41,1843241),(48,14093884498192089227295),(60,37222562563488731870090712780182192262),(72,4381453614245872851354813999677471),(74,633902377326338801278846779552),(93,38388006850642804537008153),(97,119988322814686348131360772),(110,118476722705714804257079302),(111,1148518522240098457),(129,1148518522441425049),(135,38388006895680449608409117),(138,2576175540341175249067532026814493),(141,2535588435190149223542019976560672),(142,100615381377087),(143,116010758881415),(155,9445809432165856051344),(159,309514329740854972839673200669),(160,9335106449725394895010),(163,86441664311034065799340054),(164,15101255873),(166,1022576860345925812277427716151),(175,96716463925156081685487645),(184,100617260752959),(189,15200639584876886663250),(195,15100747816),(205,940872212773703600151911235644),(210,102766590396175167754248232),(224,35667038344320649416744982),(225,103366375415980),(226,12080947332),(228,1324087980348203014),(232,100067236438150),(239,76471679358082800927252520),(255,314474552489441283485173473333),(259,12819161239),(261,20770972501611691063811037271670571016),(265,1603345246199783460),(266,114852565098911131976998957),(277,71937838568131166416920721),(280,963857188186218536),(282,77078356106882334879662240),(283,105556404936721),(308,13577312604388260708369),(312,15975276702193544249352),(313,1144052860663316666),(322,12886392857),(330,1139516821280718876),(333,517249969260287540654578205189242106429468),(338,100617260753055),(339,140200014921903),(355,20490943003412310788429307174529298574124978180267765657763869),(360,8633927506343123763357),(362,9335106447525364908189),(369,109413689344135),(370,1153060604975915181),(378,1148557009173881022),(382,115457101795695840444506143),(389,9408893426020367302818),(393,860283746765938728),(397,9408893424920318804130),(420,80273342496835),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(437,11953940561512800755716),(438,13691822212),(439,14228693124),(443,1468220762757849094),(445,61149680734372422624240411110284206120),(448,117661570228358),(452,227807566732848313060968398856),(453,138546787295301),(457,15053020595190753755202),(459,923326993851793540),(462,932334193106534532),(465,986377388634980484),(467,129202415255684),(473,53331750363176),(477,15906414724),(480,871608923153180823623779778592),(481,2531777676972748910353812396277695066994422363388094283810),(484,115465033918149040544538639),(485,124825649582289029129879566),(497,106389641527147773028835360),(512,34156139297190099395354641),(515,1531274456747122756),(519,287231408959931151598462992416),(527,12617996333166656798742),(530,12618009843414641926169),(559,124826092304153396034289690),(568,14093884498192089202719),(574,7895855044022208176169),(583,1135030266232471708),(584,5192928283521360843910157176144029),(622,139654017433774),(625,224307083763778),(635,15906472108),(655,13429788193594314162220),(656,2515288693821595319438654726225964),(657,1053947328648847525),(662,1648379043718479918),(663,1648386740299874350),(667,9371635123209427206198),(672,9445881521096176885938),(686,128150748948012475185659933),(687,129359564235807841105625138),(716,68727060930600),(735,1720444884026638398),(736,14056941461103860006980),(737,42706621913894438075605797736637579396),(744,1148548761762906291),(756,14352044302795457003554),(757,103367511432038389325045782),(758,14647012050793696116740),(759,14942159955973048942596),(760,15089733908562725355524),(761,13134604257418382303300),(762,1032477055597727607579004805188),(763,2535588430354113872149584139403300),(764,309519165702405864438230491172),(766,972864940955279495),(767,124826092412252981700476978),(769,3318029),(771,3318031),(772,3547409),(773,84118277095452),(775,855784546460950663),(776,2892057),(778,963857191877664901),(779,846776247694794925),(781,13134536697924198768681),(782,3547421),(783,3547423),(784,3350817),(786,999917878961823894),(787,9445872513896586551469),(788,1855545176266244144),(789,3547433),(790,14352044320389790793794),(791,14499618272979467206722),(792,14610298719827390726178),(793,14905446625006743552034),(794,15089914065743839068194),(796,11252991316006586122306),(797,38388006855147505353941023),(799,633896029395852146353091379345),(800,3547445),(803,3252537),(805,3350841),(806,279807093454708258715686141977),(807,3350845),(811,80273342496803),(812,102763306749625409194074141),(814,1967626490880917485956264448360480),(815,3547457),(816,3252549),(817,3252551),(819,14794766178158820032578),(822,9445602261084432236694),(823,999917878961954966),(824,3514697),(825,14942340130748496445506),(826,80273342496875),(827,77078356106882335282438306),(828,80273342496808),(829,80273342496868),(830,80273342496840),(831,729663412976517192),(833,1153061708312854707),(834,99136086609449551411879961),(836,292188911588520834529724375062),(838,12544650709635166781504),(840,12544348968460132958237),(842,3514711),(844,954843394345042004),(845,864771401797632064),(850,3514721),(851,12617998517),(853,1134987379439861884),(855,5645266682692395049012),(856,3449189),(857,2535551290943898797158613677056029),(861,314472436869243447634991497248),(863,1143994578694602878),(868,77077655090075137136148625),(869,104465887019183),(871,3121461),(872,80273342496880),(873,963850593599782998),(874,940892767501369896002552299560),(875,819735405523927094),(876,684627416702812184),(878,29319661241973535297241117),(879,77379886400860856299806865),(884,1153061709118161063),(885,1008886589873487968),(894,657604719426961424),(900,1053946778691666070),(919,810728206269186100),(938,314473646569853334957396074527),(956,114852565071881287271677992),(972,7121280982050014674960),(975,107598678076771386821877801),(1000,14020088513050473963580),(1014,1153060609606779084),(1027,7969961822626344386713),(1039,540425225560827177691266369660657860788228),(1051,139646433140805),(1053,279807697917618074278758318112),(1055,77380661294719090073796767),(1057,15680254939590300549156),(1059,633902378470221583083633918112),(1061,633901773306150847883991318673),(1064,106389641527147772021833753),(1066,106389641527147772022104089),(1068,7047444454062500708488),(1113,309521885785522518650746675232),(1114,104465887043734),(1115,14093884498194169839678),(1116,633896029395829624506663829661),(1117,103367511432038939215175702),(1118,1720444882952806462),(1119,3416421),(1120,9445872497403912102053),(1121,3383639),(1122,2810185),(1123,14093884498192760234015),(1124,3416445),(1126,13023964333070359560284),(1127,2535603292888878138225496202870816),(1128,279804977834523939713378205728),(1129,140204713017564),(1130,1914091971422060592),(1131,684626311486185496),(1132,3383679),(1133,3137917),(1134,15975173135897138167840),(1135,309521886338996906152921006128),(1136,309521886338996907253506474064),(1137,71334740609271974425264152),(1138,8707854093673433104436),(1139,141304223498304),(1140,141295566454848),(1142,8633945526239057166495),(1143,7969862721992052097160),(1144,119307279958088),(1145,119302649348120),(1146,119303454654488),(1147,1148557007965921468),(1148,13023923784179159572562),(1149,141304357945408),(1150,141295700901952),(1151,37783433354950490037330002),(1152,1148557007965921461),(1153,2393564522011669832017055712542742),(1154,2576168112700718175857000131002400),(1155,14130642861308324216864),(1157,1148518521434792086),(1158,13134604253568883523620),(1159,1148518522240098454),(1160,3416405),(1161,2892117),(1162,240188780772717486580787871776),(1163,9445881505702812770482),(1164,3449173),(1165,14093884494345342271571),(1166,9445872513898734166197),(1167,77379886400857008009109649),(1168,1153061709319864508),(1169,5192876272810746995954826945470609),(1170,65287639638491245748404252),(1171,84118277095464),(1172,84118277259316),(1173,1724940787072499760),(1174,819739250458542132),(1175,1143998426448035892),(1176,2150158270771006118241827568320546),(1177,314474553079768617940953825316),(1178,9445881489758954447001),(1179,76473782516628172502999228),(1180,12581201935207095877700),(1181,633901773306272447823716139170),(1182,103366241173637),(1183,2793781),(1184,119307279974472),(1185,12581075819022487420936),(1186,2924885),(1187,13171497734569611378756),(1188,287232618107111695112286535716),(1189,12581116358017210253344),(1190,3514709),(1191,14093884494344268505150),(1192,116010759012502),(1193,1153060609606516829),(1194,128150490734138837296627782),(1195,7748727257969557929808502066757654),(1196,2576175541550174941234547688718396),(1197,711649014467035166),(1198,689133764974657566),(1199,10939973686),(1200,14131057209518754529388),(1201,9335106443127318479010),(1202,9445872482559699689625),(1203,3121509),(1204,114852565098911131708653597),(1205,106389051217826614903808017),(1206,1873559574641508400),(1207,1135023662652203097),(1208,954862083559333940),(1209,77380587561785992039121056),(1210,954863183070961718),(1211,954846690396545048),(1212,1148524020133961878),(1213,1157541660923166784),(1215,9371954918370892693659),(1216,15385147566807594008612),(1217,3449175),(1218,954842291477291049),(1219,3449161),(1220,240188780772721987431166410760),(1221,240188176162202194881391362056),(1222,240188780625112002195978715144),(1223,1153061709319880926),(1224,5608458756888971116553),(1225,2150145892881844370974053398265860),(1226,633902378470221580884208165026),(1227,9335106447525834768546),(1228,15827743316089602965536),(1229,2535603292888878138225496202870864),(1231,2535603292888472296343975930331168),(1232,2535603292888472287334577115463712),(1233,8389501000),(1234,103367843486943064869191750),(1235,2793801),(1236,99136086609457797950636040),(1237,13023973340269748404286),(1238,240188176162202194881257144328),(1239,1878051628054650948),(1240,968389381894357087),(1241,17181630677),(1242,14130642861308592717904),(1243,314474552489432276835339001887),(1244,14094442980832451674206),(1245,1153061709319749822),(1246,8633945523490613641361),(1247,6896643234174050055772321373397074),(1248,102762273731957281459183645),(1251,2535603292888878138224396422742048),(1252,105558821085248),(1253,12581116359116990382112),(1254,2535603292888878115704199061323844),(1255,14093884494344469831742),(1256,124826276771594133129805850),(1257,12544308438262711246933),(1258,314466089824209518745889587232),(1259,1148555905367113890),(1260,3547417),(1261,77379886400854259230040221),(1262,106389641527148872540094481),(1263,841834289289484093616735010889),(1264,3121493),(1265,309521886338974379358422736964),(1267,972895727079120979),(1268,98961751318580),(1269,100061262946358),(1270,46734143692840),(1271,103366375415972),(1272,1130522268155822230),(1273,70729281737444506234798225),(1274,98964436000820),(1276,8389500968),(1277,99136086609457797950652424),(1278,869295345343127702),(1279,5704818693),(1280,968380035039117471),(1281,819754092590432281),(1282,99136086609457797950652484),(1283,968380035039142047),(1284,940942028867043206284452593724),(1285,14610298737421724516418),(1286,8633945525140149616802),(1287,102762974748767778006278212),(1288,3481969),(1289,3023201),(1290,279807093454708266964170965024),(1291,1148557007630377119),(1292,99135643847065983477424198),(1294,287231408812343685460319797277),(1295,2924873),(1296,105557948440601),(1297,3481929),(1298,102765336017575406524244020),(1299,12138480066441876488260),(1300,79172421296209),(1301,869299739899117598),(1302,554659404806624820135881441416),(1303,864776896871931929),(1304,2576153251072795879985242326941728),(1305,841834289141892124979080306756),(1306,968374536138596406),(1307,1153060607593251003),(1308,115457101777677044089806879),(1309,1153061709319880894),(1310,9445881522749269713084),(1311,999917878962200726),(1312,7674638256168252850185),(1314,1144031959606616104),(1315,981897982156210240),(1316,963875879145349161),(1317,117660629778485),(1318,116561118134325),(1319,16980386008),(1320,19184980752106697886311087351585909644388511967101295580774434),(1321,812119194395164536647058792473),(1322,114852565098911132782731356),(1323,8670969597883472068692),(1324,114852565098911132782338093),(1325,12654903335411828588624),(1326,819754092590432297),(1327,1148557008100139198),(1328,5152261941743162817180333897351252),(1329,314473646569925403547489656873),(1330,7121289989798958989471),(1331,855784546461016217),(1332,12581251484149852373052),(1333,37783433260371048564957213),(1334,1144014372990861353),(1335,100067638542377),(1337,195720855257123),(1338,287228688618555577303873126408),(1339,42539859932223043565087940962591850628),(1340,103366375415845),(1341,963859941059395735),(1342,633896029395861152452834492561),(1343,1603420013594550339),(1344,1711506404651393084),(1345,633902377769060657947357741201),(1346,17181712599),(1347,14020097521898996146236),(1348,17613853160286055090968586459025743899),(1349,114857250977235868785999932),(1350,12544308438262711230531),(1351,1148557009039663292),(1352,17181712597),(1353,15101239489),(1354,9408915966558156980386),(1355,1144019871287615646),(1356,1144019871287582878),(1357,124255954919495),(1358,307042983687519092713074475052),(1359,99135496273110094796341256),(1360,7969961829223414251670),(1361,9298023809294114586780),(1362,7969961829223414251673),(1363,76776124449311196661997694),(1364,963857191877664902),(1365,15101264065),(1366,15101075609),(1367,103366375415941),(1369,9298127387684947132540),(1370,79167588868105),(1371,869298644079460476),(1372,8633945525139679756445),(1373,12544240882069076066377),(1374,462803294968600701273900144005812553039876),(1375,869298644079050780),(1376,70729281741949205642272930),(1377,1720444884563615838),(1378,3481957),(1379,9445602264932722991264),(1380,972865490711134341),(1381,99135496273106795925544977),(1382,1053962173398220900),(1383,9298118379385845235836),(1384,14094172729670101811294),(1385,1148524020133937318),(1386,972895727079120967),(1387,1603345246199783492),(1388,5192774759611794720975042649522300),(1389,99136086568917154631131144),(1391,981902380337037398),(1392,314474553190503138224398532656),(1393,99135164195684672134782993),(1394,9445602261084633686176),(1395,100617260548231),(1396,9371810781190369296534),(1397,9445881522744773197999),(1398,100617462079638),(1399,70729023460509475828678806),(1400,240188780625112002195844497416),(1401,9372080983420290474079),(1402,2576175539736011340464119670374431),(1404,119688342092277903713206338),(1405,2576153251072795861969193006268445),(1406,1148536114761867423),(1407,140204713017532),(1408,140204712902846),(1409,8458398707101216581152920247640132),(1410,13577366650332836921392),(1411,2048763558749443847342714987479048),(1413,106390084249006641569767456),(1414,106390084249006641569333277),(1415,140753260757118),(1416,12617949347),(1417,8154415732221512138884),(1418,5192928278685214843594422814679202),(1419,2576153251072574487516863212544029),(1420,972895731106103431),(1421,972895731106177159),(1422,125731864331660682236395552),(1423,1032479775865289183980522479684),(1424,117110136160284),(1425,2576175539736417191355040100188240),(1426,15385107034410947723332),(1427,106115020120092),(1429,14020088509751603462235),(1430,1589821251902939204),(1431,287231409033736143941413781536),(1432,626461739699165567125621457028),(1433,968389929234120836),(1434,14093884498194169970782),(1435,9408979016952738914466),(1436,309519165702428382436367343652),(1437,117110135390236),(1438,99511439786012),(1439,13134644785966536564809),(1440,12544740797021346791491),(1441,180325813190723),(1442,114852565098911132446892085),(1443,17181630617),(1444,1032477055007373246576449888296),(1445,19608465930102068645621777046943629334),(1446,106389051217824415410757649),(1447,940945655644529074519124254785),(1448,17114603673),(1449,17114603736),(1450,1657456062096048176),(1451,628950013776194121692167258262),(1453,15975402818378152689700),(1454,100617462005910),(1455,16980385945),(1457,17114529985),(1459,16980312257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1524031,get4 s1524031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1524031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f242f0811715b1 0xc34183859b1382 0x22f434f89110f22 0x584267869d11b2) (w 0x1dbc251843507ca 0xc443f282ef061e 0x14562a485bc87bf 0xf7c2fdc4570fa9)) (q (w 0x196e08888b487bf 0x131c24989bb1489 0x1f244e089110d3e 0x17843eb83f10cb6) (w 0x115c3ea847708a6 0x10d40ef874b07be 0x1f643e983e50036 0x124c2e641df830e))) (q (q (w 0x1a7c3f284c70bb6 0x29ac48885850b0e 0xf7e1f8847b0cb2 0x10d41ef865b0f91) (w 0x115c3ea84530fae 0x5842bd82c687bf 0xc3c188876f0fca 0x192c323857107be)) (q (w 0xa4c3eb87d50c92 0x1f3c3c7845308ae 0x6c21a81050fba 0x1f4c1f282670652) (w 0x61c3ec81df0fc6 0xb1e40f8a0a8527 0x11d42638b490d3d 0x2ae21efc3f10ae2)))) (q (q (q (w 0xd0c073890b043a 0x176c188876f1172 0x1f541ef8a45093a 0x64422984570fae) (w 0x77c3f182930e96 0x1f643c887df07ca 0x1f4c00d8435030e 0x25449a41df8fc2)) (q (w 0x1dbc0c283170bb6 0x1f643c887d7093a 0x6c2298493030e 0x2542298a44812b) (w 0x25600d81870fb2 0xf3c003806b0109 0x119425d8127072a 0x23b4039815902a6))) (q (q (w 0x1b6c36a40078482 0x1f541f88571029a 0x10d422984570fae 0x2540ef87cb0036) (w 0x1f6416c874b08f6 0xb6c3f18587030e 0x1bfc1f383de810b 0x176c3eb87d514fa)) (q (w 0x1e443ef845308ae 0x2143f2830b086a 0x1f7c16d82d70fc6 0x6c0c387d90f22) (w 0xf7a042c0950fa6 0x211c3f1421d8766 0x1e443ef85db043a 0xf9c0b984c88527))))) (q (q (q (q (w 0x1a7c3b780070dfe 0x1a2448880bf01b2 0xb843a584771382 0x1f8c16f8141059e) (w 0x15e414987e503fe 0x1f5c3ea857f07e2 0x2143e4845308ae 0x61c3ec87910fbe)) (q (w 0x1f2c3e9801b086a 0x1a22003c09503be 0x1f5406c857908ee 0x1f6422984570fae) (w 0x1f2c00d8435030e 0x6443a5809503be 0x17aa042c1850ede 0x115c3eb87d501b2))) (q (q (w 0x114c3eb41ff88a6 0x7fa1efc57f0527 0x11ec264869d1186 0x2143e482db0fc6) (w 0x1d2c37f876f07ce 0x56c0c88199030a 0x10d40c387d9000e 0x1f2c1ef80950fa6)) (q (w 0xd0a003c01b03be 0x3643b78185062e 0x1f5c3ea85711696 0x10d42ed845308ae) (w 0x5a43b741ff87be 0xd0c54183170dfe 0x11960ad87910fbe 0x1f8c2eb811712e5)))) (q (q (q (w 0x6c3c887df03fe 0x2540ef87cb0fa6 0x143c57041ff800e 0x1f843f1822d07ce) (w 0x247c4b983470dfe 0x17ac06c876f030a 0xd8420286811186 0xfc43c887df0aea)) (q (w 0x191e46185ea8977 0x1f5c3ea84bb0fb5 0x25421a845308ae 0x6c0ef87cb07be) (w 0x1f4c00381ff0fca 0x1f520ffc1870fb2 0x114c22b87d7043a 0x17843f1821d886a))) (q (q (w 0x1f4c0c387d903fe 0x249a0ffc01b012a 0x2943a544bb84b2 0x1f640ff84bb08ee) (w 0x8743ec41ff830e 0x6c04a87d3030e 0x16144da85bc843b 0x81457f85af0fca)) (q (w 0x1e4449d846903e6 0x108225dc7df0bc2 0xc243b780d914b6 0x87c49d84690976) (w 0xecc1a1834705de 0xfc410e87e30bc2 0x114c22b87d70faa 0x1c0ff87c9010a)))))) (q (q (q (q (q (w 0x77c3e5809507be 0x61c3ec87910fbe 0x1e3e9801b086a 0x2164888abb0fb5) (w 0x1f942bd85bd0dda 0x2561f885850b22 0x1f6c2ba83610be9 0xecc26341df8d3e)) (q (w 0x10d40c387d903ff 0x11a40ef87d30036 0x2542d785b10a1a 0x114c22b87d70faa) (w 0xbbc3e9801b086a 0x11a40ef81fe843b 0x77e2d785b10a1a 0xbcc3b78a670f95))) (q (q (w 0x164404a87e505f2 0x1f5c3ea81df0aca 0x61c3ec845308ae 0x1f343e9801b086a) (w 0x1b1204ac21d000e 0x14f42ba83610bea 0x14943f083e50fb6 0x16c42e4850d08d2)) (q (w 0x29143ea859115fe 0x124c21a845308ae 0x6c0c387d9012a 0xfbc4d840958fa6) (w 0x7fe0ba86dc83bf 0x8762ba89110815 0x25600d85810129 0xc260b5849d099d)))) (q (q (q (w 0x17321efc57513bd 0x16442e9876f0646 0x105c2498a45093a 0x192629985ca8977) (w 0x21210ec3610439 0x2163e9801b086a 0x9f43e580e70e11 0xb5417487c90626)) (q (w 0x131c23b874b05ce 0x1dbc04a87910fbe 0xf94042869f0612 0x10d400387cd0fa6) (w 0x2160c387d90036 0xb543e481ff0e95 0xf9404284bb132e 0x1f4c3ec87910fbe))) (q (q (w 0x61c04a80070f9a 0x21600d85fb0fc2 0x6c04283f10bf5 0x1082042c01b0526) (w 0xf7c3ed40959186 0x2c143ed41ff9222 0x1a7c36284d1065e 0x1f841f28475086a)) (q (w 0x2143f184570faa 0x1f643e980070f9a 0x10d40ff801b030e 0x114c3eb83f10fa6) (w 0x6c22b87d508ea 0x2143f181870fb2 0x6e2bd88b6800f 0x2c2a042c47b1679))))) (q (q (q (q (w 0x11243e94187888a 0x2cea0ffc0070e4a 0x7fc265829388f6 0x5e434f81870faa) (w 0x1c392828b0f92 0xc4e2b787da85d3 0x1c9414582930f91 0x15bc3bc4293800e)) (q (w 0x2cc3a582bf0fb6 0x1f2417488c90526 0xa4e00387250516 0x1ee03d80810dfd) (w 0x2b9a197c3fb085d 0xa2c3e484bb849e 0x1c3928329050a 0x17ec07e81a48bf7))) (q (q (w 0xba44888329050a 0x1f5423a8571088a 0x69600387250526 0x1d2c2fdc09d0cf1) (w 0x192e15682bf155e 0x15c420485570b42 0x111423a81a50cb3 0x244446482930faa)) (q (w 0x1f24194828505d2 0x69600387250516 0x87c19881a300f5 0xca4177831d044e) (w 0x4c43658063008e 0x197c4ec861d021a 0x28433c40638d52 0x2fc031407b816a)))) (q (q (q (w 0x265c23b8aed0996 0x2bc557874b055a 0x5e426187910fbe 0x1f8c1948285049e) (w 0x1ec3ea8445034a 0x1c392828b0f92 0x244400e840680c7 0x1d2c23b84cb0d3e)) (q (w 0x11140318679013a 0x1f240bc807b0faa 0x7600387250516 0x18e127860f1169) (w 0x2a64149c0f715cd 0x1e443ef81c3166e 0x98c031824f0652 0xa2c3e484031662))) (q (q (w 0x6943f18329050a 0x3400280070e4a 0x21c37f42e9803a 0x16c21ecc3d907d6) (w 0x183e2c885d3132a 0x1d5434e85570129 0xf6204ac57b099e 0x10fc04a87e1152e)) (q (w 0xcc3eb876f0346 0x2fc07e803901ee 0x7403181790986 0xa1417487d50166) (w 0x1c9414587c90652 0x2b9c04ac7e5000e 0x93c3c887df0c1e 0x1f2400e81a50fc6))))))) (q (q (q (q (q (q (w 0x1c9419482850516 0x13bc13c401d800e 0x174c2d480950ada 0x7420984110b06) (w 0x6943f182e90faa 0x1f241948285049e 0x7600387250516 0x19dc03580830341)) (q (w 0xfb447b82df05c2 0xe4019839908c2 0x109c0808615097a 0x26f412340838296) (w 0xbd41a08221040a 0x1e204ac7910fbe 0x2e41cf8005003e 0x104c09a848d0342))) (q (q (w 0xc2c172820f12e6 0x94c04a8315062e 0x1c3c887df04a2 0x101a03cc90105b6) (w 0x15fc163409586c2 0x2b2c3e5837306ca 0x1bfc18880cb084a 0x6040ca83410ede)) (q (w 0x28442a2837b045a 0x1a8435188c3130e 0x143c1f284cf0d3a 0x1f3c3c784650fc2) (w 0x11b400387250fba 0x1d2c4d987d708f2 0x1f5400e87cd08f6 0x1a0c569410188ea)))) (q (q (q (w 0x1f2c0cac1cd0a66 0x2ae418587c90502 0x1f7c08082dd05b2 0x1d2c00387250f22) (w 0x1f4c00e87cd08f6 0x40600e87cd0bb6 0x11941a0822d0c99 0x1f8428781951572)) (q (w 0x1f2414087cb0622 0x1c39287910fbe 0x743e687d30bb6 0x2abc03185fa8343) (w 0x15120d1c2d90622 0x1f84116850f07ca 0x51c14d41a58682 0x15bc28783e50a8a))) (q (q (w 0x1dbc0fa80c90fc2 0x1f2c0d283170616 0x187c4648a110346 0x132c354869f0d46) (w 0x68412c82d908ca 0x1e3c3ef85db0fa6 0x1f3400387250f22 0x51e0958101003a)) (q (w 0x1f5c34889b30fa9 0x1f2c3b780c90842 0x1c3928311062e 0x8b45aa85ca8193) (w 0x15342ab80c90682 0x1f84287859d0b0a 0x24442b7801d0f9a 0x1a74461869f1192))))) (q (q (q (q (w 0x5bc26586a31422 0x1c39281470e96 0xab43bc40c98202 0x1a7c464856f0192) (w 0x1d2c0b784cb0bb6 0x4040038725028e 0x276a064c01d0f9a 0x1d2c080c2cd137a)) (q (w 0x5bc232876f0dfe 0x1e443ef816702ee 0x1f6a0a3c0070e4a 0x10d45b140c98192) (w 0x2bac12b80828343 0x89429a87cb04f6 0xd1417a89bb0502 0xb6c33b830b0f92))) (q (q (w 0x1e443ef82df0282 0x175c5b380070e4a 0x1494116853e8107 0x68e2eb82f50682) (w 0xa043e4807904c9 0xc4418587cb0412 0x1e443ef87e10346 0x14342eb80070e4a)) (q (w 0x11a426586a31422 0x20c57f88f7147a 0x51c2c884c316ce 0x68406487e30bae) (w 0x19e203cc01d0f9a 0x9dc13a808d007e 0x3264d584ca8107 0x1f942c389f9119d)))) (q (q (q (w 0xc120d1c31300f2 0x117c4828219053a 0x194c505858d139e 0x33c1b984190bda) (w 0x262c06880cb018a 0x236435489d9021a 0x6962bd84cb0d3a 0x6940848383083d)) (q (w 0x1a74461836506be 0x144450541a58996 0x152c2ac83f709ce 0x13c1b98903103e) (w 0x6944c483870212 0x1f544d987d70af6 0x1f4c3f083e5012a 0x68c3f185e10fb6))) (q (q (w 0x244445f88c3130e 0x132c34f869d0d42 0x1c943ee87cf0f1e 0x1f9400e87cd000e) (w 0xec450541a380f2 0x152c2ac845d09ce 0x15ec210881f06e6 0xa6e2f089b2834b)) (q (w 0x11cc23c87d50fc6 0x13b412d87c8853b 0x15bc28787d1010a 0x26cc2f087e30b0e) (w 0x1f9400e87cd0806 0x149c2dc408580f2 0x15442ab8993058f 0x2143ea85750816)))))) (q (q (q (q (q (w 0xe1c0d287d7053a 0x232446188d9130e 0x12c0278911117e 0x1a7c34e86a10212) (w 0x1e3c1f284cf15e2 0x1c39287dd0f9e 0x1e43f2801d0f9a 0x17c2025c7e10346)) (q (w 0xe4c40f80c5019e 0x8141a040cf9416 0xb8438485b5034b 0x10843a582ef017e) (w 0x1f7c22e846f139e 0xf2a14ec57b08d2 0x230c29383730792 0xa743e542cd91b2))) (q (q (w 0x11b422e87e3029a 0x236416680cf0b1a 0xf94267869d1186 0x26cc3eb857b0fc2) (w 0x1c943ee87cf0f1e 0x1f9400e87cd000e 0xd940d183ab00f2 0x53602583610faa)) (q (w 0x15ec46182cd019d 0xfec26787d70d3a 0x1f8420a846d07ca 0x5342f085810fc6) (w 0xeac1b083650faa 0x1f3c3c7804b06b6 0x1f3400387250fba 0x11a403c87e5003a)))) (q (q (q (w 0x12e3e987db0346 0x149c2948639047d 0x1f4429e854503f2 0x1bb437888c91422) (w 0x9743e4414d8b0e 0xcfc320855b05b2 0x7dc47686e709d2 0x8fc0fa821503f2)) (q (w 0x2b145088545045a 0x15bc3e687910fbe 0x1f244f9833e8347 0x1f7c0fa82c111da) (w 0xa420fbc2ad0f22 0xa6415988b70afa 0x1b8c3e881f71262 0x18bc31b86450346))) (q (q (w 0x1f343c785270a52 0x1f6c0a685870dfe 0x10520d1c7cf0fba 0x112c1fd808506b6) (w 0x1b143eb88bf1192 0x68c2dc853d0af6 0x11e423a87d5029a 0xf944cd846908da)) (q (w 0x1f6c4fc856f0fa6 0x5dc0ad87dd0f9e 0x5bc3a581670ede 0x1c39281ff0096) (w 0x17843f185870fc2 0x1e43f2801d0f9a 0x2162bd868880f3 0x1e4080c1010dbd))))) (q (q (q (q (w 0x5dc37f816f0e96 0x7fc02581670ede 0x1f7c3c880070e4a 0x2ae200ec01d0f9a) (w 0xc5c1a185cf0442 0x264a025c9db0302 0x232420486590056 0x1a7c1ae83631222)) (q (w 0x11d42b88851081e 0x5e43ee87cf0f1e 0x2cdc3f1402b87ca 0x1f843c887df0056) (w 0x26cc3ea84a1086a 0x7424e87d70fa6 0xa1414587c90b06 0x1e600387250f9a))) (q (q (w 0x1e43b78321122d 0x1f24127801d0926 0x1c9414287cd0516 0xac3e94079800e) (w 0x1f8403d814d8faa 0x10fc03c85d30fc6 0x7457e87d70932 0xa2c3e4832100c6)) (q (w 0x1c39287cd050a 0x1f8c01587e08347 0x112425080790ba6 0x740d1876f0fa6) (w 0x1f3414587c9050a 0x1f52015c0070e4a 0xa2c3e4802b00f6 0xae00387250f9a)))) (q (q (q (w 0x24421a844b0299 0x1f5c015800501fa 0x68c3b7849d0942 0x1f8403c85d30fc6) (w 0xa2c3e4824f003a 0x1c39282850f9a 0x1a442b88a688057 0x265c3a587e308f6)) (q (w 0x19e455780af055a 0x111421983ef0126 0x12ec03d87d509ea 0x1dbc07d8aed04f2) (w 0xac3f28a450946 0xa1414587c9049e 0x1c943c887df0f9a 0xae00e8493000e))) (q (q (w 0xdc43e988d10fc1 0x1d2c219816f08ee 0x1f6c046809d0126 0x124c16b893d0cf2) (w 0x1f5400e8a450056 0x1e6003872500f6 0xf9c02a89ed0711 0x6241b886ff0fa6)) (q (w 0x1d2c0ab843308ee 0x23404e808f0126 0x23e03d87d5088a 0x49403e81dd00c9) (w 0x3343008619021a 0xfd44c9862d0cce 0x101c20484d1075e 0x24643528131025e)))))))) (q (q (q (q (q (q (q (w 0x1b8437289d90c3a 0x161c2b885a10dce 0x1d2c3f1816f08ee 0x24f405782ad05b6) (w 0x23b404786790032 0x1f3c3c787df00f2 0x125c24987910fba 0x1dbc50387cb093e)) (q (w 0x7452287e50946 0x1ec3ea84450056 0x2af203cc0070e4a 0x154024836b0aea) (w 0x2be433080c3021a 0x1f6a024c445093e 0x26f419f407d86ce 0x16644e3408f8312))) (q (q (w 0x1f842c3857107d6 0x122048c5e10fc6 0xeb4024c9d91222 0x1934354869f135a) (w 0x1f8442883e700aa 0x2441a0822d0fa6 0x1f7c476808f0dfe 0x1e443ee87cf0f1e)) (q (w 0x74251876f0056 0x2460038725088a 0x1aa434f807d0091 0xf9c02a84d1135a) (w 0x1f743e7878f0fa6 0x1c3928445003a 0x123c233800a80fb 0x8440a88075076e)))) (q (q (q (w 0x23c04080890bc2 0x1bfc0c4891f0486 0x5bc23b809100fa 0x6405780230e96) (w 0x97c1308679003e 0x15942b5825104a6 0x1f7c03d87d500f2 0x130c00387250f22)) (q (w 0x1dbc50387cb0926 0x7452287e50946 0x21443e940238056 0x1e646680070e4a) (w 0x11dc3f18abf004d 0x2c5203ec46908ea 0x1dbc18b85cd0b2e 0x1f7c4d987d7093a))) (q (q (w 0x176c044c4930f22 0xd841d9840e8123 0xac2ed81470342 0x1f543e987db0aea) (w 0x246015801d0122 0x12c11840938046 0x11ec3ea874b1366 0x11a448087e308ea)) (q (w 0x1f7c01185db0126 0xac00e84930f22 0x176c044801c8047 0x24043f1404b8056) (w 0x1f54048846908ea 0x1f2025c02b0096 0x1f623a87e30bc2 0x1a7c1b1835d0091))))) (q (q (q (q (w 0x15426889ad0d52 0x1bfc3e9817707ce 0x1f7c2f08049923e 0x1e443ee87cf0f1e) (w 0x11145228a070f96 0x1dbc03e80070e4a 0x7402587e50946 0x1f7c02440898056)) (q (w 0x1e443ee87cf0f1e 0x11145228a070f96 0x1dbc03e80070e4a 0x7402587e50946) (w 0x27e403c40498056 0x1c392817700f3 0x12c3f2858700fa 0x1f8404487e30ae2))) (q (q (w 0x1f403c40918056 0x2243f185710b0e 0x12c3f2802b0fc2 0xfbc4fc88fe80f3) (w 0x19c04080370866 0x1c94222816f0e96 0x1f8c2c3807d000e 0x23b402483370112)) (q (w 0x291407c818902b2 0x8c04886ff00e2 0x1dbc3ef802b0926 0x7402587e50946) (w 0x28fa024c0790f22 0x1243ea80798896 0x2914251876f01f2 0x124c011804b0fca)))) (q (q (q (w 0x176c2e64023803a 0x1f94251876e8093 0x2b4a025c311061e 0x173c03ec56509e6) (w 0x10ca044c5db0b9a 0x9dc13d856b09ea 0x2914251876f01f6 0x1f2c02580890fca)) (q (w 0x1c9401187c90502 0xac00e8493000e 0x8e49e8082803b 0x15456d402b849e) (w 0x7454987d88097 0x1c05d87248107 0x1f642f28a850fae 0x25e43e54089803a))) (q (q (w 0x15408680bf01a2 0x1b2437f87d302da 0x1a2c4ec80890fca 0x11fc2b883f10812) (w 0x1f5c04187d50876 0x1d2c3f185e5150a 0x1f7c15682d905b6 0x1f6400387250f22)) (q (w 0x8842e74083803a 0xc541a1834109aa 0x185c4eb40898bba 0x235430940918aca) (w 0x3440b183e9021a 0x14943e5876f0fc2 0x17342e48311062e 0x1c39280550876)))))) (q (q (q (q (q (w 0x17743ef86c90dfe 0x2d4c0448091045a 0x1e44041801d0fb2 0x15fc323860c8113) (w 0x32c0b187cb021a 0x12bc1a1876f0622 0x1774041849309aa 0x1c39280550876)) (q (w 0x1e443ef86c90dfe 0x82a048c01d0fb2 0x65c3e5874b01a2 0xd041a3831102b6) (w 0x10ec00e87d90bba 0x222049c0070e4a 0x1bfc02a80930122 0x2d4c3c887df0d92))) (q (q (w 0x1f6400387250106 0x164449b4089803a 0x1f4c3ef80890fc6 0x20c54287d716a6) (w 0x22600e87d90bba 0x2d4c04484550fa9 0xd1a044c01d0fb2 0x7941728327031a)) (q (w 0x154086409183c2 0x1c940ad819f0dfe 0x24e00e87d9000e 0x17ac34b89d912e6) (w 0x244476876f0952 0x10d404187910fbe 0x2243f2857b0fa6 0x2a143eb80d104ce)))) (q (q (q (w 0x1c9400e87d90bca 0x12a43234091800e 0x634049876f0c1a 0x24e2bd801d0fb2) (w 0x2ee044863b0fc9 0x1f6c061c36114e9 0x1f84066c05507d2 0x2ec3b7891f0dfe)) (q (w 0xd0c04887e30ae2 0x1e443ef80d10126 0x10d404180070e4a 0x2a143eb83f10fa6) (w 0x1f9400e87d90bca 0x24c1a340918112 0xc1c3b785230196 0x1f2c4f7802b061e))) (q (q (w 0x2a143eb87d30122 0x1c39287df0bca 0x1f94041801d0fb2 0x2bba041c4350112) (w 0x16c42da85950412 0xc1c291408993de 0x20e04187d48123 0x24e00e8aab0fb1)) (q (w 0x2a443ec40838106 0x27ba041c083003a 0x19a41c740918122 0x1f642f280828177) (w 0x24e42054083803a 0x13b412d8a08824b 0x1a1c4a68ac50dca 0xe3408484228263))))) (q (q (q (q (w 0x143c098840a828f 0x1f4c21a857906c2 0x1f5422787d707e2 0x179404987e11522) (w 0x20c3e4801d0fb2 0x230c51181468127 0xfc420586810d0e 0x24e04987da8263)) (q (w 0x1bfa0a3c19f1095 0x1f841f88147019a 0x10d422787d30fae 0x15e404987e3149e) (w 0x1f2c2f28a910faa 0x1f7c04187c90502 0x1f6400387250f22 0x15d40614083803a))) (q (q (w 0x10d43f087db07d2 0x1f5454287d707e2 0x160c3e980551522 0x1c392801d0fb2) (w 0x16f42c683c28127 0xe341c8841b07c2 0x236451181f50af6 0x1a0434381f30fca)) (q (w 0x102c17783190642 0x42445a8aed0ede 0x1e3c3ef80bf0196 0x10d43c887dd0f9e) (w 0x1f8454287d707e2 0x1f4c3ed83610aea 0x1f5414587c90b06 0xa1400e87d91522)))) (q (q (q (w 0x1c39280830f9a 0x14344cb85ae8187 0x15542c384e70fc6 0x7843c887df0b0a) (w 0xd842058687158a 0x10d43ed85750fa6 0x2a143eb83f10b06 0x2a443ea828b0f92)) (q (w 0x20c3e6801d0fb2 0x27ba066c0070e4a 0x143c0dc87e3132e 0x1e443ef84e709d6) (w 0x1a1c56281e10fc2 0x15d43e983610816 0xfc42c184350fb6 0xa2c3e48a850fae))) (q (q (w 0x743ec8a910faa 0x1c9404187cd050a 0x13640104109800e 0x265c17289ef004e) (w 0x1f642c187910fbe 0xa1404986ff003a 0x20c3e6828b0f92 0x860f080070e4a)) (q (w 0x13b40a6c2ad14f1 0x843f1850f0fa2 0x62c19087e5019a 0x2b143f080930dfe) (w 0x102c4a686e50d0e 0x1f6c2ba87d306c2 0x1f5c1f88583086a 0x1f5414587c9150a))))))) (q (q (q (q (q (q (w 0xa1400e87d91522 0x1c39280830f9a 0x1f4419685448043 0x4343f183850a1e) (w 0x1dbc5748165166e 0x1e443ef82790042 0x1a2c4ec80c30fc2 0x253437286871422)) (q (w 0x4c42aa83f10816 0x1f5c2ba81090a9e 0x1f6c1b08435150a 0x1f2412785830fa6) (w 0x1f6454887d50516 0x20c3e68285003a 0x1f92010c0070e4a 0x2d3c3f18b370b76))) (q (q (w 0xdc410384f90a4a 0x1554098802109c2 0x284437281090a9e 0x1a04343894d11b2) (w 0x10d43c887df0816 0x1f8454287d707e2 0x1f4c3ed83610aea 0x1f5414587c90b06)) (q (w 0xa1400e87d91522 0x1c39280830f9a 0x12a40e0402185de 0x7cc2bd831d0ede) (w 0x70c18d829f0fca 0x1f5c3c887df0042 0x1f4c54887d5150a 0xa143ed801d0fb2)))) (q (q (q (w 0x20c3e6828b0f92 0x8606180070e4a 0x1e443ef89970045 0x93c0108275039a) (w 0xa143e6828b0f92 0x8e00387250106 0x1f34145802b0f91 0x1c3928083050a)) (q (w 0x1a444f0819a8057 0xab4168874b08fe 0x8c3f1850f0056 0xd840108275039a) (w 0xfc43e987e10fb6 0x2a443eb84350faa 0x1e443ef8a850b06 0x1f24127801d0fb2))) (q (q (w 0x20c14287cd0516 0x1f22010c0070e4a 0x20c3e6828b00f6 0x252011c0070e4a) (w 0x1f5423f8093888e 0x1f4437089190046 0x17643f285870fc2 0xab401085df0fc6)) (q (w 0x1e443ef82d10e96 0xa1403187d30056 0x20c3e6828b0f92 0x743ec80070e4a) (w 0x93c13a81cd0fb6 0x1f34142828b0f92 0x8e00387250106 0x2ba2015c0fd065d))))) (q (q (q (q (w 0x113c07e8431095a 0xa12061c24f05c6 0x1c3928083039e 0x1844b081c2819b) (w 0x9e407b876f1532 0x93c06187d7019a 0x161c142828b0f92 0x15bc01185d90fca)) (q (w 0x1f8c3f087db0a1e 0x20c3e680210bbe 0x743ec80070e4a 0x1f2432582848047) (w 0x842ef87e30516 0x1c39280830f9a 0x186011801d0fb2 0x111c061c5f30815))) (q (q (w 0x1ec3ea87d306c2 0x167c37089190d62 0x15bc287802300c2 0x1f843f185870fb6) (w 0x842ec85df0fca 0x20c3e6828b0f92 0x1c392801d0fb2 0x762218094800f)) (q (w 0x137a010c0d10845 0xa420a40238bca 0x11d42b88a8c80c3 0x25623b84068107) (w 0xd341c383e5109d 0x20d2066ca230696 0x9f440e410987ca 0x11dc0ba84ca8263)))) (q (q (q (w 0x24720a8c4370936 0x58448141578bc2 0x59606c8163893a 0x5b615182d9024d) (w 0x28ea0c5c2e10b69 0x16fa0c6c3230a66 0xf44217419b8a76 0x115c5b3419f885a)) (q (w 0x68e14187ce8343 0x20d204ac4450129 0x176c5a341c18886 0x7de0b584ca83bb) (w 0x1f3a0fcc27f0fd5 0x15bc53f41ff80a6 0x17645424207908a 0x10ac020842c8417))) (q (q (w 0x114c143872c8083 0xd342218a048423 0x112c02042158696 0xf944b6404187f6) (w 0x1f3c41a88bf0472 0x143c1a8834b09ce 0x3344aa42318ade 0xd3c1a68835087a)) (q (w 0x287c30d40cd8afe 0x213c3e78845042a 0x29fa11fc3510696 0xd2c1a68387143e) (w 0xd3421f802084a3 0x1d4a010c57f069e 0xd2212dc0a70586 0x81c429425f8136)))))) (q (q (q (q (q (w 0x10f44d9883c840f 0xf9410a8b431072 0x20d451181ff1082 0x20e44cb8b028517) (w 0x81c22b898f0a66 0x22fc249872d10ae 0x19ac0668021134a 0x10d41088b43107a)) (q (w 0x1e841a688450b06 0x20141a5834f1092 0x20d41f2828b0d26 0x20140fc81ff1082) (w 0x8e42a140218f9e 0x7e64628b42819b 0x2d0c33588bf040d 0x7fc42081090b36))) (q (q (w 0x84605287528213 0x178440e81a31009 0x426010810910a6 0x97a0d1c9070b7d) (w 0x1784098425f8156 0x29fa145c8050042 0x15f42c385ff0d5a 0xd441a785db10ae)) (q (w 0x4c44298021100a 0x92c14588530ae6 0x2b43964021900a 0x20d422184491072) (w 0x1fac08481ff1082 0x132a010c84f0042 0xff42164109893a 0x9ec19c803c8263)))) (q (q (q (w 0x10c26981ff8232 0x3ac0158041006e 0x143446988568497 0xf7c27389a508d2) (w 0x94448888bf1186 0x8541f2866b0cd2 0xd441a5834f069a 0x94621b88450aea)) (q (w 0x20d2145c5d30b05 0x8c440e425184a2 0x211414585db10a6 0x7e420e42318b06) (w 0x126c41a843d07ca 0x115c11888570af6 0xd3c1a682511072 0x8c622b858283f3))) (q (q (w 0x1d4a0fcc1f9109d 0x214c28685b305aa 0x20c273846908ee 0x1e8448888bf1682) (w 0x20e41a8834b1092 0x15ac27a842e8107 0x9ec148c27704a3 0xa76229802101de)) (q (w 0x19aa11fc23f1069 0x213c2b182150106 0x9bc1118835154a 0xa742ba84530042) (w 0x7e441e88451072 0x93c11f87ea8107 0x3bc41c808304f2 0x20e0fc883d0042))))) (q (q (q (q (w 0x2ac053824b04bd 0x844d983fb082a 0x7e60fc883d08a6 0x7e441c81c10105) (w 0xafc10887ea8107 0x2b1437187d10572 0x213c40e8587040e 0x160c5a985e510ae)) (q (w 0x2d7c4298459108a 0x201a041c0831082 0x12fa0e0c035006e 0x10c0ff41f98732) (w 0x26cc12f80a70382 0xfec21780830052 0x8407784431072 0x210441a843d107a))) (q (q (w 0xdc12f4043886a 0x10b421784d70232 0x10c21a8a9107f6 0xdba0ffc02101de) (w 0x73c1a442118052 0x8461088082842b 0x10e441a41ff83fe 0x7fe0ff883d1072)) (q (w 0x1b8c2cf82b90d5d 0x81c2b7850f158a 0x20744278403108a 0x215c2c38a910bca) (w 0x2d7c42981ff16a6 0x1faa021c4350086 0x15343e880ad04b6 0x840e7825e83ff)))) (q (q (q (w 0xd3424e841c847f 0x10b441e424b869e 0x1ddc12585c504b7 0x215c5a983211082) (w 0x9e412485ff0b0e 0x7fc11f895104f6 0x1ab456288c30dc6 0xd3c22b8231040e)) (q (w 0x166c021802106a2 0x7fe42788450ade 0x2482103c8c30839 0x95c10a41a5834a) (w 0x85601080830052 0x1974249849b04b5 0x17f4383823d07d6 0x85413d82ef1532))) (q (q (w 0xd243a982b702ea 0x93c12b80a70fd6 0x20c01480430ad6 0xa2c42b8b5f1082) (w 0x115c4278b67103a 0x8560ff88530042 0xf60e0803d0231 0x1bcc198819b0611)) (q (w 0x230c34a865f0d3a 0xf441e89a50d2e 0x5d418e87770946 0x1fac1a481f3056e) (w 0x95412b82150ea6 0x9e405382ef049e 0x2074427823f04f6 0x8c4014884110ae))))))))) (q (q (q (q (q (q (q (q (w 0x115c5af828b16ce 0xd3c42487a1069a 0x214c02180830042 0x3ac12f402983fe) (w 0xa610880210052 0x1a6201ec5c5097d 0x21d4008800b002a 0x26405486988087)) (q (w 0x10b41bf8b328107 0x28c34c419b8862 0x88426e41ff812e 0x27040b089ca8423) (w 0xbfc498421588ee 0xb9c3a8423d85f6 0x4400a86d8847f 0x49a125c73d0016))) (q (q (w 0xa7c0f941278552 0x8362d885ad041a 0x55212dc135068d 0xb0c4b44127824e) (w 0x159457241558b0e 0x157c34a88ba84bf 0xfc421b857b0936 0x9a14ec1af035a)) (q (w 0xb6c5b382a38826 0x195a174c5e10553 0x1eba189caaf011a 0x2a432b4323949e) (w 0x1c84075832781c2 0x2bb43cd878f051e 0x1a9c192432d861a 0x23432b80f70652)))) (q (q (q (w 0x1edc1968997155e 0x9a197c5b7034e 0x2441a380b9026a 0xcbc3cd85e105d2) (w 0x2abc046865701d6 0x69c3db832d132e 0x69c3db8b368123 0x136c58b87ae826b)) (q (w 0x2d9c1a38089086a 0x4ec0ae8b570bc2 0x2444b1820105de 0x1d1c13281350f8a) (w 0x15d404c8721013a 0x2abc32b80a10f4e 0x69c3db832d132e 0x16bc3b587b3049e))) (q (q (w 0xa3c3cd85e1061e 0x1e3c32b80990e42 0x99455789630412 0x69c3db832d132e) (w 0x24413c81cf049e 0x22609a824f0f8a 0x1e6c14783270e41 0x1e3c45a80630bc2)) (q (w 0xa3c3c740918112 0x2abc16d879b026b 0x23408886570e42 0x22d403180910b06) (w 0xf944c540898112 0x1edc0d38ac08123 0xfc18981350f36 0x1d1c3528b0c82bb))))) (q (q (q (q (w 0x1e9c00d80b30de6 0x161c21f8167053a 0x179453b429d8952 0x1eac14e87af1526) (w 0x195c3d980fd0ade 0x28343b58aaf011a 0xbbc186830f0f8a 0x69c0ae827515a6)) (q (w 0x2243e0824f0f6e 0x4d43cd80bf020a 0x11ec0e78b2082bb 0x1b8c0c3859d0f4e) (w 0x29cc35a8ac50d4a 0x1ebc28781670946 0x1dac13c85e50f7a 0x25e43e28587061e))) (q (q (w 0x4d43cd87b30ade 0x1f04127815d116a 0x11d43d3429d8112 0x1eac0a489b30f5e) (w 0x236437184710b3a 0xbbc53986ad158a 0x1f142c3830f0ed6 0x1e6c3d9856f12f2)) (q (w 0x1f040ae88b5026a 0x1ef209ac29d0112 0x1f043d981350a1e 0x17e43d941358112) (w 0x1e8c23a87bd02bb 0x8c421a87a7053b 0x2243e081a90b06 0x572174c1350e42)))) (q (q (q (w 0x115c3d387a308ea 0x2243e081a9086a 0x5763de81350e42 0x1ecc2b7850f09d1) (w 0x10f4184869f117e 0xc4e1f281af0352 0x22d42e280a90335 0x4d439081a701de)) (q (w 0x1e8a0aec15d05d2 0x1ef40ae87ab0626 0x1f0417485db0f36 0x1c84081876b0112) (w 0x2d443d7415d826a 0x57609a872102ba 0x1672174c0530f1d 0x294371874708f6))) (q (q (w 0x15bc2878a73158a 0xba43d787bd0f66 0x1c840ae87c50b0e 0x22604487c1026a) (w 0x143c53989670b39 0x3bc21741358f66 0xc4e1b084ea82bb 0x1082193c1af0352)) (q (w 0x70408c432d9236 0x2241438796865f 0xd263c78b5f0e42 0x1e5c1a5c2870f1d) (w 0xb94476435b8112 0x69c0c283470686 0x258a1b3c2db0f6e 0xb942c885cb0442)))))) (q (q (q (q (q (w 0xbbc18083410f8a 0x1dac16d87b7034e 0x1e5c141879b06ce 0xd6c390878f0112) (w 0x17ac11887a68443 0x9b432186950f46 0x1dac06c849d0442 0x1c84141879b06ce)) (q (w 0x6b40d5857f06b6 0xd243d780890f2e 0xa1c39041ab8f1e 0x1e3c0448797168e) (w 0x1e3a0d5c1ab0f56 0x88604487970506 0x6ae0d585e10f36 0x176c5a3834b0e41))) (q (q (w 0x8843cd80890f2e 0x15c423a813484db 0x9b43e283498b0e 0xd2e3de81ab0f82) (w 0x4d63d9856f0269 0x1f0423d80b30e8d 0xd2c3d381350356 0x1f0413687c50b0e)) (q (w 0x1eba09ac7bd0356 0x8843cd81350292 0xd8405687a6826b 0x1b142a281d90722) (w 0x13a435a88bf0ce2 0x6bc0d4856f0a1e 0x1f0409a87ab087a 0x1c843de83e50356)))) (q (q (q (w 0x1ebc0448797050e 0x1e3c3d987a305d2 0x161c24d85b88113 0x6ae23a89d2826b) (w 0x8863d9850f14e5 0x29c12e82c30e8d 0x1e4c2b981a9035a 0x149429e426d8112)) (q (w 0x1e4c2b9822085d3 0x59c08442218112 0x22414487928213 0x1adc320826c8697) (w 0xd6e3de87a70442 0x1e4c1b3c28d0f1d 0xdbe390836b8112 0xdee1a4835b86b6))) (q (q (w 0x2243c9827f0f1d 0x1d1c24e813e8707 0x6140c887af0ed6 0x2243c9815b033a) (w 0xb0c23f85f6827f 0x1e4c2b981a9035a 0x12441a143858112 0x16142c387c50622)) (q (w 0x5ea1c4c7b7034e 0x6bc0d683890bfe 0x1d1c04487930ae6 0xdec3e241ad870a) (w 0xfc423a81ad0bb6 0x4fc3de83830f2e 0x14c3d7413f86b6 0x4fe3c7813f035b))))) (q (q (q (q (w 0x1e3c09f84370359 0x2ce43de413f86b6 0x116414e87ae835b 0xd6c0d48583086a) (w 0x6b60d481ac835f 0x17643e289330f79 0x6a421c81ad0f5e 0x4fc3cd82b906b6)) (q (w 0x1e8c0d780890f26 0x133a09fc36f0f66 0x11cc1f1417d82fa 0x6be4a283de835b) (w 0x15e41938361128d 0xfc43d980890f26 0xa243c7429d8f46 0xd2c3c742b98f36))) (q (q (w 0x10dc19143278f36 0xa7409f87c1086a 0xc8e5b38326853b 0x1f0414e87a708ae) (w 0xd9c390413f827e 0x4fe0448793027e 0xc4454781950281 0xa763db81a70bae)) (q (w 0x28f41a5c20509ed 0x16440a0829d0682 0xc440ca87b7034e 0x1f142bf87970bb6) (w 0x1eba0d3c13f0af6 0x115c22c87a71672 0x1ecc3d1836b0e42 0x1f140d48b63086a)))) (q (q (q (w 0x69c3e0813f0af6 0xaa09fc3270f7a 0x112c19141a786fe 0x8820d4c13f0f56) (w 0x9b43de863d158a 0xdac39081a90f82 0x1f041a487ae8353 0x176c2f085e50f8a)) (q (w 0xae40d487a70f7a 0x1eaa044c0890f26 0x226044813f168e 0xdba09fc199068d) (w 0xa439640898112 0x6a61a884e28053 0x28e2041c0ad0105 0x15dc3cf42218afa))) (q (q (w 0xa762c88a3c84db 0x55215cc4491699 0x110c59c41558ae6 0xc9e27e85208647) (w 0x51a1a4c5750be9 0xb6412d41478bc6 0xd460b78a1c84b7 0xcb2166c4a70599)) (q (w 0x5bc57d432d8af6 0xa762e9829c86b7 0x294a09ac57b0269 0xc7c0ca4367888e) (w 0xd462228350832b 0xb3208ac5730229 0x11141ad42cd87ba 0x140068b1286b7))))))) (q (q (q (q (q (q (w 0x11ac239839286d7 0x2ad44c8873086df 0x17c40d485fe86f7 0x6c1ba80d504d6) (w 0x230c46c841d0842 0x2242be82670042 0x15c41b0836302f6 0x14b20bdc3f10872)) (q (w 0x18d436081a90a1e 0xa6417f81fd0abe 0x16742d0837304d6 0x108400d85b91586) (w 0x230c46c86e5083a 0x5ec2028681129a 0xfc421c85710afa 0x250c202417b8112))) (q (q (w 0xfc421c83610353 0x156427289cc84d7 0x102a17fc5710aaa 0x143c08d43638af2) (w 0x2264566438387ca 0x22c4081878a870b 0xe263ff87411032 0x139a1d5c9810d3d)) (q (w 0x15642a5835f0a22 0xec61fe8432875f 0x22221d9c47b15e9 0x1e321dbc4a3093a) (w 0xede1db877f0936 0xf0e37c847b0e31 0x364254830112ad 0x1bec0b987448793)))) (q (q (q (w 0x5840b486f88797 0x141c54a43cb8796 0x26f438543d189f2 0xf661f283eb10ca) (w 0xb1a1f1c5d3131d 0x8c2163c5570aa2 0xdc21843e98bce 0x24ac2df43f58066)) (q (w 0xeb42898930880f 0xeb604484eb09d2 0x2942208c0891511 0x22400144198112) (w 0x106e04489928007 0x17b2211c0890be1 0x2242f744258112 0x117604486328877))) (q (q (w 0x18c2232c0890c69 0x2242f444678112 0x1246044881e891f 0x33a24bc0891261) (w 0x22411e40cf8112 0x8f623084bc8113 0x126622584570e69 0x128643684530e65)) (q (w 0x21da253c289000d 0x512257c73f08ae 0x1282016c143005a 0xf9c38c41438932) (w 0x113c52744a190d2 0x134e1f284068977 0x16fa26bc3e50a85 0x4437544d98936))))) (q (q (q (q (w 0x137e44780150016 0xe1a271c4230725 0x92a1edc3db06e6 0xbd44dd853108c2) (w 0x2a3c48083bd0bae 0x104c24644e585b6 0xd1c12d84d50827 0x175c1f1858308c2)) (q (w 0xc2c1028901077a 0x2a3c39e872309ca 0x24dc20944d585b6 0x96e16d858304b6) (w 0x24041de85310495 0x104e26a82db151e 0x127421b85750d11 0x120424187370e66))) (q (q (w 0x11a42bf80d90826 0x1c7c18887291202 0x104e2728739062e 0xdac07f84f10761) (w 0x26cc1a3826504a6 0xef42c885d704b6 0x1cd416d8a8f1202 0x82426a85c70826)) (q (w 0xc441858317040a 0x1cf416d8a8f09ca 0x164c24642538e46 0x28fa12dc5af0b6a) (w 0xc06e436b81de 0x7840f582ea8007 0x7ae2bd89ce81bb 0x278a175c1bb0645)))) (q (q (q (w 0x1d8c2b7836108fe 0x10d422b80a510ea 0xef6143824a8763 0x1f7c43285830762) (w 0xe6c1d283850a1e 0x79c0e188150742 0xccc2d788a70b0e 0xcdc45185050a16)) (q (w 0xe8402984bc8763 0x114c1de4413874a 0x104c1d283a10736 0xec44558b0f062e) (w 0x160c0e187df102a 0xec6199833703ce 0x15ec25480cb0841 0xc4418788ab0f0e))) (q (q (w 0x1a044618281102a 0x102c1b08898877b 0x1164432824b077a 0x10d41d283a10736) (w 0x229a1dec3f10af2 0x21943ef85af05d6 0xe6c28583851146 0x104e28283a50742)) (q (w 0x223c22783bd1105 0xa343ef43bd8826 0xef443a82310496 0xcdc1d283a10736) (w 0x160c1d887fb0666 0xb8c27c4333866e 0xec62848507039e 0x5ee2c3849b02f5)))))) (q (q (q (q (q (w 0x22ac58783170979 0x4621dec3a50742 0x142c2d74413811a 0x3b41d344818a0a) (w 0x172a26ac4130232 0x2ac26a44e58bb6 0x14862f0848089df 0x7b44538ab70901)) (q (w 0x14d6170848c8a63 0x142428583fb0ad9 0x137c22488648a77 0xe941d0839b0bca) (w 0x153614387de8a7f 0x1fec0e1833b0b05 0x79c2a68815051a 0x11ec46f433b8fbe))) (q (q (w 0x161c287856f0ec6 0xf6429881c305b2 0x14c14684df0ff6 0x7c43dd81e7045a) (w 0x141c19984e51156 0xe941c288a30a16 0x16043ef83a10736 0xa1c40a433b8676)) (q (w 0x228a19dc7df0676 0x7c60f887bb07b2 0xe841cd833b0495 0x142c2d6433b874a) (w 0x29c3b143d98a0a 0x266c23a847b10ea 0xe142b7850f0b0e 0x15361d0839b074a)))) (q (q (q (w 0x14841ec84570a69 0x15344538b670bc2 0x2ab426f81f10936 0x142c27288ab1146) (w 0xe941d0839b0a0e 0x295a290c33b0666 0x128c23a878701d2 0x7c42a688df0926)) (q (w 0x15bc287858709be 0xe145b388a7155a 0x139422988ab1146 0xccc283850b045a) (w 0xe841d28adf0676 0x10820f8c5210736 0x2a41d340d581aa 0x14c00343338132))) (q (q (w 0x14d61d083808a43 0xcf619d833d0461 0x13bc00f809b06a9 0x14d419d87bb067a) (w 0x223a00fc1f1086a 0x7c43a8443155a 0x7e19d886503e2 0xdfc441843903e1)) (q (w 0x223a19ec01f10ca 0x7c4277c43d1526 0x220c432833d10ea 0x219200fc01f06fe) (w 0xfc0e8433d89de 0xfec27c842f01de 0x141c21a833d1106 0x7c19d850903da))))) (q (q (q (q (w 0x1794447401f83e2 0x10d443285830886 0x7e00f887503e2 0x7c0f681e70489) (w 0x7b64a8842c803f 0x229a0f8c24f04e9 0x294176424587b2 0x11d412242ed84ca)) (q (w 0x10d42c1424588d2 0xcf65a3873c8677 0xe6c11884590919 0xbfc49c439b874a) (w 0xfc4191836107be 0x8c44418875048a 0x228c287856f168e 0xe42122c8650676))) (q (q (w 0xb344c380cf06ca 0x13ec36d86e11186 0x153217fc57b1092 0x21941f2843d0936) (w 0xe9c02d84d487b3 0xe9e0cc80990152 0x2b8423a80ad10e9 0xe9e1d387150476)) (q (w 0xb341b986690d09 0x1fec16082b3092e 0x1d8c17f87d10166 0x11b423d847910ea) (w 0x126c531899b08ea 0x15bc42484fb0af6 0x1642c383e50a1e 0xbfe1b886848583)))) (q (q (q (w 0x1d8a26ac36d0829 0xbac45144ef85b2 0xd1a27dc7df10ca 0x7c0ad816f09de) (w 0x2054143833c803f 0x13942ed8311077a 0x1f7c283850b1156 0xa3439e433d8a42)) (q (w 0xb845b387fb0736 0x229c29884810b5a 0xe6e3ef85050a16 0x148444782451131) (w 0x11ec3b142458736 0x70c15682d90706 0xa1c3fd8815003e 0x15bc122873d051a))) (q (q (w 0x1f7c0f3833b0736 0x223c45188651132 0x13d413d401f8a42 0x3bc25f842f061e) (w 0x21d440a83fb06d6 0xe9c3fd84fb04fe 0xe941d083d91106 0x148444783e50fbe)) (q (w 0x160419e85b710ca 0x1784453850f0ade 0x9164518899003e 0x21d40b384750705) (w 0x70c29d8787055a 0x2054441824f140e 0xa3414382c10ff6 0x15bc122873d0a7e)))))))) (q (q (q (q (q (w 0xcf400f85e1114e 0x226443288a3111e 0x7e0f387df0a42 0x10f40f3c49b098d) (w 0x287c1c3424587ca 0xa3c3ef42c189ce 0xcca19ec01f105a 0x20543fd824f0762)) (q (w 0x7c41682830512 0x7e3ef833d0e7a 0xcce2898511092d 0xcf62ce89e107bd) (w 0x1ae21b5c66306ed 0xda4275439b891e 0x1641c841bd837a 0x162c159859e86d3))) (q (q (w 0xe9629484668743 0xe9e17b82f108b9 0x24321d8c361135d 0x27433d43bd86c2) (w 0x17544dd43d9815e 0x8fe16d823e8903 0x2282247c31714bd 0x26437544ef8a7a)) (q (w 0x13ee13c80a9039e 0x94c3a14505849e 0x1d9a129c7270e82 0xc4413b4507814a) (w 0x22c44bc88188a13 0x16c44dc83428a17 0x161456882768a63 0xc340d981f28a6b)))) (q (q (q (w 0x7c13b8279060e 0xbf62c782fc8a77 0xd0a29fc58d0725 0xa642de454d861e) (w 0x1e7418d42998b1e 0x119a18dc01f0622 0x297a2afc233045e 0x6cc13a45638622)) (q (w 0xc442e6458b836a 0x166607586aa8b27 0x7ca185c01f0615 0x7c47641f3803e) (w 0x16a600f87088b3f 0xb4216ac01f05a9 0x7c50642d1803e 0x171e00f8ab88b5b))) (q (q (w 0x248a2e4c01f1171 0x7c29145d5803e 0x176600f86de8a47 0x265a0a0c01f0281) (w 0x7c53e45dd803e 0x2e00f800a8bc7 0x18fa2f4c01f12e5 0x7c54145eb803e)) (q (w 0x17be00f893a8bdb 0x422f8c01f1379 0x7c00a4011803e 0x17d600f891e802b) (w 0x8d22fbc01f166d 0x7c0474235803e 0x40600f8100811f 0x8320a3c01f028d))))) (q (q (q (w 0x123c400401f803e 0x1512106c7710fd2 0x123e29e852f045e 0x14be0c8819d0eb9) (w 0x9ea2fdc00b0e5d 0x8e42a245ff81ee 0x1fd4052875c8c03 0x2c442f4460f8e6e)) (q (w 0x185e16b830a8c27 0x17ee00a80110bf5 0xc8448785650b99 0x49c0ac461981ce) (w 0x13b203bc0e500ee 0x29ec13c40e58a1e 0x28c37541278366 0x64c3a8461b812e))) (w 0xc640f94193833a 0x94c395419d863a 0xc6628587fe84a7 0x18ec485148d)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163424406791147737239764647940),(3,40),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,14093884498192559169598),(14,12544240887017348177993),(15,77380587633858430155210914),(16,1491011),(17,8302034753247350628512),(18,1351821),(19,1153060607593250997),(20,548888),(21,7969961830873688367239),(22,86441664369572614550798343),(29,6494006103054195196039),(30,77681749056007523851034782),(32,122060220833927),(33,981901280825409620),(36,1148555358832697534),(37,99136086568917154631196689),(41,1843241),(48,990910679573217413),(49,104465887043719),(59,4503234736435614099234905578946695),(60,122060220833942),(61,117110136160296),(62,1148555909729362103),(65,99516071067732),(66,314471832295657679477908611094),(68,2576128490155799620174094440783916),(71,58337681405932862709162129),(72,279803768724218863351327096840),(73,12544240884268099248153),(74,12544222866020157857817),(93,15200513477489243766792),(97,881516070945989068599641940036),(100,2576168112700238546999185020272672),(102,13577312605486631624745),(103,31240913386210107012432263249245265173528812134404),(106,846786653651262990050518294547),(110,864795044384989340),(111,1148518522240098457),(114,107599010154200109897252900),(128,9445602249538486378641),(129,1148518522441425049),(132,106389051208817217095589913),(135,38388006895680449608409117),(138,314474553264218049226603929629),(141,2535588435190149223542019976560672),(142,100615381377087),(143,116010758881415),(146,287234733838021522801342169156),(147,7896030720146971803800),(152,999919528296767638),(154,14093884498193632993367),(155,9445809432165856051344),(159,9445602263833278357649),(160,1139516821281816738),(161,119302783664152),(163,9335065917328345809041),(164,15101255873),(166,100617461145637),(168,106390158035979087915786269),(170,14020097521897922011165),(171,1139548159443738805),(174,7969961829224420925593),(175,96716463925156081685487645),(177,2393564521407059343750799619760150),(178,2393564521407059343750801230389277),(182,8043649714781443809426),(184,100617260752959),(189,314474552489432276285918879799),(190,479165426800156104408773465753170221400080),(195,106390084249006641368006681),(197,9445872506202152771741),(198,1153061709319364767),(201,1013398437112578076),(202,1153061705292898479),(205,8191327264454925795460),(206,860288145685758111),(207,972895731106570390),(208,139102516682905),(209,314470019017617729175188652064),(210,77380661434330680401559725),(211,972895731307700359),(212,2352987321590326626501989864341512),(213,102763306875732796233146453),(214,106389641527145573804253216),(215,107900356057288093106585673),(222,107598678045244541303595013),(224,7969961814377993674887),(225,103366375415980),(226,12080947332),(228,1324087980348203014),(232,100067236438150),(238,140202162528409),(239,968382781602914387),(243,106390158035981836896362576),(245,14093884482799195054142),(246,8191327264456335212694),(248,104465887043750),(249,102266259734690),(251,106389051217826615440973855),(252,9371954918370355814558),(255,954849442934079572),(259,124825944730198607066185798),(261,17114603735),(262,76472749255711228795715614),(264,139654017433777),(265,1603345246199783460),(266,240188780625134525140777033757),(270,15385039469420347015241),(272,14093884489946423025695),(277,71937838568131166416920721),(280,17181614233),(282,9408978994412750389408),(283,105556404936721),(286,8265145769249180598430),(287,1139514621720789020),(290,106390158108042179981795401),(293,981897982155882520),(296,972895729025867926),(297,5608377720134768689176),(301,633901773380077451713015414940),(303,9445863475360914858144),(308,13577312604388260708369),(309,287232617885746262628010369032),(310,13134568224770857803817),(312,15975276702193544249352),(313,1144052860663316666),(322,12886392857),(325,17114833112),(328,7969961818228297883798),(329,100617260621959),(330,1139516821280718876),(332,14093884494344268259387),(333,139102651064513),(334,140204712763580),(337,9445872495756322504885),(338,100617260753055),(339,140200014921903),(340,1153060607123529909),(348,12986944728737324933137),(352,2353026939601072314785845666693188),(355,14093884491595489370191),(358,124826276857160326758129737),(360,851279847053607069),(362,1139514621251829917),(369,109413689344135),(370,1153060604975915181),(372,1657456062096048208),(373,309519165702428380786294431785),(374,623979815102177205570130706585),(378,1148557009173881022),(382,14093884494344268242975),(383,99139259521501017833545753),(388,106389051190802268360810527),(389,1148524020670759074),(393,107598678045244541303857188),(396,76169447754543311553478708),(397,1148522920622260288),(398,76472712479359561232523328),(401,37783101282034714451451940),(403,307042076661112988414421516332),(406,945889557857576023181557948438),(407,65289927183388373549236359),(409,2292182188181463838263381710028846),(413,2097241),(414,20771662175345689855908208085115224137),(420,126034501646459158531842116),(421,15906472113),(424,35062427820024499074736153),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(429,314471832406347149468475039769),(433,12544182333624451366965),(435,99135643833552435346219033),(436,99135164195684672134783001),(437,1787976336301154310),(438,13691822212),(439,123314344747336099095494722),(443,1468220762757849094),(445,83572547723273),(448,117661570228358),(449,20771540473458311942415104560675127328),(450,119860593524836),(452,76166975773704256911294488),(453,138546787295301),(457,15053020595190753755202),(459,923326993851793540),(461,1643872141999194156),(462,932334193106534532),(464,14020088509751603191861),(465,986377388634980484),(466,119688342123810798424244268),(467,14905541226988472623148),(469,13023964325372771401764),(470,3969690555134197860613838579173094094444806180),(471,13134590742770001485897),(472,15385039471619571621961),(473,2576175539736011322434326119047197),(475,1144031963700273247),(477,15906414724),(478,107598678045237394344058916),(480,871608923153180823623779778592),(481,9297861653862831333392),(484,945889557857612048679974658079),(485,711654512695975969),(488,77077359820568918949675170),(492,99516339503204),(493,99135496273114493245530180),(495,102762421323925919114084425),(497,140204713033950),(500,9372081019710147657881),(506,999917878961578119),(512,34156139297190099395354641),(515,38387564232372776082063408),(519,287231408959931151598462992416),(520,2150128559605231334346751075393563),(521,972865490711109768),(524,2341916595716149644325083905222889360887269527234044870700),(525,262468981064678267941168398340),(527,12617996333166656798742),(529,1842008532686258180),(530,1787965337157812228),(541,1823994134176776196),(558,1819512527466643500),(559,124826092304153396034289690),(562,1842030525603495980),(563,1783483730447679532),(568,14093884498192089202719),(574,7895855044022208176169),(576,1148557008301703358),(583,911234490275623093606938165289),(584,65969876167093161339265914265216925700),(587,262470492037476332793191841836),(588,119311306506264),(592,1134986279256858705),(595,532533),(599,119304528494616),(605,16980386007),(617,314470926191611300160465256496),(618,8117540287063797629060),(619,13577312605487772540976),(620,14093884489946423287870),(622,139654017433774),(623,1008926177124515936),(625,262470492037476332790507159556),(626,1148555359906439358),(631,1657385143260504144),(635,15906472108),(637,67706598221999610837254240),(642,8264965603269759123552),(643,1135006622168350748),(644,1148524020133937302),(650,14093884494345812033598),(655,13429788193594314162220),(656,225),(657,105015844151461),(662,1648379043718479918),(663,869283249036984348),(664,63475829722052425678556518479567962206),(666,945862056861521402186907435102),(667,9371635123209427206198),(669,869295345343234198),(671,123315119627687931564097602),(672,9445881521096176885938),(678,9445602263833748177055),(686,128150748948012475185659933),(687,14610330271413866733609),(689,1148557008100139191),(709,12752183459),(713,9445881521098123124919),(716,76169078833186381616939132),(719,869299742987010207),(724,104465886970006),(726,869298644079460514),(735,1720444884026638398),(736,14056941461103860006980),(737,42706621913894438075605797736637579396),(739,869298643609600157),(740,77378373722804218773110941),(744,1148548761762906291),(746,633883637647924156426177716369),(748,9445602263832338882705),(750,1139514621721690274),(753,77378373754332164943773841),(756,9445872482560035274912),(757,77378373745326065200660625),(758,77380661164111952100982929),(759,77380587498732848208527522),(760,869296994543485073),(761,13134604257418382303300),(762,9445602259984048185489),(763,1148557005482795170),(764,309519165702405864438230491172),(765,981897982156111924),(766,972864940955279495),(767,855784545655709831),(768,13577312604387119996969),(769,3318029),(771,3318031),(772,3547409),(773,84118277095452),(775,1008859096579014680),(776,2892057),(777,9445872482560505192608),(778,963857191877664901),(779,9408708777335999340706),(780,9445881505702342811801),(781,1008892638462525536),(782,3547421),(783,3547423),(784,3350817),(786,999917878961823894),(787,9445872513896586551469),(788,1855545176266244144),(789,3547433),(791,14499618272979467206722),(800,3547445),(804,1153061709118161071),(807,3350845),(814,1967626490880917485956264448360480),(815,3547457),(822,9445602261084432236694),(823,999917878961954966),(824,3514697),(825,14942340130748496445506),(826,80273342496875),(828,80273342496808),(829,80273342496868),(830,80273342496840),(831,729663412976517192),(834,99136086609449551411879961),(836,292188911588520834529724375062),(838,12544650709635166781504),(842,3514711),(844,954843394345042004),(845,864771401797632064),(850,3514721),(851,12617998517),(853,1134987379439861884),(856,3449189),(857,2535551290943898797158613677056029),(861,314472436869243447634991497248),(863,1143994578694602878),(869,104465887019183),(871,3121461),(872,80273342496880),(873,963850593599782998),(875,819735405523927094),(876,684627416702812184),(878,29319661241973535297241117),(884,1153061709118161063),(894,657604719426961424),(919,810728206269186100),(938,314473646569853334957396074527),(972,7121280982050014674960),(1000,14020088513050473963580),(1014,1153060609606779084),(1027,7969961822626344386713),(1051,139646433140805),(1053,279807697917618074278758318112),(1055,77380661294719090073796767),(1057,15680254939590300549156),(1064,106389641527147772021833753),(1066,106389641527147772022104089),(1068,7047444454062500708488),(1113,309521885785522518650746675232),(1114,104465887043734),(1115,14093884498194169839678),(1117,103367511432038939215175702),(1118,1720444882952806462),(1119,3416421),(1120,9445872497403912102053),(1121,3383639),(1123,14093884498192760234015),(1124,3416445),(1127,2535603292888878138225496202870816),(1131,684626311486185496),(1132,3383679),(1133,3137917),(1134,15975173135897138167840),(1135,309521886338996906152921006128),(1136,309521886338996907253506474064),(1137,71334740609271974425264152),(1138,8707854093673433104436),(1139,141304223498304),(1140,141295566454848),(1143,7969862721992052097160),(1144,119307279958088),(1145,119302649348120),(1146,119303454654488),(1147,1148557007965921468),(1148,13023923784179159572562),(1149,141304357945408),(1150,141295700901952),(1151,37783433354950490037330002),(1153,2393564522011669832017055712542742),(1157,1148518521434792086),(1160,3416405),(1161,2892117),(1162,240188780772717486580787871776),(1164,3449173),(1168,1153061709319864508),(1170,65287639638491245748404252),(1172,84118277259316),(1174,819739250458542132),(1175,1143998426448035892),(1180,12581201935207095877700),(1182,103366241173637),(1183,2793781),(1184,119307279974472),(1186,2924885),(1188,287232618107111695112286535716),(1189,12581116358017210253344),(1190,3514709),(1191,14093884494344268505150),(1193,1153060609606516829),(1196,2576175541550174941234547688718396),(1197,711649014467035166),(1198,689133764974657566),(1199,10939973686),(1202,9445872482559699689625),(1205,106389051217826614903808017),(1207,1135023662652203097),(1208,954862083559333940),(1210,954863183070961718),(1211,954846690396545048),(1212,1148524020133961878),(1213,1157541660923166784),(1215,9371954918370892693659),(1216,15385147566807594008612),(1217,3449175),(1218,954842291477291049),(1219,3449161),(1220,240188780772721987431166410760),(1222,240188780625112002195978715144),(1223,1153061709319880926),(1228,15827743316089602965536),(1229,2535603292888878138225496202870864),(1231,2535603292888472296343975930331168),(1232,2535603292888472287334577115463712),(1233,8389501000),(1235,2793801),(1236,99136086609457797950636040),(1238,240188176162202194881257144328),(1239,1878051628054650948),(1241,17181630677),(1243,314474552489432276835339001887),(1245,1153061709319749822),(1247,6896643234174050055772321373397074),(1248,102762273731957281459183645),(1252,105558821085248),(1255,14093884494344469831742),(1256,124826276771594133129805850),(1258,314466089824209518745889587232),(1259,1148555905367113890),(1260,3547417),(1262,106389641527148872540094481),(1267,972895727079120979),(1268,98961751318580),(1269,100061262946358),(1271,103366375415972),(1272,1130522268155822230),(1274,98964436000820),(1277,99136086609457797950652424),(1278,869295345343127702),(1279,5704818693),(1280,968380035039117471),(1281,819754092590432281),(1283,968380035039142047),(1285,14610298737421724516418),(1287,102762974748767778006278212),(1288,3481969),(1289,3023201),(1290,279807093454708266964170965024),(1291,1148557007630377119),(1292,99135643847065983477424198),(1294,287231408812343685460319797277),(1296,105557948440601),(1297,3481929),(1298,102765336017575406524244020),(1299,12138480066441876488260),(1300,79172421296209),(1301,869299739899117598),(1302,554659404806624820135881441416),(1303,864776896871931929),(1304,2576153251072795879985242326941728),(1305,841834289141892124979080306756),(1306,968374536138596406),(1307,1153060607593251003),(1309,1153061709319880894),(1312,7674638256168252850185),(1315,981897982156210240),(1316,963875879145349161),(1317,117660629778485),(1318,116561118134325),(1319,16980386008),(1322,114852565098911132782731356),(1324,114852565098911132782338093),(1326,819754092590432297),(1328,5152261941743162817180333897351252),(1329,314473646569925403547489656873),(1330,7121289989798958989471),(1331,855784546461016217),(1334,1144014372990861353),(1335,100067638542377),(1344,1711506404651393084),(1346,17181712599),(1347,14020097521898996146236),(1349,114857250977235868785999932),(1352,17181712597),(1356,1144019871287582878),(1357,124255954919495),(1358,307042983687519092713074475052),(1359,99135496273110094796341256),(1360,7969961829223414251670),(1361,9298023809294114586780),(1363,76776124449311196661997694),(1364,963857191877664902),(1366,15101075609),(1367,103366375415941),(1369,9298127387684947132540),(1371,869298644079460476),(1373,12544240882069076066377),(1375,869298644079050780),(1377,1720444884563615838),(1378,3481957),(1379,9445602264932722991264),(1380,972865490711134341),(1383,9298118379385845235836),(1385,1148524020133937318),(1386,972895727079120967),(1387,1603345246199783492),(1389,99136086568917154631131144),(1391,981902380337037398),(1392,314474553190503138224398532656),(1393,99135164195684672134782993),(1395,100617260548231),(1396,9371810781190369296534),(1398,100617462079638),(1400,240188780625112002195844497416),(1401,9372080983420290474079),(1404,119688342092277903713206338),(1407,140204713017532),(1408,140204712902846),(1411,2048763558749443847342714987479048),(1416,12617949347),(1420,972895731106103431),(1421,972895731106177159),(1422,125731864331660682236395552),(1423,1032479775865289183980522479684),(1424,117110136160284),(1425,2576175539736417191355040100188240),(1426,15385107034410947723332),(1427,106115020120092),(1429,14020088509751603462235),(1430,1589821251902939204),(1431,287231409033736143941413781536),(1434,14093884498194169970782),(1439,13134644785966536564809),(1442,114852565098911132446892085),(1443,17181630617),(1448,17114603673),(1453,15975402818378152689700),(1454,100617462005910),(1455,16980385945),(1457,17114529985),(1459,16980312257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1524031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c00a8011002d 0x27405786d8890b 0x166440c450b8e3a 0xc1e18381f28b33) (w 0x13b2316c56904e9 0xc3418344ed8a1a 0x18c60a08342860f 0x1dc2319ca130a85)) (q (w 0x1866249849d0c32 0xfc40a8847711f1 0x1407580b88c6b 0x2c9c3ce4005811a) (w 0xf7c1f2894a8c6f 0xb341b980ba8c73 0x5ee23a817a8177 0x18ee23b81750c71))) (q (q (w 0x1d3c4078803102e 0x81c356463d9012 0xa7427b8afe840f 0x5962bf81648c7f) (w 0x544321c91307bd 0xfc43b2882f08ee 0x1916489824482a3 0x15d4092464787be)) (q (w 0x192e49c8404824b 0xeb2326c3170091 0x19a41ed46538aaa 0xb843f44657859a) (w 0xd8432546598e9a 0x196e22d85828c97 0x7da271c37509c5 0x19ac50c41f7893a)))) (q (q (q (w 0x198e17183548cc3 0x199e07880f70d55 0x161c09a853911fd 0x1a7c263847507e2) (w 0x1024340891111b2 0x14e624d847507e2 0x19de0bb83eb09a1 0x1a0e2048913098d)) (q (w 0x19ea348c1730db9 0x104e08c841301d6 0x1a5e07080eb0cf9 0x1512357ca271351) (w 0x156c12e46b79422 0x1b262bc89490d73 0x277236ac40b127e 0x1b0c29e46dd82d2))) (q (q (w 0x24441b146df859a 0xd8e1b083f10d1e 0x1bae29e8a13099d 0x17ba18ec48b0639) (w 0x2d7c3ec448b843e 0x9fc00346f98e4a 0x1bfe286826c8df7 0x7f60fe82990591)) (q (w 0x2d9c201805308b5 0x131a164c4170e4a 0x11a459746438c86 0x1c2c2f7877b02d2) (w 0xd0c2f5821f061e 0x1e9417089650322 0xc3c33686308e0f 0x2cbc3bd80bf02b6))))) (q (q (q (q (w 0x1d5c23b82150d12 0xfc440487a50e0e 0x18c624d857b0af2 0x2b8a336c05715b5) (w 0x1e6409f43e787ce 0x16541f385350e06 0x143415685af0aca 0x19040dd826d0d92)) (q (w 0x288c34088d90d16 0xd842058687158a 0x14c209fc0bf0af2 0x11a423b815b052a) (w 0x1f841f28245099e 0x236434f8421027e 0x102c34089111186 0x15ec2bc83f106c2))) (q (q (w 0x102209fc6310936 0x1ada14ac3f10c8a 0x14c42da86f10a1a 0x226c1f2829508d2) (w 0xb844b28191045a 0x14c624d857b0ebe 0x14c423b82951135 0x4fe2bc8631027e)) (q (w 0x19b438881990bd5 0x1904511825d055a 0x252434586870ab6 0x203c1b081bb0816) (w 0x217c44588910f62 0xfc409f86f916be 0x4fe37d82c90af2 0x1b24136864f03f9)))) (q (q (q (w 0x2b14166847706de 0x1a1c14a864111b2 0x20bc0dd868b0d02 0x208441489c90d1a) (w 0x1f345af88270936 0xfc42bd813f0e56 0x4fe2bc80290b36 0x21ac18582051241)) (q (w 0x25940c883430f4a 0x9b20fec75705c2 0x23dc2868469035e 0x19220d7c3611242) (w 0x1d2414ac1410616 0x14c62c882df05c2 0x14d64b282050c7d 0x1d7a318c9210e96))) (q (q (w 0x248431881af0a6a 0x15c4fd45318a62 0x9fc2c988088a6b 0xa7447b848d08c2) (w 0xb7c14a46318b22 0x16443d28b5f0c62 0x4ac20187d310d6 0xab42f541fd83fa)) (q (w 0x1c6c12e819914da 0x1a2c02b855b0c82 0x6ec20586af1292 0x96444f8837115e) (w 0x1f9444a87c70af2 0x18c65af81fd07e2 0x9641f881af14dd 0x118400385910b26)))))) (q (q (q (q (q (w 0x100c14e88f7091a 0xd840dd86d4835f 0x1ed414a46458af2 0xa52324c2df0b22) (w 0xb7c32486450f22 0x14c409581af055a 0x18c42c88b5f07e2 0x6be09f82c903fa)) (q (w 0x26ea0fec94504d9 0xb262c885cb07aa 0xab456286ff1241 0x272434686450d0e) (w 0x1f3441988211052 0x4fe1f8813f035e 0x1fbc08b87a50bd1 0x6be09f873116ce))) (q (q (w 0x1ff4298c3f10c8d 0x11dc318c7f50fee 0xb6c3a688010fea 0x136c013464585c2) (w 0x116c26dc2db0bd2 0x1c9c391841716ce 0x18c423485ee8bd3 0x87c30988010f2a)) (q (w 0x45c32283470686 0x6bc2f48b6716be 0xd1a0d7c13f0806 0x248431f8205022e) (w 0xa522f7cb670bd3 0x17bc16f82db0f2a 0x6bc2db859104a6 0x1d420d7c13f0b36)))) (q (q (q (w 0x20a429880a508ee 0x209c14ac821105e 0xe7c51645ef96be 0x123408b8205041e) (w 0x248414e85b10c7e 0x1082102c5910806 0x263c3ba849301b2 0x8142ee8533031a)) (q (w 0x11c02b88c30e0a 0x11dc20281a90d02 0x29440187510afe 0x20a44e485f70aea) (w 0x160c3ce87cd07e2 0x20845af882707ca 0x1fa42f78833105e 0x4fe09f81af0e56))) (q (q (w 0x108434f80d302f9 0xd8c48886210846 0x15c026805106de 0x1abc32b868d08ee) (w 0xfc441489c90a62 0x15e42bd849b0052 0x20bc3f4882107ca 0x23f447385e10f9a)) (q (w 0xa520bec59b027e 0x166c47e88e70bc2 0x4fc2f0872b02fa 0x5f622d8b66827f) (w 0x4fc08284170806 0xa34003418d8986 0xd1416785f08353 0x6be18781890bd6))))) (q (q (q (q (w 0x1c2908287101d 0x1a1c511866c840b 0x51c2ba840b0e02 0x1fbc3fb89e90ffa) (w 0x2c4426d41478f2a 0x17842c1814705b6 0x1e4426d414787e2 0x51c2f085830f92)) (q (w 0x6340d4820502fa 0x4fc08284170806 0x6360d4813e828f 0x81620b84030cb5) (w 0x105c20185210cb5 0x20a2107c13f020a 0x27434d42958aea 0x15d41ad8751039e))) (q (q (w 0xbbc2ee8aaf1052 0x163c1d68828859f 0x16f429385290aaa 0x6e403182ef0b7e) (w 0x27405789ef0d36 0x11dc2358751047e 0xa14417881d0d12 0x4fc0a3818d0fd2)) (q (w 0x1a54379868f117e 0x23f424d857b1176 0xa5410788e70b36 0xb3c13c4295828e) (w 0xa5405f8aed116a 0x23f424d8285049e 0x6343f4820f11ce 0x51c3ce813f0b36)))) (q (q (q (w 0x4961b08124827f 0x11645b34147912e 0xfc40a38862831b 0x4fe09f850109fa) (w 0x194a0a3c1850a99 0x16fc2de85290a4e 0xfac58e420f85fa 0xbd214ac49d1222)) (q (w 0x1a7c26342cf8a66 0xb7c18582ce85eb 0x4433e42cf8282 0x162a008c0150016) (w 0xa3c09f4015861e 0xdbe29087f486c7 0x4620cec19d0b51 0x129c09f442381ce))) (q (q (w 0x18a2280c7ef09b7 0x15361ee82cd0a4e 0x242a2bcc5751449 0xc840738a3b09e6) (w 0x22fc27688e48b63 0x2bc434f846903ae 0x1dc40b583090c72 0x1fdc4f485750b62)) (q (w 0xa0c32d87e70c32 0x105c20184c307ca 0x1ff409f859b07e2 0x1f241b788010ba6) (w 0x1062276c50109b6 0x18042948513074e 0x2364508869f09ae 0x1a0434389110ce6))))))) (q (q (q (q (q (q (w 0x14c42bc847308d6 0x15342bd87eb0ff2 0x10661f2849b0472 0x134c366832b1331) (w 0x1fda195c3e509ae 0xdbc09f87fd0832 0x140427684db0f92 0x136e50886008833)) (q (w 0x106a0ffc0a703fd 0x10fc084441b869e 0xf6e21e83da8213 0x6f2001c0290005) (w 0x15cc52c41bd8aea 0x49e0da812689db 0x2d12072c56f01c9 0x15bc52a45018ae6))) (q (q (w 0x15e625186dc8a63 0xf22135c57504d5 0x10dc31a43c98af6 0x3600680768b63) (w 0x2ea03bc4fd0665 0x110406740bb87ba 0xcce10983ac819f 0x321d6c5df1521)) (q (w 0x15bc1c1400d873e 0x9e407b83248707 0x1afc0f081cf00c6 0x93c35385f70386) (w 0xb9c588809d015e 0x1e942fb886a873f 0x14dc31d850487bb 0x1da4147874316be)))) (q (q (q (w 0x2c442fb889f115e 0x14161278267127a 0x14de45787bf0bed 0x1a2c3c6865f02bd) (w 0x9d420582a505de 0x2a9c41b85750bba 0x93c44f87c70ed2 0x44405c415f855a)) (q (w 0x17dc009800912be 0x14dc11c815f0516 0xe7c13384030a0a 0x1e442fb415f8652) (w 0xfc41ee815f0fca 0x206a0afc419027e 0x20221cfc13f0506 0x14c10243dd8506))) (q (q (w 0x18f4408440b8ba6 0x2d4405282830652 0xe7c09f83f10816 0x57e20c815f000e) (w 0x18c13c80f71531 0xb9c0e1850b039e 0x1ce42ba85b10e3a 0xb9e12785b70652)) (q (w 0x21843ab85750b61 0x4fc1b182e7014a 0x23d4527885e873f 0x10640af839f06c6) (w 0x102e1478728873f 0x1c09f839f07b9 0x5460a88890873f 0xf7612780e709f5))))) (q (q (q (q (w 0x226a173c2e70e6d 0x1dc092415182a2 0x16f429485550b1a 0x2aec34088d90b7e) (w 0xb9e1738728824b 0x197450a82bb064d 0x15340ba84770d76 0x222c44d875f07ca)) (q (w 0x166c1b0835d014a 0x542193c13f0af6 0x163c0928151814a 0x236420e85bd06e6) (w 0xfc455d86811186 0x49609f857b0652 0x1d7c0ba84771229 0x222c44d80a507ca))) (q (q (w 0x49609f8327024a 0x12a440783dd0f01 0x29431e43278936 0x230c21080bf116a) (w 0xca41f88abb0d02 0xbbc29082830af6 0x93c53343dd827e 0xbe41ee88110f06)) (q (w 0xd8c173832705de 0xf7609f82830a42 0xf74092823902a1 0xa419482e7064e) (w 0x4fc141852106c6 0x10640af839f000e 0x16bc1a58346824b 0x10dc21c885e827f)))) (q (q (q (w 0x49421a8a4f02a3 0x5d40bc871c824b 0xb4e16986a682bf 0x7ca173c0f70d7d) (w 0x1c9a193c5dd146e 0xd2e2538007051e 0xb221b1c633099d 0x127410642c98622)) (q (w 0x1c02106c4930936 0x59c0bb8771035e 0x135c10d806e873f 0x1814380823b00fe) (w 0x3143b88425035e 0x1824508810d0196 0x1aa4351836513b2 0x133c578837506e6))) (q (q (w 0x1e543f5843f131a 0x1fbc1cf83e500b2 0x1f9c3f4820d0bc2 0xa343fe87f70f2a) (w 0xeb43fa40c58696 0x49406281a90fe2 0x158c3a140c5800e 0x1c72106c4930936)) (q (w 0xd0c37b82e102e6 0x56c391830f035e 0x1bdc17085ea8437 0x1c7c0b081690e3a) (w 0x86e391815b0436 0x72403786070c45 0x76c0178217078a 0xdec46b807f0a6a)))))) (q (q (q (q (q (w 0x1c8c38f81af0dee 0x1ca410d873f07ca 0x1be244818a805f 0x104403b83f713a1) (w 0x1d0c2bd852905fa 0x121c12583bf0592 0x1cec01484690906 0x1c74288851311b2)) (q (w 0x494399850d00de 0x1dc237812e8393 0x14a415682fd0822 0x238c2da857b059a) (w 0x1444037871d0392 0xd8c2a2850d0a26 0x1ccc39d80290b36 0x2364354861d024a))) (q (q (w 0x133c3518a110d3a 0x7261f2872b041a 0x194158860308b9 0x1c74208812d025e) (w 0x1cec01484690912 0x4b616788f680cb 0x119c21d80d30921 0x1d0c2bd82fd08ba)) (q (w 0xd941af8065025a 0x2634578837506e6 0x76411782330476 0x23644c3802f0392) (w 0x18ac30e86091186 0x133c354869d0d42 0x1ce40dd820d0436 0x1cfc21a873707ca)))) (q (q (q (w 0x17842c183ad0e62 0x1c8c39d87330e56 0xa439387250e52 0xbe1a58125018a) (w 0x1960da81b304f1 0xf3c04340c5833a 0xd1a03ac07502b2 0x7ca096c3430916)) (q (w 0xaec22e412f843e 0xebc505419d855e 0x726210849107ee 0x836461849b059a) (w 0x49a10fc3b506d9 0x18b427c4015802a 0x22f41b8852505de 0x2364210841f065a))) (q (q (w 0xa0401741279186 0xaec14387c88577 0x11a409642bb805e 0xcb61d687328593) (w 0xd8e393827f0e49 0x138a017c2bb005e 0xaee1c8838f06be 0xe3e1ca83990979)) (q (w 0xe7e24184870bf5 0x15142a185190749 0xe96505855f07c2 0x35e21280d70921) (w 0x1caa06ac3f901a9 0xf5c02243af894e 0x16a2022c37d09f2 0x26c368437d860e))))) (q (q (q (q (w 0xefe2b58274876b 0x1d40a9897f02b1 0x6a41d7407380e6 0x1b6302806c80eb) (w 0x9a0acc0b30e39 0xd3c20e43af85b6 0x8fc32c434d869a 0xd3e0e78274847f)) (q (w 0x35a1e2cb110f29 0x26a2069c49101a6 0x14b2028c05106ca 0xe9206bc5b90432) (w 0x1cba1ebc2fd01a6 0x2ac1da43dd8156 0x7261b981c8876b 0xf8627e84ff09dd))) (q (q (w 0x1d0a078c0f105cd 0x2d436c42e7925e 0x7260e4841e87f3 0xc9a20cc09b0d35) (w 0x101a193c5dd1182 0xa1c1b144078a4a 0xdd40014363800e 0x117c4ea81210246)) (q (w 0x126c1fb858d08de 0x1d0c39185f68243 0x1c141828f0e52 0x1076118802f0247) (w 0x10ee05980a7005d 0x102a22fc231005d 0x8c4205c0070506 0x17740b8865c88df)))) (q (q (q (w 0x1cfc39183e50472 0x93c003828f0e62 0x10d415182ad08de 0x8c40af849b0b06) (w 0x5c620e845f0876 0x1f6414782310e6d 0x2b43fa417182e2 0x1f6414784a70e6e)) (q (w 0x83e4a7820e883b 0x28403d828f0db1 0x9d40e685dd155e 0xbc12780630b16) (w 0x180203dc2ef0816 0x236450889cf00ee 0x14a4157869d0d46 0xcac2a6865d099e))) (q (q (w 0x126c21e823907ca 0x1cfc39c871d0af6 0xa3c09180290e62 0x2cc0af807b000e) (w 0xe9c198407b805e 0x14440908673033a 0x144300820d0a26 0x197c45f89871422)) (q (w 0x1a7c34e86a10d46 0xa40ba84cf0d52 0x15341f2849b0af6 0x14a4305843d0472) (w 0x126c11c843d0656 0x1ff43fb87f90fde 0xa0c25380ad1002 0x4142e98125000e)))))))) (q (q (q (q (q (q (q (w 0x17f41da407b80f6 0x5c403d841c8247 0x17f402e841880f7 0x5cc3ba87050846) (w 0x5c622b815b02c2 0x15140ed821700ed 0x1fe11b805700fe 0x60c2fe8ac90d35)) (q (w 0x974158807f0e0a 0x2074001808b049a 0x15dc0dd8105105e 0xaea001c775017e) (w 0xf5c0018001009a 0x2844028820d0242 0x230c46c82cd130e 0x18ac3208609117e))) (q (q (w 0x1a7c34e86a10d46 0x1d440b884cf0d52 0x1fa413f8803014e 0x20740828457015a) (w 0x126c2bd882b1052 0x10f43e6859b11fa 0x1784410882f07ca 0x22d4401400180f6)) (q (w 0x7ac05f80d105de 0x230c46c80cf041a 0x1a741af8365117e 0x133c05d8af10d3e) (w 0x1cac0598a2f00b2 0x10f41f28001005e 0x20ac417857b0936 0x1f34410881d1052)))) (q (q (q (w 0x1ec2cd85e111fa 0x2fc093869c8003 0x126c57681cd099e 0xa8c41985dd0af6) (w 0xaa43ce85830bee 0x10f41f2816f050a 0x208441787510e56 0x10ec03d802f0552)) (q (w 0x600082310002 0x209c15481a1005d 0x603d800111ce 0xbec2de4003875a) (w 0xd7c24b402f8b1e 0x1dc19984e7037e 0x273c2de85290aaa 0x2c7a03dc5770b7e))) (q (q (w 0xf941f0407f86c2 0x2d8c41541719142 0x1cea0c1c4530512 0x22a43ee81830352) (w 0x21cc05987608307 0x15bc470847508f6 0x67627f850309fa 0x1ee40ce85f71149)) (q (w 0x218c44b88a107ca 0x60c3fc820b111a 0x60e45488811026 0x1d820cec4530515) (w 0x11d423d8873014e 0x25c0e08674837f 0x1d840c98ac90232 0x140c27e85010586))))) (q (q (q (q (w 0x218a0c9c45101de 0x124c2df41c182e2 0x82e13d81ed05de 0x16fc10bc4930c49) (w 0xbbc148423789fe 0x1b0c46c820b046e 0x13fc5af888d0382 0xa4211bc45301de)) (q (w 0x21ca126c45301de 0xfec2b78ad706c2 0x22fc550889710c6 0x3bc27f85bf0dda) (w 0x93413782ef08a6 0x3bc10b8237114a 0x6fc446421788a6 0x2324540859d0326))) (q (q (w 0x1fe42b9820b0dda 0x229410b8279049e 0x140c27e8453046e 0x64e40980ef09fe) (w 0x19d2011c1970045 0x22920dfc0f501fa 0xb6416d87610766 0x22fc109420b855a)) (q (w 0xbbc2df88970dda 0x27bc0df81b9116a 0x59c251820b127a 0xa3c4158a070f0a) (w 0x13fc43184490fba 0x702105c881049e 0xbbc2dd86f11422 0x140c55781bf116a)))) (q (q (q (w 0x236c2d141bf89fe 0x2294251847b166a 0xb6416d87850ec2 0x13fc28184fd140e) (w 0xa3c3ee41c1855a 0x151c0df81c11056 0x223439d88810416 0x6fc0d487f8837f)) (q (w 0x60c0c9873b0a42 0x267a0c1c8131102 0x11ec1c141938586 0x7061118ac6837f) (w 0x30e4f480c30fed 0x82e0da81b70ad9 0x85e3f881250fe5 0x10a111c1250f51))) (q (q (w 0x13e2021cadf024a 0x15242d342378ace 0x149c2df424d8b46 0x12ac2404275893e) (w 0xd541ab842a8523 0x1a6405980168547 0x202a154c47508f6 0x2b9a157c80d024a)) (q (w 0x93c0528083000a 0xbf403d8870800b 0x1a7445f88d9059a 0x21dc1f284cf0d3e) (w 0x127443988390af6 0x8e432e407b82c2 0x21dc41183e5056e 0x58403d887b0a12)))))) (q (q (q (q (q (w 0xbbc00287f1093a 0x23cc21a87d504ee 0x116443781050286 0xac64fe8a4c80f7) (w 0x143f8807b0efa 0x1415887f080f7 0x1b9c2a98b5a8563 0x21e41618155022a)) (q (w 0x128c253882316ce 0xade144882282ab 0xbee00287f116c6 0x21ec0aa852110dd) (w 0x6ec158877d05f6 0x1d6403d88710aee 0xbbc0e787d503fe 0x143f8827704f2))) (q (q (w 0x9743678a8a80f7 0x21c42bb859b0586 0x21e45b382b682ab 0x1f540dd887702aa) (w 0xac600287f110e2 0x1df441185e1035d 0x5cc0b081750e1a 0xf5c3be41af8f52)) (q (w 0xab409085e1028e 0x6ec12e820d149a 0x99c43988390aee 0x15ec00287f1020a) (w 0x22fc35486410faa 0xb3446c88c30d3e 0x133c3518a110d3a 0x21e41f2849b035e)))) (q (q (q (w 0x21c42bb887714c2 0x1164479814310de 0x64158843508a6 0x1fc4082812b017a) (w 0x1ec12b8249000a 0xab416440198b6e 0x1a9412e8245149a 0x1ea437a86f30c82)) (q (w 0x1f540dd85770492 0xccc1b88206817b 0x14a42aa858f09f2 0x16f40f588bd0a4a) (w 0x126c05e827509b2 0x50c08b85810af6 0x15dc2b481051072 0x21dc3ea81bb10b6))) (q (q (w 0x45e5b38a4c817b 0x9ec177807b017a 0x643ac81ff039e 0x2d7c43780050fe2) (w 0x10f458c886c817b 0x2d7c43780bd086a 0x1d640ff807b0ad6 0x13e205ec85b0032)) (q (w 0x16c01b8985080e 0x261c29a403790ee 0x17541b886ef0e1a 0x50c2c084f908e2) (w 0x11408c84dd086a 0x1ea41f284a3006e 0x1f5417785b7020a 0xc340c8887710b6))))) (q (q (q (q (w 0x73c13d830f0efa 0xdc556886e806f 0x2f443c82891046 0x15a400287f10faa) (w 0x1d640ff807b04aa 0x1ba200cc8710032 0x293201bc56504de 0x160401b827b0622)) (q (w 0x6443d87d505f6 0x6600287f100f6 0x1fc4144897b0b05 0x13a2022c7d5000a) (w 0x554370855b0d62 0x161c28782c30fa2 0x21e203dc8710aee 0x6ec022807b022e))) (q (q (w 0x143f888770faa 0x21c407581ff0eb2 0x1502002c0190222 0x80c0f989d70542) (w 0xc440ca83450686 0xc4401b827a8033 0x11ec57040378a12 0x1ee2e38342808b)) (q (w 0x1fc205ec0530fa9 0x105c32d41118352 0xa3c3994117800a 0x25ec090c7d5000a) (w 0x2f605e85b7022e 0x2fc37a816704e1 0xc3c13c88b70efa 0x1a6403181cf05de)))) (q (q (q (w 0x93c16c809d127a 0x298408880050e66 0x208c0be88790ade 0x126c3ea80590242) (w 0x110420b88710986 0x21ec2bd80050e66 0x8041a040bd817a 0x2f4029886e8223)) (q (w 0x12c42fd40bd8faa 0x4943d64117896a 0x6dc0d984f88243 0x6d40f182ec82ab) (w 0x19e20bec1ef0362 0x28d436b41958512 0x6be00780090026 0x3c00480130329))) (q (q (w 0x7ac0be879483d7 0x24009869b0b36 0x18ec3da41eb801e 0x1efc105844307de) (w 0x16ac04180170f62 0x2d1c13280a50976 0x3c00481b50026 0x9f439741b58362)) (q (w 0x24007867d036a 0x7ac3e181af0026 0x3c00480130d36 0x5f40928082836b) (w 0x20e0da87ad001e 0x1c8c04181950e5d 0x3c00480130d36 0x16441fd820a8107))))))) (q (q (q (q (q (q (w 0x6d6026841a82fb 0xf120f5c3830cf5 0x19e2103c79505b6 0x24009820d851e) (w 0x9261948083001e 0x5541b886850cf1 0x23644c385bf0a4a 0x59c267869d0d42)) (q (w 0xbbc1f281af0db2 0x78c18d87c70946 0x1e742c5830f12b6 0x3c00486d70492) (w 0x260c0e441558026 0x15dc0dd820f0dde 0x5843a480a50e5e 0x1a743568051099e))) (q (q (w 0x49c33c867b0cd2 0x5543d680150af6 0x256c2518065017e 0xbbc18d830f0f8e) (w 0x4c0f186d70b16 0x1e840d9800f0012 0x9243ce83e50f72 0x6cc17484f8802b)) (q (w 0x1444032c3e5036e 0xdc41b986c51416 0x107c24888bf07ee 0x1ee43d081c90842) (w 0x88a0aac0150afe 0xf4c52041af8006 0xdc41c083cd13f6 0x8b411d80650dfa)))) (q (q (q (w 0x6bc3e1850f0a8a 0x3c00480130cf2 0x2844511841707ca 0xf94267815b0d26) (w 0x192111c8c30d3a 0x143c27388bf0d8a 0xdc41b280030f86 0x5542a585590d32)) (q (w 0x88c21088bb083e 0x15fc00780090026 0x1cba032c7b5002a 0x3c00480ad0df6) (w 0x1fc17a41558026 0x5543d4822388ea 0x3c00480130cf6 0x6bc3e1872307ca))) (q (q (w 0x19600a806501a2 0x2324126850f0f69 0xab423d84c70d3e 0x81c31b83c50f86) (w 0x9243ce83e50f2a 0x344140801481a3 0x5561f2822281a3 0x1352103cb2d098d)) (q (w 0x88e139839908c6 0xfec116c20b16c6 0x2d9c3e181550d32 0x19ec068872308a6) (w 0x2400980650da6 0x9243ce81ef001e 0xfec111820a80cb 0x4c3e3849b0da6))))) (q (q (q (q (w 0x2d8c0f7800f0012 0x346124879d00ca 0x1f440c082ad0685 0x1b1423d88c90e92) (w 0x14942c2853d11c2 0x176c18b85cf0092 0x126c24e87c70eda 0xf94068844b0f5a)) (q (w 0x19424982490f3a 0x4c33d850f0ade 0x1263e1800f0012 0x3460be81af0f59) (w 0x1f1c24d829b0da5 0x24009804901a2 0x194124879d001e 0x1b6414387908093))) (q (q (w 0x1b4c3ce85e1168e 0x34600780130012 0x19ac4708a9b1431 0x11d403f850f0b0e) (w 0x6cc24d80d10f86 0x5412483e5036e 0x4c33d857500ca 0x1243d4800f0012)) (q (w 0xe440ea879080cb 0x143c33586c50a8a 0xd841f2807f0646 0x1b62068c0490f52) (w 0x240098b470502 0x1cbc09085db001e 0x3443e1863f156e 0x7a40f180650f8e)))) (q (q (q (w 0x19ec00a82490f3a 0x1ea400780090026 0x2d9c11640158092 0x20c34c86d307f6) (w 0x10d42248443087a 0x3c0048013002a 0x11b4595400983de 0x4e2aa8842801f)) (q (w 0x1ec2004c0090f49 0x263c8800900a6 0x92a00ac44f0855 0x12ac00a404988a6) (w 0x170a032c35706aa 0x1b62068c583049e 0xd5c0688453041a 0x241aa84a70e5e))) (q (q (w 0x486221815481a3 0x34436b82830cf1 0xe5c106804881a3 0x12600483a3073a) (w 0x10bc0748521097d 0x92c068835706aa 0xe8c1ce8397041a 0x10aa068c0490012)) (q (w 0x241ab83550092 0x128c26f404981a2 0x10cc151895d08a2 0xe5c1ce83550746) (w 0x1b5a068c41706ae 0x105c077895d0602 0xd5c1aa842e82ab 0x55622981550012)))))) (q (q (q (q (q (w 0x5f636b82870cf1 0x6be0aa86d9039a 0x17841a041b383a2 0x1a9c132820104e6) (w 0x93c2d681c30ada 0x7460d4872e836f 0xd5c0d781b3036e 0xe5c1d18049148e)) (q (w 0x16dc0aa86d905de 0x6be1ac8009073a 0x6ce0aa81a90db1 0x19e414381f10dad) (w 0xbbc0d781b30e5e 0x19ea0d7c1550db2 0x1a844c3867906ce 0x19f434c83e5099e))) (q (q (w 0x59c15184350896 0x1b644ad84bf0946 0xe741d180ef01f6 0x6ce26185b70012) (w 0x12fc36c8a0703a1 0x6cc217843308a6 0x16dc1ab83550986 0xe8c1ce8049148e)) (q (w 0x137a0d9c009072e 0x12452381b30292 0x241cb83a3073a 0x10bc5a380fe8367) (w 0x542f2844f095a 0x124523835706aa 0x241cb83a3073a 0x2d9c35540158366)))) (q (q (q (w 0x14c41c241b7916e 0x161c140872f0552 0x1bb44648b670d56 0x10bc4ae86d9036e) (w 0x291c20b835706aa 0x1b5c2be81af0092 0xe7400a84df0366 0x6be00483a3072e)) (q (w 0x114c36c81b302f9 0x12fc0d7c13b035e 0xe8c1ce80150b6e 0x6bc07f41b78012) (w 0x6dc21982a308a6 0x240d9835706aa 0xb6c165827281ff 0xaac2c08342835f))) (q (q (w 0xe740248a4704e6 0x6de00483970746 0x16541a18523068d 0x2e40c081b70bc2) (w 0xd642b681af04ca 0x124523844b06ae 0x241cb83a3073a 0x12340c0813e8173)) (q (w 0x1aa209fc5e102ae 0x5dc33b805504e2 0x11d42c085f50dfa 0x10d405f813f0d56) (w 0xe5c1ce84df0d32 0x7aa02ac0090746 0x1aac00b847502de 0x15415682db05b2))))) (q (q (q (q (w 0xa0439780b90aca 0x112c36c867d0d32 0xa8c068895b086a 0x3fc24984a30866) (w 0x6cc36b801509be 0x124523835706aa 0x241cb83a3073a 0x77452340158b6e)) (q (w 0xe5c1d1839d0092 0x5e00a86bf0012 0x1a7c4d4810b09a1 0xf9423a807f0cd6) (w 0x103a02ac3610892 0x256c0b389530892 0x16442eb8a1705c2 0x15d41a886ab090a))) (q (q (w 0x124523836100aa 0x241cb83a3073a 0x5c36c80150d7e 0x26ca00bc67b07ca) (w 0x5c00840558bb6 0x5435f80550d32 0xe8c1ce8049148e 0x19426f8009072e)) (q (w 0x241cb83a3073a 0x1b62008c0150d7e 0x4c3434017851a 0x1512009c40911fe) (w 0x2433f40658476 0x34623d8b208173 0x1b6207fc0530cf1 0x256a085c0ad02fa)))) (q (q (q (w 0x43405f80cb13fa 0xa3c3548a4713b2 0xc35580d110a2 0x42c1278b2102de) (w 0x1b64220867900b2 0x4456f80b9015a 0xe5c1ce80ff09be 0xe12068c0090746)) (q (w 0x3fc26f410b8a1e 0x4fe2b8833c81ff 0x4fc23a805309bd 0x42c33c867b07e2) (w 0x1a6421c80430d56 0xe740088adf01a2 0x2e400483a3072e 0x101423a80fe82af))) (q (q (w 0x155427386b5129a 0x42c33d836102ae 0x2e456f843907e2 0x4402186ab0ae2) (w 0x241ce83970746 0x1982021c0d10d32 0x1302068c3e500fe 0x2d4423480230202)) (q (w 0x1bf412585e508b2 0xa3426f85f9090a 0xbac0dd86b30802 0x143c0ca8a4706c2) (w 0x10e409286ab0cf6 0xe740088adf07e2 0x1cbc00483a3072e 0x8e33c80b90086))))))))) (q (q (q (q (q (q (q (q (w 0x11a420a8457002d 0x1aac2c3810b1336 0x126c33d80030aee 0x1cbc1ab83530d7e) (w 0x19e401186990086 0xf940088adf087a 0xe5c1ce852109be 0x4605c80090746)) (q (w 0x176c14682310495 0xe741d18289148e 0x10c3978009072e 0x4433c80230d32) (w 0x15542a4864a8023 0xfc56940178aae 0x1672011c24f12f2 0x2a4369403f802e))) (q (q (w 0x3ac36940b98132 0x16c36940ff81c2 0x10dc0fb410180ba 0x49423a88b08217) (w 0x22c4261800082af 0x1012000c15710f6 0x15d448888bf077a 0x5de029889482af)) (q (w 0x73c0bec2871035 0x5f40788278832b 0x98435f87e5032a 0x3c63a180a1016a) (w 0x20bec0b30ed1 0x276435484c908f6 0x59c02c817d021a 0x22bc1f287e50196)))) (q (q (q (w 0x3c43c683b7112a 0x112c43588951112 0x63a1843508aa 0x143c23d83ab0211) (w 0x227c41988fd1456 0x18c171802b1112 0x2cc35f88af0ed2 0x206c1278aaf0b06)) (q (w 0x6e40508287051e 0x98c00087e50e86 0x5dc43d8801125e 0x6a43a140018fca) (w 0x3c612085c68057 0x42605582590389 0xaa0bbc4b30261 0x643d80010212))) (q (q (w 0xae1c38ad5098d 0x182a084c0e3085d 0x85a0bec40308f6 0x2d8c3f441958006) (w 0x4de09b85ca835f 0x2a8209fc017027d 0x38c39741b384ae 0x155459241b781da)) (q (w 0x15bc29e88e10d8a 0x115c0d741c58a1e 0x74600187fe835f 0x7563ff85d31365) (w 0x7460ea81d10fe5 0x1ffc0e884bb042d 0x20ec1f287ee83ab 0x1ff43ff83e30a4a))))) (q (q (q (q (w 0x1aa415688dc83bb 0x124c08b84cb053a 0x1ffc0e8821703ba 0x1f243fe823905de) (w 0x1fa4190877102d6 0x174c19d81d50fea 0x3a43b841d58ffe 0x1fa40ea8a5c83bb)) (q (w 0x164400f84690f92 0x7e3ff85d30f2a 0x1f2400f831f14b9 0xa1c393401f8fd2) (w 0xc443f38b470f92 0x174c00f81d1042e 0x1e54167401f8ffe 0x7c5808117053a))) (q (q (w 0x7563ff81d1042e 0x1fa4112827b1405 0x1a7c42a87fc83c7 0x1d3423b80931222) (w 0x1c9c21381e305aa 0x1e545a3828b0fde 0xa7451d87f10fee 0x7543f48b01022e)) (q (w 0x7c14887f50ba6 0x7e3ff81d1042e 0x45e3ff84170329 0x124c25181dd00f1) (w 0x133c0d68af8832b 0x3e407982a2835b 0x27a44d640f38336 0x112423b87fd07ca)))) (q (q (q (w 0x5bc3e487ef00b2 0x2d9c3f440f98e9a 0x1fcc3e4844b051e 0x1fc40e8c7ff022e) (w 0x2ac0db40f981f2 0x45c3f980f90e4e 0x26c1bf872e83ab 0x10bc0cf839f00c2)) (q (w 0x1c9c22983fb03aa 0x45c3f987ff01f2 0x6d60da89a883ab 0x27a431d80510a22) (w 0x1a8429389870fee 0x8e4268883b142a 0x25c423b87fd07ca 0x1fa40ba81d50fe2))) (q (q (w 0x3e4393845316ce 0x20043ff87f90e9a 0x45c3f987ef003e 0x6d41ef40f98f92) (w 0x1fdc02887f913d2 0x7560538726836b 0x6d40e8c7f103a2 0x24444c387f70a22)) (q (w 0x285434f86a10a4e 0x7c40084d11076 0x1ff41f287c901f2 0x14440da41dd8fde) (w 0xac34f89110692 0x6d64f487f707ca 0x1a8c1ef89e7098d 0x6d43358a231222)))))) (q (q (q (q (q (w 0x7c40085270fee 0xf943e481170fe6 0x27a401541b58fde 0x1b1c36689870d4a) (w 0x3a43f881b5019a 0x1c9c3b88453014e 0x1fcc0ee817902d6 0x1fbc1f280f9022e)) (q (w 0x6d63e487fd0472 0xf940d683c106d5 0x108c17987e6835b 0x5ac262877109a6) (w 0x11c026818f035a 0x286433689a90e02 0x29c3f887f713d2 0x261c352834b08a6))) (q (q (w 0x1fac06686c70d9a 0x3e408b87f30ff2 0x1fbc1f2801f1002 0xdda066c7c90472) (w 0xf9450c89a9009a 0xe9c45e8aba835b 0x236436686010a26 0x19ac33486711222)) (q (w 0x19cc3178665035a 0x1fc4235847313d2 0x5e42628727014e 0x3e408b87f90fd6) (w 0xf943e4801f1002 0x3ca0bcc7f70fde 0x1dc41a584530146 0x1a8c26784930946)))) (q (q (q (w 0x6b2079c7951446 0x11cc4f4862f0cca 0x1fdc3fc87eb08d6 0x149c0bc80f303a2) (w 0x7c40081b5019a 0xf9407c81170fe6 0x7e3e487fd0fde 0x33622481d512e1)) (q (w 0x7e3f780f9003e 0x30e45f89110185 0x105403083bb00dd 0x178422583fb0912) (w 0x16d4234801c80df 0x19ac48880c30a1a 0x4ac11f80cd1352 0x17845a3872700b2))) (q (q (w 0x1fc42ba87c90ffa 0x3e400f87e900de 0x1ffc3f781170fe6 0x1bc3f889e90fee) (w 0x3e408b87f30ffe 0x761b7801f0fd2 0x7e00e81210fed 0x1a7c46485310fed)) (q (w 0x1be00e8587048a 0x1fdc1b2804f0721 0x230c1668987019e 0x1fe43f5869d0d42) (w 0x11b423c857b07ca 0x237a027c01d00de 0x11d4191801703a6 0x30e287856f07ca))))) (q (q (q (q (w 0x52c30a808d0021 0x173c2b28277069e 0x1f9c18880190b96 0x1fc402a81af06c6) (w 0x1f2419487950186 0x1ff45b18435003a 0x1fdc29087f50bb6 0x25c406187f6819b)) (q (w 0xd8c11880f38fe2 0x164a07cc01d0f92 0x1baa03ec5db00fa 0x643fb815b0a1e) (w 0x176c3ca8b63086a 0x149400e87fd07ca 0x3e43f3807d0926 0x1fd42ed87fd019a))) (q (q (w 0x124c4cf407d8a42 0x171c0e6822a819b 0xc1414b85f1011e 0xca409a85bd0a4a) (w 0x3e6187857b0b0e 0x260c4c380510391 0x3e437686ef117e 0x1fac3fb89f514c6)) (q (w 0x15ec2c387950ff2 0x1bc23d874d087a 0x1dc43f3801d0ffa 0x1c040b381070ca2) (w 0x2ec15c84cf0c5e 0x1c9c1b18059009e 0xf943e487f90fd6 0x1bc2368479087a)))) (q (q (q (w 0x1fd403e88010ffa 0x11ec305801d0a42 0x1fd400e806f08ea 0x1ff403e88010a42) (w 0x6dc58c8154809f 0x153c2de809b0156 0x74c46c86b109d2 0x14c457086db0dc2)) (q (w 0x4843f883fb02fa 0x161c3fb89f50ade 0x1ff422983e5003a 0x27c0d3801480df) (w 0x11a423d80610e9a 0x1fdc4fa856f1336 0x7c3f8844b07f6 0x1c9c1b184490fce))) (q (q (w 0x1f2402787f300de 0x7403e88010b0e 0x14843fa87fd07ca 0xd8c07d87e6802b) (w 0x1fcc249819500f2 0x3cc25187710936 0x1f440087fd002a 0x7429087f50f92)) (q (w 0x15c421b8084802b 0xfc4597401f8936 0x1fba027c4750ae2 0x8cc2a24015802a) (w 0x1f62ac85c080df 0x2162e480f10bd5 0x2dc1bf81b7085d 0x3a409840b78e5e))))))) (q (q (q (q (q (q (w 0xfec21540bb88a6 0xfac4b540f18896 0x147c295839a81e7 0x14a403b40f9953a) (w 0x13ac0fd80f904ea 0x59c26740f989ce 0xe540fc41078946 0x4ae1ae8a32822f)) (q (w 0x9e206bc0d70b79 0x2da098c25701ea 0x113405580a70136 0x2341aa40b787f6) (w 0x106078804100f2 0xa6424b82bd0609 0x161c2de8b350432 0x102046c6730caa))) (q (q (w 0x4d61fd844b00c2 0x161c23d85730325 0x5e611484dc82ab 0xd8428785f31575) (w 0x23ba0bec8bf1222 0x80c097419381d2 0x15bc007412f853e 0x3040638424801f)) (q (w 0x31e00886d08183 0xf42004c0090f7d 0x3ac57341958b2e 0x27405780c6834f) (w 0x1ccc0928734815f 0x1f5409287d6835b 0x26c055839c835f 0x6de05083f8836b)))) (q (q (q (w 0x2cd20e8c185067d 0x2d1a0e9c01b0432 0x3bc07f41d58bc2 0x2ee25980ba81ff) (w 0x3520dbc0ad036d 0x6c419340d58afe 0x7762b983a08363 0x422017c57d005d)) (q (w 0x110c03f410987fe 0x78e2ba831280ff 0xcba068c44301a1 0x110c09540eb81d6) (w 0x6562b081948257 0x55a027c437009d 0x110c061415786c2 0x34e1a680d28187))) (q (q (w 0x49a01fc575007d 0x15c400941278af6 0x7261a681c88027 0x83a046cac30119) (w 0x129406b41e98426 0x35e29f86c10726 0xd541ab815d0dad 0x7ae2c3853082bb)) (q (w 0x6542d6811104c9 0x173427885330aca 0x10a455041118b9e 0x7be4fe878a832b) (w 0x7c61f884391575 0x7ba0fbc0530fc5 0x10ba0f7c0bf0196 0x95c5334195832a))))) (q (q (q (q (w 0x2a404c86aa83f3 0x82e33389fc83f7 0x1d02106c6fb0ffd 0xa0c3f1420f850e) (w 0x86623b8506842f 0x178c2f68315156d 0x1c6412281991162 0x9ac48880570d3e)) (q (w 0x21a41f2821907be 0x20c42c1845b113a 0x100c20b87c3042e 0x7dc449843707e2) (w 0x85e456820d0fc6 0x21a4111c3e50c85 0x2274456843707e2 0x224c10b88fd0936))) (q (q (w 0x864107421783ee 0x1f8c0fb8893042e 0x8363f18283041a 0x62107c0a5137d) (w 0x160c4bc82178226 0x11dc14a89c0844b 0x6643b3878b0e32 0xfc40ad8191030a)) (q (w 0x8a60fb8893086e 0x80c09b825f048d 0x80e18883450686 0x8943ff82290031) (w 0x83440c88ad0f86 0x8940fb8204844b 0x21a2102c83111f6 0x1a7445684cf07ca)))) (q (q (q (w 0x224c21b88bb1186 0x2abc105422583ee 0x5bc0b38abf0f16 0x7412781ef044a) (w 0x7dc449849b0af6 0x206441887e3051a 0x82e10288b1041a 0x72c039805d0d55)) (q (w 0x1a7c122886880e7 0x1d9c23b89c11222 0x9ec04780730b8e 0x10dc1f88417061e) (w 0x95c45881f71126 0x83440c82550be2 0x160408c40738f86 0x21405186ab00b6))) (q (q (w 0x1cc3c582150ece 0x10dc1f887c304ae 0x22c424d820d1032 0x1ce0fb8893115a) (w 0xec047c0970d55 0x8543b380a300ce 0x14ec13c878b0486 0x10dc1f8807313fa)) (q (w 0x22c424d820d1032 0x2bc201dc1f71126 0xc3c3c5838b02d2 0x21a402b81cf04f6) (w 0x83440c87e3086e 0x7dc44983eb0936 0x1ce051808e80cf 0x19c03986910ecd)))))) (q (q (q (q (q (w 0x22c401d871907d6 0xee0fb8893115a 0x1e2c10a80a30ecd 0xec07380e10b32) (w 0x83440c843707e2 0x7dc44988b10936 0x19e1878a668077 0x23641778515041d)) (q (w 0x1a7c34e88b51222 0x5840b184cb017e 0x1d9c23b80670f16 0xfc400e824f014a) (w 0x22c424d857b086e 0xea039c1f71126 0x82c3a080730452 0x83440c88ad040a))) (q (q (w 0x864449403b9062 0xa2401d407383ee 0x87434f408f8fc6 0xec21b83f10612) (w 0x7dc44983e5113a 0xa3c1c44097915a 0x1f8c0478869012e 0x88a04bc03b041a)) (q (w 0x2274434845b00e6 0x10dc1f88403082e 0x160c449849b115a 0x25c2db85e7003a) (w 0x23c0fb803b0652 0x2064070859880e7 0x17402d86aa811f 0x25e55b89ee80bb)))) (q (q (q (w 0x198a070c1f71125 0x58e12780a90132 0x11dc249838b040d 0x1d9c1fa84a112de) (w 0x46405281fb00b6 0x221c22981f71126 0x72e056887900e6 0x221c0e580ed03f5)) (q (w 0x72e056887900e6 0x21a44b7838b0cd9 0x11dc07986a1130e 0x2bcc38c88ad0ece) (w 0x2d8c0c281990322 0x21e4039888708a6 0x179a079c1f71126 0x58c45a84310b8a))) (q (q (w 0x20c4141881901de 0x7dc5a3845301e6 0x21e403988870f86 0x3ce0e587e3015a) (w 0x124c4a0812110f9 0x15942c98b6316a2 0x2d8a0b1c87f0bb6 0x72e28485db042e)) (q (w 0x8f43f641fb8f5a 0xf5411a8185071e 0x164c2728b51110e 0x21b40fd856502c6) (w 0xc443d685db0462 0x69616f81a482c7 0x116a0dec1bd0835 0x7ee20181050a42))))) (q (q (q (q (w 0x7ec1478b671049 0x2cfc0de41fb910e 0x30c44241bd8ab2 0x7ee0fd852110fa) (w 0x1a7445f88d903d1 0x1fba102c5790d3e 0x1fd411887f10186 0x1fa41a5801d0a42)) (q (w 0x73c1ee4207802a 0x39c190890b03f2 0x1fcc21e83090ee2 0x1fc436680b70d4a) (w 0x143c1f280c30a8a 0x1f9c1a582390fea 0x81c2f387e90506 0x5400e859b0a42))) (q (q (w 0xdcc54f40158fde 0x1fdc00a87c8803b 0x128c06440158ffa 0x1fc34f40b782d6) (w 0xbe405b416b90a2 0x5d415f81be816f 0x6fe28b806e82eb 0xbbc2cf83b70b79)) (q (w 0xb6c1a3834305ca 0xf3c00642078b6e 0x21c04083b907da 0x1b4c052807100b6) (w 0x17d40c283370132 0x16042fe400d8f5a 0x110c23a89b70efe 0x3cc2ed888910da)))) (q (q (q (w 0x178c44283e50bc2 0x217443e81990f5a 0x2e40568063101a 0x21c1dc806a80e3) (w 0xb5c097822710b2 0x15c4518406b8b5a 0x178444483b701e6 0x2b443684770bb6)) (q (w 0x2943ad877f02c2 0x3242a48a308173 0x203444483b70afa 0xbbc05c85eb0bda) (w 0x66404c810100d6 0x2b443684770f5a 0x2a4006877f02c2 0x36052875b10fa))) (q (q (w 0x21f4006844310b9 0x3655680ad10da 0x342f185e500e1 0x2b3a006c7ad0332) (w 0xc34365406b8142 0x2e60e7806a80e3 0x16408681270c19 0x2b4c458849b10d2)) (q (w 0x224c21f816f0172 0x1d043f181f703de 0x2cc3b3824f01e6 0x2acc0ca40b99032) (w 0x1f0c19a8aaf0082 0x20644d983fb049e 0x10605c88870896 0x2064020806300d5)))))))) (q (q (q (q (q (w 0x3cc3f18741050e 0x12dc25983848083 0x22f4163808880d7 0x2e658c80c68113) (w 0x21fa097c0ed1631 0x65644287d705d6 0xb0c4e085571341 0x134434f89110ae2)) (q (w 0x1a7c03f875f08ea 0x56c23a83e509a2 0x43c3c4407f8322 0x2d8c03f88af0eca) (w 0x6440c2819508a6 0x65604c80c680ff 0xedc177843f0191 0x3f403180f7110a))) (q (q (w 0x1d94063816f08f6 0x22bc2c380b3016a 0x1cc23a801e83df 0x221443b88af024a) (w 0x27f43c4401f9122 0x21e2065c0bf0196 0x10220fbc88700e6 0x6a439f420b88ea)) (q (w 0x15cc2c38958841b 0x13e24d804e841f 0x3d607e80f5018d 0x1d6210bc0f30e81) (w 0x27ba10cc47508f6 0xbac44f40018002 0x21ac45787e5112a 0x1a0c1f8887e843b)))) (q (q (q (w 0x89623a83e50242 0x7c4287836103f9 0x217c43e888b0fb2 0x7f6290880e83e3) (w 0x25da113c0050e65 0x6a400a42298892 0x8b603a80148457 0x8ce3ec8289104d)) (q (w 0x216a11ac12510f9 0x143c09f4239817a 0x8f623a83f1027f 0x48409f837103bd) (w 0x10aa0efc47501a2 0x4fc1b8849307de 0x34623a80d10242 0x9062c48495119d))) (q (q (w 0x9c121c469135d 0xd9c00a866b05b6 0x20244f583e50352 0x2d9c0a48435101e) (w 0x20443e582af0bc2 0x203a013c2850806 0x91e40881490186 0x12a124c475027d)) (q (w 0x1a9c0be87990cd6 0x1d3c0cb82d9068e 0x203c2f2813f08fe 0x91c40683f10492) (w 0xd840d48447002a 0x202440885750f96 0x205c14280271032 0x10dc09f8808804f))))) (q (q (q (q (w 0x49403983f108ea 0x12e40b81fd1022 0xb1c17882f700ed 0xb0433488d9117a) (w 0x10bc24983711432 0x1d543b980e9085a 0x15442ab855907e6 0x1de1f285750042)) (q (w 0x12607680a30091 0x28641b88109085e 0x18ec3a78a2707ca 0x46203bc57500ee) (w 0x11c381818f0092 0x1d3c51389a907ce 0x1dc1f783ff0c76 0x7540ce88031036))) (q (q (w 0x203c4ba80d11032 0x114c40489eb0a42 0x9c394804b101a 0x205c3e584030aea) (w 0x129c00a40279022 0x38c055815c8093 0x202c22b800901da 0x26c0ae404b804e)) (q (w 0xfec22b8b190156 0x202c004804b00ef 0x1a7c0f3404b804e 0x11ec5b189811036) (w 0x6ec144874f1006 0x202c22b892d014e 0xc21e88190a1e 0x1f2c408804b101a)))) (q (q (q (w 0x202440b880f07ca 0x8aa025c0271016 0x11ec0aec74f0166 0x206c24d85871336) (w 0x143c2b7828516c6 0x202c40880031032 0x5f6404844907ca 0x124c4c382ff01e1)) (q (w 0xf940f5899b0dc2 0x161c2b7850f0892 0x45c58d86d681e3 0x10543a7836d013e) (w 0x11a423d813500c2 0xa145b1881b01e2 0x20243e588110012 0x1ca40be880d07f6))) (q (q (w 0x202c40b880f0096 0x178414240f1804e 0x1ca42c180f11032 0x8bc24b40f18096) (w 0xd7c1b982c5056a 0x24408d8241142a 0xf9423d816f135a 0x15bc287844900b2)) (w 0x20443e5815d0123 0x8dc0211026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9371792766791859552340),(1,16980287575),(2,116560514719828),(3,40),(4,163),(5,119860593524869),(6,7896075757791841755222),(7,14020088505353087230043),(8,80273342496881),(9,309517654545131346151762182180),(10,1474612),(11,37178453904783914190938185),(12,9445881489759424233632),(13,14093884498192559169598),(14,99135496273114493245530120),(15,9371954913422955380758),(16,1491011),(17,1148524020133961863),(18,1351821),(19,12214509622),(20,548888),(21,479172075354041372051171346722657340563524),(22,86441664369572614550798343),(23,1720444882952609847),(27,1153061705292898454),(29,1134975281657454656),(30,77681749056007523851034782),(31,940872212773703600152112701513),(32,1135024217039216764),(33,815231805896556657),(34,2576175539736601708337021558587421),(36,1474625),(37,123157517377590),(39,4686035998007800537120),(40,812122821652292774044606210053),(41,1843241),(42,140202162692289),(46,9297848144166682435708),(48,990910679573217413),(49,104465887043719),(50,13577312604387119800337),(51,869295345343127705),(53,1004420928095117412),(54,14610172612438741082118),(55,13577312604387119833129),(56,106115154460847),(57,138546787311701),(58,12886147125),(59,7933059307486447845430),(60,122060220833942),(61,77378373754328316653076637),(62,14056941461103859884100),(63,32070891245104717884996636469128405045),(65,12886237208),(66,77378373722796522057474193),(68,519972560441801814625563555334750055358508),(70,4259615217133325848005234090235629674240065566),(71,9297848146914588983350),(72,170159960956095204863065969667191207075865),(73,12544240884268099248153),(74,12544222866020157857817),(75,7121267470701176324220),(87,12147990662),(91,314473646569853337156956200991),(92,7969961829221199396996),(93,120410952949913),(94,954863732155646025),(96,14647012049144898576388),(97,37783101282034714451451945),(98,100616857968790),(99,9798992004),(100,2576168112700238546999185020272672),(101,58337423106439147537244183),(102,4523286863500661429379999558238240),(103,3813588059840100953665745196412329075820142596),(104,4381532826388754807125527554072649),(105,8052963399303364421297108674666500),(106,12617996333166656675859),(107,67798375979971741878909431214751973442),(110,864795044384989340),(111,1148518522240098457),(112,16912449632),(114,13134644792563807584292),(117,7969961814378463568007),(120,123159799316534),(121,138550613057660),(122,118209782145156),(124,19185005272035899837104745114390520800404414230301528539250746),(127,824242854582845526),(128,7895895594564756512854),(129,1148518522441425049),(131,106390158035979637335777305),(132,972895730300821651),(133,106389051208816667205836831),(135,38388006895680449608409117),(136,633902377326338801279115247778),(138,314474553264218049226603929629),(139,1144037465621373086),(141,4320603893535206942735645383507993),(142,100615381377087),(143,116010758881415),(144,37783101282034715055530057),(145,7969952793984599466096),(146,16979255381),(147,1022593786930862517658619404310),(149,102762974748764479068676169),(150,77380587498735597725696160),(151,972895731106128007),(152,118209782268051),(155,77380661420819881519218832),(159,309519165702405864438230564937),(160,1139516821281816738),(161,119302783664152),(163,9445602263833748168857),(164,15101255873),(166,100617461145637),(168,123151275712597),(170,314474552489441284032781615133),(171,126034243351507530727104548),(172,959366236633006104),(175,702645111263600673),(177,77076917076191501240639574),(178,240188176162233725025578639389),(181,2535581005434293326933119788646425),(182,8043649714781443809426),(184,202317320953929),(186,309519165702428382435561971741),(187,986407080079646870),(188,139654017433791),(189,38388006895679902000422967),(193,7181353014),(195,106390084249006641368006681),(197,9445872506202152771741),(198,139103321989273),(201,7969961819875954598024),(202,99516071067780),(205,8191327264454925795460),(207,972895731106570390),(208,139102516682905),(209,314470019017617729175188652064),(210,9445881522745444384941),(211,100617260572807),(212,434201),(213,102763306875732796233146453),(214,1139528367697231896),(215,139102583947304),(216,9445872497403442348197),(217,7969961829223414022291),(218,959380530956279942),(219,117110136160280),(222,59153181376103029644788629439710044166),(223,13577366650331427348521),(224,1153027619224346784),(225,103366375415980),(226,37783101322569310590861380),(228,3969998171224803875597914686913573309043097604),(229,9408708772937214476441),(232,7121298999746992791705),(233,115457101809206639326847023),(234,139102650900633),(238,1711436585125765173),(239,4361089484579996037265843416637513),(241,13134536697925339783204),(243,106390158035981836896362576),(244,4259926916113732481060309410252797336306876447),(245,14020097521898996146268),(246,8191327264456335212694),(247,345762279199190389668718362992123593891865),(248,67707741667894863743066165),(249,102266259734690),(251,138552828133500),(252,855784545185898643),(253,64681257979041852273532953),(255,86321931534420),(257,9445881489759424217232),(258,11601985148190550865526566700217928609338707140625),(259,4259790824104252341272619658687543902099914849),(261,102763306875732796233130066),(262,10201464885),(263,314474553264267588822505062453),(264,139654017433777),(265,1603345246199783460),(266,240188780625134525140777033757),(267,138550612819992),(268,954848891298914397),(269,633901771793472780796741034008),(270,9371954865038605066293),(271,14027366532),(272,14093884489946423025695),(273,2292162378420493932641733835374665),(274,4340745175254296985679187789127753),(275,116560514154520),(276,954846690396545097),(277,1474585),(278,12886376600),(280,17181614233),(281,123158187999285),(282,1139533865389129813),(283,130856045297830),(284,116560514179156),(286,309519165702428382436501659721),(287,1139514613868953628),(289,1878122546554642500),(290,106390158108042179981795401),(292,309519165702428382436367417417),(294,1711436585126035516),(296,972895729025867926),(297,5608377720134768689176),(301,633901773380077451713015414940),(308,13577312604388260708369),(310,13134568224770857803817),(314,14093884491595690663998),(325,17114833112),(329,100617260621959),(333,139102651064513),(338,100617260753055),(339,140200014921903),(349,29961965642268063782281230876102828140299580145668),(358,124826276857160326758129737),(360,851279847053607069),(361,16980074677),(371,1143983580222226456),(373,309519165702428380786294431785),(378,15348127970173423124560),(382,14093884494344268242975),(387,869299743725289634),(389,1148524020670759074),(396,76169447754543311553478708),(398,9335047910077265846336),(401,37783101282034714451451940),(406,1139534410984095768),(421,12080840769),(423,104465887019143),(424,35062427820024499074736153),(425,887298196832829572),(429,314471832406347149468475039769),(433,12080840759),(435,99135643833552435346219033),(436,99135164195684672134783001),(445,83572547723273),(446,869295344940499094),(449,2535581005434293326934769056317472),(466,539068416266718458408634578121970246172713),(471,1153060607593291957),(472,15385039471619571621961),(474,117108257112176),(475,1144031963700273247),(479,116011228913830),(481,9297861653862831333392),(484,115465033918149040544342047),(485,711654512695975969),(492,99516339503204),(493,12101501009351378804804),(495,102762421323925919114084425),(499,99135496273106795925676049),(500,9372081019710147657881),(512,34156139297190099395354641),(520,2150128559605231334346751075393563),(521,65288746488181015276716132),(527,12617996333166656798742),(529,7969817686545936883848),(530,1787965337157812228),(558,1819512527466643500),(562,1842030525603495980),(563,1783483730447679532),(568,14093884498192089202719),(574,7895855044022208176169),(583,911234490275623093606938165289),(587,262470492037476332793191841836),(588,119311306506264),(595,532533),(599,119304528494616),(621,15680241428790008881193),(626,1148555359906439358),(630,14020088513050473570349),(635,15906472108),(645,815235104430587928),(656,225),(663,869283249036984348),(664,14020088513050473963612),(668,314474553190503132176816201813),(678,38387564133289735922196528),(686,128150748948012475185659933),(689,1148557008100139191),(726,869298644079460514),(744,1148548761762906291),(746,633883637647924156426177716369),(748,9445602263832338882705),(750,1139514621721690274),(753,77378373754332164943773841),(756,77380661434343874742419609),(757,77378373745326065200660625),(758,77380661164111952100982929),(760,869296994543485073),(762,9445602259984048185489),(763,1148557005482795170),(767,855784545655709831),(773,84118277095452),(775,1008859096579014680),(776,2892057),(779,9408708777335999340706),(781,1008892638462525536),(783,3547423),(787,9445872513896586551469),(789,3547433),(791,14499618272979467206722),(800,3547445),(801,2048763558749591434808852929445961),(806,1148555358832697503),(822,99136086568917154631327761),(823,999917878961954966),(825,14942340130748496445506),(833,287231409033736143941413781584),(843,824242854582845512),(850,3514721),(856,3449189),(857,2535551290943898797158613677056029),(860,11363716821391711313956),(879,2576145827362085572270253016735817),(893,450613),(1027,7969961822626344386713),(1051,139646433140805),(1055,77380661294719090073796767),(1113,309521885785522518650746675232),(1114,104465887043734),(1115,14093884498194169839678),(1117,103367511432038939215175702),(1118,1720444882952806462),(1119,3416421),(1121,3383639),(1123,14093884498192760234015),(1124,3416445),(1127,2535603292888878138225496202870816),(1131,684626311486185496),(1132,3383679),(1135,309521886338996906152921006128),(1139,141304223498304),(1140,141295566454848),(1144,119307279958088),(1145,119302649348120),(1150,141295700901952),(1151,37783433354950490037330002),(1153,2393564522011669832017055712542742),(1160,3416405),(1164,3449173),(1170,65287639638491245748404252),(1172,84118277259316),(1184,119307279974472),(1190,3514709),(1198,689133764974657566),(1211,954846690396545048),(1212,1148524020133961878),(1213,1157541660923166784),(1216,15385147566807594008612),(1217,3449175),(1218,954842291477291049),(1219,3449161),(1220,240188780772721987431166410760),(1222,240188780625112002195978715144),(1229,2535603292888878138225496202870864),(1233,8389501000),(1235,2793801),(1236,99136086609457797950636040),(1241,17181630677),(1243,314474552489432276835339001887),(1252,105558821085248),(1260,3547417),(1271,103366375415972),(1272,1130522268155822230),(1277,99136086609457797950652424),(1279,5704818693),(1280,968380035039117471),(1283,968380035039142047),(1287,102762974748767778006278212),(1288,3481969),(1290,279807093454708266964170965024),(1292,99135643847065983477424198),(1294,287231408812343685460319797277),(1296,105557948440601),(1297,3481929),(1300,79172421296209),(1301,869299739899117598),(1303,864776896871931929),(1315,981897982156210240),(1316,963875879145349161),(1317,117660629778485),(1329,314473646569925403547489656873),(1330,7121289989798958989471),(1331,855784546461016217),(1335,100067638542377),(1346,17181712599),(1347,14020097521898996146236),(1352,17181712597),(1356,1144019871287582878),(1360,7969961829223414251670),(1361,9298023809294114586780),(1364,963857191877664902),(1366,15101075609),(1367,103366375415941),(1373,12544240882069076066377),(1378,3481957),(1380,972865490711134341),(1385,1148524020133937318),(1395,100617260548231),(1396,9371810781190369296534),(1398,100617462079638),(1400,240188780625112002195844497416),(1411,2048763558749443847342714987479048),(1420,972895731106103431),(1421,972895731106177159),(1425,2576175539736417191355040100188240),(1434,14093884498194169970782),(1443,17181630617),(1454,100617462005910),(1457,17114529985),(1459,16980312257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1524031 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1af4067857b091d 0x1a8c31788c31422 0x263426783730d3a 0x33e224805907ca) (w 0x2034001811b1031 0x12c39480f10896 0x202c4048817101e 0x42013c521004e)) (q (w 0x2a404c80ff15ce 0x2b142ae404b849e 0x70a078c1bb04da 0x2b9c07b8a991546) (w 0x1d6a07bc24f00c6 0x31a08dc759024a 0xb44557809d0526 0x4d61278009054a))) (q (q (w 0x5760d380a90329 0x2aa20b7c24f0e7e 0x6427985cf0296 0x176c011831115a6) (w 0x20ba011c24f12f2 0x105c011814b851e 0x3d2082c1050012 0x20bc4bc85ad155e)) (q (w 0xa9c0828885051e 0x5bc12787e10012 0x2841ad8876820b 0xbbc05780c70eca) (w 0x2abc07a88b515ce 0x1e2425180090b5a 0x21dc2ba824f1402 0x3d457380c70142)))) (q (q (q (w 0x20bc03885ad155e 0x226c0048885051e 0x5bc12787e11122 0x2b9a0bec105115e) (w 0x2d445680c703de 0x32c00f80030142 0x105c0b7824f1122 0x414457817d0af6)) (q (w 0x4940018876803f 0x5bc00f814a8197 0x1484115801f8fc2 0x64403d4105804e) (w 0x8743b285db0622 0x21dc1f8804f0d66 0x1f8444d8009076a 0x1ee4488867087a))) (q (q (w 0x1bb445d813d0035 0x10f423a81570d1e 0x22bc0ff857b093a 0x1d9438b80850bb6) (w 0x1ec0ad816102d2 0x219c03380710f12 0x540dd88910012 0x22b43f0889b003e)) (q (w 0x6e39f81a70196 0x6c03dc4a7105d 0x148400f8015020a 0x115c091401b804e) (w 0x22bc3268788820b 0x48e249849b093a 0x1e240b981050e2d 0x29c3b2810f02aa))))) (q (q (q (q (w 0x1cfc2578b63115e 0x10f403d81230352 0x32c456840310ce 0x119406b41058aca) (w 0x168445782b303a6 0x155428e851b0bb6 0x78c13680850a9e 0xf6c56286e50e2e)) (q (w 0x1a1c4a6819107ce 0x1cfc3b2866b0dda 0xd84359815707be 0x2443381230352) (w 0x6ec2bb88a1109e 0x1ec23a843707e2 0x6c2b2810510ee 0x224444d80cb115a))) (q (q (w 0x148400f80150fc2 0x3d405c401b804e 0x2407780768173 0x18405c4077804e) (w 0x52065c489013e 0x9c290801f00f6 0x3d40d980b880f7 0x5403b820c81af)) (q (w 0x22140138521003e 0xdc408441058036 0x11c063838d021f 0x2b2408c80eb0cd6) (w 0x22b423a807f02ae 0x1cfc22980ef03aa 0x21dc0d4844306c2 0x221403d8867020a)))) (q (q (q (w 0x540dd88910036 0x226c0138521003e 0x7415d401b8fc2 0x112c065401f887a) (w 0x124c4c6407b87f6 0x32e217842d06e2 0x9ea082c47502d5 0x114c533812384a2)) (q (w 0x13d4098413d81de 0x47c00841318212 0x110c32140b98172 0x129c4148821023f) (w 0x11a4246818f1452 0xa7c27b80150b66 0x2a6457485e7022e 0x9dc19c85c5064a))) (q (q (w 0xfbc1fe8493168e 0x10bc4f884310ad6 0x2e456481cd09ea 0x4cc06e414b8262) (w 0x2a6423084f70b66 0xc942f38117097e 0xde45a383390b8a 0x9ec0f6856504aa)) (q (w 0x52c5ae8279100e 0x89c09880b91592 0x6c290802700ee 0x2ba41a540dd8276) (w 0x2d9c145872b0267 0x4ec22180d10e82 0x118401e414b8e72 0x35c27a806104f6)))))) (q (q (q (q (q (w 0x26cc03c842f033e 0x52c113403d87f6 0x9c06e8731007a 0x37609d801b0a42) (w 0x47a0a5c3110349 0xd0423b82ef117a 0x17542f888d90e3a 0x2bc4267837b0d3a)) (q (w 0xb7c0a587430946 0xdf410d81e103ca 0x52e39883610bc2 0x1cac013813b0265) (w 0xd2a099c0dd08a6 0x52c39581330bee 0x50c21a80070012 0x1cc41f28739082e))) (q (q (w 0x9c00d80dd08a6 0x4cc0ef87408267 0x114c0a187390e62 0x105c00d80dd086a) (w 0x9241b0807c81bb 0x11d44bb8731007e 0x1ce42b7850f0806 0x584058871c80fb)) (q (w 0x1543a184a3099a 0xa244c0872b0d3e 0xf940db80150376 0xfec030873108d2) (w 0x143c03e82270286 0x1caa02ac739082e 0x12614d81b70092 0x9c06e80ef00e9)))) (q (q (q (w 0x14340c5871c8267 0x55c136846908ee 0x128c267869f117e 0x109c10d85630e86) (w 0x6ec0998b670bc2 0x89c1b0897707ca 0x1543a087310092 0x6c00380fd01ea)) (q (w 0x9c06e80ef0e72 0x15442ab80b68267 0xb6c251811f0e56 0x142c557874308ee) (w 0x25dc09980150bee 0x1cc41f28049044e 0x3d439c80550e82 0x2406e80ef01fa))) (q (q (w 0x126003801b004e 0x25dc2ba83611439 0x1c740af81b7044e 0x4d41f28ae70e56) (w 0x1c7c39880fb140e 0x105c025824f0e72 0x1e2c221807e80ab 0x1fe5b381850ef6)) (q (w 0x19ba05bc4a70ee9 0x4f206ec0ef08a6 0x1fc05b80dd029e 0x4c411380b91592) (w 0x105c22980ef00ee 0x6c0248055002a 0xc3c091407f804e 0x35a05bc0fb1402))))) (q (q (q (q (w 0x1d206ec0b907fe 0x6c02a8015016e 0x1fc01380490e3e 0x1594313834080eb) (w 0x1784500830f0282 0x50c03e8741045a 0x3ec06281e100ea 0x12402a807f0e3e)) (q (w 0x105c00d80270012 0x156503822a8093 0xb4060823b00d9 0x434016c1db028a) (w 0x2764315861f0822 0x14a4293836506be 0x1d640d18af10d52 0x2bc25181070372))) (q (q (w 0xbbc0e3887b13de 0x2d744bc82d715ce 0x7d4115824f116a 0x20e421a800906fa) (w 0x112c42d805907ca 0x112c438877d02ce 0x176c01b406d80aa 0x1d645a822a806f)) (q (w 0x2c1a03ec24f0455 0x2bc3ab83e500b2 0x128c1ad81a9002a 0x6c203fc1670aea) (w 0x23f404b866b0486 0x4141b480150632 0x21ac41b83e50352 0xbbc03e8ae700fe)))) (q (q (q (w 0x784194816700ea 0x10d401b800906fa 0x60c003804900da 0x25e013801b082e) (w 0x1d141278ae7015d 0x6a41b08351002a 0x15d404b877b07ca 0x1c024806d00aa)) (q (w 0x9c00d84170306 0x14a4208802c812f 0x9d40dc810d0ebe 0x71c4f783d90346) (w 0x2d7416b8ae705de 0x21140fa824f116a 0x27640b380590946 0x2364354861f0c56))) (q (q (w 0x21841f281070d3a 0xd741158037113e 0x1640b38af113fe 0x21843c184a307ca) (w 0x1540368097113e 0x105c0c1801b086a 0x241be80070092 0x82a016c027006e)) (q (w 0x32c34f83ef1222 0x1640b38571030e 0x1e0c44e84a307ca 0x2dc01b889f10c2) (w 0x22c202ac44516ce 0x1fa036c86b01a2 0x1d4177807d15ce 0x3443c54075888a))))))) (q (q (q (q (q (q (w 0x15403680750ef6 0x2d9c05b8037088a 0xce4034813880ab 0x9dc05c812905ba) (w 0xff423482190b06 0x32c4cd856b07fe 0x128c287856f0b0e 0xf94224805902ce)) (q (w 0x216c3be887b10f2 0x2d9c01e805510e2 0x79401b802d016e 0x1484013800906fa) (w 0xb600380490036 0xf402ac28f1045 0xf43be40698276 0x1ec51780ca807b))) (q (q (w 0xf9402c805507f6 0x67c243800a80db 0x2e42d83fb00c2 0x179a036c0dd00da) (w 0x1544d980790972 0x112400580dc80eb 0xf40bb807500da 0xa3c414400b80d2)) (q (w 0x2a841f78aba807b 0x54335824f1222 0x11141f281a906ce 0x9c005803d1442) (w 0x1c024801b0a42 0x2543a8400b805a 0xa3c4888ae7015e 0xd9c00a866b049e)))) (q (q (q (w 0x28841f281a906c2 0x1c024801b004e 0x124003803d005a 0x2c2258055005a) (w 0x2e0248007005a 0x8ac14780b51045 0x9c00580f50092 0x25411f402d800e)) (q (w 0x30c33588311222 0x2abc41489c906ce 0xf940d48015051e 0x12400d802d1442) (w 0x1c013800b01ea 0x2abc03885ac805b 0xb4115803d849e 0x24024800b01ea))) (q (q (w 0x47408a400b804e 0x26c34b87570022 0x126c2bd80ab014e 0x6845b1886910d6) (w 0xb6398822711e2 0x7dc28784750025 0x100c1f88437024a 0xb60dd885d005a)) (q (w 0x1260928003044d 0x218401682891041 0x89c0018a4a805b 0xc842e880de80d3) (w 0x14f43ba84930a4a 0x1a7c3628161098e 0xf9423d89810706 0x29c3a8406d8a1e))))) (q (q (q (q (w 0x1b621e806d00eb 0xfa403682c300e9 0x2924253872b1062 0x2c01681bb00d2) (w 0x6a4113801b0a42 0x129c4144069804e 0x292a034c06900db 0x1b417581f7024a)) (q (w 0x6a401680690806 0x1a6013801b0016 0x11b433985270dbd 0x298c4cd845d08f2) (w 0x10f41f2857b0b0e 0xc0c069846680db 0x261c17e81e900a2 0x1a8445f88c311b2))) (q (q (w 0x127421e869f0d3a 0x73c00840758af6 0x7e4564827b00f3 0x1740e7805e80f7) (w 0x95c564827b00bf 0x39c0c2830f0846 0x1d043c5845700ce 0x26c02f406783ee)) (q (w 0x17e047811904f6 0x26c02e82050e31 0x23c02f811905de 0x1762bd849d0156) (w 0x1d4508851300dd 0x1740ad84cf0d46 0x115c118849d11fa 0x7dc452874100ce)))) (q (q (q (w 0x6c1f280290016 0x9c024843d0652 0x284403283c280bb 0x133c34f86a31302) (w 0x6140cc8191076e 0x125a02fc50f02b6 0x151411781d9003a 0x3c0ee8479037e)) (q (w 0x26044c38a110426 0x1a8435188bf1192 0x15dc0dd83e50d3e 0x1e2032c50f087a) (w 0xdc427084f90156 0xaec4fd84e90116 0x288c5628051003a 0x1da200ec43d07ca))) (q (q (w 0x774033c06d014e 0x764292801d0dc6 0x5c40df85450a7a 0x11ec28785770376) (w 0xf9403284c708da 0x13b4033401d887a 0x84c27481dd0aaa 0x7436288bf1192)) (q (w 0x6ec1f284c708f6 0x194287843d0aee 0x28ac073807a803b 0x7424d849d076e) (w 0xa422b8b6300be 0x89c024843d07ca 0x6ec2bb805d0186 0x6c005802d00d2)))))) (q (q (q (q (q (w 0x17fa00ec0270352 0x87c043405f861e 0xcc01c84150be2 0xd3c13d83bf04aa) (w 0xacc0364067839e 0xbbc183820f03ea 0x1c7a036c57b0936 0x19c02f86f702d2)) (q (w 0x2c40ad8011039e 0x11ec38e809f00da 0x126c0f384cf08d2 0xf940148b630e86) (w 0x62033c73b087a 0x60438e40198bb6 0x134424e847b0e3e 0x212036c15b099e))) (q (q (w 0x234543406f8b02 0x1b1436188c911b2 0x235c0b482690a9a 0x11b438e806f0dee) (w 0x79c267847b08f2 0x643a1849b0af6 0x19400e806700da 0x174061850f044e)) (q (w 0xf940148009087a 0x1a42bb81bb005a 0x9c00d800b0352 0x11ec23e88de8033) (w 0x26c28785870202 0x29c44381190eb6 0x7639a81a10932 0x1c3c1db80571311)))) (q (q (q (w 0x4b42f5814708d2 0xd8444385e105be 0x74113844305d6 0x1cd42bb83e506fa) (w 0x55c17a401d9112 0xb843ad40298886 0xa42348477025a 0xf9417588870bc2)) (q (w 0x2ac113405d8376 0x39c07f83b700ba 0x11200ec735003a 0x2c1c0a140458a1e) (w 0x1144438b67086a 0x1c3c3ad823b00ae 0x6140cc8191076e 0x58c444801d02b6))) (q (q (w 0x242bb80190e6a 0x2c0d4802d07ca 0x66034801b004e 0x89a00ec17302a9) (w 0x2b22022c04f014e 0xb7400883430b02 0x7e413d837d039e 0x5a43c1830f01ce)) (q (w 0x743af8191008a 0x7624d843d0e72 0x126c2b9843d0449 0x16c008404590fe) (w 0x115c055809b0826 0x1c4c0cc8045044e 0x7643f8739003a 0x127404282150ebd))))) (q (q (q (q (w 0x2f43c1820307e2 0xdc11880e70226 0x7444f85db16c6 0x21fc21e8049113a) (w 0xb403480190e72 0x6c01380090352 0x72200cc0070016 0x1d7c3ab876100a2)) (q (w 0x11ec33486ad1306 0x22dc06481270dde 0x18c57382ef017e 0x126c2bd8587039e) (w 0x16b405080010022 0xf403880b30082 0x60018403049e 0x22cc1b2846d019d))) (q (q (w 0x126c2c38af1119e 0xf9402c850f0ade 0x20a441588331062 0xa3c21f881d1042) (w 0xc004843f0002 0x1a8c26d872a803b 0x143c24d84cf0002 0x85c3a183e5087a)) (q (w 0x2400e87310e72 0xf41f440018006 0x93c00481a7032a 0x299404083ca803b) (w 0x80457380330072 0x70c4f78011004a 0x1c405985ad0142 0x960ad824f007a)))) (q (q (q (w 0x2cc05080f70021 0x740008025016a 0x600380090006 0x209414780ad0e69) (w 0x12c39a401d804a 0x41a012c825051e 0x2fc3bf810d0c22 0x440e78ae700be)) (q (w 0x1cd4050844900b2 0x74012803d015a 0x442e888907ca 0x6003824f0012) (w 0x12c39a81fb10b9 0x57200ec87f10da 0x49411c402d849e 0xb422d85830bce))) (q (q (w 0xce0038001003a 0xc8c112849b113d 0x2f409280730ae2 0x268c0094037887a) (w 0x49421b807308ea 0xe6430885b07e2 0xe2020c5710a71 0x16b44f781b9006e)) (q (w 0x400e803300e2 0x54003824f0012 0x1401180548003 0x4a002c009044e) (w 0x6aa009c9ef0372 0x93400ec6e11232 0xfc42878013055a 0x4e23a8571086e)))))))) (q (q (q (q (q (q (q (w 0x40c019c28f0e71 0x244434f810b0f06 0x11d42b884370356 0x8a009c0131052) (w 0x1ca011c24f0396 0xcc41440138026 0x1c7421e81748067 0x1d4201bc28f0e62)) (q (w 0x2074410882b0122 0x2b401980370e56 0x8c00980050166 0x1600380090bee) (w 0x1410b828f1061 0x242fb8023000e 0x1c0008023004a 0x240058019002a))) (q (q (w 0x600d8521004e 0xb4002c28f0e6d 0x8c413800b8fb2 0x69c0ca40138012) (w 0xfc447f4019849e 0x2843ae80bd08fe 0x222c2878011015e 0x3941b281c88047)) (q (w 0x1bb437788bf1306 0x2fc3c084710952 0x18c573805f05de 0x222c2208023039e) (w 0xf42c3857b111a 0x1c42d689ef0372 0x1cdc42f8009049e 0x2c413803d0032)))) (q (q (q (w 0x21f40048013112a 0x494001886e8017 0x2e43e800b1126 0x112c1fd80b501ad) (w 0x2bb407780048027 0x2abc01e85dd104e 0x45c21940058012 0x239c503825b09ea)) (q (w 0x8241ff828f104e 0x7cc00880af13de 0x2bb457387370bba 0x1407a801904f2) (w 0x1f6400485f705a6 0x160058013049e 0x1b94072814d0b49 0x24c343894d158a))) (q (q (w 0x111c3ae847f002e 0x645738737015e 0xd842ba824f01ea 0x1cda00bc88b0a1e) (w 0xf4413828f0096 0x21bc00280e1002e 0x2c20b885f0026 0x186a002c7d90012)) (q (w 0x14bc3ae845301d6 0x143c1b080f103e2 0x222c3ec8289104e 0x2e002801510be) (w 0x2c009c1a90e6d 0x8ca005c005002a 0x21f40d4873703aa 0x540058893024a))))) (q (q (q (q (w 0x29c3ae400b800a 0x1ac435c84e8802f 0x2a1c37386e10c82 0x176c44a80170586) (w 0x384144850f104e 0x1dc118887d0006 0x542bb87d90376 0x2c437888b000a)) (q (w 0x429080270036 0x9c00280150026 0x629080010036 0x162b8856f10e1) (w 0x2b141c8804d0379 0x2252005c3611446 0x21ac21c82490a42 0x494039889f115e))) (q (q (w 0x2009c88907e2 0xa0c47e401784fe 0x1f9444f88af01a2 0x4c0008b4708a6) (w 0x21ac29088950886 0x1d0c14380008027 0xb9a009c7e50026 0x4c0008017050e)) (q (w 0x112c20a40138fca 0xdd420f401787f6 0x10dc020401981b6 0x139c2ac840c8037) (w 0x7ac37089190d62 0x143c2b885db0026 0x52011c88b1122 0x8c5a340258df6)))) (q (q (q (w 0x8e445885f06c2 0x8a013c0ed018d 0x1bec30740238292 0x4011847f0292) (w 0x1c9402987368047 0x11fc30740238046 0x217c44586fb027e 0x8c43e83f10002)) (q (w 0x8c43e81511122 0xc2c27240238a42 0x2a44399402d8a66 0x52019c5e5155a) (w 0xe637d8037815a 0x8c019873710de 0x8d443740238002 0xce0d0818d03aa))) (q (q (w 0xcb42018a850359 0x38447480330e6e 0x1df2011c3290046 0x1f62019c1250006) (w 0x429088270506 0x9c0cd40238046 0x26c0978352804f 0x5e1fd801700c2)) (q (w 0x20c00b80031049 0xf637d8000802f 0xdfc04c80a90085 0xa40eb89888083) (w 0x104014c42b0926 0x20844e483e50886 0x20bc414803d002a 0x11dc09288250f9a)))))) (q (q (q (q (q (w 0x3a401540418046 0x24443ba8a230d3e 0x88c1ef84a30d0e 0x20844e483e50886) (w 0x8c23b804107de 0x494412882f1052 0x124c05180268057 0x20bc3a882230083)) (q (w 0x10441240438886 0x26a44d38aba8083 0xfbc09d8925008e 0x155407c40458886) (w 0x236401782210b7a 0x843358669117e 0x126180857d04ce 0x1c14023818f0231))) (q (q (w 0x1dd402483e71352 0x15d44158001008a 0x1042358443105e 0x20841f7804308e6) (w 0x4943a8882507fe 0x42020c8fd1062 0x104022c0ed0146 0x20c01183ff1392)) (q (w 0x209441487cd105e 0x208c0158751024a 0x20c42c188fd002e 0xdc4022842e8083) (w 0x110c1f288291432 0x122022c8231042 0x236450788bd0256 0x15d433586691222)))) (q (q (q (w 0x11e18084a30886 0x11c50c810f0089 0x2094414882b0eea 0xf944e48831024a) (w 0x11641188210886 0x42023c09d0049 0x5fc58d80471592 0x494412804501d2)) (q (w 0x1043a888311046 0x400b88230056 0x23f4418882f0046 0x3b40da40118b06) (w 0x291c41283fb033e 0x208c24184870006 0xa200bc0830056 0xde4084804307de))) (q (q (w 0x4944e48443104a 0x1d44244831d1046 0x11a441083e5002e 0x20a42c188fd0022) (w 0x20bc3e680830046 0x9fc01b40119062 0x20a200bc7cd0002 0x208c1f880298492)) (q (w 0x10f44178011002e 0x5e41280231042 0x2084015c44301a1 0x5201bc0ad1046) (w 0x8c4148037007a 0x4600b8011105e 0x5e01380e30335 0x4941f880290075))))) (q (q (q (q (w 0x115c41288211046 0x20bc008843508a6 0x11d44db40118046 0x218443883e50886) (w 0xc40a940279136 0x64c04c816d018e 0xa60c280e91592 0x222018c035046d)) (q (w 0xfcc28b869d11b2 0x1a0c4cd84c70752 0x2b2400b849300d6 0x9c3c1818501d2) (w 0x100c2b884750886 0x161c00482670042 0x226c43083e5112e 0xd60528218804f))) (q (q (w 0x31c1bf80311631 0x1332018c0990232 0xde0ad81991452 0x2a420b895d0061) (w 0xde59a8525006e 0xae3bd802b0ef9 0xac0c280e91591 0x231c01b8493002e)) (q (w 0x1b6c37288d90d4a 0xae2be800903d6 0x742013c02710e1 0x12dc0bc82110052) (w 0x2ec56480170062 0x5e2298009030a 0x128c18081610191 0x3a400b40298afa)))) (q (q (q (w 0x1d9422180290f12 0x9c015886710ee 0x540568035014a 0x8c2db85870df6) (w 0x4a00bc4530002 0x114c00b802796c6 0xa60798024802f 0x5e00081d5002e)) (q (w 0x440008b670051 0x1bec1d780148053 0xae2f0800108d2 0x6141d2858d040d) (w 0xbc0288033084a 0x28441e4801901aa 0x230c46c82cd130e 0x91434e86a10d46))) (q (q (w 0x15fc13380210936 0x642f480128033 0x5c011800105b6 0xac01285e1086a) (w 0x21cc3ea84af10e2 0x50c47988790f52 0x44000802908ae 0xa605280248033)) (q (w 0x19ac336800d0e1d 0x1bec00a84770762 0x22141b080290236 0x6bc21a894110fe) (w 0x100c0fb8b67024a 0x5c01180010032 0x2c371400d8022 0x9240e2803f078e))))))) (q (q (q (q (q (w 0x11d428783610242 0x221443f800b87ca 0x22043eb84350033 0x8c22b801710da) (w 0xae30b85e28053 0x6642f686fb002a 0x1a1c51183e70e2e 0xd8400984050bb6)) (q (w 0x226c23a817b07e2 0x8c00084af0fc2 0x115c0028029086a 0xac2f6402f8012) (w 0x16140b980cc8057 0xc54016875f0222 0x16b416b82d90382 0x176c0158713055a))) (q (q (w 0xc60b2875e805b 0xd0c18b8783014a 0x176c0118001005a 0x6440188782805b) (w 0x4c124802d030a 0x8c000817b07e2 0x6644c28a14805b 0x5cc305403182b6)) (q (w 0x10d43868985142a 0xce287825908ae 0xde009897b0055 0xdc01dc49b1645) (w 0x21c428780310066 0x10d401a802d0faa 0x2422b80050052 0x44006802f07ca)))) (q (q (q (w 0x1600080250046 0x61418b85d9026d 0x5a42f6870a8013 0x127406c890302b6) (w 0x161415680090ef6 0x15fc3d28531049a 0x6c00985db003a 0x11d41f888611346)) (q (w 0x23c443389410ae2 0x8c0008435000a 0x9a002c00d0022 0x2643380230036) (w 0x2400086fb1251 0x62004c01710ba 0x6622187d71102 0x400c817b004d))) (q (q (w 0x6600480170046 0x6e008800516c5 0x266c23d86fb0c15 0x64000843d0936) (w 0xf9400d80130b0e 0x24287856f0046 0x26008800d000a 0x4004803910d9)) (q (w 0x340028019002e 0x2b453740098022 0x99c00487db10e2 0x400880050032) (w 0xe443b4009801a 0x3400280190012 0x2002c0010022 0x1c7a004c00506c6))))) (q (q (q (q (w 0x354249849d107e 0x230c4c3800f003e 0x1b1436186c71192 0xdec200854506ca) (w 0x8401586f711ae 0x10f4391873b04ce 0x3639f850f07ca 0x1c7c24e80d90391)) (q (w 0x1442a288d70312 0x22fc46189871422 0x1a7c34e86a10d46 0x10f42bf873b00da) (w 0x3e39f850f07ca 0x32008c47b02b1 0x4a006c00f0bb6 0x143c008800d0076))) (q (q (w 0x15bc004873f07ca 0x1ccc39c80030e82 0x1439587250002 0x1ce2001c023087a) (w 0x4943a0873f047a 0x14011843d0006 0x26221800a8007 0x231c38f8b1b036d)) (q (w 0x4c0f586db11b2 0x1cac000801116c6 0x2439983fb0286 0x8c39d87250e7e) (w 0xd8c00280030e6a 0x1cd2004c0050002 0x1cac3a080030536 0x17841d74003800a)))) (q (q (w 0x1cac3a0800106c6 0x1c7a005c0050012 0x26a4251837b0bea 0x1c8c335869f098e) (w 0x5412983b107ca 0xd8400584690df6 0x178400187330452 0x8c00080090e82)) (q (w 0x1439f872b0e4a 0x1439880050e72 0xc14180068007 0xa1c00340038002) (w 0x30002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h74 h115 h116 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u114 := (R u124 (R u116 (R u115 Z2675 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1524031 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),Z2112,Z3372⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u28 Z1397 28),Z2358,Z3707⟩,⟨Z560,Z1572,(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨Z806,(R Z1813 u100 100),(R u124 (R u116 Z3095 116) 124),Z3972⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4067 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),Z2193,Z3475⟩,⟨⟨(R u74 Z495 74),(R Z4154 u120 120),(R u74 Z495 74),(R u74 Z495 74)⟩,(R u85 Z1478 85),Z2391,Z3760⟩,⟨Z622,Z1598,Z2778,Z3920⟩,⟨Z825,(R u101 Z1896 101),(R Z3181 u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,Z2232,Z3570⟩,⟨Z513,Z1518,Z2434,Z3825⟩,⟨Z740,(R Z1654 u92 92),(R Z2882 u52 52),Z3938⟩,⟨Z926,(R u37 Z1969 37),(R Z3236 u64 64),Z4013⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4106 u100 100) u114 114),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u74 Z1322 74),(R u101 Z2304 101),Z3620⟩,⟨Z541,Z1542,Z2488,Z3876⟩,⟨Z781,Z1726,(R u121 Z2939 121),Z3955⟩,⟨(R u85 Z1060 85),Z2023,(R u124 Z3303 124),(R (R Z4030 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4053 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R Z2140 u10 10),Z3399⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R u28 Z1405 28),Z2374,Z3713⟩,⟨(R u28 Z573 28),Z1582,(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z811,Z1840,(R u57 Z3111 57),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4071 u114 114),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1170 85),Z2214,Z3512⟩,⟨⟨(R u74 Z499 74),Z4160,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u85 Z1487 85),Z2401,Z3764⟩,⟨(R Z670 u69 69),Z1606,Z2815,Z3924⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z3187,Z3996⟩⟩,⟨⟨⟨Z146,Z4092,Z146,Z146⟩,Z1235,Z2241,Z3586⟩,⟨Z518,Z1524,Z2457,Z3829⟩,⟨Z756,Z1659,(R u57 Z2915 57),Z3942⟩,⟨(R Z962 u51 51),(R u37 Z1974 37),(R Z3258 u123 123),(R Z4017 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z4112 u100 100),Z290,Z290⟩,(R u28 Z1347 28),Z2329,Z3652⟩,⟨Z545,Z1546,(R Z2563 u52 52),Z3880⟩,⟨Z786,Z1732,(R u121 Z2943 121),Z3960⟩,⟨(R u85 Z1065 85),Z2030,Z3319,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4057 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u74 Z2150 74),Z3434⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4137 u120 120),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R (R u28 Z1416 28) u60 60),Z2381,Z3719⟩,⟨(R u74 Z595 74),Z1586,Z2765,Z3909⟩,⟨Z815,(R Z1844 u52 52),(R u121 Z3132 121),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,(R Z2221 u123 123),Z3521⟩,⟨⟨(R u74 Z503 74),Z4167,(R u74 Z503 74),(R u74 Z503 74)⟩,Z1506,Z2420,Z3778⟩,⟨(R Z697 u10 10),(R Z1630 u64 64),(R u115 Z2849 115),(R Z3928 u100 100)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R Z3207 u122 122),Z4000⟩⟩,⟨⟨⟨Z157,(R Z4096 u120 120),Z157,Z157⟩,(R u121 Z1268 121),Z2256,Z3608⟩,⟨Z522,Z1532,(R Z2461 u64 64),Z3840⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),(R u57 Z2921 57),Z3946⟩,⟨(R Z983 u84 84),(R u101 Z1995 101),(R Z3263 u123 123),(R Z4021 u84 84)⟩⟩,⟨⟨⟨Z331,(R Z4116 u114 114),Z331,Z331⟩,Z1381,Z2335,Z3658⟩,⟨Z550,Z1557,(R u116 (R u115 Z2626 115) 116),Z3884⟩,⟨Z791,Z1765,(R u57 Z2952 57),Z3964⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),Z3327,Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R u21 Z1144 21),Z2185,Z3446⟩,⟨⟨(R u74 Z488 74),(R Z4143 u114 114),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u21 Z1449 21),Z2387,Z3733⟩,⟨(R Z616 u92 92),Z1591,Z2769,Z3916⟩,⟨Z820,(R u101 Z1891 101),Z3155,Z3986⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,Z2225,Z3551⟩,⟨(R u74 Z507 74),Z1513,Z2427,Z3810⟩,⟨Z721,Z1642,Z2862,(R Z3932 u114 114)⟩,⟨Z883,(R u101 Z1935 101),(R Z3232 u64 64),Z4007⟩⟩,⟨⟨⟨Z161,Z4102,Z161,Z161⟩,Z1288,(R u124 Z2268 124),Z3614⟩,⟨Z531,Z1538,Z2472,Z3868⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u57 Z2926 57),Z3950⟩,⟨(R u28 Z1006 28),Z2011,(R u124 Z3296 124),(R Z4025 u84 84)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4122,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1391 u92 92) u123 123),Z2343,Z3666⟩,⟨Z556,Z1563,(R (R u115 Z2646 115) u123 123),Z3896⟩,⟨Z796,(R u115 Z1808 115),(R u57 Z2956 57),Z3968⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3335,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),Z2117,Z3378⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R u28 Z1399 28),Z2361,Z3708⟩,⟨Z561,Z1573,(R u37 (R u21 Z2720 21) 37),Z3902⟩,⟨Z808,Z1822,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4068,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1166 85),Z2194,Z3505⟩,⟨⟨(R u74 Z496 74),(R Z4155 u120 120),(R u74 Z496 74),(R u74 Z496 74)⟩,(R u85 Z1481 85),Z2392,Z3761⟩,⟨Z625,Z1599,(R (R Z2802 u114 114) u120 120),Z3921⟩,⟨Z826,(R u101 Z1898 101),(R Z3182 u64 64),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,Z2234,Z3578⟩,⟨Z515,Z1519,Z2435,Z3826⟩,⟨Z747,(R Z1655 u92 92),(R (R Z2884 u52 52) u64 64),Z3939⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1970 37),Z3240,Z4014⟩⟩,⟨⟨⟨Z247,(R Z4108 u100 100),Z247,Z247⟩,(R u74 Z1331 74),(R u101 Z2310 101),Z3635⟩,⟨Z542,Z1543,(R Z2511 u51 51),Z3877⟩,⟨Z782,Z1727,(R u121 Z2940 121),Z3956⟩,⟨(R u85 Z1061 85),Z2025,Z3306,(R Z4032 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R Z2141 u10 10),Z3424⟩,⟨⟨Z406,(R Z4133 u114 114),Z406,Z406⟩,(R u28 Z1406 28),Z2375,Z3715⟩,⟨(R u28 Z582 28),Z1583,(R u101 (R u85 Z2746 85) 101),(R Z3906 u100 100)⟩,⟨Z812,(R Z1841 u52 52),(R u57 Z3112 57),Z3979⟩⟩,⟨⟨⟨Z88,Z4073,Z88,Z88⟩,Z1180,(R Z2217 u123 123),Z3515⟩,⟨⟨(R u74 Z500 74),Z4161,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u85 Z1488 85),Z2414,Z3774⟩,⟨Z671,(R u28 Z1612 28),Z2826,Z3925⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z3188,Z3997⟩⟩,⟨⟨⟨Z150,Z4093,Z150,Z150⟩,(R u57 Z1239 57),(R u124 Z2252 124),Z3587⟩,⟨Z519,Z1527,(R Z2458 u64 64),Z3830⟩,⟨Z757,(R u37 (R u1 Z1666 1) 37),(R u57 Z2917 57),(R Z3943 u84 84)⟩,⟨Z979,Z1983,(R Z3259 u123 123),(R Z4018 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4113 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1353,Z2330,Z3653⟩,⟨Z546,Z1547,(R Z2565 u52 52),Z3881⟩,⟨Z787,Z1735,(R u121 Z2944 121),Z3961⟩,⟨(R u85 Z1066 85),Z2031,Z3321,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R u74 Z2156 74),Z3436⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4139,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R u28 Z1419 28) u60 60),Z2382,Z3721⟩,⟨Z598,Z1587,Z2766,(R Z3910 u114 114)⟩,⟨Z816,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4078,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R Z2222 u123 123),Z3524⟩,⟨(R u74 Z504 74),Z1507,Z2421,Z3780⟩,⟨(R u74 Z709 74),Z1634,(R u115 Z2850 115),Z3929⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1915 37),(R Z3209 u122 122),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,(R u121 Z1271 121),(R u124 Z2259 124),Z3609⟩,⟨Z525,Z1533,Z2464,Z3854⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u57 Z2922 57),Z3947⟩,⟨(R u28 Z1000 28),(R u101 Z1997 101),(R u124 Z3291 124),(R (R Z4022 u84 84) u100 100)⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,Z1384,Z2340,Z3661⟩,⟨Z551,Z1560,(R u116 (R u115 Z2627 115) 116),Z3885⟩,⟨Z792,Z1770,(R u57 Z2953 57),Z3965⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z3328,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1145 21),Z2188,Z3454⟩,⟨⟨(R u74 Z489 74),(R (R Z4144 u114 114) u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,(R u21 Z1456 21),Z2388,Z3756⟩,⟨Z618,Z1592,Z2770,Z3917⟩,⟨Z821,(R u101 Z1892 101),Z3158,Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,Z2227,Z3566⟩,⟨(R u74 Z509 74),Z1514,Z2429,Z3816⟩,⟨Z724,Z1647,Z2869,Z3934⟩,⟨Z898,(R u101 Z1937 101),(R Z3233 u64 64),Z4008⟩⟩,⟨⟨⟨Z172,(R Z4103 u100 100),Z172,Z172⟩,(R u28 Z1299 28),(R Z2271 u100 100),Z3615⟩,⟨Z532,Z1539,Z2474,Z3873⟩,⟨Z777,Z1712,(R u57 Z2927 57),Z3951⟩,⟨(R Z1012 u52 52),Z2016,(R u124 Z3297 124),(R (R Z4026 u84 84) u114 114)⟩⟩,⟨⟨⟨Z365,Z4123,Z365,Z365⟩,(R (R Z1392 u92 92) u123 123),Z2345,Z3668⟩,⟨Z557,Z1566,Z2700,Z3897⟩,⟨Z797,Z1809,(R u57 Z3011 57),(R Z3969 u100 100)⟩,⟨(R u21 Z1083 21),(R u121 Z2093 121),Z3337,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z2138,Z3385⟩,⟨⟨Z403,(R Z4129 u120 120),Z403,Z403⟩,(R u28 Z1400 28),Z2365,Z3710⟩,⟨Z565,Z1574,(R u101 (R u85 Z2736 85) 101),Z3903⟩,⟨Z809,Z1825,Z3105,Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),Z2195,Z3508⟩,⟨⟨(R u74 Z497 74),Z4158,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u85 Z1482 85),Z2394,Z3762⟩,⟨(R Z644 u5 5),Z1603,Z2806,(R Z3922 u84 84)⟩,⟨Z827,(R u101 Z1901 101),Z3183,(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4087 u114 114),Z139,Z139⟩,(R (R Z1230 u84 84) u120 120),Z2236,Z3582⟩,⟨Z516,Z1520,Z2439,Z3827⟩,⟨Z748,(R Z1657 u92 92),(R (R Z2885 u52 52) u64 64),Z3940⟩,⟨(R (R Z933 u84 84) u114 114),(R u37 Z1971 37),Z3247,Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4109 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3644⟩,⟨Z543,Z1544,Z2551,Z3878⟩,⟨Z783,Z1728,(R u121 Z2941 121),(R Z3957 u120 120)⟩,⟨(R u85 Z1062 85),Z2028,(R u124 Z3309 124),(R Z4033 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R Z2142 u10 10),Z3432⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4135,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u28 Z1408 28),Z2377,Z3716⟩,⟨(R Z587 u10 10),Z1584,Z2753,Z3907⟩,⟨Z813,(R Z1842 u52 52),(R u57 Z3117 57),Z3980⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R Z2219 u123 123),Z3517⟩,⟨⟨(R u74 Z501 74),(R Z4163 u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1500,Z2415,Z3775⟩,⟨(R Z693 u10 10),(R u28 Z1617 28),(R Z2829 u51 51),Z3926⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R Z3205 u122 122),Z3998⟩⟩,⟨⟨⟨Z151,Z4094,Z151,Z151⟩,(R u57 Z1245 57),Z2253,Z3598⟩,⟨Z520,Z1529,(R Z2459 u64 64),Z3831⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),(R u57 Z2919 57),Z3944⟩,⟨(R u115 Z980 115),(R u101 Z1985 101),(R Z3260 u123 123),(R Z4019 u84 84)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4114,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1367,Z2332,Z3654⟩,⟨Z547,Z1550,(R Z2567 u52 52),Z3882⟩,⟨Z788,(R (R Z1761 u100 100) u114 114),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3962⟩,⟨(R u85 Z1068 85),(R (R Z2058 u100 100) u120 120),Z3322,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1132 21),(R Z2164 u122 122),Z3437⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u28 Z1420 28) u60 60),Z2383,Z3722⟩,⟨(R u74 Z602 74),Z1588,Z2767,Z3913⟩,⟨Z817,(R u101 Z1889 101),(R u121 Z3138 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4079 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2223,Z3525⟩,⟨(R u74 Z505 74),Z1510,Z2425,Z3782⟩,⟨(R u74 Z710 74),Z1636,Z2852,Z3930⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R Z3210 u122 122),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,(R u121 Z1274 121),(R u124 Z2261 124),Z3611⟩,⟨Z528,Z1536,Z2468,Z3861⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z3948⟩,⟨Z1001,(R u101 Z1998 101),Z3293,(R Z4023 u84 84)⟩⟩,⟨⟨⟨Z335,Z4119,Z335,Z335⟩,(R (R Z1389 u92 92) u123 123),Z2341,Z3663⟩,⟨Z554,Z1561,(R u116 (R u115 Z2630 115) 116),Z3886⟩,⟨Z793,Z1774,(R u57 Z2954 57),Z3966⟩,⟨Z1076,(R u57 Z2074 57),Z3331,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1156 85),Z2191,Z3458⟩,⟨⟨(R u74 Z491 74),(R Z4146 u114 114),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u21 Z1461 21),Z2389,Z3758⟩,⟨Z619,Z1596,Z2771,Z3918⟩,⟨Z822,(R u101 Z1894 101),(R Z3179 u64 64),Z3988⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,Z2228,Z3568⟩,⟨(R u74 Z510 74),Z1515,Z2430,Z3820⟩,⟨Z730,Z1652,(R (R Z2880 u52 52) u64 64),Z3935⟩,⟨Z899,(R u101 Z1939 101),(R Z3234 u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z178,(R Z4104 u100 100),Z178,Z178⟩,(R Z1313 u10 10),(R u37 Z2281 37),Z3618⟩,⟨Z533,Z1540,Z2477,Z3874⟩,⟨Z778,Z1723,(R u57 Z2928 57),Z3952⟩,⟨(R u21 Z1046 21),Z2017,Z3300,(R Z4028 u84 84)⟩⟩,⟨⟨⟨Z366,Z4124,Z366,Z366⟩,(R u28 Z1395 28),Z2346,Z3670⟩,⟨Z558,Z1569,(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨Z798,(R u115 Z1810 115),(R u57 Z3012 57),Z3970⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3339,(R Z4046 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R Z2139 u10 10),Z3388⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,(R u28 Z1402 28),Z2372,Z3712⟩,⟨(R u28 Z571 28),Z1580,(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨Z810,(R Z1839 u52 52),(R u57 Z3106 57),Z3976⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4070,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1169 85),Z2203,Z3509⟩,⟨⟨(R u74 Z498 74),Z4159,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u85 Z1484 85),Z2399,Z3763⟩,⟨(R Z669 u69 69),Z1605,Z2814,Z3923⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),(R Z3184 u64 64),Z3995⟩⟩,⟨⟨⟨Z141,(R Z4088 u114 114),Z141,Z141⟩,(R (R Z1231 u84 84) u120 120),Z2238,Z3583⟩,⟨Z517,Z1521,(R Z2456 u64 64),Z3828⟩,⟨Z749,(R Z1658 u92 92),(R u57 Z2914 57),Z3941⟩,⟨Z936,(R u37 Z1972 37),Z3257,Z4016⟩⟩,⟨⟨⟨Z287,(R (R Z4110 u100 100) u120 120),Z287,Z287⟩,Z1341,Z2325,Z3645⟩,⟨Z544,Z1545,(R Z2562 u52 52),Z3879⟩,⟨Z784,Z1729,(R u121 Z2942 121),Z3959⟩,⟨(R u85 Z1064 85),Z2029,(R Z3314 u120 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R Z2143 u10 10),Z3433⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4136,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u28 Z1411 28),Z2378,Z3718⟩,⟨(R u74 Z592 74),Z1585,Z2764,Z3908⟩,⟨Z814,(R Z1843 u52 52),(R u57 Z3118 57),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4075 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1189,(R Z2220 u123 123),Z3519⟩,⟨⟨(R u74 Z502 74),(R Z4164 u120 120),(R u74 Z502 74),(R u74 Z502 74)⟩,Z1503,Z2418,Z3776⟩,⟨(R Z694 u10 10),(R u28 Z1623 28),(R Z2832 u51 51),Z3927⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1912 37),(R Z3206 u122 122),Z3999⟩⟩,⟨⟨⟨Z156,(R Z4095 u120 120),Z156,Z156⟩,(R u121 Z1265 121),(R u124 Z2255 124),Z3604⟩,⟨Z521,Z1530,(R Z2460 u64 64),Z3833⟩,⟨Z760,(R u37 (R u1 Z1677 1) 37),(R u57 Z2920 57),Z3945⟩,⟨(R u115 Z982 115),(R u101 Z1986 101),(R Z3262 u123 123),(R Z4020 u84 84)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4115,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1378,Z2333,Z3656⟩,⟨Z548,Z1553,(R u116 (R u115 Z2624 115) 116),Z3883⟩,⟨Z790,(R (R Z1762 u100 100) u114 114),(R u57 Z2951 57),(R Z3963 u84 84)⟩,⟨(R u85 Z1069 85),Z2064,Z3325,(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4061 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2170,Z3439⟩,⟨⟨(R u74 Z486 74),(R Z4142 u114 114),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1447,Z2385,Z3724⟩,⟨(R u74 Z604 74),Z1589,Z2768,(R Z3914 u120 120)⟩,⟨Z819,(R u101 Z1890 101),(R u121 Z3144 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4080 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,Z2224,Z3546⟩,⟨(R u74 Z506 74),Z1512,Z2426,Z3783⟩,⟨(R u74 Z714 74),Z1641,(R Z2856 u120 120),Z3931⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),Z3211,Z4006⟩⟩,⟨⟨⟨Z160,Z4101,Z160,Z160⟩,(R u121 Z1277 121),(R u124 Z2265 124),Z3613⟩,⟨Z530,Z1537,Z2471,Z3866⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),(R Z3949 u100 100)⟩,⟨(R u28 Z1003 28),(R u101 Z2000 101),Z3294,(R Z4024 u84 84)⟩⟩,⟨⟨⟨Z344,(R Z4120 u120 120),Z344,Z344⟩,(R (R Z1390 u92 92) u123 123),Z2342,Z3665⟩,⟨Z555,Z1562,(R u115 Z2636 115),Z3895⟩,⟨Z795,(R Z1791 u51 51),(R u57 Z2955 57),Z3967⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3333,(R Z4042 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4066,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1157 85),Z2192,Z3467⟩,⟨⟨(R u74 Z492 74),(R Z4147 u114 114),(R u74 Z492 74),(R u74 Z492 74)⟩,(R u85 Z1475 85),Z2390,Z3759⟩,⟨Z621,Z1597,Z2777,Z3919⟩,⟨Z823,(R u101 Z1895 101),(R Z3180 u64 64),Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,Z2230,Z3569⟩,⟨Z512,Z1516,Z2432,Z3823⟩,⟨Z736,(R Z1653 u92 92),(R (R Z2881 u52 52) u64 64),(R Z3936 u120 120)⟩,⟨Z901,Z1958,(R Z3235 u64 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4105 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u74 Z1320 74),Z2299,Z3619⟩,⟨Z539,Z1541,Z2484,Z3875⟩,⟨Z780,Z1724,(R u57 Z2929 57),(R Z3953 u114 114)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,(R u124 Z3302 124),(R Z4029 u84 84)⟩⟩,⟨⟨⟨Z378,(R Z4125 u114 114),Z378,Z378⟩,(R u28 Z1396 28),Z2348,Z3680⟩,⟨Z559,Z1571,(R u37 (R u21 Z2716 21) 37),(R Z3900 u84 84)⟩,⟨Z804,(R u115 Z1811 115),(R u57 Z3015 57),Z3971⟩,⟨(R u21 Z1086 21),(R u121 Z2106 121),Z3341,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
