import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1511454 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117051) (lf 132507124990128) (lf 12214362166)) (node (lf 103914386137229) (lf 1925327) (lf 8389533793) (lf 131956697071716)) (node (lf 26940786647049) (lf 1761433) (lf 3424599) (lf 26940786647049)) (node (lf 11363716796102272647188) (lf 15101321425) (lf 105563585773596) (lf 11363716796102272647188))) (node (node (lf 13221798021) (lf 12953460897) (lf 2056419) (lf 123158187999296)) (node (lf 53328528793617) (lf 14966989007) (lf 3178761) (lf 53328528793617)) (node (lf 11879686309) (lf 1810525) (lf 3539301) (lf 11879686309)) (node (lf 1499289) (lf 129757741613220) (lf 11274616867) (lf 1499289))) (node (node (lf 927837190414786694) (lf 97926681079912863791333380) (lf 8389615707) (lf 15302418532)) (node (lf 319523) (lf 132505178595473) (lf 3391797) (lf 319523)) (node (lf 12819226791) (lf 123709890863261) (lf 3441021) (lf 12819226791)) (node (lf 12550824091) (lf 1925347) (lf 15033720928) (lf 12550824091))) (node (node (lf 47832446984211) (lf 7896134315035445444742) (lf 139105000063196) (lf 131955623329876)) (node (lf 125905692598437) (lf 12544308438262509764628) (lf 3375433) (lf 125905692598437)) (node (lf 132504104607919) (lf 69825364418591) (lf 12886147136) (lf 132504104607919)) (node (lf 106115557073053) (lf 1957999) (lf 123156577386536) (lf 106115557073053)))) (node (node (node (lf 1597573) (lf 140200686117023) (lf 958547) (lf 117659958689846)) (node (lf 8117414157133615939724) (lf 6241755205) (lf 3162371) (lf 16912449643)) (node (lf 11342766245) (lf 1843401) (lf 3178845) (lf 11342766245)) (node (lf 846776247694688404) (lf 1013431976714698912) (lf 131951865233436) (lf 846776247694688404))) (node (node (lf 13355786375) (lf 680003) (lf 137454121795762) (lf 131954281152576)) (node (lf 106113677910173) (lf 13893165199) (lf 3178789) (lf 106113677910173)) (node (lf 11611185293) (lf 53332555767885) (lf 3342703) (lf 11611185293)) (node (lf 1581225) (lf 15168225446) (lf 12214255651) (lf 1581225))) (node (node (lf 82814444134824463330082835) (lf 7822338331541218279556) (lf 17114833147) (lf 17046683715)) (node (lf 1368227) (lf 8265082710607389065360) (lf 3522869) (lf 1368227)) (node (lf 16040583343) (lf 139103053652125) (lf 3539327) (lf 16040583343)) (node (lf 68723570860085) (lf 139104396091621) (lf 16107044899) (lf 68723570860085))) (node (node (lf 100615985488007) (lf 12101532526851584983048) (lf 2089087) (lf 125358687682646)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3162443) (lf 6641602578041397330052)) (node (lf 132504104607889) (lf 123710025097375) (lf 14228324436) (lf 132504104607889)) (node (lf 139100905971869) (lf 16175194287) (lf 100067638165556) (lf 139100905971869)))) (node (node (node (lf 1335443) (lf 105015642808479) (lf 974899) (lf 131953610063926)) (node (lf 86441664369572614550798358) (lf 14832738501) (lf 3252619) (lf 139654083887216)) (node (lf 1433773) (lf 1794139) (lf 3408225) (lf 1433773)) (node (lf 11437512784544503578646) (lf 1876069) (lf 105563719991326) (lf 11437512784544503578646))) (node (node (lf 1122313) (lf 1728707) (lf 7852564565) (lf 13423370312)) (node (lf 106113677910161) (lf 1712209) (lf 3506473) (lf 106113677910161)) (node (lf 15906218125) (lf 51132995575837) (lf 3391859) (lf 15906218125)) (node (lf 4228358203) (lf 57731139051561) (lf 1597603) (lf 4228358203))) (node (node (lf 46731190509587) (lf 47834058006599) (lf 17114816699) (lf 123158724870216)) (node (lf 29140078370853) (lf 14698602707) (lf 3506487) (lf 29140078370853)) (node (lf 26941189333009) (lf 53332690034775) (lf 139647641436176) (lf 26941189333009)) (node (lf 33538661785629) (lf 139104396091565) (lf 17046683683) (lf 33538661785629))) (node (node (lf 17044376608787) (lf 14027399365) (lf 140204511707326) (lf 139652339056726)) (node (lf 30239321546759) (lf 12618104422856248672278) (lf 3342667) (lf 30239321546759)) (node (lf 3691405331) (lf 140202699579599) (lf 1245291) (lf 3691405331)) (node (lf 35738356244535) (lf 17114718415) (lf 116560312827956) (lf 35738356244535)))) (node (node (node (lf 4630814725) (lf 9371810785588751548590) (lf 811091) (lf 13087801408)) (node (lf 8191210140627843104918) (lf 15906480269) (lf 3416479) (lf 8191210140627843104918)) (node (lf 4094042157) (lf 14967070875) (lf 3375461) (lf 4094042157)) (node (lf 855784546461073558) (lf 107598678076773038304034852) (lf 123155906297886) (lf 855784546461073558))) (node (node (lf 9740061023700435124228) (lf 55531042054213) (lf 8523800631) (lf 14362894422)) (node (lf 123705863938201) (lf 53331750363153) (lf 3260715) (lf 123705863938201)) (node (lf 7449468943) (lf 123709890977949) (lf 3187075) (lf 7449468943)) (node (lf 12819341499) (lf 909419) (lf 14228414548) (lf 12819341499))) (node (node (lf 46732801187861) (lf 13893181639) (lf 114852565098911132447113276) (lf 117661971955796)) (node (lf 55528088969221) (lf 12544308438262509879364) (lf 3547567) (lf 55528088969221)) (node (lf 62125695672361) (lf 69825364451415) (lf 1335448) (lf 62125695672361)) (node (lf 106115557187741) (lf 139104127393965) (lf 105564391079976) (lf 106115557187741))) (node (node (lf 120407194837147) (lf 1695949) (lf 8523849793) (lf 131956428636256)) (node (lf 11745419399) (lf 14430036119) (lf 3490133) (lf 11745419399)) (node (lf 1482805) (lf 1843297) (lf 17046896766) (lf 1482805)) (node (lf 69823216705591) (lf 1974385) (lf 131953475846196) (lf 69823216705591))))) (node (node (node (node (lf 1106053) (lf 140200686117047) (lf 1085498367919390896) (lf 13087719478)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 8389533761) (lf 138553766936676)) (node (lf 10920940892388331929636) (lf 1843413) (lf 3473751) (lf 10920940892388331929636)) (node (lf 11363716799950764670996) (lf 15101321377) (lf 13087506460) (lf 11363716799950764670996))) (node (node (lf 2617319431) (lf 869299194305052832) (lf 2056371) (lf 125357211287616)) (node (lf 53328528777233) (lf 16040730831) (lf 3522835) (lf 53328528777233)) (node (lf 12685025453) (lf 53332555817045) (lf 3342697) (lf 12685025453)) (node (lf 1581237) (lf 16040648871) (lf 11275624488) (lf 1581237))) (node (node (lf 6493974569610265067656) (lf 125907840344261) (lf 8389615675) (lf 16107044931)) (node (lf 417827) (lf 132506252353741) (lf 3424565) (lf 417827)) (node (lf 11745419407) (lf 139103322218653) (lf 3359103) (lf 11745419407)) (node (lf 16845856923) (lf 2056427) (lf 15301640227) (lf 16845856923))) (node (node (lf 47830836371463) (lf 1646665) (lf 139105000063164) (lf 138552693194836)) (node (lf 125905424130181) (lf 14832804037) (lf 3408201) (lf 125905424130181)) (node (lf 132503030849681) (lf 105785658228184424664121374) (lf 1245251) (lf 132503030849681)) (node (lf 139101174472877) (lf 13503521126143666798638) (lf 131952670539816) (lf 139101174472877)))) (node (node (node (lf 1204359) (lf 105015911309471) (lf 958515) (lf 123157516910646)) (node (lf 8117414155484147122316) (lf 14027432133) (lf 3187075) (lf 17046683755)) (node (lf 11879653543) (lf 1843353) (lf 3277149) (lf 11879653543)) (node (lf 1499191) (lf 1859683) (lf 139648446742556) (lf 1499191))) (node (node (lf 13355835527) (lf 811075) (lf 8389566565) (lf 138551351017536)) (node (lf 123705863954589) (lf 16040845519) (lf 3227941) (lf 123705863954589)) (node (lf 15906218149) (lf 68725987057749) (lf 3457393) (lf 15906218149)) (node (lf 1581209) (lf 15973531814) (lf 12215148598) (lf 1581209))) (node (node (lf 12013756563) (lf 8412634141899923931268) (lf 16980599003) (lf 17047249022)) (node (lf 1466531) (lf 5839167571) (lf 3359031) (lf 1466531)) (node (lf 16040452239) (lf 9298167940976811344076) (lf 10201726992) (lf 16040452239)) (node (lf 35738221977645) (lf 132507057823949) (lf 16107462768) (lf 35738221977645))) (node (node (lf 1253527) (lf 12101532530700077023240) (lf 69827243532351) (lf 14362173526)) (node (lf 8412490009117514285188) (lf 52232641372183) (lf 3195211) (lf 8412490009117514285188)) (node (lf 3691421747) (lf 140202833862815) (lf 14362542166) (lf 3691421747)) (node (lf 139100905906333) (lf 140203907735759) (lf 105565196386356) (lf 139100905906333)))) (node (node (node (lf 1597587) (lf 140200551833775) (lf 1007715) (lf 138550679928886)) (node (lf 86441664369572614550765582) (lf 15906480325) (lf 3293443) (lf 139654889193596)) (node (lf 1925293) (lf 14967087323) (lf 3490145) (lf 1925293)) (node (lf 11437512780695877238806) (lf 107598678076773038304280644) (lf 13087522846) (lf 11437512780695877238806))) (node (node (lf 40134925950983) (lf 1859779) (lf 7852564533) (lf 14227767363)) (node (lf 123705863954577) (lf 53331750412361) (lf 3522857) (lf 123705863954577)) (node (lf 1433647) (lf 68725718556701) (lf 3506547) (lf 1433647)) (node (lf 4094124083) (lf 62129453998121) (lf 13422362659) (lf 4094124083))) (node (node (lf 46732801122323) (lf 47833655336967) (lf 16846119099) (lf 131954818023496)) (node (lf 55528357437477) (lf 8043744303020015894674) (lf 3522871) (lf 55528357437477)) (node (lf 62125695688745) (lf 53332690001999) (lf 10470227996) (lf 62125695688745)) (node (lf 68723570810925) (lf 132507057627309) (lf 17046986878) (lf 68723570810925))) (node (node (lf 32437673631771) (lf 936859236700815496) (lf 140204511576254) (lf 125359358771296)) (node (lf 10846892702916925472774) (lf 12618104419007622332438) (lf 3375445) (lf 10846892702916925472774)) (node (lf 12550840499) (lf 140202699514015) (lf 1925272) (lf 12550840499)) (node (lf 35738356211759) (lf 17114718383) (lf 117659824472116) (lf 35738356211759)))) (node (node (node (lf 11074117765) (lf 1581121) (lf 811059) (lf 109964048269376)) (node (lf 8191210140627843072142) (lf 1695823) (lf 3514795) (lf 8191210140627843072142)) (node (lf 4094009381) (lf 14698569883) (lf 3391845) (lf 4094009381)) (node (lf 1499317) (lf 129757741859012) (lf 125354929586206) (lf 1499317))) (node (node (lf 9740205138888510980100) (lf 46734143692805) (lf 7986667575) (lf 15033172035)) (node (lf 123708011454621) (lf 62127843385361) (lf 3309867) (lf 123708011454621)) (node (lf 11879702695) (lf 139103053766869) (lf 3219847) (lf 11879702695)) (node (lf 12685107355) (lf 876643) (lf 14362001443) (lf 12685107355))) (node (node (lf 46732801122309) (lf 14430052551) (lf 139105067180253) (lf 123159530176596)) (node (lf 55528894341157) (lf 12544200348022960848916) (lf 3178821) (lf 55528894341157)) (node (lf 35737416572945) (lf 52232909938719) (lf 11275534376) (lf 35737416572945)) (node (lf 139101174472891) (lf 8855504637150434525356) (lf 11274838056) (lf 139101174472891))) (node (node (lf 981886983952621714) (lf 1794253) (lf 8523751521) (lf 138553498501216)) (node (lf 6715398561535624495238) (lf 1761493) (lf 3539285) (lf 6715398561535624495238)) (node (lf 11363464594523139899412) (lf 53332690051153) (lf 86871887822876) (lf 11363464594523139899412)) (node (lf 69823216672815) (lf 111225344864161882050265136) (lf 138550545711156) (lf 69823216672815))))) (node (node (node (node (lf 1204357) (lf 106115691307167) (lf 132507124760752) (lf 109963377180726)) (node (lf 8117288054694580748428) (lf 1679437) (lf 8389402689) (lf 139653278580836)) (node (lf 10920940888539839889416) (lf 1745097) (lf 3490135) (lf 10920940888539839889416)) (node (lf 12685058213) (lf 15101305041) (lf 123155772080156) (lf 12685058213))) (node (node (lf 4764852231) (lf 565315) (lf 1859795) (lf 12885778496)) (node (lf 53330676293661) (lf 14966972615) (lf 3440927) (lf 53330676293661)) (node (lf 15906250925) (lf 68725718605909) (lf 3211631) (lf 15906250925)) (node (lf 1482921) (lf 15973761222) (lf 12080021539) (lf 1482921))) (node (node (lf 7674638256168252850316) (lf 125908377247941) (lf 8523833435) (lf 16107724912)) (node (lf 811043) (lf 132506252353737) (lf 3473717) (lf 811043)) (node (lf 16040452263) (lf 139103053717709) (lf 3383707) (lf 16040452263)) (node (lf 1548349) (lf 1941613) (lf 15302156388) (lf 1548349))) (node (node (lf 47832447049751) (lf 44535120453701) (lf 139104999932092) (lf 139652204838996)) (node (lf 125906229502117) (lf 14832803989) (lf 3457353) (lf 125906229502117)) (node (lf 132503030833321) (lf 140202833862875) (lf 1597592) (lf 132503030833321)) (node (lf 139101174472861) (lf 17114734831) (lf 138549740404776) (lf 139101174472861)))) (node (node (node (lf 1335431) (lf 140200551866551) (lf 1007735) (lf 125356540198966)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 3195139) (lf 17047576702)) (node (lf 483375) (lf 1646745) (lf 3211615) (lf 483375)) (node (lf 11437260579116744491030) (lf 13060772240729089523746) (lf 10940039198) (lf 11437260579116744491030))) (node (node (lf 13355901063) (lf 1614019) (lf 8389566549) (lf 139650862661696)) (node (lf 106113677910169) (lf 14966972559) (lf 3309863) (lf 106113677910169)) (node (lf 12684992653) (lf 53332555767837) (lf 3482023) (lf 12684992653)) (node (lf 1384601) (lf 62129454227529) (lf 12885426211) (lf 1384601))) (node (node (lf 14161240211) (lf 8412670172895966150788) (lf 16980598971) (lf 116561655005256)) (node (lf 1859747) (lf 5839151123) (lf 3408183) (lf 1859747)) (node (lf 1450033) (lf 8265136760400524181660) (lf 85771570872336) (lf 1450033)) (node (lf 35738221977629) (lf 132507057823917) (lf 16912449571) (lf 35738221977629))) (node (node (lf 1319065) (lf 12101532530700077006856) (lf 115457101795695841518534718) (lf 131955757547606)) (node (lf 1368103) (lf 12618104422856248672326) (lf 3244363) (lf 1368103)) (node (lf 3959857203) (lf 140202699612375) (lf 15033630816) (lf 3959857203)) (node (lf 7084401006900703232156) (lf 140203907735727) (lf 12080144436) (lf 7084401006900703232156)))) (node (node (node (lf 873787397950718084) (lf 140200551768223) (lf 1007699) (lf 139650191573046)) (node (lf 7010483411371519295630) (lf 13758931085) (lf 3326211) (lf 7010483411371519295630)) (node (lf 1532079) (lf 14832853203) (lf 3514795) (lf 1532079)) (node (lf 11437512784544503480342) (lf 107598678076773038304280612) (lf 109961766567966) (lf 11437512784544503480342))) (node (node (lf 40134925950981) (lf 1613893) (lf 7852433461) (lf 14228676692)) (node (lf 123708011454623) (lf 44535388905489) (lf 3195179) (lf 123708011454623)) (node (lf 3288719399) (lf 105181121531399715726917660) (lf 3252619) (lf 3288719399)) (node (lf 4094124059) (lf 1621357445551784008) (lf 13423108168) (lf 4094124059))) (node (node (lf 29139004465157) (lf 12027628456416746422278) (lf 9372081034554964132026) (lf 138551887888456)) (node (lf 29139809902597) (lf 1744981) (lf 3178813) (lf 29139809902597)) (node (lf 35737416605737) (lf 69825498701911) (lf 10604445726) (lf 35737416605737)) (node (lf 68723570810909) (lf 139104127590605) (lf 98967321215016) (lf 68723570810909))) (node (node (lf 87421711769747) (lf 647245) (lf 140203706269886) (lf 15033262176)) (node (lf 11745435815) (lf 12618104422856248573974) (lf 3391829) (lf 11745435815)) (node (lf 12550856883) (lf 9371954918371161194702) (lf 16107372656) (lf 12550856883)) (node (lf 35738356211743) (lf 16040714415) (lf 123157382692916) (lf 35738356211743)))) (node (node (node (lf 13221601413) (lf 12953575585) (lf 679987) (lf 116561118134336)) (node (lf 35736342749213) (lf 5302181903) (lf 3547567) (lf 35736342749213)) (node (lf 7315234853) (lf 16846119067) (lf 3457381) (lf 7315234853)) (node (lf 1581239) (lf 129757741858980) (lf 131951999451166) (lf 1581239))) (node (node (lf 918828891648401540) (lf 55531042086981) (lf 2056315) (lf 15033983072)) (node (lf 123708011454617) (lf 132505178595529) (lf 3326251) (lf 123708011454617)) (node (lf 12819243183) (lf 139103053766813) (lf 3391869) (lf 12819243183)) (node (lf 12819325107) (lf 1941739) (lf 14362632278) (lf 12819325107))) (node (node (lf 7822230218758660702340) (lf 14430101703) (lf 139105067180221) (lf 125358553464916)) (node (lf 55528894275589) (lf 12544308438262509879316) (lf 3260741) (lf 55528894275589)) (node (lf 62126769446953) (lf 69825364418639) (lf 12080840756) (lf 62126769446953)) (node (lf 139100906021045) (lf 9298240007368015970476) (lf 116559507521576) (lf 139100906021045))) (node (node (lf 51129237069845) (lf 1925325) (lf 8523751489) (lf 139653010145376)) (node (lf 1384489) (lf 1843415) (lf 3359063) (lf 1384489)) (node (lf 11363716799950764785700) (lf 12986944728738600452128) (lf 10940022812) (lf 11363716799950764785700)) (node (lf 69823216672799) (lf 132507192107185) (lf 139650057355316) (lf 69823216672799))))) (node (node (node (node (lf 1335429) (lf 140200686117039) (lf 132506990543024) (lf 116560447045686)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 7584096321) (lf 16108052592)) (node (lf 10920940892388331929608) (lf 1745049) (lf 3539287) (lf 10920940892388331929608)) (node (lf 12685058197) (lf 15101304993) (lf 125354795368476) (lf 12685058197))) (node (node (lf 11208302727) (lf 581699) (lf 1859763) (lf 15772155968)) (node (lf 88521357631641) (lf 16040714439) (lf 3490079) (lf 88521357631641)) (node (lf 12684992677) (lf 51133398294557) (lf 3285391) (lf 12684992677)) (node (lf 1482905) (lf 15973761190) (lf 12080930868) (lf 1482905))) (node (node (lf 7674638256168252850312) (lf 125908377182341) (lf 8523833403) (lf 16912449603)) (node (lf 1351843) (lf 132506252353681) (lf 3506485) (lf 1351843)) (node (lf 12819226767) (lf 139103053717661) (lf 3408255) (lf 12819226767)) (node (lf 35738222026805) (lf 68727060930661) (lf 1925283) (lf 35738222026805))) (node (node (lf 47832446984199) (lf 12101532530700077023300) (lf 139104060407996) (lf 123159664394326)) (node (lf 125906229436549) (lf 990909030104334484) (lf 3490121) (lf 125906229436549)) (node (lf 132504104607917) (lf 123710025195679) (lf 13423018056) (lf 132504104607917)) (node (lf 139100905971885) (lf 16175194319) (lf 139649252048936) (lf 139100905971885)))) (node (node (node (lf 1597575) (lf 140200551866527) (lf 974931) (lf 12214689846)) (node (lf 1302559) (lf 15906513101) (lf 3227907) (lf 138554572243056)) (node (lf 10994736881380318609442) (lf 1008923978503880856) (lf 3318163) (lf 10994736881380318609442)) (node (lf 11437512784544503578662) (lf 1876195) (lf 92369580261406) (lf 11437512784544503578662))) (node (node (lf 13356032135) (lf 1630403) (lf 8389566517) (lf 13422362691)) (node (lf 123705863954585) (lf 16040714383) (lf 3457321) (lf 123705863954585)) (node (lf 15906349229) (lf 68725718556749) (lf 3359091) (lf 15906349229)) (node (lf 864791196094234776) (lf 62129454227497) (lf 12886237248) (lf 864791196094234776))) (node (node (lf 1220629) (lf 1630279) (lf 17114816731) (lf 117661166649416)) (node (lf 1351717) (lf 14698586323) (lf 3473719) (lf 1351717)) (node (lf 35737416622121) (lf 1826911) (lf 86871082516496) (lf 35737416622121)) (node (lf 68723839311925) (lf 139104396091597) (lf 16912769148) (lf 68723839311925))) (node (node (lf 1253513) (lf 14027399367) (lf 140204511707358) (lf 138552827412566)) (node (lf 30239724216359) (lf 12617996332616565440534) (lf 3260747) (lf 30239724216359)) (node (lf 3959873587) (lf 140202699612319) (lf 15302066276) (lf 3959873587)) (node (lf 1564735) (lf 132507191861423) (lf 109963242962996) (lf 1564735)))) (node (node (node (lf 2483101701) (lf 7084410014100092207262) (lf 1007667) (lf 12885450816)) (node (lf 8191075032088930599054) (lf 15906611405) (lf 3350935) (lf 8191075032088930599054)) (node (lf 1053944579064430754) (lf 14832853147) (lf 3342691) (lf 1053944579064430754)) (node (lf 12819292327) (lf 107598678058756990325784612) (lf 116558836432926) (lf 12819292327))) (node (node (lf 40134926016521) (lf 46734412161093) (lf 8523800663) (lf 14362001475)) (node (lf 106113677893785) (lf 62128917192777) (lf 3244331) (lf 106113677893785)) (node (lf 4228259887) (lf 139103322218715) (lf 3449251) (lf 4228259887)) (node (lf 8254890043) (lf 893035) (lf 14227767331) (lf 8254890043))) (node (node (lf 46731190509573) (lf 12027664488512300269574) (lf 2072701) (lf 139651399532616)) (node (lf 55528894308389) (lf 51132995510293) (lf 3277117) (lf 55528894308389)) (node (lf 26941055115281) (lf 53332690001951) (lf 1245219) (lf 26941055115281)) (node (lf 95509714830349899919622172) (lf 139104127590573) (lf 100066832859176) (lf 95509714830349899919622172))) (node (node (lf 102815008792731) (lf 12175328519692063703106) (lf 8523849825) (lf 15772418144)) (node (lf 12282355879) (lf 14967038151) (lf 3473749) (lf 12282355879)) (node (lf 6863008549520194945170) (lf 8265145767599913156766) (lf 16912679036) (lf 6863008549520194945170)) (node (lf 69823350956087) (lf 9372026984762365821102) (lf 125356405981236) (lf 69823350956087)))) (node (node (node (lf 13221666949) (lf 12953559217) (lf 111830139851395718072385586) (lf 117660629778496)) (node (lf 53328528793629) (lf 14027448519) (lf 3383707) (lf 53328528793629)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3506533) (lf 7315365933)) (node (lf 1499305) (lf 125909249589412) (lf 138549069316126) (lf 1499305))) (node (node (lf 96217938927759) (lf 55531042021381) (lf 8523849851) (lf 15301640259)) (node (lf 303139) (lf 132506252353743) (lf 3375413) (lf 303139)) (node (lf 16040468655) (lf 139103322218701) (lf 3416479) (lf 16040468655)) (node (lf 12819325083) (lf 1958123) (lf 15033172003) (lf 12819325083))) (node (node (lf 1237015) (lf 13893165191) (lf 139104127525053) (lf 15772319828)) (node (lf 88255274378863047984037892) (lf 12544308434414017740820) (lf 3342663) (lf 88255274378863047984037892)) (node (lf 132503030849705) (lf 52232641437727) (lf 12215058486) (lf 132503030849705)) (node (lf 139100906021021) (lf 9298226494919463764140) (lf 117659019165736) (lf 139100906021021))) (node (node (lf 103914654638229) (lf 1794255) (lf 8523620417) (lf 15772450916)) (node (lf 22542605918217) (lf 1761481) (lf 3408215) (lf 22542605918217)) (node (lf 11363716799950764785684) (lf 15101321437) (lf 92369446043676) (lf 11363716799950764785684)) (node (lf 106115691405471) (lf 132507124990160) (lf 105565330604086) (lf 106115691405471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45a34ac2cb05e1 0x146a100c201040e 0x103c17746978a7e 0x151427e42ef85ea) (w 0x132a34cc4e105eb 0x14fc29e469b8a8a 0x7ec077818e8a7b 0x12a425b80df021e)) (q (w 0x1224247848b0922 0x1ea254c4390002 0x6ee042808d0376 0x1a761b483670505) (w 0x1a7e208841d05e1 0x1a86032816b0321 0xb72351c44908c1 0x15142a146a58596))) (q (q (w 0x1a9e0d685d88a87 0x7fe0ff8205022d 0x816183830d0c99 0x159c354c3050ad1) (w 0x1942102c2050d57 0x15b2328c30d0616 0x1abe2b386ad8612 0x112423246b18ca2)) (q (w 0x13f42a284f28d67 0x1a9e0d586a68d6b 0x2f605e80ad0b31 0x14be24f852f083d) (w 0x130a35bc3c507f5 0x1a6c25f44c38a6e 0x1aee20c83968d73 0x144a35ec53f09e9)))) (q (q (q (w 0x6a42b045138a2a 0x1b06353855b0d7f 0x1b0e0d381ad0ba9 0x15ea362c44908c5) (w 0x102c0bd46c7816e 0xf24233417b8306 0xb6c20482e08307 0x43c24b84bc85b7)) (q (w 0x102620d839685c3 0x45a205c1e908c9 0x14fc26044bd889a 0xd241e784668983) (w 0x13e428a84c68d93 0xb7c366c1810d97 0x1b4621a816b0d9f 0x1b4e28e852d09ed))) (q (q (w 0x45a36ac39705be 0x145427c420d841a 0x1b6621a86ce8daf 0x2e605c80a70b31) (w 0xa0a36dc32108c9 0x12ec08746dd867a 0x1b7e1a1840a8977 0x52370c3430aa5)) (q (w 0x15022c6c58d0b26 0x69c2f844c38986 0x66c2af45418ad2 0x17a2371c55d0b27) (w 0x17a637181a1034e 0xdd2371c1f7031d 0x26c04a82a50632 0xdd6224846e812b))))) (q (q (q (q (w 0x11fc24285790aee 0x1b9e23d85748dcb 0x4ec23a84050af2 0x3f40ce80fb0282) (w 0x32437286c10ac2 0x1ba601b854a8dcb 0xe6c1cf812b07b9 0x7740f381168dd7)) (q (w 0x1bbe0b5817c8ddb 0x98414f82a50dc9 0xbc117830505f6 0xd5417646e58746) (w 0x14fc27146f1886e 0xf541ce46f389ea 0x1bde0b5818e8deb 0x7ac08b46f98872))) (q (q (w 0xd2436e46fb83be 0x25c0df82188dbb 0x125c24a42198136 0xb6420c8392892b) (w 0x125e24c84f50a36 0x134424cc5150a09 0x146e06b810289eb 0x10a237cc1f70df1)) (q (w 0x16416e46fd8896 0x45a37fc435065a 0x112c226828307b2 0x1b7437d846708ca) (w 0x7f4054855487b3 0x5ac0f2818f0446 0x3d407b855f035e 0x3241ec81410276)))) (q (q (q (w 0xf660bc857301da 0xf6436ec4770aed 0xde4117830f04b2 0x141424d84d105d2) (w 0x127c27986ff0aa6 0xd5421b82ed09fa 0x1b942b482cb049e 0x1c0623f856087b3)) (q (w 0xf64381c55d0346 0x1b7636e857887b3 0x1014200828f0591 0x26c058847b0aea) (w 0xec41cc470586f2 0xf242b7823901ae 0x1b9c21a8401078a 0x63c265849f0a32))) (q (q (w 0x1b74382855503fa 0x3ec0a181410276 0x11fc2b086c10352 0x3240c5843902d6) (w 0x9741d1802f01da 0xbdc17c825b0ace 0x15e438183d90ad6 0x1c0212dc6e50ad2)) (q (w 0x15e412d855f033a 0x35c1d8839684b7 0xbdc137826085f3 0x4ec23a8405054a) (w 0x6a40ce80fb0282 0x121424085610aea 0xe8c01780c9045e 0x134437b43d984b6)))))) (q (q (q (q (q (w 0x10ec17685050936 0x6942ae449b83de 0x157c07d82cb0936 0x65c1a781410ad6) (w 0x1124237847105ee 0xbc07680c9049e 0x126c1ec85768937 0xe8c372856904b6)) (q (w 0xf6624285fe84b7 0xbb224dc1a90bad 0x1204314449f8876 0x127e165849e8997) (w 0x100414f83d30505 0xffa1e9c22f080a 0x11d2282c405024a 0x10ec35046e585ee))) (q (q (w 0x1bde0de84288d43 0x1c0e1ff850507bd 0x1c1609d810b01f5 0x64a383c451022d) (w 0x145427344f589ea 0x41c13584b109cf 0x9ae0ae83b3056e 0x1852258c23905b1)) (q (w 0x123c000470988ee 0x4ec111448f8922 0xa3c1ef44918282 0x262385c401080a) (w 0x8e42fb407780ee 0x1274259470d8bde 0x134e24e84d28967 0x1322387c0f5022d)))) (q (q (q (w 0x12dc087449d893a 0x13262768276896f 0x99a276c52d0a55 0xc7a295c239075a) (w 0x1a5c271431f80f2 0x1b8e21c86e28e23 0x5da272c52d09c9 0x1bcc16f404b8096)) (q (w 0x1c4e1eb839c8de7 0x122624584890001 0x12ba245c2f5097d 0x13d417944af8a5a) (w 0x1c1e1e187068e2b 0x11c238bc0790505 0x32438247198892 0x654208818c8e0b))) (q (q (w 0x6560d1862c831b 0x982208c47b0c51 0x11fc2f3471b860a 0x35c1d881048e3b) (w 0x8bc17d871a8e3f 0x101424385f88e37 0x98438285eb053e 0xc340d081a70356)) (q (w 0xe8c017822f0602 0x147c1cc472184b6 0xdc13547238a2a 0x1c960d0825a84d7) (w 0x1042393c30104b5 0x3ec09d84050356 0x98414f80c901fa 0x11fc353802f045e))))) (q (q (q (q (w 0x1c9c392825b0746 0x1a4413585508823 0x1bc2f38405008e 0x1c1432b862d00da) (w 0x10441ba81ad0356 0x984152829f0552 0x8bc12780ed0e4e 0x1c9412d83a3005e)) (q (w 0x1c52037c25b061a 0x1942cf426b8876 0xb2c152826b0136 0x198c13081430282) (w 0x1b403580fb0cde 0x6b41808307061a 0x3b4037861302d6 0xbc117824f0192))) (q (q (w 0x1be392872104b6 0x10a20a1c30d04c1 0x3ea0e1c1c30382 0xbc0648411835a) (w 0xa940a1455184b6 0x50e11786e508ea 0x1a422cfc47700dd 0x98414f84050902)) (q (w 0x50c2cf8301061a 0x1c942a8813b0282 0xbc117825b00de 0xc2c33e406f8746) (w 0x5040d0841084b7 0xbc064825b0286 0xa9435682608287 0x3ec0a086e508ea)))) (q (q (q (w 0x1046017822f0192 0x15dc2a8c4830ac1 0x1c1c1e985750b3f 0x3241e1844f0892) (w 0x1ab635c817e8d4f 0x11bc152830904c1 0x104407a81a90d4e 0x8bc1d1806f0e0a)) (q (w 0x1046037856d005e 0x19e431084830cf5 0x1ae617e856c8d4f 0x19e2208c06f0822) (w 0x141435347158906 0xa94130826f0612 0x1b9423884750e0e 0x3dc0ce81970e32))) (q (q (w 0xbc11780c90822 0x50c2bc806f0746 0x1c5a0a1c06f0746 0x1a7404d80990552) (w 0xa3c20043a3845e 0x964187428f880a 0xfc023441184ba 0x11e19982dc807f)) (q (w 0xb7234ec38f0751 0x45a353c6950d6a 0x11ca0ecc1d903c2 0x10c416f46e586d6) (w 0x1c8615383f68e2f 0xe4a392c69904d1 0x1c8c27c46d38da6 0x1476296851c89f3))))))) (q (q (q (q (q (q (w 0x14b6076824f0751 0x11c2391c3c908c5 0x125400047278842 0xde01b826c892b) (w 0x242106c2130419 0x129416f82d900fa 0x14042a2853709e6 0xb2c11c82f109fa)) (q (w 0x1bcc134407d8862 0x1f604e807c8427 0x15ba04ec70708e1 0x152a252c55300fa) (w 0x76c08b42bb8576 0x16402341db83c6 0xe3c1d24047886a 0x140616586a689fb))) (q (q (w 0x11ca27cc4f905b1 0x105c21e819103de 0x45c10784728a6f 0x4a407545458e0e) (w 0x5da00dc0c70036 0xf0c22a41298196 0x986117826082ef 0x932118c23105a5)) (q (w 0x8b4124424d845a 0x92e116824a8493 0xfda07dc0c901f5 0xef41ed42d3877e) (w 0xf6e1de83dc8787 0x3aa1dec3bd07bd 0x31c07440eb818e 0x12e0e0804a818f)))) (q (q (q (w 0x3ca074c3bf0e41 0x89412040f38182 0x90611382568383 0xf8a12ac22704a9) (w 0xeec1c642578772 0x37e05f80de871b 0xf4a17cc43305f1 0x2ac1d141138226)) (q (w 0xee620685368747 0x21ddc0bf0951 0x123400043d38926 0x12625180488003) (w 0x43a1eec4b5021d 0x13a413b410f8972 0xf8e275827687bf 0x9da1fbc4ef04ed))) (q (q (w 0x145c1c6427789e2 0x1036298841e871b 0x103220fc533083d 0x1454253440d8a7e) (w 0x12626c804888ab 0x21efc53907bd 0x14ec1ee40018a76 0xf8e29d83e287bb)) (q (w 0x1372246c5350955 0x149c08744938a4e 0xfde29383f6821f 0x521e9c50f07a5) (w 0x8bc00a422d845a 0x8ce1198014845f 0x52251c6410029 0x18d400a44a78c62))))) (q (q (q (q (w 0x12ae30c80148953 0x5225ac64b0029 0x18e400a44b98c8a 0x1376301801489b3) (w 0x52274c5650029 0x160c00a44eb8c7a 0x4e0098282802b 0xa0a277c5b10505)) (q (w 0x3c14140098012 0xa0e2e384ee801f 0x8ca025c0cb0095 0x3141c64233819a) (w 0x128e2e284a2871b 0x12a2253c5b5094d 0x16bc25544a98b72 0x12d62e984b48957))) (q (q (w 0x136225cc5cb0971 0x16ac26e44d98b7a 0x13a62ac84e889bb 0x52275c5c109d5) (w 0x35c1cc40158afa 0x35c204817c89df 0x102621984c10d2e 0x642278c6970729)) (q (w 0x642287c1f500ca 0x4bc232451589a6 0x1a1411c86568a2f 0x5ac35686a08a4f) (w 0xadc136453183ea 0x119409284bc84db 0x112423944bd88ce 0x14d60b881908a67)))) (q (q (q (w 0x119229bc44d08c9 0x4c2554297852e 0x64a29cc009001e 0x3c25a453b81e2) (w 0xb6225ac68d0012 0x63a29fc229044a 0x106c0c84137826e 0x62421184648acb)) (q (w 0x16c61c583948b07 0x128a2e3c3c508c1 0x128e0048013001e 0x14e2301c3e50755) (w 0x33c1cc45398c4e 0x79c1e886c48c33 0x53c0aa84ba8c4f 0xfa407b83a6829f))) (q (q (w 0x584100809c82ab 0x2c4111409d82ce 0xf9414740b182d2 0x45a0b0c3e5013a) (w 0x11341d483a5028a 0x119c23283d10842 0x18d623f86568c63 0x118a31cc3e90755)) (q (w 0x18f608b86ed07a2 0xf942378421074d 0x11bc21083a48c83 0x190632083e500de) (w 0x12d634680130969 0x9761f3825d0755 0x12e2322c4870ca5 0x12e63438013001e)))))) (q (q (q (q (q (w 0xea41d2814501f5 0x121c242868e8c97 0x1a34265862a8d1b 0xa5e14b86c48997) (w 0x1a8a353c3eb0e05 0x19b2356c3cf068a 0x854238466d890e 0xc5421446f387da)) (q (w 0x14fe29f86328e07 0xb62383c2930495 0x18ba390c51f0dae 0x1ca6113822504ce) (w 0xe940a1c143074d 0x51c020472b88d2 0x9fc1b38099012e 0x25e11884288083))) (q (q (w 0x2721b3c3c908c1 0x944264409d87ca 0x122426d81c08e5b 0x1cbe106871889b7) (w 0x178a27cc23909f1 0x1bc1d345e3890e 0x10c42584731874a 0x1cce1c7839c8963)) (q (w 0x1aca39ac38f0735 0x1cc239bc1e5068e 0xb142034739871e 0x1cee36982de858b) (w 0x30606080c3031d 0xc3a061c38f0851 0x1b2c0bf473d85aa 0x11d40a5809a8e7f)))) (q (q (q (w 0x11d616383888137 0x5fa3a0c3e508dd 0x4ac063474380b2 0x1d1e0f284668e8b) (w 0xf5c22481e308c5 0x1d2e22486de8e93 0x1c6228ac5150a0d 0x1d3e10a874d87e6)) (q (w 0x112429784390c91 0x1d461158229087a 0x1b923a9c4490de5 0x14823aac449042a) (w 0x12fc0bf4757893a 0x115426847598a5e 0x1d7624386428eb7 0x158a3afc4870c2d))) (q (q (w 0xdec16c4761834e 0x139c36b849f04ce 0xec428c851f05ea 0x894114822705f2) (w 0x1d72112c4350456 0x89431f873907ca 0x6ac0d686170bb6 0xc2c319862f0c76)) (q (w 0x1d7a1bdc307061a 0x6141ce44e78352 0x2443ad81908ebb 0x1d4425f817c8123) (w 0x7141ce8461019e 0x1d460b581830792 0xb7a3adc38f073d 0x122c0bf475f8e7e))))) (q (q (q (q (w 0x1d8e0fb81908917 0x18ea3b2c30b0ac5 0x158a273c76509ce 0xdec2f64767861a) (w 0x1bc42b186490ec2 0xecc39484e105ea 0x176c3b3862f056e 0x1804114822709ce)) (q (w 0x158a270c7650c76 0x138627086370602 0x11e41bdc37b0c91 0x185c30083010c6e) (w 0x139e0d385ed0356 0x89c17a86f106f5 0x18ec18086370452 0x1d42114c6010eca))) (q (q (w 0x14fc19084610842 0x191c1e4822909e6 0x10d4112863f09ce 0x1d9c31781a70bda) (w 0xc0431b83070c66 0x1d9431d84e10c86 0x6b42ed42258c02 0x1012112c563044a)) (q (w 0x1d141cd4229857a 0x1386212837b873e 0x139e1c983210b8d 0xbb229fc1a10449) (w 0xafc35345c786c2 0x4c25445db84f2 0x17b632f800f0012 0x1002300c13f05a5)))) (q (q (q (w 0x119c37d83e902be 0x18ce07f82688c5f 0x49c31bc021018d 0x1084093c39d0736) (w 0x18ee1e4818308c2 0x18fe029805b0929 0x24007801309d1 0x6e408b45738ae6)) (q (w 0x190e2328461025e 0x12e634380090971 0x192621081e508c5 0x1234033853b01bd) (w 0x37e25d84b707a6 0x123626884990d29 0x14ee21d86a100ca 0x2fc32fc239072d))) (q (q (w 0xf2439940bf818a 0x1a1e1858556818b 0x155a072c0e50e25 0xf9438c46a7834e) (w 0x1d1624285ac8e53 0x18e23a8c2930491 0xa9c130463981ea 0x8a23b2c3a70ec3)) (q (w 0xf94395422987d6 0x1d160d587448ecf 0x1d163a2830b0b7d 0x155a3b4c38f0ecd) (w 0x4c41e147458e8a 0xd0c23243c38532 0xec434b80be8ed7 0x1ce406085c3099a)))))))) (q (q (q (q (q (q (q (w 0x16cc39483e503de 0x121c2e885c9061a 0x6b42d685a108fe 0x155c34385bf0356) (w 0x173435385a5086a 0x6842ab40bf8e8a 0x2fe05f80c18b52 0x2fc2db83070aad)) (q (w 0x2fc21d80c0817f 0x16ec1808556817f 0x8412440bf817e 0x3060f286c88043) (w 0x12c03c81770851 0x14fc2b141778386 0x8ae115838c8387 0x13ba1c6c43b0a1d))) (q (q (w 0x112414b44ef8866 0x143e14085da852f 0x58224bc431092d 0xca413b416184fa) (w 0x1ba42b3427d8646 0x119c1e1808c8653 0x14fe115852e8787 0x1ea26dc0bf09b5)) (q (w 0x22c04680050156 0x1cc200dc01b01d6 0x22e29c807b87ce 0x102e225833d0815) (w 0x15822abc27107fd 0xa4c2334563834e 0x169614880208b43 0x18fc13e45a9873a)))) (q (q (q (w 0x2fc21a84b105be 0x6043ab83968b5b 0x6cc0c745b38866 0x19fc25141b18362) (w 0xf440f384668367 0xcdc19f81b283cf 0xf8c28683628367 0x1840b8819286c7)) (q (w 0x153c051857a82e3 0x27c050854c8327 0xd041c440a18326 0x137c12a41938586) (w 0xb9e21282e684ab 0x21f1c0bf0911 0x2fc24a4001817e 0x123e05f848e8913))) (q (q (w 0x12ea1e9c0bf07a5 0x2fc1704495817e 0x128e05f84b685c3 0x43a1eec0bf07b9) (w 0x2fc0a7410f817e 0x12de05f863e829f 0x15aa05fc0bf01bd 0x15a206fc2fb060e)) (q (w 0x3ca25dc6590602 0x12ea079c3d3095a 0xf8c25044ad81be 0x11f423f86788977) (w 0x2400784ea8a1b 0x9da275c6770026 0xcf42b9454d8912 0x7c40a7454f8692))))) (q (q (q (q (w 0x16ee12882668b6f 0xc4c2b942b38566 0x157c35085548b7f 0x170e0f782030412) (w 0x6022d0c2910b41 0x157c0b585c981ae 0x17362b0819d0d82 0xaee2ba82bb0acd)) (q (w 0x1746098812f0119 0xeac2edc0c90e1d 0x44408a81ec8c7f 0xd4c1a884c88cff) (w 0x10d40e6874286a3 0x1a1e11b854c86a7 0x982353c0ed074d 0xbc1d240298052))) (q (q (w 0x1ba61e083bf074e 0x1cc413082fd0ced 0xa041df83a50dd2 0xc2433b42818782) (w 0xf041df82810e62 0x95624482548503 0xefe1ce86370735 0xffa1e0c06105e1)) (q (w 0xc241304677858e 0x12ec01d46e985fa 0xe4c38882668077 0x35c219817c8977) (w 0x5b60b6817c8e1f 0x36606c823f072d 0x1c4625180f1091d 0xe323a1c3430e8d)))) (q (q (q (w 0x1a7e1ab80650d3e 0x123a35dc2390d75 0x34c24a474580b6 0xfdc285833481a7) (w 0x75c08784d687ef 0x154c3a58576821f 0x135e2ae856d0af2 0x1d2e11d82510a99)) (q (w 0x15720dbc1b70a5d 0xf1430c476d8346 0x153230cc4670b06 0xcc602b83270662) (w 0x75a0a8c1510945 0x1a5c1cc8409023e 0x5ac06883ba8a9b 0xf9427e476f81ae))) (q (q (w 0x124c12881c08ee3 0xcd4284850b07be 0x80c2d741c18512 0xf7e14087190e5e) (w 0x54e0ac81530945 0x56619783250991 0x4120a8c15702a1 0x128c0a881350076)) (q (w 0x5b201dc1c3091e 0xa2426d41058392 0x1aca09ac2dd05be 0xa042ac857703b6) (w 0x4640d8803a82a3 0xf6001803c8077 0x46611b82530e95 0x9dc1798063096d)))))) (q (q (q (q (q (w 0x14c16582370232 0x2be057857a82af 0x5b606881d102f5 0x5ee0c8846b0a7d) (w 0xee06b803b0a35 0xe3c0d8c3e5074d 0x94c01982688393 0x8de210839a83a3)) (q (w 0xdd2144c0510661 0x18429a433187e6 0x124e1eb80c688d7 0x45a100c2810401) (w 0xa040ff41178502 0x1326140870a83ff 0x1baa26dc2810df5 0xa040ec450b8502))) (q (q (w 0xe8e14083a283b3 0x76a106c2810419 0xa0437641db8502 0x14fe14085448a6b) (w 0x12f2004c2810011 0xa0400744bd8502 0x4e1408012801f 0x18f22a2c2810c61)) (q (w 0xa0404e457b8502 0x18c61408642813b 0x18ba31ec2810e5d 0xa0431f462f8502) (w 0xa0614085da8c7f 0x6da2edc16f0a5d 0x7242e541b782de 0x190e06485c50ba6)))) (q (q (q (w 0x1552221c4430bb5 0x2d605e856d016a 0x137205ec1f30929 0x34a26ec0090026) (w 0x93c17945db87a6 0x1bb6350860a8dd7 0x14fa056c0ad0d8d 0x72c24a46c78de6)) (q (w 0xcfc2b946fb838e 0x14cc1f983f10c62 0x1c2e224855906ea 0x26a397c25305e5) (w 0x1642ae409b842a 0x19c397474b8aa6 0x2e405785848ee7 0x2e61e38398815f))) (q (q (w 0x45a3bac4db0d65 0x16423bbc15f02ca 0x1cba053c0ad014e 0x82c08b406380c6) (w 0x1db42b040ad8422 0x1c6415583768417 0xcf429c42118a66 0xdbc1b985388e5f)) (q (w 0x4c00780148ef3 0x14d423240158012 0x72c06d817c8ef7 0xf940b2840081b7) (w 0x137600784dc82cb 0x1a1a3bec3c50729 0xafc1c446878476 0x16c24781588eff))))) (q (q (q (q (w 0x56616f82d900a6 0x15bc1b383c9046d 0xea23c0c5770aea 0x3a41d347658eca) (w 0x38607087128f07 0x1baa389c3e9074d 0x8f41fb46eb85ea 0xda61b4877e847b)) (q (w 0x1cc21fbc3d7022d 0x1c841cb477f87d2 0x10c439d43978862 0x1cee26681908e43) (w 0xe7c1ce801f0ea1 0x1b4e36982d8803f 0x139e21884e705b1 0xb2c25886b50ee5))) (q (q (w 0x1dcc12987248d6b 0x92428547258876 0xdd40a486308ea3 0x9223c2c4490a66) (w 0xe6c1ce828b01c6 0x136a071c4610842 0xfc41ba478787e6 0x1e2e189834c8f13)) (q (w 0x1b0e07e86c30ab9 0xe2c25d478d834a 0x1014389824f0562 0x1ddc14083e90c72) (w 0x1c4a3c7c1df09b6 0x108422681170502 0x37606e86d08f23 0xbcc34a825106c5)))) (q (q (q (w 0x8c13543638596 0xd4a011c2530e4a 0x5ac37f86cb8d96 0x1e560fa853a8f27) (w 0x18c0ac479786ae 0xd6c35e849902ae 0x14ec26684d106be 0xb2c29881f50d42)) (q (w 0x11a031c1cf086a 0x1d7a0abc16b0d96 0x83c03b4159886a 0xd6e23c856080ef) (w 0xd7e0d68579035a 0x2121adc35b0af1 0x1b1c0278087025a 0xce4227807902b2))) (q (q (w 0x143c2b785730472 0x4b61b581930ab2 0x12dc27285bb04ed 0xd8c01182b10a06) (w 0xcbc19282d70712 0x10ec1bc82cb0642 0x93c3b8402382d6 0x47405f419385e6)) (q (w 0x5f422c81f103e6 0x127429e81910772 0x64c28384ff09a6 0x11a421a82cb0046) (w 0xe440e7816b0876 0x592011c05b00a6 0x2fe04d853f079a 0x17c0c980230915))))))) (q (q (q (q (q (q (w 0x23c21a812d017e 0x5ac21d8559044a 0x157c0ab8553039e 0x6b4165878d033e) (w 0xde42b086b106d6 0x159a011c35f035a 0x10ec03180bf8612 0x15842aa819f0abe)) (q (w 0x8c0d6878d0386 0x4761c587668047 0x2ac2aa80630d61 0x157c21d81570aa6) (w 0xb2c0e18561033e 0x8c0d683790f1a 0x15d2011c1ad0aee 0x1b040d680638906))) (q (q (w 0x15da011c02301fa 0x8e011812d835a 0x15b20abc4790cf9 0x8c2428165835a) (w 0x64e07e86c08047 0x8e0d4812d0046 0x9a20f9c1ad0add 0x134c27283bb002e)) (q (w 0x13ec27b81cb038e 0x10d436882df02b2 0x12341c6401782d6 0x46216bc06506ae) (w 0x8f416e43258646 0x130435e835305be 0x640e0423d886a 0x60416f82dd05e6)))) (q (q (q (w 0x130435e849906a6 0xb2c0c884cd09a2 0x3720e0c16b086a 0x145434a40dd847e) (w 0x7dc11e873a847f 0x5ac165835d06b2 0xd7e0b58762865f 0x70205ec1f10179)) (q (w 0x70621d835903ee 0x5620f8c3430ee9 0xf5c3624363846a 0x26c03b84db022e) (w 0x5d4389811680ef 0x26e0568199084e 0xf54121823708c1 0x43e08d810e815b))) (q (q (w 0x157a0bac32f0381 0x136c2a24199835a 0x15d42a981c18c72 0xc8412781ad0ab2) (w 0x1af424c82d905e6 0xb2c1af84cd09a2 0x66402c8437086a 0x7ac01e4237833e)) (q (w 0x1e42328041010a 0xda423a85730896 0x154c2aa83430156 0xa140d6856d0aea) (w 0x17c03384b704ee 0x70c02c804f046e 0xd641ae8361069e 0xd54011819f0332))))) (q (q (q (q (w 0x134c1af403d8f1a 0x1a1c3b980670a0e 0x14c21b82cb007a 0x6641ac835d0386) (w 0xd54358878d033e 0x112c3b5403d88fa 0xf3c0f985730f1e 0x18bc1e285d10792)) (q (w 0x13c21a83430ab2 0x2ac2ba834306d2 0x6b42a9856d0aaa 0xf40fb823f00ca) (w 0x67c0cc843702d6 0xf63c680590046 0xf411a82390f01 0x1642a9834308ae))) (q (q (w 0x1e3401181ad0ada 0x11f40d6856d017e 0xad401c403d88fe 0x128413b826904ce) (w 0x8f41f1848909c6 0x70c343801701ba 0x184175801782d6 0xd741ac817500ce)) (q (w 0x115c3c680fd0596 0x70c01e84370046 0x89201cc19f0332 0x1b842a24041833e) (w 0x93c0ac81c5039a 0x156422b80170d0e 0x8aa00bc16b0ada 0x8ec11c80798912)))) (q (q (q (w 0x5d621a81590eb2 0x2ac36483690ae5 0x7140e685530686 0x7ce188844502ea) (w 0xcd400c83e30a11 0xd4c0c082df05ba 0x141c27f849d0d7a 0x5c13a8251093e)) (q (w 0x10d407e82cb03e6 0x15b401e802308ae 0x5ac11f806100ce 0x7dc29d8555086e) (w 0x67c2ba81990f1a 0x1ac401c81ad0082 0x660d6830e802f 0x157a00bc47f002d))) (q (q (w 0xf60d68039833e 0xe8c22581ed08c9 0x524016800f022a 0xe9c3b2825f01d2) (w 0xf5c1ea81090d3a 0x8d41908735073e 0xb2c17482df05ba 0x11f400b402d871e)) (q (w 0x1af434b84e6802f 0x4260d685788083 0x15b43a5855903e1 0x15541a787948333) (w 0x15b40cc87550662 0xcdc31841f382f2 0x1124299870b0662 0x71429842378ab2)))))) (q (q (q (q (q (w 0xdfc1b584650aaa 0x6b40f9856d046e 0x8f621a81090892 0x153c121c3730f11) (w 0x15543a784db08ca 0x6b42ac825f8aa6 0xb2c3c981090892 0x8c00b823d05ae)) (q (w 0x1e3401e816b0876 0x8e1b9853e802f 0x1194231854f07a2 0x156422486f309b6) (w 0x12c03a80968213 0x153c1eb80228097 0x112426d846508c6 0x153c05640238ab2))) (q (q (w 0x14cc1b783730ae6 0x1cba011c023042a 0xc12440758692 0x3b43ad86f50eca) (w 0x3543b74097819e 0x9d627a82f0815b 0x10d406b82390d9d 0xbd408c86f0856b)) (q (w 0x5640ba84bf088a 0x10dc21a82cb02fe 0xb7419282de82eb 0x131c17a86d70de2) (w 0x2b2188c2cb097e 0x13ec27984d3036e 0x107c24c82ec836f 0x75c19184470232)))) (q (q (q (w 0x6dc37f82dd05be 0x12241f1822b09aa 0xc440c0811b01aa 0x10d4030806702ea) (w 0x5ac15a8355086e 0x43c0c0411b8596 0x7ec283849d02fe 0x8fc34a832d03f2)) (q (w 0x10dc21a811b0a02 0x1bfa087c35502d6 0x6da08dc4c70dae 0x5fc0c080d500f2) (w 0x1e60b584fb093a 0xc840f285450dcd 0x1bfc16e824f0aa6 0x131c17a86d70de2))) (q (q (w 0x156421a82cb097e 0x1e406a813482eb 0x19c0ba85cd0302 0x10d40e182cb00c2) (w 0x1ac4360816b086e 0x10841cf41358356 0x11942b780cf046a 0x7942e6818105be)) (q (w 0x13fc2a9849d0d7a 0x1a54190832d0a0e 0x10d416581350a02 0x1ac41aa816b086e) (w 0x15141e141358356 0x93c12a829b0a9e 0x15ca0bac5590386 0x3042a2831d0822))))) (q (q (q (q (w 0x15641e1808708ca 0x1df432440c183ca 0x153c12c83a90716 0x5f401d80ed0182) (w 0x134c259849d0d2e 0x5d4176850709fe 0x159c0b5839101ae 0x1554054806703ca)) (q (w 0x7fc04c403b80ca 0xcf41eb82ab0096 0x156423284630a9e 0x12f2025c0a903ca) (w 0x88c0a280998a9e 0x9540f7869d0536 0x151c378846d049e 0x12c21e840d09fe))) (q (q (w 0x8ac39c838f07c2 0x12dc054803b0ade 0x17c03280670aaa 0x70c16582e905aa) (w 0x5ac0c58437086a 0x1ac41aa83090ab2 0x14c02d804f0ace 0x12e0bc874b03ca)) (q (w 0xe2c2a782590751 0x5d61c883950182 0x1a7409f84110131 0x47c0ba856f0e72) (w 0x2b4251822302fa 0x127434b848f0152 0x3b4078855509a6 0x7f40fd850709fe)))) (q (q (q (w 0x1a5413a81ef03f2 0x1d2c0f2804b047e 0x4d4027805b00a6 0x159c358830906aa) (w 0x5e40e182cb05aa 0x1b040b58437086a 0xc3a025c1ab0ab2 0x98c17482d506f2)) (q (w 0x12441fa83a68133 0xa64056c1170ae6 0x234210844b089a 0x1d0c1a1876b0ba2) (w 0x79404c856d0176 0x15640bc804f0e96 0x2b204cc04b0356 0xf5c1ea844b089a))) (q (q (w 0x156405d87430ed6 0xa6c2b940ad871e 0x119c343844b07aa 0xb7c190832708ca) (w 0x10d40e1807905ba 0x94c13541358ade 0x7ec170413f81e2 0x5ec0bf816d036a)) (q (w 0x134c24e80490322 0xb7428084fb09e6 0x5ac21b84350596 0x3b4127826a8093) (w 0x15ca0bac3a7074a 0xf5c1ea811707ea 0x1194233844b089a 0x154c09a80490642))))))))) (q (q (q (q (q (q (q (q (w 0x4fc2ac8437015a 0xad42b7838f02ea 0x1a72024c2cb02d6 0x5fc0a284bf0dd6) (w 0x5d402481c503b6 0xe3c2ac8437086a 0xb2c0b582b50ade 0xa9414f83888093)) (q (w 0xc32586e9015b 0xe6c1cf83d7018e 0xb7416f8321046a 0x1940338079016a) (w 0x15b41c7804900c2 0x26415a810f0ade 0x64c22b82cb0096 0x10dc21a81790386))) (q (q (w 0x6ac360816b0316 0x13fc26a854c8093 0x8fc34a83e303f2 0x10dc21a82cb027e) (w 0x14c02d805902d6 0x95a025c23901ae 0x4340fc846d08f6 0x5f4277811f03ae)) (q (w 0xa6c24e85430a3a 0x13ec27984f70826 0xcf425883970a72 0x10d422b83210692) (w 0x8e406b858102d6 0x112c364808a80f3 0x22e23283c30842 0x131c15986d70b59)))) (q (q (q (w 0x714204817d09c6 0x14a426a80790116 0x19c05384b707c6 0x35c11c804b00ca) (w 0x10d422b82cb0722 0x64c2ec816b086e 0x16c027830d0c36 0xd5402c858100a6)) (q (w 0x25401582608097 0x7f434e8591054e 0x9d411f80ed03de 0x10dc23482cb05d2) (w 0xaac15782188057 0x25434e407987ea 0xb4c0a281490296 0x164403c80750c76))) (q (q (w 0x1ac036802b00ca 0xd5402586230e72 0x11a40bc82e906f2 0xc340c9816b0316) (w 0x1882015c0590b02 0xae015804b8616 0xc3430d810f0095 0x64c2ec84570056)) (q (w 0xae0e180490ac2 0xda024c19d0abd 0x6ac02440378572 0x6842ff408b8056) (w 0xae015808b0ac2 0x7bc1a7803b047d 0x1ce423883750ade 0x10d416582d507e2))))) (q (q (q (q (w 0x153c029805b009e 0x7943b5856d0d66 0x10ec22481790e96 0xee0ce855f02d6) (w 0x8c3a482010421 0x11243b585590ade 0x159c0f286b3067a 0xd3c29d85548047)) (q (w 0x11c41ba81ef0412 0x1d24100408b8892 0xc3a053c4730133 0x7943b5803b04c6) (w 0x5e417482d50e96 0x1aca01dc4490ab6 0x1bfc190855303ca 0x1aca05ac43505ba))) (q (q (w 0xfc41c786f50b7e 0x14cc2b780cf038a 0x17340c0817f08e2 0x13ec269849d0b86) (w 0x10d416586b1016a 0x6742af816b0892 0x5441bf830e816b 0x1d24100853307e6)) (q (w 0x5ac04582b50ade 0xba416a819d0abe 0x98c2ac84570596 0x156c2bc803b016a) (w 0xee0d5802b0326 0xdcc045c53b0b21 0x11c41ba81ef069e 0x6842ff83f10892)))) (q (q (q (w 0x43602c858100ea 0x112423882ab0a65 0x11240868464823f 0x7bc1a7853a821b) (w 0x1d3c23883750b22 0x17fa09ac44907e6 0x16440f7834f0a76 0x1d3c238837507be)) (q (w 0x7ac26d844907e6 0x16bc02c8581021a 0xc5437b8472821b 0xf5c29c81170626) (w 0x16bc362829708ca 0x46c2c0414b8892 0x52c0e284db02fe 0x1cac18583f10c42))) (q (q (w 0x4d415a8623071e 0xb2c0d085ff02d6 0xc3430d85af086a 0x15842ec862d021a) (w 0xae0c9802b0076 0xac01dc1ab0ed9 0x46e0d385ea821b 0xae015810d0ac2)) (q (w 0x10d402c86cd0dfd 0x4d63b0864a821b 0x9c431b8167080d 0xf241c7839b073a) (w 0xad420d86d48297 0xe7419f802082a3 0xe3c1e4863b0e6a 0x35c11c815082cf)))))) (q (q (q (q (q (w 0x7f411f4151886a 0xf54230417586c2 0x64e11c872082f7 0x6d631281ab0ae1) (w 0xf9c1d5402b8056 0x153c2ba8411036f 0x75e2b780c1075e 0x1ce40a584110c01)) (q (w 0x2a411181d70d3a 0x3b40f781fd0aaa 0xc3c1658275047e 0x11a41bc82e905aa) (w 0x6a42ad8355086e 0x794027819d0abe 0x7e60d181ab0e96 0xc013824d04e5))) (q (q (w 0x15d407d82bd004f 0x153c1a4806f0922 0x15bc06081d7075e 0x6a42ad819d06f2) (w 0xed2060c1e50356 0x98c060839108f6 0x2a40d58379061e 0x19c2aa84b70a46)) (q (w 0x13c3a581f900ca 0x89417482d50346 0x6ac0ce855f02d6 0x93c19085448153) (w 0x154c37882dd03ca 0x4342ba82f50dae 0x35c1d784bf098e 0x156c21a82cb0b9a)))) (q (q (q (w 0x157c0b585590352 0xac05481ab033a 0x15bc0a586e68153 0xb5418781a30152) (w 0x6ac0d4837905d2 0x3060d5855c8153 0x8a2054c0a90075 0xebc2a78575013a)) (q (w 0x1d2c0f280230d66 0x82c2ac8579016a 0x98c01582e90ab6 0x2d61e882008047) (w 0x6ac18780a90045 0xba416a81a30352 0x1d42c0402386f2 0x1ce431d805907ce))) (q (q (w 0xecc3118629021e 0xc342ff861b0762 0x115c0d686c10342 0x8c2b086170056) (w 0x1da4311407582f2 0x186c1d983b10c52 0x1d431686c1061a 0xac2b081a70bd6)) (q (w 0x108423240238046 0x1ca41e8820c80eb 0x15bc0b385748153 0x1b0413183b10766) (w 0x68c16a86b10ada 0xac01181ab0352 0x188418585608057 0x8e0da802b0046))))) (q (q (q (q (w 0xae39480b50d89 0x2d61348699093d 0x5d2086c3e707fd 0x3c413a410f80ca) (w 0x5ac087414b80ce 0xe6c249839e821f 0x5d625b84de82cf 0xea20dac3f3074d)) (q (w 0x8043a641d78f06 0x129a0fcc1db03c6 0x7ee0098009001e 0x186210cc3b102a1) (w 0x1af434b84b10642 0x6da111c2390862 0xa040da41b784b2 0xc340d741b5822e))) (q (q (w 0x15e405486c4849b 0x2a6186824d0ab2 0x15b4129c47f0045 0x119212ac30d0612) (w 0x9540544269867a 0x45a054c0230436 0x1cc41f483e70506 0xf44210844b089a)) (q (w 0xf9c25a4255879e 0xdfc359426b87ca 0x9d6224874104e7 0x119c140c3d1022d) (w 0xa9e210844d02aa 0x1d3c1e8820f022d 0x18d4107c6c50e52 0x10ec0b582d70b2a)))) (q (q (q (w 0x159c35881a10c0a 0x8c05485b50bde 0xaae13784048153 0x14140cb826f0c05) (w 0x65e1f287290c7a 0x65c137c47f0af1 0xc3412686b10ab2 0x10020cbc0230436)) (q (w 0xfa126c3d10246 0xb5c2ca403f82c6 0x85421d816b0ca2 0x18f408b8605035e) (w 0xf94394824d0372 0x17bc2da80230436 0x26c0348260842b 0x2ac07b83690756))) (q (q (w 0x6842b3406989b6 0x6bc23f86508137 0x2a410a86570136 0x26e011821b032e) (w 0x1c4c054c13b0801 0xfb431e413b87d2 0xffa0cbc4db03d6 0x514054421587de)) (q (w 0x9c409084068153 0x9c639a83bf073a 0xe3c39a85a9071e 0x4841ce42af8c76) (w 0xf241574121877e 0xad60d0830e855f 0xb7e21a80d709f1 0x98c17482d50569))))))) (q (q (q (q (q (q (w 0x83a170c3790136 0x161c2cd86f309b6 0x183422487930f2e 0xb2c10c85c50d0a) (w 0xec416f43118046 0x83c3cb859a85bf 0xc762e286850c1a 0xf1412a86db05bd)) (q (w 0x1b241358730864b 0x118c2c584210896 0xb2c18e83250d8a 0xc7618880590046) (w 0x5f42d6816b0c1d 0x127436b82b303a2 0x1024290851f09c6 0xec406b82390732))) (q (q (w 0xc9621a82250596 0x1e5c26d87530b35 0x1714342860d0b0e 0xe5c20d817c864f) (w 0x122427d827d093a 0x138c15981d10b5a 0x8e41928409076e 0x89416583b101ae)) (q (w 0x746029805b086a 0x16401181c5064e 0x9f6129831d0622 0xb2c1d881d102a1) (w 0xc8408e86d283a3 0x11243628465078a 0x17f208ec4310596 0x8c08e82b388fe)))) (q (q (q (w 0x476131870d0bee 0xac41e2824f0975 0x50420284010c06 0x9340dc8117027a) (w 0x1d9c1f287290716 0xec408e82b30623 0x169c2fb870d0862 0x98c01182e104fa)) (q (w 0xa9c3b5411d8136 0x6843a585590686 0x98c17482d5056a 0x9f616583b102a2) (w 0x9f4153c1a10add 0x15640cb874a84fb 0x1552159c1a10af2 0xeac034824f0b8e))) (q (q (w 0x10dc17480f707d2 0x7ac2ac84db0686 0xb5415a81a10e96 0xacc13182cb05d2) (w 0x54411c840909fe 0xa9c0e282cb0762 0xc8416f406984fa 0x11243628465078a)) (q (w 0x9f612d857881ef 0xf9c1d2829f07fd 0xe5c27583c50716 0xec4190833d05be) (w 0x252159c23901ae 0x45c15487130282 0x112c22683d109d6 0x119423385450842))))) (q (q (q (q (w 0x3dc174806b0566 0x1642c286c90b82 0x2bc16583b102a2 0x182c2b6810f0b32) (w 0x16407b827d086e 0x25616583b102a2 0x8c185821b035d 0x2560348095015f)) (q (w 0x10d42e083110cf9 0x1a404a80af0472 0xaa604d83b1023a 0x147417c838b0e25) (w 0x136c0be80ed098a 0x182c2c2816b0df2 0x102426680d70b82 0xaa405783b1038a))) (q (q (w 0x54411c8059012a 0x8c21a82cb0762 0x1a604d811d00d2 0x19cc04ac30b0add) (w 0x1a608e80690137 0x6ba057c1a10ab9 0x17d405781518616 0x8c10d811d00d2)) (q (w 0xe742d0802080d3 0xf2439184210736 0xb5415780688043 0x2be0d0855a80d3) (w 0x163c2d1820f0e39 0x2bc2eb80230f2e 0x136c3a9871c823b 0x1e4c2bf85a3023a)))) (q (q (q (w 0x8c3cb858f0596 0x178208ec0af0bae 0x86c057811d02a2 0x1a603485d50046) (w 0x15d2057c30d0af1 0xc34322411d890e 0xaa601186b1023a 0xace329830d0ae9)) (q (w 0x18f2154c0690551 0xfcc31e42df8f0e 0x1a4416f861085c3 0x1e2216fc1eb0b96) (w 0x121c011431d869e 0xc9e22683f6864b 0xcbe1ea834908c1 0xc3a198c47d0045))) (q (q (w 0xde419ac26305d2 0x1dc1b784b88693 0x1e4c2ce8589065e 0x1ac1f886110f2e) (w 0xb5439c82b500da 0x98c01182cb05d2 0x1ae22485cb06f2 0xb5434086910692)) (q (w 0x1b619282cb0432 0x71416f818b03a1 0xb2c035868101ee 0x1642ba85890d22) (w 0x8c2f1806d064a 0x19e4185857480d7 0xc2c2bc406d80d6 0x746035827c80ef)))))) (q (q (q (q (q (w 0x166c31e85310c19 0x4443aa83f3038a 0x171422481f10ed6 0xb2c10c82a684fb) (w 0xc843aa8630854f 0x131c37286d70d4a 0x5ac29883530b36 0x161c0e682a70c1a)) (q (w 0x8c33985c504fa 0xb2c10c8449086a 0x30c12484e084fb 0x13aa153c0cb000e) (w 0xa9c0f884db04d2 0xfcc1f88449065e 0xfea0f8c38f0e56 0x1cd417683c504ca))) (q (q (w 0x131411a82f509da 0x5ac1a98159097e 0x161430581cd0876 0xb2c17482d5056a) (w 0x5ec2b9415984c6 0xc2c11b836506fe 0xf841f881f102b2 0xb5413e838f0e56)) (q (w 0x8c0ae83b304c6 0x7bc37641598892 0x133438c863d0b32 0x7ac20483f30e9e) (w 0x8e407b81c509b6 0x3de16586730b82 0x6842ac82e10331 0xc2c0f9855e82bb)))) (q (q (q (w 0x3dc3b581eb02ba 0x161207bc4490046 0x3dc0aec74b0616 0x7c40ae417b80b2) (w 0xb540ac805902f6 0x1b41d9806b04c6 0x6cc318415983a2 0x520bdc6730b8a)) (q (w 0x15f43188337067e 0x86402c80f70b0a 0x5622482cb02f6 0xc840b586cb0d49) (w 0x161415a86310c16 0x98c17482d50b82 0xc2c11b40f7886a 0x14cc224802301ee))) (q (q (w 0x98c0f8837507e6 0x1640ae40f785aa 0xfcc00a81f101ee 0xd3c1ba853307e2) (w 0x1b41d981d102b2 0x56035826305aa 0x136c232832708cd 0x3de0dc81ec80db)) (q (w 0x1ac2f0830b0ab5 0x14340114015802a 0x9240b3406b802a 0x15d20aec00302b3) (w 0x1ac18580150662 0x1ae23e8574802b 0x15720bdc0230616 0xc942fa81998616))))) (q (q (q (q (w 0x1a415480150bf2 0x13fc20d8040802b 0x8e41658695047e 0xd0c03640418876) (w 0x1b6068817c80d3 0x136026831b0461 0x5c2068c067027d 0x10ec235413f8876)) (q (w 0x6ce21c835e82e3 0x36a06cc43101b1 0x10ac05c40db8866 0x73621d87728173) (w 0x1e208cc2270231 0x10ec35a407987e2 0x43e21b810e83a3 0x1b4a0f8c4310da9))) (q (q (w 0x10ec0a541f38862 0x86621d82d68297 0x15e2113c19b0029 0x9c382423f834e) (w 0xaf412c8229036e 0xc3c066820f06ee 0xa5c22487670e82 0x11243a084650626)) (q (w 0x4f41558602804f 0x33401385350282 0xf943b38729061e 0xb541598027834e) (w 0x9660d380bf05d2 0x69c132c3250ad9 0xa9e243856c84fb 0xaa6184830b0acd)))) (q (q (q (w 0x96611f825904fa 0x11940b987030971 0x190c29a8117052e 0x192a13ec7670892) (w 0x4c0048283045e 0xe3c205832f001e 0x32c0de8116845f 0xc4c18a85330186)) (q (w 0x112414b8465069a 0x6f61c7872b07e6 0x6f419285c10a69 0x1cac1f980e505aa) (w 0xcdc0fd41bd871e 0x16d429a86b3052e 0x9f411781bd0612 0x112439583f107e6))) (q (q (w 0xe441c780e5047e 0x69c2ad41bd84b2 0x8be174873c83f7 0xec4218831104e9) (w 0x15642b785750472 0x8be0d38263045e 0x15540fa80650081 0x8dc2b7834f06d6)) (q (w 0x112401182650abe 0x1c5a117c22f0766 0x69c11742598472 0x8dc29a8272845f) (w 0x69c1f9830f0ab2 0x8fc117838f0e56 0x6f413182e905aa 0x6f600a822703f6)))))))) (q (q (q (q (q (q (q (w 0x69c117c47f0ad9 0x540de80230612 0x8fc0d38566847f 0x614399423f802a) (w 0x17a2132c3c90042 0x69c19a427382f2 0x3bc2ed427585aa 0x111c37180d903e2)) (q (w 0xca206cc4170826 0x64c08383c50cee 0xe941d5838b01da 0x127c236824f07c2) (w 0x12cc1d88263086e 0x13cc2a182f509f6 0x1b8a083c2cb04b2 0x64c1cc841b01fe))) (q (q (w 0xd42448277050e 0xec411c821304ce 0x139427d84d30862 0xd612c84f70a3a) (w 0x10841e2853508c5 0xeac1d4819307d2 0x6340c880ed0836 0xd7401a824f05d6)) (q (w 0x5c41d8843706b2 0x8c0fb84fb09a6 0x96427982f5039a 0xb1c2a540358596) (w 0xf840a6815b080a 0x36401a846d020e 0x150c28e8171039a 0x13cc27b84d305ea)))) (q (q (q (w 0x8e41d8825909f6 0x7dc0e184370596 0xc2c2b885590046 0xd4132856e806b) (w 0x9cc13182d50616 0x5ec13a403584ea 0x6f411f81fb006a 0x36601e8035802a)) (q (w 0x1e4c224821904bd 0x15e42ac856d02d6 0x36401182cb0aba 0x3661548035035a) (w 0x1194233844d0501 0x94c35840ff89b6 0x36601a81a501b2 0x157418783790479))) (q (q (w 0x8c083c2e905aa 0xf40d6814d84c6 0x101a0adc03501b2 0x62071c0e302be) (w 0x36413182e905aa 0xd0c07f417b806a 0xd4c07985530266 0x7340b580dd00c2)) (q (w 0x15742ac81b30df2 0x15d4269849d05ea 0xeb427d84f3035a 0x8c07e82cb04b2) (w 0xd8a06ec03d0386 0xf240108735038a 0x25c0c040f385aa 0x13ec269849d0df2))))) (q (q (q (q (w 0xe3c2aa80f3005a 0x15bc0b58435021e 0xba416a81ad0aba 0x11a4011821b0596) (w 0x6b42b8801701ba 0x98c0ad803d02f6 0x694011803501b2 0xa44230402d806a)) (q (w 0xf60528552806b 0x25e2b682530af1 0x25e04b81a70029 0xb54174819b004d) (w 0x3c29f858c804f 0xfb414180090026 0x472052c37507d6 0x155a013c023004e))) (q (q (w 0x15ec1d0830f07da 0x1c8c0ee81850ab2 0x47422482d50792 0x5401182e9004e) (w 0x9e00a81a7012e 0x15b203ec06500f9 0x9e00a8027034e 0x25e1c783f10e55)) (q (w 0x160c226812b0035 0x1b7c0f4840b08ce 0x89c2af401b8686 0x13342b281f281b3) (w 0x118c1118321078a 0x4ea06ec23908ca 0x1a9c0c740f388ba 0x1e40f9841b0716)))) (q (q (q (w 0xcfc1c383c50ae6 0x11942318321066e 0x1e42b9413b8316 0x3b419f8387074e) (w 0x106c28e818f0c32 0x62c258839709ee 0x88c26682390862 0xf3c00480ea80f3)) (q (w 0xa2423381e70536 0x62406780790642 0x4ec21084230896 0x62c1128223099a) (w 0x15bc11c85530ae2 0x13c00d83090ace 0x5bc069839680f3 0x18cc1cb40d38836))) (q (q (w 0x1c4c1d5838b049e 0x1394069818f01da 0x12c427d84f709a6 0xfa409982390762) (w 0xb1c059803e81a7 0xd7405a80310652 0x14d4069828904a2 0x17c03383d300f2)) (q (w 0x89421d821b0596 0x15c401181f70316 0x15c2b782390762 0xc242b3855300a2) (w 0x13c185801b0ab2 0x63429682f28063 0x37426684ff0842 0xfe21d82cb0446)))))) (q (q (q (q (q (w 0xb2c0e883d301a5 0x17e0c582250876 0x3ca033c0330e49 0xa241ae80410842) (w 0xfc29a805f00ce 0x8e402b80510062 0x15c42b785530762 0x62c11285590596)) (q (w 0xc242b3802303ee 0x1ac027801b0616 0x1292018c30b0046 0xc42aa836100ca) (w 0x7dc21d83090ace 0x6c185855b0046 0xc2c06c8579009e 0x6e00a8027005a))) (q (q (w 0xcfc1c282150ae5 0xe742108367066e 0xf240108535030a 0x15e405f826300d6) (w 0x8c01382d50ab2 0x9c185801b002a 0xc609e84048037 0xdac2aa81f500f9)) (q (w 0x26c26b8237069e 0x5e4011837908ae 0xc242b3843b08d2 0xfe185819b0abe) (w 0xcdc21480130461 0x45c359829702e6 0x1cac07283f30a6a 0x1564224838f012e)))) (q (q (q (w 0xc2c01f82d505d2 0x5601380150036 0x1d2a00dc1b9042d 0x15e408e802d0212) (w 0x15b423f80230ada 0x1e5401c40278046 0xd5c01180150aba 0x9e2b680270aaa)) (q (w 0x10941c0831f0ae5 0x101405583690842 0x3d41f485550e26 0x3fc31783cf02be) (w 0xeb40a68575021e 0x15742ac874b0686 0x67c2af83090ace 0x540118571002e))) (q (q (w 0x41a00bc02d004e 0x8c0cf855f0612 0x38a01cc027002a 0x1a401c806b0792) (w 0x156418480170ade 0xb5401180270686 0x6b4016874b002a 0x5600a81a5002a)) (q (w 0x8341e8824d08c5 0x5e224872907ca 0x6d2011c38f024d 0x45a013c7770226) (w 0x174a016c5350a6e 0xe606480cd0362 0x12a40db871b0751 0x1c00680c9019a))))) (q (q (q (q (w 0xf24138403f8022 0xd1c3a34041871e 0x15e0fc86b280a3 0x17e22485170d45) (w 0x17b2033c1c7029d 0x45a034c337067e 0x954232406b827a 0x26e21985c880f3)) (q (w 0xa0c00780130459 0x1c6a055c247048a 0xb9c14f824b0006 0x1c4c1e783c9080a) (w 0x18bc0e080f502be 0xd1c07f83e9060a 0x79403c80508167 0x9a42f64051868e))) (q (q (w 0x14405981ae80f3 0x2d61b983748167 0x2fe13c827b06ed 0x1e2069c00d0ec9) (w 0x1d3c12184db052e 0xf0203cc4490b72 0x5ac38740d9859a 0x15e40d5862c81bb)) (q (w 0x3ae075818881c7 0x82a079c1ab0235 0xaa07ac575090e 0xf24011402b83f2) (w 0xf7402a816c8047 0x4e412b85250002 0xa74012841508da 0x152404982ef05e2)))) (q (q (q (w 0x1cc26084550932 0x133426884d300e2 0x7f403286a10122 0xe4015400182d6) (w 0x27c000402588d2 0xd3c1be400186aa 0x1a6c17a869e8057 0xa0c167842880ab)) (q (w 0x1902032c0cb019a 0x1ca4318833b06ee 0xba40d781970cfe 0x1ab4032830706f2) (w 0x6c39440718892 0x1fc021401b8cfe 0x18fc05980290102 0x1c6420281470592))) (q (q (w 0x7ac0ef83ed02be 0xc1400d834701fe 0xde41748071033e 0x11243568065060e) (w 0x119419d85728037 0xc1c35684490036 0xf4409184028037 0xc601882168053)) (q (w 0x7b40188039032d 0x47c23481b90052 0x6c1f583750542 0x9418381ae8053) (w 0xc401c820c8063 0xf4400d811f08d2 0xa601280290d8a 0xa4202810b0c05))))))) (q (q (q (q (q (w 0xfac1ba82a50542 0x15a00dc0250036 0x47c05f833b00ca 0xde417485330422) (w 0xaec1be40258892 0x87402240298142 0x1a8426885130052 0xc84182855503de)) (q (w 0x76c3628131024a 0xddc15682a10402 0x1564318833b05d2 0x81c2248737060e) (w 0x15cc3c48379004a 0x18c419d82030abe 0x15640ed82970892 0xc741838025040e))) (q (q (w 0x18c419d82970ae6 0xc1c2ac81db0892 0xc1c3b68025040e 0xa608e8560804b) (w 0xc630884870bfd 0x9401cc3070051 0xdcc052401b8036 0x1ca4318806504fe)) (q (w 0x1ab4047844900be 0xfac05a40258ea6 0x3c11987668087 0xcec02180130012) (w 0x3e00d86ad004a 0x4e183855900ad 0xc1c00983450ae5 0x824299836f023e)))) (q (q (q (w 0x3e007801b0072 0x15e42aa80010aa5 0x62c112843b0ae2 0x1241fc80510ab6) (w 0xf142d84001860e 0x131420087310a3a 0x76c10f817d07d2 0x1442009c433038a)) (q (w 0x1cc41be838b09e2 0x152c1f380a30572 0xc8419d80b10ae6 0xf3c1e8846503fe) (w 0x6e2ac83c504aa 0xd14210807b0ae5 0x6c23384630676 0x35c10283b10026))) (q (q (w 0x154c2b783550866 0x5ac00a85590af2 0x4e02480510ab6 0x101c20082a30011) (w 0x1c8c0f1821f018e 0xb8c1cd83a10842 0x18ec1e4833b068a 0xc1c00980008037)) (q (w 0xc1c2ae40018036 0x15e2000c00f0002 0x3c00083070e02 0x4e171839a8003) (w 0xb8c055844b06cd 0xf2439c873507ce 0x3c18385788037 0xc1c0d48701001f))))) (w 0xc1c2ba40018002 0x6000800f08f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139527815793483863),(4,119860593524869),(9,1062975421309231317),(10,16979255381),(11,1148557009375125666),(12,1008923978503880873),(13,1139543212245557345),(15,8449626715836416032917),(16,9335137994715539505340),(17,9335137994713995837608),(19,5172611207969536688684935725523106),(20,131954281480289),(21,12987512183940916576288),(22,9335043392732535292066),(24,1080969475899793462),(26,1139548160517578949),(27,99135754568056224505733137),(29,1581108),(30,702645111263600673),(31,132504641364052),(32,9335137994714801143976),(35,12544348966810663952413),(37,105563384709184),(38,117661972979867),(42,15237447501881062907935),(43,1148557007965921442),(49,131951596904513),(51,122105418783588687511167017),(52,9335065932723455115348),(53,860289795288826018),(54,93091568025196665124528169),(55,13356032097),(58,139103456428220),(59,17047494782),(60,9408979004856500199508),(62,160630060596891669320068085504500591484957),(69,3894613861366501778818508297527349),(74,15302664292),(75,17114636495),(76,9408979014204631015586),(77,11363649242107862130708),(78,1148550409084084386),(83,77078356178959722744389794),(84,132506990272679),(86,1013430876330582176),(87,17047298174),(92,107599010140684363212816420),(94,14905446628856175190060),(96,12953485364),(97,137454323122354),(98,139104396026020),(99,810742502202318980),(104,26297162171439285639913479),(105,1017931176953036963),(108,12618104422856248451091),(109,11363649248705133297709),(110,11363649245956488470569),(111,1744982),(112,1139536614974136489),(113,17046683712),(114,1139536614974202029),(116,1144046262788087982),(117,564557484106178382911016960132),(121,10268180532),(122,131951596675124),(123,7084410015749225414812),(125,819750800968704134),(127,9335137989765186732189),(130,11363757363134139375652),(134,132506990543055),(135,4685864854622742945823),(137,8892402620099441590445),(139,102266259734690),(140,262470492369558262365773406226),(144,8707894651362471190696),(148,837769598330101906),(150,16912818300),(154,72241656614175693541277830),(155,93696104699460627078701094),(159,1396163716931960851),(161,130857051938942),(165,28412966863738020437499911),(168,1013415481489916072),(169,14610330271413866733609),(170,132506319249583),(171,1144037459043811393),(172,5132016674573996467982646822371460),(174,5132016674573996467982646822371463),(176,1148550409889521826),(178,15033770080),(179,76473007717332334281031812),(184,1396163717401862163),(186,12064553466461813907462),(187,5152356029419381379832756267360411),(193,1139543212245614780),(202,139650124464192),(204,15100969012),(221,544759509646406076895413289100),(228,140203907653798),(235,1144046261915467942),(236,869298643609600157),(243,1139543211641315501),(248,257522057164249056065618214932),(252,1148557006153949346),(256,1148524020670759074),(258,688200),(261,10201071668),(262,1148522920622260386),(263,9408979020801365000351),(274,1491011),(276,1148550410023805104),(277,27381235811),(279,123155503898689),(288,1468220762757849094),(292,954875284611965060),(294,1139543212849340589),(301,139648245416032),(302,132505581248678),(304,963883583378350214),(309,1085498916467212414),(310,99136086640987943144554504),(311,139648178069569),(327,132507124736176),(331,140204712763580),(339,123155503784001),(343,9335137994715539341480),(346,1008923978503880887),(354,1085497267669508272),(361,1144046262788145326),(365,1531274456545656852),(371,1022438075987951764),(378,3383639),(380,107598124629397786098835497),(424,119687567288493311217205314),(429,139650862874749),(435,1139548160853319900),(442,140204713033950),(445,8449626707038980866180),(478,1135037413527748780),(479,8707894651362471149736),(489,1823994134176776196),(492,864791192402665526),(493,1135039063399170220),(520,1008922878656700568),(545,1022576255735541137062188507191),(586,1819512527466643500),(587,126034501659974905484714052),(589,106115086336040),(590,3547445),(591,12617996332616766767159),(593,1783483730447679532),(597,864771401797632064),(598,704596),(599,3481897),(600,12544240884268099321929),(601,3547433),(603,15089819494550180372486),(608,3416373),(609,3121461),(612,9298244511516996272300),(613,138554572800097),(617,3547447),(620,963850593599782998),(622,981897982156128310),(626,3481929),(628,83572682702980),(630,3481969),(632,126034796825896133218549796),(638,15973785798),(642,132507124760749),(645,9298240002969432588484),(647,9408974517204422500559),(653,89464348029142593159110694),(654,3481957),(659,9371972920119111884869),(661,99136086627470547662479430),(663,124826092412252981700476978),(665,140204712902846),(666,1139514621721690274),(672,14227767348),(674,9335137989766797557922),(679,1139532215585317016),(680,105563317837937),(689,12886384704),(697,119860593524888),(713,12147949622),(719,138551351246961),(722,995412079304810661),(729,257522057164172478927826354196),(731,122105418783589787157012521),(737,93701159728911094555271221),(744,8744747577974843482260),(756,442420),(758,981901280825409620),(769,140203907399846),(787,1148557009375109293),(792,9335178522162974015650),(797,9335137994716076212392),(800,140203907596385),(805,1017922379652071558),(815,881448370657337264749968695332),(822,1080981564823355457),(838,138554572021825),(843,3416421),(845,3383607),(849,140204713017564),(852,13490126932),(853,10201235528),(854,1148557009375371469),(855,10201333832),(856,786504),(857,140204712886460),(859,111229919670204060412805168),(860,14429651040),(861,881448370657337257603008897060),(862,3416405),(863,11342643264),(864,524328),(865,12080980020),(866,140204713017532),(871,287227781813447336650000859156),(875,3514709),(876,25692699239112873404039188),(878,139654889406561),(887,11363716799950899028004),(893,14905446628856040955950),(894,1139534965237235890),(898,100067437764742),(899,1067478469435760772),(900,1144014369299636278),(903,11363649245956354228265),(904,17613609726801645310645872814238875652),(905,132506319184038),(906,1080987064260624449),(911,89464237222577360865640456),(915,140203706310846),(916,140204713058494),(917,17114710242),(918,980480550969046753614878007362),(920,15973761121),(921,15839568036),(922,15839568068),(924,15973785697),(927,12581201908815595192340),(928,140204511731934),(930,119989023840511190087385094),(933,810733705034899477),(936,623994323798635252136325742724),(939,2924853),(941,15369535652),(942,1062975421308969141),(947,17114734818),(952,140203907653830),(956,9408843892471847182400),(957,9335178522162302927010),(959,132506319183969),(962,1148557008100360354),(965,8265145769249046364316),(968,9335183037306198368418),(970,28412966877254317213392927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1511454,get4 s1511454 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1511454 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3ec172800301d5 0x3e0a08535005a 0x1acc383818705cd 0x98419d80030d46) (w 0x3c30182a50ae6 0x1d9c394801b084e 0x1ab4174818b0c82 0x69c18285590c4e)) (q (w 0x69c2bc81a70b26 0x960668766801f 0x3d2007c00f0001 0x3c0008179034e) (w 0x11fc0d18562801f 0x2007c001001e 0x1d02000c00f034a 0x6ac2b6400f86ca))) (q (q (w 0x4183856c8073 0x10e0d0856c8003 0x10843ae40458c16 0xf241b381830c76) (w 0x618180008093 0xba4028c1ab061d 0x1542cb405f8002 0x1c3c07b84bf00f2)) (q (w 0x1ca41f281c5049a 0x121c330847f0cca 0x5ac00080150c3a 0xe5402a851880cb) (w 0x1b1410783c50b2e 0x150406b843300ca 0xc3c1c58607034e 0x19943308767056a)))) (q (q (q (w 0x17c30e847f090e 0x16e417485dd0762 0x4326865d0cb6 0xba400c4055802a) (w 0x15a202ac0550002 0x17e00080150356 0x1960c5817902a1 0x1502016c1e70059)) (q (w 0x400a805f00ca 0x6842b4405580aa 0x400a80550c0e 0x1960d6856880ab) (w 0x15602a80150002 0x8418781a70045 0x86000805505d2 0x198424380510c39))) (q (q (w 0x432d82e90042 0x41748019002a 0x1a415f810c8043 0x8402a83c90092) (w 0x17b2011c001002a 0x18c41ea853306ca 0x1cac03483f308c2 0x1994224838f012e)) (q (w 0x1874011866108fa 0x5400085b900be 0x54032802100aa 0xc342b440218002) (w 0x600a80010042 0xd2a010c5050419 0x44c08b4023862e 0x113c2288155074a))))) (q (q (q (q (w 0xf9404e84710842 0x10740f840518406 0x35c1d882390b66 0x17e077871080ab) (w 0xe9c1d2802f01f5 0x5fc261845880cb 0x75421780590666 0x16439f804680d3)) (q (w 0x8ec3674047885a 0xebc1cc405981aa 0x17c400a85f280e3 0x1dc401781c880e7) (w 0x1b60e9806c80f3 0x1ee30480150c0d 0xea203fc6410d25 0x172a040c0c9019a))) (q (q (w 0x11e42e7408f8906 0xf9c130803f002a 0x942e983a9074e 0x16f425580cd0192) (w 0x44003800d0602 0xfe00085ce804b 0xc042de8025011e 0x1c00884ab0ab2)) (q (w 0x3240694025801a 0x14c3a2408f819a 0x24e240803e8123 0x24c26c83010ab1) (w 0x24e0068011000e 0x4400381ab09d1 0xbf42e0409f801a 0x120c25540938126)))) (q (q (q (w 0x340038011013e 0x1e04985bd007e 0xb4a006c0ad04c1 0x461d483a5028a) (w 0x113c22880270749 0x9e3a083e50842 0x1a4c01fc1d5008d 0x1a4a023c0150596)) (q (w 0x1a4a049c0150656 0x1aec16c409f8002 0x28621886bd0d2e 0x27c051c4850cf9) (w 0x18b417d86710606 0xe3c0a184fc813f 0xbec00085f2814b 0xc040d740ab8bf6))) (q (q (w 0x2c61c780e0815b 0x45a059c3150185 0x1b0c05640b58292 0x1ce05585fb00e6) (w 0x304039818b0bd1 0x9b4019824080e7 0x2ae15b83b30a56 0x101c202812f0169)) (q (w 0x103c25840b58372 0x30e3938730817f 0x7640f083e90991 0xe9c017800c8193) (w 0x36184838f09fa 0xe941d3802f0e09 0x1360268176805f 0x4a2065c3cb0e69)))))) (q (q (q (q (q (w 0x1e413040cd822a 0xdc41ba40798ee2 0x12142fa40d387d6 0x3860df806a81ab) (w 0x7600e82950491 0x1aa075c12d0bc9 0x172a035c1b90246 0xb4437e4007800e)) (q (w 0x15a400a856a81eb 0x177400a85de81ef 0xa6414a873481f7 0x1cd42d280c4820f) (w 0x10ec06c40c58792 0x426218865e81b3 0x2d2036c42f00d9 0x8e4050406b80d6))) (q (q (w 0x20604085448143 0x3a02cc05b00b1 0x8a42b9400f889e 0x4dc08140b58af2) (w 0x44e1858576821b 0x7c2008c2610021 0x15da08dc6d90836 0xecc08ec655061a)) (q (w 0x19ec39c83e50d1e 0x47208fc5e50226 0x179408f86830762 0x47e0d58576823b) (w 0x1a4c08f847f0c55 0x476089867b023a 0x11fc08fc1ab0c55 0x49600187508247)))) (q (q (q (w 0x19ec2bb81ab0995 0x192a093c3f90226 0x924001812f84c2 0x19e033862a8267) (w 0x6ac31581cb0179 0x16dc31540bd8d12 0x131425781030356 0x16c1e980bd0dde)) (q (w 0x2f621a86470d12 0xd5412786030d25 0x4fc06c82f301da 0x60425f869b05ea) (w 0x19ec165806100a6 0x5ac21a843b0226 0xd3c1aa807e80c3 0x195203fc1130cf6))) (q (q (w 0x15dc24f8119061a 0xbd436b82dd0646 0x1b640c084bf098e 0x44c33d82cb0d12) (w 0x18403f816b086a 0x180c091869281b3 0x19ec17a849f049e 0x47a08cc07f0226)) (q (w 0x46425f817d0df6 0x3b40b584350d12 0x3642bb805b07a6 0x18432380f101de) (w 0x6ac03340ed8bf6 0x1304257817d0206 0xf4c0c784cd099e 0x191c344805b017a))))) (q (q (q (q (w 0x3b406c816b086a 0x52c21d811d00c2 0x1fc2bb816b0596 0x17942fd81270d1e) (w 0xa4c186813280c3 0xe3c399875b07ce 0x33c06b86830e72 0x49c347857700c2)) (q (w 0x19ec16a82e90bf6 0x69c0c585e50226 0x67430940618aee 0x30a033c62b00c2) (w 0x6842bb407f87ca 0x4b40308613017b 0x30e089867a80c3 0xef206cc4190961))) (q (q (w 0x222076c1310532 0x66406a40e181c2 0x1ce06085eb00e6 0x43203cc09700f1) (w 0x30607784d30966 0x35633780610cc5 0x15d2077c32b05b9 0x406a40f18356)) (q (w 0x32610f80c88207 0x292086c3fd0241 0x11dc2bc811987ca 0xb5417f80f701aa) (w 0x3c40d585670ade 0x3b4044411d840a 0x2d420083130632 0x58404e86410192)))) (q (q (q (w 0x5ac01f855307ca 0x15e416583910ab2 0x15642bc80510abe 0x15ac07b80d508ee) (w 0x47435582d505fe 0x3c401d81ab0ace 0x1a2028c1ab0d5e 0x1fc2b64069878a)) (q (w 0x5ac01f85530176 0x18418285690596 0x15a417f856b01ee 0x15b2044c579060a) (w 0x1a42a940b588ee 0x5ac05a80bb058a 0x6742af8089087e 0x1442b38221043a))) (q (q (w 0x6ac2b386a90356 0x144000857680a3 0xbfc2b540518356 0x6ac2b3805100d3) (w 0x1822028c0f10076 0x3d2044c2fb0002 0x3a426e81150252 0x14001864b0822)) (q (w 0x2d603d838f02b2 0xf541698111077d 0x2d61c780b504f2 0xa5c26e833d0f15) (w 0x26402b81f90a66 0x18ea04cc5ab012e 0x26405a80f1818a 0x1cc41bc81a90346))))))) (q (q (q (q (q (q (w 0x22403d8301071e 0x1e4406283668133 0x16ac05680310162 0x2b6044807b0132) (w 0x69401880c50091 0xc60448099015a 0x26618282ff00f5 0x182c18182fd00f5)) (q (w 0x1012018c0990062 0x39c1df402f805e 0x142c1ed8249073a 0x44407c826104f2) (w 0xe3c03283a7074a 0x1ee24185fe80cb 0x182c04cc30b0abd 0x4642408610815b))) (q (q (w 0x2b4018861308d2 0x2b401886130e12 0x6740d085608063 0xa2058c031015b) (w 0xaba014c1a1033a 0x67c0cd80290036 0x1a343b386928037 0x2c4242847f0036)) (q (w 0x3c200dc031071e 0x42058c19b033e 0x4ac06382790006 0xe3c39a875b0a16) (w 0x2d618086b88023 0x243a840c78036 0x30c2a885748013 0x684018801b033a)))) (q (q (q (w 0x42b540e78062 0xc406380e70342 0x10400980b0818f 0x66c1c783c90092) (w 0x1060ab86208027 0x674020830b06b5 0x4c061838f0ece 0x10622980b28027)) (q (w 0x6c0188013018d 0x182a009c031033e 0x6e30883030902 0x6e00d80890c25) (w 0x157a018c0010c25 0x1ea044c6090602 0x54030855f0356 0x184400d86070112))) (q (q (w 0x6c24180ac8037 0x2c617e80f680f7 0x1ec089801b0342 0x6842ba407b8606) (w 0x42203dc01b00f6 0x131428e832b01b2 0x6a059c4c70dae 0x12042bb40298052)) (q (w 0x15420c811a818f 0x1ec014804280ab 0xf94393401b8036 0x11e408940298ece) (w 0xc0c0d080ad0162 0xe040104043808a 0xf94210846f08e2 0x10c2bc40218ece))))) (q (q (q (q (w 0x6c02281a10042 0x11404c819d004a 0xbe2021c4770043 0xb6427b85e90a3a) (w 0x1d9c044838b0596 0xcac11c80430c2a 0x10ac010801b0c0e 0x157a009c0130c1a)) (q (w 0xf6424d8013060e 0x121401040138042 0x4c1fc80510bfe 0x4e04480310036) (w 0xc61d5810b051d 0x15200bc01704dd 0x10e11c83b101ae 0x15840108025002d))) (q (q (w 0x6c00981a1033a 0x2b200bc013017a 0x5c0098021090a 0x2bc03b80188027) (w 0x9ac052401785aa 0x6611a85270196 0xc2c00a80a300c1 0x6e0ca86710af2)) (q (w 0x2dc04680230105 0x7c316801d0526 0x7140e7875b073a 0x12740c0817f019e) (w 0xc2c33e80ef09f6 0x10c2c58685071e 0xb540578657008e 0x54030842d0596)))) (q (q (q (w 0x5ac00b85e70ce2 0x15e4009801b00e6 0x7e124837a803b 0x13ec03680c10945) (w 0x35c25880b3020a 0x860b5842d0762 0x14bc24f84410e59 0x10ec0c5822505ea)) (q (w 0x54030842d0596 0x8d400c80108047 0xd4401184f305b2 0x8ac216828504f6) (w 0x2440108685096e 0x89400e816b01a2 0x1cc0c580930cae 0xb2c00b85e70036))) (q (q (w 0x19c421d801500c2 0x7a008c0130d16 0x29400881350006 0x2440108685071e) (w 0x1a2c112865701a2 0x54030843b05aa 0x62c00b85e70596 0x4c00d807302d6)) (q (w 0xc343388093003a 0x41c04140118af2 0x110c0368494802f 0x148428c849d0182) (w 0xec40b5842d0212 0x4412d401981ae 0xc042bc40118af2 0x86c07140118022)))))) (q (q (q (q (q (w 0x192c13c815c8037 0x761c780e905a6 0x1992011c1a700e5 0x4600d8011013e) (w 0x35c04d87570171 0x3f424286c08037 0x11e23f8010808b 0x3ac02ac00101bd)) (q (w 0x6b42b480fd008a 0x114181856c808b 0x42022c1ad0ad2 0xc2c333406188ee) (w 0x6b42b540778ad6 0xdac3ca855480f7 0x42013c027069e 0x15d4013808388f2))) (q (q (w 0x1cc01281ad0ac2 0x1ec0228013034a 0x22013c1650352 0x9a004c3390682) (w 0x6b42b040278906 0x3da013c1a9004e 0xb5401380c3035a 0x12142bb4027808a)) (q (w 0x9c0d6856101ee 0x9e02282d50352 0x11601384850d71 0x1ee01382fd054d) (w 0x22601382fd045d 0xbdc1b680310ae5 0x441f2864101a6 0x15b403d85750112)))) (q (q (q (w 0x9c022857705fa 0x9e0d686bf035a 0x146c019809102a5 0x1b4082805f0e3e) (w 0x16c29084b3093a 0xf1c00d807100a6 0x5ac216818b044a 0x6e1d880d70472)) (q (w 0xe142b983e7005d 0x13404383390682 0x4408785550192 0x2ec00c838b0ece) (w 0x13c029874b07a6 0x5ac021805901a2 0x62c11281a300e6 0xe4421682d508ae))) (q (q (w 0x1564013855b0ae2 0x15ac16580130876 0x6c01d40318616 0x15c42ad80310aea) (w 0x2d4009830b0d62 0x13200dc0270072 0x2340dd81d907e6 0x154c05d8009010a)) (q (w 0xfc13c827b020e 0xc0b5805d0ea2 0x68c09a80730016 0x15bc165838f00ca) (w 0x62c18583090ad6 0x9c16a84570026 0x2d41fc8007800e 0x32004c01b0072))))) (q (q (q (q (w 0x4c0c5802f070a 0x5c00f400d871e 0x2c00181d900ba 0x134006813507d2) (w 0x154c05d810f0aaa 0x115c0c582cb007e 0xc2c1c7802705aa 0x98c03c8011011e)) (q (w 0x68c009807302d6 0x14404a800700ee 0x2d401c801b0012 0xc2c1818568800f) (w 0x1e00380098072 0x15b400482d50161 0x1e00380c30356 0x1d9c04140098b3e))) (q (q (w 0x15841c780090aea 0x382004c577000e 0xe0c1ff850501da 0x11bc161828f0682) (w 0x3c210857308e2 0x2e3b383e50a1e 0x2c2aa807d0aa5 0x7bc035834f06d6)) (q (w 0x15cc238846f0586 0xf94287800f0842 0x15ac008843b0ece 0x4c17e86b108f2) (w 0xc0c2b48561004a 0x15bc2bb80070ada 0x15842bb80630012 0xc0c0584009800e)))) (q (q (q (w 0x12a004c56d0012 0x2e009801103ee 0x1c52006c0010ccd 0x196c00a80c30052) (w 0x7bc18083070cce 0x24005830b0c42 0xa4c092400b800e 0x25c3ad839d025e)) (q (w 0x19cc067838f00f2 0x17840c5870f02fa 0x199c00a80c3085a 0x3e009816b0cb6) (w 0x4641c580190ce5 0xf4c24186790ece 0x3c25f869b02e2 0x8940b5805901a2))) (q (q (w 0x11a42f086750316 0x10b416580130876 0x196c33380150186 0x73c011400f8046) (w 0x196c00a80c3001e 0xc3435883070cce 0x188400580090602 0x1882005c027000e)) (q (w 0x2c008800708f2 0x30c180800c800f 0x241858009000e 0x132a004c481000f) (w 0xc1c30f861d002a 0x82005c0070602 0x89402180d10122 0xb2c21d816b0316)))))))) (q (q (q (q (q (q (w 0xc3430d400d8656 0x187c00a8067001a 0x18942ec80070602 0x1872006c013004e) (w 0x36006800f860e 0x32c086828b080d 0x188c1c787390796 0x9c0058179001a)) (q (w 0x3ca006c0f3000e 0xd3c3bc81ef0116 0x11dc008864100fe 0x3c00980150c56) (w 0x187c006800b000e 0x11dc003400b8602 0x2e0d5800a801b 0x242ba807900c1))) (q (q (w 0x98c00580010aee 0x15da007c00705d2 0x360058001001a 0xe2c1e284f10999) (w 0x1d9c1f284010b86 0x34008809d00fe 0xec42b08559000e 0x35c00085770856)) (q (w 0x156c007856f00e6 0x15d2006c0270016 0x15dc003800d0902 0x15840d1800b0002) (w 0x242ba400d8016 0x37a007c00b0013 0x11ec0084015801a 0x15842bb855900ae)))) (q (q (q (w 0x2c2ba800f000e 0xcc0ba80aa802f 0x138c2a7826d0536 0x35c02180a10e96) (w 0xecc0c5822502f2 0x82c19082390ab6 0x15dc00a8569002e 0x9c0038013001e)) (q (w 0x3e0058575001a 0x62c04b83f50039 0x1adc1ce40158026 0x60413680cf0202) (w 0x13dc24e84e509da 0xecc15b82db09f6 0x3340eb4019886a 0x1e2c03780f5014e))) (q (q (w 0xf5422d864b069a 0x59c39a80050006 0x153c3a58019046a 0x12b4039816b002a) (w 0x4c0c582fb0346 0x1564013855b06f2 0x342b582630ac2 0x1ce41f0838f0aea)) (q (w 0x1c005800f0ade 0x242bb40058642 0x1600b800b000a 0xe3c02487670db9) (w 0x1c0058005004e 0x1d403787128013 0x3e0f2808101fe 0x87410085d10801))))) (q (q (q (q (w 0x4401483e5013a 0x1d2c007857708ee 0x242b78043009e 0x68c03985590ab6) (w 0x158417d8569004e 0x2c006856b000a 0xdb41a54009800e 0xf9404e8641051e)) (q (w 0x15dc03082fb06f2 0x342b580070ab2 0x240058561000a 0x5a41608404801f) (w 0x153c01b83e70a96 0x8e4050874b09c6 0x15bc1d880d70086 0x24190800f018a))) (q (q (w 0x68c03982fb0ad2 0x98c006856b000a 0x1584013855b000e 0x403440058016) (w 0x31c00580050ace 0x2c2b0800500a2 0x12140034005800e 0x4d43954009800a)) (q (w 0x42005c0130316 0x4c0f781f700fe 0xd2006c005000e 0x69c0ac816707aa) (w 0x2c06a80030892 0x9c1c7830d060e 0x433440038012 0x2418080030d06)))) (q (q (q (w 0x5cc02085728003 0x14d43bd8117052e 0x11241f981af01ca 0x15dc1c78739012e) (w 0x4c0c580010ade 0x86c0128007004e 0x140238009000a 0x10c32c4001800e)) (q (w 0x121c00240038c9e 0x11fc003400b800e 0xc1c081400f800a 0x2fa00ac0090602) (w 0x17c359818f0642 0x37406d81c5038e 0x147c269849d0dae 0x1d9c1c581090a42))) (q (q (w 0x140c58225001a 0x35c009816b0762 0x14c02d866d0002 0x4400280070006) (w 0x35407d866b001e 0x12b40138009060e 0xc0400a864f0002 0x34c02340038046)) (q (w 0x15dc00380f7000a 0xb2006c0090006 0xe4c190838b0efe 0x86c0128697092e) (w 0x9c2ad83b1000a 0x15a411c8431000e 0x15d403985670002 0x2400185770016)))))) (q (q (q (w 0x19041b68572802b 0x340078011052e 0x242bb80f7000e 0xac3c2400d8006) (w 0x11fc22f82b10022 0x58c1968401080a 0x14d42a9803d07d2 0xdc2a5800d03d2)) (q (w 0x9400a84e30a22 0x156c1d880050436 0x15a411c8007004e 0x15d403985670002) (w 0x2400185770016 0x118414682c88003 0x100412e842102c6 0xfa4054873107fe))) (q (q (w 0x1b14023400d86f2 0x41e2800d0a6a 0x94039800b0aea 0x1c07b80050436) (w 0x600480030aee 0x62c0008179035d 0xc00980050436 0x242bb8055004e)) (q (w 0xe18280018006 0x400482ff01a9 0xbfc07b40058006 0x40018005061a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h64 h115 h116 h122 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1511454 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1583,(R (R Z2907 u116 116) u128 128),Z4051⟩,⟨Z714,(R u101 Z1896 101),(R u64 Z3278 64),Z4144⟩,⟨Z1001,(R u124 (R u108 Z2259 108) 124),Z3719,Z1001⟩,⟨(R Z1312 u28 28),(R u108 Z2466 108),Z3946,(R Z1312 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1649 92),(R u121 Z2939 121),Z4070⟩,⟨Z786,(R u101 Z1986 101),Z3351,Z786⟩,⟨(R u85 Z1103 85),Z2329,Z3783,(R u85 Z1103 85)⟩,⟨(R u124 (R u92 Z1430 92) 124),(R (R Z2593 u116 116) u122 122),Z3981,(R u124 (R u92 Z1430 92) 124)⟩⟩,⟨⟨(R Z349 u69 69),Z1735,(R u57 Z3111 57),Z4088⟩,⟨(R u21 (R u1 Z842 1) 21),Z2047,Z3564,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1166 85),Z2370,Z3876,(R u85 Z1166 85)⟩,⟨(R u85 Z1490 85),(R u101 (R u85 Z2745 85) 101),Z4000,(R u85 Z1490 85)⟩⟩,⟨⟨Z528,Z1813,(R (R Z3205 u122 122) u128 128),Z4120⟩,⟨Z922,(R Z2143 u44 44),Z3652,Z922⟩,⟨Z1217,Z2401,(R Z3925 u12 12),Z1217⟩,⟨Z1540,Z2806,Z4025,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1589,(R u57 Z2917 57),Z4055⟩,⟨Z721,(R u37 Z1910 37),Z3317,Z4158⟩,⟨(R u92 Z1017 92),(R u124 (R u108 Z2266 108) 124),Z3742,(R u92 Z1017 92)⟩,⟨(R Z1339 u122 122),(R Z2485 u128 128),Z3957,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1677 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4075⟩,⟨Z806,(R u101 Z1997 101),Z3488,Z806⟩,⟨(R u85 Z1108 85),Z2340,Z3825,(R u85 Z1108 85)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3985,(R u124 (R u92 Z1438 92) 124)⟩⟩,⟨⟨Z429,Z1760,(R u121 Z3132 121),Z4101⟩,⟨(R u85 (R u65 Z868 65) 85),Z2059,Z3570,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),Z2375,Z3886,(R u85 Z1170 85)⟩,⟨Z1507,Z2790,Z4009,Z1507⟩⟩,⟨⟨Z555,(R Z1842 u44 44),Z3211,Z4125⟩,⟨Z930,Z2170,Z3661,Z930⟩,⟨Z1228,Z2417,(R Z3929 u12 12),Z1228⟩,⟨Z1545,(R u115 Z2839 115),Z4034,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1596,(R u57 Z2922 57),Z4061⟩,⟨Z747,(R u101 Z1936 101),Z3322,Z4164⟩,⟨(R u85 Z1060 85),Z2276,Z3759,(R u85 Z1060 85)⟩,⟨(R Z1364 u28 28),Z2541,Z3966,(R Z1364 u28 28)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),(R u57 Z2954 57),Z4080⟩,⟨Z811,Z2011,Z3514,Z811⟩,⟨(R u85 Z1112 85),Z2347,Z3835,(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),Z2663,Z3992,(R u21 Z1449 21)⟩⟩,⟨⟨Z466,Z1770,(R u121 Z3144 121),Z4105⟩,⟨Z894,(R u121 Z2102 121),Z3578,Z894⟩,⟨Z1188,Z2383,Z3917,Z1188⟩,⟨Z1517,Z2794,Z4015,Z1517⟩⟩,⟨⟨Z619,(R u108 Z1855 108),(R (R Z3259 u123 123) u128 128),Z4132⟩,⟨Z944,(R Z2193 u44 44),Z3670,Z944⟩,⟨(R u57 Z1251 57),Z2425,(R Z3934 u12 12),(R u57 Z1251 57)⟩,⟨Z1554,(R u115 Z2849 115),Z4039,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1601,(R u57 Z2926 57),Z4066⟩,⟨Z773,(R u101 Z1941 101),Z3331,Z773⟩,⟨(R u21 Z1078 21),(R u101 Z2317 101),Z3775,(R u21 Z1078 21)⟩,⟨(R Z1393 u123 123),Z2567,Z3972,(R Z1393 u123 123)⟩⟩,⟨⟨(R Z162 u12 12),Z1726,(R u57 Z3012 57),Z4084⟩,⟨Z816,Z2029,Z3522,Z816⟩,⟨(R u21 Z1145 21),Z2359,Z3866,(R u21 Z1145 21)⟩,⟨(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z3996,(R u85 Z1475 85)⟩⟩,⟨⟨Z478,(R u115 Z1797 115),Z3183,Z4114⟩,⟨Z899,(R Z2138 u44 44),Z3620,Z899⟩,⟨Z1195,Z2394,(R Z3921 u12 12),Z1195⟩,⟨Z1529,Z2799,Z4019,Z1529⟩⟩,⟨⟨Z648,(R u101 Z1889 101),(R u64 Z3268 64),Z4137⟩,⟨(R u115 Z981 115),(R u108 Z2205 108),Z3713,(R u115 Z981 115)⟩,⟨Z1288,Z2435,(R Z3939 u12 12),Z1288⟩,⟨Z1566,Z2859,Z4046,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1586,(R Z2909 u128 128),Z4052⟩,⟨Z718,(R u101 (R Z1904 u69 69) 101),(R u64 Z3279 64),Z4146⟩,⟨(R Z1011 u28 28),(R u124 (R u108 Z2261 108) 124),Z3721,(R Z1011 u28 28)⟩,⟨(R Z1314 u28 28),(R u108 Z2468 108),Z3948,(R Z1314 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1656 u128 128),(R u121 Z2941 121),Z4071⟩,⟨Z792,(R u101 Z1987 101),Z3410,Z792⟩,⟨(R u85 Z1104 85),Z2330,Z3800,(R u85 Z1104 85)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u115 Z2639 115),Z3982,(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨Z400,Z1750,(R u57 Z3112 57),Z4095⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,Z3566,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1167 85),Z2371,Z3880,(R u85 Z1167 85)⟩,⟨(R u85 Z1493 85),(R u101 (R u85 Z2746 85) 101),Z4001,(R u85 Z1493 85)⟩⟩,⟨⟨Z530,Z1818,(R (R Z3206 u122 122) u128 128),Z4122⟩,⟨Z925,(R u108 Z2154 108),Z3653,Z925⟩,⟨Z1218,Z2406,(R Z3926 u12 12),Z1218⟩,⟨Z1541,(R Z2829 u51 51),Z4030,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1591,(R u57 Z2918 57),Z4056⟩,⟨Z722,(R u101 Z1932 101),Z3318,Z4160⟩,⟨(R u92 Z1020 92),(R u124 (R u108 Z2268 108) 124),Z3746,(R u92 Z1020 92)⟩,⟨Z1341,Z2488,Z3960,Z1341⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2951 57),Z4077⟩,⟨Z807,(R u101 Z1998 101),Z3491,Z807⟩,⟨(R u85 Z1109 85),Z2341,Z3829,(R u85 Z1109 85)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3986,(R u124 (R u92 Z1439 92) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z1761,(R u121 Z3137 121),Z4102⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2067 57),Z3572,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1171 85),Z2376,(R Z3895 u12 12),(R u85 Z1171 85)⟩,⟨Z1511,Z2791,Z4010,Z1511⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z1843 u44 44),Z3227,Z4127⟩,⟨Z932,Z2188,Z3663,Z932⟩,⟨(R u57 Z1239 57),Z2418,(R Z3930 u12 12),(R u57 Z1239 57)⟩,⟨Z1546,Z2840,Z4035,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1597,(R u57 Z2923 57),Z4063⟩,⟨Z749,(R u101 Z1937 101),Z3325,Z4167⟩,⟨(R u85 Z1064 85),(R u101 Z2304 101),Z3762,(R u85 Z1064 85)⟩,⟨(R Z1365 u28 28),Z2562,Z3968,(R Z1365 u28 28)⟩⟩,⟨⟨Z151,(R u101 (R u65 Z1704 65) 101),(R u57 Z2955 57),Z4081⟩,⟨Z812,Z2016,Z3515,Z812⟩,⟨Z1129,Z2348,Z3840,Z1129⟩,⟨(R u21 Z1452 21),Z2666,Z3993,(R u21 Z1452 21)⟩⟩,⟨⟨Z469,Z1774,(R u121 Z3150 121),Z4110⟩,⟨Z896,Z2112,Z3579,Z896⟩,⟨Z1189,Z2387,(R Z3918 u12 12),Z1189⟩,⟨Z1518,Z2795,Z4016,Z1518⟩⟩,⟨⟨Z621,(R Z1867 u116 116),(R (R Z3260 u123 123) u128 128),Z4133⟩,⟨(R Z959 u51 51),(R Z2194 u44 44),Z3707,(R Z959 u51 51)⟩,⟨(R u121 Z1268 121),Z2428,(R Z3935 u12 12),(R u121 Z1268 121)⟩,⟨Z1558,(R u115 Z2850 115),Z4040,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1606,(R u57 Z2927 57),Z4067⟩,⟨Z775,Z1958,Z3337,Z775⟩,⟨(R u21 Z1081 21),(R u101 Z2320 101),Z3776,(R u21 Z1081 21)⟩,⟨(R u124 (R u92 Z1424 92) 124),(R (R Z2588 u116 116) u122 122),Z3973,(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨(R Z163 u12 12),Z1727,(R u57 Z3015 57),Z4085⟩,⟨Z819,Z2030,Z3524,Z819⟩,⟨(R u85 Z1156 85),Z2361,Z3868,(R u85 Z1156 85)⟩,⟨(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3997,(R u85 Z1481 85)⟩⟩,⟨⟨Z479,(R u115 Z1799 115),Z3192,Z4115⟩,⟨Z901,(R Z2139 u44 44),Z3632,Z901⟩,⟨Z1199,Z2395,(R Z3922 u12 12),Z1199⟩,⟨Z1530,Z2802,Z4020,Z1530⟩⟩,⟨⟨(R Z670 u69 69),(R u101 Z1891 101),(R u64 Z3272 64),Z4139⟩,⟨Z983,(R u124 (R u108 Z2252 108) 124),Z3715,Z983⟩,⟨(R Z1309 u28 28),Z2437,Z3940,(R Z1309 u28 28)⟩,⟨Z1571,Z2882,Z4048,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1587,(R (R Z2910 u116 116) u128 128),Z4053⟩,⟨Z719,Z1905,(R u64 Z3280 64),Z4147⟩,⟨(R Z1013 u28 28),(R u124 (R u108 Z2263 108) 124),Z3722,(R Z1013 u28 28)⟩,⟨(R u92 Z1325 92),(R u108 Z2472 108),Z3952,(R u92 Z1325 92)⟩⟩,⟨⟨(R u1 Z101 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2942 121),Z4073⟩,⟨Z793,(R u101 Z1995 101),Z3463,Z793⟩,⟨(R u85 Z1106 85),Z2335,Z3820,(R u85 Z1106 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3983,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z403,Z1755,(R u57 Z3117 57),Z4096⟩,⟨(R u21 (R u1 Z849 1) 21),Z2054,Z3568,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1168 85),Z2372,Z3881,(R u85 Z1168 85)⟩,⟨Z1500,Z2753,Z4002,Z1500⟩⟩,⟨⟨Z531,Z1819,(R (R Z3207 u122 122) u128 128),Z4123⟩,⟨Z927,(R u108 Z2156 108),Z3656,Z927⟩,⟨Z1221,Z2411,(R Z3927 u12 12),Z1221⟩,⟨Z1542,(R u115 Z2837 115),Z4032,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1592,(R u57 Z2919 57),Z4057⟩,⟨Z723,(R u101 Z1933 101),Z3319,Z4161⟩,⟨(R u21 Z1050 21),(R u124 (R u108 Z2269 108) 124),Z3752,(R u21 Z1050 21)⟩,⟨(R Z1362 u28 28),(R Z2511 u51 51),Z3962,(R Z1362 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z2952 57),Z4078⟩,⟨Z809,(R u101 Z1999 101),Z3505,Z809⟩,⟨(R u85 Z1110 85),Z2342,Z3830,(R u85 Z1110 85)⟩,⟨(R u124 (R u92 Z1440 92) 124),Z2659,Z3987,(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨(R u65 Z450 65),Z1763,(R u121 Z3138 121),Z4103⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2080 57),Z3574,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,Z2377,Z3896,Z1182⟩,⟨Z1512,Z2792,Z4013,Z1512⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R Z1844 u44 44),Z3237,Z4129⟩,⟨Z936,(R Z2191 u44 44),Z3665,Z936⟩,⟨(R u57 Z1242 57),Z2420,(R Z3931 u12 12),(R u57 Z1242 57)⟩,⟨Z1547,Z2841,Z4036,Z1547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1599,(R u57 Z2924 57),Z4064⟩,⟨Z771,(R u101 Z1938 101),Z3327,Z771⟩,⟨(R u85 Z1066 85),(R u101 Z2307 101),Z3763,(R u85 Z1066 85)⟩,⟨(R Z1366 u28 28),Z2563,Z3969,(R Z1366 u28 28)⟩⟩,⟨⟨Z157,Z1712,(R u57 Z2956 57),Z4082⟩,⟨Z813,Z2024,Z3519,Z813⟩,⟨(R u21 Z1130 21),Z2353,Z3854,(R u21 Z1130 21)⟩,⟨(R u21 Z1455 21),(R (R Z2668 u51 51) u60 60),Z3994,(R u21 Z1455 21)⟩⟩,⟨⟨Z476,(R Z1788 u51 51),Z3155,Z4112⟩,⟨Z897,Z2117,Z3598,Z897⟩,⟨Z1193,Z2388,(R Z3919 u12 12),Z1193⟩,⟨Z1519,Z2796,Z4017,Z1519⟩⟩,⟨⟨Z645,(R u37 Z1873 37),(R (R Z3262 u123 123) u128 128),Z4135⟩,⟨(R u115 Z969 115),(R Z2195 u44 44),Z3708,(R u115 Z969 115)⟩,⟨(R u121 Z1274 121),Z2429,(R Z3936 u12 12),(R u121 Z1274 121)⟩,⟨Z1559,(R u115 Z2851 115),Z4041,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1638 92),(R u57 Z2928 57),Z4068⟩,⟨Z780,(R u37 Z1971 37),Z3339,Z780⟩,⟨(R u21 Z1083 21),(R u101 Z2322 101),Z3780,(R u21 Z1083 21)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R (R Z2589 u116 116) u122 122),Z3977,(R u124 (R u92 Z1427 92) 124)⟩⟩,⟨⟨(R Z296 u69 69),Z1729,Z3105,Z4086⟩,⟨Z822,Z2043,Z3525,Z822⟩,⟨(R u85 Z1157 85),Z2365,Z3874,(R u85 Z1157 85)⟩,⟨(R u85 Z1484 85),(R u101 (R u85 Z2736 85) 101),Z3998,(R u85 Z1484 85)⟩⟩,⟨⟨Z509,(R u115 Z1808 115),Z3193,Z4116⟩,⟨Z903,(R Z2140 u44 44),Z3637,Z903⟩,⟨Z1200,Z2399,(R Z3923 u12 12),Z1200⟩,⟨Z1533,Z2803,Z4023,Z1533⟩⟩,⟨⟨Z678,(R u101 Z1892 101),(R u64 Z3273 64),Z4140⟩,⟨Z989,(R u124 (R u108 Z2255 108) 124),Z3716,Z989⟩,⟨(R Z1310 u28 28),(R Z2457 u44 44),Z3942,(R Z1310 u28 28)⟩,⟨Z1572,Z2889,Z4049,Z1572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1588,(R (R Z2911 u116 116) u128 128),Z4054⟩,⟨Z720,(R u37 Z1908 37),(R u64 Z3284 64),Z4155⟩,⟨(R Z1014 u28 28),(R u124 (R u108 Z2265 108) 124),Z3724,(R Z1014 u28 28)⟩,⟨(R u92 Z1326 92),(R u108 Z2474 108),Z3953,(R u92 Z1326 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121),Z4074⟩,⟨Z804,(R u101 Z1996 101),Z3465,Z804⟩,⟨(R u85 Z1107 85),Z2336,Z3823,(R u85 Z1107 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3984,(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z404,Z1758,(R u57 Z3118 57),Z4099⟩,⟨(R u85 (R u65 Z862 65) 85),Z2057,Z3569,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1169 85),Z2374,Z3882,(R u85 Z1169 85)⟩,⟨Z1501,Z2764,Z4008,Z1501⟩⟩,⟨⟨Z532,(R Z1839 u44 44),(R (R Z3210 u122 122) u128 128),Z4124⟩,⟨Z929,(R Z2168 u122 122),Z3658,Z929⟩,⟨Z1223,Z2412,(R Z3928 u12 12),Z1223⟩,⟨Z1544,(R u115 Z2838 115),Z4033,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1595,(R u57 Z2921 57),Z4059⟩,⟨Z724,(R u101 Z1934 101),Z3321,Z4163⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2271 108),Z3756,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1363 u28 28),(R u121 (R u115 Z2516 115) 121),Z3963,(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z2953 57),Z4079⟩,⟨Z810,(R u101 Z2000 101),Z3512,Z810⟩,⟨(R u85 Z1111 85),Z2346,Z3833,(R u85 Z1111 85)⟩,⟨(R u92 Z1441 92),Z2660,Z3988,(R u92 Z1441 92)⟩⟩,⟨⟨Z459,Z1765,(R u121 Z3143 121),Z4104⟩,⟨Z883,(R u121 Z2096 121),Z3577,Z883⟩,⟨Z1187,Z2382,Z3897,Z1187⟩,⟨Z1513,Z2793,Z4014,Z1513⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R u108 Z1849 108),(R (R Z3258 u123 123) u128 128),Z4131⟩,⟨Z941,(R Z2192 u44 44),Z3666,Z941⟩,⟨(R u57 Z1248 57),Z2424,(R Z3932 u12 12),(R u57 Z1248 57)⟩,⟨Z1553,Z2842,Z4038,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1600,(R u57 Z2925 57),Z4065⟩,⟨Z772,(R u101 Z1939 101),Z3328,Z772⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2311 101),Z3774,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1372 92),Z2565,Z3970,(R u92 Z1372 92)⟩⟩,⟨⟨Z160,Z1723,(R u57 Z3011 57),Z4083⟩,⟨Z815,Z2028,Z3521,Z815⟩,⟨(R u21 Z1131 21),Z2358,Z3861,(R u21 Z1131 21)⟩,⟨(R u21 Z1456 21),(R u37 (R u21 Z2710 21) 37),Z3995,(R u21 Z1456 21)⟩⟩,⟨⟨Z477,(R Z1791 u51 51),Z3158,Z4113⟩,⟨Z898,Z2135,Z3602,Z898⟩,⟨Z1194,Z2389,(R Z3920 u12 12),Z1194⟩,⟨Z1524,Z2797,Z4018,Z1524⟩⟩,⟨⟨Z647,(R u37 (R Z1888 u5 5) 37),(R u64 Z3267 64),Z4136⟩,⟨(R u115 Z980 115),(R u108 Z2201 108),Z3712,(R u115 Z980 115)⟩,⟨Z1282,Z2430,(R Z3938 u12 12),Z1282⟩,⟨Z1560,Z2856,Z4042,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u92 Z1643 92),(R u57 Z2929 57),Z4069⟩,⟨Z781,(R u101 Z1985 101),Z3341,Z781⟩,⟨(R u21 Z1085 21),Z2325,Z3782,(R u21 Z1085 21)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R (R Z2591 u116 116) u122 122),Z3979,(R u124 (R u92 Z1429 92) 124)⟩⟩,⟨⟨Z334,Z1732,(R u57 Z3106 57),Z4087⟩,⟨(R u21 (R u1 Z836 1) 21),Z2045,Z3563,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1159 85),Z2369,Z3875,(R u85 Z1159 85)⟩,⟨(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),Z3999,(R u85 Z1487 85)⟩⟩,⟨⟨Z512,(R u115 Z1810 115),Z3204,Z4119⟩,⟨Z906,(R Z2141 u44 44),Z3651,Z906⟩,⟨Z1215,Z2400,(R Z3924 u12 12),Z1215⟩,⟨Z1536,Z2804,Z4024,Z1536⟩⟩,⟨⟨Z709,(R u101 Z1895 101),(R u64 Z3274 64),Z4143⟩,⟨Z992,(R u124 (R u108 Z2257 108) 124),Z3718,Z992⟩,⟨(R Z1311 u28 28),(R u108 Z2462 108),Z3943,(R Z1311 u28 28)⟩,⟨Z1582,(R (R Z2906 u116 116) u128 128),Z4050,Z1582⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
