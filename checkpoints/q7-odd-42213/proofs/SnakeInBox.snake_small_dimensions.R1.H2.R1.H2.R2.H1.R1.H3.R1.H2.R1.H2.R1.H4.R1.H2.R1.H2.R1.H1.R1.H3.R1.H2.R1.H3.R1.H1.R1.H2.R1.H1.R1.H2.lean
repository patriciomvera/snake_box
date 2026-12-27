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
private def s1562890 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131953610063926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 132505178579089) (lf 140204578824383)) (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 11437512784544503578646) (lf 68725718605909) (lf 3473717)) (node (lf 120409073885339) (lf 140200686117047) (lf 55531981545509) (lf 3506547)) (node (lf 55528894308389) (lf 12101424440460528091144) (lf 111225344864161882050265136) (lf 11274616867))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 14430134419) (lf 3260675)) (node (lf 14161240211) (lf 4228358203) (lf 139103053717709) (lf 3227975)) (node (lf 8117414157133615890572) (lf 12953559201) (lf 15168225446) (lf 85771570872336)) (node (lf 30239724216359) (lf 1794243) (lf 1007667) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 117661166649416) (lf 13355835527) (lf 13355835527)) (lf 132504104607913) (lf 12618104422856248672326) (lf 3490073)) (node (lf 117110136348821) (lf 33538661785629) (lf 69825364418591) (lf 3473749)) (node (lf 53328528793629) (lf 55530236715013) (lf 68727060930661) (lf 10940022812)) (node (lf 57727112224777) (lf 15906480269) (lf 7852564533) (lf 13087604776))) (node (node (node (lf 900812293645844612) (lf 123159664394326) (lf 900812293645844612) (lf 900812293645844612)) (lf 33538661834789) (lf 123159665344712) (lf 3309863)) (node (lf 963870385950048390) (lf 139100905971869) (lf 1843297) (lf 3195235)) (node (lf 123708011454621) (lf 47833655336967) (lf 9298240007368015970476) (lf 10603487262)) (node (lf 1532079) (lf 8781650092566125265038) (lf 8389501021) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 1597632) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 132506252353681) (lf 140204511576254)) (node (node (lf 7674566190327676371080) (lf 16912449643) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388647) (lf 68725987057693) (lf 3408183)) (node (lf 1286173) (lf 105015911309471) (lf 107598678058756990325784612) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 13490512069) (lf 132507124990128) (lf 12214255651))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 12544200348022960848916) (lf 3416479)) (node (lf 46732801122323) (lf 12819341499) (lf 8265136760400524181660) (lf 3408201)) (node (lf 52231030431767) (lf 581699) (lf 62129454227497) (lf 98965710602256)) (node (lf 11745435815) (lf 6241755205) (lf 111830139851395718072385586) (lf 1925155))) (node (node (node (lf 1122313) (lf 15772221512) (lf 1122313) (lf 1122313)) (lf 8855234388183685070992) (lf 12618104422856248573974) (lf 3293467)) (node (lf 1237015) (lf 11658900734477227884572) (lf 140202833862863) (lf 3408215)) (node (lf 2214830097) (lf 125907840344261) (lf 132507057823949) (lf 12886179868)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 7986667575) (lf 123156577386536))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 11363716799950764785684) (lf 6376087579) (lf 3506473)) (node (lf 153933775552532) (lf 9298023808194401697948) (lf 12986944728738600452128) (lf 3391845)) (node (lf 303139) (lf 14430052551) (lf 17114734831) (lf 100066161770526)) (node (lf 4094042157) (lf 62127843418185) (lf 139105067049149) (lf 131953475846196)))) (node (node (node (node (lf 1335443) (lf 15033958496) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 5839167571) (lf 8523751521)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499317) (lf 123709890977949) (lf 3522871)) (node (lf 103914654638229) (lf 140200551833775) (lf 129757741858980) (lf 3441021)) (node (lf 125905692565637) (lf 936859236700815496) (lf 974965) (lf 1597475))) (node (node (node (lf 2617319431) (lf 15302418532) (lf 2617319431) (lf 2617319431)) (lf 11216124826914795126800) (lf 14832804051) (lf 3383707)) (node (lf 3556941829) (lf 12819325107) (lf 69825498701915) (lf 3539273)) (node (lf 7010483411371519295630) (lf 1630403) (lf 909419) (lf 116557896908816)) (node (lf 11745419399) (lf 14832771277) (lf 1859795) (lf 16912449571))) (node (node (node (lf 2751537157) (lf 117661971955796) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 14430036119) (lf 3440927)) (node (lf 5838725143) (lf 139100906021045) (lf 122610245099679) (lf 3211615)) (node (lf 10625756950164884652048) (lf 125908377182341) (lf 132507057627309) (lf 116558702215196)) (node (lf 11342766217) (lf 14966989007) (lf 16980599003) (lf 138549740404776))) (node (node (node (lf 1171471) (lf 15033262176) (lf 1171471) (lf 1171471)) (lf 12148170917) (lf 14967070931) (lf 3244331)) (node (lf 1269787) (lf 69823216705591) (lf 15101305041) (lf 3211631)) (node (lf 1351843) (lf 14430036103) (lf 140203907735727) (lf 109961766567966)) (node (lf 11879686309) (lf 62127843385361) (lf 139104999932092) (lf 12214362166)))) (node (node (node (node (lf 4630585349) (lf 16107700336) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 5839151123) (lf 3187075)) (node (lf 10403094675) (lf 1482921) (lf 139103322218709) (lf 3547567)) (node (lf 8117288054694580748428) (lf 12953575613) (lf 15235342503) (lf 3383707)) (node (lf 8412490009117514285188) (lf 1794253) (lf 974931) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 132503030849681) (lf 990909030104334484) (lf 3375385)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 69825498701903) (lf 3342667)) (node (lf 8191210140627843072142) (lf 46734412161093) (lf 1958123) (lf 138548129792016)) (node (lf 26940786663461) (lf 15906480325) (lf 8389566565) (lf 98967321215016))) (node (node (node (lf 40134926016521) (lf 15772319828) (lf 40134926016521) (lf 40134926016521)) (lf 12550856883) (lf 1761481) (lf 3178789)) (node (lf 47832446984211) (lf 139101174472877) (lf 140202699579551) (lf 3440993)) (node (lf 106113677910161) (lf 8412670170696942895236) (lf 139104127393965) (lf 10469859356)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 16846119099) (lf 12080144436))) (node (node (node (lf 96217938911367) (lf 139653010145376) (lf 96217938911367) (lf 96217938911367)) (lf 1499191) (lf 9224371956933029675162) (lf 3178801)) (node (lf 10404369013426501148690) (lf 11732696719070832476190) (lf 1859683) (lf 3482023)) (node (lf 1351717) (lf 40136939708425) (lf 16040714415) (lf 125354929586206)) (node (lf 12684992677) (lf 123709085573265) (lf 8523604031) (lf 117659958689846))))) (node (node (node (node (node (lf 1106053) (lf 138550679928886) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 132506252353737) (lf 140203773386943)) (node (node (lf 44531361898505) (lf 139653278580836) (lf 44531361898505) (lf 44531361898505)) (lf 11437512780695877238806) (lf 53332555767885) (lf 3506485)) (node (lf 120409073901723) (lf 106115691307167) (lf 57731139018789) (lf 3539315)) (node (lf 55528088969221) (lf 12101532526851584983048) (lf 132507192107217) (lf 11275624488))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 3293443)) (node (lf 1220629) (lf 4094124083) (lf 121510330736797) (lf 3293511)) (node (lf 1302559) (lf 12953460897) (lf 15973531814) (lf 86871082516496)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 811091) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 123158724870216) (lf 11208417415) (lf 11208417415)) (lf 132503030800529) (lf 12617996332616565440534) (lf 3522841)) (node (lf 954862087519248530) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3490133)) (node (lf 2214846481) (lf 55531042086981) (lf 62129722662989) (lf 92369446043676)) (node (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 7852433461) (lf 109962437656616))) (node (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661720085) (lf 1794139) (lf 3375401)) (node (lf 2214780949) (lf 139100905906333) (lf 53332690051105) (lf 3228003)) (node (lf 123708011454609) (lf 12027628456416746422278) (lf 9298226494919463764140) (lf 10940039198)) (node (lf 1925295) (lf 1712209) (lf 8389500989) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 13423345736) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 8855446076609906966728) (lf 140203706269886)) (node (node (lf 7674638247921714299016) (lf 16913358972) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819292327) (lf 68725718556749) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 140200551866551) (lf 107598678076773038304034852) (lf 3219847)) (node (lf 125905692598437) (lf 14027399367) (lf 1085498367919390896) (lf 12215148598))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055115281) (lf 12544308438262509879316) (lf 3482023)) (node (lf 1946329093) (lf 12685107379) (lf 9298154428528259072156) (lf 3424585)) (node (lf 86441664369572614550798358) (lf 680003) (lf 57731139051561) (lf 100065222246416)) (node (lf 12282306727) (lf 5167947789) (lf 2056419) (lf 1925283))) (node (node (node (lf 2751537159) (lf 131954818023496) (lf 2751537159) (lf 2751537159)) (lf 1466419) (lf 103367511432038389123694614) (lf 3490077)) (node (lf 3691175955) (lf 106115557187741) (lf 123710025097375) (lf 3473751)) (node (lf 6509830173) (lf 125908377215173) (lf 132507057823917) (lf 10469531676)) (node (lf 10920940892388331913224) (lf 6375989319) (lf 2056315) (lf 125355600674856))) (node (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 11363716796102272647188) (lf 8255135771) (lf 3522857)) (node (lf 153933104447496) (lf 9298023808193998979228) (lf 15101321437) (lf 3457381)) (node (lf 319523) (lf 13490512007) (lf 16175194319) (lf 12886196254)) (node (lf 4094009381) (lf 44535388905489) (lf 139104127525053) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 15302393956) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 6107603027) (lf 8389533793)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 1581239) (lf 139103053766869) (lf 3178813)) (node (lf 103914386137229) (lf 140200551833759) (lf 125909249589412) (lf 3506557)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 1007733) (lf 1597603))) (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 14295916741) (lf 3178765)) (node (lf 5704425477) (lf 16845889723) (lf 53332690001999) (lf 3195211)) (node (lf 8191075032088930599054) (lf 1728707) (lf 876643) (lf 117657408552976)) (node (lf 12282290311) (lf 15906513101) (lf 1859763) (lf 16912769148))) (node (node (node (lf 4899020805) (lf 123159530176596) (lf 4899020805) (lf 4899020805)) (lf 3959873587) (lf 999917328870719638) (lf 3490079)) (node (lf 3691175943) (lf 139100906021021) (lf 140202699612319) (lf 3318163)) (node (lf 88521357631633) (lf 8412670172896167502018) (lf 139104127590605) (lf 117658213859356)) (node (lf 11879653541) (lf 16040730831) (lf 16980598971) (lf 139649252048936))) (node (node (node (lf 87420906365063) (lf 15772418144) (lf 87420906365063) (lf 87420906365063)) (lf 12685058213) (lf 14967070875) (lf 3260715)) (node (lf 17044376608787) (lf 34638307647519) (lf 15101304993) (lf 3285391)) (node (lf 1368227) (lf 7896134315035445444742) (lf 132507191861423) (lf 116558836432926)) (node (lf 12685025453) (lf 62128917192721) (lf 1139548160517701820) (lf 13087719478)))) (node (node (node (node (lf 11074084997) (lf 16913006716) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 14430150867) (lf 3195139)) (node (lf 14161191059) (lf 1581225) (lf 139103322218701) (lf 3178821)) (node (lf 8117414157133615939732) (lf 12953575601) (lf 16040648871) (lf 3506559)) (node (lf 8412526037914533249156) (lf 1695939) (lf 974899) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 1761367) (lf 3408153)) (node (lf 46732801122309) (lf 1548349) (lf 69825498701855) (lf 3375445)) (node (lf 8191210140077751713934) (lf 55530505183301) (lf 1925347) (lf 139647641436176)) (node (lf 22542605918217) (lf 13758931085) (lf 8389566549) (lf 100066832859176))) (node (node (node (lf 4899282953) (lf 131955623329876) (lf 4899282953) (lf 4899282953)) (lf 12550824083) (lf 1843413) (lf 3227941)) (node (lf 47832447049751) (lf 139101174472861) (lf 140202699514015) (lf 3490145)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 9298240007368016167116) (lf 131951865233436)) (node (lf 1433773) (lf 16040845519) (lf 9372081034554964132026) (lf 13087703092))) (node (node (node (lf 113811198828687) (lf 15301697636) (lf 113811198828687) (lf 113811198828687)) (lf 34638307581975) (lf 1810525) (lf 3375413)) (node (lf 87421711769747) (lf 106115691405471) (lf 13060772240729089523746) (lf 3539313)) (node (lf 29140078370853) (lf 57729259986953) (lf 140203773255855) (lf 131951999451166)) (node (lf 11611185293) (lf 132505178595473) (lf 69827243532351) (lf 123157516910646))))) (node (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 123709085524113) (lf 140204511707358)) (node (node (lf 88520417992845) (lf 16107044971) (lf 88520417992845) (lf 88520417992845)) (lf 11437512784544503480342) (lf 68725987057749) (lf 3522869)) (node (lf 981886983818403986) (lf 140200686117039) (lf 107598678076773038304280644) (lf 3252619)) (node (lf 55528894341157) (lf 12101532530700077023240) (lf 132507192107185) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 1744981) (lf 3326211)) (node (lf 3556941843) (lf 4228341787) (lf 139103053717661) (lf 3342663)) (node (lf 52231030448159) (lf 869299194305052832) (lf 130857051930790) (lf 9663963152)) (node (lf 10846892702916925472774) (lf 1679437) (lf 811059) (lf 15301640227))) (node (node (node (lf 13355901063) (lf 125357748158536) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 12618104422856248672278) (lf 3244315)) (node (lf 954862087049461892) (lf 68723570810909) (lf 140202833862875) (lf 3539285)) (node (lf 6509830175) (lf 55531042021381) (lf 110016824881924623630434348) (lf 98966515908636)) (node (lf 10920940892388331929636) (lf 1695823) (lf 8523800663) (lf 116559507521576))) (node (node (node (lf 86321394720901) (lf 14362173526) (lf 86321394720901) (lf 86321394720901)) (lf 11363464594523139899412) (lf 6376104027) (lf 3408169)) (node (lf 2214780937) (lf 7084401006900703232156) (lf 6510338081) (lf 3309923)) (node (lf 1008911880453079196) (lf 12027664488512300269574) (lf 1957999) (lf 92369580261406)) (node (lf 1053944579064430754) (lf 53331750412361) (lf 114852565098911132447113276) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 14228652116) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 8265082710607389065360) (lf 8523849841)) (node (node (lf 7674638256168252850316) (lf 17046683755) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282290327) (lf 68725718556701) (lf 3473719)) (node (lf 85837127663780156267462668) (lf 140200551866527) (lf 130307497435301) (lf 3391869)) (node (lf 125905424130181) (lf 14027399365) (lf 132507124760752) (lf 1572899))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 12544308434414017740820) (lf 3514795)) (node (lf 3557007381) (lf 12685107355) (lf 1826911) (lf 3457353)) (node (lf 86441664369572614550765582) (lf 811075) (lf 62129453998121) (lf 12886081552)) (node (lf 11342766215) (lf 7315496973) (lf 2056403) (lf 16107044899))) (node (node (node (lf 4899020807) (lf 138551887888456) (lf 4899020807) (lf 4899020807)) (lf 3691421747) (lf 14430134471) (lf 3522845)) (node (lf 5838659603) (lf 139101174472891) (lf 140202833862815) (lf 3490135)) (node (lf 53328528777233) (lf 125908377247941) (lf 139104396091597) (lf 13087506460)) (node (lf 11342766245) (lf 5302181903) (lf 8523849851) (lf 11275165736))) (node (node (node (lf 918828891648401540) (lf 139652339056726) (lf 918828891648401540) (lf 918828891648401540)) (lf 11363716799950764670996) (lf 14967087323) (lf 3162411)) (node (lf 153933775552520) (lf 1564735) (lf 15101321425) (lf 3539301)) (node (lf 417827) (lf 14430101703) (lf 16175194287) (lf 10603749406)) (node (lf 7315365933) (lf 62128917192777) (lf 139105000063196) (lf 139650057355316)))) (node (node (node (node (lf 873787397950718084) (lf 1572971) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 5704933395) (lf 211114689167456)) (node (node (lf 5570224147) (lf 139654889193596) (lf 5570224147) (lf 5570224147)) (lf 1499305) (lf 121510733455517) (lf 3277117)) (node (lf 121506572181645) (lf 140200551768223) (lf 1062975421309026468) (lf 3539325)) (node (lf 6641602578041397330052) (lf 1695949) (lf 958547) (lf 13422362659))) (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 14832804037) (lf 3244301)) (node (lf 5704687637) (lf 12550824091) (lf 69825498701911) (lf 3244363)) (node (lf 8191210140627843104918) (lf 1859779) (lf 1007723) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 1728691) (lf 17046683683))) (node (node (node (lf 2751602697) (lf 125358553464916) (lf 2751602697) (lf 2751602697)) (lf 3691405331) (lf 1761493) (lf 3522847)) (node (lf 5838659591) (lf 139101174472885) (lf 140202699579599) (lf 3375457)) (node (lf 106113677910173) (lf 7822338331541218279556) (lf 139104127590573) (lf 123155772080156)) (node (lf 792726454291169416) (lf 14966972615) (lf 17114816731) (lf 100067638165556))) (node (node (node (lf 96217938927759) (lf 131956428636256) (lf 96217938927759) (lf 96217938927759)) (lf 12148056213) (lf 14698569883) (lf 3309867)) (node (lf 32437673631771) (lf 69823216672815) (lf 15101206689) (lf 3441009)) (node (lf 1466531) (lf 1646665) (lf 17114718415) (lf 117658348077086)) (node (lf 11879686285) (lf 132505178595529) (lf 139104060407996) (lf 109963377180726)))) (node (node (node (node (lf 13221568645) (lf 17047224446) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 14698586323) (lf 3227907)) (node (lf 10403111059) (lf 105565331554472) (lf 123709890863261) (lf 3227973)) (node (lf 8117414157133615939724) (lf 12953575585) (lf 15973761222) (lf 3539327)) (node (lf 8412526040113556504708) (lf 1794255) (lf 1007715) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 65427317907527) (lf 3424537)) (node (lf 117108525670547) (lf 33539064504349) (lf 69825364451415) (lf 3391829)) (node (lf 1318945) (lf 55531042054213) (lf 2056427) (lf 86871887822876)) (node (lf 57727112241189) (lf 15906611405) (lf 8389566517) (lf 12886278184))) (node (node (node (lf 110510650499207) (lf 138552693194836) (lf 110510650499207) (lf 110510650499207)) (lf 6863008549520194945170) (lf 1745097) (lf 3211559)) (node (lf 47832446984199) (lf 103915996946589) (lf 9371954918371161194702) (lf 3514795)) (node (lf 106113677893777) (lf 1630279) (lf 9298240007368016167084) (lf 138548935098396)) (node (lf 1417379) (lf 14966972559) (lf 2072701) (lf 109963242962996))) (node (node (node (lf 927837190414786694) (lf 15772450916) (lf 927837190414786694) (lf 927837190414786694)) (lf 11437260579116744491030) (lf 53332555817045) (lf 3391797)) (node (lf 102815008792731) (lf 140200686117051) (lf 1876195) (lf 3359091)) (node (lf 55528357437477) (lf 44535120437257) (lf 9372026984762365821102) (lf 138549069316126)) (node (lf 15906218149) (lf 132506252353741) (lf 115457101795695841518534718) (lf 125356540198966))))) (node (node (node (node (node (lf 1335429) (lf 1572931) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 132505178546321) (lf 140204511707326)) (node (node (lf 6493974569610265067656) (lf 16108052592) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819292339) (lf 53332555767837) (lf 3359031)) (node (lf 981886983952621714) (lf 140200686117023) (lf 107598678076773038304280612) (lf 3449251)) (node (lf 55528894275589) (lf 12101532530700077006856) (lf 132507124990160) (lf 12080930868))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 26941189333009) (lf 12544308438262509879364) (lf 3350935)) (node (lf 5704425491) (lf 8254873627) (lf 139103053652125) (lf 3375433)) (node (lf 52231030431771) (lf 565315) (lf 62129454227529) (lf 92368640737296)) (node (lf 10846928735012479320070) (lf 5436448781) (lf 679987) (lf 15302156388))) (node (node (node (lf 13356032135) (lf 13422649416) (lf 13356032135) (lf 13356032135)) (lf 8855301943827497320616) (lf 12618104419007622332438) (lf 3277083)) (node (lf 954862087519248516) (lf 11658617006051033448476) (lf 123710025195679) (lf 3359063)) (node (lf 53328528793617) (lf 97926681079912863791333380) (lf 139104396091621) (lf 100066027552796)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 8523800631) (lf 117659019165736))) (node (node (node (lf 95118293082253) (lf 15772336214) (lf 95118293082253) (lf 95118293082253)) (lf 11363716799950764785700) (lf 6376087635) (lf 3457321)) (node (lf 1261025489326342152) (lf 9298023808194401697964) (lf 6510321697) (lf 3342691)) (node (lf 1335331) (lf 13893181639) (lf 13503521126143666798638) (lf 98966650126366)) (node (lf 1417261) (lf 53331750395977) (lf 139105067180253) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 14362869846) (lf 1597575) (lf 1597575)) (lf 7449468943) (lf 1728595) (lf 8523849825)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 855784546461073558) (lf 139103322218715) (lf 3506487)) (node (lf 85837127663781805736230924) (lf 105015642808479) (lf 129757741859012) (lf 3416479)) (node (lf 125906229502117) (lf 13490495625) (lf 132506990543024) (lf 1573027))) (node (node (node (lf 1543577607) (lf 15301640259) (lf 1543577607) (lf 1543577607)) (lf 62125695639569) (lf 12544308438262509764628) (lf 3547567)) (node (lf 5704491029) (lf 16845873339) (lf 53332690034775) (lf 3490121)) (node (lf 105014166282395) (lf 1614019) (lf 893035) (lf 109960827043856)) (node (lf 12282355879) (lf 14027432133) (lf 2056371) (lf 16107462768))) (node (node (node (lf 40134925950983) (lf 139651399532616) (lf 40134925950983) (lf 40134925950983)) (lf 3959857203) (lf 14967038151) (lf 3408159)) (node (lf 3691241495) (lf 103916399665309) (lf 140202699612375) (lf 3539287)) (node (lf 6509830161) (lf 125907840311429) (lf 139104396091565) (lf 109961632350236)) (node (lf 11879653543) (lf 14027448519) (lf 17114833147) (lf 131952670539816))) (node (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058227) (lf 14832853203) (lf 3195179)) (node (lf 153933775536136) (lf 34638576148511) (lf 15101321377) (lf 3342701)) (node (lf 811043) (lf 13893165191) (lf 140203907735759) (lf 13087522846)) (node (lf 7315234829) (lf 53331750363153) (lf 139105000063164) (lf 12886392886)))) (node (node (node (node (lf 872488965) (lf 1925312) (lf 872488965) (lf 872488965)) (lf 12819226791) (lf 6107619411) (lf 3162371)) (node (lf 82814444134824463330082835) (lf 1581237) (lf 139103053766813) (lf 3277119)) (node (lf 6936696433977169445004) (lf 7084410014100092207262) (lf 129757741613220) (lf 3359103)) (node (lf 8412526040113757855906) (lf 1679555) (lf 958515) (lf 13423108168))) (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 14295802005) (lf 3358995)) (node (lf 29139004465157) (lf 16845856923) (lf 53332690001951) (lf 3293515)) (node (lf 8191210140627843104910) (lf 1613893) (lf 1941739) (lf 131951059927056)) (node (lf 1384489) (lf 14832738501) (lf 137454121795762) (lf 17046986878))) (node (node (node (lf 4899086345) (lf 14227955796) (lf 4899086345) (lf 4899086345)) (lf 12550840499) (lf 1843415) (lf 3211553)) (node (lf 5838921751) (lf 106115557073053) (lf 122609976598687) (lf 3408225)) (node (lf 123705863954589) (lf 8412634141899923931268) (lf 130307497500845) (lf 125354795368476)) (node (lf 483375) (lf 16040714439) (lf 17114816699) (lf 12886376500))) (node (node (node (lf 113810124972175) (lf 138553498501216) (lf 113810124972175) (lf 113810124972175)) (lf 846776247694688404) (lf 16846119067) (lf 3326251)) (node (lf 10404369013426501156891) (lf 69823216672799) (lf 1013431976714698912) (lf 3457393)) (node (lf 1859747) (lf 44535120453701) (lf 17114718383) (lf 123155906297886)) (node (lf 15906250925) (lf 132506252353743) (lf 2089087) (lf 116560447045686)))) (node (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 14698602707) (lf 3252619)) (node (lf 12013756563) (lf 1531963) (lf 139103322218653) (lf 3211591)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 15973761190) (lf 3342721)) (node (lf 1368103) (lf 1925327) (lf 1007699) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 116561655005256) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 52232641372183) (lf 3473689)) (node (lf 117108525670533) (lf 68723570860085) (lf 69825364418639) (lf 3424597)) (node (lf 2214846493) (lf 46734143692805) (lf 1941613) (lf 10469269532)) (node (lf 57727112241161) (lf 14832738445) (lf 7852564565) (lf 11274838056))) (node (node (node (lf 110510650499205) (lf 139652204838996) (lf 110510650499205) (lf 110510650499205)) (lf 1482805) (lf 1843401) (lf 3227943)) (node (lf 963857191810515078) (lf 139100905971885) (lf 8265145767599913156766) (lf 3539297)) (node (lf 123705863938193) (lf 47834058006599) (lf 8855504637150434525356) (lf 139648446742556)) (node (lf 1532077) (lf 16040714383) (lf 8389615677) (lf 116560312827956))) (node (node (node (lf 927837191354310790) (lf 131956697071716) (lf 927837191354310790) (lf 927837191354310790)) (lf 11437512784544503578662) (lf 53332555816989) (lf 3424565)) (node (lf 120407194837147) (lf 106115691372703) (lf 1876069) (lf 3391859)) (node (lf 29139809902597) (lf 12101532530700077023300) (lf 1974385) (lf 139648580960286)) (node (lf 15906349229) (lf 123709085556881) (lf 140204578824415) (lf 12214689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f631e87070db1 0x45a44bc4110889 0x79244cc1f903f6 0x1ba244dc2fd060a) (w 0x1664221489d8e1e 0x18c436384438892 0x12dc224c0ed0c72 0x1b61dd806c913f)) (q (w 0x9a2450c4b70885 0x228e12685c3016a 0x1a9c452c7190d8d 0x1a1a454c443114f) (w 0x22b631c88ab8e32 0x22be12680e90502 0x1c3c38648b1816a 0xbd40d0827e8e1b))) (q (q (w 0x1964338818903b2 0x185c30e86190c3e 0x1f232cc5c70002 0x35c07448b38442) (w 0x4841568106916b 0x229431c48b78232 0x15c07684451173 0x132c26383a29177)) (q (w 0x166c2d38444917b 0x23061268280917f 0x173c2f648c381b6 0x231e208842a918b) (w 0x9a238bc7190e2d 0x34445048c9815a 0x1fac46287ec9143 0x1fac2a387e49197)))) (q (q (q (w 0x151c42a48cd8fd2 0x792467c85b10ba 0x1f7a468c2fb0606 0x2032469c7dd08ba) (w 0x235e40588d588ba 0x1aea46cc5cf0be1 0x10b446dc6c70e32 0x18c437e85a891bb)) (q (w 0x19fe383867e8dfb 0x1b2a46fc3070c11 0x22ac33d48e18df2 0x239638786bc91c7) (w 0x3e236dc6dd0db5 0x9aa153c46b054e 0x1afa235c6290cfa 0x173c2f746bf8e0e))) (q (q (w 0x9b42cb826491cf 0x9b62a385f484cb 0x1ada325c62d0c95 0x7641c986750da6) (w 0x10a42ca842e91d3 0x76431386768853 0x23ae17085f08cef 0x19f2476c5d303c9)) (q (w 0x15342fa48ef8e1e 0x1b7434148f1894e 0x9ac47ac6c311e7 0x1be436048f7885a) (w 0x142421688f98dd6 0xc2e18581e491f7 0x23da47ec6dd0d85 0x14fc2fa48ff8b86))))) (q (q (q (q (w 0x240e2e884789203 0x762482c4970745 0x127c47546758cea 0x1d8c3b78014920f) (w 0x2426244810e8edf 0xa5c0da81e104b9 0x1c42485c1730536 0x1c3c332467f8cfe)) (q (w 0x1372487c67d121b 0x4c41ea84dd88e6 0xd2c28949118272 0x1b6438386aa8697) (w 0x244e2e786048db3 0x1872345c7070d15 0x433889158e0a 0x144c0fe8560922f))) (q (q (w 0xb7c0f249198a1e 0x245435a491b85a2 0x1ad248ac3930002 0x12d4220491d8e0a) (w 0x1aa2490c5c5123f 0xdfc491c6bd0e1e 0x3fc24b8478924b 0x24a62a9850e924f)) (q (w 0x9fa495c5530a21 0xb8c0f2492d849a 0x129c482492f85a6 0x24c60c08508920b) (w 0x1412312c6270c49 0x1ba421386278b46 0x792374c6290d7a 0x9642db493383f2)))) (q (q (q (w 0x24de2288138926b 0x1a3c49cc6dd0d99 0x9c4144829c9277 0x24fe2e885b6927b) (w 0x170c24380b90855 0xe8c2ac81e49283 0x17d42f885d10ba6 0x14224a1c905125e)) (q (w 0x1f5a4a2c1810a56 0x252614c89478536 0x11c0b98217036a 0x204c19e880a9297) (w 0x203c1838774929b 0x9fc13e85c9019e 0x18c434382ed049a 0xc1c3f7494f8d76))) (q (q (w 0x253c3fc88a10ed2 0x253e35d86310d8e 0x10444a8c29b101d 0x16ec1ae894f0856) (w 0x252c22780b5090a 0x67c0b98217036a 0x184c434494b808e 0x934400494f8822)) (q (w 0x18b4341826b0c26 0x15244a7842b0d86 0x16ec289850f02f2 0x1fe24a9c0b5090a) (w 0x25562cd824d0882 0x6044abc29b0f75 0x1d4a4acc7fd0fde 0xc9409e8155116a)))))) (q (q (q (q (q (w 0x5cc0da829d0422 0x11024adc0b504be 0xa6c407895d8b92 0xaec162895912b6) (w 0x1a0c4aa826b04d2 0x18a431686c70c76 0x1aec35e86c30c62 0x255605a85bb0856)) (q (w 0x6d4108858d129d 0x2554208880f0536 0x253e242817312a6 0x254e09e82bb0649) (w 0xa5c4aac6130fd1 0x256e309881892b3 0x256a4aec41112b9 0x6d4108858d12b2))) (q (q (w 0xe2c26f894f1292 0xe8c22784610712 0x252c303853d0baa 0xd7419884ad07aa) (w 0x146c023817309c2 0xe8a4a5c4250a32 0x16342c483cf0aa2 0x73c4ad894f8662)) (q (w 0x85c0da81e50536 0x182c29e85d50bae 0x11c0b9894b0c0a 0x15442c3494b8a36) (w 0x11841c586131032 0x175c1d181e5089e 0x181c1ea853d0baa 0xcc414582930c16)))) (q (q (q (w 0x1546212817309c2 0x25662c681f70b0d 0x146c4a581af0aa1 0x252e14d83168aa3) (w 0x18124afc44f0c15 0x24ec2214961889e 0x230e2e488c292c7 0xc5c4b2c2b10b6d)) (q (w 0x158a4b3c2170536 0x259a4b4c58712b2 0x18141ea84df08e2 0x11c0b98217036a) (w 0x259c2eb894a92cf 0x11c0b98217036a 0x73c4a788189297 0x6d429e85d503ca))) (q (q (w 0x216a4b3c04702e6 0x25ae22e838b0b1a 0x25aa4b6c94f03c9 0x18141ea8373039e) (w 0x252c183830d12ce 0x13841988217036a 0x252e21d804702e6 0x259e10881cf0369)) (q (w 0x182c1ea837312d6 0x11c0b983311296 0x161c42d494b8876 0x25ac0fb845d0716) (w 0x14f42eb837303ca 0xcc4305860707aa 0x10ec4a581af0516 0x146428d804702e6))))) (q (q (q (q (w 0x25b24a5c5510c26 0x6d42ea85d7039e 0xa2c42c885b0c0a 0x257c22a844f042e) (w 0x7924b6c04702e6 0x1814108896f8bae 0xf3c1ea858d12b2 0x219c434845d06e6)) (q (w 0x184c4a5896d10a2 0x11c0b983310aa2 0x183c43645518a36 0x24ee49d82829297) (w 0x25b606b824d0886 0x1fa44b8c5c5096a 0xf3c2c688931002 0x844309896b06e6))) (q (q (w 0xcc41498297036a 0x11c0cf817306ba 0x514488876a92e7 0x227a488c4e1027a) (w 0x1b74357489f81a2 0x25de1c2866912eb 0x25cc4bcc60f1039 0x224a4b9c94b0a36)) (q (w 0xdcc1e7858d0c1e 0x73c309833112d6 0x25ce28d804712e6 0x3bc321c62f0c85) (w 0x1154307885e92f7 0x71a4b9c55112e6 0x109a4bbc52b12ee 0x2bc3a2497d867a)))) (q (q (q (w 0x260630787ec92ff 0x25e235fc6bf0e21 0x183c40247118536 0x187c30e800092f3) (w 0x187e14988048c3b 0x248c1c04983849a 0x18ec07743818852 0x19f40438629027a)) (q (w 0x654010826b0036 0xe0419b851302f2 0xf3c206884f00b6 0x16342a483e30716) (w 0x76c10c82110b12 0x5cc1ae8293036a 0x1f4c05a825f008e 0x213c1b4886c930b))) (q (q (w 0x10bc215833d0822 0x9ac341862d0d86 0x146c4c288830302 0x260c3e980b50a32) (w 0x138440e86131126 0x154438884850b76 0x236c48f46c392e6 0x1c4620885c50856)) (q (w 0x10a40e3890d0d79 0x6d2486c33d0a56 0x2434405491f842e 0x169c215490d9026) (w 0x25ce33e86bd04d6 0x260e10b82110649 0x158a361c60f0d85 0x26162c4858d0766))))))) (q (q (q (q (q (q (w 0x20724c3c52b0705 0x262e3f68989852e 0x3f409a498d8c1e 0x1544361898c931f) (w 0x1b0e02a80ec8aa3 0x1f924c3c05b130d 0x1fd24c6c7dd067a 0x26324c8c7fd067a)) (q (w 0x19aa4c9c3370a26 0x18bc348466b8c5e 0x26560d481e48d23 0x265e1f6852d0709) (w 0x934135499980b6 0x18bc342499b816a 0xd1419f88448c5f 0x245e48b81d88d0b))) (q (q (w 0x144a4b9c0b512e5 0x25cc2148179066e 0x10ba4b9c0b50d7a 0x149c1f6833d124a) (w 0x249642788931106 0x1fd2338c67103b1 0x21fa4cec7c30356 0x265c1c1899f8a56)) (q (w 0x1ad41c949a180b6 0xb7416781e48d6b 0xb7640b8749059f 0xdfa37bc6f90ded) (w 0x25824d1c33d0a4e 0x213c42689618b9e 0x6d42e98934934b 0x256410881cf03ca)))) (q (q (q (w 0x260a4d3c1730b1a 0x20743af894305b6 0x223c0b9813d0296 0x23ac2d782769353) (w 0x2d40bc87ed05c2 0x19a407781c70146 0x1abc315862d0c7e 0x16c29583830d5a)) (q (w 0x250c4d481a90fa6 0x223c441875f067a 0x5cc1ae8331112a 0x18ae243847b033e) (w 0x1af413f85990859 0x1aa431886290d0e 0x3fc23c49ab8d4e 0xc5c20f85d509a6))) (q (q (w 0x26b64c281df129e 0x26b444883ed1345 0x1fac05a824d1356 0xcf414c829b039e) (w 0x200c3ae81b50b7e 0x85c145888b1102 0x18ac4af896105da 0x67c0b9835d134a)) (q (w 0xdb41b4851b008e 0x262a315c48708f6 0x18a435e842f016a 0x16c29583830d52) (w 0xcf42df81a90fa6 0x26ae14d881c885f 0xe0402d89ad8fa6 0x2bc49289a707c6))))) (q (q (q (q (w 0xcf421789430ebe 0x223c441844d0b7e 0x5cc1ae833112c2 0xda428c851b008e) (w 0xa6c40d442f86da 0x85c14581b5124b 0x18ac217889512be 0x146c0238173134a)) (q (w 0x155c288442f86d2 0x175c0e683a303ca 0xa2c30281b50baa 0xcc44af844f042e) (w 0x222c44a804702e6 0x175e1b685190a36 0x20742db82931215 0xe8c1aa85d1000a))) (q (q (w 0xcc428885130aa6 0x18ea315c88f008e 0x3bc4d7c67d0e1e 0x170c05a899b1363) (w 0xa5c14987ed100a 0x16c3158179103a 0x11344d489ab0fa6 0x10bc2eb89a512c2)) (q (w 0x109428c851b0662 0x652217c36d06d2 0xedc2fa827303f2 0x175e287802906aa) (w 0x1aa2315c1cd1279 0x2586285893d913a 0x269613981f9032d 0x1ef4057805b1219)))) (q (q (q (w 0x76c0da490d8e92 0x5cc14b8293032e 0x241448649a9839a 0x17d423d89a90a7a) (w 0x5cc2eb89a50bde 0x7340bc8425033e 0x14ac4b08382921b 0x25343de85bf00b6)) (q (w 0x7340bc89a91026 0x654002890a92c3 0x18ae14482710c56 0x154c1d185d10b6e) (w 0x14dc29f81fd12c2 0x5cc1ae8331121a 0x18aa485c1cd008e 0x212a315c1cd02e6))) (q (q (w 0xe8c2a6890d8c22 0x7f431585b70ba2 0x26a4405462b9092 0x734485862b0bae) (w 0x11c0b98331089a 0xdb41b484250a32 0x71a2ebc551085e 0x14ac315c6b10cd6)) (q (w 0x18ac4cb490b9342 0x1ef440c805b0a5a 0x2274332462b9016 0x204c19e890a92c3) (w 0x2d4135490b80b6 0xbdc45849a18b86 0xaa4d2c5c7019e 0x30c09d8135010a)))))) (q (q (q (q (q (w 0x16dc12d82b1002a 0x7943b585d10206 0x151c4d283530746 0x52c1d9840d0a9e) (w 0x7443a489a70b12 0x113c228844d039e 0x205c40c87ef1286 0x11c0b984e10662)) (q (w 0x6ac0d485d7084a 0xda41b68551085e 0xa643eb851b0a32 0x1be4356402b8536) (w 0x25fa081c63f010b 0x27c12e41d1816a 0xd4e08180ee813f 0x26924bfc9230859))) (q (q (w 0x184401549a9828a 0x1c9a015c551085e 0x1d924d9c05b00ae 0x1dc24dac7bb134a) (w 0x26de09e81450272 0x25ca4dcc5550a21 0x33c14249738e1e 0x184421749bb8b8e)) (q (w 0x4ec3b849bd8aa2 0xa5c3ee809f134a 0xe8c2e885b71016 0x8444db85890a9a) (w 0x1fd40f08219042e 0x26de4248173036a 0xec44a781f30be9 0xe8c0f2854d129f)))) (q (q (q (w 0xa242db85d10ba6 0x11344d389b7035e 0x2124425844f08a2 0x146c02381730662) (w 0x21261b683690a32 0x1564023894f134d 0x204c0c0890a8ab3 0x24ac2ac87cf0fd2)) (q (w 0x17442e983a303ca 0xa4414485b70a7a 0x5cc1ae83310526 0xdb428c851b033e) (w 0x19622acc44d035e 0x6040bd890b82fe 0x9a415e80cb01a6 0x19f43ad82831342))) (q (q (w 0x18c431481550d0e 0x1dec31c863b0272 0x221441989a501de 0x2d42e185c70f5a) (w 0x4e43bd467d849a 0x1fa433e813d028a 0x1f3c02d8819052e 0x26943bc467d9002)) (q (w 0x1ee24a7c33d1326 0x253c4c84993936a 0x4f44c9805b0702 0x17ac482898303a2) (w 0x27c23c813b08f6 0x7841ae8331052e 0x6d410b821903c6 0x253e2e8804702e6))))) (q (q (q (q (w 0x25343a480af0701 0xe0402d87bc8703 0x264e0a587488703 0x17c423d89050701) (w 0x16dc4a7829d04de 0x15342a383a30ba2 0x19f44d3858907c6 0xd74198844f08a2)) (q (w 0xdb41b4851b033e 0x84410b821903c6 0x15640238173036a 0x175c01589bd1092) (w 0x113428c8551085e 0x9be472863a8057 0xe0630c86170001 0x24da2acc2931035))) (q (q (w 0x26a43be45d782b2 0x26142a4840d0bae 0x85c10885890b1a 0x6d43f581db0432) (w 0x200c227829b052e 0x11c0b984e10ab2 0x10bc1b683690a36 0x1844448881b1116)) (q (w 0xbdc4dd442f885e 0x185e0c0890a8baf 0xae2a8802b085d 0x10be31486bd0855) (w 0x144a30cc2971035 0x229433d46298712 0x35c4cd84470cfb 0x1af62e184110b92)))) (q (q (q (w 0x18fc333c6f90ccd 0x222e2ac88029093 0x111a35ec35d0d7a 0x172406b88b51172) (w 0x25cc36449058822 0x60422384e31102 0x172406b896d120a 0xa4c14d88030fa2)) (q (w 0x67c1ae86bd1036 0xac43584110a32 0x18643f580b50b86 0x242e49d84468d7b) (w 0x24de2e480d7049a 0x25ba4a7c62f1341 0x9bc074496f8a7a 0x5b44d049738856))) (q (q (w 0x34c07649b582d2 0x1af62a886bc936f 0x5e40c085131025 0x26f60a2889e9377) (w 0x181a4dfc0ff0745 0x5cc4b349c18b9e 0x270e208892092cf 0x9f6142859b04f9)) (q (w 0x9f417689c11315 0x111c366862d0d1e 0x104406b85c9126e 0xa6c48f89c0850b) (w 0x9e4142880f10da 0x1fe2142c19f02e6 0x2702366c80f0526 0xa4c0da8805042e)))))))) (q (q (q (q (q (q (q (w 0x270248fc1730536 0x247c40e87ef0516 0x25043a44285850a 0x6bc14889430fae) (w 0x247e0b988170fde 0x3a44a1c0d10ed1 0xb6c4c1813d02aa 0x1f5405a89410e8e)) (q (w 0xa6c14b8293036a 0x18c431c86bb123e 0x1b3420889c30d8e 0x146c14281730662) (w 0x260a48fc35d008e 0x1fa24e1c2db02aa 0x67c25a896d0c22 0x184443449c58b8e))) (q (q (w 0x271614b89c5138f 0x27144e4c6111031 0x247c13c89670b1a 0x11841c58367050a) (w 0xd74212802b0d7a 0xae28d804709c2 0xf3c308858d1031 0x1154142c45d06e6)) (q (w 0x11c198880d103a 0x247e22e83728d7b 0x85c10889c10d79 0xb924e2c02b0a36) (w 0x24bc15689cb83fe 0x16dc21885f10bda 0x27364d7826a8863 0xcc440682851039)))) (q (q (q (w 0xa2c4e0843b0056 0x11c0b989c5036a 0x60431542858a36 0x1ef43eb881308ba) (w 0x91c0f889b9101a 0x14640cf835d0afe 0x27140da82910056 0x91e142804702e6)) (q (w 0x16b43b584310275 0xf5448889a7113e 0x16c1b983d9079e 0x205c3de881908ba) (w 0x2704123880d11ae 0xa44146828b0512 0x5cc1ae8331036a 0xac28c851b008e))) (q (q (w 0xdca123c43b138a 0x15fc2c6896b079e 0x12d444942858662 0x17241ea896d1226) (w 0x25ac40087e906e6 0x10ec142835d0662 0x18ae308881c8863 0xcc41b983d51226)) (q (w 0x73c21888d50876 0x67c12381ab0532 0x6ae015851b008e 0x91e1b4845d10a1) (w 0x203a1b4c02b1019 0x6ae0d5836908aa 0x2032142c28510d1 0x10c4142436988aa))))) (q (q (q (q (w 0xbc41168616850b 0x7240e380cb01a6 0x1a1c334828304fe 0x1a9c35786310c5a) (w 0x16c29685c7132e 0x21044368431849a 0x21943e387f90fc2 0xa0a30bc8270f3a)) (q (w 0x1fb406b85c9049a 0x18c43438611100a 0xd7402d89970d4e 0x1abe30887d28c5b) (w 0x1abc3168611109d 0x115422e82850c2e 0x25da142c9c106ba 0x16241f188cf0302))) (q (q (w 0x16c218885b134e 0x91c428883f089a 0x1fdc3ef885f12e2 0x1e6441188570f8a) (w 0x78c10b89c1050a 0xa5c1498967036a 0x5cc1ae81ab0536 0x146428d8047033e)) (q (w 0x25b20d5c5dd0056 0xd4428941e38b92 0x146c30586bc848f 0xcc41b983d50056) (w 0x11541088217008e 0x6d2142c29708ba 0x5cc14c82850522 0x154442e4285808e)))) (q (q (q (w 0x6ac01582850863 0x60429581c6850b 0x18c434382828a33 0x6ac01584308c2f) (w 0x21ac4b888028057 0x190447982688863 0x40c076462d8b22 0x1df4183881a8207)) (q (w 0x22540f1860b096e 0x21ac0cf84311006 0xdb42a887eb0ab2 0x6ac28d835d07aa) (w 0x115448f41ab850a 0xac0d582858662 0x121c388402b808e 0x198a0d5c0b90b86))) (q (q (w 0x3fc08d44318e32 0x15662e4890a8aa3 0x18c615b82b50b6d 0xbaa156c2ad05cd) (w 0x224a173c2e903be 0xa5c40842e98c26 0x1fec43081e30fc6 0x12b41ea837308be)) (q (w 0x6d410b895f0c16 0xcc41ae8173033e 0x104449b41e3808e 0x20343eb87ef05d7) (w 0xd74408845b101e 0x238c1344687833e 0xa6414d86868d5f 0x1a1e28d802b03c6)))))) (q (q (q (q (q (w 0x1a1c35ec4571021 0xac28d81e30536 0xdcc22f881083c7 0xa2c4af860b07aa) (w 0x11c19881e30526 0x217a0f1c02b0a36 0x115c22d886d05d6 0x21e4402898b06ba)) (q (w 0xbae01581e3033e 0x78c17582931039 0x4d41ec89be83c7 0xbae19888bd0272) (w 0x146e28983b90a21 0x9ac343c5a50a0d 0x16341d98588913f 0xdb41b38460917b))) (q (q (w 0x14b402d81c8919f 0x4400680de91ab 0x2bc24688c681bf 0x242e246842a91e7) (w 0x482488c4fd0a41 0x248c1c3491f80ce 0x10c621886c69247 0x1b1e44b88db0855)) (q (w 0x236e02d80550e5d 0x792479c5bb11e5 0x182249bc2cb05ae 0x18343f6495f899a) (w 0x25b62df842c92d7 0x111a4b8c813129a 0x15f2356c6ad11c2 0x24f41c148e187ae)))) (q (q (q (w 0x1ab63568382927b 0x1ab2453c8a70705 0x1ab61ba8411129a 0x1bd24bbc4fd0a3d) (w 0x1afc2f246f58e0e 0x1c1e47c85048d7f 0xdd4208898d0859 0x265e2d085fc91f3)) (q (w 0x1aaa375c6f90dd5 0x1d411146ab8dea 0x67c1ae85208447 0x1be607e82b88deb) (w 0x17ba4dfc3370a11 0xf429049c58a8e 0x27462d58606939f 0xfc41c349d38a4a))) (q (q (w 0x1896312800093ab 0x1cea4ebc059070d 0x23a4ecc893045e 0xc4418549db80e6) (w 0xc464bf83828617 0x181a4bfc4ed0c09 0x8bc44849dd92de 0xfc04349df8e72)) (q (w 0xde421649e18076 0xb6416681e493c7 0x170c05c890a93cb 0x279e27e851c9217) (w 0x1952363c4110d8d 0x15c44b746558d32 0x14924f4c60b0c12 0x1a724f5c6050b56))))) (q (q (q (q (w 0x1a761a38393123a 0x25bc0f2830d0c11 0x213419e8880923b 0x840fd819893db) (w 0x22ce1ef88b293df 0x27ba036c02300d9 0x5d412e49ef82e2 0x176e29e85da84bb)) (q (w 0x108a1b9c33106e5 0xcbc1ad43338666 0xd56197835486b7 0xd621abc32f06ad) (w 0x5cc0da4359865e 0x108e29c857c836b 0x157a2adc5370ab5 0x14dc2b0455f8a6e))) (q (q (w 0x157629b855c8ac3 0x66229bc5370ac5 0x5c40ca419982e2 0x66e0b8819a832b) (w 0x65a0cec1710339 0xad404f419782e2 0xad629c88e0813f 0x69a2a2c52f0a89)) (q (w 0x5ac0d241a782d6 0xd1e1938346834b 0xd8a1b2c32906c9 0x14c42b343638652) (w 0x13ee29984fa8a63 0x266a0c4c1690311 0x1e3c16e45638b86 0x159e2e0894485bb)))) (q (q (q (w 0x1962175c15705d5 0x188c000457d82d2 0x186e30d80008c47 0x25a000c6210001) (w 0x19b40ec40978c6e 0x18de33781d88c43 0xe4a0ecc67303b1 0x1adc1c946598d66)) (q (w 0xe4e35c83928cdb 0x13ea337c6e309f5 0x1b8427d46738dce 0x13ee37284fa8d67) (w 0x16a235bc6ff0b51 0x1c042d446b98e06 0x25e38c80968b53 0x190235bc70f0d6d))) (q (q (w 0x1b7432946418dba 0x193634c864c8ca7 0x186a310c7090c41 0x1c2c31b461b8e16) (w 0x196638586588c6f 0x196a34cc70b0d65 0x1c1432f465b8e0a 0x1a8638286a08cbf)) (q (w 0x2337c7050cdd 0x1bcc0ec40018de6 0x1926369864883b3 0x188a351c6d30d45) (w 0x1b4c33646238da6 0xe6e1cd80148cdb 0x52197c32f0029 0xcc400a46b38f22))))))) (q (q (q (q (q (q (w 0xcd619a80148663 0x521cbc3970029 0x1f0400a43a18742 0x1b7641880148da7) (w 0x52370c8210029 0x202400a46e3904a 0x1b9e41c80148dcb 0x52379c83d0029)) (q (w 0x20a400a46ff906a 0x1c0e3f980148e03 0x52382c82d0029 0x1d3400a47098fb6) (w 0x4e00983a2802b 0xe8a385c7930745 0x3c1d140098012 0xe8e3d5870a801f))) (q (q (w 0x1aca04fc175013d 0x5dc19a46b382ce 0x19ce0b78672866b 0x1a6227dc16f09f5) (w 0x5bc337469982de 0x1b4e3c186d28cdf 0x1b8236ec7a70db9 0x1e6c37146e18f2e)) (q (w 0x1b963c786e48dc7 0x1bca373c7b30dcd 0x1ebc37f46f38f6e 0x1c063cf87008dff) (w 0x1c12381c78b0e05 0x1e1c38447058f46 0x563a080148e13 0x142a385c181113d)))) (q (q (q (w 0x93c48b470f8302 0x994134817f04a2 0x1d3600d81988e33 0xa023c8c89d0a0d) (w 0x7fc2f847938d22 0xc5a3d5c55f0f4f 0x173c4898609043e 0x10641b0861c8f83)) (q (w 0x213a3edc4450886 0x17b23f9c883067a 0x80404847ab8f56 0x105420989149013) (w 0x209605784289043 0xe1a414c3ed070d 0xfb44a680af06a6 0x20344c9874900b6))) (q (q (w 0xd4e16a82e11016 0x3bc416c26f0851 0x20d624380af1063 0x17d42f881f711d9) (w 0x20f62e786089073 0x227e11d823503c9 0x3ba470c0cb0c39 0x95c37c40ab8156)) (q (w 0x134420f892684af 0x138c21548ed8ba2 0x245e12a8280922b 0x249e40283070ed1) (w 0x249c17f83010efd 0x17bc1de855e85ff 0x169c2cc8280924f 0x18e447288ab0856))))) (q (q (q (q (w 0x251606780e90c76 0x17c24cdc5a70501 0xc1c41e49f18ba6 0x33c07649f389b2) (w 0x1cb40a9874893eb 0x27e61de85f093ef 0x2400780130dc9 0x16c19e838693f7)) (q (w 0x27fe0d1828293fb 0x223c004800f0de5 0x19402f80908de7 0x17602e89da80bf) (w 0x2382032c3070649 0x16c07648e181a6 0x5740aa872293b7 0x280e06782809403))) (q (q (w 0xa8417c81d90d2d 0xcac193842685f3 0x28160aa80648d2f 0x8c611886210cf1) (w 0x20f2111c30f0445 0xc9c4c346218626 0x14cc28346798652 0x826104827e930f)) (q (w 0x2072503c15900c9 0x3ba504c76b09b2 0x2082505c0510166 0x1a5c21584290686) (w 0xc4c26c86088d2f 0x1dac40e87ef0b9e 0x15a42c648219036 0x283e02d81c6941b)))) (q (q (q (w 0xe9e08783a700c5 0x17c2508c54f11a1 0x182a509c2770b5e 0x13e42834a158ad2) (w 0x14be2978986942f 0xcba4c3c3e50709 0x16c0774a198052 0x28760d7828e9437)) (q (w 0x10aa4dbc04b136d 0x1b7204ac0a7012a 0x287e0048013001e 0x28860c180510395) (w 0x72a511c1bb0505 0x148a512c0ef1092 0x5540834a278ad2 0x28660b88a189453))) (q (q (w 0x1caa4fdc81713f5 0xa0a515c801048a 0x153c4734a2d819e 0xfec04642df85be) (w 0xdb41f04a2f80ee 0x135c03b83fb0ad6 0x1c84252873887c3 0x27a411e83249463)) (q (w 0x163a519c30702aa 0x147a508c3251422 0x1c0251ac56d035e 0x219c0098009001e) (w 0x114c2d8851c90cf 0x28e644d89e8946f 0x28ee31f8085070d 0x277251ec0ed07de)))))) (q (q (q (q (q (w 0x277611e82371136 0x22ac51fc99b084d 0x3b431d863911ca 0x9140ac83249483) (w 0x101c0ac8a109487 0x22b42eb4a11848a 0x86c0f24a4581da 0x16ac2e985210a3a)) (q (w 0x291e2fa85f10a9e 0x17ba522c0cf1489 0x87c48e4a498ba6 0xb7e16f883d1226) (w 0x148a525c05b1015 0x14fc3744a4d8ada 0x294614887ee949f 0xd5a529c00f1431))) (q (q (w 0x16ac28f4a558012 0x147252bc5690c0a 0x15a401586050b56 0x22b413e4a5794ae) (w 0x12c435a4a5981da 0x4c37944b18972 0xdb429146f3911e 0x16c4229488f8ad6)) (q (w 0x15ac1b68a3694b7 0x297652b881c946f 0x11ec4fe86d909d1 0xdb43968a4707de) (w 0x14ac40b878f07c2 0x23b447889fb0bf2 0x20d43a4860f1036 0x29640648a368bf3)))) (q (q (q (w 0x23b447889fb0bf2 0x183c3b5881b05c2 0x1d244098a5d148a 0x5f428445f9906a) (w 0x148434f84f90c6e 0xe0c1f2835d06ca 0x18fc44e808513fa 0xbc413d80ed0c76)) (q (w 0x6840cf852b0b7e 0xdb44fd427b8346 0x23ac4788a470ba2 0x11ec242881b05c2) (w 0x27ea1f2c8170f1e 0x33c51b876b11da 0xb844788a410192 0x9ec1f2860f1036))) (q (q (w 0x17e452b881d0b8e 0x25342df88350e92 0x204c3c688151016 0x9ee5288a4b06d2) (w 0x17e642f84d90ee5 0x1b6642784d90ee1 0x1db641d84d90ed9 0x15a41f28a4f0b0d)) (q (w 0x18fc042838707c6 0x282406780ed0c76 0x1d2429585bf103a 0xb844784a37906a) (w 0x134426b89fa9483 0x22ac1f28a3e948b 0x3b431d863911ca 0x29143b580cf05ee))))) (q (q (q (q (w 0x171c307881b1482 0x16fc41a8749146e 0xda4409880b129a 0x9ee5258a5104f6) (w 0x267a073c64101cd 0x212407643e58a5a 0x14fc23d86e89093 0x267e2e788e70be2)) (q (w 0x184c40e881b06a6 0xfb41c386a90c22 0x2064406894d0b7e 0xf9452584551026) (w 0x79213dc27b1016 0x216a1a9c23d046e 0xa5c13d4a378c22 0x12142a086e884f7))) (q (q (w 0x282452b4a3f8b7e 0x27ea504c145103a 0x206c4768a4107c2 0x5143b589930c1e) (w 0x2826504814f0e5a 0xb8431585bf133d 0x27f43548a3f1036 0xcf4504881907da)) (q (w 0x204c405880d0a56 0x9ec14b84551326 0x4c00786fe84f7 0x3fc08b462b910e) (w 0x147410d81b4933f 0x256c40d49fd8a42 0x27e64fc88e692b7 0x181a13dc45904f5)))) (q (q (q (w 0x8e44b781e5061a 0x12844624a09847e 0xc543034a3f8a9a 0x28242c64a4b8ae2) (w 0xa5c13d880e9413 0x293e1e9842284f7 0xd9252ec3b906ad 0xd961c3837f009a)) (q (w 0xca4193837f103d 0xd14059842894bf 0x78e0f1851e94c3 0x29962fb8a638a3a) (w 0x1f2533c6130f9d 0x1f609a8133043a 0x7c1df811500dd 0x7e044808f03ea))) (q (q (w 0x2772037c5470bd9 0xec4e741158ad2 0xe0434d83468267 0x152c0c7851083eb) (w 0xefe06d8896868f 0x147a34dc30b1381 0x25f24e7c51d0056 0x15dc303497d8b7e)) (q (w 0x29ae27e851094d3 0x1f0a536c4fd0a1d 0x6cc4884a6f88b2 0x209619e882494e3) (w 0x29ce16d84a511b1 0x189253ac4fd139d 0xe4c3ed80cd01aa 0x17143634a778d6a))))))))) (q (q (q (q (q (q (q (q (w 0x29ee015845294f3 0x10a253ec05713a9 0x119c2154a7f867a 0x5b413f446788ca) (w 0x35c2234a8182d6 0x2a1627e85b69507 0x1f64543c297100d 0x20d60a588349513)) (q (w 0x121c416c82d01d1 0x3a2545c0af0296 0x121c2144a8d815a 0xca45414a8f815e) (w 0x9a2548c5c90656 0x88409c4a9391ea 0xd9c28e4a958c16 0x15a43024a978aea))) (q (q (w 0x2a6e264860a9533 0x17d254ec1fd0329 0xb6c2f84a9f85b6 0x2a8e28684389543) (w 0x2a962e782d90bdd 0x2a92553c2ed0501 0x1e4c3674aa58aaa 0x2aa62bb89c08f27)) (q (w 0xc9c4984aab862a 0x173c5254931865a 0x2ab631786ec9497 0x2b422588b901d1) (w 0xa5c3ec80d70296 0x280a225c32b0652 0x15d43054aaf849a 0x2ace1998a849563)))) (q (q (q (w 0x13da557c2f7155d 0x16f42d44ab582c2 0x171c196832b049a 0x2d446e4ab78b9a) (w 0x116c41388231522 0x2376193832b08ae 0x201a55cc0b50859 0x194c3474abb8536)) (q (w 0x2afe55d87be957b 0x1182560c5570329 0x23745444ac389c2 0x170c54448dd9056) (w 0x23764118ac311ba 0xb6c417826d1065 0x1d2c2b38999094a 0x201c14d844b0f7e))) (q (q (w 0x2a1c3ec8ab7106e 0x1b2c49c889d010a 0x20ac25a89210d92 0xca440f88dd08b6) (w 0x172419683270656 0x170c55c444b904e 0x2a242b3c3270656 0x2a44364874b91ca)) (q (w 0x2a1e22e882311bb 0x2ae630385ab14c9 0x3b2561c2730a21 0x16141924ac580ae) (w 0x4ac55e8280958f 0x2af612686b68257 0x1582524c5471491 0x13f42894ac98402))))) (q (q (q (q (w 0x2b364e2882e9597 0xcac567ca930859 0x23744134ad1864e 0x116c41187f108ae) (w 0x24c62e0893091bb 0x2a42569ca870fe1 0x14b452f86a7114a 0x1efc569881f07da)) (q (w 0x237441587f11576 0x26643a586a88d4f 0x20ac22c881f0652 0x11544118abf11ba) (w 0x209a353c6a7104e 0x1d2e3f88459150e 0x29d42b4844b1075 0x2aec3df8679105e))) (q (q (w 0x10ec54886cb010a 0x207c35388330fe2 0x112e46e882b0e96 0x159c3dfc26f01d5) (w 0x2b3441b482f816a 0x21455b85cb0cf2 0x1b0447e82bb0dfa 0x170c2b38ad10d76)) (q (w 0xcb4195824d016a 0x1a9c4198a890b8e 0x112c41384551046 0x159e3a5881f0fe2) (w 0x20cc13d856914e9 0x2374415844b0d4e 0x33c3b68a568cf3 0x20ec33c87d9105e)))) (q (q (q (w 0x20cc22a88230ace 0x209c46e882b0d4e 0x1d2c40f805b0896 0x143a225cabf0fe2) (w 0x16c42b3c513153a 0x1a9e0fd81948cf3 0x22d23a5c0d70fdd 0x22fc141476d816a)) (q (w 0x2400986e28fe3 0x95a411c859001e 0x7944b782cf061a 0x108a12bc23f0472) (w 0x8cc2c442cf842a 0x209e2fa892f0ada 0x20ae17882f511d1 0x17b413685d31265))) (q (q (w 0x86c0148355076e 0x151c28e850f0a22 0x117c22d84fd1222 0x1d2447587d6905f) (w 0x652419c0af016a 0x143c0fc883b8052 0x17b42d588598a22 0x1d2246ec54704da)) (q (w 0x2ec312493385c2 0x22fc14040a98152 0x229445580d70b92 0x7fc15481e494bf) (w 0x216a543c5f10bda 0x2b405a875b094a 0x221c004862a9513 0x221e09f8a8c8c57)))))) (q (q (q (q (q (w 0x2a4625184950c55 0x2a762d582db0bdd 0x196c06e89ff0311 0x2ade33a86710c46) (w 0x225a1e3c3c706c5 0x142255dc68f1272 0x2afe0b78169067a 0x3ba4bbc1af12ed)) (q (w 0x151c5354acd80aa 0x3c00986b295a3 0x117c3ca46b38012 0x2b5606b828295a7) (w 0x111256bc18f1371 0x15a44e04ad98b2a 0x2b761dc835495b7 0x2b5256fc7910cc9))) (q (q (w 0x1e32570c16d02d6 0x12144634ae3852e 0x29360d48a4c95cb 0x3ba573c5691309) (w 0xf5c1b94ae98292 0x1aca576c51f15d7 0x1ace3d484a3092a 0x283a577c2930f19)) (q (w 0x1e02507c16902d6 0x11743ca8a0f0536 0x35c141868d0cce 0x247a578c16d02d6) (w 0x1c942b588d10d66 0x5140a78a750ec2 0x4f4192845b0f42 0x3b43d287ad044a)))) (q (q (q (w 0x16c295852d0386 0x59c0b5829b0f02 0x1e52359c1690f52 0x190457886b308ba) (w 0x1a34347873f0cce 0xa0c05180ad0576 0x1e2406b826b04ce 0x5b40b5878d15de)) (q (w 0x2b8c3c285bd02d2 0x1e22359c8ef0f32 0x5b40b58aef15aa 0x2992359c6b30d12) (w 0x238c57047258ad2 0x2b8c3c281690ac6 0x1c9248fc6b30ec3 0x283c29687ad09fa))) (q (q (w 0x1a0433382950f02 0x2b565718785136a 0x2b8c3c2867b1369 0x121422f87a095e3) (w 0x26d434188fd0856 0x17343da8ad50f2a 0x5bc0b68af10dfa 0x1e1405a84110b7a)) (q (w 0x247c3c486b315c6 0xcf456987a082db 0x23f4215842d090a 0x2d42de89b50d06) (w 0x5b43d28ae30f0a 0x2a020b6c6b30822 0xaec480416f85da 0xf04100855e8d67))))) (q (q (q (q (w 0x247e24f85f09203 0x1d863b08aef0f11 0x2b446e84a50e7d 0x14ac07587ad0f4a) (w 0x1e54507805b0a5a 0x1a3c333864108ba 0x1e0457080d70d1a 0x1e14149829b0f12)) (q (w 0x1ec43b0879915c6 0x10d4536416d82da 0x5b60b6878c8ec3 0x27923d8c5ad0871) (w 0xa4c3c44a818ae2 0x5b63c6816d0b92 0x1e6255fc52b157d 0xa6c3c64ad388aa))) (q (q (w 0x171c0b7832495ab 0x1c942b687b5126e 0x89439f84fd14ea 0x3bc0e1813d0296) (w 0x1e5455f805b0f4a 0x5ac22b84590f42 0x5b43ce87a902ce 0x2d42e18ad50f02)) (q (w 0x1bac333867b1156 0x158c34186410d02 0x1e340b482930f12 0x1e745698ae30f0a) (w 0x11543ce416782da 0x14b4507416982da 0x5b43ce84590f2a 0x1a0433381670f5a)))) (q (q (q (w 0x1e120b3cad50f02 0x5a43cc8ae3136a 0xa41aa416782ce 0x144428784a702d3) (w 0xb6c478416b8bea 0x3fc2ed85b682db 0x13ea0b7c631013e 0xcb433744fb865a)) (q (w 0x19ce19686728cdf 0x2b22196c32d0d31 0x91450346998782 0x1c3e2e0870e8e7f) (w 0x2a0a3c0c5cf13f1 0x16fc37447858b92 0x1c2e2e0870a8dd3 0x31a3c4c5c90fe1))) (q (q (w 0x472061c0c3000a 0xe4a063c3b70776 0x8c2241c47d0906 0x1e360b382bf0586) (w 0x17d450985ad1545 0x30417084a50be2 0x1e660098a528f2b 0x74c1c6858d0ae6)) (q (w 0xee40cc855f06ae 0x7f421c81e50052 0x16b42e985d102e2 0x23ac50985f50a7a) (w 0x30625280c105c2 0x17d40e9c9010241 0x1e7633986fc8a7b 0x109a0c3c18704d5))))))) (q (q (q (q (q (q (w 0x1e86208833d1246 0x163a0fac16703e9 0x9923d2c54f047e 0x11ec15d842b11ea) (w 0x1daa3d4c5ed0bde 0x12d425b881d05be 0xb7e40b878f095a 0xcdc409854714d9)) (q (w 0x239436384290b7e 0x172406b88970d92 0x8e439647ad8fde 0x3a42b9814f0b1a) (w 0x27ec2a783f503ca 0xb842e885d30bea 0x121c3a488eb1482 0x205c3c787ad08f6))) (q (q (w 0xb7c44b86cf0c86 0x172406b845f1022 0x116440782910fde 0x1d223dac37511ae) (w 0x15ac4e747f1893e 0x23ac24b89fb1247 0x26d652085af0b66 0x15ac1c889590e99)) (q (w 0x23aa3a6c3f5119e 0x269a4fcc5d1092e 0x291c28f83cf06de 0x7942b988170f1e) (w 0x16ac2d685d30a9e 0x205c3c788eb0bea 0xb7c3d6436f85c2 0x1294406847b0522)))) (q (q (q (w 0x27ec1b7849f1022 0x14423d6c9f91482 0x9ec2a389c50b56 0xb8405182750f5a) (w 0x127c40882990f7a 0x27e452089fb06de 0x16ac22c816a8f5b 0x203c13d8547138a)) (q (w 0x129414c87bd05c2 0x27ec1b7849f1022 0x161a4d3c9f91482 0x143c0b58573071a) (w 0x27140c785ab03ca 0x5ae17085471492 0x109c40583370e99 0x5ac40985bf12fa))) (q (q (w 0x1b2447289b504ee 0x10442e480d7112e 0x1e3c3d689a705be 0x1fbc14c82e1102e) (w 0x1294406847b0522 0x27ec1b7849f1022 0x17d20b5c9f91482 0x124c4fd42778772)) (q (w 0x246c52382e18942 0x67c291856d0ad6 0x18e445588a50f12 0x16c22480ed06ba) (w 0x5ac4c988170f1e 0x35c22d881105be 0xa443f78455101e 0x22ac452878885bf))))) (q (q (q (q (w 0xb7c22e880a86df 0x20ba16fc2990f7a 0x22944b8878506ba 0x3ac31d863911ca) (w 0x1ed4230880b00b6 0x1e3c21d841101ae 0x203405787ef102e 0x1ef40b5874905be)) (q (w 0x27123a6c2910532 0x143c28b85ab04e6 0x151c02d8835066e 0x20443da827b1016) (w 0x1ef43a6880f08ae 0xb7c40680af0532 0x5a20b5c16b0e92 0x1d3628882df876e))) (q (q (w 0x17041358aad0a11 0x3a445c88968f13 0xa84151827e8f5b 0x1ed606b80ea84ff) (w 0x16da40bc87d143d 0x1b44261482f8b9e 0x150c28244c38cb2 0x19662d185950676)) (q (w 0x1b4606c82550505 0x12ee25d84b710d9 0x12ec3ba84b50efd 0x21f62bb85228977) (w 0x536391814d0e79 0x5340a081470e41 0xfcc1f7884a828f 0xff424e84f6829b)))) (q (q (q (w 0x1c8e183895e87e7 0xd8a45cc89d0e15 0x16c421c49a78d4a 0x1c660b38718936b) (w 0x21c0c1670701 0x59c30d400182ce 0x18960b386248c37 0x188a30ec1670c39)) (q (w 0x59c33a462382ce 0x19de0b386768ceb 0x18da338c1670ce1 0x59c0ec463782ce) (w 0x1f6e0b387da83b3 0x23a234bc1670d2d 0x59c11848e982ce 0xbe60b382f88463))) (q (q (w 0x29da470c16711c1 0x59c4154a0782ce 0x2a60b380a89057 0x137a0b3c167156d) (w 0x19840d24a0f88da 0x6043e34a1f8c46 0x41c08f4a4190c6 0x294e00280250042)) (q (w 0x29de40289131005 0x2a0e2e480d70f59 0x3c3824aa3815e 0x2ab643980130012) (w 0xc9255bc6250725 0xedc13b4abf82ba 0x17d42e884a884ef 0x6041354ac98bde)))))) (q (q (q (q (q (w 0x2a0654089c095a7 0x48256ac0ad0ea1 0x26520ffc20103fe 0x2b86291899582e6) (w 0xb9249ec93d0a09 0x1482571c1db03c2 0x1ad2577c1ad06e2 0x14c2578c4b3095e)) (q (w 0xce455b420b8416 0x16ac2d982b895e7 0x172406b828095eb 0x5a42884af7849a) (w 0x67c28f4af98a1e 0x2bf601e837295f7 0x147257fc1810395 0x14e4580c51f008e))) (q (q (w 0x1a841b14b038a76 0x33c13e4b058d6a 0x2c260a180ec960f 0x3aa585c0b501d5) (w 0x19044434b0d8c86 0x72c4878266961f 0x243e2e08181049a 0x273c1b9845710e5)) (q (w 0xe7c29c851d1606 0x117c439439f8a76 0x14ec29c839f139e 0x14e606b836e873f) (w 0x269a29dc0d70885 0x9c1aa48738c4a 0x2c0e0bc8510934f 0x2c46288883b0a1d)))) (q (q (q (w 0x6d2589c0d90889 0x266c3c24b158086 0x115c22f83729337 0x19740f58636962f) (w 0x26fe4df84389633 0x2c6e0f581ed0a0d 0x19c258ec6250d49 0x11ec090465b8cb6)) (q (w 0x188c3304b1f827a 0x2c8647182668c47 0x2c8e0c085c104cd 0x2c860c085c11641) (w 0x9a2592c2ed15ed 0x12d429d4b278576 0x2ca606580e88a77 0x8c4595c24f04cd))) (q (q (w 0xd14284478d8f1a 0x16c1c34b2d8306 0x19c40d1861c965f 0x33406a86249663) (w 0x2cd631b865c9667 0x19740d24b37834a 0x2cee24f8a9e9673 0x3aa59ec0dd0c39)) (q (w 0x188259fc04b01aa 0x2c741e34b41899a 0xe4c1a18426878f 0xb544994b1d8906) (w 0x1dac5a0881c9267 0x69a5a1c8110fde 0x69e0e381cb040e 0x2d16248849d13f5))))) (q (q (q (q (w 0x71a5a3cb330905 0x67c2904b498072 0x5540b087769697 0x641bc869c969b) (w 0xde622380eb0796 0xde234ec0fd0261 0x10b41d4889708ce 0x1a521bcc4110856)) (q (w 0x27a20ecc2c903b2 0x2ada164ca3305ae 0xa3a34ac33f06be 0x14cc37e49e98b66) (w 0x89c3384a338a6a 0x5ec0f48264844f 0x9940f6854483d3 0x15f20f6c1810e16))) (q (q (w 0x15160c0824d02f6 0x1de22bec56913cd 0x1ff443788831682 0xd7c33684fa9683) (w 0x1d1c16d87ee89f7 0x1a6c180878e8cdb 0xc2a5a7c39f1382 0x2d461cf83010f1e)) (q (w 0x8a611682290ce1 0x8b624584810d69 0x89a5a9cb51051d 0x127c3ab42278456) (w 0x1fc4408422b90de 0x2cae15f8b2a8fe3 0x2b6a5aac5eb0a29 0x2d5e3f48767060e)))) (q (q (q (w 0x1a5619c83610d29 0x71a5a4c0331691 0x2d242238037005e 0x8601086a6806f) (w 0x1daa130c2610df9 0x992310c7ef0c42 0x111a160c17b0582 0x17ec3ce46a781b2)) (q (w 0x15a428f479d8502 0xe0a5acc4fd1693 0x1bf2027c361009e 0x15dc48945fb8bf6) (w 0x245e06c89168dfb 0x6522fdc2550bf6 0x2d5c3eb4b5b8aaa 0x1f944668a6c96af))) (q (q (w 0x226e1cf889a919b 0x23420f2c39f03c9 0xe7c4c248d1873e 0x24be1cf892e930b) (w 0x24da48cc39f1231 0xe7c1754937873e 0x25a61cf896885d7 0x2792185c39f0615)) (q (w 0xe7c48d49e5873e 0x24761cf891c9237 0x20e2004c39f0011 0xe7c44f4839873e) (w 0x3e1cf800e913f 0x2842009c39f0025 0xe7c5234a11873e 0x27761cf89dc948f)))))))) (q (q (q (q (q (q (q (w 0x295251cc39f1471 0xe7c1a94a55873e 0x28261cf8a0886a7 0x2a1a08ac39f0229) (w 0xe7c34d4a87873e 0x209e1cf88268d37 0x1e6212bc39f04ad 0xe7c5734799873e)) (q (w 0x2b861cf8ae095cf 0x2a024cac39f1329 0x24384439f873e 0x23a417784c29503) (w 0xb6c29e44c39056 0x2400987029057 0x8e42b6822291d3 0x4c3734223835e))) (q (q (w 0x5640aa87208473 0xf241bf46e793ee 0x56c39e43c98796 0x226a4fbcb4d0eaa) (w 0x3c5404b4d8a96 0x4c3694a818026 0xc540f24b5d8012 0x2d8605a87d496bf)) (q (w 0x8e6004800f0471 0x2a525b1c361088d 0x3745b14a95862a 0x2d962a0850a96c7) (w 0x1daa5b3c0d1110d 0x1da25b4c15702c2 0xc240f24b6b82b6 0xf6c26f4309861e)))) (q (q (q (w 0x27ea5b6c83d1382 0x136c4fd4b6f892e 0x3c00a4b7189a6 0x17d200ac0090026) (w 0x136c5564b7383f2 0x3c5ae4b7589a6 0x23a600788e896bb 0x141a5bbc20d0349)) (q (w 0x2dac3fd4b798a7e 0x2dee176813896d7 0x2bca5bec5d303c9 0x2cc3124af3867e) (w 0xcf41bc4b7f814e 0xd4c1924b81885a 0x123416286be9707 0x2bb429046bf9216))) (q (q (w 0x2e1615a851e95db 0x147a0c5c18b1371 0x15cc2c54b878ada 0x190449c83788ae7) (w 0x2e26344868f11ca 0x792196c32d1671 0x15dc5324b398aaa 0x1e042af88e69717)) (q (w 0x2c3658686ce8abf 0x144c288802715b9 0x16ec242897295bb 0x2e3e0998aec971b) (w 0x2e46248849d0025 0x1d9a383c707084d 0xb6c3eb4b9391be 0xd844534b958e8a))))) (q (q (q (q (w 0x1e125cbc5c916c6 0x28ec07648a7914e 0x2e661aa89189477 0x244c5cdc21f150d) (w 0x24425cec5cf107a 0x2e860cf8b9f86ba 0x18ea5c5cb8b1239 0x15d448947918f22)) (q (w 0x2e9623684a89747 0x21d22f0c5e10a09 0x1c1a5d3c8770c1a 0x15c44c24707867a) (w 0x2e4a5d4c93705ae 0x2e1a5c9c4ad096e 0x16ac2e981e5132a 0x12fc0198b049757))) (q (q (w 0x1b240758897088e 0x11025d6c4110c76 0x98435d4baf86ba 0x9862e1842d11f6) (w 0x2ada5d8cb330725 0x23f41bc4ab786c2 0x19ec34188a50c82 0x2ece06b88a306f3)) (q (w 0x15625dac9af01d1 0x2e5e1b08b970062 0x24425dbc19f0505 0x83417c4bb9808a) (w 0xff61fe83549777 0x263a567c5c3159d 0xaec451498f861a 0x2efe22f880a977b)))) (q (q (q (w 0xbdc46184c11575 0xcf41bc4abb81ae 0x170c20888a3159e 0x35c12685c9016a) (w 0x2f0622f87f4959f 0x10ba4bdc97b0d89 0x212a5e1c68908f6 0x170c5d94bc588be)) (q (w 0xb0c5dd4bb3816a 0x1e4e3c98896978f 0x2ec20c4c65b0311 0xdfc1c183e900a6) (w 0x2bcc21686c1010a 0x2d1a1bfc0cd0822 0x1044216842b068a 0x196e4a786c487d3))) (q (q (w 0x120a5a3c3730a49 0xf7c09c44838152 0x2f2615d81209763 0x16cc12c8b8703c9) (w 0x25ca2d9c309051e 0x1a225e5c4870296 0x24bc523442f885e 0x18943394a4d949a)) (q (w 0x2f065e087fa979b 0x2a1c247849b11d1 0x173c41e85750dfa 0x20143c587fb14ee) (w 0x136c4744a778bba 0x24bc2f84bcf89a6 0x2f4e26d8ba297a3 0x2ef25b7c4a716dd)))))) (q (q (q (q (q (w 0x11ec36785f10c5e 0x170c20886c7088a 0x10ba5dec5c9016a 0xbb44588af709c6) (w 0x173c5de84ad0c12 0x172405a85c30822 0x2a0c27386c6885f 0x1724217881d096a)) (q (w 0xa5414d874b0fde 0x692271c0b50b86 0x158c17882f51632 0x1a443178af70506) (w 0xcf44b88b970d8a 0x172405a841109fe 0x201c4058acf049a 0x2bb400183549163))) (q (q (w 0x5e40cf8acb1256 0x13f458cc5630506 0x22c440983791712 0x170c21d842508be) (w 0x201c2718811016a 0x9342e481b70e96 0x252414d82950fde 0x2bdc5e18a8689c7)) (q (w 0x181430482ed043e 0x20742e78bbd095a 0x1e3c3f7874b09c6 0x170c05a829b052a) (w 0x1512271c4111292 0x24ec222454582fe 0x60419e88f69163 0xb6c48f493b8b86)))) (q (q (q (w 0x1a0c47e89409787 0x68c1b0855897ab 0x67c1ae855897af 0x13da5ecc51f0a3a) (w 0x2f761ea8bdb879e 0x275a5efc05913a9 0x2a9444d49d787de 0x29a25f1c60917c3)) (q (w 0xb6c3a089e51136 0x20f2534c5cf05b2 0x2f962e7860707b6 0x11b423789650c11) (w 0x17c42aa89fb03ca 0x173c3c788e70f02 0x2f9e0b589c892cb 0x8a2575caeb13f9))) (q (q (w 0x86c4884be98c3a 0x29e25f5c42306e6 0x35c54184e789ce 0x2fb605a85c3096a) (w 0x72c127865f044d 0x23bc33389a1034e 0x3bc06a863b0c7e 0x2d40a780550f5a)) (q (w 0x3440a28972844f 0x28442f8876908f6 0x15b40f289e50ba6 0x28ac20387a50b1a) (w 0x1e2c0c082270e56 0x170c05a8bed0ffa 0x89e25a85c50822 0x280a361c14f0d85))))) (q (q (q (q (w 0xc943b382ed132e 0x15942b689e51422 0x1ca412284070b1a 0x1a44321871b0d86) (w 0x35c44b86cf1272 0x12d42e287870faa 0x3440a287ac932f 0x20ec11e858e97df)) (q (w 0x13f42878511071a 0x89c4cb423d8a8e 0x1ee45f687ba97e3 0x2fcc11e8bf097e7) (w 0x2fb44004bf189c6 0x2fc65f88bf58fd2 0x8ec2e989271071 0x249e192889f046a))) (q (q (w 0xa5c149861117e1 0x200411e822697e3 0x89e3088bf317da 0x57432186c30e51) (w 0x2a8c44b87450d9e 0x2fb609e87d501ae 0xa4c5f98bf1044e 0x12d42e284e3052e)) (q (w 0x2fc63088bf4844f 0x10b40dd85010f95 0x18bc47280eb0ac6 0x1b2449c85a90c86) (w 0x225c45885cb0d9e 0x104406b824d177a 0x1182280c0b50b86 0x138421d8425044e)))) (q (q (q (w 0x171427387ac844f 0x139e05a85c3096a 0xc92566c14f1599 0x14043fd4bf391a2) (w 0x2fd612f845f047a 0x2fde49d85a511f5 0x1ff44c887f50302 0x170c20885011323)) (q (w 0x126c0b44bf9816a 0x151c46e8a6d0a22 0x2fe45fec4fd17f7 0x10ec2128bf508c2) (w 0xd0c2164bf584be 0x1a0c47788fd175a 0x35c0c08bad8ac6 0x117c11e87fb10de))) (q (q (w 0x97c2e2841106ea 0x2ffe22580b50b86 0x23bc600c1810ac5 0x2bdc601c6891712) (w 0x301605a85c301ae 0x10440c0893b1759 0x35c05a85c30b8a 0x19dc3ce493b849a)) (q (w 0x158c075817b0c72 0x21145c4837900b6 0x301417882f51276 0x171420880d7049a) (w 0x264425e80b50b86 0x112c05a85c30822 0x2ffc2308bfd1323 0x10ec2128bf5097a))))))) (q (q (q (q (q (q (w 0x2cd25d6c25f0b8a 0xbc417a81a5030a 0x18bc57b82830ac6 0x10b45cb86c50d22) (w 0x170c2e28411067a 0x2cd612680d7016a 0x13f42a38b030ac5 0x1f0c59a87cb06f2)) (q (w 0x1f243dd845f01ae 0x2d42e185c5175a 0x117c3fd4b038896 0x2eb62808bf9172f) (w 0x11ec19282151071 0x2f64176813d0576 0x30145418bb314f2 0x1e8c3fd80d7049a))) (q (q (w 0x2d42e185c50822 0x6ec0754bf58896 0x22c436785630c86 0x35c126889706f2) (w 0x2fe605a85c30822 0x71a586cb0d112d 0x229433384411742 0x8a25d0c67b0d02)) (q (w 0x197e0d381cb0cbe 0x14fc11485650b01 0xddc2fa861d0a3a 0x110423d833f06ba) (w 0x229437d88c7085a 0x1994331866b11ca 0x99412782bb0cbe 0x170c2088ba11342)))) (q (q (q (w 0x35427f8bf909fa 0x2d402d8b0d019a 0x27f44528bae8453 0xd5421680030d76) (w 0x5e4289892b066e 0x2fe43fa88010452 0x13fc27e8bf508be 0x17142088425175a)) (q (w 0x2c0c22580b50b86 0x1fec49d886e86ef 0x12f4225899108be 0x5e431489108df7) (w 0xde41418563033e 0x1fec06b824d1712 0x112c05a85c308be 0x18e2314c4fd09fe))) (q (q (w 0x6ec33b80eb0f3a 0xbd4141856302f6 0x30145c4837905e2 0x171420880d7049a) (w 0x293a33bc0b50b86 0x13dc488851d0436 0x231c223847b06ba 0x18ec31c88e5114a)) (q (w 0x17142fb841101d6 0x1e7627e80b50b86 0x1e7406a843f06fd 0x1fd44008b6b00b6) (w 0x13fc31484610cee 0x130425f84bd0df6 0x10ec2128377095a 0x112c05a85c30b8a))))) (q (q (q (q (w 0xcb42d443779606 0x172c49c803105ea 0x2c34458879309fe 0x10442808bbd112e) (w 0x35c05a85c30b8a 0x7ac0c4432d849a 0x158c02982f105ea 0x2e241bc879d15ee)) (q (w 0x1f0c5678b350f96 0x13043b2815b08be 0x1eec06b832d095a 0x170c2e283770f92) (w 0x626581844b016a 0x170c0c0833d17ed 0x626149818883d7 0xdde2e2867717f1))) (q (q (w 0x171406884c11619 0x18a61938af286ff 0x19de22f82970fc5 0x260c5c346fb8312) (w 0x14f40ff81e50f3b 0x58459d85ab0ba6 0x74416d891f093e 0x264605182970f0e)) (q (w 0x147c10a821f0649 0x174c2aa81e51306 0xb6c48f81611676 0x13f414b878703a2) (w 0x1efc47c491f9322 0x1f543ee80d700b6 0x23e614b85bf09fe 0x10c01f8b7b04f9)))) (q (q (q (w 0xd7448889fd033e 0x56c45588a5088e 0x3ac3b384ad0c72 0x16c27e837f161a) (w 0x1f543ee87e501ae 0x23e414b85c50822 0x1bec230891f923e 0x1bee0c4843b084a)) (q (w 0x1bec4c8c2970f71 0x138c11382930312 0x89e25e893a8313 0x344260813f0f59) (w 0xbdc3c946fb8b8a 0x24543b647938982 0x158c341864111fa 0x140421788830302))) (q (q (w 0x170c20885c901ae 0x1bac3854915816a 0x293e36286c10c5e 0x10ac23d866d11b1) (w 0x1ea429f8a4f1282 0x20143fe85cf0302 0x12dc5f74acf8b86 0x24541498ace9607)) (q (w 0x138c05a81890822 0x6840bd82f8959f 0xa0c1408bb30ac6 0x112c5818b8906f2) (w 0x9e42e480d7049a 0x23a259ac0b50b86 0x173c2f8878108da 0x18bc16087189677)))))) (q (q (q (q (w 0x250410280d50d8a 0xaec33689e51796 0x226c41e8be51676 0x112c402878b154a) (w 0x2cd405a85c30822 0x2b3c1498b7b89fe 0x35c2174acf8312 0x2e8614987ba885f)) (q (w 0x138c56787d3085e 0xa5c3f64acf8312 0x249a5d7c5cf175b 0x2d5c3b3857f060e) (w 0xf8c40449278f0e 0x13a418d889b0092 0x48c0a28b6d01da 0x1b543618729124e))) (q (q (w 0x125c36788a50c86 0x1e1c0e88bed088a 0x10ec14b87ed1726 0x172413c84e10822) (w 0x17c423d85ef01ae 0x6245678809975e 0xb6c16a81d0924f 0x1b1a493c92716af)) (q (w 0x2ef65c987e50b7e 0x173c46c847b052e 0x1d142438bbc97df 0x173c5f782db05aa) (w 0x2b3c0c48927175a 0x2a02493c0d70b92 0x74444d849717ca 0x155414b87ed0f0e)))) (q (q (q (w 0x2ebc2f885ef077a 0x11b45404b5796ae 0x2a9444d883d17ca 0x1fb43c3878111b2) (w 0x2e4c5414bbd852e 0x1d143f68baf0296 0x2d5c5de82db05aa 0x249e5678189124e)) (q (w 0xa5c5d7c2930fa9 0x2644567892717eb 0x2cd2493c4e3159e 0x213a48ac91509fe) (w 0x220c0f58acf88be 0x1404256883d10f2 0x2cd62e480b50822 0x2444092835d1209))) (q (q (w 0x5ec0cf81a105f2 0xde45c485630506 0x2cd427f8bb317f2 0x9342258c0505da) (w 0x62413c85c901ae 0x138c05a85c3124e 0x2d045b3822a920b 0x10ac3628a4f0c86)) (w 0x239c46c853f08f6 0x8ae05a85c30822 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(15,66800826099900788803485832),(16,98967322140813),(21,13356032097),(27,6937316980619277223369842771656711),(39,99135754523020228232028167),(46,62871559003799854343397511),(47,62871559003799854209179781),(50,9408708775685859311775),(54,108313439240333),(55,1139548160853319900),(62,549707643026093256057979797638),(66,3481929),(74,12544308438262509395987),(75,124824616366432827151122451),(79,100067639189659),(84,15089819494550180372486),(85,1261025489796005893),(96,1139536064345972893),(97,116560313417877),(99,7564052382712339865754),(111,117658684211351),(115,1932061833804546056),(129,180871810433032),(138,1148550409084084386),(149,2393557084698662332589892580884502),(153,15167725703),(163,711654512695975969),(166,1080973868241920017),(179,231980319633811849511895247523618401842687926962634756),(180,954875284611965093),(181,139104395722933),(182,1139543210634780829),(183,5152356029419381379832756267360411),(195,93091568209844249846513669),(196,76471679105853180959449173),(197,1139536614974136489),(202,810742502202318980),(203,1026919682631073957),(204,1026915284316102788),(205,1026919682362613892),(206,1026919682631049348),(210,1324083581899038726),(211,732949363141852782238491541510),(213,38386973832974677473402909),(218,819750800968704134),(232,98966516178965),(233,594282856124500891624589729940),(236,37480611392548597035008028),(241,130857051938942),(242,102266259734690),(244,11363433067126389547028),(245,257522056684620194401478844436),(246,495510283129988032467235239601061212004372),(250,247610980104290664207699984388),(255,8744747577974843482260),(260,93696104699460627078701094),(261,1648379043718479921),(273,1085468127255584913),(275,21103644618596129693391849544472764457),(276,189337995151377930917984885773937260646617710802051108),(277,2843689416454789725138743420056122028479389737),(278,119688268305299409180672066),(280,33853833920188962826453008),(284,1135026966690889852),(286,76473450452703651843965096),(291,1031448573777313925),(299,631422264494694302494345109649),(302,837769598330101906),(304,166077403279976489968780406870388116987924),(306,1387141674136010772),(310,1139543212245614780),(311,2793753),(315,139101979844796),(317,1026920227353051177),(318,1396149973036613654),(319,11437512783995016241190),(322,117111814414470),(339,1270082716897075218),(342,9298023808193998979227),(346,1144046262788087982),(352,11363433064927097757716),(356,631422266007399389525930401949),(359,1144046262788145329),(366,864795044452089884),(367,995412079304810661),(368,1139532216055480512),(371,1135012671898681500),(372,1144046255204180065),(373,68009604521225754697244822),(380,38085074311364760144543774),(383,869299739899117598),(388,860288145685758111),(389,1148522920622260386),(392,2353017031244464389915278764572680),(406,5131865615963935657541254890561576),(407,887298196832829572),(408,896305396087570564),(409,981902380739747986),(410,124804368744580),(419,1085493419445756077),(421,1031448573777617060),(425,1085473625552068770),(426,954875284611965060),(427,1026932878649892996),(428,1026937276696404100),(429,1026937276964839556),(433,1468216364308684806),(434,812187197062818173496804843588),(436,14429978708),(439,15237433991081509568534),(441,963883583378350214),(443,2576128493178446251136390258925609),(444,51343824948759735826188259571871694868),(447,4685864854621132062728),(448,1751936540138848260),(457,15053020595190753755202),(459,923326993851793540),(461,932334193106534532),(463,77078356138407532741238946),(464,986377388634980484),(465,119860593524899),(467,386605299826227137133964494015745254096900),(479,103367511432038389324898335),(483,24483404498134713598263300),(484,12101532538946816909380),(496,1085485721589112977),(498,1080989261941514281),(500,462803294968600702785020525035953749942292),(505,8892344075503711551645),(510,72846082621492610465308804),(529,1144046262788145326),(532,1531274456545656852),(535,77078355489830905236086837),(536,2810153),(545,1540282755446259734),(548,3468379737510031573000),(549,1491011),(563,12544308439912179998740),(565,15385107004170954899476),(577,2150175606465360032561456377667590),(600,119688342092277903713206338),(605,1144031963700273247),(609,144295676237479092629783422816950273032236),(622,9371954918370892693659),(625,9334813667915155038293),(627,4685909891720541544470),(637,2150183035919168982243682177048642),(640,5132014181161025029466028801187893),(652,89464237222577360865640456),(653,125909249663140),(663,13134604256868827963428),(664,1648379043718479918),(667,1135037413527748780),(668,1860038328989442086),(669,12618144956902162350135),(670,626470203840285489743847989396),(674,421971238626495623837783361260723659489286),(680,66499000599473590939918484),(684,26297162157928486757777430),(685,1135039063399366860),(686,1135039063399366828),(687,9408979020254293754028),(688,1135039063399170220),(689,1387155418165714980),(691,8449626707038980866180),(697,8892393607403165581487),(702,140203907653830),(724,129359564235807841105625138),(729,72844532914822791717707926),(747,1396185707164516383),(749,1144052860663316666),(752,881451091183166767883663155268),(764,8228216247351033626654),(765,562197980314385215707068126139536053297171),(779,15237542059880044871702),(780,16912916604),(781,1769950938648330244),(782,1787965337157812228),(783,139650929770550),(784,9408979010356272087070),(785,1328598175166021636),(786,1842008532686258180),(787,107598678076773038304157764),(788,262470492295739760873408970758),(789,1080983771162443888),(790,10367606130769331109908),(791,3547445),(792,124258908332187),(795,1769972931565568044),(798,2892057),(800,3514649),(801,3547417),(804,3318043),(805,3514653),(806,3547421),(809,3514655),(810,3547423),(812,107598567378292547061915721),(813,1535774205734699044),(815,49183728018801822476074895379515113478),(819,3481897),(821,3547433),(822,1139514621787815964),(823,26643038307),(824,1783483730447679532),(825,27381235811),(826,1819512527466643500),(827,110513871388724),(828,8449559153044570308740),(830,2810165),(831,3121461),(834,1026930671908069381),(835,107598678076773038303895588),(837,3449143),(840,3547447),(842,2150158273491421285300415744196626),(843,56494542842846765292210624021519187972),(844,138554573168781),(845,9408979019151762096290),(846,57430876234641815261855886),(848,3252551),(849,3318087),(851,103367511400510442147602451),(853,3023177),(854,37886892394699288051255939255633100808),(855,11474397264393022095380),(857,139102985756733),(858,14610298737421724516418),(859,126035018231867610875183154),(860,130568490055422470280331314),(862,14429978720),(863,309521886338974375509729124381),(865,1261061224729329681),(867,292188911588520833979833827348),(870,14362001462),(872,11437512798288398827539),(873,756685010740740136),(876,8228216240753963761694),(877,3514721),(878,1026900988382969956),(880,900800198816596040),(881,954843394345042004),(882,105562915258500),(883,88521356574736),(884,126034501659974905484714052),(885,3481957),(889,1144034165945630846),(890,15167184935),(891,3481969),(892,75564874335441879278280861),(893,4685864854621132136468),(894,140204712902831),(895,1080944183911415920),(896,963850593599782998),(897,819735405523927094),(898,1008886589873487968),(899,2353026940507877405003853953908809),(900,810728206269186100),(901,881506399244266231986032812052),(902,3416445),(903,107598382910851808959569961),(904,314471832406338143370275766292),(907,3383679),(908,419247152002633912475140212974033521770502),(913,1148555359034024095),(914,17114734818),(927,9408924951217557463185),(933,105565330792471),(934,71335072983983906331623621),(944,129757741818069),(950,10330568541177865740320),(951,711649014467035166),(960,140204712763580),(962,1540278906820018231),(964,257522057164172478927826354196),(966,419248647587067170928275128061873673764880),(968,84931318958998741278539812),(969,314472436500281526418745319446),(970,1139536614101786781),(972,981897982156251301),(974,8892348563159279591584),(976,2353017036080536666313911580565512),(978,1139543210835943569),(979,1139548160584810669),(980,5132068671074418692135377921409044),(981,9335178533160573698252),(982,35666780058377317022613524),(984,1130524467044843668),(986,1261055728110698504),(991,187468209094664),(992,77078356052838589796892830),(1005,8052963399303364416785811996065796),(1016,1139532214645293084),(1017,9371972920119111884869),(1028,2821354637204194526589738468133831981534617621),(1035,1026940575633997924),(1040,7932964712101116821534),(1041,981901280825409620),(1042,12544240884268099248157),(1043,76473450484239292985262237),(1044,99136086640987943144554504),(1045,626470203840285492492627058836),(1046,3394583752916426997780),(1047,1148557008368713906),(1048,3394583752916426981384),(1049,9335178522163040395285),(1050,436895897662758920),(1052,9335043396581027332258),(1053,887308094182588581),(1054,140204712902846),(1060,163279624388616),(1068,8707894651363075195048),(1075,981902380337037398),(1081,23576710133423741717233668),(1086,140201021530278),(1091,1261037034802487318),(1093,16912449590),(1095,132505581248678),(1099,12618104422856248696854),(1100,6383316631413488566420),(1101,1148524020670759074),(1102,3416421),(1103,869296994543485073),(1104,1540284404713701407),(1105,1387155418501275701),(1106,3383639),(1107,257517825333530544712203034632),(1108,1481735960290443286),(1109,3383607),(1110,2547993),(1111,35665599322623819349409812),(1112,292182262238213482896630792214),(1113,131401304367238),(1114,1261055728110796820),(1115,544759509646406076895413289100),(1116,1032535084037082625523725967380),(1117,292182262238213492791027351569),(1118,132507124736176),(1119,1540282755446104086),(1120,11437512784544503603222),(1121,11437373172956055117855),(1122,140204713017564),(1123,12544308438262644121620),(1124,11363716799950764785693),(1125,8707854093673433104436),(1126,7231934393004308856884),(1127,123159531086023),(1128,869299742987010207),(1129,98961684234292),(1130,10920981438529343397926),(1131,12885590088),(1132,140204712886460),(1133,109960826789897),(1134,9335137994716076212392),(1135,1148555358832697503),(1136,1787965339640979460),(1137,2548021),(1138,3416405),(1139,140204713017532),(1140,981897982156128310),(1141,1139548159443640477),(1142,1139531116677685405),(1143,3416373),(1144,1139543210634739869),(1145,1531292598621872157),(1146,2793781),(1147,287227781813447336650000859156),(1148,4056959820595349668203978413121556),(1149,2353017036080758018233946767392788),(1150,3514709),(1151,25692699239112873404039188),(1152,131957302001805),(1153,9335052421375286984858),(1154,5131927506619408308459670870597673),(1155,1139548159779184797),(1156,703187724824897537175839735820),(1157,12544348966810663952413),(1158,1080973870255317064),(1159,257522055762161382530610438152),(1160,15369552038),(1161,140204713033950),(1162,42040243123504307974409948567460814889),(1163,11437512798288868728851),(1164,9298240002969432588484),(1165,1139514621721690274),(1166,9408839372378203242655),(1167,344403143918330996381682234349462128853033),(1168,12618144956902162448454),(1169,132506319446113),(1170,16912818300),(1171,76471679011276488803278933),(1172,1139536614974398660),(1173,1139536614974398628),(1174,11437512784544503603238),(1175,1139514621251829917),(1176,13134550210372281212969),(1177,139100905971740),(1178,1126024165750956215),(1179,869298643609600157),(1180,3514711),(1181,21103644618594618536117331258004381737),(1182,2353026940507877404993407586697224),(1183,1139534965237235890),(1184,12544222866021097578525),(1185,819741999438938135),(1186,287229897544285106193853308948),(1187,12080980020),(1188,1384500),(1189,1144031961485680726),(1190,1026930679088848965),(1191,1950105371452784676),(1192,14362681430),(1193,869299193498804257),(1194,1080962875004821556),(1195,106115086336040),(1196,132507124760749),(1197,138554572800097),(1198,12617996332616766767159),(1199,1148555359033999519),(1200,2924841),(1201,1400671166997774358),(1202,631425893043261278031197995182),(1203,100067437764742),(1204,9298244511516996534476),(1205,1144013269788139572),(1206,12544240880419607183380),(1207,1148555905367113890),(1208,102767107283366575700852756),(1209,35062243352584859074871316),(1210,3514697),(1211,130857253134511),(1212,1144014369299636278),(1213,187468880183304),(1214,12544240884268099321929),(1215,1148555359906701521),(1216,1144013269788008500),(1217,869298093920936096),(1218,9298244511516996272300),(1219,99135754568059523376398344),(1220,17047134334),(1221,17046683700),(1222,8412616116498780954676),(1223,77077212197062438848536726),(1224,106114146795560),(1225,105563586043937),(1226,102266125492391),(1227,23112682153710419655861411831830516630592757858345),(1228,12101573072442572193833),(1229,846844682976043694842144284694),(1230,900811739527299112),(1231,66195625320336024197562508),(1232,1387155418031472676),(1233,99136086627470547662479430),(1234,4685855830930679398431),(1235,954875284611965077),(1236,4685909890619016650783),(1237,17047036030),(1238,17046683688),(1239,2531609),(1240,169876694138888),(1241,92368641007625),(1242,1022438075987951764),(1243,1261038134985228295),(1244,1139536614974136484),(1245,8338811132400355319845),(1246,436896997308620808),(1247,59155108469967490513573168272642949156),(1248,140204713033918),(1249,9334921792243591536797),(1250,1139548160853319868),(1251,1080981566836711510),(1252,131954281275489),(1253,8744621485983115149468),(1254,10367592616121956859924),(1255,15973761121),(1256,140203706310846),(1257,1148548760152293542),(1258,99136086640974748669059080),(1259,99135754568056224505733137),(1260,9372026932528314458153),(1261,1261048030589878294),(1262,9408924975956904779938),(1263,9298239956233342033961),(1264,6494006103054195196039),(1265,841834288699143239014478413833),(1266,1139516821281816738),(1267,15973785798),(1268,1022421581300023446),(1269,1148548761762971814),(1270,9298185943824139460677),(1271,125355601207437),(1272,139102986404027),(1273,1148557007630377119),(1274,1261038134381240328),(1275,869283245211238428),(1276,139102919237789),(1277,119860593524928),(1278,1017922379652071558),(1279,93696104699460626541625351),(1280,869283249304879120),(1281,11437512784544503578655),(1282,9408708775685859303581),(1283,465525886210949823445525536671426889138180),(1284,77077913403047209287803025),(1285,1261054627659644933),(1286,140203907481776),(1287,8265145769249180598430),(1288,626470505075494616231021109393),(1289,9335043396581295685780),(1290,140203907596478),(1291,107602773289988398068310052),(1292,108312969494662),(1293,1261048030589878292),(1294,855784546461147286),(1295,19948973304261589440970756),(1296,10920940921525859852293),(1297,767558489697981452630001631241),(1298,31433842382078812738453512),(1299,140203907399846),(1300,65893578449967793822720146),(1301,7121262964898364047376),(1302,11437512780695877238815),(1303,72845418376549429549342860),(1304,8154420226473410658320),(1305,15237542093418975084594),(1306,132506319249583),(1307,1080980467325083732),(1308,9408924967160811716770),(1309,31435023117832310411673608),(1310,257520847316015649066422771720),(1311,1148557009375371469),(1312,8412679160296561352741),(1313,8892199942722308792465),(1314,1004420928095387807),(1315,9335137989766797557922),(1316,1139543212245352635),(1317,1148557009375060127),(1318,76473450412169604319428765),(1319,103064911087296948547690516),(1320,12886384694),(1321,544759510679549850211432243333),(1322,8412697195593711812805),(1323,140203907596385),(1324,2287643984012358369288),(1325,1022439175633813654),(1326,1067478469435760772),(1327,1860038328989499447),(1328,1531279404817883141),(1329,15973761150),(1330,17114710242),(1331,1080956277935054888),(1332,1148557006153949212),(1333,15839568036),(1334,15839568068),(1335,118208774864936),(1336,125907370434695),(1337,1148557007496159389),(1338,15973785697),(1339,9335052400478323998774),(1340,314471832295657678928018063380),(1341,8191322758106854899809),(1342,12101573076290862874641),(1343,12544240884268099248148),(1344,981897982156111924),(1345,3468379745757912367124),(1346,137454323122354),(1347,9335178522162974015650),(1348,9335133486711153532949),(1349,436895897662758934),(1350,1261037034869596182),(1351,1531277205324726301),(1352,8855432568010047725680),(1353,12581201908815595192340),(1354,9408839372927153725590),(1355,140202900840649),(1356,140204511731934),(1357,1148548761964372158),(1358,1139540463332106397),(1359,1139540462862344349),(1360,1139548159443738781),(1361,3468379745757912367133),(1362,1148557008569901229),(1363,11437841578103627202582),(1364,140204712640687),(1365,140204712517791),(1366,1008926177124515936),(1367,11437553347727475515423),(1368,140202632405182),(1369,75566313316602463133253778),(1370,8302034753246813757597),(1371,17614096576439607659686152916426702852),(1372,17114710206),(1373,38387748596225772267937823),(1374,1032478869355459468289500438581),(1375,7121298999746992775313),(1376,71637304344289428509073540),(1377,1062975421308969141),(1378,1261048029985816593),(1379,72846599242907868252831904),(1380,76473265962750964663812252),(1381,15369535652),(1382,1261061224729313297),(1383,139653077254216),(1384,139104396026020),(1385,93091568209844249846685716),(1386,954848888547090453),(1387,1139536614974202029),(1388,12618104435501102194710),(1389,140204713058494),(1390,8449626715836416032917),(1391,89767022237457257977364516),(1392,1071965575448985769),(1393,864795044384989340),(1394,102763306875732796166021140),(1395,9408974517204422099116),(1396,1261023839924658184),(1397,72241656614175693541277830),(1398,1017931176953036934),(1399,124259243729031),(1400,119687567288493311217205314),(1401,2150158272886700121074969509773318),(1402,1022421581635739802),(1403,1396163717401862197),(1404,8707894651364618895560),(1405,15973761063),(1406,963883583378350217),(1407,89464348029142593159110664),(1408,15973761159),(1409,4353868498393769435156),(1410,262470492037476336092599304198),(1411,1396149973036613663),(1412,1261024939570503688),(1413,1261054628464869384),(1414,35666780058377316351508488),(1415,1932073379280691222),(1416,8707894651362471149736),(1417,103367511432038389123571731),(1418,819750800968704151),(1419,123708884181126),(1420,231997676605035534875719526144641210758023004677357590),(1421,107598678058756990325727277),(1422,555397317357814419137704059915254924689474),(1423,6936682918229545033761),(1424,11474329710398611537961),(1425,11363649245956354228265),(1426,1396220893684228149),(1427,11364045593509888409620),(1428,1261038134381150227),(1429,11363757363134139375652),(1430,881448370657337264749968433157),(1431,12101532530700077006889),(1432,17613609726801645310645872814238875652),(1433,1842020080779714564),(1435,32038674249289998237229062),(1436,9335119980315284979874),(1437,77078356057349886139875382),(1438,119989097627488584571437060),(1439,1261055727171174407),(1441,9334917261701163696158),(1442,1013431426019229853),(1443,71939425159275335990427782),(1444,140203907629222),(1445,15168225319),(1446,77077913398555156613161122),(1447,1148557009173799084),(1448,140200551833772),(1449,9408663734191759081622),(1450,76473007717346079250292900),(1451,76473007568675057294540821),(1452,140203907653798),(1453,76473302878739515617616004),(1454,981897982156013608),(1455,9408699767386824523935),(1456,819754093932625941),(1457,103367511400510442348929031),(1458,881451091183207301929778053156),(1459,1261055727976570909),(1460,123705863938078),(1461,7121262956101197283358),(1462,77078356061860084581908638),(1463,1139532215585603741),(1464,1148540514217754783),(1465,1139540462862180517),(1466,9408848406517640323168),(1467,1324092927747874822),(1468,107603142224867673034735652),(1469,344403808390324770005943708941376477896745),(1470,1139548706112372898),(1471,1842018981268070406),(1472,31243389005767659499948714568716953486502091997204),(1473,72844901930781155439952032),(1474,9372026977613191168166),(1475,132506319184038),(1476,51676131947705964794414211336941781012),(1477,9408857413164991791263),(1478,37782510914158511813476372),(1479,1017931176953036937),(1480,1013431426018943123),(1481,631424985020523768239476105268),(1482,1139514621653581852),(1483,110513133191222),(1484,623994323798635252136325742724),(1485,9335178532610280775842),(1486,1148557008100360354),(1487,15369289799),(1488,106114146811944),(1489,140204712902863),(1490,8265145769249046364316),(1491,1135039062526124128),(1492,5172638443557169006142761311944861),(1493,9335183037306198368418),(1494,139650929770548),(1495,106114952118324),(1496,72241509008692407438663830),(1497,2393586806745581217320865332912181),(1498,169876694155284),(1499,11437733491712570310678),(1500,125905222688903),(1501,38085074311364760010285086),(1502,9335083931727190540340),(1503,15101067336),(1504,100062001168438),(1505,1139548159779283101),(1506,131956495745096),(1507,311998672742772290377899892766),(1508,8117288054694178029629),(1509,35062427820025595969060884),(1510,3689794707390111727620),(1511,9408843892471176093750),(1512,9335178522161833066653),(1513,140204712779935),(1514,11400524733451105378333),(1515,215426352508430627962171342855),(1516,71939424587250003861717014),(1517,8302034753246746697888),(1518,1013430876330582176),(1519,99136086640974748669255697),(1520,9408979014204631015586),(1521,77078356178959722744389794),(1522,140204712779966),(1523,1139516270988746849),(1524,2292174748450383325177172637827076),(1525,628946084324725166608641228934),(1526,262728230851100981646675097675028926726185),(1527,2843689416454891290695557827057535201623326740),(1528,72542264602438339184484437),(1529,58337607564905675761123487),(1530,12952453172),(1533,5132046386042150285236470736650408),(1536,11363649259700383817769),(1537,3467926510924654671190085082922592342863167508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562890,get4 s1562890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c303857713c9 0x2cd62e782930632 0x23a2115c61f0456 0x1fec44d848f17ca) (w 0x1e0446c82930f16 0x8ac30f8aa5166a 0x8ae4938189120a 0x2f0c0e8867711f1)) (q (w 0x173c13c87e30fca 0x2a8a33bcbad052e 0x1d1441e813f095a 0x1c8c5e1889b0ece) (w 0x23e62e787e30f0e 0x19dc5d68aa5052e 0x2fd411589270312 0x300c141422b8456))) (q (q (w 0x241606b85c3049a 0x236415d88a31669 0x10442e1842b08f6 0x3a431d88e511de) (w 0x2f0c3a180af027e 0x173c391876501a2 0x1f4c4c887238f92 0x138c0c489270456)) (q (w 0x29e423e893a8313 0x2d42e184b506ee 0x201c3de891501ae 0x1c2a115c4e30312) (w 0x17d4317889d0a7e 0x111423d86cf0d92 0x17142e1841114f2 0x1bbc30881ec88fb)))) (q (q (q (w 0x98459683431666 0x1bac4d082650b4a 0x104436286c10c5e 0x6042e285c30bba) (w 0x7b605a84b508fa 0x27ec2fa854d1391 0xfa421583c508f6 0x10442e585d103da)) (q (w 0x12d423e85c3100e 0x293c21541ed816a 0x1ea42f8853f08f6 0x2d42e1841103da) (w 0x27a429041ed8302 0x1d2449781af061e 0x225c4a0835d0192 0x1a0c45288fd1242))) (q (q (w 0x7b415d82650cf6 0x1e3c3de84110302 0x1dac25a822b0fde 0x2d427185c51606) (w 0x3ec44c41ed8312 0x28640a98077003e 0x11841c6838f1076 0xedc2888ac913f6)) (q (w 0x17442d58a6d14e2 0x190c566872d0bce 0x1c44215835d0d8a 0x104421d842508f6) (w 0x13842e1825f0f7a 0x2d42e28b030ed6 0xc2450e81e4803f 0x174c00f85f50aaa))))) (q (q (q (q (w 0x2c0c3b5878f0b5e 0x139c06480b50b8a 0x7c4e289c8803f 0x204c271822b0fde) (w 0x272200fc18903da 0x97c2f480fb91ba 0xe9c27442619026 0x81449789930e92)) (q (w 0x187456687190c6a 0x190c317864d0dae 0x354066817b02fe 0x1b1c3d486c511ca) (w 0x104423d85eb0856 0x2d42e1878f100e 0x81615d84b50b8a 0x204c00f826101f6))) (q (q (w 0x138c12f87bd03da 0x15dc5a7401f8312 0x17c407dc92f05c6 0x2504215874908f6) (w 0x6043d4853f149e 0x7b62e785c30f1e 0x2592130c5530bd9 0x29d42ba8577125e)) (q (w 0x1d24187c78f09fa 0x29b21d3c4111796 0x154c2f683e9876e 0x3443b5862116e2) (w 0x173c0f68813074e 0x8ac3f7801f103a 0x170c0c487bd0822 0x1c2a00fc4e3016a)))) (q (q (q (w 0x2efa0f6c2650d66 0x2d43de841103d6 0x62400f881109c6 0x8ae02d8bbe83d7) (w 0x3aa1d3c5c5161a 0x10ac36286430456 0x2682115c81108f6 0xcdc34a89bb04a2)) (q (w 0x229427e842d088e 0x3ac31d863911ca 0x10441bc83a7097a 0x171405a85c3100e) (w 0x4e223ec05b1026 0x1cb403b89110516 0x110409e814906ba 0x132c32188a501de))) (q (q (w 0x10ac4fd86c50d76 0x11ec24d87f1091e 0x2ec20a4c8110822 0x24445f5828b0996) (w 0xd7427e851d14e2 0x22940778441027a 0x10ec36286bb0c86 0x26ec11445cb88be)) (q (w 0x10b419b881909fa 0x97c0a488dd0b96 0x11f4064837f0ed6 0x1fbc22f880b00b6) (w 0x204c40387bd06ee 0x20442fb85c503d6 0x2d40c484e3003e 0xc420a4c4110b86)))))) (q (q (q (q (q (w 0x12fc25e843f15e6 0x11f406a80cd0292 0x7ac22f880b00b6 0x170c40387bd0822) (w 0x7c40884e3016a 0xcdc4dd41498312 0x239427e89a1085a 0x3ac2cd863b11de)) (q (w 0x117c405805b161a 0x1ef420881eb1026 0x204427180b50b86 0x2e6a0f5c189003e) (w 0x12b441e89130456 0x1e3c3de841103d6 0x7c27180b50b86 0x6240a4881d0b9e))) (q (q (w 0x35c0688b4283d7 0x62400f814903d6 0x6640ab8a52803f 0x5262fa81fd0a7a) (w 0xd740e384310f09 0x15e428f851d033e 0x154c40589fb00b6 0xa443f7814908be)) (q (w 0x174c0bc81fd03ca 0x241c50985f50b56 0x1ef420888110fe2 0x28c0b5878f09c6) (w 0x2bc3a489f91266 0x18440c4801f0fae 0x7c3eb816b1032 0x16c3df41498312)))) (q (q (q (w 0x104422f880b12e2 0x13ec2fd87ee8333 0x111c14883390d2a 0x18e447288a5085a) (w 0x202c02d80eb0c76 0x66427f845f1712 0x2f9c40883a7097a 0x7ae2e288070822)) (q (w 0xd743f78bb71221 0x22ac45284470522 0x202c02d80eb0c72 0x204c308881108be) (w 0x5240f585970b7e 0x206427187bd0822 0x62400f87d702d6 0x35c52841498b8a))) (q (q (w 0x7c3eb814903d7 0x2f4c18b41498312 0xa442af81db03be 0x62400f87d702d6) (w 0x7c3eb8933061e 0x2bc3a48b6f17ca 0x52440e85cf1066 0x21cc3c242298312)) (q (w 0x1443f785c9122e 0x2cfc075831300b6 0x1a4432188a50ed6 0x1b1435d814505da) (w 0x10ac4b983c517ca 0x1d24475847b16de 0x173c40384111796 0x15d448d89648457))))) (q (q (q (q (w 0x13f453a8aab0623 0x2c0c409876b0f1e 0x8a411585910b7e 0x7c3eb84e30f7a) (w 0x8a60c48149103a 0x1d2405781990f79 0x6662e78811120e 0x11ec2bb891b11b1)) (q (w 0x239427e842b14ca 0x202c02d80eb0c76 0x1ef4208819908be 0x241c3a480af0f1e) (w 0xc420ccc5cf1022 0x12b427e89130dfa 0x117c405805b161a 0x6642c885bf1026))) (q (q (w 0x20444838749015e 0x1e3c27187bd0452 0x20742e7801f0fae 0x1f5c0f581890292) (w 0x241200fc189003e 0xa4c3ff4149816a 0x158a0ccc0d70313 0x19ec34480eb1446)) (q (w 0x93451986b70c72 0xa6c14987cd0ffe 0x2d42e185330a6a 0x17240c441eb8822) (w 0x66414b87e703d6 0x7e00f8189902a 0x148a0ccc5c31579 0x11ec52341eb8ad6)))) (q (q (q (w 0x1514135422986ba 0x10ac11489208457 0x18ec31c88e5114a 0x1044508872b159a) (w 0x171458187690f16 0x19b45ea82648453 0x14a440082290576 0x14043dd87fd0302)) (q (w 0x1184149829b0822 0x7c270843b084a 0x2d42e184b50b8a 0xc461bb832c8453) (w 0x8a411ec23d17e1 0x1094230829b052e 0x8a614984e10876 0x2fb429489970fd1))) (q (q (w 0x1182196c5c5096a 0x138421d8425047a 0x1f9414b829b0526 0x118414d87b9065a) (w 0xa4c270843b084a 0x8a600f8229052e 0x2b6c11ec54f1135 0x60429487a91002)) (q (w 0x20143c587fd0b9e 0xa4c208891516f6 0xa6c11480b50b86 0x10bc3e9432d803e) (w 0x8a4149832d0f76 0x29a4404432d8536 0xa6c3dc80af16ae 0xdfe14b8bf50fda))))))) (q (q (q (q (q (q (w 0x52c5348bbd17dd 0x35c2e4837f1506 0x1fb42e78b9317ea 0x8a6114832d052e) (w 0x17c2196c5ab0be1 0xdfe5b789fb0ba2 0x8442f386f903c9 0x16344ac82890516)) (q (w 0x15ac52385230b0e 0x23c41bf88cf07ea 0xf1c274437f8f1e 0x239432186d71416) (w 0x121c4a081ab0d8a 0x3341bf89930e92 0x201c20884e701aa 0x10942308375096a))) (q (q (w 0x2c0c3b584e10876 0xa743de85c5016a 0x6bc2d941ab84be 0x1d2420387a5125e) (w 0x2b344a080c90e5a 0x229432088fd088a 0xaec132867b0d06 0x60429488190356)) (q (w 0x118425a878f0822 0x1dac270843b084a 0x1ef42e280b51606 0xdfe00f825f053a) (w 0x23740d585e90409 0xdfc40987bd04be 0x6ae11489c90452 0x6ac14a874b09cd)))) (q (q (q (w 0x140c21641ab8452 0x1b2431788e50ac6 0x104406b88970d9e 0x1f5a102c0b50b86) (w 0x6ae11481ab17ce 0x1ea456d854f0615 0x1ef429481811032 0x2d421787ef052a)) (q (w 0x173c3c7801f0822 0x14a43de437f8b7e 0x1f5c0b582991032 0x9921bfc01f06fe) (w 0x18bc3de80ef0382 0x1fbc36282950c86 0x246c3eb842f1282 0x15dc05789650576))) (q (q (w 0x29d44c987490aea 0xdfc409830f09fa 0x207400f878f0822 0x8120d5c2290356) (w 0x14ac5e085c5044e 0xdec3c241c18896 0x1aec32188a501d6 0xcf421682058d8a)) (q (w 0x1eec22f80d70f86 0x104405a81c10f92 0x117c48f41c18b7e 0x2002113c7e30f72) (w 0x13f43fa852d17f6 0xddc3fd87fd08be 0x8a60e0844b084a 0x144410a85470569))))) (q (q (q (q (w 0x5e40ad83251222 0x158c3b282ed033e 0x130415d8af70506 0x13f45c4837917b2) (w 0x93406b83111766 0x8a43e487bb0f96 0x89c2e180b50382 0x112c14d82970822)) (q (w 0x17dc00f81ab0526 0x26bc07541c18b8a 0x6040df8563044f 0x35c33b80b50292) (w 0x112c2958bc10b92 0x70400f81ab0526 0x1c8c3dc41bf89fe 0x6f42b142298fa6))) (q (q (w 0x172406b814906f2 0x2cea0a4c0b50b86 0x1fec53b8b350992 0xa4c2258149100a) (w 0xa6c0e08229037e 0x52600f81ab052e 0x2fd43f28aa511f1 0x8a40df81490fda)) (q (w 0x7040d5829b052e 0x2d410289708293 0xa543eb87ef0e96 0x13fc29587bd0532) (w 0x2fea0dec80b0822 0x6dc296881902d6 0x2c620dfc4fd1016 0x10ec2128b8906f2)))) (q (q (q (w 0x93405a85c309fa 0x1f5c3f7874b0b92 0x6fc3de8299052a 0x6f44098807084a) (w 0x7c0d5881108be 0x153c468401f8292 0x6ae0fc81948293 0x239a00fc189003d)) (q (w 0x6f656d8189847a 0x71a0dfc56b0b19 0x36c3c941c19696 0x80e0cd8202840b) (w 0x8a62878b5b0a25 0x163a11ec0430a41 0xd4c1a4879907ea 0x16ac288850f0ba2))) (q (q (w 0xc3e2a389c51492 0x1482188c5770a3d 0x2c4fe4377970a 0xb6444d8aa886f3) (w 0x23445c1437b93ca 0x2400786e086ff 0x3445b543a78026 0x6643f343c581ae)) (q (w 0x10be4d78264878f 0x1daa0f5c36703d5 0x1e3c06480d10b66 0x10c6064813a86cf) (w 0xc460f289950621 0x6fa23ec3491251 0x15342c741bf87ea 0x139e2d5892289c7)))))) (q (q (q (q (q (w 0x79227dc4970be1 0x273c2b6856b0746 0x153c2d585d10ba6 0x15ac37945018a9a) (w 0x153c0f245038ad2 0xa2c1c58a268b23 0x15c434d438b92b2 0x163a2cbc92f05c6)) (q (w 0x14441c685b383e2 0x13f42e5ca6d1622 0x17a627e8a6d0e9a 0x14422f5c0030329) (w 0x14422d9cb110b66 0x2d7a2fdcb1103e2 0x67c291430d861a 0x19361ae84488c43))) (q (q (w 0x143c288827702d1 0x5a62a389c50b56 0x2e8a336c28b0a45 0x1b2401b4677895a) (w 0x174c59c40378cca 0x1a6e13c829c8d2b 0x1ace2a984a70bd9 0x2baa363c43b08c1)) (q (w 0x1a542fa46ef8006 0xb9234ac92f0be2 0xd5411446f98552 0x26e2385c0030dfb) (w 0x3da388c55516e6 0xcdc11440f788d2 0x1c662bb897688d3 0x99a391c98f03c9)))) (q (q (q (w 0x11d4199474d82f6 0x24d415c80a18142 0x3745eb479384b2 0x1e41108b468f4b) (w 0x149c32c407980f6 0x19662e486d080f7 0x61a368c5c9122d 0xc9c0fa41878b82)) (q (w 0xc9e2ee88cc83eb 0x2d923d4c32910e5 0x17245b147bf8b72 0x20262968bde8fe3) (w 0x2c123d0c5bf0f41 0x16f435f48338652 0x8162e482048d7f 0x1e2439c5c51575))) (q (q (w 0x16fc47d40798432 0xb2618382c88433 0x1a5a458c5c91161 0x17240b346978b7e) (w 0x3063ca80c082cf 0x2ea237dc0af0df5 0x16c3da479585b6 0x233636286430f6b)) (q (w 0x2712475c33d12d9 0x1642478c5471586 0x16462f885f50ba6 0x117c3ee48f9925e) (w 0x24162d7828e91f7 0x6d2483c6170c71 0x6fe0f581bf0422 0xe42108c0030012))))) (q (q (q (q (w 0x233c0f581bf0076 0xee1fa821106b6 0x4c007891d0edd 0x15bc2b883a30012) (w 0x15d453241bf9226 0x15e453141eb89fa 0x84c2c642118de6 0xd6e15483168427)) (q (w 0x21621c8c54d104d 0x27c40f243f589fa 0x2d243db48599236 0xcd248ac17302ee) (w 0x245e00780130012 0x246e3dc852b0fc9 0x210a48fc45b10bd 0x88c47c492188b6))) (q (q (w 0x22740f64223894a 0x9aa0f6c18111de 0x94612880cd176a 0x214a45cc8ef1171) (w 0x116c43a492388be 0x151c2e5492790b6 0x1d84230492989fa 0x17a249dc54711ba)) (q (w 0x151c46e893b08b6 0x124c2508b5c8bd3 0x1fdc149880c9277 0x1dac111872c92b3) (w 0x20643c787ef1326 0x1e72111c14f028a 0xd04311479d865a 0x3ac41481a7019a)))) (q (q (q (w 0x18ec33286a9167e 0x117449140cd80b6 0x188e22d8810834f 0x1fea4b2c01f101a) (w 0x259414987f708b6 0x129454f4965803e 0x25c61bd88d892db 0x20e619282351071)) (q (w 0x1e9e2e787a71189 0x19ac32f824f04d5 0x126c411465f8c5e 0xf440474977891e) (w 0x145203bc0770272 0x17c228ac553069a 0x128400a498f8a02 0x63412349918926))) (q (q (w 0x127c3a8499789fa 0x1ec35a49e98932 0x1ee22287db082e 0x25c441e84a1179d) (w 0x1da43c5880505fe 0x27e620c8a1e93e3 0x27e2505c45b1019 0x297c1b7844505ea)) (q (w 0x9e422585c9114a 0x170456949f981ae 0x165420c822a9427 0x112c25a82f1088a) (w 0x172414181a304f2 0xc234422b849a 0xf5c1b9852d0706 0x2444493851f06ba)))))))) (q (q (q (q (q (q (q (w 0xdd443784fd0bd2 0x28660d3884288d3 0x2f4250ec46d1045 0x2da43a44a23894a) (w 0x174452a84389493 0x4c1974a4f8b5a 0xd441a683a3001e 0x5cc0d788f886a3)) (q (w 0xe1419d8ab694a7 0xd842244a55870e 0x5ec0b34a63809a 0xe429d41678302) (w 0x35c452836f13f2 0xc1424a77896a 0x16344da83cf06ae 0x8cc5c3854d0a8e))) (q (q (w 0x212c2948844850b 0x20e403643e587ca 0x27dc09081ff11a2 0x1d5416d87a30eee) (w 0x29340d4828480db 0x23e42b6845d104e 0xf3c5274285894a 0x8dc2f88a470b1a)) (q (w 0xa742f4816d05b6 0x129447c856d050a 0x117422d87550f46 0xb6c4c7896c8a9b) (w 0x5843ce4827894a 0x27a447c880d05b6 0x1e763a8879b10a6 0x2cba41cc4fb1045)))) (q (q (q (w 0x18e4076498f8a5a 0x112c1268166949f 0x2aac511416784f2 0x35c4a14a9f8b9e) (w 0x209c142829c9287 0x2a9626d89129547 0x2aa61ca839909bd 0x265455bc00d15d9)) (q (w 0x29d42bb829d1446 0x1e9c539845d09fa 0x173c25285f105a6 0x24bc3c088389447) (w 0x173c3cd8aab17a6 0x2db424b89709073 0x10ec57b82ed101a 0x111255dc01f0f36))) (q (q (w 0x10645894abd882e 0xbd40d0892c95a7 0x17b412c89ca95e7 0x17b6482828f0be2) (w 0x24161d783d3001d 0xdfa06ec0dd13fd 0x17c42fa85d30a9e 0x272e1268b2286ff)) (q (w 0x230a4ffc8ef1425 0x18443f64b039642 0xdec0de4b058fd2 0x1e2c06f8b52837b) (w 0x37e0ee817502e6 0x23bc4528ad904d1 0x2b4074863b0c72 0x2b6612680d70296))))) (q (q (q (q (w 0x111445f859504d1 0x18ec31c88ef114a 0x19045664b1381d2 0xd7c23f8a549633) (w 0x275c1c284e90682 0x166295805907de 0x186c31b80b70581 0x17f410785310de2)) (q (w 0x11141e680350b3e 0x24e438e812d0886 0x3cc07a88ef0ca6 0x4ac344868f0d22) (w 0x93417b80db1186 0x12940aa837e806b 0x2bdc587868e816f 0x24540de40f381b6))) (q (q (w 0x258c46140f58bee 0xd206dc2f701b6 0x26fa01ac4b50282 0x4e20a0c40f0b46) (w 0x1d403b813109ba 0x83e0f6863a80eb 0xe7a160c0d70d85 0x16da1a0c2d91136)) (q (w 0x5dc1d1839f883a 0xd040c443a382ea 0x124c26f8a568313 0x165c5718adb150e) (w 0xe8c270843b053a 0x2b6a1e6c5cf147e 0x29721adcae306b6 0x444043447f800a)))) (q (q (q (w 0x2b845518afd0226 0x27042c6821d081a 0xb8c16985710466 0x11741ad84a511f2) (w 0x138421d83cd052a 0x4462e78a3f0746 0xc2c0df80f30e05 0x4c004800f05da)) (q (w 0x124c4c88b6d09be 0x239c2f8854f094a 0x138421d83a30222 0x162a088ca3f0b9e) (w 0xc5a089c54f03e6 0x24542cb41f38426 0xaa408982e503e6 0x244c1e88be50bee))) (q (q (w 0xa72089c1110ade 0x245418541f381ea 0x4445f285f703e6 0x3d408988e70a9e) (w 0x16340e78a268227 0x244c1ea83d10226 0x1f5c07a81110ade 0xe8c4b840f581ea)) (q (w 0x2db45f28aa90926 0x173c270843b107a 0x1d0407980de8223 0x1c8206fc43b0ec6) (w 0x51c274814d01e6 0x44c18e808c8227 0xbb4461868f0db6 0x297c33d8a128227)))))) (q (q (q (q (q (w 0x1cf43b28779015a 0x2f84126845d0226 0x239c10081f708f6 0xf741e8889b13ca) (w 0x2a1c249843b09be 0x173c53982ed01be 0x44e2708111060a 0x2b429488b90c75)) (q (w 0x1d1c3fe80d1110e 0x51e40087690f76 0x3c3b780f30029 0x2e8a00ac0130012) (w 0x14fc0a380150226 0x124c1808be111ce 0x27943c085cf150e 0x444176830501be))) (q (q (w 0x51c00a867714e6 0x124c3c08be10602 0x239c29f85cf150e 0x29cc17680df13ca) (w 0x293a00ac111060a 0x18f427440df94be 0x5614d80148223 0x10ec5b6849312e1)) (q (w 0x44e00a878709c2 0x18e4076805b11a5 0x173c5c9801f14be 0x51e18087d505da) (w 0x51c0a6c29b0f71 0x1d9c06881450226 0x9645424015802a 0xa7407d85cf05ca)))) (q (q (q (w 0x1e9c5f283a3083a 0x20f455487ab0be2 0x13845b684930b9e 0x3ee07a80150876) (w 0x288c54282ab05c9 0x1eac2f880fb052a 0x2aa4249841d0f4e 0x138421d883d16da)) (q (w 0x3ee07a80150b9e 0x44e0ed81df062d 0x13845548b510f81 0x5414e41478552) (w 0x3ec3d38b5101ea 0x84e37c855e83e7 0x18b210ec0ad0e91 0xb4e58980e90b36))) (q (q (w 0x1c82171c2bb043a 0x20c03883e3011e 0x221c09684e90092 0x190c32a86d501da) (w 0x20e0a286cf114a 0x14a40c088b90199 0xca422e880b1026 0x14fc0fb80830886)) (q (w 0x44c13c82e311ce 0x11ec07d82ed0426 0x2b43de84e102ca 0x3440a288190e92) (w 0x7cc252876b096e 0x2d42041c0f5002a 0xaec3f788e70aaa 0x2b4169808301e6))))) (q (q (q (q (w 0x12dc0f984a50e92 0x51406880fb05da 0x20e07a80150ed6 0x51c3d582951445) (w 0x10ec3d385f10df2 0x3d400a80fb0b9e 0x3cc3a440cd8106 0x33425282950fde)) (q (w 0x1dac07d82ed0106 0x543eb80f5002a 0x136c0df401581ea 0x2b6c54383a3073a) (w 0x28fc09185cf0f4e 0x15bc55240839496 0x3c19a8724819b 0x124c06680130012))) (q (q (w 0x20e00a8a3f0106 0x27c453485c915b1 0xa4c46c82bb0bee 0xc1c091883d095a) (w 0xa6c50d893a819b 0xfb427486df0c86 0x2b40a5845d074e 0x11ec25089910c56)) (q (w 0x12b45f28a73019a 0x336183883d09a6 0x1e1c540837b0f01 0x20f45f284d3019a) (w 0x264c17140cd860e 0x173c18a8a8681eb 0x7145f4884a81f7 0x3bc0cf805b00a2)))) (q (q (q (w 0x19042f6852f1262 0xf943f786670dd6 0x35c06a86810d06 0x944132845d0192) (w 0x264c10e80f5053e 0x17c415d87a705ca 0x6042e084ad0b9e 0x134c4fd85531026)) (q (w 0x1e3c07d8be5107a 0x20c00a80cd118a 0x3343de878f153e 0x3d206ac083002a) (w 0x1f5c14a87ef01ae 0x35454f883d095a 0x1e3c2e785f101f6 0x20c00a80cd0fae))) (q (q (w 0x12845e989fa81ab 0x5406680d50926 0xbdc07940158106 0x1d5c43d80348107) (w 0x1d940418742806b 0x26bc50940cd8fa6 0x3d6056888701ab 0x1d3c17b805b01bd)) (q (w 0x9340a280f50ebe 0x35407640df81ae 0x1cf402d80ad0296 0x10ec25d80df0ee2) (w 0x1de206fc0d7049a 0x117406f8883006a 0x9e422585c9019a 0x22fa01ac57f104e))))))) (q (q (q (q (q (q (w 0x34431c80f5114a 0x16c4de40cd96ce 0x1da4066874681bf 0xa4c3fe40cd8526) (w 0x12ec5d080cd01eb 0xd641380350876 0x10ec01a845d0bd1 0x23bc0c38a76806b)) (q (w 0x35c074863b0c72 0x1d0c3e580ad0296 0x285a066c24d0fa6 0x16244e786eb0a7e) (w 0xc7c133856d0d02 0x3ee2e082bb13ca 0x2b40a58bb51425 0x1b0c27c8790828f))) (q (q (w 0x290c2b58a31139e 0x153c2f888d11322 0x1d042ee853f0a02 0x59622e874f0a56) (w 0x17d42f784e71321 0x1d3c29580fb02ca 0x17040c081470e82 0x8ac52f40fb88ba)) (q (w 0x18e447788ab114a 0x52c07481658c76 0x21ec3ab84b5015a 0x33406b80fb1106) (w 0x8c2066c827049a 0x71c02c824f040e 0x21436f8a1303d2 0x18fc32188ef0cce)))) (q (q (q (w 0x3bc51280fb8c76 0x1fd425a852b00b6 0x94422588050ffe 0x6042e0814b015a) (w 0x1d1a0dfc57f0526 0x6fc07a41e98526 0x3345d0845d03d2 0xdfc149878a81eb)) (q (w 0x3d4252815505b6 0xf4c00440cd819a 0xc7c0ca858f0b12 0x145c2d589c505b2) (w 0x124c25084350a1e 0xd207ac8dd0a8e 0x1f7201ac0f5019a 0x18e422e80ed00b6))) (q (q (w 0x2fd406882f714be 0x543f684b5028a 0x15b44f28a42819b 0x67c02c85230e52) (w 0x21436f8ad305da 0x190c4528a5f06de 0x3b41ae86390c7e 0x1d1402d814b0892)) (q (w 0x35c22e88270fba 0x2fd43ec87870fce 0x171425a80cd0ece 0xd43dc87e50fda) (w 0x1a6c01ac01501ea 0x33621780ee80b3 0x3bc512825101f5 0x14ac0c085c1015a))))) (q (q (q (q (w 0x193429140f580b6 0x294c0ed856d06ce 0x3d43a484a511f2 0x201c405822300b6) (w 0x207425a878f102a 0x1fbc22e85e91026 0x1ef42bf843b00b2 0xd43eb8015006a)) (q (w 0x1662528aa0806b 0xe1207ac4350a1d 0x264c54640fb8206 0xf40ea41038e92) (w 0x8cc0d48331033a 0x293405f80bd03b6 0x2f6252828511f2 0x10d41a885d100dd))) (q (q (w 0x151c53a8a6d0ad6 0x544d58034817f 0x27e44778186833b 0x2b4531863b0c72) (w 0x9343a489930206 0x202c3a580bd096a 0x2fc409819d0f1e 0xa6c3f781b708ba)) (q (w 0xa6c3eb8035052a 0x83c3da4035806a 0x4f419b8a3a817b 0x2f405181d30872) (w 0xb6c4b680590b5a 0x220c0a3875f094a 0x16c29680d7049a 0x1482081c89307da)))) (q (q (q (w 0xd744558187976e 0x52c3da80fb0c72 0x35c12685c9015a 0x1744108419d80b6) (w 0x25b434a80590aa6 0x13f40ce875f094a 0x213c29683ed0206 0xd440e889308ba)) (q (w 0x1f4c30f80150f6e 0x1cda081c015103a 0x4f40ae8337147a 0x2f405181d30872) (w 0x117442583e500b6 0xb6c4b680590b5a 0x21fc0a3875b094a 0x1ed20cec0d7049a))) (q (q (w 0x59606b84b502ca 0x154c2bc85d10c55 0x1d6c588869500b2 0x59454480ad0e22) (w 0x117453a84fd1096 0x20643d78885033a 0xa4c400419d8f9e 0x40c3088819033a)) (q (w 0x2c144d58103806a 0x20620cec015006a 0x67430881bf8536 0x5401a8b050206) (w 0xd60bb8724802b 0x54081c29702d5 0x74e14b87bc833b 0x1dac17684b714bd)))))) (q (q (q (q (q (w 0x1eaa0f4cbd317ca 0x15dc3e08a751552 0x17c442c82d11556 0x18e40f482e10f4e) (w 0x1174405805b01da 0x10ec13c80d703a6 0x264c3c785cf09c2 0x294400a80c1052e)) (q (w 0x6744c48015052e 0xa5c40c419d802a 0x540ce86110206 0x40c14c80148207) (w 0x27941a98572802b 0x16540a04103859a 0x6764f285908283 0xb4a06dc4c101b5))) (q (q (w 0x27408241d381a2 0x4163578af6813b 0x2f405180ad0a99 0xa5c3f182930ff6) (w 0xa6c437843b0f92 0x28a408f41e9802a 0x14011853d03e7 0x10e43aa835705b6)) (q (w 0x174c2d680a3015a 0x2592103c7ab0ba2 0xa5c3f18207017a 0x210c0f4886f0f92) (w 0x1ec20f4c29b002a 0x1d5416d805904ee 0x1f8c05e80a3015a 0x5443787c9052e)))) (q (q (q (w 0x5442181e90536 0x54408801512ca 0x81e4e687b483d3 0x17041268181015a) (w 0x1fea108c7e3041f 0x3543da42138526 0xa5c10840d5815a 0x5414d886f0f92)) (q (w 0x7a425287550426 0x5440880151086 0x23742d58ac283d3 0x8462a3806f04da) (w 0x11a210ec5470ec2 0x22ac0428283033e 0x7c21d86390c7e 0x1f8c12685c90f92))) (q (q (w 0x1b45cf80da8447 0x21e44c185ad0872 0xb6c4b680590d2a 0x2b409e875514e6) (w 0x88c3da80ed0146 0x16c27f87a301ae 0x7a410987e30f92 0x1ed2036c0151086)) (q (w 0x1f2402d80d70446 0x12943aa80ad0426 0x13fc42187e300da 0x204414b801503d2) (w 0x54408829b002a 0x1b600a801f034e 0x1f240d3c29b1021 0x1b400a852b03d3))))) (q (q (q (q (w 0x14b410e88748427 0x84c43781a70f92 0x7c50c806d002a 0x287200ac45b002a) (w 0x20f45f288d90f02 0x1b63cd81890682 0x1fda109c0150d8d 0x13245d1421d8526)) (q (w 0x88c4bb89708447 0x8c600f822b8f36 0x2032119c24d1605 0x84c1188015003e) (w 0x83c3ce4231802a 0x5400f82970fbe 0x584051853c841f 0x27a43a882bb017a))) (q (q (w 0x14ac17b80830466 0x7c00a88550f8a 0x2b441587508107 0x215429580bd0146) (w 0x27a205ec01f002a 0x1dcc0ad80bd01aa 0x1f1442a824d0106 0x1f7a041c015003e)) (q (w 0x21541078083052e 0x5400f87c509c2 0x22941ae899a8107 0x67c31c85231156) (w 0x35c2e48a5901da 0x217c041880c817b 0x5400f883f0462 0x7c00a821d0426)))) (q (q (q (w 0x20e00a801f101a 0x5406ac29b1019 0x40a041c083003e 0x8440b4897707ee) (w 0x84a081c79b0a8e 0x83e00f80150456 0x108c114839506a9 0x14744fe821b0006)) (q (w 0x4e2114c4fd1222 0x2c5c26380450082 0x132c5ed422b9046 0x1c4458885530456) (w 0x103c318809c8457 0xf645ec81370272 0x127c4bb84eb07ae 0x13f4109822b091e))) (q (q (w 0x543ef824d0106 0x6441aa409d803e 0x15544dc849b14da 0x56c04e88d10e22) (w 0x8a41ae80db0ee6 0x13f414b87df01ae 0x84c081879b04f2 0x7c107885f0106)) (q (w 0x5400f821d002a 0x20e00f8015101a 0x20a04ec1cd1221 0x20e00a801f01aa) (w 0x1a2454b889d142d 0x20e424b8abb1046 0x170412681470ea2 0x234c06b853f0302))))))))) (q (q (q (q (q (q (q (q (w 0xdec14b88e70f02 0x216c294895912e2 0x20c1ba879b00da 0x5442a87c510a6) (w 0xec411406d803e 0xec2e884fa8077 0x51c3a882db02da 0xa4c3fb824d01ae)) (q (w 0x184442d82970fbe 0x20c42a806d10be 0x5400f87c510a6 0x25c450e883c8077) (w 0x184442f8be103d6 0xa5c23e892910b6 0x20c3cd803b09fa 0x203400a801f10a6))) (q (q (w 0x203414d8015003e 0x20a01dc01f002a 0x7c01d84e11246 0xb6c05b4015802a) (w 0xb6416a8b108077 0x151c037826d0b56 0x20e0a588b480db 0x2de194832b0881)) (q (w 0x2aa081c9331729 0xd7c03d40ab80a2 0x36606c8b3c80f7 0x61e1ae843f030d) (w 0x143a107c6a30cc1 0x84e20583b3075e 0x110a10ec3d9026d 0x8540ea407b80f6)))) (q (q (q (w 0x1e242d382188453 0x8660c0852b067a 0x3a2115c56b13cd 0x3a2092c1250252) (w 0x6845984129816a 0x18e1d680628463 0x2c411888e10505 0x6d2119c24d014a)) (q (w 0x93e28f851d008e 0x1234134867f0bc9 0x94616285bd0172 0xefa136c5c7155d) (w 0x178213bc5c70982 0x16ec19e897d0a56 0x23f449c8b80850b 0x242a14fc4110c82))) (q (q (w 0x2e62dd80b91526 0xb460bf833f11ed 0x16da169c5290a15 0x1cb20bac17502ee) (w 0x1f8216ac76b0286 0x20fa170c7df003e 0x2c42171c73100ae 0x1f0a172c51103f6)) (q (w 0x2c2218ac9b311b6 0x7c411431780aa 0x8fc048432990ce 0xbc34b423f880e) (w 0xbe53080e901de 0xd5e2be804716b1 0x1fda1adc2c30e99 0x4121b3c7f9003e))))) (q (q (q (q (w 0x10444b94105849a 0x295c44a436f891a 0xe164e4881c86ff 0x33c3fa805b0f75) (w 0xe8e0a280e901de 0x1f743dc891b165d 0x23aa1d6c7df131a 0x14821dfc2190b46)) (q (w 0x2a021e6c17302ee 0x1eca1e9c4d5099e 0x106c0ba43d5802a 0x5dc0b98ab687ef) (w 0xfde2e783f68817 0x15840bb81710a35 0xa4c3c7441b8a22 0x11061af8442885f))) (q (q (w 0x1c008842f0e05 0x184c1ea442f801a 0x5c40ee841a87ab 0xa5c3c341dd82ee) (w 0x2c9c46c441b8f1e 0x25cc31d847b11de 0x103c067814501d2 0x5d43b785c3016a)) (q (w 0xfdc2e789f30f36 0x184430987b70f66 0x1c1ea87010f1e 0x106c126800d0022) (w 0x2d41df4175885e 0x7c22c870087ab 0x1c008834b0f36 0x7740bb8171001a)))) (q (q (q (w 0x77633e878482ef 0xd2e0ba845f0f45 0x6041ea88f50ac5 0x5d422d87a287ef) (w 0xa4c38183f70dc6 0xa5c384829b0da6 0x1c36e834b0dc2 0x2c5a1a5c00d0022)) (q (w 0x5dc488840b06da 0x5cc006857f0696 0x4437281750f46 0xdca003c00d000e) (w 0x86c211400d97ba 0x2c2a008c5210a3a 0xa4c4fe417380b6 0x27ec19883350536))) (q (q (w 0x1c1cb83a10736 0x1ed413788ea82eb 0x68426141778822 0x36422282830502) (w 0x12142e48411045a 0x257206cc4810916 0x169406c835f0792 0x1efc282818302fa)) (q (w 0x1a4445280850dd6 0x16ec36286bb0d82 0x17541cf40d9867a 0x16742c987068437) (w 0x33c36143318b3e 0xd2e2d889ce866b 0x5d21cbc0a50c35 0x228a1cdc62b0012)))))) (q (q (q (q (q (w 0x74a0eec41103ba 0xb1405c41d3816a 0x35c57884448173 0x5444a439f8c3a) (w 0xf2642481ca8743 0x5420dc6131129 0x81e1268206885f 0x11a60ca81fd14d9)) (q (w 0x97c01284370336 0x7c4281858888fb 0x128c309889303fa 0xb14066449f892a) (w 0x127c3af80ad0296 0x5e400a8197112a 0x21b422d887904be 0x1174427805b08aa))) (q (q (w 0xb141d040cd8fa6 0x3bc31d88ef04ca 0xe8602d80ad0296 0x29d427e85031231) (w 0x129424a84a3093f 0x10d406683a10ebe 0x21b422d887902f2 0x1f4c22e884f08aa)) (q (w 0x10e420e849e819b 0x8ac206858e893f 0x28ec1ae852d1126 0x1dfc1f780d1137a) (w 0x4f40ae81550e76 0x7c40fc81fb0242 0x127c19b883b0a1a 0x16c22a886d10f2)))) (q (q (q (w 0x7c63e9845d109e 0x26d417485490a1d 0x225443c81f1069a 0x10e423a8a2883e3) (w 0x14014811f0242 0x65c0cd81df03f2 0xe843af81f113de 0x21e43e9825f02f2)) (q (w 0x21b422e884f08b6 0x33440e847d08aa 0x26ac22a886d002a 0x29b2066c85f1316) (w 0x76c2114197877a 0x7c611e89fc8337 0x7ee02d88490a31 0x8f605682c504c9))) (q (q (w 0x20ca132c2bf0461 0xab409042e98796 0x68417c42ad8232 0x169c35f42f9896e) (w 0xeac0fa43a18b42 0x10a404a804b00b6 0x3a405580ef021e 0x2bc320864b11fa)) (q (w 0x13f40f189e68097 0xf441d88a80812b 0x1bd422140ab88da 0x78e06b88a50a72) (w 0xeae1ff83f91501 0x1faa1d8c0150fc1 0x11541d843ef802a 0xfa454043b18fd6))))) (q (q (q (q (w 0xffe41e8be5099e 0x145c19b805b1069 0xa543dc87df0fba 0x11d617084590faa) (w 0x62a23ec1b70539 0x11f43dc818b89fa 0x11d413c81090df2 0xffc3f583b111ce)) (q (w 0x17dc46583b105c2 0xfb408843ff8fd6 0x20f43f483a3095a 0xa6c1a081d10ece) (w 0x1e1c1ff89f317c2 0xb8422c87dd0fbe 0x9e4084847b11ce 0xec42fb88cb08ea))) (q (q (w 0x244a088c14b0fd6 0x125c54084d50af6 0x4443a286b3125e 0x17dc3c388cb11ce) (w 0x1fac1d882e10b9e 0x125c0f58a808223 0x2a121d1c7870d2a 0x2a1c25483ff88de)) (q (w 0x87c0f282b10746 0x15541e9883d1226 0x13842e787870aa6 0xe8e3f583b105c2) (w 0x244c154821f03c9 0xfa41e942a9907a 0x239c08881f90552 0x17dc3c383a31196)))) (q (q (q (w 0x4463f583b105c2 0x444154c4570fc5 0x4463f583b105c2 0x15d41d1c4971501) (w 0x11ec2df894503a2 0x1f943ef81451226 0x27cc3b382ed0222 0xc1454383010faa)) (q (w 0xb843c083d30b9e 0x1e1c44d82d90762 0xb8415487eb0fae 0xdea088c7eb0762) (w 0x20f41e987810f0e 0x1fac1d882e10222 0x116417041118fae 0x234c3ee87eb084a))) (q (q (w 0xb8620084e285b3 0x2a3c4128337064d 0x16c3f5897b090e 0x52c4a387b905b2) (w 0x2c143a281d10afe 0x11543ef43018222 0xc061f787e10602 0x67c28289610391)) (q (w 0x148c29f84f9044a 0x7262c389cf0b1a 0x15b447c84a70745 0xeb2193c7870ad6) (w 0xd7435481c907c6 0x14fc23d893d0dd2 0x16fc27c8a9d065a 0x1f9448d898d139e))))))) (q (q (q (q (q (q (w 0x209c0b483270fbe 0xc04084810306ea 0xb643f587d700b6 0x44458289470f72) (w 0x5422b87e08207 0x40e3f581030fc6 0x16ec53c41118c26 0x27444e741c9896a)) (q (w 0xc0649b832485b3 0x482193c52d11f5 0x7f45408add0922 0x13da1d1c6990aae) (w 0x6441aa849d075e 0x180c1d1851114da 0x58408185dd1136 0x116c27e81eb08be))) (q (q (w 0x6463c38577126e 0x4741d1c0a10c61 0x7dc0f28561093a 0x64419285fb0d32) (w 0x116c04a8577126e 0x40c2ee878709fa 0x6460b0829b0bee 0x117c090802706b1)) (q (w 0xeac24e80690786 0x157430484c51502 0x17743c3896f0492 0x1aac2c040698206) (w 0x1f744c683f114fa 0x1a411d872908be 0xc9c2bf85650aea 0x1f942a0829b0f72)))) (q (q (q (w 0x58419282250206 0x64422d8ab90fbe 0x1a608887e30afe 0xd743b381430891) (w 0x274c02a84ad099a 0x15dc4c187290c16 0x1ee41928069046a 0x2fd43f080d70536)) (q (w 0x1a608887e302c2 0x1a449b85771571 0x94c11840698f0e 0x22ac50186d1046b) (w 0xf2452c86390306 0x8bc02a8143062e 0x280a117c0d70b92 0x2882124c27d046a))) (q (q (w 0x9242d2818315be 0x35c2e48a030da2 0x24420287dc8307 0x80a124c04900b6) (w 0x1274083855b000a 0x41e09081170922 0x280c0c181b90d0d 0x18e444e88ab04fa)) (q (w 0x41c05180eb0c76 0x8bc39480670492 0xc1c44d876703ce 0xbb418c831b05fa) (w 0x17743c387e70fb2 0x2fd43f080d70b92 0xa6c3dc832702c2 0x6443f285410b72))))) (q (q (q (q (w 0x40c2bf81110fc6 0x25fc2c6406980d2 0x1c942b481150b56 0x41e03487e90f0e) (w 0x80418e84730239 0xb6405583d109be 0x16343ca8a050b12 0x295c08a84fd130a)) (q (w 0x17743c387250ad2 0x1fa408387e30206 0x22f41e9406980d2 0x1e1c2b48a57022a) (w 0x1a4055c4570fc6 0x1a422b87e312aa 0x2ac4aa40698206 0x2ae08184570fc6))) (q (q (w 0x26dc06981a3120d 0x1f8a083c5990b4e 0x1ed45d741118c26 0x190c0a680ab0fc2) (w 0x40c0e888f30d8a 0x2ac3f080690e8a 0x2fd20c1c7dd0fbe 0x52c1b7819181ae)) (q (w 0x60c22f87e303a2 0x1d1408187df0b76 0x60e05587e100d2 0x60c22d81110205) (w 0x2f417682d88223 0x2fd43dc805b0ad2 0x234c05587e10536 0x116c3f1814b084a)))) (q (q (q (w 0x1fa40c180690e8a 0x40c4c080698222 0xb5c2b689848157 0x11c0064111926e) (w 0x117c27e89e70a3e 0x147c02389668307 0x2a9c19240478a3a 0x13fc14281110b4a)) (q (w 0x79c11a41a38bba 0xbb4468828104fa 0x60c23d85e48373 0x24dc1fa856d0a7e) (w 0x1f940dc83250576 0x1ed405380b30346 0x1d1414d8bf50f72 0x1c3422f87dd11e6))) (q (q (w 0x1a4432188e5113a 0x1f6444b86cf0d92 0x17142e687870fce 0x1f7c20885bb0876) (w 0x40c30687e908b6 0x2ac3f180690fda 0xa6c1d641918322 0x147c1f1840309fa)) (q (w 0x17f40cf85650b1a 0x1c6c5fa82f70bae 0x1b2c49c8691010a 0x1d9c06888970d9e) (w 0x1f7c2e285cd0322 0x40c30687e908b6 0x2ac3f180690fda 0x68e2b58a808323)))))) (q (q (q (q (q (w 0x46c023849d0922 0xbec07e893715ea 0x3ac3b380a303a2 0x225c3678643062e) (w 0x1f7c2e2827901ae 0x1e1c1a9823708b6 0x1f8c122872900aa 0x64412087b90156)) (q (w 0x1fb4081860d0fd2 0x1d9a0c8cbf500d2 0x5840ad87450df6 0x1f8c22d87df0322) (w 0x64603487ed0156 0x25aa0f3c0ab0551 0x5ba101c10300d2 0x80c3f4422f8142))) (q (q (w 0x12440d189688407 0x10fc07581d107e6 0x13dc32180850706 0x25f41f186c50d82) (w 0x14ac20884ad0f42 0x2dfa0d1c05b0fca 0x5dc453823586c2 0x68c245839317ea)) (q (w 0x1f9c3ec852b00b6 0x12fc25e81030bba 0x26343f284110fba 0x13043b3815b08be) (w 0x1f7c0f387e10322 0x1a43f6820308b6 0x5360a680ab0fc6 0x1d140e888cd11e5)))) (q (q (q (w 0x1ed413788c68347 0x4d41ae81f0846f 0x1a4445281b90f0a 0x90606b86c50d76) (w 0x27f446880e105d5 0x159c0168899000a 0x109c19b86291596 0x28c05380b30482)) (q (w 0xa6c27e8411046e 0x9060ad83f30526 0x160c49b82e50239 0x11ec0c184f70ada) (w 0x1ee40d1822f0482 0x13f414d8bf50526 0x1f743ef85bb029a 0x56c101845f08b6))) (q (q (w 0x130425e84bf0ece 0x1f842e28191095a 0x1fb405587e303ce 0x1f6408185dd00d2) (w 0x29b2034c7870fce 0xd5c1b940ab8a92 0x8c4141414d8afa 0x2afa0c8c5a7082a)) (q (w 0x135448941a3848a 0x2bba101c56f03cf 0x53c562422f89fa 0x87e10f84228483) (w 0x8e01183bb06a9 0xcf42a0862711d5 0xe5a124c89d11ca 0xbec34e42538162))))) (q (q (q (q (w 0x3aa137c153113e 0x2b43a9427d862a 0xea40fa42858fc2 0x1eba0fac42d0856) (w 0xaa60b8800715a2 0x5d437f42d78f66 0x1e00387ae82eb 0x108a175c41f127d)) (q (w 0x17ca17dc5db073a 0x86c00742fd8942 0x7c3e3421b8aea 0x6ac5aa43158f8a) (w 0x180c5ce85ef076e 0xbf218bc5530b9e 0xdc419985150356 0xc2c0c583170a4a))) (q (q (w 0xa4427e882f051e 0xbf62a985cf0366 0xc4218bc55314d5 0xc5c3c081ab03f2) (w 0xbf412c829109fa 0xbf60d98bb9001e 0xa3e2db8601051d 0x143a18bca7102e9)) (q (w 0x104405c431b86a2 0x216c448875b10d2 0x21044048732864f 0x1a0420880850f8e) (w 0x170c0e8826b11fe 0x5e43eb8327101a 0x17ec04388b7066e 0x13ac287851105ca)))) (q (q (q (w 0x794304855709de 0x16bc12c828712be 0x31438c828f0496 0x116c14a8a650666) (w 0x6cc14884fd0526 0xdc400382fd001e 0x104022803d06d6 0x2b2a01ec175062e)) (q (w 0x118414a835108d2 0xdac1b88291007a 0x2b2a01ec175062e 0x13f41a8831b1582) (w 0xf041dd8a6c82eb 0xad40f085da8497 0xd8c1078b76850f 0xa3e0568ae8841f))) (q (q (w 0x151c53682df15a1 0xb9622b885085bf 0xbf61408b770505 0x8b405380b30c39) (w 0xd601a8006862f 0x2dd2193c915000d 0x7bc0314351899a 0x3762e480dc80c7)) (q (w 0x83a0f7c5bd06b5 0x2dc3ed420f8072 0xd5e1e68a4686a7 0x61a05dc0bb05a1) (w 0x2dc03d4187887a 0x2de195819080f7 0x1ffa06cc52d01b1 0x64629a8533078e)))))))) (q (q (q (q (q (q (w 0x2e2168c0b50fd5 0x454506432b8742 0x3b40698b7e86b3 0x2dfc594435b81de) (w 0xd6c029804d0c4a 0x9342de826886b7 0x14005806086d7 0x71610481c480c3)) (q (w 0x8262de82c51191 0xa8615182a10501 0x11141e5820d0985 0x22943c28af70506) (w 0x35c2e4824d1156 0x122c24082e88547 0x10ac06e8785088a 0x18e447288ab114a))) (q (q (w 0x35c2e484110c76 0xdbe05a824d0b76 0x211447e822d0d2d 0xd8c48886830d42) (w 0x6ec1ae83cb0ac6 0xa0c3c28445033e 0x104440f88ab114a 0x14459f824d0b92)) (q (w 0x7c426836f01d6 0xe5e05a80d7108e 0x7d40dd8b890cb1 0x19ec35d85631426) (w 0x2cfc0758051072e 0x211c12680b506de 0x35c2e48411103e 0x7d600f884d0b76)))) (q (q (q (w 0x17243c282e90889 0xa5c40542e981ae 0xe860fa87dd072f 0xe843e1829b1015) (w 0x14405980ea8757 0x7d414b87dc875b 0x1c921d8c80b0f86 0xe843fa43bb8b56)) (q (w 0xa4c40543a18f86 0x228a1d0c3a10787 0x18e433d80e912a6 0x39c34143c7816a) (w 0x78c0c3878481cf 0x104447543c9914a 0xf4e49287d0879b 0x25ba1f4c52b15fd))) (q (q (w 0x117442643ef8aee 0x18e427e83c887e7 0x170c0b988811712 0x222412683f7016a) (w 0x104406b85c9106e 0xf2414b81028793 0x115c22d886b10ba 0xf4c40d845f109a)) (q (w 0x16944a743d39116 0x6041ea82190d8a 0xdcc0084219816a 0xfd60a2877c87ab) (w 0x256a11fc067047d 0x21dc53a856911be 0xd2453643f787a6 0x25bc2ea82390aae))))) (q (q (q (q (w 0x158a200c1eb0f66 0x200c3f581e30cf6 0x5e440d8293052e 0x134c11c83491596) (w 0x13f40f583f7095a 0x29d42bb884d0802 0x200a1fbc3d310ee 0xa5c16882931506)) (q (w 0x21dc25b81451036 0x14b41fb877d07a6 0x21dc53a85691122 0xc2a200c7d107a6) (w 0x40a185c5690716 0x1b3c3488af70c32 0x200c2e480d7112e 0x12b416c82ed0616))) (q (q (w 0x22444268a570ad2 0x100444085290a56 0x1f441e988770f66 0xe2e30888948207) (w 0x93444b867d1425 0xa5c3f582d101ae 0x40c44a84b50b8a 0x1f4444583d310ee)) (q (w 0x23441e342d19036 0x35c0f1854b0b0a 0x29d427e84610b96 0x12d4212843b0f66) (w 0x21cc3be82d11102 0xf4c43b8103112a 0x224440d888b0fd6 0xe2c43b42d18c32)))) (q (q (q (w 0x40c168838b87a6 0xe540018b988207 0xb4627e801113fa 0xf1e1e9861110ed) (w 0x18bc07581bb0ac5 0x225c45886cf0c86 0x172420880d7016a 0x10163e88401849a)) (q (w 0xfda213c37313f9 0x12dc3be87d10792 0x22021e4c3d310ee 0x225420283c91802) (w 0x120c1df43f78fa2 0x20cc35343bf92fa 0x23fc1a283430c4a 0x9342e484110152))) (q (q (w 0x23f401b83bf163a 0x19ec34188ef114a 0xf24440818107ee 0x225420284b3095e) (w 0x104441b8889078e 0x40c3e883d310ee 0x40e3f585c30b92 0x21dc25684b506fd)) (q (w 0x40c448840107a6 0x25a2081c7d10fd6 0x40a1a2ca091552 0x170c4b941038c32) (w 0x40c149880286ff 0x15a416c41039036 0x2b2a189c313077f 0x40a1e3c179066e)))))) (q (w 0xed411c4103924a 0x21c09c808f09a6 0xf4c43b407780ee 0x1de18380768793) (w 0x10ac20984150c51 0x1e045d243d38852 0x3f791b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,1966243),(4,119860593524869),(6,68010194884595608055971974),(7,119860593524871),(8,1144046261915730118),(9,119860593524883),(10,2072663),(15,16979255381),(16,98967322140813),(17,116561655931021),(21,13356032097),(23,6896712543703828633564471602970644),(26,2089123),(27,1030001779834429645858621652999),(29,76473450380641657678979229),(30,631421964034311501688756912260),(35,130857051799729),(37,8701440952282220894211395750723613),(39,99135754523020228232028167),(44,1139548158973976733),(46,62871559003799854343397511),(47,62871559003799854209179781),(48,109962438271113),(49,1207024624592855044),(50,9408708775685859311775),(52,12953485364),(54,9335137994716076318888),(55,1139548160853319900),(58,345764107516461582118808967110381446242440),(59,347129888856165314344138940001661251289212),(60,8338892201599882748047),(61,484618917385840316845448570179328858570756),(62,549707643026093256057979797638),(65,10330613578273650876436),(66,3481929),(74,15973785726),(75,124824616366432827151122451),(78,125907370320037),(79,100067639189659),(80,117661972979867),(84,15089819494550180372486),(85,132506520756420),(91,421969743245047415084816250992950400696324),(92,4612068869479248314397),(93,287227781813469854648137752581),(94,8781042026341879513096),(95,1139543212245557345),(96,139102516584605),(97,116560313417877),(99,7564052382712339865754),(102,139649050722388),(106,14228463700),(108,31149647596015353184555170815135480442481166180393),(109,4685864846376405737503),(110,11437373169107428777991),(111,3579060203604106616863),(115,1391629878520086536),(121,3210012722242485739549),(122,1062975421309231317),(123,10404391531424638009371),(125,31435023117833409923301384),(129,138546787311701),(130,35062058781549237465686036),(131,373829008393240583),(136,623994625993048036212234010781),(137,864796144030818462),(138,1148550409084084386),(146,1261060126694170644),(148,1261054628464951318),(149,2393557084698662332589892580884502),(153,15167725703),(160,881479806750249125659288428580),(163,30528955852337957107376150),(164,76473450488728050682052767),(166,9408924971010511978696),(178,2576128492271751832376175401181204),(179,421967749017621098016838501415330152333316),(180,9335137994715539505340),(181,139104395722933),(182,1139543210634780829),(183,5152356029419381379832756267360411),(185,10330559527381406916630),(186,567042432309113992829350510724),(187,30528587061584316315541524),(193,8781681627110238240928),(195,93700089376344875878244402),(196,9408979020801700782242),(197,139103590260905),(200,126037232120380733033979986),(202,810742502202318980),(203,125908914118852),(204,1032478869355378396349382189109),(205,1144046262788145325),(206,9335137989766461898914),(209,8892199942722308776081),(210,1324083581899038726),(211,15033770080),(213,851279296895164548),(218,819750800968704134),(220,28318746505200550665036495331992181121973519269892),(222,1148557009375207586),(223,16107511920),(224,89468849471573779221348360),(226,51513588722093454341494791137673920548),(228,314474552489432276285918461972),(232,98966516178965),(233,28412966877251568299933727),(236,37480611392548597035008028),(238,3210116313280722427957),(241,1860110897226899511),(242,102266259734690),(243,1148557009174061263),(244,15033172008),(245,17114636495),(246,1032518465439133596883513319444),(247,11363757328498919055401),(248,1017922379652071575),(249,36558191927280464109599749622318907532),(250,60449501097045838633803817),(253,30528070408617471045271574),(255,8744747577974843482260),(257,1148557009375387855),(258,4685864854622742921247),(259,287228385944257203842056486932),(260,1387177408264028189),(261,1648379043718479921),(263,2878016373708751700007),(264,1139543212245614760),(265,72543998803600184572494024),(268,454910296507981865),(269,77077839562030470518947975),(270,67103020836979225140650138),(271,1144046262788145343),(273,140204712927439),(275,169876023050248),(276,8818331890087829471368),(277,132506520772806),(278,119688268305299409180672066),(279,125908511170695),(280,2150098843603716459575852614696964),(281,540419908648873741938555603450339256508437),(282,123615875171910763841863701),(283,287229897618175675177269272596),(284,1135026966690889852),(286,1387177408263913501),(287,72845197002109746018394248),(288,1261061226876813329),(291,1031448573777313925),(292,8458074324795586113269525281054740),(293,15369609357),(295,1071980968343355560),(296,37783433354946639397535773),(297,1769950940997263366),(299,631422264494694302494345109649),(302,837769598330101906),(304,1139548160047939789),(306,170158797070203461017491916287379673071620),(310,1396185707164639263),(311,477898356109135971996419629198),(315,12618144951404469870623),(317,1026920227353051177),(318,10331077493571463594004),(319,11437512783995016241190),(322,963869286773473301),(323,76776087835077566113988807),(327,1261037034668171272),(335,71282244885533473440121005763304013844),(336,11437512783995016241174),(337,562164084371668669231604741025379937329196),(339,1270082716897075218),(340,16980418723),(342,5111711971772587458231506138464396),(346,1144046262788087982),(352,10330613578273650974737),(356,77077913330981368912666781),(359,1144046262788145329),(360,5152356033651322859877745896636584),(361,881448370989410184922258546724),(362,105563720646689),(363,15369265276),(364,140203706007649),(366,864795044452089884),(367,9335137994716143583432),(368,1139543210634641553),(369,954873081829687305),(370,123709285908564),(371,1135012671898681500),(372,6936846554941240829743176165548038),(373,1139534965237276850),(380,171519927166726102178994172085562847338535),(381,76776087835077566113726638),(382,767611684758356772547232710662),(383,869299739899117598),(384,58337681351883070110957725),(388,860288145685758111),(389,9408924955615805497506),(390,1148522919883980959),(391,76473450452703651844030626),(392,9408857393373782548642),(393,1148550408412848225),(394,1139528367697362984),(395,309517049787042102961596702726),(397,8707894651365021622478),(403,1335422),(404,9335034403677772824780),(405,4612172453921891459101),(406,139103456428220),(407,887298196832829572),(408,37178453918299661143810121),(409,981902380739747986),(410,10330613560680525324305),(416,9408979020801700765858),(418,347129889829874500438427846484205394739345),(419,1085493419445756077),(421,15973638241),(424,1148540514217484384),(425,983027758704023976658423955460),(426,954875284611965060),(427,1139543211641454780),(428,1148550410090848418),(429,123622995615123215393153056),(433,1468216364308684806),(434,812187197062818173496804843588),(435,1139528367697477686),(436,14429978708),(437,11363757332347545362452),(439,5699666615675685070299955420635177),(441,963883583378350214),(443,1144046261915467942),(444,1017922379652071571),(445,1148557006153949346),(447,27808430166953310292197396),(448,1751936540138848260),(450,139654084427873),(453,139654889177201),(456,76473450412173452610125981),(457,15053020595190753755202),(459,13423255624),(461,8855419053362740609158),(463,3813588059840161793465404684604778791772930052),(464,900812290289999944),(465,1017931177758515355),(467,981897982156275784),(469,900767759934750775),(470,1261054627659563013),(472,7379454282055679541303),(477,17114816753),(479,140203907334241),(481,13423272008),(482,7121262956101197553687),(483,15368495141),(484,16912449632),(486,12544240881519320178708),(489,6896306499370610955911931900362758),(490,76775645000615510534586502),(496,1085485721589112977),(498,1080989268317118505),(500,89464237222577361335427080),(503,1148555909729190050),(505,138552760303688),(506,1134993975838253089),(507,77078356061862833226743964),(510,72846082621492610465308804),(511,1126025815756857522),(512,3468379745757912539177),(517,14362935459),(525,1144052852273848417),(529,1144046262788145326),(531,68312204942541582675280006),(532,1531274456545656852),(535,1143983582168752215),(536,8191210140077751648279),(544,12617996332616364138518),(545,1540282755446259734),(549,1491011),(563,12544308439912179998740),(565,15385107004170954899476),(575,1067478469435760787),(600,119688342092277903713206338),(641,1085498916467212414),(652,89464237222577360865640456),(653,125909249663140),(667,1135037413527748780),(668,1860038328989442086),(669,12618144956902162350135),(670,626470203840285489743847989396),(674,421971238626495623837783361260723659489286),(680,66499000599473590939918484),(684,26297162157928486757777430),(687,9408979020254293754028),(688,1135039063399170220),(689,1387155418165714980),(691,8449626707038980866180),(724,129359564235807841105625138),(729,72846488526432772126310568),(749,1144052860663316666),(757,810742502202318983),(764,8228216247351033626654),(765,8707894651362471190696),(779,15237542059880044871702),(781,1769950938648330244),(782,1787965337157812228),(783,139650929770550),(784,15973531687),(785,14295760992),(791,3547445),(792,124258908332187),(800,3514649),(801,3547417),(804,3318043),(805,3514653),(813,1535774205734699044),(815,4828269245277626858977304419140865604953636870),(819,3481897),(821,3547433),(822,130855172825271),(823,26643038307),(824,1783483730447679532),(825,27381235811),(826,1819512527466643500),(828,8449559153044570308740),(834,1026930671908069381),(837,3449143),(840,3547447),(842,9335083946569658286237),(844,138554573168781),(845,105565197238327),(854,37886892394699288051255939255633100808),(858,14610298737421724516418),(859,126035018231867610875183154),(860,130568490055422470280331314),(862,14429978720),(863,37783433354946641343717405),(865,1261061224729329681),(867,123159531028567),(870,14362001462),(876,8228216240753963761694),(877,3514721),(883,88521356574736),(885,3481957),(887,72241656614175693541277829),(889,1144034165945630846),(891,3481969),(893,572004987136368669),(894,5132016674573996467982646822371460),(898,1008886589873487968),(901,5132016674573996467982646822371463),(903,107598382910851808959569961),(904,1139536614974521517),(907,3383679),(908,140203101970607),(913,5172564146903238229817440710402198),(914,17114734818),(927,9408924951217557463185),(950,10330568541177865740320),(960,140204712763580),(962,1540278906820018231),(966,419248647587067170928275128061873673764880),(969,619038331847659695132846284983),(972,981897982156251301),(976,257522056942897136030431387656),(978,26297162171439285639913479),(980,2878016373705731522564),(982,35666780058377317022613524),(986,10330568534580795875348),(991,107599010140684363212816420),(1016,12617964804669790674951),(1017,9371972920119111884869),(1028,12101573059248096878609),(1035,1026940575633997924),(1040,7932964712101116821534),(1041,981901280825409620),(1044,99136086640987943144554504),(1046,3394583752916426997780),(1048,3394583752916426981384),(1050,436895897662758920),(1054,140204712902846),(1068,9335043392732535292066),(1075,981902380337037398),(1081,4685864854622742945823),(1086,140201021530278),(1091,1261037034802487318),(1095,132505581248678),(1099,12618104422856248696854),(1101,1148524020670759074),(1102,3416421),(1104,1540284404713701407),(1105,1387155418501275701),(1106,3383639),(1107,257517825333530544712203034632),(1108,1481735960290443286),(1109,3383607),(1110,2547993),(1111,35665599322623819349409812),(1112,28412966863738020437475350),(1113,131401304367238),(1116,126034501659974902867107860),(1117,292182262238213492791027351569),(1118,132507124736176),(1120,11437512784544503603222),(1122,140204713017564),(1123,12544308438262644121620),(1127,123159531086023),(1128,869299742987010207),(1130,10920981438529343397926),(1131,12885590088),(1133,109960826789897),(1134,9335137994716076212392),(1135,1148555358832697503),(1136,1787965339640979460),(1137,2548021),(1138,3416405),(1139,140204713017532),(1140,981897982156128310),(1141,12544240880419607224340),(1142,1139531116677685405),(1143,3416373),(1144,9335178533710396670133),(1148,9335137989765186732189),(1150,3514709),(1151,25692699239112873404039188),(1152,131957302001805),(1153,9335052421375286984858),(1154,1076480171736342663),(1156,703187724824897537175839735820),(1158,1080973870255317064),(1159,257522055762161382530610438152),(1160,15369552038),(1161,140204713033950),(1163,124809201172684),(1164,9298240002969432588484),(1166,9408839372378203242655),(1167,139653077254228),(1168,117111410917448),(1171,131948912312404),(1172,9335137994714801143976),(1173,1139536614974398628),(1174,11437512784544503603238),(1175,1139514621251829917),(1178,1126024165750956215),(1179,869298643609600157),(1180,3514711),(1184,12544222866021097578525),(1185,100066162040855),(1186,287229897544285106193853308948),(1188,1384500),(1189,1144031961485680726),(1190,1026930679088848965),(1192,14362681430),(1195,106115086336040),(1197,138554572800097),(1204,9298244511516996534476),(1206,1139540462392582301),(1207,1148555905367113890),(1208,1148557007965921442),(1209,35062243352584859074871316),(1210,3514697),(1212,1144014369299636278),(1214,12544240884268099321929),(1218,9298244511516996272300),(1219,99135754568059523376398344),(1220,17047134334),(1221,17046683700),(1223,12101573063096723341353),(1225,105563586043937),(1226,102266125492391),(1227,125908376952965),(1228,12101573072442572193833),(1229,846844682976043694842144284694),(1230,900811739527299112),(1231,66195625320336024197562508),(1232,1387155418031472676),(1233,99136086627470547662479430),(1234,4685855830930679398431),(1235,954875284611965077),(1236,4685909890619016650783),(1237,17047036030),(1238,17046683688),(1239,2531609),(1240,169876694138888),(1241,92368641007625),(1244,1139536614974136484),(1245,8338811132400355319845),(1246,436896997308620808),(1248,140204713033918),(1249,9334921792243591536797),(1251,1080981566836711510),(1252,131954281275489),(1253,11363649245956488470569),(1255,15973761121),(1256,140203706310846),(1258,99136086640974748669059080),(1260,9372026932528314458153),(1261,1261048030589878294),(1262,9408924975956904779938),(1263,9298239956233342033961),(1264,6494006103054195196039),(1265,841834288699143239014478413833),(1266,1139516821281816738),(1267,15973785798),(1269,1148548761762971814),(1270,9298185943824139460677),(1273,1148557007630377119),(1274,1261038134381240328),(1275,869283245211238428),(1277,119860593524928),(1278,1017922379652071558),(1279,15385039450176544382996),(1280,869283249304879120),(1281,11437512784544503578655),(1282,9408708775685859303581),(1283,465525886210949823445525536671426889138180),(1285,15101067348),(1286,140203907481776),(1287,8265145769249180598430),(1288,626470505075494616231021109393),(1289,11363649242107862130708),(1290,140203907596478),(1295,19948973304261589440970756),(1299,140203907399846),(1301,7121262964898364047376),(1302,11437512780695877238815),(1303,72845418376549429549342860),(1305,15237542093418975084594),(1306,132506319249583),(1307,1080980467325083732),(1308,9408924967160811716770),(1312,8412679160296561352741),(1313,8892199942722308792465),(1314,1004420928095387807),(1316,1013415480079400988),(1322,29961965646353279914391515904291907012083186728964),(1323,140203907596385),(1324,2287643984012358369288),(1325,1022439175633813654),(1327,1860038328989499447),(1328,1531279404817883141),(1330,17114710242),(1331,1080956277935054888),(1333,15839568036),(1334,15839568068),(1335,118208774864936),(1336,125907370434695),(1338,15973785697),(1341,8191322758106854899809),(1343,12544240884268099248148),(1346,137454323122354),(1349,436895897662758934),(1351,1531277205324726301),(1352,8855432568010047725680),(1354,9408839372927153725590),(1356,140204511731934),(1357,1148548761964372158),(1366,1008926177124515936),(1368,140202632405182),(1369,75566313316602463133253778),(1370,8302034753246813757597),(1374,12618104422856517148694),(1379,72846599242907868252831904),(1380,76473265962750964663812252),(1381,15369535652),(1382,1261061224729313297),(1383,139653077254216),(1386,954848888547090453),(1387,1139536614974202029),(1390,8449626715836416032917),(1394,102763306875732796166021140),(1395,9408974517204422099116),(1397,72241656614175693541277830),(1398,1017931176953036934),(1401,93696437024583479422476329),(1403,1396163717401862197),(1404,8707894651364618895560),(1405,15973761063),(1408,15973761159),(1411,1396149973036613663),(1414,35666780058377316351508488),(1416,8707894651362471149736),(1418,819750800968704151),(1419,123708884181126),(1420,1932097569207517201),(1421,107598678058756990325727277),(1423,6936682918229545033761),(1425,11363649245956354228265),(1426,1396220893684228149),(1429,11363757363134139375652),(1435,32038674249289998237229062),(1439,1261055727171174407),(1442,1013431426019229853),(1446,77077913398555156613161122),(1454,981897982156013608),(1456,819754093932625941),(1463,1139532215585603741),(1464,1148540514217754783),(1468,107603142224867673034735652),(1470,1139548706112372898),(1471,1842018981268070406),(1475,132506319184038),(1476,51676131947705964794414211336941781012),(1477,9408857413164991791263),(1478,37782510914158511813476372),(1479,1017931176953036937),(1480,1013431426018943123),(1483,110513133191222),(1484,623994323798635252136325742724),(1486,1148557008100360354),(1490,8265145769249046364316),(1491,1135039062526124128),(1493,9335183037306198368418),(1498,169876694155284),(1499,11437733491712570310678),(1501,38085074311364760010285086),(1504,100062001168438),(1506,131956495745096),(1507,311998672742772290377899892766),(1508,8117288054694178029629),(1510,3689794707390111727620),(1520,9408979014204631015586),(1521,77078356178959722744389794),(1529,58337607564905675761123487),(1530,12952453172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8643f08297101d 0x8041e08536880b 0xf061af89868403 0x172445588a51335) (w 0x1a603487d6887b 0x16da0a6c1eb0299 0x17221fc0a1013e 0x149202ec245080e)) (q (w 0xa841634449976e 0x1a4433581c48543 0x280c3ba41c58342 0xb1e19282ed060e) (w 0x219a1acc40306b1 0x219a201c48f0936 0x2142234c4c50992 0x13f41a34405880a))) (q (q (w 0x11be2ea8608868f 0x11d626b84d1102d 0x2e2223ec4950aa1 0x120e2e18af701ae) (w 0x169427c85690891 0x11263df85091032 0x1f441f685410b01 0x217224fc7cf0f96)) (q (w 0x1a2254c86b0206 0xbe414144bb852e 0x2bdc45181ef0392 0x9342e480d70802) (w 0xa6c3e782931002 0x10ac36286910c5e 0x7c0818411090a 0x21a442d85c3016a)))) (q (q (q (w 0x21d4442845908ba 0x130e242842a85f3 0x12ec4258bc505f1 0x28cc0928bba85f3) (w 0xb0c0e48283088a 0xdac06b85c915ee 0x1a442088485049a 0x2294362862f0c86)) (q (w 0x170c05a8ae50d76 0x183c50688048393 0x2b343958a2b080e 0x1b1432181c90f76) (w 0x131e05a85c315ca 0x101c1928b4d0b1d 0x2b1c30344cb848a 0x144c2a585ab1136))) (q (q (w 0x15441883370a2e 0x1e7c2658733029e 0x29044a5829b0f8e 0xdac2b182bb02f2) (w 0x132e14d8485016a 0x183c15d82c710d9 0x101c2c7853f0bca 0x1ccc2cc859f048a)) (q (w 0x23f438a8acd0856 0x1a0c31788ab0c82 0x1b3412684cb0cf6 0xa6c24284c70f8e) (w 0xb1e05a85c30526 0xd044e08ac711cd 0x1e7c43681898312 0x1dd450887328683))))) (q (q (q (q (w 0x22ac320826d159a 0x29042b1867b0d06 0x7c3cf80b5061e 0x12403a8732861f) (w 0x3bc56680c90eea 0x52c3208129134a 0xb6c13487530d06 0xaec18f831913ca)) (q (w 0x1e7c1a085f7061e 0xd9c00f8315049a 0x170c05a82c70952 0x1d6149829b09c2) (w 0x214430780150951 0x45c0338730858f 0x1d4407886c30146 0x3cc095864101d2))) (q (q (w 0x1dcc3478145096e 0xbb444d830715ee 0xa6c3e2879b077e 0x3c62e480d7049a) (w 0x217c0788319077d 0x1d442887f7058e 0x7bc3c640758526 0x19ac31786c30396)) (q (w 0x117403a40f18c86 0x237a03ac4bb05f2 0x116403a40f389b2 0x44618f811080eb) (w 0x20fc095c4551081 0xc7e2c285fa8397 0xa3a1a0c5690129 0x2112147c209135e)))) (q (q (q (w 0x4b225bc84f0682 0x21c52b8071095a 0x1dc40338145019e 0x1e5c17683071136) (w 0xeec3034071848a 0x15a40248071010f 0x1dc40a289f480e3 0x15a40388087060e)) (q (w 0x210436c82c880e3 0x1e5c19a82c10ee2 0x2c1c3b84087909e 0x8c4192873f05da) (w 0x2cac15d80a50162 0x1a2c5918a1303de 0x1c4327865111de 0x207c043872f048a))) (q (q (w 0x213c2de824d108e 0x283c0ff40718302 0x162422a806507a2 0x4545738a0d14ae) (w 0x20fc15d80a30ad2 0x23bc2b18b231426 0x1e5c27080710c76 0x13fc42785dd049a)) (q (w 0x1b6452b40658302 0x51c06b80cf1082 0x213c25b80650e9e 0x1fd412687c30c1e) (w 0x12ec03a82f90526 0x52c02540658536 0xb6c451874f0d06 0x1b40b4847b0576)))))) (q (q (q (q (q (w 0x20fc2e187c309fe 0x12e00a884108aa 0x17f414088e10961 0x10ac17683430b3e) (w 0x11ec1928a610852 0x15942b6819d13ca 0x12e4274406d8b8e 0x1d3c0a58487005e)) (q (w 0xe9c2c688ed07c6 0x1cbc170806d07c2 0x1b6c1368acd0ee2 0x22ac38b864111fa) (w 0x2114509867b0d06 0x20fc2e180b50096 0x934423881f08aa 0x1f0c3cb8189109e))) (q (q (w 0x213414d80151082 0xbe414987f500ca 0x1a0a017c0750976 0x2d4509872f1632) (w 0xbc41f8845048a 0x5442084550096 0x194426829b0f86 0x1d414987f5049a)) (q (w 0x1f1a017c2f90976 0x1cd2032c7c508aa 0x1ddc0a18049047e 0xb2451c876d01d6) (w 0x2e4256836f0eaa 0x35c208840110ee 0x1f244308189016a 0x1e8c438887910a6)))) (q (q (q (w 0x93414d845f08b2 0x210414d83a080db 0x1b441f884308ae 0xbe4017892100db) (w 0xbc036845d0976 0x1fd2036c4bb05f2 0x1e2c1ac40718526 0x1c430f82930ff6)) (q (w 0x1b601782f900da 0x1d60178293172d 0x195c38280930c35 0x914203805d00be) (w 0x3ac02a873502a2 0x1d541d6876d167e 0x1ddc43b80b906de 0x21cc05a801f0822))) (q (q (w 0x1174430885301ae 0x117c43887c908b2 0xa4c2258075049a 0x12ec17c802f0536) (w 0xa6c1d8405d80da 0x116c22b883f1082 0xbe017805d1086 0x17e3e181810479)) (q (w 0xbe02e802f00e1 0xefc50684f51085 0x17c471826c80bb 0x5840ad874f0ee2) (w 0x174427860f1086 0x39a02ec29b108a 0x236c0568209019e 0x56c0b1874f0ee2))))) (q (q (q (q (w 0x17e126813d02c2 0x9340568bb50411 0xb040e5406d819e 0xd0442740758252) (w 0x1d431c88ab04da 0x1b43a7815d0e5e 0xa3a036c13d019e 0x5643a7872f11b6)) (q (w 0x210c036877102aa 0x1fd4126805d00be 0x1f0c1498323063a 0x211202ec02f0536) (w 0x12c02fc63b13fe 0x210c39780ad159a 0x5540ad81590e9e 0x174426824d0f86))) (q (q (w 0x4a2036c02f0536 0x20fc02580b500be 0x1f0c22b84551086 0x33c00a8841049a) (w 0xa6c09e806d0ee2 0x12e02e884d005e 0x284c23d85a706fd 0x4a431d88ef03da)) (q (w 0x12c038405d816a 0x21b418788608097 0x1e7c0de845f0642 0x109400f8367062a) (w 0x214202fc29308b2 0x116402f845d002a 0x1eec0e487c480bf 0x1caa036c7c90f8e)))) (q (q (q (w 0x190c4a18acd02b2 0x2b9420886c506fe 0x4f405a81c9090a 0xd0442f40718b7a) (w 0x117414980710c1e 0x1fec1b7876c80eb 0x4f403a885310e2 0x1d622f845d0526)) (q (w 0x8c40aa8a2d0ee9 0x5fc3a98599082a 0x8240f7842b057e 0x2394455836b0ac6) (w 0x16f431d863911de 0x21e05a824d10ca 0x33c39981590ee9 0x121404380e9159a))) (q (q (w 0x1fe44288861016a 0x1164254806d00ea 0x112c09e845d08be 0x130440240758526) (w 0x12340c889f706de 0x1eb4074837f0c76 0x97c09e80b50822 0xbdc0824087878a)) (q (w 0x1d443b980ad058a 0x1fdc42f816102b6 0x21e2de808710a6 0x21c03882c710bd) (w 0x17c03a4087805e 0x218203ac02f0096 0x9b43ba815b0c1e 0x15a418e89d08127))))))) (q (q (q (q (q (q (w 0x22ac049886d0e4a 0x214412689a10cf6 0xdba049c7f91482 0x16f4208876d1466) (w 0x214a073c5c9049a 0x1e6c42f8359077e 0x1db40738638825b 0x214c160873081cf)) (q (w 0x8243a8816102ba 0x57612686390cf6 0xbb409685f7010d 0x39c0ae88ab15ee) (w 0x12a4049813d0b92 0xbc03a804b00be 0x5842468746810f 0x1c41e287fb06fe))) (q (q (w 0x21c3fb80b50822 0x17c09e84a90126 0x116403a802f0096 0x5843a140718096) (w 0x1f1c208806d0172 0x1b63dd824d0f8a 0x17c03887d108b2 0x11aa017c02f0096)) (q (w 0x4a45c6863b0b4e 0xa4c017405f816a 0x12ec14d804b08ba 0x12e22c8868805f) (w 0x4c2038c02f05f1 0x2b5203ac13507ba 0x7ca043c06903a2 0x11dc15b843908fe)))) (q (q (q (w 0x1fd2049c11f0b5a 0x149c42082950756 0x4a60058b1681cf 0x654096c29b0fdd) (w 0x2b2c0fe8275004a 0xdca0aec43714da 0x143c4fe83d70712 0x76c0fe800b049e)) (q (w 0x13f40128195018a 0xe241bc80c482c7 0x58c5658add004e 0x9e0ae84fd025a) (w 0x9c0b4c2970fdd 0x4f406340278876 0x143c19b83551062 0x6540d5805b03fa))) (q (q (w 0x2643f7829b0f76 0x9424280c3018a 0x1fd456e87fb04ea 0x9c3fc845908ae) (w 0x13f4051815d0fee 0x14441a68560804f 0x2660ca84fd1596 0x30e22a80150ff1)) (q (w 0x784062c25d05d5 0x27f446782b511d2 0x13f437e80050006 0x76c58840c786ce) (w 0x31c1ca85530846 0x125c5d240c789fa 0xdec41e878111d2 0x1e2c0f58be112e2))))) (q (q (q (q (w 0x62616f88dc82bb 0xa6c14b815d018e 0x30c27e89cf09c2 0x2eac16f806e818f) (w 0x31c3f7415d8316 0x67616f8210818f 0x72e22e845906cd 0x1fec22d845706cd)) (q (w 0x1632063c1cb018e 0x12443a341cb808e 0xef42b586bf11d2 0x13c42d981cb0a7e) (w 0x58408d41d189fa 0x23a43a382cb0202 0x152c2a486bf03ca 0xff2080c78b0a7e))) (q (q (w 0x14442c781ed8052 0x15b418f81010a1e 0x744013845f0ad6 0x20142e6829717ea) (w 0x1fe420884fd0e4a 0x200c22d87f708ae 0x13d40e54101818e 0x744080818303e7)) (q (w 0x17343f7829717ea 0x200c27e8725100a 0x115c3fc8411018e 0x4063fd845b0fee) (w 0xd5428881931621 0xdcc1ca89190ac2 0x147c28e81db0362 0x197a0c9c4fd049e)))) (q (q (q (w 0x1b14472859b006e 0xcdc0bc842d11fe 0xde208850f0a22 0xb2c23b85770bb5) (w 0x464090843f126e 0x1a64195874702c2 0x2d8414e80370a7e 0x1e2c27e816900d2)) (q (w 0x1fe420885bb0ffe 0x2004296805b0fee 0x4040c98bc10f76 0x1fec22d845f08ae) (w 0x9e0638803004e 0x744ea80910e55 0xd54042833703ee 0xef436089190ac2))) (q (q (w 0x2d8401b88c70d32 0x1fdc2dd87ff00d2 0x2004296805b1006 0x13cc278816908f6) (w 0x1eec3fc84fd004e 0x117c22b81011782 0x4b406387fb08b6 0xd043098800803b)) (q (w 0x7406388030bee 0xebc2c78422804f 0xa40ed8355072a 0xa628785fb1622) (w 0x31c401802712f1 0x1c9440e401d803a 0x9e2ee860f12b6 0xcdc1ae89bb0381)))))) (q (q (q (q (q (w 0x199c04288291332 0x20840a280ef0c7e 0x67440c852d0c22 0x202c406805b016a) (w 0x54366845908aa 0x13f43de80271036 0xa4c14a829100d2 0x15845884037803a)) (q (w 0xa4414a8188818f 0x26cc46d899c8203 0xe5400183d482d3 0x2b2c48c81fd032a) (w 0x21e20c4c4fd14da 0xa4c35e41b1974e 0x7461a780088383 0x70600e80370381))) (q (q (w 0x18ec477823d0e91 0x7fe034808701de 0xccc2ed82890b6d 0xd54063800503be) (w 0x2c5c0c48395073a 0x1474148845b08be 0x2e9c27e851f0366 0xf5c58b41b3812a)) (q (w 0xccc1448a84847b 0x2e640ef800505f6 0x6bc1ca839d018e 0xa4427e85210022) (w 0x31a0d7c45f08b6 0xad40ed8b110772 0x13f422f8189035e 0x6260d981b10522)))) (q (q (q (w 0xf20d7c2931021 0x2c0018b990732 0x13f453281eb047a 0x11ba01ec45f08b6) (w 0x245cc41b1898a 0x21c0af87308367 0x25d40778809016a 0x14b40e386690c82)) (q (w 0x202c09e806900b6 0x5e427b88190f7a 0x144419b83b7075e 0x18244b785570a1e) (w 0x71e22f845b000e 0x5e416a816903fd 0x22408c83b90a22 0x14030809b0cf2))) (q (q (w 0x16dc03f80a10666 0x13ac2ff84ef099a 0x6cc12581c709da 0x67c144828b0362) (w 0x117c01e852114e2 0x299438c81af08b6 0x70427e818903d6 0xa4401b82930792)) (q (w 0x54407403d803a 0xa4c0e0803d00c3 0x3d4080403d803a 0x13f42a382111252) (w 0xa4c311407f8522 0x13042e28b0c8113 0x203c068805b016a 0x2034405881d0ed6))))) (q (q (q (q (w 0x8aa04dc0690f7a 0xab45a284eb043a 0xcac3a48a4901fa 0x1a4406880f0822) (w 0x17643c940a18246 0x26c18480a081eb 0x794408845f08ae 0x152c0b88021004a)) (q (w 0x29b456585670a7e 0x28d439282930522 0x22403f83c909fa 0x14440f685b28137) (w 0x13d42c181828143 0x3d207ec45709e2 0xf6c29080090516 0x13dc0c1800d05ce))) (q (q (w 0xc14884fd055a 0x203c26081d28013 0x55c406881d0ed6 0x4f403482bb05ce) (w 0x203c37d8748801b 0xa3409d880d0ed6 0x15ac1ec851f012a 0x176415981d10456)) (q (w 0x244207ac4fd0746 0xccc145839d162e 0x47c07a8a850572 0x1c9400484ef001a) (w 0x9644d3802300fe 0x15241aa8003000a 0x152c0f283a301fa 0x102c51a82910142)))) (q (q (q (w 0x2627e845708be 0x45a006c5d907fd 0xccc2558935055e 0xe8c00484f3001a) (w 0x269c1aa8259000a 0x2842a5854903ca 0x117c22b80230816 0x1fc27e8a350522)) (q (w 0xa4c044809b1022 0xa5401b801d007a 0x6a443e4009803a 0x7614a812c801b) (w 0x200422d86130ff5 0xdc0618802806f 0xf600a8802806f 0x9ec3fd84570ff1))) (q (q (w 0x1eec3fa821900d2 0x1fdc004801d0ffa 0x1fe3fc8459006e 0x22600f86130205) (w 0x26e3dd82191781 0x26c050cbf50fdd 0xdc3fb807f0112 0x7440080090ffa)) (q (w 0x1fe1498812806f 0xdc10c845f0785 0x22414987bc8113 0x2400e803700fe) (w 0x1fe01b82931416 0xdc03f829100d1 0x1d4400f875280ff 0x26e10c88408113)))))))) (q (q (q (q (q (q (q (w 0x30e18a886310a2 0x204c40682191015 0x3f622d885a81eb 0xb62025c04b1095) (w 0x544ad41018cda 0xdc14986cd0233 0x5a622c880a825b 0x1ef4409880d0432)) (q (w 0xa4c00e800902e3 0x4b401b829100d2 0x284a096c12d08aa 0x184420d41899362) (w 0x1df40a289da8363 0x5143b841b3909a 0x24a02ec21900ba 0x1644b6853d1202))) (q (q (w 0x21ac14282db094a 0x166051880f10a2 0x210a049c0150361 0x115442941c188b2) (w 0x1fc09681ae838f 0x6bc3fd4037806e 0x26e04d886280ff 0x15fc14e8219005d)) (q (w 0x213a096c069036e 0x1f4c44181af8432 0x1c942b489d083a3 0xa5c09687ba83a7) (w 0x3d43de412d8536 0x7b610c877081eb 0x1a422d800901e9 0xa54149807f0522)))) (q (q (q (w 0x1d920ffc07f08be 0x8463bc81ed83da 0x4b63fb812d0fdd 0x1ff403f803708b6) (w 0x1a203fc1ff0012 0x1b1c3fe821904f6 0x2403f84e10fee 0x18840fd41ff86ea)) (q (w 0x5144de80d106ba 0xefc14e805b05fe 0x1ff401b88050ad2 0x1fc12f81b70012) (w 0x1fe2068c07f0c1e 0x2840ff80d108aa 0x1fba050c7ef12ae 0xdc050857f00e2))) (q (q (w 0x73c45e403d807a 0x115409640a18a46 0x243fe803d0ff2 0x129c411403d806e) (w 0x115407a40d1892e 0x7414880690012 0x2102096c03d0526 0x1b320ffc84d002a)) (q (w 0x4b440d821d802a 0x12a2096c03d0526 0x4b422e8459043a 0x1b3422a8170825b) (w 0x1a4149801d0012 0x4b2004c03d0522 0x1daa0b8c07f0c1e 0x1fc01b881d0626))))) (q (q (q (q (w 0xf41498171007a 0xd7406f880a82e3 0x15a41df81010616 0x1fc193881d0f7a) (w 0xf401b8293003a 0x4b430781710012 0x724081400980fe 0xde4a4801d803e)) (q (w 0xf2c0c382550f51 0x78c59f83ad0f0a 0x1b1435d8643114a 0x9e42258b89085a) (w 0x40c2dd84110b92 0x25201ec0d7003e 0xcdc3f980ab0a06 0x122c24082a280ff))) (q (q (w 0x81c11b863902f6 0x104413c844b02e6 0x35c00f81030b76 0x21e456780ab816a) (w 0x1a4436888d003a 0x244d587d31312 0x37e1aa8566803b 0x2c7c21441018006)) (q (w 0x1aa432188e501de 0x27f41ae83830d62 0x8c1dc80df0006 0x2b2c2888add066e) (w 0x82415d81790ebe 0x2d402d88a30ac6 0x97c427842504f2 0x13f400481b7049a)))) (q (q (q (w 0x45a081c1af1106 0x12143188831027a 0x152c43c841f03ca 0xee422b856d0a06) (w 0x2b7444983370046 0x1d7c2968acb0a22 0x82408182bb02f2 0x2d402d88a30ac6)) (q (w 0x213c00e84250f6e 0x25427e8009049a 0x10a2081c1af1106 0x4b65658337016a) (w 0x3fc49b8025022d 0x1fc3bf875f0ace 0x207409e814b066e 0x5cc0778429019e))) (q (q (w 0x4b401080b500b6 0x115c2b68879090a 0x97c427801d0f6e 0x25427e8009036e) (w 0x23f432081af1106 0x1602012c1030d06 0x22c4ec873b07e2 0xecc56581950036)) (q (w 0x2c44125853f0772 0x76c10a8221018e 0x224c16882b50a5a 0x40c34086f7004a) (w 0x220c27e80950aca 0x2413c85dd035e 0x6dc12f884f084a 0x9600280c48037)))))) (q (q (q (q (q (w 0x2c442a986fd0de6 0x13f40ed81e10af2 0x27f41ca870a80ff 0x31627e82b50846) (w 0x9e404a807f033a 0x74400e84250012 0x97c0db801b112a 0x7422c898b135a)) (q (w 0x6c22e885e8037 0x1fe2578abc803b 0x21e207fc01b123d 0x24e44980ff0126) (w 0x76c2b68a751309 0x9340e280f081ff 0xf9c1cf40f18b7a 0x1bb402783870282))) (q (q (w 0x2c407886b10d9e 0x14ac0c08207014a 0x16c2e482790896 0x276a027c5bd01ae) (w 0xc940f1813d0c72 0x11e415882ab095a 0x7942ec86310b6e 0xc7c00480d701fe)) (q (w 0x14441a6854b0a06 0x13c44184fd012a 0x21e421b84330fa6 0x5422d829b112a) (w 0x24c2bf829700d2 0x33444687b70012 0x74427801b10be 0x21b2049c81d066e)))) (q (q (q (w 0x6c42f809308aa 0x24e00d885f086a 0x115443c842f10d9 0x40e00d885f08b6) (w 0x50419d87a5073d 0x93413c844b009e 0x81c05880a50146 0x3c437686cf0b82)) (q (w 0x172402d81810a56 0x53c45d404f81ae 0x295439d84af082e 0x140c4b483e307f6) (w 0x13c24a84a30de6 0x2c407886b10782 0x81c44a875f014a 0x6042e48015028e))) (q (q (w 0x16c06b824d0b82 0x116c034886d10f2 0x40c449829708aa 0x112c14d87d30a56) (w 0x217c446800904f2 0x2b2c441801d109e 0x207400d80cd0126 0x7601982e88037)) (q (w 0x295c12188bd16e1 0x110450340338ad2 0x1cb401981188127 0x44c4c240338036) (w 0x5342b483bf0486 0x1cb4019801512b6 0x6c21d800904f2 0x1a459283be8067))))) (q (q (q (q (w 0x2400a829912b6 0xcc12086391156 0x6c00480d71016 0xdd401b88d68067) (w 0x9a2019c0090066 0x1a0c57b8283178e 0x93406b85c90d1e 0x4bc08f40378b7a)) (q (w 0x1ae251806b0242 0x65a019c29b0065 0x10fc09d40cd876e 0x40e307801a81e3) (w 0x17c4227800d125d 0x20f2006c5cf173a 0x45e26782eb0562 0x4b62e9825b1509))) (q (q (w 0x26540f282290a3d 0x2a411683d2825f 0x23940cc86730cde 0x2a62dd82790896) (w 0x50627e831f008d 0x9e40e584f10305 0x20620b8c4fd0012 0x108c12741978c1a)) (q (w 0x6be2ba8a9a8333 0x7162ba83cf13d5 0x244c5ce857516dd 0x112c16182648397) (w 0x85613381d184f2 0x1c210ec60f1035 0xe640ba42298c26 0x77c12e81758436)))) (q (q (q (w 0x7ac2bc80c48457 0x22ca062c00904f2 0x4e448e83250476 0x4e649b830702aa) (w 0x23e4196802b170d 0x17ea015c2db06ae 0x23740cd41f783ee 0x884046419b9622)) (q (w 0x1f1a046c2cf0846 0x22ec396422184f6 0x4f452484c11016 0x3e007839a8477) (w 0x8f624e8b910922 0x3a11fc40510c5 0x1bbc5cc400f8026 0x1f2a009c4fd0326))) (q (q (w 0x9561f287cf0a4e 0x8da12cc27515b9 0x5c212dc0af091a 0x13f4004827903e6) (w 0x99627e851a83e7 0x2a141f7828705a1 0xccc132818f04e2 0x2c20580130732)) (q (w 0x9e427e829915d6 0x9cc2fa418f8012 0x9a649585530936 0x17c42bc85d10651) (w 0x179c559427590b2 0x9c41398275091e 0x9a41aa8acb14da 0x2c001818f15ae))))))) (q (q (q (q (q (q (w 0x13f4004827915d6 0x203a0c7c2990816 0xd12134c80d003e 0xc5c4be4273880e) (w 0xd841af8411079a 0x5dc11a86ac84eb 0xd0438f88130a56 0x9e4225801b0c2a)) (q (w 0x2406b85c90afe 0xfac1c9423580b6 0x225c13b84bd02a2 0x190c45287a101da) (w 0x1b1435d8657045a 0x9d430d8b7f0c3a 0x2cc053835f06c2 0x14ac0bb86ad015e))) (q (q (w 0x172413c844b1026 0x54602d881501ae 0x2d1408d815f0475 0xe8c12d874905ba) (w 0x9642b5856d03ca 0x54427e834703e6 0x1ef422f880b046a 0x35c208878f1022)) (q (w 0xa64004843b0b92 0x46e40685bb00d2 0x5464088457101d 0x5ac1e4411b8236) (w 0x79a08dc0690236 0x63c04a415f8aea 0x17940be82a0831f 0x1bac38983310892)))) (q (q (q (w 0x23f406c86930d22 0x9d41c086c50d82 0x2cc053835d06c2 0x16c0bb88a7015e) (w 0x202c409894d0a82 0x112c1f288151032 0x104406b85c904f2 0x2422f818f0b76)) (q (w 0x1ef40cb801b0876 0x20340a8801f0792 0x204408d80690532 0x29e03482970c46) (w 0x304057c4bb12b5 0x29c270843b08c2 0x6a059c06906ea 0x30405983bf043a))) (q (q (w 0x138421d84610976 0x2ce0348375014e 0x12cc1af88a90781 0x29c25d821c81b3) (w 0x12ec08dc06902d6 0x29c25d89c882ef 0x17dc0bb838482fb 0x29a0bbc4bb014e)) (q (w 0x2dbc34a40af815e 0x29d40f58577015e 0x29c03487bd04f6 0x6c01a84bb0166) (w 0x5dc00d83bf02ee 0x2be0348299014e 0x1ef2059c17d0035 0x1a4230843b04f6))))) (q (q (q (q (w 0x25241ba80a709c2 0x3044ad41778976 0x29c0348a7502ee 0x72c4ad40c18976) (w 0x1c25d80a70c06 0x1e05980c1015e 0x297c1ae84ad13d5 0x296431c819f087a)) (q (w 0x2ce02d80d713b6 0x30625d89490f79 0x2dc439682571179 0x2cc0a2814f0ed6) (w 0xd042b480c104f6 0x1a42fb803514ae 0x12ec05782ed014e 0x872057c0070012))) (q (q (w 0x46c00d40c182d6 0x1e25d8007015e 0x297c2b484b50035 0x2be0538009017a) (w 0xbb41df80c10035 0x18e402d8069015e 0x12ec003899313b6 0x46400480d7014e)) (q (w 0x12ec3de80a70976 0x27ea057c4bb101e 0x154c175838503d6 0x9c40d827102d6) (w 0x29b427e80a700d2 0x203441a83371596 0x1a402d827b0e92 0x10ec05384bb000e)))) (q (q (q (w 0x12ec3de80af08aa 0x235a003c0690532 0x29ba057c00700e2 0x29c034822104f6) (w 0x15b45be40bd800e 0x29d416b834711e2 0x12c14c80bd09fa 0x29c03485dd003e)) (q (w 0x213200fc0af000e 0x1cb205ec4a908b2 0x297c31c82c104e6 0xefc52b82ed095a) (w 0x183c00d83410ad2 0x116440789490f7a 0x2f43c788191016 0x1c40578425003e))) (q (q (w 0x1c05384e10012 0x4aa00fc0a70c26 0x11643e340a788ba 0x116442840af8f86) (w 0xe5a060c0a7107e 0x466003806908b2 0x1a408c829704d1 0x1c00f8425017a)) (q (w 0x541f9885c80d3 0x7c00380690182 0x7e1f980bc800f 0x13e43758b7911cd) (w 0x273c340829d0632 0x218c5208a130a52 0x54004824d04f2 0x270453a800704be)))))) (q (q (q (q (q (w 0x176067805c80d3 0x136436c83e5108a 0x29d4489806908b2 0x3042e180b50012) (w 0x54057857f0036 0x1740f64069800e 0x1744f980f480bb 0x1762bf83e5108a)) (q (w 0x2f8c2368781001d 0x17414e897106f6 0x29c004827908b2 0x15fc2e780350182) (w 0x1c12f8015015e 0x52c4a2877480bb 0x11bc04488df05da 0x1e04007849708da))) (q (q (w 0xa744b8837b08f6 0x9e4034857500ba 0x170c05a80a70012 0x1c12f80150182) (w 0x15fc00d85cf006a 0x17c4236800e80bb 0x182034c5cf0f02 0x17602e829b02d2)) (q (w 0x113c26780a1074d 0x203c2b484590406 0x1c40258a57053a 0x54004827900ba) (w 0x12e00d800704be 0x17740ff845f10c1 0x115c0e0405d802a 0x12e025805d0113)))) (q (q (q (w 0x202a053ca5b139d 0xbe22c857f005e 0x1bf2057c00504b9 0xbc4864025804a) (w 0x115c22c88430096 0x1dd41768430805f 0x934136892d0506 0x184403840bd8b8e)) (q (w 0x12c017805d101e 0x544e3402f802a 0x1760a581888097 0xec060c2850ea6) (w 0xa6c3e3805b0096 0x218c3cf8009049a 0x1184003825f002a 0x203c017837509c2))) (q (q (w 0x54004826d0eea 0xa6c0a8403b800e 0x12e430845b0186 0x5401783750076) (w 0xdd4025403b800e 0x12e0038015005e 0xa1402c84a50055 0x18414d87c71426)) (q (w 0x12c2708461084a 0x93401d868911de 0xbc1ba85dd0012 0x97c00a88630f3e) (w 0x304430403b800e 0x30c24c84a500b6 0x93414d89710f8e 0x1e7c01783750012))))) (q (q (q (q (w 0x1c12f801510c6 0x54407803b0036 0x2e742a984688077 0x972025c79f118a) (w 0x2a1400882ab0252 0x1744238806f0be2 0x13bc0c183db0652 0x12c27e800904f2)) (q (w 0xec017837508c2 0x166003825f002a 0x4ec455826d0ee9 0x2c04020867b043e) (w 0xaec58b88a3008a 0x1bc21f85f10022 0x2413c83290ba2 0x12c00d885109fa))) (q (q (w 0xec017837508c2 0x164003825f002a 0xf5c57d80bc8083 0xf7c05e404587b2) (w 0x114488851d033e 0xaec451867b1156 0x2413c843f0be2 0x97c00a885109fa)) (q (w 0x56c3ba4061800e 0x6a409e829d134a 0x7942bc851f0306 0x16402080610ba6) (w 0x21443cf800904f2 0x12c00d84fd0e22 0xec017837508c2 0x106003825f002a)))) (q (q (q (w 0x1042a989511621 0x97c00a84fd0e22 0x2be2020c03b000e 0x734062404b89fa) (w 0x22ac02289110a3a 0x240bc85630cf6 0x97c00a885109fa 0x1d43ba4045800e)) (q (w 0x2a14136825d0562 0x1b1419980e10d22 0xd5421480050006 0x10fc0228acb066e) (w 0x88c00d804b0bce 0x13cc16f840309d6 0x10423d848f0936 0x9e44288461016a))) (q (q (w 0x1c12f80150012 0xec27e802f06ea 0x7342f581b48083 0x1161eb85791222) (w 0x29b456588670aaa 0x9e421a84930942 0x116c4308a750012 0x1c12f80150082)) (q (w 0x9e402240598076 0x116003825f0012 0x13f40018997084d 0x154c155821a80c3) (w 0x108c4628b9d00d2 0x1be27e871103ca 0x1d620e85d11509 0x1d418d855310cd))))))))) (q (q (q (q (q (q (q (q (w 0x2c03781e104ba 0x1840ca81cd15da 0x2413c8711008a 0x1c12f80150f3e) (w 0x29d4017837509fa 0xec22d8861017e 0x11602c80150082 0x6b4042898f0f8d)) (q (w 0x4b405e832f0d1a 0x24440f2819f0c62 0xf5c1ef85790036 0x1e7c00481eb07b6) (w 0x2fc43483ed14ea 0x5422d8861005e 0x13f44dc8247000e 0x1145658433066e))) (q (q (w 0x17c2037c0410076 0x2c407825d059a 0x540048279084e 0x13f41ba800704be) (w 0xaac0348422817b 0x2e3c097406983c2 0x240c05e8069132a 0x219c2e88075013e)) (q (w 0x2b2c4dc843300de 0x2fc02c804504ca 0x10422d886114ea 0x9e43cf803b09fa) (w 0x1c12f80150012 0x244201dc02f06ea 0x1bf42278555132a 0xdd41cc89030096)))) (q (q (q (w 0x13f401d8455005e 0x974002809f0b6a 0x2413c800704be 0x104130800e8083) (w 0x26a440640418b5e 0xa6c1c240458ed6 0x3c2a988c50336 0x1c12f804105d6)) (q (w 0x10601d84fd14ea 0x12e24b84a7001d 0xa6c0c583110709 0x2202cc2a909fa) (w 0x1a6003825f0d36 0x179c37e80af1509 0x76c2268b110aa6 0x2413c84230022))) (q (q (w 0xbc1ba800704be 0x4627e803b08aa 0x173c5f1837b07ed 0x12c02c80690022) (w 0xec22a84570082 0x672008ca750552 0x1154017837502ba 0x69a020c2a90076)) (q (w 0xec22b80410022 0x96012800e8023 0xedc0ed88c50331 0x942a98a6d1622) (w 0x97c00482790022 0x11540178375000e 0x4602084fd0076 0x154c2118117001d))))) (q (q (q (q (w 0x2413c8b11049e 0x77c27e800704be 0x29d4408402583c2 0x13f422b81170846) (w 0x44012829b03c2 0x4b202cc03b0082 0x29b40c6832f0842 0x164007855304ca)) (q (w 0xec0088025045e 0x2042008c0410552 0x31414d81eb070a 0x13f422b88cf0a3a) (w 0x1154020802f06ea 0xec008800704be 0x115c51b88528023 0x11a012c03b08aa))) (q (q (w 0xc9441184f90ad6 0x5b458d88ed02aa 0x9fc0ec877305da 0x24b405680870576) (w 0x284c4e58af304da 0x198c477889d1156 0x14ac14e85190cca 0x97c13c81b700b6)) (q (w 0x215c2e385dd049a 0x35403240418b82 0x1c00a80090082 0x11540088855005e) (w 0xea020c0250076 0x344015404786d2 0x1743a840598f36 0x1f1402d8059010e)))) (q (q (q (w 0x67c44780470536 0x214c42a80250082 0x24003824d04be 0xec22a8457005e) (w 0x52452140258022 0x228c17082bb1592 0x1b144d9862f048a 0x29fc0f68783106a)) (q (w 0x2d41ba8219067a 0x1512020c4870212 0x105408388a3057a 0x2394455826b1282) (w 0x3bc31d863911de 0x10443d87cb00b6 0x9e4225814b134a 0x1062e180b5049a))) (q (q (w 0x11d44e18b1508a5 0x233c447856b0696 0x1de40b688ed102e 0x115c00482790eae) (w 0xa6c008803b08aa 0x1c9c0a78830808f 0x2d7423d83e11366 0x1d0c476816d0056)) (q (w 0x86419e81ed0f06 0x2402089a9008e 0x115422b802f06ea 0x9405a80110076) (w 0x1f22015c29b000e 0xac43780418432 0x115c01780070536 0xae01280110076)))))) (q (q (q (q (q (w 0x752023c4a70721 0x27ec0bc841f14f6 0x90c170826b148a 0x1b14396862f07c2) (w 0x2a3c064804900ae 0x2d41268a8b106a 0xa7419e88110b86 0x94015825f04f2)) (q (w 0x1c017803b08ae 0x15ac05340598012 0x115c52289fb119e 0x1904120405d88aa) (w 0x67c39682830d1e 0x17444783e10192 0x1d24476804713f6 0xec017824d0f1e))) (q (q (w 0x97c0048279053a 0x20440228059000e 0x171c01d845508ae 0x204c00380090056) (w 0x1f3a015c0110056 0xa6c308887f0432 0x4401780071392 0x7a2015c02b004a)) (q (w 0xac022c86f0432 0x115c0178007004a 0xba012c0110076 0xec0088457008a) (w 0xf2c274402b800e 0x149c35283651346 0x264c40c835b07da 0x27cc26c8b6f14ae)))) (q (q (q (w 0x5400482790896 0xec012801b02be 0x2143628643067a 0x29fc47286d70d82) (w 0x1c05a802b08f6 0x33c4434015805e 0x44c14d81ed0e86 0x2e9452b883d0abe)) (q (w 0x115422b837504f2 0x2410c80110076 0x29fc36286430f02 0x1c05a802b08f6) (w 0x173c2f88015005e 0x12a00ac0250036 0x17c400a8b6f037a 0x6c0af85cf006a))) (q (q (w 0x3200ac03b004a 0x2a3c53f874908f6 0x228c3de868311fa 0xcf400a82bb06f6) (w 0xec01780090432 0x2d4012801b006a 0x204a006c02b000e 0xdec409401592e2)) (q (w 0x1de44f98812808b 0x20f40a582ed128a 0x205c24b84cf0eae 0x5423d80450f02) (w 0x2d42e1802b001a 0xd40088009000e 0xec012801b02be 0x5602d8188801b))))) (q (q (q (q (w 0x54015c0d50f89 0x34404387510296 0xbc004824d04be 0x214c012801b02be) (w 0x44006885508ae 0x46003803b08aa 0x3400889711019 0x1154012801b006a)) (q (w 0x38c141400d8076 0x198c47788ab1426 0x16c12685190cca 0x561138a128023) (w 0xa0c012c8ad02e5 0x112c338823111c2 0x210a017c24d04f2 0x9b201dc86f0082))) (q (q (w 0x2042012c0cf004a 0xc459b40418c1e 0x23040758a13041a 0x1b3c34886430c5e) (w 0x111c2ac82c3057e 0x35c05a841103ba 0x21c443788530b92 0x78a022c24d10c2)) (q (w 0x228c33d88ab030e 0xba2023c24d03ba 0x21c447f842b0752 0x72420880dd08ce) (w 0x2d42de824d0802 0x23f433d88a51156 0x203a025c5630d06 0x12c02cc8610452)))) (q (q (q (w 0x7c22c845f0012 0x1c0c08375001a 0x2c4028801480bb 0x214c11488d680a3) (w 0x7c22e845f00ba 0x41202ec375001a 0x1a2412986b70bbe 0xd8c27c82810d3e)) (q (w 0xd741e58521041e 0x9e42258447088a 0x3400f85bd049a 0x17240cf800706ea) (w 0x2cda032c00901ae 0x9ac1b58185057e 0xbf4106865d04a6 0x1b3c348862f15ee))) (q (q (w 0x93413c844b00ca 0xdd4006801f0b7a 0x35c2e4805d000e 0x183c01940698012) (w 0x1140e4806f8f8a 0x7c22c845d08be 0x13fc0038375001a 0x215a022c00900ba)) (q (w 0x19403486c90322 0x9e42e480450072 0x1174003825f0012 0x117c02c406580ba) (w 0xdd4006801f08b2 0x3ac245801c80b3 0x2d421584670322 0x17242de825f04f2))))))) (q (q (q (q (q (q (w 0xca00ec8e501ae 0x7442987c5096a 0x1a2434786411272 0x11403282831162) (w 0x93402c85c901ae 0x117422f8009000e 0x1741ba800d003e 0x1160378852803b)) (q (w 0x17400e80590822 0x3400f845d08be 0x117c022401d86ea 0xdd4006801f08ba) (w 0x1140e481e8808b 0x3400f845f0012 0x164022c00706ea 0x13f419b803c80bb))) (q (q (w 0x5e4438886f1596 0x1c05a804b0392 0x3400f845f0012 0x16402e801d06ea) (w 0x23c1378772807b 0x1cc409e814511ae 0x1a3c32082c101d2 0x7c40cf803f0506)) (q (w 0xe241c7891113fa 0x1c1268279071a 0x172402e81b706ea 0x1e6c004805901ae) (w 0x13f43a8845f10a6 0x7422e803d10aa 0x190427280e880cb 0x9ac33d868303c6)))) (q (q (q (w 0x9340328acb02f2 0xdd4006801f0b7a 0x2402c80d7000e 0x215427e845f10a6) (w 0x19600e845d007a 0x6c0a985770e45 0x110c29d8773095a 0x2402c80d71142)) (q (w 0x214c53a87510f36 0x117401e885508be 0x8541414069803a 0x16f412686910c5e) (w 0xc344b780f080df 0x12b400d88b30aee 0x110c29d80690ee6 0x3844fe835d1142))) (q (q (w 0x9e40ca80050006 0x1e6c0db845904be 0x13f422f885314ea 0x1bc367801d10aa) (w 0x19405280b102f2 0x35c22e803d10ae 0x7c02e80590b92 0x240038375001a)) (q (w 0x9741ff811e800b 0x27f42ea800b087e 0x7ac1a483890f32 0x7f40fc801b14da) (w 0x84002860f03be 0x7c22c825f04f2 0x1740db8375001a 0x214c27e87510012))))) (q (q (q (q (w 0x117401e885508be 0x1c03280a3003a 0x1a640fb808a800b 0x1cc400d8341018e) (w 0x1a3c32082c10c1e 0x27f40cf803f0506 0xe341c4838f1222 0x1456582650a22)) (q (w 0xf4429885509fa 0x6dc02c85c901ae 0x93412f827900ba 0x117422f8009000e) (w 0x741ba800d003e 0x214c0dd804a800b 0x114041828301d6 0x117422f85c901ae))) (q (q (w 0x190433d88ab015a 0x93400282090d06 0x1c1ba800d003e 0x202a002c0590012) (w 0x18c02b801d80e2 0x18cc15385e50c26 0x5c00083810c8e 0x42c06780cb01a6)) (q (w 0x1c5407780e91212 0x1a0c31786410c96 0x16f410482c50912 0x2412682790896) (w 0x52c00380ad000a 0x7f45c5801a8003 0x29b456584b1095a 0x2384274877d09fa)))) (q (q (q (w 0x33c44083370672 0x29fc214805306fa 0x23f436d80ef01d2 0x2413c844b0c82) (w 0x2224002884d0f66 0xa6c3e84017801a 0x14426805b003f 0x2b2c4f64021801a)) (q (w 0x5e40108835066e 0x5c34185631036 0x52c000885d090e 0x2b4002800d0012) (w 0xb944294017800e 0xee22b803a8043 0x24b40d281b70136 0x43407c81d7054a))) (q (q (w 0x18d4322865d00c6 0x29b434288e10c36 0x104c19b82510a7e 0x2e421485990b3e) (w 0x32c0698021091a 0x112c14780eb019e 0xb14056800504f2 0x192c320867b1156)) (q (w 0xf24104868311fa 0x1c126800d002e 0x287c496403d8012 0x18c0eb82a500aa) (w 0x43c31a864501f2 0x34c07288e10216 0x2b413c844b019e 0x192c33d88ab058a)))))) (q (q (q (q (q (w 0x11612682090d06 0x16c422854100e1 0x2534018820d143e 0x29b402282831182) (w 0xcdc00c82510a7e 0x16642cf8413082a 0x112c24680b90852 0x22ac056800504f2)) (q (w 0x82434188fd0cf6 0x840048007049a 0x3400b83c9007a 0x116c22a8860802f) (w 0x44354019802e 0x5c22a8019001a 0x66006881a802f 0x144268219003d))) (q (q (w 0x220400c800d000e 0x6622a800d10ba 0x113c10f816f0269 0xb44467844d08a2) (w 0x7dc192401f89fa 0x1364183891d126e 0xa6c00f80218aee 0x97c004827902aa)) (q (w 0x343d98005000e 0xf1c4c7403189fa 0x23bc04287d10ac6 0x3a431d863f0536) (w 0xc43be80cf028a 0x1384004857f07da 0x217405a8005109a 0x29d422a8007001a)))) (q (q (q (w 0xa453540318032 0xc94468854b0053 0x26a418f877d02aa 0x15b400d829b126e) (w 0x2401888910e4a 0x143d9800704be 0x13f4006845510ba 0x1d7440d801914ea)) (q (w 0x84c0464019801a 0xf627e80268063 0x135426780a1122d 0x6c2b48a57089e) (w 0x3d44ad860f004e 0x340038425007a 0x5c1b48019000a 0x5602d8014804f))) (q (q (w 0x540fd80a503a1 0xf612680cf028a 0x18ec01e88ef1395 0x10540bd802e807b) (w 0x17c17782f30b32 0x33c0a2894512e6 0xbe24280b50b7a 0x130c15f8599016d)) (q (w 0x239445588a303de 0x5cc31d863911de 0x11605a85bd049a 0x10a2025c2110ee5) (w 0x2d4342817f0cb6 0x156081801880a7 0x2a5422983710271 0x13640aa85ad0c16))))) (q (q (q (q (w 0x1de406480f3060e 0x934029802f008a 0x211401a8009000e 0x116242887b000a) (w 0x1d5c022829b0f95 0x15422a801910aa 0x2804373873c808b 0x3a407780cf00ae)) (q (w 0x159424f4053827a 0xc943058255044a 0x3418384d903a6 0x20b202bc29b000a) (w 0x15c0f680cf028a 0xdac15d80530536 0x1b04321862f0dee 0x121419e8a7f0d8a))) (q (q (w 0x640048007016a 0x15e0228055000a 0x115402b829b0f89 0x15c14d87c280af) (w 0xf44ed4057800a 0x934067814500a2 0x166309885a807b 0x12c2fc8307142a)) (q (w 0x8a410c8857007a 0x17dc0228057036e 0x64004800700aa 0x82022c00508aa) (w 0x55427e800704be 0x1c12f80288043 0x68a014c4fd000a 0x15b42a5893711a2)))) (q (q (q (w 0x1a641b6803080ab 0x2413c805505a2 0x55427e8005001a 0x2fca018c0210052) (w 0x1562b6854b126e 0x183c00d834100b1 0x15e02284550032 0x514017833f1059)) (q (w 0x2d43bd8885019e 0x1c943ad8021090a 0x15c3098103006a 0x640038009036e) (w 0xbe0228a7509fa 0xbc00c829b14cd 0xbc3928102805f 0x8a402284fd0032))) (q (q (w 0x6600b8019004e 0xa6c00380050075 0x158c1e38382804f 0x18ec31f88ef010a) (w 0x93a017c0070012 0x4d403e83030062 0xc627e800904f2 0x8627e802114c9)) (q (w 0xee05d8bcd0d71 0xa400f858500a9 0x1c12f800904f2 0x7e0108005001a) (w 0x2c041b6844f0061 0x103c0b7801f13ce 0x6c2e385cd0076 0x32c06987770042)))))))) (q (q (q (w 0x5cc02980c9019e 0x112c341862f0c82 0x24126825f04f2 0x109400683c90b7a) (w 0x1f243d184fd09fe 0x2d4044829b0eaa 0x267a00fc027000e 0x14b443a402182aa)) (q (w 0x5cc00d8341005e 0x843bb80cf004a 0x27f41ae836d155a 0x99401180df0006) (w 0x5e415d8add1596 0x16c00f85631146 0x2413c87550f92 0x224212800504be))) (w 0xa6c01384fd000e 0x1f88ae 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389402653),(2,201),(3,52),(4,54),(6,253),(7,131956026753228),(8,292184377341767376143764471841),(9,5111761500557977263643011455565992),(10,30528070408622419048841236),(11,704541),(12,14429200470),(13,2080894),(14,13422690376),(15,968380029199884316),(17,116561655931021),(20,9372022479513135513768),(21,14227767336),(25,92917189058647),(26,2089123),(27,8681183309035657821822893972242452),(30,2535563674273743246024384264347679),(32,123158188253309),(35,8338320181217569726517),(37,68916594038333410862604318),(39,2453371913186444511628536590872410309574172713),(40,3726481021160122400773),(48,69218899338781051690860677),(53,527424421231330254857652379796),(54,4340960600095500639903213433561128),(55,589389831088086351172990111941535461425156),(59,347129888856165314344138940001661251289212),(60,8338892201599882748047),(61,484618917385840316845448570179328858570756),(63,12618104424505784590358),(67,116560313417749),(73,465525886210949823445525527662577896833028),(74,15973785726),(75,124824616366432827151122451),(76,623994323798576687746836136068),(78,125907370320037),(80,1085498365838934185),(84,38091780385588968790168711301945731456472478818310),(85,262472305758287684308461592617),(89,631421354331873276321260183584),(92,4612068869479248314397),(102,15369740493),(108,31435650370187261385031688),(109,4685864846376405737503),(110,11437373169107428777991),(115,64684910808182611147268181),(122,8412670170696607137845),(123,10404391531424638009371),(125,31435023117833409923301384),(126,131956495745108),(127,1135039609061105761),(128,567044850123850723992247009415),(136,76171218993291996607824029),(137,864796144030818462),(138,1148550409084084386),(146,1261060126694170644),(153,15167725703),(160,8892362067910310895784),(163,30528955852337957107376150),(166,1148550411500306632),(177,567041223346292789916999131285),(178,2576128492271751832376175401181204),(179,421967749017621098016838501415330152333316),(183,5152356029419381379832756267360411),(184,8892402626148500684960),(186,347127729590962719611235383567677024952452),(201,5111761503278613769109735686455464),(202,810742502202318980),(203,131954281275517),(213,851279296895164548),(215,140202833731774),(216,139654889087073),(217,693322591705857941982692057110),(218,819750800968704134),(220,28318746505200550665036495331992181121973519269892),(223,16107511920),(226,1148539964797608102),(227,123159731503188),(228,4612122915425703354421),(232,2535563662182935433296210846433284),(233,17114734782),(241,1860110897226899511),(244,15033172008),(245,17114636495),(247,11363757328498919055401),(248,1017922379652071575),(250,60449501097045838633803817),(251,8449626698242686558376),(253,30528070408617471045271574),(256,138554371768461),(258,4685864854622742921247),(259,287228385944257203842056486932),(260,1387177408264028189),(261,1648379043718479921),(268,454910296507981865),(275,169876023050248),(277,23295347595748692779460528832367791583209152635012),(281,540419908648873741938555603450339256508437),(283,287229897618175675177269272596),(284,1135026966690889852),(286,1080987620459790493),(287,8412679184485817327657),(292,8458074324795586113269525281054740),(293,15369609357),(295,1071980968343355560),(297,1769950940997263366),(298,8855464086058063175753),(302,837769598330101906),(306,15369609380),(310,1396185707164639263),(318,10331077493571463594004),(335,71282244885533473440121005763304013844),(361,881448370989410184922258546724),(369,954873081829687305),(384,58337681351883070110957725),(409,981902380739747986),(424,1148540514217484384),(425,983027758704023976658423955460),(437,11363757332347545362452),(441,963883583378350214),(443,1144046261915467942),(453,139654889177201),(479,140203907334241),(484,16912449632),(500,89464237222577361335427080),(506,1134993975838253089),(517,14362935459),(531,68312204942541582675280006),(545,1540282755446259734),(549,1491011),(574,66196547783641049131622548),(577,19608263120859801332292529906728214548),(596,138552828133500),(668,1860038328989442086),(669,12618144956902162350135),(724,129359564235807841105625138),(779,15237542059880044871702),(782,1787965337157812228),(800,3514649),(801,3547417),(804,3318043),(819,3481897),(824,1783483730447679532),(826,1819512527466643500),(840,3547447),(858,14610298737421724516418),(859,126035018231867610875183154),(860,130568490055422470280331314),(865,1261061224729329681),(903,107598382910851808959569961),(914,17114734818),(978,26297162171439285639913479),(986,10330568534580795875348),(1016,12617964804669790674951),(1099,12618104422856248696854),(1102,3416421),(1105,1387155418501275701),(1106,3383639),(1109,3383607),(1110,2547993),(1111,35665599322623819349409812),(1116,126034501659974902867107860),(1118,132507124736176),(1128,869299742987010207),(1130,10920981438529343397926),(1138,3416405),(1141,12544240880419607224340),(1143,3416373),(1150,3514709),(1154,1076480171736342663),(1159,257522055762161382530610438152),(1160,15369552038),(1163,124809201172684),(1171,131948912312404),(1179,869298643609600157),(1180,3514711),(1218,9298244511516996272300),(1239,2531609),(1241,92368641007625),(1253,11363649245956488470569),(1262,9408924975956904779938),(1263,9298239956233342033961),(1264,6494006103054195196039),(1265,841834288699143239014478413833),(1267,15973785798),(1275,869283245211238428),(1278,1017922379652071558),(1282,9408708775685859303581),(1287,8265145769249180598430),(1299,140203907399846),(1303,72845418376549429549342860),(1313,8892199942722308792465),(1322,29961965646353279914391515904291907012083186728964),(1323,140203907596385),(1324,2287643984012358369288),(1333,15839568036),(1334,15839568068),(1338,15973785697),(1346,137454323122354),(1352,8855432568010047725680),(1356,140204511731934),(1366,1008926177124515936),(1368,140202632405182),(1370,8302034753246813757597),(1381,15369535652),(1397,72241656614175693541277830),(1398,1017931176953036934),(1403,1396163717401862197),(1435,32038674249289998237229062),(1475,132506319184038),(1476,51676131947705964794414211336941781012),(1508,8117288054694178029629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x204400f8457038d 0x6600b801908ae 0x116c11f829b0f8d 0x7e00280191082) (w 0x58c00181ab0241 0x1274132824b15d6 0x2413c80130326 0x14006800704be)) (q (w 0x5c00c875302c2 0x7c14d84fd08b6 0x2bac2a481008043 0x534012c1710052) (w 0x7c27e829b0042 0x2413c816108b6 0x1d4c002800704be 0x6440780170032))) (q (q (w 0x21a40a6801a802f 0x21ac00286130c1e 0x6400b8861001a 0x1dd401e87c6803f) (w 0x203c1df83070536 0x184c30788690036 0x3443580070012 0x210400b886110ca)) (q (w 0x6400f8863000a 0x18e401c8616802f 0x34c02680ed01f6 0xddc1eb81748033) (w 0x77c12e81db1222 0x97c00680030132 0x14575800b000e 0x9e427e80170876)))) (q (q (q (w 0x26bc1b5401f8012 0x49c07b402181d2 0x59c1a98419012e 0x8cc324820702fe) (w 0x9e422586710cea 0xa0c0d08af7114a 0x93406b85c91156 0x2b41138208804f)) (q (w 0x2cdc0168aec8053 0xb0c15f82f3033e 0x11c24180370506 0x203405a829f1712) (w 0x93413c844b08b6 0x35c2e4843b000a 0x1c2de8009002e 0x7d422d883e805b))) (q (q (w 0x210c405829b0f86 0x5c0028009000e 0x2cdc141402f8c26 0xbbc17982c31156) (w 0x6445780210c72 0x2041f8814304fa 0x1d9439387cd049a 0x22e443d80268033)) (q (w 0xb0c15f85e30032 0x18ec31c88ef06d6 0xa42de85c904fa 0x6612680d71366) (w 0x296405a81430e61 0xfe40cf89b30032 0x95426480d7038a 0xc1c02582ed0afe))))) (q (q (q (q (w 0x93a00cc0f5035e 0x3d430283050b56 0x7ac2648575035e 0x24002800704f2) (w 0xc622d860d0036 0x2413c80cd0025 0x5c21d8005001a 0x215400a87c48073)) (q (w 0x8dc05c87428077 0x21c01c803b0822 0x97c23d8031047a 0x15fc00480d7049a) (w 0x5c01780070b7a 0x21ec055403188b6 0x49444b40398432 0x18ec364803715ee))) (q (q (w 0xde124829f0d12 0xec01c87cb0f9a 0x172412682790896 0x2f2201cc5bd01ae) (w 0x119400785e5076a 0x641af8a5508c6 0x168c55a844707c6 0x1ec28384ad0b3a)) (q (w 0x1ac436786ed0e2a 0x150402d818100de 0x21543e2885702c2 0x2d405280b1010e) (w 0x95407a80390146 0x172412f82790896 0x184c2de857f01ae 0x81c036400f8c1a)))) (q (q (q (w 0x17fc55a84f7010e 0x29b412e8905150a 0x6540fe833303be 0x994005800302f2) (w 0x4c213829d0732 0x3c27e809503d6 0x2412f82790062 0x5c21d8005001a)) (q (w 0x6c00385bd0afe 0x3e22d802f0c1a 0x13f414d88150059 0xda009c1b709fe) (w 0x204c40a80b501ce 0x10ec13c844b101a 0x18342de80d70b92 0xb1409f80208033))) (q (q (w 0x97c04387510ee6 0x4c14d80188043 0x14003845b001e 0x5c017860d0012) (w 0x4e00881fa801f 0x1ad423285e503a2 0x1e94223861d06be 0x141c19d859d0b46)) (q (w 0x1bb438a807b0e1e 0x604052806f0d9e 0x112c2a0801500a2 0x35c2e4824d04f2) (w 0x8aa00cc52d0b7a 0x18421380990016 0x13f404a800b83d6 0x2ac429801910de)))))) (q (q (q (q (q (w 0x21c4408829b0f92 0x183400d802f001e 0x1c12f82790c26 0x10ec002800d0012) (w 0x1da007c57f002e 0x6cc4ef81b102b2 0x7dc333864111aa 0xa0c04c868d0d1e)) (q (w 0x10c01f80030266 0x7c575881b033e 0x93412f8279036e 0x2406b85c9000e) (w 0x12a4002884d0afe 0x29d427e80170876 0xe006800f0792 0x1f4400cc6110065))) (q (q (w 0x3c1e480170006 0x641e44003801a 0x6600b800d001e 0x7e006800f0715) (w 0xcec354889d05a5 0x187435a8a550a86 0x22ac45280dd00fe 0xfb42e482790896)) (q (w 0x6ca016c52701b2 0x272c11282bb140a 0x18e4331867b07d2 0x2943ae801f005a) (w 0x1440c081471036 0x643e8805b002a 0x222400188810b82 0x93400783c9109a)))) (q (q (q (w 0x35c002800d000e 0x2ca001c009002e 0xbb418387d107ea 0x15a41df8033053a) (w 0x1c12f82790bee 0x21341e480170012 0x340018891000a 0x6cc456826c801f)) (q (w 0x15ac11c40198efa 0x4441d2852308fa 0x13f40cf809306ba 0x78c29c807f0a76) (w 0x172413c844b114a 0x12a444487b301ae 0x7e0aa84b50876 0x1ac0338a2f0471))) (q (q (w 0x24dc521847d11a2 0x1b0c39c824501fe 0x640aa801f0c72 0x28c05880ad0eba) (w 0x206c14d87d102ca 0x12a4448800f0036 0xf243d9884d1112 0x10ec002800d000e)) (q (w 0xc004801701ae 0x111a00cc60f001f 0x1b2447e80eb13c6 0x1ae435b85a90c86) (w 0x116c42b80b50822 0x1724126853310e2 0x3c2de800901ae 0x2b2a00fc017000e))))) (q (q (q (q (w 0x8040398373013a 0x244047856b0046 0x90c204858d0b1e 0x1400687c505c6) (w 0x12422d80170876 0xbd41618b368047 0x2bdc14188a305e2 0x8c14f868f0d06)) (q (w 0x3ac074804d027a 0x93413c844b0f6a 0x16f400480d70b92 0x6400f8017000e) (w 0x8a016c00f0b9a 0x21c0ab80b500b6 0x8e22d800704be 0x89445581b90649))) (q (q (w 0x14ac4e5890f0cf6 0x9e422588550222 0x9e427e8024805f 0x14003825f0012) (w 0x9622d80170876 0x215401781d10021 0x203414d87c5004a 0x21c0ab802301da)) (q (w 0xb405a80a50162 0x1724006800704be 0x6400f800901ae 0x102c007801b0b9a) (w 0x116c00b843b000a 0x16f40f780268047 0x2a2012c24d0412 0x23ac44b87f1097e)))) (q (q (q (w 0x9401580b50822 0x22ac4528af705e2 0x18ec31c88ef11ca 0x1724003845b0046) (w 0x6400f800901ae 0x5c007801b0b9a 0x5c05581e88047 0x173400f80070012)) (q (w 0x1e449b4025801e 0x23440b78325026e 0x504535854b0866 0x5e44378acb09fa) (w 0x97c13c82671396 0x16f40068009049a 0x142058007001e 0xa6c3e480170876))) (q (q (w 0x93a013c01b0032 0x1ac1818aad0ad6 0x89427e832511a2 0x11f400881c310de) (w 0x9e415d826303a2 0x29405187c900b6 0xfc09840118162 0x234448881f113fa)) (q (w 0x10cc2a5835d02de 0x2b2c53584fd0886 0x9c0bc886f095a 0x3b400882671396) (w 0x199c320893901d6 0x1a24346868f11de 0x1724006825f04f2 0x10ec002840b0b7a))))))) (q (q (q (q (q (w 0x27dc3aa802510a6 0xa6c3e4805b0052 0x8c020824d01ae 0x5c00785cd003e) (w 0x640918009000e 0x2e1c18040118036 0x243a012c4fd0282 0xc9405281d1044a)) (q (w 0x444295801500a2 0xbb40cf802510de 0x27dc0088af70506 0x1f2402d80290eaa) (w 0x9e401180410536 0x34003824d04be 0x48c00480d70b92 0x6c2e68019003e))) (q (q (w 0x10ec002840b001e 0x2ac07e4011802e 0x7c00b8009000e 0xc43a800f0b9a) (w 0x1f3c14d8196802b 0x3c0018011002a 0x1400e801b0032 0x81441f40118006)) (q (w 0x8143b540158ee2 0x1f1200cc80d049a 0x21540cf829b0026 0x17f42b281710a46) (w 0x584348835d0e3a 0x9b417b84c101b6 0x172421d87730042 0x542e6801901ae)))) (q (q (q (w 0x4422d824d000a 0x1c00b800f0036 0xa6c3b240138012 0x6400980ab040a) (w 0x138422d8015003e 0x2400b8005049a 0x3c00d85cd000e 0xfa443740138022)) (q (w 0x159437889e70416 0x16c3da85fd04a6 0x1f2433386410e3a 0x1a441ae836106be) (w 0x36c14d868d0d1e 0x10413682f70982 0x9e4225860f0eee 0x2400b85c9000e))) (q (q (w 0x3c00d85cd0006 0x1400e80130022 0x81449340138006 0x934009877b0c1e) (w 0xc00b8009000e 0x46008801b001e 0xc1c54884db1561 0xf43bd8819009e)) (q (w 0x1f3c000875b110a 0x216c00885f70066 0x5c00480070392 0x29d2009c003001e) (w 0x4c43f84fd0016 0x3412f827910b6 0x724001843b000a 0xcc0078009000e))))) (q (q (q (q (w 0x2e00b80110bee 0x1d0c3ac804f0ead 0x8045078473023a 0x22f42c483d1122e) (w 0xc1c18c831d0b1a 0xefc230829d13ba 0x534392856914ae 0x138400080330016)) (q (w 0x24003825f04f2 0xc21d8005001a 0x4401a85f7001e 0xd440894001802e) (w 0xa6c0e780a1130a 0x534000800d04f2 0x289c2b480050876 0x1a3c49c844306ba))) (q (q (w 0x1c0e982ed15ee 0x1c942d58a99095a 0x4400b800901ae 0x103410089e08017) (w 0x22f42c484ed07a2 0x6d408a831d0b1a 0x289c10b800b053a 0x1a3c49c844306ba)) (q (w 0x2a6417684ad15ee 0x1c942b485ab03a6 0x1c12f8279029a 0x35c21d8005001a) (w 0x5c00880350012 0x2ac0df87ce8017 0x221443a845b10b6 0x2400b80010016)))) (w 0xc00e80070006 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  intro h12 h32 h64 h115 h116 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s1562890 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4061,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2053,Z3252⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,(R Z1364 u28 28),Z2335,Z3568⟩,⟨Z654,Z1586,Z2551,Z3840⟩,⟨Z898,(R Z1840 u44 44),Z2882,Z3981⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3323⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2372,Z3645⟩,⟨Z723,(R u92 Z1644 92),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3896⟩,⟨Z941,(R u101 Z1898 101),(R u57 Z2925 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1226,(R Z2191 u44 44),Z3437⟩,⟨Z504,Z1517,Z2401,Z3712⟩,⟨Z781,Z1728,Z2764,Z3942⟩,⟨Z1005,(R u101 Z1941 101),(R u57 Z2955 57),Z4021⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4124,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1293,(R u108 (R Z2271 u76 76) 108),Z3505⟩,⟨(R Z562 u76 76),Z1545,Z2435,Z3767⟩,⟨Z819,Z1774,Z2803,Z3961⟩,⟨(R u85 Z1066 85),Z2009,(R u64 Z3172 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4066 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),Z2057,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,(R u92 Z1369 92),Z2345,Z3574⟩,⟨Z671,Z1591,Z2565,Z3866⟩,⟨Z906,(R u108 Z1846 108),(R (R Z2907 u116 116) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,(R Z2139 u44 44),Z3331⟩,⟨Z469,(R u85 Z1475 85),Z2377,Z3653⟩,⟨Z743,(R u37 (R u1 Z1672 1) 37),Z2660,Z3901⟩,⟨(R u115 Z969 115),(R u37 Z1910 37),(R u57 Z2929 57),Z4006⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,Z1231,(R Z2195 u44 44),Z3447⟩,⟨Z512,(R Z1524 u32 32),Z2416,Z3718⟩,⟨(R u12 Z788 12),Z1750,Z2791,(R Z3946 u32 32)⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),(R u57 Z3015 57),Z4025⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,(R Z1311 u28 28),(R u37 Z2291 37),Z3514⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1549,(R Z2457 u44 44),Z3776⟩,⟨(R u21 (R u1 Z836 1) 21),(R u115 Z1799 115),(R u115 Z2837 115),Z3965⟩,⟨(R u21 Z1078 21),Z2023,Z3194,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4070 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u64 Z3272 64)⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,(R u124 (R u92 Z1424 92) 124),Z2359,Z3579⟩,⟨Z709,Z1597,(R (R Z2589 u116 116) u122 122),Z3876⟩,⟨Z928,(R Z1867 u116 116),(R u57 Z2914 57),Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1206 u32 32),(R u108 Z2144 108),Z3341⟩,⟨(R u12 Z473 12),(R u85 Z1484 85),Z2385,Z3660⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3907⟩,⟨(R u115 Z981 115),(R u101 Z1933 101),(R u121 Z2942 121),Z4013⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4114,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1245 57),(R u108 Z2205 108),Z3463⟩,⟨(R u12 Z519 12),Z1533,Z2421,Z3752⟩,⟨(R Z801 u32 32),Z1758,Z2795,Z3950⟩,⟨(R u92 Z1023 92),(R u101 Z1986 101),(R u121 Z3137 121),Z4032⟩⟩,⟨⟨⟨Z300,Z4135,Z300,Z300⟩,(R u92 Z1316 92),(R u101 Z2313 101),Z3521⟩,⟨Z618,Z1566,(R u108 Z2472 108),Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),(R u115 Z1811 115),Z2841,Z3969⟩,⟨(R u85 Z1103 85),Z2030,(R (R Z3207 u122 122) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4075 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3318⟩,⟨(R u65 Z437 65),(R u124 (R u92 Z1435 92) 124),Z2367,Z3620⟩,⟨Z719,(R u92 Z1633 92),(R u115 Z2636 115),Z3881⟩,⟨Z932,(R u101 Z1891 101),(R u57 Z2921 57),Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1218,(R Z2168 u122 122),Z3432⟩,⟨Z478,Z1496,Z2390,Z3670⟩,⟨Z775,Z1723,(R u101 (R u85 Z2742 85) 101),Z3916⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2951 57),Z4017⟩⟩,⟨⟨⟨Z160,Z4119,Z160,Z160⟩,(R u121 Z1274 121),(R u124 (R u108 Z2257 108) 124),Z3488⟩,⟨Z528,Z1541,Z2427,Z3760⟩,⟨Z811,Z1762,Z2799,Z3955⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u121 Z3150 121),Z4036⟩⟩,⟨⟨⟨Z343,Z4140,Z343,Z343⟩,Z1341,Z2325,Z3545⟩,⟨(R Z644 u5 5),(R Z1577 u32 32),Z2488,Z3830⟩,⟨Z883,Z1822,(R u115 Z2851 115),Z3973⟩,⟨(R u85 Z1107 85),Z2046,(R u64 Z3221 64),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2054,Z3257⟩,⟨⟨Z360,Z4147,Z360,Z360⟩,(R Z1365 u28 28),Z2340,Z3569⟩,⟨Z660,Z1587,Z2557,Z3841⟩,⟨Z899,(R Z1842 u44 44),Z2888,Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2112,Z3325⟩,⟨Z459,(R u21 Z1452 21),Z2373,Z3649⟩,⟨Z724,(R u92 Z1649 92),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3897⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1227,(R Z2192 u44 44),Z3439⟩,⟨(R Z508 u76 76),Z1518,Z2406,Z3713⟩,⟨(R u12 Z782 12),Z1729,Z2765,Z3943⟩,⟨(R Z1010 u28 28),Z1957,(R u57 Z2956 57),Z4022⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1305,Z2276,Z3508⟩,⟨(R u12 Z566 12),Z1546,Z2439,Z3769⟩,⟨Z823,(R Z1788 u51 51),Z2804,Z3962⟩,⟨(R u85 Z1068 85),Z2011,(R u64 Z3173 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4067 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2058,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,(R u92 Z1372 92),Z2346,Z3575⟩,⟨Z694,Z1592,Z2567,Z3868⟩,⟨Z922,(R u108 Z1849 108),(R Z2909 u128 128),Z3986⟩⟩,⟨⟨⟨Z87,Z4085,Z87,Z87⟩,Z1194,(R Z2140 u44 44),Z3335⟩,⟨(R u12 Z470 12),(R u85 Z1478 85),Z2380,Z3654⟩,⟨Z747,(R u37 (R u1 Z1677 1) 37),Z2663,Z3902⟩,⟨(R u115 Z971 115),(R u37 Z1912 37),(R u121 Z2939 121),Z4008⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4110,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1235,Z2196,Z3456⟩,⟨(R u12 Z515 12),Z1529,Z2417,Z3721⟩,⟨(R u12 Z790 12),Z1752,Z2792,Z3947⟩,⟨(R Z1015 u28 28),(R u37 Z1969 37),Z3105,Z4026⟩⟩,⟨⟨⟨Z293,Z4131,Z293,Z293⟩,(R Z1312 u28 28),(R u37 Z2296 37),Z3515⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1552,(R u108 Z2462 108),Z3780⟩,⟨(R u21 (R u1 Z842 1) 21),(R u115 Z1801 115),(R u115 Z2838 115),(R Z3966 u32 32)⟩,⟨(R u21 Z1081 21),Z2024,Z3204,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4071 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R u64 Z3278 64)⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R u124 (R u92 Z1427 92) 124),Z2361,Z3598⟩,⟨Z714,Z1598,(R (R Z2591 u116 116) u122 122),Z3878⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u57 Z2915 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4095,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,(R u108 Z2145 108),Z3372⟩,⟨(R u12 Z474 12),(R u85 Z1488 85),Z2387,Z3663⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3908⟩,⟨(R u115 Z982 115),(R u101 Z1934 101),(R u121 Z2943 121),Z4014⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4115,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3465⟩,⟨(R u12 Z520 12),Z1536,Z2424,Z3756⟩,⟨Z805,Z1759,Z2796,Z3951⟩,⟨(R u92 Z1026 92),(R u101 Z1987 101),(R u121 Z3138 121),Z4033⟩⟩,⟨⟨⟨Z331,Z4136,Z331,Z331⟩,(R u92 Z1325 92),(R u101 Z2317 101),Z3522⟩,⟨Z619,Z1570,(R u108 Z2474 108),Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,Z2842,Z3970⟩,⟨(R u85 Z1104 85),Z2031,(R Z3209 u122 122),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4077 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u121 Z2093 121),Z3319⟩,⟨(R u65 Z441 65),(R u124 (R u92 Z1438 92) 124),Z2369,Z3632⟩,⟨Z720,(R u92 Z1637 92),(R u115 Z2639 115),Z3885⟩,⟨Z933,(R u101 Z1894 101),(R u57 Z2922 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,Z2170,Z3433⟩,⟨Z479,Z1500,Z2392,Z3707⟩,⟨Z776,Z1724,(R u101 (R u85 Z2745 85) 101),Z3917⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2952 57),Z4018⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4120,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1280 121),(R u124 (R u108 Z2261 108) 124),Z3491⟩,⟨Z531,Z1542,Z2428,Z3762⟩,⟨Z813,Z1763,Z2800,Z3957⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),Z3155,Z4037⟩⟩,⟨⟨⟨Z346,Z4142,Z346,Z346⟩,Z1358,Z2329,Z3563⟩,⟨Z645,Z1582,(R Z2511 u51 51),Z3832⟩,⟨Z894,Z1828,Z2852,Z3977⟩,⟨(R u85 Z1108 85),Z2047,Z3227,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2055,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z381,Z4154,Z381,Z381⟩,(R Z1366 u28 28),Z2341,Z3570⟩,⟨(R Z669 u69 69),Z1588,Z2562,Z3854⟩,⟨Z901,(R Z1843 u44 44),Z2889,Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2117,Z3327⟩,⟨(R u12 Z462 12),(R u21 Z1461 21),Z2374,Z3651⟩,⟨Z734,(R Z1656 u128 128),(R (R u115 Z2646 115) u123 123),Z3898⟩,⟨(R Z959 u51 51),Z1905,(R u57 Z2927 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,(R Z2193 u44 44),Z3445⟩,⟨(R Z509 u76 76),Z1519,Z2411,Z3715⟩,⟨(R u12 Z784 12),Z1732,Z2777,Z3944⟩,⟨(R Z1011 u28 28),Z1958,(R u57 Z3011 57),Z4023⟩⟩,⟨⟨⟨Z284,Z4127,Z284,Z284⟩,(R Z1309 u28 28),(R u37 Z2278 37),Z3509⟩,⟨(R u12 Z570 12),Z1547,(R u64 Z2445 64),Z3773⟩,⟨(R Z826 u76 76),(R Z1791 u51 51),Z2806,Z3963⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2016,Z3183,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4068 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),Z2059,(R u64 Z3266 64)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,(R u92 Z1375 92),Z2348,Z3577⟩,⟨Z696,Z1595,Z2586,Z3874⟩,⟨Z925,(R u108 Z1855 108),(R (R Z2910 u116 116) u128 128),(R Z3987 u32 32)⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,Z1195,(R Z2141 u44 44),Z3337⟩,⟨(R u12 Z471 12),(R u85 Z1481 85),Z2382,Z3656⟩,⟨Z749,(R u37 (R u1 Z1678 1) 37),Z2666,(R Z3903 u32 32)⟩,⟨(R u115 Z972 115),(R u37 Z1915 37),(R u121 Z2940 121),Z4009⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4112,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u57 Z1239 57),(R u108 Z2198 108),Z3458⟩,⟨(R u12 Z516 12),Z1530,Z2418,Z3722⟩,⟨Z792,Z1755,Z2793,Z3948⟩,⟨(R u92 Z1017 92),(R u37 Z1971 37),(R u57 Z3106 57),Z4028⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4132,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1314 u28 28),(R u101 Z2304 101),Z3517⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1553,(R u108 Z2466 108),Z3783⟩,⟨(R u21 (R u1 Z847 1) 21),(R u115 Z1808 115),(R u115 Z2839 115),Z3967⟩,⟨(R u21 Z1085 21),Z2028,(R (R Z3205 u122 122) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4073 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩,⟨⟨(R u1 Z421 1),Z4167,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u124 (R u92 Z1429 92) 124),Z2362,Z3602⟩,⟨Z715,Z1599,(R Z2592 u122 122),Z3879⟩,⟨Z930,(R u101 Z1889 101),(R u57 Z2917 57),Z3993⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1216,(R u108 Z2154 108),Z3375⟩,⟨(R u12 Z475 12),(R u85 Z1490 85),Z2388,Z3665⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3909⟩,⟨Z983,(R u101 Z1935 101),(R u121 Z2944 121),Z4015⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4116,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 Z1251 57),(R u124 (R u108 Z2252 108) 124),Z3467⟩,⟨(R u12 Z521 12),Z1539,Z2425,Z3758⟩,⟨Z806,Z1760,Z2797,Z3952⟩,⟨(R Z1038 u116 116),(R u101 Z1995 101),(R u121 Z3143 121),Z4034⟩⟩,⟨⟨⟨Z334,Z4137,Z334,Z334⟩,(R u92 Z1328 92),(R u101 Z2320 101),Z3524⟩,⟨Z621,Z1571,(R u108 Z2479 108),Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,(R u115 Z2849 115),Z3971⟩,⟨(R u85 Z1105 85),Z2043,(R (R Z3210 u122 122) u128 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4078 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u121 Z2096 121),Z3321⟩,⟨(R u65 Z443 65),(R u92 (R Z1441 u76 76) 92),Z2370,Z3635⟩,⟨Z721,(R u92 Z1638 92),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3886⟩,⟨Z934,(R u101 Z1895 101),(R u57 Z2923 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,Z2187,Z3434⟩,⟨Z492,Z1506,Z2394,Z3708⟩,⟨Z777,Z1726,(R u101 (R u85 Z2746 85) 101),Z3940⟩,⟨Z993,(R u101 Z1939 101),(R u57 Z2953 57),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,Z1282,(R u124 (R u108 Z2263 108) 124),Z3500⟩,⟨Z532,Z1543,Z2429,Z3763⟩,⟨Z817,Z1765,Z2801,Z3959⟩,⟨(R u85 Z1061 85),(R u101 Z1999 101),Z3158,Z4038⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4143,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1362 u28 28),Z2330,Z3564⟩,⟨Z647,Z1583,(R u121 (R u115 Z2516 115) 121),Z3833⟩,⟨Z896,Z1831,Z2856,Z3979⟩,⟨(R u85 Z1109 85),Z2051,Z3237,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4065 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),Z2056,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z400,Z4155,Z400,Z400⟩,(R u92 Z1368 92),Z2342,Z3572⟩,⟨(R Z670 u69 69),Z1589,Z2563,Z3861⟩,⟨Z903,(R Z1844 u44 44),(R (R Z2906 u116 116) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1188,(R Z2138 u44 44),Z3328⟩,⟨(R u12 Z463 12),(R u21 Z1467 21),Z2375,Z3652⟩,⟨Z740,(R u37 (R u1 Z1666 1) 37),Z2659,Z3900⟩,⟨(R Z962 u51 51),(R u37 Z1909 37),(R u57 Z2928 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1230,(R Z2194 u44 44),Z3446⟩,⟨(R Z511 u76 76),(R Z1521 u32 32),Z2412,Z3716⟩,⟨Z786,Z1735,Z2790,Z3945⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),(R u57 Z3012 57),Z4024⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,(R Z1310 u28 28),(R u37 Z2287 37),Z3512⟩,⟨(R (R u12 Z586 12) u28 28),Z1548,(R u64 Z2451 64),Z3774⟩,⟨Z830,(R u115 Z1797 115),(R Z2829 u51 51),Z3964⟩,⟨Z1076,Z2022,Z3192,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4069 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1145 21),Z2064,(R u64 Z3267 64)⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R Z1393 u123 123),Z2358,Z3578⟩,⟨Z697,Z1596,(R (R Z2588 u116 116) u122 122),Z3875⟩,⟨Z927,(R u108 Z1859 108),(R (R Z2911 u116 116) u128 128),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1201,(R Z2143 u44 44),Z3339⟩,⟨(R u12 Z472 12),(R u85 Z1482 85),Z2383,Z3658⟩,⟨Z753,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3906⟩,⟨(R u115 Z980 115),(R u101 Z1932 101),(R u121 Z2941 121),Z4010⟩⟩,⟨⟨⟨Z151,Z4113,Z151,Z151⟩,(R u57 Z1242 57),(R u108 Z2201 108),Z3462⟩,⟨(R u12 Z518 12),Z1532,Z2420,Z3724⟩,⟨(R u12 Z795 12),Z1757,Z2794,Z3949⟩,⟨(R u92 Z1020 92),(R u101 Z1985 101),(R u121 Z3132 121),Z4030⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1315 92),(R u101 Z2307 101),Z3519⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1565,(R u108 Z2468 108),Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),(R u115 Z1810 115),Z2840,Z3968⟩,⟨(R u21 Z1086 21),Z2029,(R (R Z3206 u122 122) u128 128),(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4074 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z3317⟩,⟨Z429,(R u124 (R u92 Z1433 92) 124),Z2365,Z3610⟩,⟨Z718,Z1600,(R (R Z2593 u116 116) u122 122),Z3880⟩,⟨Z931,(R u101 Z1890 101),(R u57 Z2918 57),Z3994⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,(R u108 Z2158 108),Z3401⟩,⟨Z476,(R u85 Z1493 85),Z2389,Z3668⟩,⟨Z774,Z1712,(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨Z989,(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4118,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u121 Z1268 121),(R u124 (R u108 Z2255 108) 124),Z3470⟩,⟨(R u12 Z522 12),Z1540,Z2426,Z3759⟩,⟨Z807,Z1761,Z2798,Z3953⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),(R u121 Z3144 121),(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z335,Z4139,Z335,Z335⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3525⟩,⟨(R Z642 u5 5),Z1572,(R Z2485 u128 128),Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),Z1819,(R u115 Z2850 115),Z3972⟩,⟨(R u85 Z1106 85),Z2045,Z3211,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3322⟩,⟨(R u65 Z449 65),Z1447,Z2371,Z3644⟩,⟨Z722,(R u92 Z1643 92),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3892⟩,⟨Z936,(R u101 Z1896 101),(R u57 Z2924 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2188,Z3436⟩,⟨Z503,Z1507,Z2399,Z3710⟩,⟨(R u12 Z778 12),Z1727,Z2753,Z3941⟩,⟨Z999,(R u101 Z1940 101),(R u57 Z2954 57),Z4020⟩⟩,⟨⟨⟨Z180,Z4123,Z180,Z180⟩,Z1288,(R u124 (R u108 Z2266 108) 124),Z3501⟩,⟨(R Z560 u76 76),Z1544,Z2430,Z3764⟩,⟨Z818,Z1770,Z2802,Z3960⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),(R u64 Z3162 64),Z4039⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4144,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1363 u28 28),Z2333,Z3566⟩,⟨Z648,Z1585,Z2541,Z3835⟩,⟨Z897,(R Z1839 u44 44),Z2859,Z3980⟩,⟨(R u85 Z1111 85),Z2052,Z3251,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
