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
private def s1562896 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 1744981) (lf 1040509)) (node (node (lf 82208726765350394861289480) (lf 17046683755) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3391797)) (node (lf 153933775536136) (lf 1728707) (lf 125909249589412) (lf 3391845)) (node (lf 1351717) (lf 1679437) (lf 958515) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 62125695672361) (lf 12618104422856248672278) (lf 3350935)) (node (lf 14161240211) (lf 8389107765) (lf 69825364418639) (lf 3547567)) (node (lf 85837127663781805736230924) (lf 125907840311429) (lf 876643) (lf 3187075)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 1859763) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 1794139) (lf 3358995)) (node (lf 117108525670547) (lf 8523341883) (lf 122609976598687) (lf 3244363)) (node (lf 8191075032088930599054) (lf 1646665) (lf 132507057627309) (lf 109960827043856)) (node (lf 57727112241161) (lf 53331750395977) (lf 16980599003) (lf 16912769148))) (node (node (node (lf 79791760605864921497911300) (lf 139652339056726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307581975) (lf 51133398294557) (lf 3522847)) (node (lf 47830836371475) (lf 140200551768223) (lf 15101304993) (lf 3473751)) (node (lf 6509830161) (lf 936859236700815496) (lf 17114718383) (lf 116558702215196)) (node (lf 1532079) (lf 132506252353737) (lf 1139548160517701820) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 12544308434414017740820) (lf 1024113)) (node (node (lf 6493974569610265067656) (lf 139654889193596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845873339) (lf 139103053652125) (lf 3522869)) (node (lf 10404368998033204142098) (lf 55530505183301) (lf 16040648871) (lf 3211625)) (node (lf 55528894308389) (lf 6241755205) (lf 974899) (lf 10604077086))) (node (node (node (lf 13221798021) (lf 16107724912) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 14967038163) (lf 3522821)) (node (lf 3556941843) (lf 139100906021045) (lf 140202833862875) (lf 3211591)) (node (lf 6936696433977169445004) (lf 8412670172895966150788) (lf 1925347) (lf 3506557)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 8389566549) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 125358553464916) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 6376087579) (lf 3375385)) (node (lf 954862087519248530) (lf 8523341871) (lf 8265145767599913156766) (lf 3178833)) (node (lf 8191210140077751713934) (lf 12101532530700077023300) (lf 139104127393965) (lf 125353990062096)) (node (lf 10920940892388331929608) (lf 53331750363153) (lf 16846119099) (lf 100066832859176))) (node (node (node (lf 9887797121271134789636) (lf 131956428636256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11437512780695877238806) (lf 68725987057741) (lf 3309863)) (node (lf 47832446984199) (lf 4228259873) (lf 13060772240729089523746) (lf 3277149)) (node (lf 123705863954577) (lf 647235) (lf 1974385) (lf 10469859356)) (node (lf 11879686309) (lf 8265082710607389065360) (lf 69827243532351) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 12819226767) (lf 14832804037) (lf 3162371)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 1826911) (lf 3506487)) (node (lf 102815008792731) (lf 55531042086981) (lf 15973531814) (lf 3457393)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 811091) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 999917328870719638) (lf 3227913)) (node (lf 3557007381) (lf 139100905971869) (lf 123710025162911) (lf 3375433)) (node (lf 8117414157133615890572) (lf 12027628456416746422278) (lf 68726792429645) (lf 3244417)) (node (lf 11342766215) (lf 16040845519) (lf 7852433461) (lf 15301640227))) (node (node (node (lf 4899020807) (lf 138552693194836) (lf 4899020807) (lf 4899020807)) (lf 11363716799950764785700) (lf 14967070931) (lf 3490073)) (node (lf 3691175955) (lf 69823216672815) (lf 6510338129) (lf 3375445)) (node (lf 2214846481) (lf 12101532530700077006856) (lf 1957999) (lf 10469269532)) (node (lf 11342766217) (lf 132506252353743) (lf 8389501021) (lf 116559507521576))) (node (node (node (lf 25840603766799) (lf 15772450916) (lf 25840603766799) (lf 25840603766799)) (lf 12819292327) (lf 105181121531399715726917660) (lf 3457321)) (node (lf 819742003734659206) (lf 1441185969645944864) (lf 107598678076773038304280644) (lf 3342687)) (node (lf 303139) (lf 1695949) (lf 132507124990160) (lf 10603487262)) (node (lf 11611185293) (lf 5704933395) (lf 140203773386943) (lf 12080472116)))) (node (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 65427317907527) (lf 3252619)) (node (lf 82814444134824463330082835) (lf 8389107771) (lf 53332690001951) (lf 3408193)) (node (lf 981886983818403986) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3506547)) (node (lf 125906229436549) (lf 15906611405) (lf 2056419) (lf 12214255651))) (node (node (node (lf 4764917767) (lf 125357748158536) (lf 4764917767) (lf 4764917767)) (lf 3691421747) (lf 1843413) (lf 3211535)) (node (lf 5704687637) (lf 1135011022429913244) (lf 140202699612375) (lf 3490121)) (node (lf 122606352326811) (lf 13490512007) (lf 132507057823949) (lf 92368640737296)) (node (lf 6715398561535624495238) (lf 1712209) (lf 2056315) (lf 1925283))) (node (node (node (lf 2751602697) (lf 14362173526) (lf 2751602697) (lf 2751602697)) (lf 12148170917) (lf 9224371956933029675162) (lf 3440925)) (node (lf 5838725143) (lf 140200551866527) (lf 15101321437) (lf 3490133)) (node (lf 270365) (lf 13490512009) (lf 140203907735759) (lf 100066027552796)) (node (lf 10994736881380318609442) (lf 114912724066449) (lf 139104127525053) (lf 11275165736))) (node (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 1499305) (lf 139103053766813) (lf 3244331)) (node (lf 1261025489326342152) (lf 680003) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 1351843) (lf 1794255) (lf 132506990543024) (lf 100066161770526)) (node (lf 15906218125) (lf 14698602707) (lf 140203706269886) (lf 12214362166))))) (node (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 3154436111) (lf 12544308438262509879364) (lf 1040497)) (node (node (lf 82209907429036952849055752) (lf 17047576702) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819341499) (lf 139103322218653) (lf 3424565)) (node (lf 1269787) (lf 1859779) (lf 1062975421309026468) (lf 3457381)) (node (lf 29140078370853) (lf 5436448837) (lf 1007735) (lf 117658348077086))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 3288670225) (lf 12618104419007622332438) (lf 3416479)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 52232641437727) (lf 3178821)) (node (lf 121508719730843) (lf 125908377182341) (lf 1007723) (lf 3219847)) (node (lf 1368103) (lf 6375989319) (lf 1728691) (lf 13423108168))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 6376104027) (lf 3391763)) (node (lf 99516339626117) (lf 4228309039) (lf 140202699579551) (lf 3260747)) (node (lf 8191210140627843104918) (lf 40136939708425) (lf 139104127590605) (lf 116557896908816)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 16980598971) (lf 17046683683))) (node (node (node (lf 900812293645844612) (lf 125359358771296) (lf 900812293645844612) (lf 900812293645844612)) (lf 11437260579116744491030) (lf 53332555767885) (lf 3309861)) (node (lf 47832446984211) (lf 860289795624386718) (lf 15101206689) (lf 3490135)) (node (lf 794657) (lf 647245) (lf 16040714415) (lf 117658213859356)) (node (lf 1053944579064430754) (lf 132505178546321) (lf 139104060407996) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 102762974726246480931749908) (lf 1024097)) (node (lf 7674566190327676371080) (lf 12819325107) (lf 9298167940976811344076) (lf 3359031)) (node (lf 10404369013426366930962) (lf 55531042054213) (lf 15973761222) (lf 3342701)) (node (lf 55528088969221) (lf 7315628109) (lf 1007715) (lf 131951999451166))) (node (node (node (lf 7231862348606289805445) (lf 16912449603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849681) (lf 14430134471) (lf 3547567)) (node (lf 5704425491) (lf 139100906021021) (lf 123710025195679) (lf 3227975)) (node (lf 8117288054694580748428) (lf 1630279) (lf 2056427) (lf 3539325)) (node (lf 10846928735012479320070) (lf 14966972615) (lf 8389566517) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 14227955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6863008549520194945170) (lf 14967087323) (lf 3408153)) (node (lf 954862087049461892) (lf 8523341855) (lf 9371954918371161129118) (lf 3211601)) (node (lf 1318945) (lf 12101424440460528091144) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 10920940892388331913224) (lf 62127843385361) (lf 9372081034554964132026) (lf 11274838056))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 11437512784544503480342) (lf 68725718556749) (lf 3375401)) (node (lf 118208171532435) (lf 516145) (lf 1876195) (lf 3342685)) (node (lf 123705863938193) (lf 745551) (lf 111225344864161882050265136) (lf 131951865233436)) (node (lf 12685025453) (lf 1728595) (lf 115457101795695841518534718) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 14832803989) (lf 3187075)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 53332690034775) (lf 3522871)) (node (lf 120407194837147) (lf 46734412128261) (lf 130857051930790) (lf 3482023)) (node (lf 125905692598437) (lf 14832738501) (lf 811059) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (lf 797232803100295312) (lf 1761493) (lf 3178765)) (node (lf 5704491029) (lf 139100905906333) (lf 140202833862863) (lf 3408201)) (node (lf 1302559) (lf 12027664488512300269574) (lf 68726792429613) (lf 85771570872336)) (node (lf 12282355879) (lf 14966972559) (lf 8523800663) (lf 15302156388))) (node (node (node (lf 40134925950983) (lf 139652204838996) (lf 40134925950983) (lf 40134925950983)) (lf 11363716799950764785684) (lf 14967070875) (lf 3522841)) (node (lf 5838659603) (lf 69823216672799) (lf 6510338081) (lf 3391829)) (node (lf 270367) (lf 114912455614661) (lf 17114734831) (lf 10940022812)) (node (lf 11879653541) (lf 123709085573265) (lf 114852565098911132447113276) (lf 117659019165736))) (node (node (node (lf 9961593105863934074886) (lf 131956697071716) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12282290327) (lf 139103322218715) (lf 3506473)) (node (lf 963870385950048390) (lf 1597507) (lf 107598678076773038304280612) (lf 3375457)) (node (lf 319523) (lf 1679555) (lf 132507124990128) (lf 10940039198)) (node (lf 15906218149) (lf 6107619411) (lf 140204511707358) (lf 131953475846196)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14362894422) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719401) (lf 52232641372183) (lf 3260675)) (node (lf 14161191059) (lf 68723570860085) (lf 69825498701855) (lf 3440961)) (node (lf 981886983952621714) (lf 125907840344261) (lf 62129453998121) (lf 3539315)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 2056403) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 13422649416) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 1745097) (lf 3244303)) (node (lf 46732801187861) (lf 1135011022027194524) (lf 122610245099679) (lf 3539273)) (node (lf 105014032031887) (lf 14430101703) (lf 132507057823917) (lf 98965710602256)) (node (lf 1384489) (lf 53331750412361) (lf 8523849851) (lf 16107044899))) (node (node (node (lf 4899086345) (lf 15772336214) (lf 4899086345) (lf 4899086345)) (lf 12685058213) (lf 1810525) (lf 3522845)) (node (lf 3691175943) (lf 105015642808479) (lf 15101321425) (lf 3539285)) (node (lf 6509830173) (lf 14027399365) (lf 140203907735727) (lf 10469531676)) (node (lf 1433773) (lf 132506252353741) (lf 139105000063196) (lf 131952670539816))) (node (node (node (lf 927837190414786694) (lf 16108052592) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482921) (lf 123709890928845) (lf 3309867)) (node (lf 153933775552532) (lf 811075) (lf 130307497435301) (lf 3514795)) (node (lf 1368227) (lf 1925327) (lf 974965) (lf 10603749406)) (node (lf 1433647) (lf 14430134419) (lf 1148555359906676926) (lf 13087719478))))) (node (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 12544200348022960848916) (lf 1040481)) (node (node (lf 97317584773261) (lf 138554572243056) (lf 97317584773261) (lf 97317584773261)) (lf 12685107379) (lf 139103053717709) (lf 3473717)) (node (lf 17044376608787) (lf 1613893) (lf 129757741613220) (lf 3506533)) (node (lf 55528357437477) (lf 6241787981) (lf 974947) (lf 123155906297886))) (node (node (node (lf 11074183301) (lf 1925187) (lf 11074183301) (lf 11074183301)) (lf 7583703081) (lf 12618104422856248573974) (lf 3482023)) (node (lf 1220629) (lf 68723570810909) (lf 69825364418591) (lf 3227973)) (node (lf 103914654638229) (lf 7822338331541218279556) (lf 1941739) (lf 3416479)) (node (lf 30239724216359) (lf 14027448519) (lf 137454121795762) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 6241869851) (lf 3490067)) (node (lf 117108525670533) (lf 4228309023) (lf 140202699514015) (lf 3293515)) (node (lf 8191210140627843104910) (lf 44535120453641) (lf 139104127590573) (lf 117657408552976)) (node (lf 10920940892388331929636) (lf 44535388905489) (lf 17114816731) (lf 17046986878))) (node (node (node (lf 1155085) (lf 15033262176) (lf 1155085) (lf 1155085)) (lf 11437512784544503578662) (lf 68725987057749) (lf 3211559)) (node (lf 47830836371463) (lf 1144019321196298414) (lf 1013431976714698912) (lf 3539287)) (node (lf 88521357631633) (lf 630851) (lf 140203773255855) (lf 123155772080156)) (node (lf 1417261) (lf 132506252353681) (lf 2089087) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 12544308438262509764628) (lf 925793)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 8265136760400524181660) (lf 3408183)) (node (lf 10404369013426501148690) (lf 46734143692805) (lf 15973761190) (lf 3285391)) (node (lf 55528894341157) (lf 14027432133) (lf 1007699) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 14967038151) (lf 3383707)) (node (lf 29139004465171) (lf 103915996946589) (lf 123710025162959) (lf 3293511)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 1941613) (lf 3359103)) (node (lf 11745435815) (lf 16040714439) (lf 7852564565) (lf 15033172003))) (node (node (node (lf 1122313) (lf 15772319828) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 14832853203) (lf 3424537)) (node (lf 1237015) (lf 34638576148511) (lf 1843297) (lf 3260753)) (node (lf 2214846493) (lf 12101532526851584983048) (lf 9298240007368015970476) (lf 139647641436176)) (node (lf 11342766245) (lf 101553901350691461298487312) (lf 2072701) (lf 13087604776))) (node (node (node (lf 112710479126669) (lf 139653010145376) (lf 112710479126669) (lf 112710479126669)) (lf 12819292339) (lf 51132995575837) (lf 3408169)) (node (lf 100615985488007) (lf 499745) (lf 1876069) (lf 3211615)) (node (lf 123156108132496) (lf 745539) (lf 132507192107217) (lf 138548935098396)) (node (lf 15906250925) (lf 5839167571) (lf 140204578824415) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 990909030104334484) (lf 3195139)) (node (lf 1812111379) (lf 1548349) (lf 53332690001999) (lf 3522875)) (node (lf 981871590655615122) (lf 55531042021381) (lf 62129454227529) (lf 3359091)) (node (lf 125905424130181) (lf 15906480325) (lf 679987) (lf 12080021539))) (node (node (node (lf 2617368583) (lf 117661166649416) (lf 2617368583) (lf 2617368583)) (lf 1080961229026328744) (lf 1843415) (lf 3195149)) (node (lf 3556941829) (lf 851282596235411612) (lf 123710025097375) (lf 3424585)) (node (lf 86441664369572614550798358) (lf 13893181639) (lf 110016824881924623630434348) (lf 86871082516496)) (node (lf 11745419399) (lf 16040714383) (lf 8523800631) (lf 1925155))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (lf 11363716796102272647188) (lf 14698569883) (lf 3244315)) (node (lf 2080563207) (lf 105015911309471) (lf 6510321745) (lf 3424597)) (node (lf 6509830175) (lf 13490512069) (lf 16175194319) (lf 92369446043676)) (node (lf 11879653513) (lf 132505178595473) (lf 139105067180253) (lf 123156577386536))) (node (node (node (lf 87420906365063) (lf 138553766936676) (lf 87420906365063) (lf 87420906365063)) (lf 855784546461073558) (lf 123709890977949) (lf 3522857)) (node (lf 2214780949) (lf 565315) (lf 107598678058756990325784612) (lf 3440993)) (node (lf 417827) (lf 1794253) (lf 1085498367919390896) (lf 92369580261406)) (node (lf 12684992653) (lf 5839151123) (lf 140204511707326) (lf 138550545711156)))) (node (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 12618104422856248672326) (lf 3293443)) (node (lf 10403111059) (lf 4094074925) (lf 69825364451415) (lf 3506497)) (node (lf 1286173) (lf 125907571875973) (lf 1621357445551554600) (lf 3252619)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 2056371) (lf 1335363))) (node (node (node (lf 11208302727) (lf 15772221512) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 1843401) (lf 3457297)) (node (lf 83418980840616371454885892) (lf 1564735) (lf 140202699612319) (lf 3162443)) (node (lf 122606218076303) (lf 14430036103) (lf 139104396091597) (lf 100065222246416)) (node (lf 26940786663461) (lf 62127843434569) (lf 8389615675) (lf 16107462768))) (node (node (node (lf 40134926016521) (lf 131955757547606) (lf 40134926016521) (lf 40134926016521)) (lf 846776247694688404) (lf 53332555817045) (lf 3359007)) (node (lf 5838659591) (lf 140200551833775) (lf 15101321377) (lf 3359063)) (node (lf 6509830173) (lf 13490495625) (lf 132507191861423) (lf 13087506460)) (node (lf 1532077) (lf 123709085556881) (lf 139105000063164) (lf 138549740404776))) (node (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 12215287976) (lf 139103322218709) (lf 3326251)) (node (lf 153933104447496) (lf 1614019) (lf 129757741859012) (lf 3342691)) (node (lf 1466531) (lf 1794243) (lf 958563) (lf 13087522846)) (node (lf 3288719399) (lf 14698569875) (lf 8523849841) (lf 109963377180726))))) (node (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 12544308438262509879316) (lf 8389533793)) (node (node (lf 97317584773257) (lf 139654083887216) (lf 97317584773257) (lf 97317584773257)) (lf 12685107355) (lf 139103053717661) (lf 3506485)) (node (lf 32437673631771) (lf 46734412161093) (lf 15235342503) (lf 3539301)) (node (lf 29139809902597) (lf 7315529805) (lf 974931) (lf 125354929586206))) (node (node (node (lf 13221666949) (lf 16107044931) (lf 13221666949) (lf 13221666949)) (lf 97318524493969) (lf 103367511432038389123694614) (lf 3514795)) (node (lf 1946329107) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3260741)) (node (lf 103914386137229) (lf 8412634141899923931268) (lf 1958123) (lf 3441021)) (node (lf 30239321546759) (lf 14966989007) (lf 8389566565) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (lf 12550856883) (lf 6376087635) (lf 3277077)) (node (lf 117110136348821) (lf 8523341879) (lf 9371954918371161194702) (lf 3342667)) (node (lf 8191210140627843072142) (lf 57729259986953) (lf 130307497500845) (lf 123154966773776)) (node (lf 10920940888539839889416) (lf 62128917192777) (lf 17114816699) (lf 98967321215016))) (node (node (node (lf 9887797121271134814221) (lf 15772418144) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11437512784544503578646) (lf 53332555767837) (lf 3227943)) (node (lf 47832447049751) (lf 4228358177) (lf 1859683) (lf 3178845)) (node (lf 123705863954589) (lf 745549) (lf 9372026984762365821102) (lf 125354795368476)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 8523604031) (lf 109963242962996)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 14832804051) (lf 1729451534465237088)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 9298154428528259072156) (lf 3473719)) (node (lf 87421711769747) (lf 55530236715013) (lf 15168225446) (lf 3441009)) (node (lf 55528894275589) (lf 14832771277) (lf 1007667) (lf 139648580960286))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (lf 132503030833297) (lf 118211661586583) (lf 3178761)) (node (lf 1946329093) (lf 139100905971885) (lf 140202833862871) (lf 3342663)) (node (lf 8117414155484147122316) (lf 47833655336967) (lf 68727060930661) (lf 3383707)) (node (lf 12282306727) (lf 13893165199) (lf 7852564533) (lf 15033720928))) (node (node (node (lf 2751537159) (lf 131955623329876) (lf 2751537159) (lf 2751537159)) (lf 11363464594523139899412) (lf 14832853147) (lf 3473689)) (node (lf 2080563219) (lf 69823216705591) (lf 53332690051105) (lf 3342673)) (node (lf 2214846493) (lf 12101532530700077023240) (lf 9298226494919463764140) (lf 86871887822876)) (node (lf 11879653543) (lf 132505178595529) (lf 8389615677) (lf 109962437656616))) (node (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282388647) (lf 68725718556701) (lf 3424553)) (node (lf 118208171532423) (lf 401441) (lf 57731139018789) (lf 3318163)) (node (lf 1335331) (lf 12175328519692063703106) (lf 132507192107185) (lf 139648446742556)) (node (lf 12684992677) (lf 6107603027) (lf 140204578824383) (lf 125356405981236)))) (node (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 1761367) (lf 3227907)) (node (lf 1812127763) (lf 4094124085) (lf 69825498701911) (lf 3375425)) (node (lf 981886983952629915) (lf 97926090784102505085681668) (lf 62129454227497) (lf 3391859)) (node (lf 125906229502117) (lf 13758931085) (lf 111830139851395718072385586) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 1761481) (lf 3244301)) (node (lf 5704425477) (lf 1135011022429913260) (lf 140202833862815) (lf 3457353)) (node (lf 86441664369572614550765582) (lf 14430052551) (lf 139104396091621) (lf 9663963152)) (node (lf 12282290311) (lf 8781650092566125265038) (lf 7986667575) (lf 1335403))) (node (node (node (lf 4899020805) (lf 125358687682646) (lf 4899020805) (lf 4899020805)) (lf 11363716799950764670996) (lf 16846119067) (lf 3277083)) (node (lf 3691241495) (lf 140200551866551) (lf 12986944728738600452128) (lf 3473749)) (node (lf 6509830175) (lf 14027399367) (lf 16175194287) (lf 98966515908636)) (node (lf 792726454291169416) (lf 132505178579145) (lf 139105067180221) (lf 125355600674856))) (node (node (node (lf 96217938927759) (lf 139653278580836) (lf 96217938927759) (lf 96217938927759)) (lf 1499317) (lf 139103053766869) (lf 3195179)) (node (lf 2214764553) (lf 581699) (lf 107598678076771388835266596) (lf 3473761)) (node (lf 811043) (lf 1695939) (lf 132507124760752) (lf 98966650126366)) (node (lf 15906349229) (lf 14698586323) (lf 140204511576254) (lf 139650057355316)))) (node (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 12617996332616565440534) (lf 3326211)) (node (lf 12013756563) (lf 4094074909) (lf 52232909938719) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 125908377247941) (lf 893035) (lf 3449251)) (node (lf 8412490009117514285188) (lf 1695823) (lf 1859795) (lf 1597603))) (node (node (node (lf 13355786375) (lf 131954818023496) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 123159665344712) (lf 3522833)) (node (lf 99516339626131) (lf 4228341815) (lf 140202699579599) (lf 3195211)) (node (lf 7010483411371519295630) (lf 7896134315035445444742) (lf 139104396091565) (lf 9664225296)) (node (lf 22542605918217) (lf 44535523123217) (lf 17114833147) (lf 16912449571))) (node (node (node (lf 4899282953) (lf 138552827412566) (lf 4899282953) (lf 4899282953)) (lf 1499191) (lf 68725718605909) (lf 3490079)) (node (lf 5838921751) (lf 140200551833759) (lf 15101305041) (lf 3408215)) (node (lf 270353) (lf 14027399305) (lf 17114718415) (lf 109961632350236)) (node (lf 1925293) (lf 132505178579089) (lf 139104999932092) (lf 139649252048936))) (node (node (node (lf 44531361898505) (lf 16913358972) (lf 44531361898505) (lf 44531361898505)) (lf 1531963) (lf 139103322218701) (lf 3375413)) (node (lf 153933775552520) (lf 1630403) (lf 129757741858980) (lf 3375461)) (node (lf 1859747) (lf 1053962173398220994) (lf 958547) (lf 109961766567966)) (node (lf 7449485359) (lf 8043744303020015894674) (lf 8523849825) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a2445c3ed0841 0x1c02446c1ef03e2 0x161c20f488f8e4a 0x18b436e841f884a) (w 0x224607f84258c92 0x126420f48938932 0x225e05c8252912b 0x1b7244cc2390b62)) (q (w 0x2276358889b8e5e 0x192444fc72f0d15 0x8e407d82671143 0xe4c09748a38172) (w 0x15400048a5872e 0x85403d48a7809e 0x22a606f80fa80f7 0x4ac09882870235))) (q (q (w 0x22b644d86489157 0x22be02d80ff0842 0x22c625a84ab06fd 0x22ce2c485950841) (w 0x39c45ac23904cd 0x22e62df85da916f 0x1cb245dc3ed080d 0x2c4129472d8e5e)) (q (w 0x16542bf829f117b 0x225606c8894917f 0x23063fa88b90fed 0x1fcc3fa85370fdd) (w 0x214429b88489187 0x10ec3f448c5909e 0x16fc2ef48c78fce 0x1b7439786d09193)))) (q (q (q (w 0x233639286989197 0xdbc31c87230d7d 0x233e46584088c73 0x1c5631687150b2d) (w 0x1a0a468c2e103c5 0x227c33f46838e3e 0x235639286d291a7 0x1a0237cc6fb0df1)) (q (w 0x93c466c2f1119a 0x1b5638f86d491af 0x486090840b0cb2 0x95a32cc5bf0bb9) (w 0xbc42c0869b0d06 0x111426b48d791ae 0x160412744498892 0x14dc2f1424f84ae))) (q (q (w 0x19ec37786c484af 0x78a46cc1d906de 0x15fc20648db8ab6 0x188433e4405880a) (w 0x164c27a467d83b2 0x237e15885de91bb 0x178a470c7250d01 0x1a1a471c4890a7a)) (q (w 0x239e36c88e58df6 0x23ae20488e984aa 0x23b638187130dad 0x78a477c4f50812) (w 0x1bec36c42d785ae 0x23ce2d888ea91e3 0xdfa47ac52d0bc5 0x165420448f788f2))))) (q (q (q (q (w 0x19ee33d81d891f3 0x50247dc48311bd 0x1df400948fd8226 0xcd441a477d8ee6) (w 0xb1c13548ff8676 0x1a0c39349018b6a 0x240e16382648d07 0x241634087250cd9)) (q (w 0x241e337871f0d35 0x17ca484c5c90b49 0x1c7430b490b8b7e 0x243e0008679121b) (w 0x13f428081f30a99 0x244e15781e29223 0x1a0420e859504a9 0x19b431686230dba))) (q (q (w 0x16bc0c481c50cd6 0x19be38f866e922b 0x1b02489c2a91225 0x24361b78001121a) (w 0x107248bc71d0d81 0x246e2d98919892e 0x247636987250d65 0x11e422c491f8692)) (q (w 0x150c27f49218226 0x249611c82649247 0xacc0f149278b6a 0x122447b49298556) (w 0x24ae0c484f491ef 0x51c0a0828d05c9 0x187e310861e85cb 0x1c04201859109e1)))) (q (q (q (w 0x1acc310c6230da6 0x24b612385a48e03 0x1a44497c6fb0dc5 0x145c0c481c49263) (w 0x249e16389269267 0x114449ac5c10b49 0x2ec20344c7898e 0x78a49bc5b108ce)) (q (w 0x17042e1837f0a92 0x23dc49485e30bbe 0x1a1c150889891ef 0xe942a0837e9273) (w 0x24ee17f85770ae6 0x15c22a0c5410ae1 0x17e249ec57703da 0x10b42f9493f885a))) (q (q (w 0x250e035808c9283 0x22da4a2c931083d 0x24f42a748b78b6e 0x15dc42749478ae2) (w 0x6e24a4c43b06ae 0x78a4a5c205039e 0x24c4134494d8b8e 0x37c11c841f1263)) (q (w 0x25462d98497129f 0x1d6a449c0d91125 0x78a4a9c73f02ca 0x17c4494955927a) (w 0x1ae24abc7c70eee 0x256e33989598df6 0x146c1e381c9069e 0x18ac329495d844a)))))) (q (q (q (q (q (w 0x100a4afc1010ca7 0x2cc3ab49618616 0x1b5636a872692c7 0x1c9e30c86170001) (w 0x2596202891d0695 0x52c4b3c64b0201 0x165420349698c46 0x25ae34086d304aa)) (q (w 0x15cc2bb83910a9d 0x257602f895c92db 0xd324b7c7d710e6 0x4440a149718a32) (w 0x25d602c80fe92e7 0x25de014838d0649 0x25c2484c3f91211 0xc2c3f7497180be))) (q (q (w 0xc2c3fe49798fce 0x17c3af497b900a 0x18ac33a497d8eaa 0x25fe35d81c90ceb) (w 0x78a349c62b0d25 0x146c1a74981835a 0x4440964983878e 0x2e411c8254825b)) (q (w 0x18ae3158688930b 0x402344c90f03b1 0x2e44b5490f8166 0x26261828500930f) (w 0x261c202898b8302 0x10324c3c0b90da6 0x14541e3830b123e 0x1036421888710ee)))) (q (q (q (w 0x76248fc3c70691 0x6bc3fe498d8cf2 0x1464439498f8f9e 0x1b06360836e9323) (w 0xa9e15682a703c5 0xd22156c7130e21 0x2502388c30b0a2a 0x210c42089418b7e)) (q (w 0x6e42e1892c9327 0x24f410281cf03c6 0x9724cac17b0aee 0x1fdc15888df0b3a) (w 0x71c05280b90302 0x189c32786730202 0xd3435b86b90c4a 0x6b43ef805f0a32))) (q (q (w 0x1dbc18588f702c6 0xbfc444888310ee 0x116c0d1817b0656 0x161c204462588ce) (w 0x188c34586d304ca 0x265e35886b30c5a 0x171425e811308b1 0x77449d82e307f2)) (q (w 0xf1c388445992da 0x8e44cb8459110a 0x9ec0e787f50172 0x1db40dc85ad0616) (w 0x9c443f8875101a 0x24fc4a082bd0416 0x5ec19589930c4a 0xcdc28480490346))))) (q (q (q (q (w 0x1166233845b0676 0x161c2ca82eb04c9 0x1b4c33984030392 0x18b431186270d16) (w 0xd3435886b30d72 0x1f7c407805f0a32 0x16b40d181ad0366 0xa7c44c46258616)) (q (w 0x6bc13d880f0fee 0x2594343805f0fbe 0x265436c83b90c4e 0x1dbc059840d080a) (w 0x16b4185862511ee 0x250444188770856 0x1240bd832b05fe 0xcec19b85070a12))) (q (q (w 0x171425e85f2881b 0x25b40ee893b05c6 0x6e40e7860d110a 0x222449f820b04e2) (w 0x264c22c840d10fe 0xcdc284804902f6 0x78c2a384fe881b 0x17142e381cd06fe)) (q (w 0x82c13885f30372 0x5ec17f893f085a 0x142443f88890092 0x221a22cc33b0a0e) (w 0x13fc29b86258c1a 0x257444346b9839a 0x68c19584ff0a6e 0x1a04392864a8e23)))) (q (q (q (w 0x14dc4bb84fc92cb 0x1c444ae8887132a 0x10ac44186b90fbe 0x103422c89931282) (w 0x1240d1832b05fe 0xcdc20085070a12 0x116644786b2881b 0x103630586050819)) (q (w 0x95235cc2251265 0x16c434086d311f2 0x24ce059875e8e23 0x9524bbc88f0cd9) (w 0x240a4c9c5b10172 0xb4c45149038b6a 0x1daa4cbc5b501ae 0x1c4c35b499991ee))) (q (q (w 0x258a4cdc64f0d6f 0x27c12549638172 0x26764cd8100813f 0x1ce24cfc91d0811) (w 0x260a4d0c05f00b6 0x13fa4c1c05f133a 0xc14204499d8a8a 0x35c13549a38a02)) (q (w 0x7ac2f149a58b6a 0x1244ca838f1276 0x228407f438f8a92 0x269e46a864a8a93) (w 0x184400049a98812 0x1b4c20349ab8c26 0x58c07f49ad8c46 0x108c36e862d0c92))))))) (q (q (q (q (q (q (w 0x20344d7c5b701be 0x217c1f6832b04ee 0xd5428049b1881a 0x19e40ec818510ea) (w 0x90445386170c32 0x189c3488269047e 0x37c0fd84230dc6 0xcac40681b90b6e)) (q (w 0x21f402481a302f6 0x6041f6882b0f7e 0x9dc3ee805f1082 0x217c4d8827b0a0e) (w 0x145c43a49b1881a 0xf640e288851222 0x24410f83e306a6 0x1db433c816503b2))) (q (q (w 0x1d2c30b80b30c32 0x81407d878d1082 0x17c02c88a7041a 0x6e40b182c3058a) (w 0x8fc120827b0fba 0x19ac348826b04d2 0x1b8c31686270c92 0x16dc06f84230dba)) (q (w 0x68c0bd832b101a 0x21fc43e85070092 0x1341f6882b0f7e 0x26c413b880d135e) (w 0x103442f83ed0656 0xd4e44d867e841b 0x16dc06f89850846 0x19c230bc5b107da)))) (q (q (q (w 0x19e632786198e26 0x1244371c5f91111 0x1424195841d1232 0xf8c2e38954914f) (w 0xc6435c88850bea 0x430886130d46 0x34c23188410e96 0x17c027805900aa)) (q (w 0x40407d84070812 0x189c325866d0db2 0x222434086870c46 0x21fc2c485b31326) (w 0x16c41f6882b0f7e 0x4b2313c1630172 0x15c40f1854f0736 0x1ae444283e3127a))) (q (q (w 0x184c351831909da 0x1d2c3c681650c22 0xa543b680011082 0x13c02c80d301b2) (w 0x116c231801700be 0x40407d824f126e 0x19fc368896b0e22 0x18b431186490cd6)) (q (w 0x189c45386dd0dbe 0x6cc13887dd02c6 0xcac30b880d035e 0x21fc28481a302f6) (w 0x16c41f6882b0f7e 0xaf4371412d8172 0x253c4518491092e 0x6bc40685b701be))))) (q (q (q (q (w 0x140443a81890fba 0x1334195843f06aa 0x100428385090346 0x8343fa840d10be) (w 0x22b421146118302 0x16dc06f88a90c27 0x58c308461787da 0x217c10687f5025a)) (q (w 0x24c4211412d881a 0x16dc06f8239041b 0x189e31589928c23 0x3ea36cc52b1299) (w 0x101a371c407134e 0x5d44c94711934e 0x36c07f487f82e2 0x4b6305812c914f))) (q (q (w 0x215a48cc1551125 0x16c44c3896b0312 0x44c1bf494d8172 0x193638f864c92ab) (w 0xb14135496b8d36 0x15ec38849af8b6e 0x1c461f6842301f6 0x252a4d8c5bf0be9)) (q (w 0x37c405494b82f6 0x18344a5857710ba 0x10fc1ab85090092 0x26ce2668401081a) (w 0x221c4dac3ed1235 0x26de195860d10ba 0x181443088950f1d 0x32401580850286)))) (q (q (q (w 0x67422a83fd0026 0x14dc47b899506fe 0x15c411985250a7a 0x131c4db8577127a) (w 0x9dc138826f1362 0x3344d981af0366 0x1240bd832b05fe 0xd641ab85070a12)) (q (w 0x4b421f833506aa 0x1b742668401081a 0x192c392894c8057 0x258c3b180fb08ce) (w 0x9dc3e988f70fd6 0x216c0bd81af0366 0x2144808800810b 0x68c19582ff136a))) (q (q (w 0x98a064c1630a0e 0xaf40cec26b0b12 0x2144d8880104c7 0x1c42042c1a310c2) (w 0x23dc4b1876f08ce 0x203c44181b304ee 0x108c24885b71216 0x32404283ed083e)) (q (w 0xbfc34586dd0056 0x141c284817b0656 0x1034096843f066a 0xae0b184cd0802) (w 0xfb447b89370edd 0x26c443088830fee 0x5ec0d9827704e2 0x326306880a810b)))))) (q (q (q (q (q (w 0x1814042894b0aee 0xd5c284804905fe 0x1034096843f066a 0x18b436884cd0802) (w 0x82c4cc40858056 0x221c45489b10166 0x1814306885d10f6 0x21412f894b0aee)) (q (w 0x58c015862d0c92 0x1424024817b05fe 0x4b421f833506ae 0xae2668401081a) (w 0xcfa042c0d90ef1 0xbfc422812d8876 0x1f4c4ae885c84d7 0xe9419d88ff0aee))) (q (q (w 0x181442943598656 0xd64135843307fb 0xac28480490346 0x131e3068948881b) (w 0x1834388c605110d 0xcfc1d2857711ef 0x26c42068417098e 0xbfc1058205035a)) (q (w 0x103601585090092 0xa1c263c1f70569 0x103c2ef85db1252 0x15dc38848ff8b4a) (w 0xbfc4a4833f074a 0x9c44d884170056 0x1240bd840d0372 0x259412a47118a12)))) (q (q (q (w 0x4024a6c1011203 0x1834388499980ae 0x26ce058876a8e23 0x178c28c8487122a) (w 0x7b44b785b3092e 0x1fcc0f581e9133a 0x86411a883f110e 0x1464058891492df)) (q (w 0x1e1c3a785b3092e 0x255c02f88930f1e 0x255e05888d6922b 0x20e43af82cb0312) (w 0x245446388430efe 0x177c0a482951252 0x14dc2cd840f11fe 0x68c4b78571132a))) (q (q (w 0x9c44d8826f04e6 0x58c10c817b0372 0x25be30287de922b 0xebc1d283ab122a) (w 0xbfc21f833f06f6 0x26c420b84cd0656 0x1240bd81b904e2 0x245421d83fc922b)) (q (w 0x26c413b802b0a0e 0x5ec20681b904e2 0x183438885090092 0x25241d2833e8e23) (w 0x245617f85690aee 0x253c4858497110d 0x1fcc19f85b70756 0xcac17f89491016))))) (q (q (q (q (w 0x73c3068417122a 0x68c38881af04f6 0x1c4601585090092 0xcde19b843b1089) (w 0xff24a4c91510b9 0x18344a484331282 0xac2848049039e 0xe3c0f149498e22)) (q (w 0x213c2e085c306fe 0xcec215895d0b4a 0x21343e8843f1066 0x68c266832b05fe) (w 0x6e413785070a12 0x255a1c7c04902f6 0x6243c187630596 0x215c0a482951252))) (q (q (w 0x103c29b88ff0bbe 0x21744ca85710b36 0xeac1ac895d0432 0x21840b183af074a) (w 0x9ac42d87eb106a 0x26c41c784330fa6 0x9dc139827104de 0x1c4419b89490372)) (q (w 0x68c0bd832b081a 0xac28385090092 0xb2e2db894e84d7 0xcde211859504d1) (w 0xcda1acc60d1109 0xcde2db868b0dba 0x1424305891506b1 0x814024826b0056)))) (q (q (q (w 0x9dc0dc43598866 0x1240bd827b06b2 0xe3e305885086b3 0xd66135802b06b2) (w 0x10360c48519038d 0x103e316868b04d1 0xae135802b071d 0xe3e42f89511019)) (q (w 0x10ae32888e504a5 0x266c07f468b8af6 0x1a0445f891a8e23 0x192c31686230dba) (w 0x17c3ba46238c92 0x3340a3462d8efe 0x25c44ad840c8d03 0xb642fd46dd80be))) (q (q (w 0x9e44ae87dc91cb 0x16c4a1874a91ff 0x58c45f80ff0eda 0x6e4324867f03a2) (w 0x171c105872f03c6 0x18442f985f9066e 0x20344a5888901be 0x217c0bd81a3071e)) (q (w 0x2c4311810083a3 0x1e340a381650eda 0x15dc49e88930466 0x221402f81631112) (w 0x9cc47f87dd0bf2 0x74413c81b304e2 0x182c3fa885f1082 0xe941d7833b066a)))))))) (q (q (q (q (q (q (q (w 0xcac0d1837b0756 0xd6413585090092 0xbfc219812c83a3 0x12401581d1025b) (w 0x74630687f28057 0x1692106c5b70419 0xada135c291051e 0x171c47242b7850e)) (q (w 0xae40ee82ba86b3 0xaee30488688573 0x10f41ab886b0aee 0x24fc2fc83ab067e) (w 0x5ec0dc820b1362 0xe3e024894b05fe 0x1392311c3ed0c21 0x239622d88938296))) (q (q (w 0x10e430883ed109d 0x21a43f9880b10ba 0x18441f6885091ff 0x1fd4406885f0872) (w 0x24ec47f860910d6 0x14ac2e285bf0db2 0x23fe195817b0346 0xcfa48ac8d304a5)) (q (w 0x23fc2f983ab087a 0x252c1c7827b035a 0x12417f85090056 0x215416587ec9287) (w 0x17cc24889431006 0x252c19581a311fe 0xe3c0d6827b0092 0x3ea165c5090056)))) (q (q (q (w 0x54c05c819d1142 0x200c3f6884701ae 0x23fe26184af0f0a 0x250e434860910d5) (w 0x171436c893b086a 0x68c47f85f30a56 0xaf44a0843302f6 0x9ec0d682cb127e)) (q (w 0x1424024894b071e 0x24f44a142cb8056 0xeac19f8357087a 0x24fc2fa85f90db2) (w 0xb2c0d982711362 0x142402482ff02f6 0x188c42942cb8056 0xcac21a843910c2))) (q (q (w 0x89428d81c8871f 0x1cbc443866b0c47 0x37c1d283370aee 0x17c21a8861067e) (w 0x9ec0dc87df040a 0xcac0bd838f0fee 0x203c21e884305fe 0xb2c0d1804910da)) (q (w 0x1b7219bc5090056 0x25a4045438f8616 0x102400f80230da6 0x70a369c305064a) (w 0x14040c0824f120a 0x14dc44482a10da6 0x24f42b882190466 0x214c05c85b10aee))))) (q (q (q (q (w 0x1b4e3ef884300be 0x193c4c388e50201 0x19c433687130e4a 0x221c112851b0392) (w 0x17c1c788770da6 0xe941d785b10172 0x210c1f683710756 0x10f4430833f10a6)) (q (w 0x9dc3fb84350872 0xcdc0d781b30fbe 0xcac0d182cb10da 0x1424283804905fe) (w 0xebc4aa41af8056 0xbfc45881470286 0x14041ca84fe8597 0x7244ad834c866f))) (q (q (w 0x185a1c7c05f0616 0x13c2283c0b302b2 0x164c27946718b0a 0x15ca36ec2550da7) (w 0x2692458c5770722 0x152616380d70a92 0x146c0e486790201 0xcd421f48e580be)) (q (w 0x17c0e448ff8676 0x1d624a0c51b127f 0x11bc20349498166 0x3e64d380f8929f) (w 0xd424a8c4eb0a1d 0x3e4204491d923a 0x101a07cc14d0166 0x1d024aac88b1196)))) (q (q (q (w 0x17da4abc05f00b2 0x16b4204495b896e 0x12dc16f85f892bb 0x261e1d6856692d3) (w 0x14324cac89d0699 0x1c7c387499b89d6 0x1b5636a85d28e1f 0x23b4278440b8816)) (q (w 0xfb44bc84088e3f 0x232c20148ed8682 0x1c0e3898702934b 0x85a35ac70f0d69) (w 0xcac287421780ee 0x444149470f8346 0x26de29b85dc936b 0x17d24dcc03f0a1d))) (q (q (w 0xf2c1a849bb8b32 0x187e30f8000937b 0xb5a0a3c077028d 0x1ad41a742d785ba) (w 0x267e4cf834c8d6b 0x4c234fc6a10d3d 0x7a411a49bf8042 0x16c405d894e846b)) (q (w 0x270e275850a9383 0x19824aac3ed12a9 0x156c36c46618d42 0x144a4e2c5f90bee) (w 0x17da4e3c5f30b32 0x163c2dc8267057a 0xdbc48b86a49393 0x23444e246a58632)))))) (q (q (q (q (q (w 0x140a1acc55306b2 0x17da468c5db0b32 0x245e36c81e305b2 0x272e420830b10e9) (w 0x273601081f1033d 0x273203dc3b500f5 0x5f412549cd82f2 0x172e29585ca8497)) (q (w 0xffa19fc2ff067d 0xbf419443018602 0xc9617e83248653 0x6e2193c2fd064d) (w 0x149c2b341b982f6 0x152e292854a87ff 0x153a2a6c5250a99 0x5e40cf45258a4a))) (q (q (w 0x66e0bc819a833f 0x27a0d0c1790341 0x149c4c3409f851e 0x14d628f85348a9f) (w 0x6a20d5c1730355 0xbd418c41a982e6 0xcce17b83328633 0xc5a198c2f70661)) (q (w 0x1484274431785ea 0x6460b8819089d3 0x26ba2b3c5b11309 0x16a44a7498581ce) (w 0x77e0ef893a929f 0x1522165c1670595 0x14641c7454982a6 0x160e2c189c8871f)))) (q (q (q (w 0x230ec61d0001 0x186c00046158c2a 0x6e314801a8003 0x26230dc6410131) (w 0x191404c46298c86 0x76633b81d88133 0xdba140c6950501 0x1afc1b746418d7a)) (q (w 0x1916361836e8c87 0xdba33bc6c506dd 0x1bf4274436f8d8e 0x1a5638b859689d3) (w 0x165a35ec71b0b2d 0x1cbc32e45978e32 0x186e397861a8cbb 0x1a52314c7250c51))) (q (q (w 0x1c4c31e46958e4a 0x194637d86508c7b 0x26232fc6fb0cbd 0x1a8432d40998df6) (w 0x18fe350863e8cb7 0xa0200dc6a10035 0x1c8432042818d42 0x18d639186348c83)) (q (w 0x76230ac7230c29 0x1c8c32141d98e46 0x18c638e86308c87 0x1aaa333c71d0ccd) (w 0x1c3435346a18e3a 0x1aae38686cc8d4f 0x1912000c70d0001 0x1bbc35646458e1a))))) (q (q (q (q (w 0x1876377861c8d5b 0x4a33bc6ef0ced 0xbf4009437786ee 0xbce179801285fb) (w 0x4a17fc2ff0025 0xdcc00943038606 0xdf61be801286e7 0x4a35fc7cd0025)) (q (w 0x204c00946c39046 0x1b1e40b80128d8b 0x4a366c82d0025 0x20a400946ef9062) (w 0x1bf640d80128df7 0x4a386c7fb0025 0x1f940094713903e 0x4e3ae80128e2f))) (q (q (w 0xdfa008c01106fd 0x241bf47198f3e 0x3e007837e8013 0x27a1bfc7b90e31) (w 0x1e74179409f82fa 0xc0e0bf830285e7 0x1afa274c17709d1 0x1ecc36146bf8f26)) (q (w 0x1b163d186c48d87 0x1b32363c7a70d8d 0x1f1437746cd8f82 0x1bee3de86fa8ddf) (w 0x1c3237ec7ab0df9 0x1ebc389470d8f36 0x1c5e3cb87168e27 0x1b72009c7530025)))) (q (q (q (w 0x237412846dd8312 0x8ec34447198312 0x94c0c3871b847a 0x223c38c471d849e) (w 0x99a38cc5af11c2 0x99a390c2c501ce 0x8b415a47238d26 0x178c2ed85790b86)) (q (w 0x12cc00747258a6e 0x7dc2ef472f8952 0x15ca3cfc54b0ebb 0x84c17147b98aa6) (w 0x1f362df890b0bee 0x107c1fa832f0e4d 0x127c33b47e58842 0xc2c42147fb8946))) (q (q (w 0x1e7c2ed481390ee 0x1dfc16287fc8f3f 0x8f4082861a902f 0x8e448a88b68c37) (w 0xc1420a481b858a 0xfc41f7890c903f 0x208e4d3840487e3 0x119c05988298202)) (q (w 0x235447c8252905b 0x16fc2fb483191c2 0x25e04b810891bb 0x722486c2431369) (w 0x1a2249dc0ff04c2 0x71c132818b047e 0x12ec1fc892084cb 0x3ac05144bb8b82))))))) (q (q (q (q (q (q (w 0x2fc087824507f6 0x19d4329893a8147 0x2ac06d861e81d7 0x91608080ff016e) (w 0x1a2606880ab01f5 0x344490c24104cd 0x261e22e84029277 0x33e05580cf01f5)) (q (w 0x101c2ca858704cd 0x192c32488d5113e 0x99a4d7c0d701f6 0x170c2ef49c98b2a) (w 0x191e0008646939f 0x177a4e8c4911215 0x29c30e49d38732 0x27560c284f2814f))) (q (q (w 0x275e02f830b06a1 0x1bba4ecc1a704d1 0x1bbe4418009001e 0x35602780d501fd) (w 0x99a4edc05f01fd 0x198409a49dd81ae 0xbe417a840293bf 0x1b2632086c893c3)) (q (w 0x85a0f3c1e70a69 0x154c485421785b6 0x278e405880f0a6b 0x25c24f2c2df11b9) (w 0x13ca4f3c2f705ea 0x83c48949e98a42 0x71a4f5c17b0a4e 0x2f24f6c17302e2)))) (q (q (q (w 0x278c40640bd8c8e 0x15405b81008c8f 0x27c626185f693df 0x1e324f9c59304cd) (w 0x15da4fac8890986 0x17c0e349f78aa6 0x3c008870c93f3 0x16742ef49fb8012)) (q (w 0x79c27c49fd84ba 0x280629685da93ff 0xbf24f4c51f13d1 0x17c0804a038052) (w 0x229e02788a6940b 0x24008800f0d85 0x62c02a81ca8d87 0x282630c81c8940f))) (q (q (w 0x282e08086790395 0x280a506c5530a21 0x60427c4a0382f2 0xe0c1c38620941f) (w 0x147c29084f09423 0x284e2ac890a8a3f 0xabc50ac53f0cb1 0x155419d83b6942f)) (q (w 0xf56260807907aa 0x19ea50cc52d0af1 0x143250dc21b043e 0x232250ec5570366) (w 0x119c42f87630562 0x3c37e4a1f88ca 0x288642d80110012 0x288e218859f0a15))))) (q (q (q (q (w 0x3fa512c3ef0805 0x1adc1a84a278ca6 0x83c0f14a298c9e 0x16642e1850f0a16) (w 0x28ae2f185df0a7e 0x1772516c6051085 0x443624a2f8b86 0x210429a8a2c9463)) (q (w 0x28ce02f85358c16 0x23744858213122d 0x237c4be4a35942e 0x28c251bc45b08ce) (w 0x237c2448009001e 0x28dc4d780b312fa 0x20f42df84b9097e 0x16b43058841145a))) (q (q (w 0x18b440b84331066 0x18b602f87fd0376 0x28cc31684c31459 0x18b602f883904ee) (w 0x177241ec5570a21 0x25f60f189130a7e 0x191a516c60510ed 0x9dc2b485e50c16)) (q (w 0x33c4f787268c8f 0x181440740cf81aa 0x191e13b864701ab 0x280a518c9a70805) (w 0x12244fd4a03801e 0x202425c84bf1192 0x182c40680d50562 0x1ffc4bd882d0eb2)))) (q (q (q (w 0x18b432382770866 0x20262cc850c8c8f 0x142a4fdc5530be6 0x154c01585f30b32) (w 0x22840ce49fb93f6 0x27ec1fe48a181fe 0x116c4144a338866 0x19dc1f78986946f)) (q (w 0x275c50d83bb0782 0x235430c86b70392 0x14642d6864b0c9e 0xeec4eb46778616) (w 0xe3c07586bb0666 0x229c12286af05d6 0x28e615f85190cee 0x147c38382eb01d5))) (q (q (w 0x28f64fd87c29477 0x28f451c89fb105d 0x14642d682c71476 0x241c1784a398616) (w 0x23fc2aa8a22920f 0xac405188e30dde 0x22243b7878f0976 0x1004266860b13f6)) (q (w 0x35c066830b105a 0x28e51c86051142 0x13d2511c6af0665 0x5c40bb89ed12ee) (w 0x286c0c281ca92ef 0xccc35486ad03b2 0x1adc4eb834d0776 0x98407f864f0c32)))))) (q (q (q (q (q (w 0x14641858977057e 0x9860d381a50b5a 0x1704377c0110ddd 0x1f1451588df0676) (w 0x28e615888e31106 0x1442377c8830ddd 0x1bbc441c5550676 0xac44718a3908f2)) (q (w 0x18144fd88890ede 0x28c0d1882d0c16 0x2282051c5350616 0x27ec516453581ae) (w 0x191c3168a330146 0x214c26187808147 0xb1c16284331467 0x10cc3028a329473))) (q (q (w 0x28e651c88a101ae 0x28ee42184c30efd 0xb1443b84c30f0d 0x10b45064a3d858e) (w 0x18142198853147f 0x191c3168a390346 0x223c28f4a398146 0xe3c4b88a1b0d66)) (q (w 0x91430e86af0666 0x25dc453868913de 0x1a262d6830b0a32 0x79c22e870112e1) (w 0x1abc385836f0666 0x1c0628c830b0b5a 0x290644084c30f11 0x1dea29ac2c50a69)))) (q (q (q (w 0x1a22521c82f0986 0x3ac35d83510776 0x25dc15f82eb0cee 0x3ae2d6830b0a32) (w 0x87c0f3867104c9 0x1a4c33a888f0392 0xeec4eb86bb0d66 0xc2c28c897706c6)) (q (w 0x1bdc26b41e78b5a 0x1c0435b84630782 0xc2c199838f12e2 0x86c4bf42658d5e) (w 0x9941dd81e713ae 0x36c06885190e16 0x18640e341e79142 0x91430f864f0316))) (q (q (w 0x228406880db03ce 0x14644bb860b01d6 0x27fa075c5ad0616 0xa544fe41bd837a) (w 0x6f40e582f10302 0x223c37b84d708b6 0x1acc35b869f0cea 0xd8c1dd89d70d76)) (q (w 0x146418585ad0c16 0x118c1e084d6837b 0xdbc1f8898683cf 0x1adc46a86f703ce) (w 0x6f419989710d66 0x91405286af0e16 0x14644bb810113de 0x9840d385ad0616))))) (q (q (q (q (w 0x2dc1f841bd81d6 0x13541dd88290806 0x1bd41a881e7048b 0x193c32688d50d6e) (w 0x3ac0d381bd0c96 0x27d4185851912ee 0x124451d8a411486 0x210a075c5ad0c16)) (q (w 0x9141a84261947e 0x14644f381e70a3e 0x1adc37a82610616 0x68c0d388d5111e) (w 0x192c327864d02e6 0xb1406b80ff1142 0x12442b485ad01d6 0x79e0d18a3e81d7))) (q (q (w 0x130c3c380d71142 0x18140758a3d10ee 0x91615888e281d7 0x191c05180eb1471) (w 0x183441f40a38c5a 0x2642130c05f01d7 0x19e407f42658a36 0x183442743338392)) (q (w 0x183413b880a86c7 0x275a26ac0a3071f 0x192c35981bd09a2 0x177c296845b0c42) (w 0x221c2df82b10cb2 0x1dac3058605110a 0x213c18585ad105a 0x21cc41388790866)))) (q (q (q (w 0x3ac130860d04ca 0x28e0b180a309aa 0x6f612e89cd0251 0x21ec008800f0df5) (w 0x5f449a837e84c3 0x6e226ac30305fe 0x1886287850b041e 0x1834316c60b1109)) (q (w 0x19364e986588c8f 0x1ca051c4370145 0xeec1e084410c72 0xeac1a784c90792) (w 0x124428881370656 0x197435b89fb0aa6 0x193c0d181a5034e 0xb1407f88a10c92))) (q (q (w 0x2064266878301ae 0xeee02f816310b2 0x1b640f182d90be9 0x8ca1e0c22f0456) (w 0x217c50b89b105c2 0x288445883c10c16 0x27ec2a984c5097a 0xeec3d5885b0376)) (q (w 0xeee28c82771002 0x22e21e4c559128d 0x20d231cc53d090a 0xeee05188570776) (w 0xeec338c60d10b9 0x196c08f43bb8146 0x8ac03b808e8cef 0x156c17085f480ef))))))))) (q (q (q (q (q (q (q (q (w 0x19e63028860811f 0x217a1ddc0a30776 0x1bd605186898c16 0x28c37bc2771001) (w 0x1c2e24889fa8e03 0x16921e0c3c10aed 0x116c50f4977889a 0x21c014836092ff)) (q (w 0x29412e81bd033e 0x1e0c121828d135e 0x13141d5897d0466 0x15dc48582bd040e) (w 0x28841e785591362 0x91415888df08f2 0x285c2df87ab10b6 0x215c21d88450b5a))) (q (q (w 0x244c3268a20810f 0x1e0c25e855b0ab2 0xaf416288dd1362 0x6f62df87ab10b6) (w 0x232432684bd0919 0x1e0c0478913122e 0x1d8c05981bd135e 0x21142d6897f010e)) (q (w 0x21842df8a170876 0x216c0dd84cd0c0a 0x28c0b188570f56 0x19c437a87010776) (w 0x35c3c140878146 0xeee1d483fe837b 0x13c237ac5ad135d 0x1c062d383090a62)))) (q (q (q (w 0x99a42dc9e11029 0xc9a4bfc0d7058a 0xb1409b4987872a 0xd24408413781ae) (w 0x6724c8c2f705ea 0x14324e9c0d7058a 0x27fe28589ef835e 0x14dc2ed4a1f8bca)) (q (w 0x28ee30087de9473 0x102e2c585910815 0x26e251ec5310ba5 0x14b427849b9807a) (w 0x26ac3518318947f 0x14ec0cb84fe9483 0x291e16b89b0948b 0x1432524c60d0fb5))) (q (q (w 0x2582525c50b0056 0xb842fb49618b5a 0x293e27584fe949b 0x1f72528c4eb09f9) (w 0x10dc3e74a538c16 0x295e0db895094ab 0x187a52cc4eb1495 0xdbc3f280d301ba)) (q (w 0x1c7c2044a5b8d82 0x297e185840494bb 0x111e2218447080d 0x1cfa530c0df0845) (w 0xee41f2834b00b6 0x1692531c2f505ee 0x177c4154a6589d6 0x18ac44c82950542))))) (q (q (q (q (w 0x16c405c84090db6 0xbd417c8433102a 0x299e22784570ff2 0x119407f89a713c1) (w 0x1dec41580d70b52 0x20b43ad811311be 0x207440a805f02c6 0x10dc21a84331022)) (q (w 0x299c3f1827b0f96 0x113c22b87f905ea 0x20b60ad882c94cf 0x119c411c82301f5) (w 0x2072534c0b302b6 0x16a44f04a6b8bfe 0x22643f149e188ca 0x100421f4a6d852a))) (q (q (w 0x1d6c089877a94df 0x16dc11c80b10e42 0x29ce13d87e294e3 0x3ec02f87cb14e2) (w 0x1a4c06f816301fe 0x204453086e50ca6 0x29c62db82f705f2 0x3ea53ac0b101f5)) (q (w 0x17c3e54a7782c6 0x206253cc27b01fe 0xee41a54a7194e2 0x1f2c0a5805f09ca) (w 0xbd417b827b14f2 0x37c227845314f7 0x1b8435b86e50ca6 0x16dc17b82f914c2)))) (q (q (q (w 0x10e440a4a7d903a 0x16c42044a7f8172 0x1f8c53f8439102a 0x2354538881d14fa) (w 0xbdc4088a610dbe 0x20642db82f505f2 0x2cc233840494e3 0x177c46f8a6c94fb)) (q (w 0x278453e882b0eb6 0x18ac46a843b102a 0x207453086e50dbe 0xbe417b8a71087a) (w 0x16dc227845705ea 0x299e3fc8a671032 0x16dc17c82f714c1 0x29c6473825294db))) (q (q (w 0x139253fca611031 0xf844084a8187ca 0x2a1619a850a9507 0x1b92543c5530be5) (w 0xbe417b842713be 0x4400482f2884f 0x2a2605d825293bf 0x1d6a545c1f30335)) (q (w 0x13ec20a4a8d821e 0x156426285f889f7 0x298e5318a82951f 0x1dea391c7230dc9) (w 0x15844d84a83951a 0x24a408d8a8d85c2 0x1e7424385df050e 0x22548c5bf104a)))))) (q (q (q (q (q (w 0xa1c48b864d098a 0x46408a81dd03c2 0x4562df88250f3a 0x20ba548c2f31522) (w 0x2a465488a938c0a 0x2a560738499084d 0x207208ac1151525 0x24aa548c4391522)) (q (w 0x78a495c2fb05ea 0x4440478295142a 0x35c315877b1132 0x2e420188230db6) (w 0xbe4412879d0b62 0x29b250ac5bf05ea 0x208404385ad134a 0x97413d81990f96))) (q (q (w 0x28543f182b10186 0x1834417882702c6 0x45417a82f90c0a 0x1c542da882e934b) (w 0xbec17c85b90b7e 0x18ac44c82950bbe 0x2e420486db0da2 0x16c411c82f505f2)) (q (w 0x177c2df8a92942b 0x2a662df808e952f 0x1814306882f104e 0xa1c494811b1537) (w 0x4544d2845b152e 0x205417988250f3a 0x4563fc8a671522 0x26962df82e112b5)))) (q (q (q (w 0x226434388f10811 0x16c417a82f90172 0xa1c08c82b10fc6 0x26fc12e4a97852a) (w 0x8e420487e3014a 0x1a4c46a82670b02 0x37c53686e50dbe 0x46c0b384351032)) (q (w 0x20bc2e185b5058e 0xbe424188c90bbe 0x208a4dfca9705ea 0x206406f81590166) (w 0x116c54ec2f5086a 0x1d6c08c82910bbe 0x45440e8a97137e 0x299c3fc8a91102a))) (q (q (w 0x157c2f9411585e6 0x24302882f098a 0x207441288df0912 0x46c08c859d11f6) (w 0x299c08a809f051e 0x10d440c411585e6 0xa463158706851f 0x10cc40c42f384aa)) (q (w 0x12fc549881c937f 0x10d447f44ad895a 0x28425684310866 0x2764128011013a) (w 0x12b62ef83990bb9 0x13142fb409d813a 0xb1c162882f0ef6 0x5745414a91857a))))) (q (q (q (q (w 0x2cc30b415d82ae 0x2a4e2db8a949507 0x29e4246843b1021 0x99c11c87e30bbe) (w 0x1b9406f86530d26 0x1dec0878a610b6e 0xbdc40e815d1526 0x2a442db810305f2)) (q (w 0x12b641284ad0022 0x116c2418a9d0eb5 0x12b421c85df102a 0x205204ec09d1032) (w 0x12b617b84390a0e 0x39c2528153084d 0x12b43ad810f0ef6 0xa3c16385b50206))) (q (q (w 0x2a56302881c884f 0x2772213c82f084e 0x16fc21349dd8472 0x2a6c489409d813a) (w 0x28543f144278fc6 0x1b6a091c2b10246 0x2cc53e84670cee 0x20540ae81230eb6)) (q (w 0xbd421a8433103a 0x1d6a091c2950206 0x22643f182b10a0e 0xbdc53686e50c56) (w 0x2c4213415d852a 0x20943ce865314ee 0x207453086e501be 0xbdc3ad8117095a)))) (q (q (q (w 0x45e2db828705f2 0x54c21c8a931039 0x45c087877b058a 0x48c40c815d102a) (w 0x1fe408a809d0206 0x182c415409d94ce 0x209a081c09d103a 0xc04532410f8c1a)) (q (w 0xbdc21a8a7e822b 0xb4c4ee411785f2 0x116c06f8a7a8247 0x10f442d88191022) (w 0x20aa169c4350872 0x233a213c09d0c02 0x206440a8a6d0172 0xbd417c84350872))) (q (q (w 0x24ac0c482f2895b 0x1f8c2d584ac85e7 0x40c04e882b0ff2 0x54c25b877a8a0f) (w 0x235435b80ff05a6 0x1b842d4805f0ca6 0x205440886e50dbe 0x10e421e81170f96)) (q (w 0xa3c06f85b704f6 0x40c213882f0a0e 0x2763fc809d1056 0x105c21a80a31039) (w 0x8e405c82f28147 0x20842d680a30fc6 0xbd417b891e8147 0x45e05c84088207))))))) (q (q (q (q (q (q (w 0xbd417c827b0fc6 0xb4e21a8a94851f 0xb1409a865f0d21 0x2042179c0d712fe) (w 0x109e41084370a2a 0x6c4287450789d6 0xcf428d85070f96 0x27ec169882e8a0f)) (q (w 0x10d440e8507104e 0x238a283c4371022 0xec408c800f1252 0x143c285826b036a) (w 0x114c00588250f3a 0xb4c506882e8233 0x208428c87cb0362 0x204419e811909d6))) (q (q (w 0x4662838429086e 0x2084169c1b112a1 0x209c28d85150f96 0xcf421b88110232) (w 0x141e21b88108233 0x209c19e8951084d 0x1f2c28d8506884f 0x109e41384270362)) (q (w 0x141e21a8a6b105d 0x2084275850b0aa6 0x1f2c21b88110a32 0x464415833d0362) (w 0x28342834677884e 0x46441584270cee 0x265c5394119867a 0x3be077877b02aa)))) (q (q (q (w 0xa3e35988d5051d 0x4f4025804d069a 0x3bc21884530996 0x14445068555105e) (w 0x28c2d687cb0362 0x10cc21b88151022 0x167c19e82f505ee 0x3be40e84eb1042)) (q (w 0x16b4081828f0f95 0x10dc40a88110146 0x3bc41388210866 0x3be21a84eb103a) (w 0x20ac081c53709fd 0x23540e389e10302 0xd3435d86b30cea 0x10cc40a80a300be))) (q (q (w 0x143c0d182f505ee 0x248c1928500827b 0x71c4f081811056 0x28c02f867511aa) (w 0x264440a86bb0d66 0x209c1e388110866 0x204421a881d027a 0x68c0d884370f96)) (q (w 0xcf408c80ef0a1e 0x28e04e80030ff2 0x17c1a6889d14c1 0xbdc13d87cb0a36) (w 0x3be2db82f505f2 0xd2a08cc4cd087d 0x3bc07b815f079a 0x11c437486ab14f2))))) (q (q (q (q (w 0x1f8c20484030166 0xbe41b482f7095a 0x37c1b6836505ea 0x1b7c46a86e50ca6) (w 0x207453686e10d6e 0x4f6163826681ef 0x1b9434980f70b02 0x180408c80df14da)) (q (w 0x204440c85b7102a 0xd2e0b18a78851f 0x1f8c1b2c2390279 0x1b9434986530696) (w 0x10e440e891b01be 0xbe417b8811051e 0x45a147c8190b6e 0x45e17a82f90b62))) (q (q (w 0xda6147843d1529 0x3c548858104cd 0x177c22d844f10b6 0x20ac15885bf0c9a) (w 0x209453e89e10eb6 0x37c1b4882f05ea 0x1b7c46a86e50d26 0x16dc17b82f914c2)) (q (w 0xf021b6c8151032 0x1dec39f855314c6 0x3bc0a9815f104e 0x37c412879d14f2) (w 0x1b8435b86e50ca6 0x16dc17b82f914c2 0x20421e3c43d1022 0x20741b6843b0696)))) (q (q (q (w 0x29843728653078e 0x16dc17c82f701be 0xd2e1b4882f1032 0x287a087c553021d) (w 0x207408785f50b32 0x45c15e88150872 0x1b7c34988d504ce 0x8e406f8a610dca)) (q (w 0xda4417834b0fc6 0x20642db82f905ee 0x2763fc80a3013a 0x3fa051c25b09fd) (w 0xce4169410f80b6 0xd2e11c869485a7 0xbd417c89a901f5 0xdb600789de86d3))) (q (q (w 0xdb2213c537145d 0x7e42a6436d904a 0x12b62758500889f 0x94a265ca710811) (w 0x37c09e450791c2 0xf1c300882e827b 0x235408b87e31056 0xbdc17c8a610dbe)) (q (w 0x1fe421a88190b6e 0x26721e3c439102a 0x17740f1859903d2 0x15e41048913084e) (w 0x1e7453185370ae2 0x3bc4134677904a 0x3dc2d688210cee 0x45c3f183c70b9a)))))) (q (q (q (q (q (w 0x1b7c37088d50d6e 0x205440885b714c2 0x10d421c843d1032 0x1fe417c82f7099a) (w 0x3de2d7892a81df 0xf1e077860d1039 0x29b233bc2a104a1 0x10ec40a89e11196)) (q (w 0x2064077881d0ff2 0x16b427b46ab886e 0x19644db852d1042 0x209617d82f50b7e) (w 0x287c0c085a104b9 0x18144178553104a 0x29405c888f0fc6 0x29b430b815d0dbe))) (q (q (w 0x20ac21d881502c6 0x20743fc82f70d56 0x20641e3882701de 0x1b4049415d886e) (w 0x131425e836d07be 0x8c40eb888d138a 0x16c3ad873f12a6 0x294058877b009a)) (q (w 0x58c53b897f01fe 0x68c15e813d105e 0x1f8c11c861104ce 0xbe43ce82f704f6) (w 0x37c1e38827013a 0x29b437286530d26 0x20740ae88110b6e 0x20ba04ec7f901de)))) (q (q (q (w 0x208452c8553051e 0x1adc04e87cb13ce 0x1fe420b8a6d0dc2 0x57440883c7104e) (w 0x3f204ec0ef103a 0x2e408b813d934e 0xdb61588256851f 0x26da308c0ef1529)) (q (w 0x2962355c5bf0562 0x209c043875b8aa6 0x3bc40e809d078e 0x1e7652189fa8ef7) (w 0x1dec3f1828f01ae 0x10cc40a8611105e 0x3bc40e83c7104e 0x204402f809d1032))) (q (q (w 0x29ca147c7f902ba 0x2744df4117822e 0x2e40b181008c23 0x205408b86db0ca6) (w 0x1f2c077881d0c22 0xa3c3e58a73051e 0x274c3ce882e8ef7 0x6040eb81a31206)) (q (w 0x9ec3f182390ace 0x13402d873f0462 0x1b6c349862b0ef6 0x1f2c3088815022e) (w 0x204404e8819051e 0x1fe41e3882702ba 0x15da04ec0ef103a 0xea42b940ef879e))))) (q (q (q (q (w 0x60428241178af2 0xa3e2ae857282bb 0x13f21d4c5590aed 0x167c1e3c5011516) (w 0x1cfe2df8a388c23 0x1dee278845b1401 0x6aa3cec4b31425 0x7c40cd46678cce)) (q (w 0x209616f82748ff3 0x22a242dc60910a1 0xf441e4488d8172 0x22cc13443c986e2) (w 0x2400886c6913b 0x2432363c84d001e 0x78c36c82a705b2 0x4aa426c22f0456))) (q (q (w 0xffa465c48100da 0x8a42b948cf8412 0x24362f189290aae 0x246e16782d111b1) (w 0x7bc48fc0290335 0x176c2cc84ff09fa 0x99a495c53704ae 0x27c24a9c5810af6)) (q (w 0x99a4c8c5bf05c2 0x227c06f85b71166 0xa0c0f149979136 0x26a62ef85db03ee) (w 0x244c49489b30fe5 0x213a4d9c87b0f7a 0x2c405c876b090e 0x21ec0048260937f)))) (q (q (q (w 0x21ee0a68a7484c3 0x94a4eec6930db5 0xe84198471b8e36 0xf6432c848a93bf) (w 0x4ec044808b03da 0x1ac09481310226 0x17dc17082a7122e 0x1cdc3e1877102ca)) (q (w 0x124424b84990ea2 0x294059804d00b2 0x16e407d80ff1116 0x1a4434a8651125e) (w 0x16dc06f82690d1a 0x1ea40b185ad07da 0x10ec21b87ad0f4a 0x9ec3cc8791087a))) (q (q (w 0x5bc0ba817304ee 0x222a035c1770f6a 0x13d209dc691125e 0x6cc4cd43d98616) (w 0x1cde02c81008917 0xc924cdc537149d 0x13fc27e847f0332 0x13ac12b85370872)) (q (w 0x146c28c87bb0f62 0x10f413d87910f42 0x1eec4cd87b093c3 0x10f43d0851b0a32) (w 0x9ec3c889e104b6 0x1e940ac890e93c3 0x16fc47d84390ea2 0x227c32889030f86)))))))) (q (q (q (q (q (q (q (w 0x5cc0e3866b0ce6 0x1e444f0817102ea 0x19ae13b879904f6 0x17c487c43d0f41) (w 0x19ae13d87910cd6 0xc924f0c0df04d1 0x155425d84fd0012 0x1eec3a88537048a)) (q (w 0x27b4080851b0166 0x1a3c34886190ca2 0x1eb452c84eb0f6a 0x1e8402f87a50cd6) (w 0x27b60cb899c93cf 0x1f0c2618561122e 0x14d43b889e71206 0x13ac52c87a100be))) (q (q (w 0x1ea40438433086e 0x1ed40b7817502e6 0x1eb413d879102c6 0x14d613b87990cd6) (w 0x158432c8545122d 0x1d443e187710562 0x2cc24884970932 0x1ec43d28a591116)) (q (w 0x17c3d0806b0876 0x194449780ff01f6 0x16dc06f82690d22 0x5d40b981630a6a) (w 0x9dc3cc87b502de 0x9ec3c8866b0f5a 0x14d62bf842080d7 0x1efa335c5531361)))) (q (q (q (w 0x1eb24f3c06b0c16 0x1ea44f8c9e7086a 0x285613b87990b6e 0x5d42d483ed0d29) (w 0x10e43d24a2f82ee 0x1efc2dd8a2f1487 0x37c134868d00d6 0x1e6450a89f10f52)) (q (w 0x298e0ba817304ee 0x17cc11285530f75 0x124402f85b90386 0x1e9444587a1145e) (w 0x298c3e18439087a 0x1e4403587bf02e2 0x1a3c30c868d04f6 0x37c1348691125e))) (q (q (w 0x1e6450a89f10f52 0x1ae0ba817304ee 0x27860ba817313c1 0x1ae03589e70f59) (w 0x10c241ec1ad1079 0xeb419f49e7819a 0x27e250ac50d13e3 0x3ba4fcc17102e6)) (q (w 0x1d6c3dd40ef8ab2 0x1eb23adc51b0f62 0x28be3d2860b0872 0x2782531c553143d) (w 0x1e540b8856711a6 0x29ae5178a6780d6 0x1eec536c4eb14c5 0x9e43c889f90a36))))) (q (q (q (q (w 0x1e5443f86850c32 0x19fc43f4a7180d6 0x1eb2539c06b0f2a 0x23c42038465087a) (w 0x29c43d0887f0d0e 0x29cc38a85bb0f86 0xfb42d5817702ea 0x28bc03587950172)) (q (w 0x1eb20bbca6b0f32 0x1024232830b121e 0x21fc34388f1080e 0x1ac3ca80b90b56) (w 0x28bc1f681770f62 0x16ee14a88f482ef 0x24a23d8c4830bbd 0x116c3b885df1532))) (q (q (w 0x24dc20380d90ea2 0x194447885bf01f6 0x183434387c30f76 0x2e40b1887f0c0a) (w 0x16c41f687b502de 0x5dc3df806b0f2a 0x40417781c2921f 0x194421e87a100be)) (q (w 0x21fc34286870c32 0x1e4448787ad0172 0x5cc533879904f2 0x70e035879502e2) (w 0x121c3a842ef9486 0x243e14a829f0bbe 0x108424885610be5 0xa5449482510afe)))) (q (q (q (w 0x18143e185bf0bbe 0x29dc0588751090e 0x1a444708651125e 0x5d44f080df0d1a) (w 0x1e540b887b502de 0x1efc0e187a500d6 0x158449449e182ee 0xb7c24385f50bbe)) (q (w 0x36405887710ea2 0x5bc32880ff0202 0x1e9403587950f6a 0x1efc2df805f0386) (w 0x10343ad417782ee 0x5cc0bb867313f2 0x5de02f806b0f2a 0x1f0a3a8c41114a1))) (q (q (w 0x9e43c881770c0a 0x58c3d089e10f32 0x1eb40e187a50876 0x243c3ca417785de) (w 0x18343d641c380d6 0x25043d0843d05df 0x5cc12886850c32 0x1ac3ca817102ea)) (q (w 0x9e43c882250af6 0x5c60bb85b70f32 0x2e443f88e7080d 0x70c2ef87a508b6) (w 0x1efc2df8171052a 0x15ec03587950c12 0x5dc2d987c30b0e 0x224402f87a082e3)))))) (q (q (q (q (q (w 0x3640a9832b06ae 0x12443b88a0d127a 0x17cc16f827105ae 0x154c50f85990bea) (w 0x1ed40b781710f76 0x9e43c885b30f86 0x5be0bb85b70f32 0x1dc40b8c4c313f5)) (q (w 0x227c49389d30f86 0x9e443f87990cfe 0x1e540b984350f5a 0x5ce0b787a900d6) (w 0x1e8405c81631409 0x1ea421a84370f5a 0x1944035879502de 0x21fc0b987910d0e))) (q (q (w 0x1e92035c06b0f2a 0x5bc3d4806b0866 0x1ea421a82ee80d7 0x1ae03587bb02de) (w 0x15e20b7c0290649 0x13a20b9c53d07b6 0xe6c227417585f6 0x70e0b588ca82ef)) (q (w 0x1c82056c0ad0c35 0x54c09b42ef8b6e 0xbee2df864c826f 0xf22227c5b714c1) (w 0x16c441843c986f6 0x15ee28c89d689d3 0x102a30dc5ad1421 0x54c179440b8afa)))) (q (q (q (w 0x15f62d786dc85e7 0x186a326c5b71139 0x118c1b7461b870a 0x2bc053445d88ba) (w 0x120c1b640a780d6 0x27f42cd84fa815f 0xac424385df0bc6 0x44501436d818e)) (q (w 0xd6c2bb855d09f7 0x67c2a5832703a6 0x10540f18029072a 0x170c2e0817903e6) (w 0x27f42f1852b0b36 0x121c06382b111be 0x14ae0ba8714818f 0xc2c36ec91d0805))) (q (q (w 0x1ac520471587da 0x14fc11785788e43 0x1dc6473824e8eb7 0x177422d8295080e) (w 0x59c08d47918bb6 0x4bc09880050f2b 0x237a3ccc9cd033e 0x15c23d0c5c108f2)) (q (w 0xe542f147a586b6 0x227c44d864c8f53 0x1eb61c9816e8c9b 0xa4427a47b589fe) (w 0x222a148c5af04aa 0x3f23ddc0fb115a 0x21c436147bf81be 0x1f0e2df85a48d87))))) (q (q (q (q (w 0xabe29f82af0bc5 0x20c6239847f0d85 0x156c0fb89a91389 0x14f436184a91216) (w 0x1e7441888c90bb6 0x21c62df87b310e2 0x1bb632186ed094d 0x9a2417c82f1102)) (q (w 0x105243fc0e30482 0x1264430489d864e 0x125c3c7449b8936 0x144224dc49b0f06) (w 0x120427248ad8ac2 0x5a40a048cb87b6 0x243e35783308283 0x176a44bc23b112d))) (q (q (w 0x105248ec79f0a8a 0x54c07f49cd8b3e 0x1c724ebc0d913a7 0x1ac4d5471d80d6) (w 0x603580009357 0xfc230ac06b0c29 0x1ac30f43f180d6 0x1c9e03587268c3f)) (q (w 0x19ea30ec06b0c39 0x1ac33e467b80d6 0x2636035898c8cfb 0x1f920ecc06b03b1) (w 0x1ac46c47e580d6 0x27860358a1a91b3 0x2f2067c06b019d 0x1ac52d40bd80d6)))) (q (q (q (w 0x246e035891a93f3 0x4ba035c06b0e35 0x1401280210236 0x64430e86628237) (w 0x203c485880c8323 0x16dc06f87ba8cc7 0x21b2501c0b30e37 0x181443446258c4a)) (q (w 0x18963128a058c06 0x44004800f0e25 0xf5c2b8471390ce 0x187c1b74a118a7a) (w 0x4bc09c81309437 0x1ea61c987a88273 0x1d82517c18904a9 0x5ec4c04a418162))) (q (q (w 0x1eea521c5111303 0xad252dc15301b2 0x143a530c1db03c2 0x1b020d8c1b1067a) (w 0x2a22533c4950926 0x286a535c5b1053e 0x37c1334a71860e 0x13fa539c2390b6e)) (q (w 0x143253ac4fd02de 0xfc19f4a798346 0x1434024850a94f7 0x2a26294852714ff) (w 0x2a2e36086a10661 0x3f2548c0b901f9 0x194443d4a938ca6 0x2a5e22188d8952b))))))) (q (q (q (q (q (w 0x8e40e5890504a1 0x219a482c5af0312 0x2a24525833f086a 0x14a41bd85270a16) (w 0x292c21e886686f7 0xdee294852706f6 0x1932293c32b0a21 0x37c20f452981be)) (q (w 0x219e30f890e8c9b 0x13f2013c0270649 0x1082487c4ff123e 0x10c172491f81c6) (w 0x27242274a89808e 0x10d421e833e9393 0x1abe30f86ae9537 0x94254ec2df12b5))) (q (q (w 0x6041274a9f8302 0x2a8e05c84e89543 0x116627884590691 0x942469c8d304a1) (w 0x234a552c1890b5e 0x1022469c1890b5e 0xaf45394aa78616 0x2aae14a82529553)) (q (w 0x3ea326c4970c99 0xc2c2744aad81a2 0x117c5124aaf8172 0x87c0e54a258616) (w 0x1b241e64ab1830a 0x62c18a84f48d93 0xd4602f83509567 0x2ad64c681a70e4d)))) (q (q (q (w 0x1992231c46311b1 0x19ea0ecc1a903b2 0xbba160c2c90582 0xb2624c80e71166) (w 0x2ade5358595126d 0x3f255cc1a103ad 0x72255dc04f01ba 0x2af619880330076)) (q (w 0x277a55fc4b713c9 0x1ba423846af8d5e 0x12dc54046458c8a 0x25a62a9896893bf) (w 0x143a560c03b038d 0x8940e44ac38346 0x5c1a186a48393 0x111c21180fd0746))) (q (q (w 0x101c20483891116 0x2afc3fb46a587da 0x2b163bb87f50fda 0x2b1e14e818d049d) (w 0x1ff43bf8abf1085 0xc341968a1a9593 0x199e333898c9437 0x283a4eac9d50cf5)) (q (w 0x283e2f189fd0a5a 0x2b2e0c1829d049d 0x270a025c0750095 0x2afc3c34acd8aa6) (w 0x2b3e402886310ee 0x1904353832d0631 0xe2423886e70dd2 0x88410e898c8633))))) (q (q (q (q (w 0x11ac22f86c0843b 0x218c24187668443 0x20dc241875e8d4f 0x1ba629b85048dcf) (w 0x140a568c4830eb1 0x12241304ad38bb2 0x2a844684ad588f2 0x234629b8257052a)) (q (w 0x286e183832f1435 0x2714485828311b5 0x26dc374817903de 0x1e12374c37b0b7e) (w 0x2b0246dc80313ca 0xbc0e34aa18066 0xbe5508423006e 0x1fe201bc8db10d9))) (q (q (w 0x17a429547f98042 0x110c238452b84ce 0x17a62a9850c88e3 0x14c1a648db89d6) (w 0x38404c4053865e 0x166427e4099820a 0x4162b0890a81c3 0x66a071c0e31241)) (q (w 0x157c13049218a8a 0x2942550c90b0aa6 0x78a560c7ef1186 0xdec4b641e386f6) (w 0x24a61bd892892db 0x2442153c37b054d 0xdec165491186f6 0x251e1bd89468597)))) (w 0xb5a1acc37b06b1 0xdec48942d786f6 0x1227 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(13,130868728892618215167950853),(19,954875284611965077),(21,13356032097),(23,6937316980619277223369842771656711),(27,76472823231838710130982942),(37,59847953106111429574983815),(41,99135754523020228232028167),(53,419247152002633912475140212974032112369668),(59,72845455265533977341075596),(61,131401304367238),(66,819741999438938135),(67,1026920227353051177),(71,1148555360107618463),(75,10404368998033204142103),(76,1062178850868924119162109984787),(78,1491011),(79,100067639189659),(81,1062975421308969141),(83,1823994134915096582),(86,124824616379946375282081811),(87,9335137994716411764893),(94,207993875794555023565875363844),(99,1139536064345972893),(100,131953609941046),(103,119996218156275477900427295),(106,139650191335478),(112,138004548853956),(113,11437512798288868728851),(117,131954817900616),(119,1148550410023805104),(123,13134550210372281212969),(124,287227781813447324553963552776),(129,1139543212245663908),(130,140204712902831),(135,1261048029985816593),(138,75566313316602463133253778),(139,132506990534832),(140,117661972889697),(141,544759510679549850211432243333),(144,19275672131039408277628379748389519372),(145,11437553347727475515423),(150,117111814414470),(155,1288081174165708814),(156,67405731857672160349945996),(157,11474406290286256496662),(158,187468209094664),(160,68010268423848631332905102),(163,67102393539577835217404049),(174,129757741613093),(183,954875284611965093),(184,1148550410560331873),(185,1139543211977056432),(186,27381235811),(187,138554573168781),(200,247607956756593339174915981316),(205,810742502202318980),(206,1396149973036613654),(207,1026915284316102788),(208,1026919682631049348),(212,1324083581899038726),(213,1324087980348203014),(215,13356032126),(216,124259243729031),(220,819750800968704134),(222,963857187447693335),(225,8301958157414907936913),(228,10920981455571303841800),(232,131953475723316),(236,32038674249289998237229062),(239,8892402620099441590445),(241,102266259734690),(243,1148550411097661479),(262,26297162157928486757777430),(267,71937838568131166416920721),(270,14610330271413866733609),(272,119688268305299409180672066),(282,1080961229026295973),(290,1139543210634682525),(293,837769598330101906),(295,1387141674136010772),(299,1139543212245614780),(304,1080983771162443888),(305,1396220891536605206),(306,1080989261941514281),(309,124258908332187),(320,130870721258093759498174490),(327,1085497266461343919),(328,257522057164172478927826354196),(339,851279847053607069),(342,3481969),(343,1139543211641315501),(347,1135011022027194523),(348,138551150149788),(349,131956428742752),(352,1819524075560099884),(356,12618969115633971027999),(357,68009604521225754697244822),(361,125907571646599),(363,1148522920622260386),(370,628940642055360348704992313486),(375,1396163716932059167),(377,4353854970000352469018),(381,140204712763580),(382,887298196832829572),(383,896305396087570564),(384,981902380739747986),(385,124804368744580),(395,11953868503918762827780),(396,1382790498649770401601173323471359296974061572),(402,954875284611965060),(403,1026932878649892996),(404,1026937276964839556),(408,1468216364308684806),(409,31433842382079912250097672),(411,125909249663140),(415,963883583378350214),(421,1032478869355459468289500438581),(424,12101532530700077006889),(425,2810165),(428,9408924967159402348703),(433,131955623206996),(434,11437553347727475515414),(436,4280027467904729661460),(438,1139536614101786781),(439,15053020595190753755202),(441,923326993851793540),(443,932334193106534532),(445,235),(446,986377388634980484),(447,119860593524899),(455,131953542832182),(468,1148550410090963120),(477,1144046262788169902),(480,631422266597879857364962893969),(483,8449626707038980866180),(484,9408974517204422500559),(490,1085485721589112977),(492,881448370657337264749968695332),(504,262468981064678267941168398340),(510,139652204601428),(511,1144046262788145326),(514,1531274456545656852),(517,309517654471344368206515503124),(518,89464237222577360865640456),(519,15237542059880044871702),(527,1540282755446259734),(530,1265563178176659478),(531,1139543212245352635),(533,10367592619970448998420),(547,12544308439912179998740),(548,12986944727088527310875),(551,1540278906820018231),(556,2353026940507877404997256078737476),(558,123314344747336099095494722),(561,17614238568165740802326436309092384812),(568,105181121531400815439872028),(581,130857253134511),(589,1144031963700273247),(598,15369535652),(605,1139531116677685405),(611,1067457028019355804),(613,287227781813447340498492997652),(618,626461136084909589234153734276),(628,15384967400829514850324),(637,8634058124478226407589),(643,15385107008019447037972),(655,13134604256868827963460),(658,1135037413527748780),(659,15973269575),(660,1860038328989442086),(661,4605659275829549645173563697722851095921180694),(666,12618104435501102194710),(672,1085498366040318125),(676,571987391796207624),(677,1080994217999302828),(678,1135039063399170220),(679,1144046262788087982),(691,1387155418165714980),(701,12101519022650443767849),(702,881506399244266231986032812052),(705,11438129865658947002390),(715,129359564235807841105625138),(733,139102985756733),(741,1144052860663316666),(756,140203907629222),(776,8449559153044570308740),(777,10367601642015057035286),(778,1769950938648330244),(779,3210116313280386695188),(780,3481897),(781,15385052987366054699085),(782,1823994134176776196),(783,1842008532686258180),(784,1017922379652071558),(785,10920981438528873611272),(786,17047617760),(787,1950105371452784676),(788,126033542186047456325828627),(789,3547445),(790,138554572144737),(792,3252489),(794,3219725),(796,1148557009375371469),(798,3481873),(799,3547409),(800,14352044320389790793794),(801,14499618272979467206722),(802,2515281263158786803703400460992540),(803,16913399905),(806,12618144956902162350135),(808,3514649),(809,3547417),(812,140204713017532),(813,3547421),(814,3383583),(815,3514655),(816,3547423),(817,8781650078267037679670),(819,32038674285319895036256262),(821,140204713058494),(823,3449129),(824,131955757424726),(826,3547433),(827,11363757363133736697892),(828,139652338819158),(829,1819512527466643500),(830,1842030525603495980),(832,8191210140627843006487),(833,3121461),(836,138552827191382),(837,10367606130769331109908),(841,3547447),(842,126035018231867610875183154),(847,3547457),(848,3252551),(850,3813890259493122497552333801000936000645677076),(851,9335079443514820132892),(853,9408979020804116619421),(854,3318087),(855,24483404498134713598263300),(858,13614165544744260255752),(859,3481929),(860,10920981453922841731110),(862,130568490055422470280331314),(863,756685010740740136),(864,14610298737421724516418),(865,1026940575633997924),(866,900800198816596040),(867,981901280825409620),(868,2271892347914856037619194541916176),(870,1134987379439861884),(873,107598678076773038303895588),(874,103065538357668497993728060),(876,1148555905367113890),(878,2353017033360195295243216618029064),(881,35062243352584859074871316),(883,9335047906772287815708),(884,9408979020804116955332),(886,2555846082366163931527589801771038),(887,1144034165945630846),(890,250091696365723697946879582228),(891,117659891580982),(892,3514721),(893,1080944183911415920),(894,963850593599782998),(896,107599010100150317097787465),(897,3481957),(901,140203906572383),(902,819735405523927094),(903,15167184935),(904,180871810433032),(905,1008926177124515936),(906,2353017036080536666313911580565512),(907,810728206269186100),(908,126034354072493372836585513),(909,3468379745757912367124),(910,419247152002633912475140212974033521770502),(911,103065206253218178899132484),(912,247610980104290664207699984388),(913,12654997893409333985302),(914,626470506108633892545019322524),(915,1787965337157812228),(918,3383679),(919,9408893443614701092999),(923,1261030437799755793),(927,1148557009375502556),(936,129757741818069),(941,1139543210835943569),(942,1139548160584810669),(952,1535760461839237140),(957,7221164292122016912313637610954820),(958,711649014467035166),(968,5132068671074418692135377921409044),(970,68010120971497080356036754),(972,310374907631947240924395466014091417723028),(974,1148557009375469775),(975,9335178533160573698252),(976,139102919237789),(978,1085498367919333573),(980,139101979844796),(982,995412079304810661),(984,1139548159779242141),(986,71335072983983906331623621),(988,140203907711152),(989,35666780058377317022613524),(991,1261055728110698504),(993,1148557008368713906),(998,9408979010355870482590),(1010,8052963399303364416785811996065796),(1020,98967322140813),(1021,122407650373614628820762655),(1028,16846274726),(1033,9371972920119111884869),(1035,900819991636017215),(1037,35062058772539289297477652),(1039,990909030103941189),(1041,3394583752916426997780),(1042,9408663734191356371094),(1044,3394583752916426981384),(1046,436895897662758920),(1047,628911624662493794067850821662),(1048,9335079445721964462180),(1054,132504440135849),(1062,5172611206758950477435745191829649),(1069,138552693104724),(1075,23576710133423741717233668),(1080,9408979020804049870948),(1085,1261037034802487318),(1087,11437512798288398827539),(1089,132505581248678),(1093,12618104422856248696854),(1094,10330568541177865740320),(1095,3416421),(1096,3468379737510031573000),(1097,1013431976714698785),(1098,1540284404713701407),(1099,11363716813695129968693),(1100,1387155418501275701),(1101,3383639),(1102,564567156693471053444235296900),(1103,3383607),(1104,2287643984012358369288),(1105,35666447904377508301373462),(1106,7564052382712138514580),(1107,1261038134985228295),(1108,1261055728110796820),(1109,544759509646406076895413289100),(1110,140201021530278),(1111,292182262238213492791027351569),(1112,132507124736176),(1113,1540282755446104086),(1114,11437512784544503603222),(1115,11437373172956055117855),(1116,140204713017564),(1117,12544308438262644121620),(1118,11363716799950764785693),(1119,169330361147421),(1120,8707854093673433104436),(1121,8744567407048492089396),(1122,8744711522236567945300),(1123,98961684234292),(1124,140204712886460),(1125,8892344075503711551645),(1126,1391646373744869408),(1127,1144046262788145329),(1128,762647537650246963435265237012),(1129,11474329710398611537961),(1130,3416405),(1131,18740564052032768300023828),(1132,262470492037476332793191841836),(1133,140203907653798),(1134,140204712902846),(1135,1139548159443640477),(1136,3416373),(1137,1139543210634739869),(1138,34154847844943360432537620),(1139,2793781),(1140,12581201904967103053844),(1141,287227781813447336650000859156),(1142,6896583820305423996690734640431124),(1143,2353017036080758018233946767392788),(1144,3514709),(1145,25692699239112873404039188),(1146,139102986403949),(1147,17047617633),(1148,12544308434413078077460),(1149,1139548159779184797),(1150,67103463383179566070808718),(1151,123159531086023),(1152,10367592616121956859924),(1153,1396185707164614694),(1154,257522055762161382530610438152),(1155,1337603178216423456),(1156,1017933926738911410),(1157,140204713033950),(1158,626470506366951366568067743901),(1159,8707894651362471149736),(1160,9298240002969432588484),(1161,1139514621721690274),(1162,11474397264393022095380),(1163,77077655076553892289593503),(1164,436896997308620808),(1165,2576128490155799620174094440783916),(1166,9335178533160036696237),(1167,103367511432038389123571731),(1168,76473302878739515617616004),(1169,1139536614974398628),(1170,11437512784544503603238),(1171,1396185707164639270),(1172,1139514621251829917),(1173,9335137994716076212392),(1174,1126024165750956215),(1175,3514711),(1176,12654997889560707645462),(1177,900805693085909013),(1178,1139534965237235890),(1179,12544222866021097578525),(1180,1927609365696012341),(1181,1396180759832092691),(1182,132507124760749),(1183,10920940906132697063462),(1184,10920981438529343397926),(1185,138554573062240),(1186,1400671166997774358),(1187,9298244511516996534476),(1188,819740899793092629),(1189,100067437764742),(1190,35060804348895834004422664),(1191,12544348966810663755796),(1192,15369552038),(1193,1396180210076278806),(1194,292188911588520833979833827348),(1195,109960826789897),(1196,3514697),(1197,1148555359033999519),(1198,12544240880419607183380),(1199,238046415061000),(1200,12544240884268099321929),(1201,98966516178965),(1202,2531609),(1203,228700566224904),(1204,1148550411231617183),(1205,2629913),(1206,9298244511516996272300),(1207,139649251811368),(1208,12101519016052702871593),(1209,67102393593621030745907350),(1210,1261030437799772177),(1211,1126024166489415858),(1212,8412616116498780954676),(1213,8412616117598292582454),(1214,626473226634512921529914081442),(1215,1396180759362289695),(1216,1053944578930188455),(1217,34155733401264832295206932),(1218,1396163716931960863),(1219,1067478469435760772),(1220,125909249327173),(1221,125909248548901),(1222,1783483730447679532),(1223,900811739527299112),(1224,1148557007630229663),(1225,1387155418031472676),(1226,12654934849062871531528),(1227,1860038328989499447),(1228,1261048029985800197),(1229,139104396026020),(1230,1139536614974136484),(1231,2353017031244464389915278764572680),(1232,92368641007625),(1233,841868446055898499884641828884),(1234,1148557008301318303),(1235,2793753),(1236,76473782516625421978943650),(1237,1751936540138848260),(1238,15385107025613780828180),(1239,287229897544285106193853308948),(1240,140204713033918),(1241,9335133469123128721429),(1242,75564874335441879278280861),(1243,1139548160853319868),(1244,15167725703),(1245,140203706310846),(1246,99136086640974748669059080),(1247,9335133486711153532949),(1248,12544348966810663952413),(1249,15973785798),(1250,9408924967160610390178),(1251,1148548761762971814),(1252,846844682976043694842144284694),(1253,9298185943824139460677),(1254,1022438075987951764),(1255,139102986404027),(1256,140204713033823),(1257,153933708443656),(1258,549955457943075926825608593813626308378665),(1259,153937466613768),(1260,93696104699460626541625351),(1261,1261048030589878294),(1262,2793783),(1263,77077913344507011067535505),(1264,1819512527466668073),(1265,9335052400478324129846),(1266,1148557008100057247),(1267,999917328870719511),(1268,13134604256868827963428),(1269,1139542110049312935),(1270,1139536614974202029),(1271,130857051938942),(1272,1076477972109123718),(1273,11437512804885938495510),(1274,9298163434072474353694),(1275,140203907481776),(1276,465525886210949823445525536671426889138180),(1277,140203907596385),(1278,9335043396581295685780),(1279,15973761150),(1280,139104999932013),(1281,3468379745757912367133),(1282,16107962495),(1283,10920940921525859852293),(1284,15680200863405396246536),(1285,31433842382078812738453512),(1286,140203907399846),(1287,59155777806808923694313832570239623236),(1288,1139543212849471689),(1289,1148557009375445199),(1290,8338892201601493418118),(1291,1148557009375109293),(1292,132505111232621),(1293,2150158273491421285300415744196626),(1294,132506319249583),(1295,17114710242),(1296,981902380337037398),(1297,1837515932202229766),(1298,102763306875734995457712201),(1299,238046415077384),(1300,10367538587771379154952),(1301,76473450475232095676891298),(1302,139653278367841),(1303,93091568209844249846685716),(1304,10367592637564782788676),(1305,8228216247351033626654),(1306,631425893486019173392600809631),(1307,8153843723933491298312),(1308,1139548160853319900),(1309,139649252040744),(1310,940872213290279993158461399100),(1311,107603142224867673034735684),(1312,954848888547090453),(1313,8781704130262686073001),(1314,1085493419445756077),(1315,77078356124919273377595554),(1316,131952670416936),(1317,15973761121),(1318,1148555358832550047),(1319,15839568036),(1320,15839568068),(1321,138549740183592),(1322,118208774864936),(1323,125907370434695),(1324,15973785697),(1325,4353854987594887323668),(1326,2353026940507877405000005461770260),(1327,12544240884268099248148),(1328,103915929854108),(1329,17114734818),(1330,137454323122354),(1331,119687567288493311217205314),(1332,436895897662758934),(1333,1387155418031472669),(1334,17114734821),(1335,123159665246293),(1336,17614096571487847391846150224063021060),(1337,1396163717401862197),(1338,8707894651364618895560),(1339,153938137628692),(1340,15973761063),(1341,963883583378350217),(1342,1531277205324726301),(1343,15973761159),(1344,8892344075504718184593),(1345,3210116313280386695197),(1346,130857052004553),(1347,140204511731934),(1348,628940642682585683704784609415),(1349,262470492037476336092599304198),(1350,140204712517791),(1351,1148550410023714975),(1352,1261054628464869384),(1353,238045743972360),(1354,1932073379280691222),(1355,2150170654704944627616125928456236),(1356,1148557009375060127),(1357,123708884181126),(1358,1148555359033942175),(1359,11363937507119301304370),(1360,9408979010358018146416),(1361,1878047778421571637),(1362,11363649245956354228265),(1363,102762974766778877578125332),(1364,1396220893684228149),(1365,11364045593509888409620),(1366,1261038134381150227),(1367,15385039467770274086965),(1368,10920940921525658525704),(1369,881448370657337264749968433157),(1370,17613609726801645310645872814238875652),(1371,12545173132139743846429),(1372,564555066070044689668406050948),(1373,1261055727171174407),(1374,807226369961993509482862608425),(1375,1148557008301383839),(1376,7231934393004308856884),(1377,15168225319),(1378,55314997642757549393870878),(1379,1387164214124453908),(1380,76472860026247664137322526),(1381,1387137825308483604),(1382,140203907653830),(1383,76472970373431441928667166),(1384,9335065932721440604188),(1385,76473007717346079250292900),(1386,9335133486717462618224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562896,get4 s1562896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2248bc37b122d 0xdec007400986f6 0x461bd8010801f 0x28d2397c37b0e5d) (w 0xdec5154a3586f6 0x25f61bd897c9457 0x26a21e0c37b0781 0xdec52349a986f6)) (q (w 0x24361bd890c948f 0x13ea426c37b1099 0xdec52144fb86f6 0xdee1bd89809487) (w 0x1ecc3e288db0f79 0x2438b498182f6 0x2b66161867a95af 0x246c46c82cd0dd9))) (q (q (w 0x24008870c859b 0x8ac2ab821695b7 0x2a0440542178366 0x443664add8e7a) (w 0x11cc23f8aa095bf 0x440078ad69543 0x2400886be95c3 0x2b8e04789168d7f)) (q (w 0x1f82572c2e103c5 0x2e43bb4ae78172 0x2bae019842295d3 0x2b7a0bac67d02e9) (w 0x1fb256fc009001e 0xcbc2114aed8172 0x2bc605c87f295df 0x2bba579c0b90fdd)))) (q (q (q (w 0x11e43894aef81d2 0x2bde49488c895eb 0xc2c18a803300c1 0x1a9421180fd02a2) (w 0x1bb431880d901f6 0x11ac23284430442 0x78a0a8c3ed0812 0x75c232c229045a)) (q (w 0x2be606c887a8c63 0x1f743e48abf0ee9 0xb6c16a81e295f7 0x26c41d884c885ab) (w 0x82448942db91ba 0xf5c50885dd0af2 0x3c0094afd8a7a 0x178a009c0090022))) (q (q (w 0x13143894aff83de 0x12dc3bc4b01897a 0x2c162308a1a9607 0x2bda583c4bd0e25) (w 0x8b42b94b09820a 0x120c584422d8aa6 0x1afe00786be9613 0x642585c00f15b5)) (q (w 0x6a20c8c019053a 0x170c0f14b0d8402 0x1fcc4618572961f 0x29c61868a709623) (w 0x2c4e05580b70c3d 0x2c56204830b0d49 0x78a58bc3d109c9 0x88258cc2d512e6))))) (q (q (q (q (w 0x14dc0704b1b8e4e 0xa9436a4b1d9472 0x143a36ac9c108de 0x1acc1a64a15942a) (w 0x2c86059876e963f 0x1d3a591c0b30ec9 0xe243224b258166 0x64e0c9899c964f)) (q (w 0x1022594c5570a19 0x15844044b2b827a 0x22a2404c1ad149a 0x29361f68409134e) (w 0x2c5a596c3110c89 0x5643714b17896a 0x194449786a4965f 0x2cc6346869111aa))) (q (q (w 0x287a599c54503c5 0x152c32c4b358ac2 0x16b452e454b85f6 0x2cde346826694bb) (w 0x2932549ca930dc9 0x113a59cc0b302b2 0xffc2854b3b8656 0x2cf650a833f035a)) (q (w 0x100a38fc71f0805 0x6723bdc5ad0ef6 0xcb458d4b3f8076 0x17ee2b285fa9637) (w 0x16dc577832f1329 0x26564ca844e95df 0x16642e0800f1679 0x1cec1f283d30f3e)))) (q (q (q (w 0x52c0af84e51612 0x3fa584c7f50f2e 0xc944884a299452 0x242c10989a8967b) (w 0x2d0e2df8b4191ba 0xc925a2c5bf12b5 0x13f427f838d032a 0xd3a5a3c5db0b32)) (q (w 0x120c3ab4b498d6e 0xcac4a84b4b82b2 0x15844944b4d8346 0x2d462af890a969f) (w 0x21a22e8c5d109e1 0x28fa2fec86b0bfa 0x136c4cb85710dfe 0x17d42f982bd0922))) (q (q (w 0x298c2a9859909ce 0x16a43f7843d12f2 0x18243f9860b0fda 0x18243f98a6d0fea) (w 0x18043fb82790fc2 0x116251fc27b0fea 0x2ca419583b909ce 0xdec2ab883d0aee)) (q (w 0x2d4e155892908ca 0x170c0f1837b1651 0x2d4c3d88b558b32 0x120c486852d0a7e) (w 0x25e42d68b390eae 0x9e43f087970fde 0x5cc1924b538fce 0x13ac08181d3032a)))))) (q (q (q (q (q (w 0x17345a984ed1582 0x28fc21e84010ad2 0x840d041d384f6 0x75c0b680a50256) (w 0x176410587bb08a6 0x1244264835f07c6 0x242c2bb85731362 0x11942ad8a9901de)) (q (w 0x10fc15982ab1252 0x1b8a010c401082e 0x114e3ab896308ce 0x18c447f82d90991) (w 0xee40c081a306c2 0x135c279819d009a 0x1bcc37f869301fe 0x265c18286e50c92))) (q (q (w 0x139c15e871f1116 0x116c23c852d0922 0x17744fd8a630cd6 0x16b422980210bbe) (w 0x16dc3cb83ed0fde 0x1fb413c87e101be 0x100420b843f0b7e 0x11942ad8b1088a7)) (q (w 0x17343cb82ab1252 0x124437446318ad2 0x1d5c5348a03060a 0x114c27689b70c62) (w 0x18140b187f70b7e 0x1f8406f81d30fda 0x74e13d8a3f04f2 0x89c049804d13ad)))) (q (q (q (w 0x265c39d864902d6 0x54c1628491115e 0xe441cd87770f9a 0x24a43cf85db134a) (w 0x1d5c24187b10556 0x1f842db80df1672 0xfb43f3897904f2 0x1fb43f785ad0f2e)) (q (w 0x1fb421e87f70b7e 0x89e3f986030c1a 0x114e239847f15c1 0x18c624881591405) (w 0x26a449488dd0eae 0x2cd42af84531192 0x1fb42df84eb143e 0x1e5c301860d0fee))) (q (q (w 0x1fcc11382790fc2 0x74e13d8a3f03a6 0x108c25080331515 0x192c36f80fd1116) (w 0x1284538422787da 0x194447886a48dd3 0x1a9633f86871136 0x3ea457c0df1132)) (q (w 0xe8c0a84a3f92ca 0x239e4738a6a82a3 0xb0c4708ac711b1 0x68c13448d9857e) (w 0x2b063498a7294d3 0xc92588c04712a1 0x239c4e04b5387b6 0x132e2d884ca91cf))))) (q (q (q (q (w 0x15da4b9c2d912e5 0xa5444c49c1839e 0xe8c223882e96af 0x226c478844f1116) (w 0x19fc34386a50622 0x8e406f88990996 0x203c05c82a10b6e 0x4cc13c809d0c02)) (q (w 0x13340e985b107da 0x2e4150881a96b3 0x9e4300880f0f1e 0x2d660e985b116b2) (w 0x2d6e211832b1599 0x2974296822d06b1 0x20144bd84cb0b26 0x1e6c1a080b907da))) (q (q (w 0x8b613c84b714da 0x2264265830b0d49 0x16dc11c80df06b3 0x2742d883ed045a) (w 0x8b60e980b904f2 0x113c4458151080d 0x1a1c44d865111e2 0x37c44c81518cfe)) (q (w 0xa8411687fd0b6e 0x17942d881bb07da 0x74c05c8279013a 0xfb41ac422d887a) (w 0x8e42db80b90b62 0x8b45ac435981be 0x29760a980fa845b 0x94c4bd858916b5)))) (q (q (q (w 0x19244708aa31136 0x3640a980fb0c96 0xfb41a083590ef2 0x29b604e80b90b62) (w 0x1dfa5adc43d0ff9 0x16c45ad881b087a 0x9e41508a6d0172 0x8b60e98b59045a)) (q (w 0x1dba536c601101d 0x257c36d4b598c02 0x2d7624888b292bf 0x1345afc32b06c1) (w 0x113c1f283051396 0x13b43a5840901fa 0x57c46a8651125e 0x228c34686911662))) (q (q (w 0x203406f82c714e6 0xfb444485b304f2 0x74c05c882b0b62 0x1a3422d89ac96c3) (w 0xb9c3a58a731502 0x2e42d883ed02be 0xc1c1968a9696c7 0x185c38d86e30586)) (q (w 0xa5c5b188a3149a 0x10f44208359053a 0x2e441585b107da 0x29aa183c0df0b6e) (w 0x3ec3b6864b11c2 0x37c183814b02ce 0x12dc13c880d0472 0x8e417743078172))))))) (q (q (q (q (q (q (w 0x192444f8279101a 0x1e3406c815301f6 0x8b405c8b61060e 0x1824443422d83a6) (w 0x10f441f43078c02 0x18244054a978c12 0xa8404e835916c3 0x16c44574b6383a6)) (q (w 0x2d8c54b48af8172 0x16dc1f68150952f 0x9e454b415181be 0xb9c560422d845a) (w 0xd642048a4d0db6 0x2e42d883ed0616 0x54c16288a2952f 0x1bac1c484709583))) (q (q (w 0x19f43718a4d0e36 0x2cc453982c305ce 0x2a5c14f829d052e 0x37c21e884106b2) (w 0x20ac13c880d0b6e 0xfb426680b9045a 0x21b2116c1d30b62 0x54444c44718c02)) (q (w 0x2e430588030c02 0x74c2d881bb0542 0x54613c809d045a 0x296a375c2791019) (w 0x124c46c4b638932 0x228c32583110746 0x223452686170e36 0x9e440685b701be)))) (q (q (q (w 0x74c05c882b0b62 0x8b40a8886b02c6 0xa5c161846291b3 0x1b8c1d18493053a) (w 0x185c38d88af1146 0x9e440685b701be 0x20ac05c816311b2 0xfb4116815110d6)) (q (w 0xbba0a8c1d30b62 0x4ee07384990276 0x29ac2048b2d080d 0x8b62d888e111aa) (w 0x101c21180190631 0x24bc53582550812 0x1a3434888e111aa 0x8e42d883ed04ce))) (q (q (w 0xa5e391888a8033 0x192c36f8aeb01f9 0x6444c9446381ba 0x64605c85b104a6) (w 0x1274163822d166d 0x8b611c83ed0942 0x62391c2bf15b1 0x662db849d058e)) (q (w 0x40a46cc48315ed 0x4c2081ca390b32 0x151432c4ad9852a 0x24a4232828e95d7) (w 0x119408b428f8556 0x45e29b828f084e 0xa3e2d984a514b5 0xc2c551805b12cd))))) (q (q (q (q (w 0x259e0ac829f0172 0x16841238b2903c5 0x13ea57bc2d504ea 0x2c742e083d107b6) (w 0x1c9651c81030e4a 0x150c18d80e10bb5 0x2c9e1d18b2681c3 0xb9c372862b1131)) (q (w 0x2e438d888b052e 0x2cb606f82390b6e 0x56453589651119 0xa7444c488d8472) (w 0xafc16188e10cfa 0x228c371864b08ba 0x58c53b8b37892a 0x119c0ad86e296cb))) (q (q (w 0x66116801896cf 0x654256422d81be 0x26b64d6868c96d3 0x20f45b5c9291455) (w 0xf0e1e1864496db 0x2b725b7c0b903a5 0x16c0a5815915a2 0x2342568c0fd01f6)) (q (w 0x101c182897b08b6 0x16c447088d50812 0x155403a8ada91a3 0x15dc048817308e6) (w 0x1cf40b482311502 0xd341dc804d00b6 0x34c20d8a710692 0x192c359846315a2)))) (q (q (q (w 0x202c401877911a2 0x5441f68279013a 0x12942488b6f0b66 0x74c1a0849d0942) (w 0x29c613c809c8693 0x17340e9822d0691 0x5445388b6f0b66 0x2b462418a2a8693)) (q (w 0x132c53582950eb2 0x102436d862b0f36 0x120c5b54adb8b62 0x11b4086811e95bb) (w 0x196c56d823b13f2 0x16c450d84090db6 0xa7c20e832d0656 0x40402b80010cae))) (q (q (w 0x34c231864b02b2 0x2cb446886df1116 0x482000c3ed0682 0x4230834300ca) (w 0x5a411883e50126 0x404026805b0e7a 0x2b743ac829f02b2 0x1b7c20e832b107a)) (q (w 0x1e6c3bc88d10c96 0xfb413c880b1006 0x2cb41a08a710b62 0x74c1a4828f0003) (w 0x1965b785b302a2 0x9e4086cb5b1005 0x47c1168b2c823f 0x16cc2e681d300ca)))))) (q (q (q (q (q (w 0x18140a88a7116de 0x223c3bd40658c06 0x9e44f1412191aa 0x11cc23f8b0a845b) (w 0x23742af81051352 0x1e6c40186630b7e 0x9e41a4c5cd101e 0x54403286578922)) (q (w 0x198e06c8a5c8cb7 0x203c4018b030691 0x1114314477b84f2 0xc2c19783190322) (w 0x29ac204841f061a 0x192447088d51136 0xda437185890c96 0x3640a98a5b0cc6))) (q (q (w 0x64605c85b107da 0x74c0dd865b0ef6 0xc3603281510b9a 0xd0418cc41714dd) (w 0xc34222c4cd06d3 0x12f42628b0a861b 0x2db419588948c53 0x19243ac845b1136)) (q (w 0x3643318b670dc6 0x154c50886290ef2 0x58c1f6822d1016 0x8b613c879b101e) (w 0x8b2314c9290bbd 0x9e43fe822d8c1a 0x19418680b9023e 0xc360e985b102a2)))) (q (q (q (w 0x1b1232dc4c516a1 0x29324f1c0110012 0xb9c2cc8501060a 0x159c53985df0302) (w 0x21dc3528b31052a 0x10f44218a9706b2 0x97c04e85b10906 0x16dc446876f0172)) (q (w 0xfb45b242e781be 0x97c04e85b70b62 0xd6606f8b2d0172 0xb9e1ac82e710d9) (w 0x101c2238b27089d 0x1a4446a892f0812 0x237415e8a730d1a 0x2234248835905ce))) (q (q (w 0x97c04e80b9165a 0x16c41f68065061a 0x1960a885cd03a6 0x1b942ef862b16ad) (w 0xfb44aa842108b6 0x5462db80b90b62 0x228c53984cf1359 0x54424885f7057a)) (q (w 0x2e42d883ed0b7e 0xc19241518b6e 0x68c2568923142a 0xc362b382690302) (w 0x23aa1acc9310841 0x133e2d881890616 0x462474c8e9080d 0x139208cc4170802))))) (q (q (q (q (w 0x26f2475c3ab074a 0xd0421f493180ba 0x17d41d888dc935b 0x27c431049bd8b7e) (w 0x876393821c93e3 0xffc19f820f12a1 0x25d60b0897493f3 0x23ba0b0c1610e6d)) (q (w 0x159a267c4cf0b26 0x1a3459888e10312 0x2e42d880df14e6 0x194c0df80fc94df) (w 0x1a941ac86e50ace 0xfb406f82391116 0x222a538c0b90b62 0x14ac3244a939526))) (q (q (w 0x60c0df867d01fa 0xb3c16882690ace 0x8e45378b310d4a 0x16c42d983ed01be) (w 0xc2c26742cf8172 0x29c2168c5b10312 0x1afa167c5b3059e 0x129454944cf88e6)) (q (w 0x23b2295c5b301b2 0x1f9c06f805f027a 0x4f62d684ed0fc2 0x1b5c31587030af9) (w 0x112c5854a6f8db6 0x29c62df85df05f6 0x210a54bc0df02a1 0xe4c5284adb887a)))) (q (q (q (w 0x93c2dd857c95bb 0x2c0e32d82e28b77 0xb844898aeb122d 0x16c41a54aeb91ba) (w 0x2c9e2aa85108697 0xc01e832906c1 0x2d6e2cc85de96af 0xb5a4dac9b503c5)) (q (w 0x3f25b2c66b0a7e 0x1a941864b6b92ca 0x13ac20b84011662 0x16dc11c80b90b62) (w 0x1a960f7819a861b 0x15c25b7c5550aed 0xc544334b718aaa 0x3a40d3835896e7))) (q (q (w 0x13f4490850096eb 0x116022850e8a03 0x2da2490c5610a19 0x824245431d863a) (w 0x9d40d989b496d3 0x2dde0c48790936b 0x44004800f0d89 0xd2e1a587f08d8b)) (q (w 0x27443788af0fdd 0x259412748af84be 0x2dee28c82d096f3 0x223c4b0845b141d) (w 0x283e18585ad11aa 0x15e2593c335164d 0x3340a44b7d8462 0x78c1bd892096ff)))))))) (q (q (q (q (q (q (q (w 0x2dbe1e78b6e9243 0x19625c0c53d0af1 0x11e42ef4b6596ca 0x15541bf81e29707) (w 0x17042e18a4b0aae 0x2e1629e853f0b32 0x26d43898273164d 0x8dc14f876508f2)) (q (w 0x1b6c3158993049e 0x14f422d85d5080e 0x2e1e3d7853f05aa 0x28ac2e083350e25) (w 0x1ebc29e8b870bbe 0x1c4c1e78b70970f 0x93c14f876511c6 0x170420386db0c56))) (q (q (w 0x2e1c2f185dd08b6 0x2bb40c4828f0f0a 0x10f413e86050fda 0x1bba5c3c5ad07da) (w 0x26d25c4c5530aaa 0x5fc523878f05aa 0x26d623c8b891496 0x1dbc5c5c553148d)) (q (w 0x8dc14f89b50ea6 0x3643158993049e 0x101c37186db019a 0x16b41f681890172) (w 0x1fda4c9c45b02c6 0x264c4dac7971716 0x14fc29e8b850bbe 0x1d6c0b0874c9327)))) (q (q (q (w 0x1b6c0f183d70ca6 0x292c20385571712 0x16642e085c30172 0x17743e287f708b6) (w 0xfb44c986590bc6 0x1ebc5b2475b8b5a 0x10f413e875b10da 0xa7c3b8475b970e)) (q (w 0x264e22d86e7080e 0x178c5c2c53f03c5 0x2e1e2cc85c3143a 0x13344c98b8d8bbe) (w 0x100405c843f04fa 0x1f9c3d183ed082e 0x14fc16c81e2971f 0x2e4632c866b151a))) (q (q (w 0x1d6c3f38189171d 0x2d9443b475b8b5a 0x10f413e88630c0a 0xd825b2c75b0f66) (w 0x1e3c1f18af70056 0x1dca015cb8b0e9a 0x5f40bd87c5104a 0x13406683050056)) (q (w 0x198c08080fb0812 0x1a1c32888f102c2 0xfb40c480b9049e 0xae4da81630b5a) (w 0x2e243fb85c116ed 0x15e42b983d70aa6 0x14fc15981eb12c6 0x1ebc5c541618b5a))))) (q (q (q (q (w 0x584015886d0ee7 0xae21e829507da 0xd820b0c3570aed 0x3340268af70a12) (w 0x11040ac82270202 0x15b449487130eca 0x20742d985570aaa 0xa3c3c288650f5e)) (q (w 0x1072113c53d0a7e 0x86419588d70bce 0x1d1c1f1857706c2 0x16cc080804d00b2) (w 0x1a1c328867f1136 0x8ac2bb4509849e 0x1d941f189290bcf 0x14240af81590e8e))) (q (q (w 0xe72284c7af052a 0x1c4c15a83d703ea 0x24a43c885c10b86 0x14242ab8555044e) (w 0x101c182831108b6 0x238432888f10812 0x1ebc0c4824f0d0e 0xac30287ed15da)) (q (w 0x10f42d6829507da 0x9c41ab8a0c8057 0x19ac52381f5927a 0xac13e42278aa6) (w 0x14fc0f585728057 0x218c1138a2c873b 0xac3d9843d04fa 0x291c13e402b96ca)))) (q (q (q (w 0xf5e3d18553073a 0x50c03784ab0011 0x255c06681690126 0x14f42b7856d009a) (w 0x5642ed810101f6 0x78c3af85c3050e 0x1e8c2ab85551252 0x2bdc076833e80df)) (q (w 0x59c0d98b170a22 0x6dc4f140939252 0x2a0457b8b170956 0x255c066853d02d2) (w 0x170c08080fb0bb6 0x24c3af82b502b2 0x1be3d182d500de 0x5641f289570201))) (q (q (w 0xacc0f5875f0af2 0x1dfc328806f0a7e 0x264c127828f0d0e 0x100421f84cd0172) (w 0x1f9c2d883ed082e 0xf5c421827d052a 0x1f9c41c81890eb6 0x1554542402b8056)) (q (w 0x2ca4102857280df 0x156c52340ed8aae 0x15e2143c9290566 0x13fc1ad83d783d2) (w 0x13ac284ca51121e 0x15be2758a510f6a 0x14dc200875b9256 0xf5c27f402b8056)))))) (q (q (q (q (q (w 0x7a427f43d7921e 0x1e4c11341e9921e 0x89e13e896f0f9e 0x1f523adc5370eb5) (w 0xac3e7843d044e 0x89e26683690057 0x1fda3dac2d915c9 0xcac22c48258c0a)) (q (w 0x15cc50683b90a5a 0x78c103820b0aee 0x19ac273839d0506 0x232222cca630aa6) (w 0x28740f148d78906 0x120c5c387b0936b 0x146405c82d093c7 0x26d2542c3ed05a3))) (q (q (w 0x257a4dac5990b86 0x116c35388bb02b2 0x14fc3d989b492bf 0x17c4af85df0bc6) (w 0x26d62d88a8515e6 0x1c743b381fb1251 0x118c0808acb02b2 0x1b6c46a86530c56)) (q (w 0x20843d9886f052a 0xacc2ab80928e3b 0x37437440939252 0x16cc1f68423083a) (w 0x226c129823d1436 0x404325864911c2 0x11862d8815908c2 0x1ecc1a084170125)))) (q (q (q (w 0x102423088630ece 0x1e1c4af871d080e 0x2bcc2d9828f00be 0x2084431887110ee) (w 0x26d414a8a8510de 0xaa374c5b107da 0xb3c43b471d950a 0x21bc402886310e2)) (q (w 0xac374809d0e3a 0x116446446e9844e 0x1e5c3fb879d08a6 0x5643ab471d8fda) (w 0x28ac5a5810090e3 0x267c36d832b0ca6 0x25e43cb83ed11da 0x257e3f785ad0682))) (q (q (w 0x1e5c4af89e312c5 0x257e02f87ef0a32 0x176426f8b7108a5 0x24c4388100936b) (w 0x14ac36d87770ca6 0x1e5c1a0841711da 0x2242295c7ef0b5a 0x129406c81530656)) (q (w 0x6cc2ab87770a22 0x14ac4b189290126 0x1e5c1a08417136a 0x25e402f871d12be) (w 0x14642d687ed0682 0x89c374827d0fde 0x1ea40b742278056 0x26dc2cc84fd09fe))))) (q (q (q (q (w 0x1d6c113416f8a6e 0x1e434042278802 0x24f439c80fb05aa 0x1d542aa896702b2) (w 0x137c27084d90d7e 0x1e4c23f84730906 0x7fc2f5452b8172 0x2a04160849105e2)) (q (w 0x1ce430e806b02d2 0x5642c7823d031e 0x1d54265824f12ce 0x14ac5c68093052a) (w 0x1e4c3ec8341082e 0x1b44396869f0f96 0x118c3ba862b158e 0x198c57d87df0b66))) (q (q (w 0x97c2e686db0ca6 0x16c405c840911aa 0x11143ea83ed0616 0x1f5a035c7c704fa) (w 0x1004113806b0eb6 0x145c537402b8056 0x63e443887700d7 0x157c130806b0d85)) (q (w 0x2b0a035c18f1216 0x1bbc2cc86b9066a 0x177444388771086 0x19d4035852d0cb2) (w 0x1244502806b8db6 0x1b4444d83ed083a 0x13dc1cf8b72831f 0x145c2c9823d04c2)))) (q (q (q (w 0x1c0c0c48a6f11d2 0xbdc2d884070dae 0x21cc306886283ff 0x196429681ff044f) (w 0x12444aa80390c4a 0xfb4203818f00d6 0x2bc2035ca050b62 0x624113418f8c1a)) (q (w 0x1b6c14a862b049e 0xfb405c840700d6 0x116c23c84890b62 0x2d3c523406b8056) (w 0x20143d9887703ff 0x94c12782390312 0x1892160c2950566 0x132e2ef84638b7e))) (q (q (w 0x24a45b18a8d0f15 0x132c312860d0f7a 0x198c54687848a57 0x14ac3d7886d1252) (w 0x132c16086870ca2 0x1ac0158a050b62 0x9c4288406b8172 0x157c4de83350a57)) (q (w 0x20e443b88050d86 0x11e424488e90312 0x291a2f5c5b108b6 0x7fc40546818ac2) (w 0x1ba615987bd110e 0x13cc29684630bb5 0x1a1438186e90a2e 0x16c40c484cb04aa))))))) (q (q (q (q (q (q (w 0x7fe15981fe8e3b 0x21dc40285bf0bbe 0xfb42f5871d0f66 0x16cc2db85850b12) (w 0x1ae015806b0172 0x145c32c852d14dd 0xa5414f876b0ede 0x1b6c3158189049e)) (q (w 0x1daa113c2270bd7 0x107238ec869126e 0x1e7c248839116be 0x198c2df80370bb6) (w 0x20dc4368765111a 0x19440e5804d0c1a 0x1a14343889b0c32 0x145c14a824f0cfe))) (q (q (w 0x101c22d81890996 0x8942d88409060a 0xde1f682270e3a 0x13643189370ecd) (w 0x1c0c2df8a0109e5 0x93c306868510da 0x145c01b82950b0a 0x1c7402681890996)) (q (w 0xfb4113840708b6 0x1ac0158a050b62 0x22da01bc06b12c6 0x205c3bf87fd113e) (w 0x26942b08a470cfe 0x232446c82b30582 0x120c21e87a31086 0x180c41f404d8b62)))) (q (q (q (w 0x134113c43d00d7 0x1aba026c0370056 0x161420e856b0132 0x15443bf80310b26) (w 0x1ae40e584f30922 0xab446e89b112b6 0x26a444d86190e06 0x14b433f86850d0e)) (q (w 0x176c127831514c2 0xa7c4c984090bbe 0x145c0c485eb0b7e 0x20e4421875f044a) (w 0x10f43d18811107e 0x89c26685b107da 0x2e401b802b009a 0x13621e87d4806f))) (q (q (w 0xac01b87cf1492 0x1640af8a0a806f 0xe4c0ae87908133 0x3862d880e10a86) (w 0x279425e84c504c1 0x116c37485de82bb 0x3645b386e30ed6 0x2a5c070815d0f16)) (q (w 0x10f4434827d02c6 0xfb441f88870b7e 0x170c599415d8b62 0x576306815c844f) (w 0x2792156c43d10d9 0x97c13e42c19602 0x94c5ae88dc862b 0x247414a84cb85ae))))) (q (q (q (q (w 0x238444d845b0bbe 0x54c32586490dc6 0x1ebc3c2866301b2 0x9f4070843d0582) (w 0x16c41f682ad0b7e 0xa542a284ca81c3 0x226c22d85df0bb6 0x192c32486e311c2)) (q (w 0x16fc33180d902a6 0x20dc42187fd1592 0xfb418a80e10f46 0xdc015815d0b62) (w 0x150c24485da806f 0x12f426286c481c3 0xde05c803682bb 0xab62ed8599121d))) (q (q (w 0x1814301843d10d1 0xde015803700d6 0x1c6a265c32b0c41 0xac0e8458582c6) (w 0x10f43f645eb806e 0xde01b87e70bd6 0x1fca2f5c04f01fd 0x105c21f46af8c06)) (q (w 0x27c238ec3410d73 0x58c4c1472d8006 0x192c2c485068e73 0x1dac3318a5b053e) (w 0x158455f88d90f16 0x21cc2758a1f04fa 0x1ef42d883ed16f6 0x41455089a88a0f)))) (q (q (q (w 0x2bc4283849111ba 0x1ef444388690b7e 0x158c2454507888a 0x150c2a286ef03c6) (w 0x177c2f185c10b86 0x1f1424189290f8a 0xcac35a856a8f23 0x243c4a885510a5a)) (q (w 0x13ac0ed81b30916 0x6044c48aa28aa3 0x5640808a0b0c96 0x17c112851b053e) (w 0x2460b580908ad7 0xee41e58a7b0e9a 0x15444a88563042a 0x1e440d9848b16d2))) (q (q (w 0x9f402f856b0ede 0x105c5bd887709d6 0x89428d834107da 0x141c222886d0172) (w 0x291c40d88048aa3 0x26942b082950f0e 0x16fc46c87b103b6 0x2b458246b58f66)) (q (w 0x192437180f91122 0x53c02f866301b2 0x20842d8825f159e 0x2b61f68b7b10de) (w 0x22ec22d89a51351 0x1e1c343895b11e2 0x201411c881b14d6 0x1ad43b3829f015a)))))) (q (q (q (q (q (w 0x16fc2d888630f66 0x1842056c3ed16f6 0x5f40038a65064a 0x24a45c18712800f) (w 0x16fc070800711b2 0x13ac50f85610abe 0x2cac4c58a0a800f 0x1d3c02f80d902a6)) (q (w 0x15ac112851b07da 0x3e61b4827d157e 0x100405684eb000e 0x111405c85b10682) (w 0x26a2056c5510a0e 0x53e43187b31062 0xb462df83ed05a2 0x1c27585b101f1))) (q (q (w 0x1c4b184010682 0x23742af856105a2 0x154405684911216 0x11141a084010a0e) (w 0x177c11385e2815b 0x116c4d440f99252 0x4044b582f0844f 0x141e14182b485a3)) (q (w 0x1dd4523881b0f91 0x76c4d28561052a 0x16fc3c988d90f62 0x237408282268aa3) (w 0x364113c4910dc6 0x22340ac8afb0322 0x1e4c3ec85cd07da 0x1f542a887550b7e)))) (q (q (q (w 0x2b43ef84450b62 0x111650280ad8172 0x25444fc80470595 0x122c0d985430ac6) (w 0x1e2c40582ad05aa 0x3e414782cf03b6 0x1ef443c882710e6 0xab624185e5082e)) (q (w 0xc165c3250a01 0xd0430182ac859f 0x11141f68b7b015a 0x13a423088ba855b) (w 0x564080864b11aa 0x209c3b5829f00be 0x111630185b110f2 0x11862a28aff1339))) (q (q (w 0xab605682ad0889 0xab4056860315e1 0x111630187da855b 0x2392056c0ad055a) (w 0x8940b18739169a 0x13b42d688ec855b 0x4f43318ac48aa3 0x154436d86530b9a)) (q (w 0x1cbc19f413d8682 0x68c2a188dd12a2 0x114c47288c11352 0x287c2af856102b2) (w 0x1fbc00384eb0eae 0x100430687ed027a 0x1e5c1a085cd082e 0x16fc3e387f3044a))))) (q (q (q (q (w 0xac01b80ad0fee 0x4f64cb8648800f 0x291c4eb82bd0fc2 0x15843bb84911362) (w 0x23640ed89a5020a 0x15463cb896300be 0xa5c36f85930241 0x16dc18583ed1116)) (q (w 0x7442a887ec8243 0x2b43e387f7000e 0x3e2003c0370056 0x2b435745518906) (w 0x1e0158037000e 0x78a015c5610915 0x115418040ad92e6 0x24b414980a18142))) (q (q (w 0x16dc43f4455848e 0x1abe0b489de8ad7 0xd92071c5b701c5 0xbe41f843658b6a) (w 0xfc62618a3485f3 0x225a17ac2f50e41 0xbdc43346b58b62 0x1ce62d68ab28e43)) (q (w 0x24c23c8c5ad1449 0x2afc16047cb8a36 0x1c562d687148583 0x286a410c2f71515) (w 0x16ac36a42f785ee 0x209e06b8ac08dab 0x1c7a418c5ad11dd 0x16dc1ac471f8b5a)))) (q (q (q (w 0xa5e2db829686b3 0x31a433c5b716e9 0x16dc09d40c786da 0xdb613b80068277) (w 0x28ac438c45b0dc5 0x37c436833502c6 0x9143d0843d0dde 0x210c3e283ed110e)) (q (w 0x1a8455e487f8562 0x193c188861914ce 0x29dc30b8a4d092a 0x8942d681630b0a) (w 0x1dba350c0df0a2e 0x37c3508b6710fe 0x22042d6843d10da 0xfb443b880f1086))) (q (q (w 0x2d5c4a546a1813a 0xcd40778b2710ff 0x5fc5c884c9079e 0x16fc5318a87087e) (w 0x16b4371489785f6 0x21cc43480df02c6 0x237c22d88971016 0x100415887b10f42)) (q (w 0x23a62df83ed082e 0x2a1c2ef844b112d 0x58450648978b7e 0x225c489820b040e) (w 0x298c335843f02fe 0x16b45b341618aa6 0x21cc434876b01be 0x105c20081611016))))))))) (q (q (q (q (q (q (q (q (w 0x2a1a44bc8e907da 0x20fc3af87fd0c62 0x16fc4748897087a 0x157c4e889548c63) (w 0x1c4c2db80df0b5a 0x116c306880310c6 0xac43d088df05f6 0x16b459748978b7e)) (q (w 0x200c431876501be 0xfb42ef845b0c1a 0x124408248e98b7e 0x1ebc0ac8a031226) (w 0x23a430688030eca 0x89c5014897912e 0x16fc1f680df02b2 0x20e43af85ad044f))) (q (q (w 0x10f447d87fd0f46 0x1a842df8631112e 0x16041898a4c8c63 0x15ac13488210e42) (w 0x254431081a3005a 0x124c324832b113e 0x16144548617092a 0x10f4436816301be)) (q (w 0x203c42188810b6e 0x982189c63109d6 0xbec2ef824312ee 0x16fc4c0891303c6) (w 0xbfc310456b94c6 0x3c008800906fe 0x1a8627587a101c2 0x177c12189771615)))) (q (q (q (w 0x1e6c48981e305f6 0xa2c0f148978b7e 0x113446e8a6502fa 0xbec2ef848d0896) (w 0x13ac50f85610b7e 0x18343d7891291d3 0x15844f6840111d2 0x1b12474c4eb143e)) (q (w 0x244c46482fb08e6 0x1a84474843d0f46 0x287c2af85610ad6 0x13ac4f683130b7e) (w 0x21c2189c63109da 0x227c15e89a912a6 0x1dd432488dd151a 0x2d8c06f88a90922))) (q (q (w 0x16fc3ea81630b0a 0x1f7c3c9843d0b6e 0xfb418987cf0f92 0x18c602f87be8627) (w 0x16b420486db0ca6 0xd041f688771026 0x2502350c80f0626 0x27ac0b78887044a)) (q (w 0xcac4a8850b0346 0x193c44d8619089e 0x13ac1a086310c92 0xfb4200880f0d42) (w 0x23ec21f46a18626 0x21c61a087bf8802 0x16b43ce845914e1 0x25ec40583490a32))))) (q (q (q (q (w 0x13341a0879b100a 0x1dac4a9822688b3 0x237454382bd0f7a 0x2a4c3248491113e) (w 0x16fc02f80df0c62 0x21c418c84590b6e 0x89e2df8341082e 0x16fc1a084170f7d)) (q (w 0xc2c2d68b388633 0x183440188630eca 0x12dc0428b2a88b3 0x25ec1a485ad00be) (w 0x13341a083ed100a 0x53c4a98aa68693 0x2374082855f057a 0x124446a889f1216))) (q (q (w 0x18c4549864b0c92 0x16fc1f6805f01be 0x11641a485b7099a 0x25720a7c2270632) (w 0x2d344a042278616 0x193c44d8619089e 0x225c11286310c92 0x287c2af85610ad6)) (q (w 0x53c27684eb13da 0x53e18983ed0d42 0x2a1c15e8491132d 0x1f5218cc5bf0cd6) (w 0x2ce453b875511f6 0x89c36d865301be 0x16fc1f6830b0b5a 0x232417d84ce8693)))) (q (q (q (w 0x157c2b0843f1226 0xd243eb84eb143e 0x53c3e487df0f26 0x10041b683130682) (w 0x1c6a0a7c007082e 0x227c13143138922 0x29dc248864911ba 0x1f32131c0df0b0a)) (q (w 0xb644be434995d6 0x10f4302880285b3 0x28c4db44598ffa 0x21fc5b744cf8a6e) (w 0x1c4c1e78335164e 0xcd621e87a1048a 0x127444f8b3f1041 0x1c6c1d183110c92))) (q (q (w 0x5645418b391152 0x15ae2d680df058e 0x15ac3b283350c49 0x21942f2840110c6) (w 0x13ea2b5c605087a 0x294452785c10636 0x13ac29b84cf00de 0x179421e856b0c4a)) (q (w 0x110c322406f88b2 0x15c410481e28887 0x2c5c36242098af2 0x1ac0b387a1048a) (w 0xa3c3bf875f0dce 0x20822b5c605106e 0x2ce437181a70712 0x127444f8953033a)))))) (q (q (q (q (q (w 0x22a438d83a30c92 0x20ec2b581591506 0xb1c1f680df00de 0x27b4104406f88b2) (w 0x1ba104c599079e 0x1be003814f06da 0x1322b5c6050fa9 0x53c03787cf0c0a)) (q (w 0x1d641588ad0809b 0xcac329810102b2 0x16b4113899f0db6 0xd04402897b0a32) (w 0x293a037c79b00be 0x1a8629b816f04b6 0x9dc1a0840100de 0x202a037c3ed06d2))) (q (q (w 0x1bc13b83698c06 0xbdc4a8886e80df 0x113c0d184090656 0x89c0ce80e312a6) (w 0x127446a889f1136 0x18c4549864b0c92 0x17c03782c701be 0x1f22037c5b307da)) (q (w 0x15aa373c06f04ee 0x2c5c35f456b80de 0x1d5412284830f42 0x16b45268b390296) (w 0x1a843eb47bf8616 0x100414787750f7e 0x15ac373806f0682 0x53c026806f088a)))) (q (q (q (w 0x16c4116404d800e 0x9e43f087fd1006 0x1bc266811e80df 0x1fc4321406f809a) (w 0x147427787090ace 0x47e188825f013a 0x1edc3b48b6d10f1 0x1b8c22d811f00ca)) (q (w 0xfb42d68b67149a 0x161424984950376 0x23840b186170656 0x47e06f8a770c96) (w 0x37c43b81510fdd 0x53c306811e829f 0x2bd208fc06f009a 0x157c49489a905f6))) (q (q (w 0x1e1448588dd1012 0x209c2df87650922 0x21b43d7888d165a 0x1fda0a7c5b70fda) (w 0x98c0a8c88105ce 0x13ac195850f0346 0x53c0b1811f0c2e 0x236208fc04d00de)) (q (w 0x1d7c3bf814f934a 0x1f9c3d1888d104e 0x47c2db8151087a 0x170c5c2406f80de) (w 0x47e49485df0bc6 0x1bc026827908b1 0x148c29086bc845b 0x2cb453980190d26))))) (q (q (q (q (w 0x16cc1f682390b62 0x181412f809d058e 0x10f43f3401981be 0x173430280190fda) (w 0x13413d806f045a 0x1dec32b819080df 0x1f84403843f099a 0x6ec20b84010b9a)) (q (w 0x1920c8c2790682 0x1c0c22783470a3e 0x2cac36886d71136 0xfb418585ad044e) (w 0x1a9c464422d81be 0x1fbc457888d052a 0xc32131c5b710ee 0x27406f87ed10ca))) (q (q (w 0xc32173c11904be 0x97c04e80df0682 0xc4c46e430d845a 0x114c3ab89a902b2) (w 0x287c59a855f11b2 0x16fc186879709d6 0x46413182e702a2 0xc360c88341045a)) (q (w 0x22343c4814f0ed1 0xc343db87f1104e 0x8b413182e702a2 0xd040c885b70232) (w 0x40208cc04d00de 0x2c2a0a7c15f00b6 0x5cc2bb84730aaa 0x5a41f282311502)))) (q (q (q (w 0x4248814f0e7a 0x202c3bc843f099a 0x100413c828f0fc2 0x14542d98341082e) (w 0x89c36d865300ca 0x8a42bc400187da 0xf945be4173968e 0x14dc325814f0e7a)) (q (w 0x200c1b4834111a2 0x9e43f088050c0a 0x201a000c00107da 0x1c92000c00104f2) (w 0x5bc3cb89b5121a 0x1fbc2e688c30fe6 0x8b430287ed0c06 0x10042e680010032))) (q (q (w 0x13403781190682 0x9d2000c04d04f6 0x51c58c40198b3a 0x155c489404d85aa) (w 0xc941ed87a90ae2 0x13ac52784fd0332 0xb64335406f8a6e 0x3ea08cc5bf151a)) (q (w 0x103c324414782b2 0x8b615e89528323 0x2c9c5b782050371 0x98e0118328840b) (w 0xa3e1a08277006d 0xb6600182050011 0xd82173c6050ddd 0x23fc5938205007a))))))) (q (q (q (q (q (q (w 0xf61e782d90652 0x100412287a105ce 0x2cc302876e840b 0x27b42ae81e285b3) (w 0x822186c5990ae2 0xb9c4db8537084e 0xac412287a1040a 0x100419a420585b2)) (q (w 0x26dc213830c8413 0x1c4c1e782090a6e 0x2c8c15882450f42 0x18143e24205840a) (w 0xa3c31282050f5e 0x10fc1a08001006e 0x58201bc401082e 0x816200841704ee))) (q (q (w 0x4400789170ef9 0x15642ad837f0012 0x13cc17a42099216 0x6741c181810382) (w 0x3fc20184d704ba 0x16042c98693114e 0x1b4437986ff046e 0x265c14b86e50c92)) (q (w 0xa3e2db83ed0842 0xb6624884990411 0x2522173c0b30ea5 0x21e433d42f584ee) (w 0xafc161860d0c3a 0x2741f6829710ce 0x1834130429784be 0x1244485855f061b)))) (q (q (q (w 0x37c05b80ab052e 0x7940f9825d046e 0x1e8432c82fb0a96 0x8141c780a50562) (w 0x2cc306876a852f 0xa5e10282970623 0x141421f855b0f49 0xaa412d82e712fa)) (q (w 0x100429b89b70d56 0xe3c00343138b7e 0x1264575878a8653 0x26f415e828f0922) (w 0x3843d082610f7a 0x14b42df88df08b6 0x37c0b182b10cb2 0x2dc055860d135a))) (q (q (w 0x105c18980a50802 0xa5c18983290622 0xdc0038001082e 0x244c17d815c851f) (w 0x16fc3bf8a9915c6 0x105c0b0415d942e 0x29220b0ca490802 0x105c13b81610626)) (q (w 0xa3c01b80070002 0x131417085fa82c3 0x81c22585f8851f 0x14dc57e8573091a) (w 0x244c2ad86ab1472 0x26f214bc5bf136e 0x1c4c0ed81dd1606 0xac43d082fb0a96))))) (q (q (q (q (w 0x410282771646 0x81601b800702c2 0xc46275855f143d 0x2c8c3d080e10e26) (w 0x400382050b7e 0x1e6201bc03702c2 0x178c4fe85c303e6 0x120c47d82b10f42)) (q (w 0x5841b6894882c3 0x40528037000e 0x1a344f9871e840b 0x1774507845b0a5a) (w 0x1cca189c30b0bbe 0xee41e285770456 0x57c54087328457 0x1c54514845b0296))) (q (q (w 0xc4c48985570456 0x1244250849d0d82 0x2742db83ed0242 0x1da406f82c704be) (w 0x8fc4c641218616 0x6741338ab1034a 0x3b2115c68d0cda 0x8ac50789130bae)) (q (w 0x2bbc39381210b32 0x1da43b385190616 0x2cc05580df00be 0x16dc05283ed016e) (w 0x3b6163825f013a 0x2cc090c6030ed5 0xca605987548457 0x10f449980ed0455)))) (q (q (q (w 0x2940b0832905ce 0x2940b082051642 0x3b600380370002 0x2bc13b8369101d) (w 0x158c4ff420585ea 0x59c272422b8dde 0x13940a588a085eb 0x14341d583a50346)) (q (w 0x188219ac5630a16 0xcd4007801109aa 0x8ac163806b00be 0x1e8406f848304be) (w 0x1ae47d859b0b32 0x154403584450fbd 0x5e40cc843d0a86 0x2bc15889fd0bc6))) (q (q (w 0x1bc090406b8906 0xb9c20080b3087a 0x294102806b1642 0x3b400380370002) (w 0x1be103857680d7 0x154c26c84db1352 0x2be2df8a870cd6 0x269415e89130625)) (q (w 0xbc2076c5bf12b6 0x48632882950d3a 0xb140a989d70626 0x1dac11280ed164a) (w 0x37c02f87670a32 0xb9c05283ed0166 0x2bc2db85bf11f6 0x24cc2df88fb05ce)))))) (q (q (q (q (q (w 0xca413b8949087a 0xc02076c5bf11f6 0x90c23985a50022 0x244c0f188c905f6) (w 0xc4450f89ed0ac2 0x105c17385bf09d6 0x3b42df88fb0802 0xdc000800700d6)) (q (w 0xde14182e2800f 0x14fc57184c515c1 0x47c32c82fb08f2 0x58c06f87970042) (w 0x258c003808f0172 0x16fc2db800115da 0x9e45738151031e 0x1814003800115da))) (q (q (w 0x42010c00115da 0x2a3438b80f908f2 0x1e5c18e82d30622 0x18140a885bf01c2) (w 0x1c4b1827915ce 0x8421f80010172 0x45768401082e 0x18403f84488043)) (q (w 0x26ac32a862f0216 0x4dc09a80310e4e 0x1a4c33089d7130a 0x8fc37286490de6) (w 0xb1409d8421132e 0xfb413c8ae70b6e 0x58c4b1811d0376 0x2ac05b8aed0932)))) (q (q (q (w 0x1f8c0108ae901b2 0xd0400080b9000e 0x862008417087e 0x194c0874061887a) (w 0xf943728b090e76 0xcac2bb844f09b6 0x14f4114883d0aae 0x1454578811f121a)) (q (w 0xfb42e6841715e6 0x37c3cb89630906 0x1c0e9827915ce 0x2e403087e70042) (w 0x4456b406b8002 0x150c25984a90e5e 0x1fdc46089a50f9a 0x5ca03fc1e10b9a))) (q (q (w 0x10042e68af11186 0x1e5c2a884ed0906 0x154403f860312c6 0x1e5c13c806100d6) (w 0x8424180070172 0x1c13d800112c6 0x1e29e890c8003 0xb5c29f839d0bb9)) (q (w 0x862df866b0aa6 0xf84489855b0ae1 0x14dc2df8297136e 0x11940ef892080c3) (w 0x1fe17680fa80d7 0x23e3cd81190ef1 0x3b648989cf03c5 0x5ec0bf85e90f89))))) (q (q (q (q (w 0x21b421c88528217 0x20cc21c88368233 0xf9450c857c8277 0x192c3a188e1111e) (w 0x282c08082190446 0x211c28c818900be 0x54642487e90fa2 0x1034017823b0ccd)) (q (w 0x238444d861904aa 0x1924327821b043e 0x6240808a0b0c96 0x218c432805f0a32) (w 0x10e443185af0faa 0x401081190b66 0xbc21c87ec805f 0x2e32017c00102a2))) (q (q (w 0x1e043b084830126 0x85c08f4093908e 0x1e143a38765090e 0x56404984390233) (w 0x25320b9c15302be 0x218c3f6805f0312 0x16542bf84390faa 0x4ec0b98151005e)) (q (w 0x16ea017c001082e 0x5460c488e1111e 0x8f40698a3f04a9 0x74e21280fa831f) (w 0x14220efc43d108d 0x10fa102c4eb0a6e 0x85e29b892b0ea2 0x24ac10b84390add)))) (q (q (q (w 0x121435f42178a6e 0x10ec0ef421988ee 0x87e2ab85768437 0x8ae2df875d1171) (w 0x1b1a11dc3a30e41 0x140a11ec47308fe 0x78a14bc543063e 0x2d2432742d3840e)) (q (w 0xb9e0a7805b0796 0x4e23b84850025 0x1b1a08cc7af0231 0x238c2ef8b170b82) (w 0xc4e3b0848302ce 0xc7623e84830ec1 0x47c11883e5043d 0x16fc25b8b40843f))) (q (q (w 0x1e9c42987810653 0x198c0a3831d0872 0x2d143c043358002 0xbbc15e843910a6) (w 0xcd4324889f14e6 0xcd611c800101be 0x1c4c2bf8aab05f5 0x26f424884bd0842)) (q (w 0xda63c2886d11ba 0xda21b6c5af145d 0x29cc1b282ef057a 0x1924470889f1136) (w 0x8e406f85b70c96 0xe0e10d883686d3 0xbf21cec4870c51 0xc7c1bf800f0022)))))))) (q (q (q (q (q (q (w 0x6cc08f431f8646 0xcbc448432382f6 0xcc39043cb80a2 0x103606e85ea87c3) (w 0x4b2207c0dd0795 0x27341d283270006 0x2ca429e85370aee 0x145c41c412d8452)) (q (w 0x149a132c265107e 0x129444883278aae 0x17c08f832301b2 0x5cc09d831d0126) (w 0x1e9c20b884703be 0x4b2049c0010ec2 0x10ec4868b6d035a 0x4b6243811f0aae))) (q (q (w 0x1d943d7817384fa 0x57c08743a58872 0x1a443a18651021f 0x97c13e8365043e) (w 0x77c18e88330f4e 0xd4210fc761108e 0x2a341ce43518a36 0x1a041ce44258b7e)) (q (w 0x109e2df84870456 0x1084211849507c1 0x21606f808487c3 0x11163b287af0849) (w 0x1322224c4c51215 0x2852229c37106ea 0xe741bd800d801a 0x13ac52c856104fa)))) (q (q (q (w 0x177c155822b0876 0x1b1a1bdc5bf090e 0x7c045445988f2 0x3943f2401f8046) (w 0xfd448f40e58e4e 0x124e22987cc88fb 0x177c2ed8247098d 0x276200cc01904ea)) (q (w 0x1b4c55240e981d2 0x1c64052881e892b 0x8e4552415182a2 0x135646988b6898f) (w 0x94a0cfc19f04b9 0x1924470889b0a6a 0x56c05880fb0c96 0x94a12ec23901be))) (q (q (w 0x226c21088b30afe 0x3ec325864911c2 0x29cc54a869089df 0x2514177450381ce) (w 0x25d2073c23901ce 0x226c164450981be 0xfdc2d242c9913e 0x5f60be817f06fe)) (q (w 0x26a423b84c913f5 0x9f41438a610cd6 0x18e40be84cd082e 0xdc335437f8b7e) (w 0x494044403794c2 0x290c0b98a7b024e 0x26c42bb821107d2 0xacc155855b0452))))) (q (q (q (q (w 0x10ec01b8487023e 0x133420b837f04f2 0x4962df863902fa 0xb5c10485030e19) (w 0x44004800f057a 0x11dc00982db0992 0x19642ef853f090e 0x133420b817d024a)) (q (w 0x15d2009c6390b7e 0xb8a092c53f03d6 0x42c143406f80de 0xa0c09282b500de) (w 0x242c1d389bd0bca 0xb5a037c0130ab2 0x26f42f2827d0216 0x1bc32c853f0026))) (q (q (w 0x15dc0e78a0c80df 0x242c1d583a700de 0x492009c0130ab2 0x2b842ac890b074e) (w 0x298415a89a908ee 0xa0c3cb86390b7e 0xb7429f839d0cb2 0x1be3cb85bf05ae)) (q (w 0x256120809505e5 0x135c57083b90751 0xdc2ef845b08ee 0x8c404a80bd023a) (w 0x54028805b0e76 0x1bcc33189d7118e 0x9f42db82c90c92 0x55c335806f0fc2)))) (q (q (q (w 0x4c3f187770932 0x4e2df80010c72 0x16fc15a824714c9 0x1be306878a802b) (w 0xfdc13e81ff0029 0x177c11589bd02fa 0x16fc46e84530f3e 0x105c26682db08ee)) (q (w 0xa1415a40958026 0x25413c837b14ca 0xfdc115879f0bbe 0x237416d845308ee) (w 0x4c2df84cd082e 0x76c0ee82e2812b 0x97c30686e8824b 0x179426684530f9a))) (q (q (w 0x18343de41278506 0x8ac13e82d702af 0x26ca0b9c0950026 0x162434541ff8c1a) (w 0x7fc108c4ef01f6 0xa7c1084287852a 0x121c306876b137e 0x36424c81730567)) (q (w 0x5ce009806f02aa 0x49c3cf827906f5 0x105c11585df0a0e 0x5cc00980950b7e) (w 0x126406c81550566 0x4c0e8801300de 0xde426282088027 0x8ac33589a902fa)))))) (q (q (q (w 0x2a6431c81330b7e 0x49e2ac8448812b 0x24007830314c5 0x11dc09381338022) (w 0x5560098639012a 0xa1a0b9c60d10e5 0xb844d4417d82c6 0x87441f42098b7e)) (q (w 0x68c02f8055038a 0x644f480f70202 0x32430c87030ca2 0x374342868704ca) (w 0x93c21d80cd01be 0x7fc0be827f031e 0x8ac53082b502c6 0x12442df85df052a))) (q (w 0x150c0b981890b5e 0x26f446e84bd061a 0x4c45c81570412 0x29240ab842502aa) (w 0xcc1550026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(3,76473450412173452610125981),(4,119860593524869),(6,1017931176953036963),(7,119860593524871),(8,119860593524883),(9,77078356012299594201047127),(10,5172640915809806017255073266368668),(12,5172640913089833563045951326314549),(13,130868728892618215167950853),(15,7674732831760427630725),(16,1148557009375125666),(19,954875284611965077),(21,140203101970607),(23,2821372337702890427014342005622356237691043860),(27,631425893485816489419069440156),(30,40047618317073255131455052648459714728),(34,124258102730887),(37,59847953106111429574983815),(38,4503148070054836992469201363058833),(41,99135754523020228232028167),(48,631425893485996649898248151202),(50,761166618121920597),(53,5172611207969536688684935725523106),(55,131951999328286),(59,72845455265533977341075596),(61,131401304367238),(63,153935721709588),(66,100066162040855),(67,1026920227353051177),(71,77078356138401484822200350),(72,68009751991577410062631048),(73,5132046380902628690467414981550108),(74,9408979020803512901791),(75,10404368998033204142103),(76,3837138962656104972305),(78,1491011),(79,100067639189659),(80,117661972979867),(81,1062975421308969141),(83,1823994134915096582),(86,5172564146903238229817440710402198),(87,1148557009375469730),(94,207993875794555023565875363844),(99,139102516584605),(100,131953609941046),(103,119996218156275477900427295),(106,139650191335478),(112,1139548160047816861),(113,1396163717401862163),(114,65969876167093161302309371872375095300),(115,3468379737511575330847),(116,93696104843578564000686087),(117,131954817900616),(118,9335043392732535292066),(119,1148550410023805104),(124,9335083946569658286237),(129,1139543212245614756),(130,140204712902831),(133,16174571646),(134,100062001168438),(135,153936527015953),(138,75566313316602463133253778),(139,76473450452706948768088221),(140,5132046384530513206157300386201616),(141,544759510679549850211432243333),(143,9335137989765186732189),(144,1265615403301077024),(145,11437553347727475515423),(146,105015575683230),(147,1148557009375322271),(150,76473450380628463539429524),(153,1148550410762043596),(155,1288081174165708814),(156,67405731857672160349945996),(157,109957605916744),(158,1265563178176593975),(160,68010268423848631332905102),(163,153933574225940),(167,153936526999569),(168,69291141274676464081290942479478464553),(170,77078356138418527185674327),(171,16107462753),(174,631425893485866028464006037534),(176,76472970819332340091953300),(183,9335137994715539505340),(184,1148550410560331873),(185,131956696973409),(186,3911160158018880258092),(187,138554573168781),(190,5132043898070894480420332324167702),(199,35062058741003645136044051),(200,10367601624420723245078),(201,1139536614974136489),(205,810742502202318980),(206,1396149973036613654),(207,564557484106178382911016960132),(208,1026919682631049348),(212,1324083581899038726),(213,1324087980348203014),(215,13356032126),(216,124259243729031),(220,819750800968704134),(222,963857187447693335),(225,8301958157414907936913),(228,10920981455571303841800),(232,131953475723316),(233,3468379737510031573012),(236,32038674249289998237229062),(239,116561722212436),(241,102266259734690),(243,1148550411097661479),(244,8707894651362471190696),(250,77077913403043362943459501),(258,9335137994714801143976),(260,9408979009256694235295),(262,26297162157928486757777430),(264,28412966764657727915606036),(267,76473450452710799139307688),(268,9335047913926496157736),(269,13489668180),(271,344405802617679278390840122643658689445910),(272,119688268305299409180672066),(275,12544240880419607224340),(277,140204712886445),(278,1396220895697494038),(282,1080961229026295973),(285,3505205672211856277508),(286,9335065932723455115348),(290,1139543210634682525),(293,837769598330101906),(295,1387141674136010772),(299,1139543212245614780),(302,292183169190855131647697133597),(304,1080983771162443888),(305,1026937276964839565),(306,1080989268317118505),(309,124258908332187),(320,130870721258093759498174490),(327,1148555357825917087),(328,257522057164172478927826354196),(331,9335083949870810767524),(339,851279847053607069),(342,8449117745848080736276),(343,1139543211641315501),(347,1135011022027194523),(348,138551150149788),(349,131956428742752),(352,9408979000460064317536),(356,1860039978256883743),(357,5132016674573996467982646822371460),(358,144295676237479092629783422816950273032236),(359,5132016674573996467982646822371463),(360,2287666507508053344264),(361,860289795288826018),(362,860288145685758111),(363,1148522920622260386),(364,5172640919436878691552081669251159),(365,77078356061860084581908638),(370,628940642055360348704992313486),(371,4169432575156477394961),(375,1396163716932059167),(378,8302034753246813479069),(379,262470492369558262365773406226),(380,32039670540121858879045636),(381,140204712763580),(382,887298196832829572),(383,896305396087570564),(384,981902380739747986),(387,17047617661),(390,1080983771162443873),(392,17114636495),(393,626470505961023900161797685276),(394,12080971831),(395,11953868503918762827780),(396,15238159161893463973943),(398,1139534415614607388),(399,1031444175731146949),(401,9335137989765790752925),(402,954875284611965060),(403,132502896558151),(404,9408979012007419461791),(408,1468216364308684806),(409,31433842382079912250097672),(410,76472859692959850094305300),(411,125909249663140),(415,963883583378350214),(420,631425893043243252636901089442),(421,8458210500013480715471594657038391),(424,12101573063096723341353),(425,2810165),(428,28412966863738020437475350),(433,131955623206996),(434,1396185707164639254),(436,695798774901048078207161901076),(438,11363649242107862130708),(439,15053020595190753755202),(441,923326993851793540),(443,932334193106534532),(446,986377388634980484),(449,123151745450056),(455,131953542832182),(462,9335178518313542369437),(466,626470505518166930005162721308),(477,1144046262788169902),(480,77077913403047209287803025),(481,168798831488399070400004514319924462108700),(483,8449626707038980866180),(484,9408974517204422500559),(485,3468379739159299014663),(490,1085485721589112977),(491,72846488526432772126310568),(492,881448370657337264749968695332),(496,56826890384325049247278468474989518852),(504,77078356138419626764943519),(510,139652204601428),(511,1144046262788145326),(514,1531274456545656852),(517,309517654471344368206515503124),(518,1261055727171272711),(519,423386198627844103),(527,1540282755446259734),(530,9408979005406457356445),(531,9408979005407866667165),(533,10367592619970448998420),(545,2515281263158860604190494181310492),(546,77078356061857332111081500),(547,12544308439912179998740),(551,1540278906820018231),(553,1008928926440464542),(554,619038331847659695132846284983),(556,76472712506382259313680468),(558,123314344747336099095494722),(560,1139536614974521517),(561,139105067204832),(562,1085469776657326242),(568,139653010137184),(574,12618104422856248451091),(581,130857253134511),(585,631425892858739793548415516830),(586,59156893081821415007425472583042408484),(589,1144031963700273247),(598,15369535652),(605,1139531116677685405),(611,11363649245956488470569),(613,1017913582619246663),(615,9335178533710396670133),(618,2048738790276218430029222100934687),(628,15384967400829514850324),(637,981897982156251301),(640,76473007717332334281031812),(643,860291444757594268),(644,10330613578273650974737),(658,1135037413527748780),(660,1860038328989442086),(661,130855172825271),(672,1085498366040318125),(676,571987391796207624),(678,1135039063399170220),(679,1144046262788087982),(680,9335083949318437355677),(691,1387155418165714980),(701,12101519022650443767849),(705,11438129865658947002390),(715,129359564235807841105625138),(741,1144052860663316666),(744,881451091183166767883663155268),(755,1085498366040072337),(766,1135039062526124128),(776,8449559153044570308740),(777,10367601642015057035286),(778,1769950938648330244),(780,3481897),(781,15385052987366054699085),(782,1823994134176776196),(783,1842008532686258180),(784,1017922379652071558),(785,10920981438528873611272),(786,17047617760),(787,1950105371452784676),(789,3547445),(790,138554572144737),(792,10330568534580795875348),(794,3219725),(796,1148557009375371469),(798,3481873),(799,3547409),(800,14352044320389790793794),(801,14499618272979467206722),(802,2515281263158786803703400460992540),(803,16913399905),(806,12618144956902162350135),(808,3514649),(809,3547417),(812,140204713017532),(813,140204712779935),(814,3383583),(815,3514655),(817,153937466613780),(821,140204713058494),(823,3449129),(824,131955757424726),(826,3547433),(827,11363757363133736697892),(828,139652338819158),(830,1842030525603495980),(833,3121461),(836,138552827191382),(841,3547447),(842,126035018231867610875183154),(847,3547457),(850,851279296895164548),(854,3318087),(855,9408924968811890991249),(858,1387155418501308469),(859,3481929),(860,123159531028567),(863,981897982156013608),(864,14610298737421724516418),(865,1026940575633997924),(866,981897982156275784),(867,981901280825409620),(868,2271892347914856037619194541916176),(870,1134987379439861884),(874,37783433354946641343717405),(876,1148555905367113890),(878,2353017033360195295243216618029064),(881,35062243352584859074871316),(885,138549807513654),(886,2555846082366163931527589801771038),(887,1144034165945630846),(890,250091696365723697946879582228),(891,117659891580982),(892,3514721),(893,1080944183911415920),(894,963850593599782998),(896,107599010100150317097787465),(897,3481957),(901,140203906572383),(903,15167184935),(904,180871810433032),(905,1008926177124515936),(906,257522056942897136030431387656),(909,3468379745757912367124),(910,123159530102857),(912,2878016373705731522564),(913,1819512527802261548),(915,1787965337157812228),(918,72241656614175693541277829),(923,1261030437799755793),(924,107598235323386772274356229),(927,1148557009375502556),(936,129757741818069),(941,9335137994715539341480),(952,1535760461839237140),(953,77078356138424574701568096),(968,12544348975607361216585),(970,68010120971497080356036754),(974,1148557009375469775),(975,9335178533160573698252),(976,139102919237789),(980,139101979844796),(982,995412079304810661),(984,1139548159779242141),(986,1148522919883980959),(988,140203907711152),(989,35666780058377317022613524),(993,1148557008368713906),(997,12101573059248096878609),(998,9408979010355870482590),(1010,8052963399303364416785811996065796),(1020,98967322140813),(1021,122407650373614628820762655),(1033,9371972920119111884869),(1035,900819991636017215),(1037,35062058772539289297477652),(1040,32039854985043498058178566),(1041,3394583752916426997780),(1042,139650057117748),(1043,531471488965320735),(1044,3394583752916426981384),(1046,436895897662758920),(1047,628911624662493794067850821662),(1048,257522057164249056065618214932),(1054,132504440135849),(1062,631422264494694302494345109649),(1069,138552693104724),(1085,1261037034802487318),(1089,132505581248678),(1093,12618104422856248696854),(1095,3416421),(1097,1013431976714698785),(1098,1540284404713701407),(1100,1387155418501275701),(1101,3383639),(1102,564567156693471053444235296900),(1103,3383607),(1104,2287643984012358369288),(1105,35666447904377508301373462),(1106,7564052382712138514580),(1107,1261038134985228295),(1108,1261055728110796820),(1109,544759509646406076895413289100),(1110,140201021530278),(1112,132507124736176),(1113,1540282755446104086),(1114,11437512784544503603222),(1115,11437373172956055117855),(1116,140204713017564),(1117,12544308438262644121620),(1118,11363716799950764785693),(1119,169330361147421),(1120,8707854093673433104436),(1122,8744711522236567945300),(1124,140204712886460),(1125,8892344075503711551645),(1126,1391646373744869408),(1127,1144046262788145329),(1130,3416405),(1131,1148557008301424797),(1132,9408979012004332454045),(1133,140203907653798),(1134,140204712902846),(1136,3416373),(1137,1139543210634739869),(1138,34154847844943360432537620),(1139,4612068869479248314397),(1141,1013430876330582176),(1142,6896583820305423996690734640431124),(1144,3514709),(1145,25692699239112873404039188),(1146,139102986403949),(1147,17047617633),(1148,12544308434413078077460),(1149,1139548159779184797),(1150,67103463383179566070808718),(1151,123159531086023),(1152,10367592616121956859924),(1153,1396185707164614694),(1154,257522055762161382530610438152),(1155,1337603178216423456),(1156,1017933926738911410),(1157,140204713033950),(1158,76473450484239292985262237),(1159,8707894651362471149736),(1160,9298240002969432588484),(1161,1139514621721690274),(1162,11474397264393022095380),(1164,436896997308620808),(1165,2576128490155799620174094440783916),(1168,9408857393373782548642),(1169,1139536614974398628),(1170,11437512784544503603238),(1171,1396185707164639270),(1172,1139514621251829917),(1173,9335137994716076212392),(1174,1126024165750956215),(1175,3514711),(1177,900805693085909013),(1178,1139534965237235890),(1180,1927609365696012341),(1181,1396180759832092691),(1182,132507124760749),(1183,10920940906132697063462),(1184,10920981438529343397926),(1185,138554573062240),(1187,9298244511516996534476),(1191,12544348966810663755796),(1192,15369552038),(1193,1396180210076278806),(1195,109960826789897),(1196,3514697),(1197,1148555359033999519),(1200,12544240884268099321929),(1201,98966516178965),(1202,2531609),(1204,1148550411231617183),(1206,9298244511516996272300),(1207,139649251811368),(1208,12101519016052702871593),(1212,8412616116498780954676),(1213,8412616117598292582454),(1215,1396180759362289695),(1218,1396163716931960863),(1219,1067478469435760772),(1223,900811739527299112),(1224,1148557007630229663),(1226,257517825333530544712203034632),(1227,1860038328989499447),(1228,1261048029985800197),(1229,139104396026020),(1232,92368641007625),(1233,841868446055898499884641828884),(1235,2793753),(1236,9335178522162974015650),(1237,1751936540138848260),(1239,287229897544285106193853308948),(1240,140204713033918),(1243,1139548160853319868),(1244,15167725703),(1245,140203706310846),(1246,140204712779966),(1248,1085498366040023207),(1249,15973785798),(1250,9408924967160610390178),(1251,1148548761762971814),(1252,846844682976043694842144284694),(1253,9298185943824139460677),(1254,1022438075987951764),(1256,140204713033823),(1257,153933708443656),(1258,549955457943075926825608593813626308378665),(1259,153937466613768),(1261,1261048030589878294),(1262,2793783),(1264,1819512527466668073),(1267,999917328870719511),(1270,1139536614974202029),(1271,130857051938942),(1272,72241656614175693541277830),(1274,9298163434072474353694),(1275,140203907481776),(1277,140203907596385),(1278,9335043396581295685780),(1283,10920940921525859852293),(1284,15680200863405396246536),(1285,31433842382078812738453512),(1286,140203907399846),(1288,1139543212849471689),(1289,1148557009375445199),(1291,1148557009375109293),(1294,132506319249583),(1295,17114710242),(1296,981902380337037398),(1297,1837515932202229766),(1299,238046415077384),(1302,139653278367841),(1304,10367592637564782788676),(1305,8228216247351033626654),(1307,8153843723933491298312),(1308,1139548160853319900),(1309,139649252040744),(1310,940872213290279993158461399100),(1312,954848888547090453),(1313,1071965575448985769),(1314,1085493419445756077),(1316,131952670416936),(1317,15973761121),(1319,15839568036),(1320,15839568068),(1321,138549740183592),(1322,118208774864936),(1323,125907370434695),(1324,15973785697),(1326,153933708443668),(1327,12544240884268099248148),(1328,103915929854108),(1329,17114734818),(1330,137454323122354),(1332,11437733491712570310678),(1333,1387155418031472669),(1334,139650191564854),(1337,1396163717401862197),(1338,8707894651364618895560),(1339,153938137628692),(1340,15973761063),(1341,963883583378350217),(1342,1531277205324726301),(1343,15973761159),(1344,8892344075504718184593),(1347,140204511731934),(1348,628940642682585683704784609415),(1350,140204712517791),(1351,1148550410023714975),(1352,1261054628464869384),(1356,1148557009375060127),(1357,123708884181126),(1358,1148555359033942175),(1359,11363937507119301304370),(1361,1878047778421571637),(1364,1396220893684228149),(1366,1261038134381150227),(1367,15385039467770274086965),(1368,10920940921525658525704),(1370,17613609726801645310645872814238875652),(1371,12545173132139743846429),(1372,564555066070044689668406050948),(1373,1261055727171174407),(1375,1148557008301383839),(1381,1387137825308483604),(1382,140203907653830),(1385,76473007717346079250292900),(1386,9335133486717462618224),(1388,8117288054694178029629),(1389,139653077254216),(1390,129757741818061),(1391,1135026966690889852),(1392,981897982156111924),(1395,819754093932625941),(1400,1080962874132307989),(1402,76472823227379098217324640),(1403,72844532914822791717707926),(1404,1261055727976570909),(1408,9408848406517640323168),(1411,77077286146193612059435104),(1413,981897982156128310),(1414,1324092927747874822),(1415,1139548706112372898),(1416,125905222688903),(1417,1842018981268070406),(1418,31243389005767659499948714568716953486502091997204),(1419,8892344074404334141599),(1421,170158797617892902265811495991849829580804),(1422,1139543212245614788),(1423,15348159483824466067464),(1424,1144000075715485717),(1428,132506319184038),(1432,51676131947705964794414211336941781012),(1434,17114611887),(1435,1722613296613249002815401244897197149172322529077274787860),(1436,4280036485002005241885),(1437,1540340479806816311),(1438,623994323798635252136325742724),(1441,1148557008100360354),(1446,15368511527),(1448,140204712902863),(1449,72846082621492610465308804),(1450,9335183037306198368418),(1452,139648446734364),(1453,139103456428220),(1456,131953610170422),(1460,125906363752623),(1461,169876023050248),(1462,76473450412169604319428765),(1464,132506990543055),(1468,1265544484197007380),(1471,8191210140077751648279),(1472,1139543210836205744),(1476,1085498916467212414),(1478,9335137989766126428322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e406480df02f9 0x237424881d114c2 0x177c1048019084a 0x4c0e881570b7e) (w 0x196c186401982aa 0x4c00c8477090a 0x25941b6401382aa 0x22ca00cc0b110f6)) (q (w 0x36432480191136 0x663b7878f15f2 0x121c08f8323064d 0x126c3c780191232) (w 0x40200cc7c5082e 0x37614f80b116f2 0x3340a8864b01fd 0x287457b82950b3e))) (q (q (w 0x47c1918b8d03b6 0x6406e876f090e 0x210c0b1851900be 0x28b430281890f8a) (w 0xc5406a843b042e 0x2094009896f082e 0x104427e40198026 0x5564b28a7681ef)) (q (w 0x29da0bec711069d 0x8e414f80b10856 0x2c742e0831e838b 0xfc0eb41ff9472) (w 0x8a40d682ff0342 0x2db406280c103b6 0x1dbc243812d023e 0x35451685af038a)))) (q (q (q (w 0x28e2060c7c504f2 0x1554208831f0b82 0x31629b8a5914a2 0x9e406a80df0181) (w 0x18140098019018a 0x143a00cc013104a 0x6431240c194d2 0x67a009c4cd0026)) (q (w 0x3b40dc84130006 0x261a00cc20b1226 0xcfc45c84150006 0x283405283ab0432) (w 0x167c324801914ee 0x298c33583190b42 0x10ec50b841713f6 0x265a096c0df04be))) (q (q (w 0x192433582bd0e16 0x58c096805f01fe 0x1044282412d81be 0x1cfc29b89b704b6) (w 0x5fc531419f8b7e 0xc23b889c8343 0x2941d5833f0d8a 0x192400c8a770a22)) (q (w 0x154c16485a10b3e 0x5744fd8a630cd6 0x285c31c8417025a 0x68412f80df0876) (w 0x64506412d833e 0x23c48c85a10656 0x1ff402f8a630cd6 0x4b40d082770f92))))) (q (q (q (q (w 0x6650b843b033e 0x2822047c4d102f9 0x3fc450864f05d6 0x11dc24286ee825b) (w 0x15542ab891316b6 0x5763e285110a1e 0x574195808f083d 0x4b432481a31136)) (q (w 0x21dc02f851901fe 0x37c21d80c51086 0x4c063876f02b6 0x203c13b8012811f) (w 0x4c00c87df011e 0xaf424c89968033 0x1be32d89bd00de 0x23e23b84850619))) (q (q (w 0x1f3452c84530f3d 0x3b41548a8d0ac2 0x1bc047822b0bbe 0x3ac02f80ff0c92) (w 0x97c06f8a490876 0x55c2df84cd082e 0x4c1c7801302c6 0x181426680190c4a)) (q (w 0x6413d80128033 0x82417787848027 0x94433f866b113e 0x8ac3b988030472) (w 0x663f681890f5e 0x275a037c4a9150d 0xc3c27a408f80be 0x1c4a075c5190316)))) (q (q (q (w 0x7fc0abc477090a 0x29ec0018ab882bb 0x18744ea419f867e 0x281c01a81070b26) (w 0x254c133898501c6 0x223c3378137026a 0x1a6434d865d113e 0x16dc11282f10d2e)) (q (w 0xd616280df02b2 0xe92083c91514e5 0x6209ac0a50162 0x177c14a87ed0b5e) (w 0x19244eb40198b7e 0x17c24881ff932e 0xb1400c82a90f9a 0x177c3cf80950f0a))) (q (q (w 0x1f5412f88630b7e 0x14442ca8b3a8033 0x227c44d855704ce 0x4b407f81a30c92) (w 0xabc076876502b2 0x37c02f8315018e 0x64312886d058e 0x16dc00987af0faa)) (q (w 0x24bc24880e48033 0x1a443e680a9016a 0x22dc15585af1036 0xdc3f68295058a) (w 0x9ec39885df0f0a 0x21b430785bf012a 0x16dc12f881d0b9a 0x94a01bc5690026)))))) (q (q (q (q (q (w 0x2384328813500fe 0x8e4539868d0d22 0x37c12f87ed0b5e 0x9ec03fc2c70026) (w 0x644318037012b 0x1e7a00cc013106e 0xc1458f40e588c6 0x167c4e6832b02a2)) (q (w 0xc8c2ab8a1d0a22 0x2c414a8765023e 0x1fb40178b8d014a 0x1f5441b805f0f5e) (w 0x39400c880304f2 0x200c13b801310c6 0x6600980e50032 0x56445081a31651))) (q (q (w 0x31c15780ed0eca 0x1ebc163807f01be 0x462072c01300be 0x275c0e580b10446) (w 0x544325866d005e 0x166c3d787ed0312 0x200c02f85e3052a 0x176c2cc87d501ca)) (q (w 0x6431c886d0a7a 0x9dc009883710c6 0x21b43ea80e51006 0x14f42ed85990c72) (w 0x4c41b88630032 0x9e404a8802805f 0x218c31c886d005e 0x242a017c0190026)))) (q (q (q (w 0x3b42b08a8d08a6 0x105c02f89050fda 0xa5411588630f5e 0x21a43ea822505f6) (w 0x23844478494812b 0x16bc0c481cb0cda 0x200c13b87ed00be 0x218c3ea8225012a)) (q (w 0xa5445c852d10d2 0xda407d409585f6 0x39606f81590162 0x1d9422282ab0925) (w 0x4d607287ec8233 0x97c08c815184f6 0x200a08cc2fb082e 0x25408c821784f2))) (q (q (w 0x20dc00c802f0c4a 0x240431840198026 0x21b448d8266805f 0x242c2ca83f30612) (w 0xcac1d5844f12e2 0x1adc2aa8ab10a22 0x193c44f889b0c32 0x4b407f81a30c92)) (q (w 0xe7c432881d00be 0x25600980df0b6e 0x9ec08cc0130269 0x55c0ac80950faa) (w 0x25600984870eca 0x4d60ac818901b9 0x17c09a82770fd9 0x25440182790faa))))) (q (q (q (q (w 0x4c243876510c6 0x157c4e88996812b 0x200c06f80ff0c92 0x17c09a87ed04ee) (w 0x8660ac88630faa 0x1d944de82bd02a2 0x86410b8157090e 0x25431289bd057a)) (q (w 0x6424381570eca 0x28a00cc013106e 0x28e412b892b0b32 0x14dc3a880958a6e) (w 0x1d9210cc0190147 0x200c08b815182a2 0x1ebc10c827902ba 0x5210cc0190026))) (q (q (w 0xb0416d83f7084e 0x176c115854305ae 0x16fc3d784170bbe 0x56415e82d0802b) (w 0x1d944de80b1053e 0x200c00a848702ae 0x8943f6805f062a 0x3b200ac8690faa)) (q (w 0x14344f681570ac2 0x4b40d184eb0622 0x200c0ac805f01be 0x5406382770eca) (w 0x4c41b87af0faa 0x5610c86250032 0x8241478b0711b9 0x1ca096c5bf0f5e)))) (q (q (q (w 0x4dc3f2805b0c76 0x24bc19680b513ae 0xf2c10886510cbe 0x25fc248869101ce) (w 0x4b43c287cd02a6 0x177c0f081fb052a 0x1d9424380e101f2 0x16dc06f823901ca)) (q (w 0x9e413d88030fda 0x86431285bf002a 0x1ebc40e88370032 0x4c000821b0026) (w 0xdc2438764802b 0x9ec401807f0232 0x146443487d504f2 0x6600a80130a2a))) (q (q (w 0x1f5428d80a310d1 0x1ebc08b815c806f 0x18942758b3480e7 0x1ebc24380f900e6) (w 0x9e44018151006e 0x4c00c8863006e 0x4c0008383002a 0xb1409e86628027)) (q (w 0x4e21c8012802b 0x12a44e240198d72 0x14f40fb86c705ae 0x16fc3d385df0bb6) (w 0x2d4201bc79d047a 0x1e9c05740738966 0x28e009800100ff 0xd2057c23909a9))))))) (q (q (q (q (q (q (w 0x1d843e681fb0922 0x1fa447d82a91226 0xa5429682c5015e 0xca42ef85db0f02) (w 0x212c40a8073047a 0x42df825f0f4e 0x64051884f0026 0x20cc42487d10a32)) (q (w 0x9f201ac0010026 0x7fa051c25f049a 0x2722057c2c7094a 0x144444f889b0656) (w 0x228407f81a30c92 0xc4a072c0df0b6e 0x3b208cc7610562 0x15542ab823d055e))) (q (q (w 0x4643c0412d8f4e 0x4b407280af02b2 0x213c05187e900be 0xd44298603058e) (w 0x4c00087d11066 0x24c42940358032 0x17c09a84cd006e 0x6401a87ff0fa2)) (q (w 0x400988491066 0x1e0432889d6806f 0x214c0e58abf0ce6 0xdc4278603044a) (w 0x17c42485190312 0x20cc00c80350ffe 0xde00980010fa2 0xdc049c2770fd1)))) (q (q (q (w 0x400980350ffe 0x2c448a8364806b 0x1fc429821f053e 0x9e43ff823901be) (w 0x21242d7824d099a 0x39a01bc0010026 0x41445684910656 0x1e043b088d9035a)) (q (w 0x8f419a83290162 0x214c13c80730ffe 0x1e9c01b884f0c06 0x1fa201bc0010026) (w 0x4009803704f6 0x2dc201ac019006a 0x14dc04a823d07a2 0x4c0008019006a))) (q (q (w 0x237425486c6806f 0x15842ed89a90a86 0x13ac1888a1f047a 0x213c30188530b7e) (w 0x400987a7006e 0x1d8201bc019006a 0xcd459a80b10aa2 0x1ffc3d385e509d6)) (q (w 0xdc13d87e904f2 0x4c00080350032 0xc740c0810280ff 0x28e2bf88bf04a2) (w 0xcac52781cd12a1 0x24bc14a80a30846 0x1a34348816f11c2 0x180c1b2884f118a))))) (q (q (q (q (w 0x16dc06f807f10a6 0x9e43f487ff0472 0x13b400c803704f6 0x4c00085cd006a) (w 0xd601e86c68033 0x26a41f1855b0bcd 0xd402c844b0e86 0xaf43ff8a1101ca)) (q (w 0x27ec33580210aa6 0x16fc42787d10f4e 0x1834302885302c6 0x4c00088470032) (w 0xd40308204806b 0x18143068853109e 0x442380190f4e 0x19fc54f40358026))) (q (q (w 0x82c1af82c903ae 0x2a644d885770f02 0xaac49484650ab6 0x8e442787a7052a) (w 0x1ffc06f81c50ec2 0x214c13d87e904f2 0xd400c860d0c0a 0xde0098001108e)) (q (w 0x2941b082630251 0x5b414680150756 0x11940ea87811216 0x49c2ac89bd0462) (w 0xb6436383cf01de 0xbec2ef853f08f2 0x7143b080370cb2 0x213c3d388490b5e)))) (q (q (q (w 0x214c13d87e90b7e 0x9e43ff80df0c0a 0x211c01a80190c1a 0x8b200ac0130002) (w 0x124432488dd113e 0x37c058825d14ee 0x38422c403d8b6e 0xdc01e8761022e)) (q (w 0x5439f89b7052a 0x16fc13d87ff0fd2 0x1834429884f04f2 0x1e9c42380350c0a) (w 0x6200ac0010026 0x400a84cd03be 0x24f416b40138026 0x660ad88a8802b))) (q (q (w 0xd6195841b0181 0x13f201bc6ad0cd1 0xf61f38391071a 0x266202cc0df06c9) (w 0x19943348615014e 0x6e0c5801a80c3 0x1fc405c84331095 0x1fe403885904ee)) (q (w 0x13ac53182ad10f1 0xa442ca88308147 0x29e0c485190616 0x219405380a310dd) (w 0x10cc21a883b1096 0x148413c87d9086e 0x1fc2051c881100e 0x201c03f80a304ee)))))) (q (q (q (q (q (w 0x1814432407f90b2 0x15544e140a3886a 0x2164051807e8183 0x28e0d28ab480ff) (w 0x143428580490371 0x94c34185d281cf 0xa942d580bb08de 0x40e2da812281df)) (q (w 0x1944478892f1629 0x54c39a410587da 0x43f5411782be 0x16c41941198fd2) (w 0x7c448741238e86 0x4363412d89fe 0x12bc46e41359442 0x2b3402488da826f))) (q (q (w 0x200400087fe827b 0x55e304884e82a3 0x72a0adc605108d 0x176111805d120e) (w 0x17e40aec55302ad 0x55a0b6c2df096e 0x17d20abc59914c6 0x4c428815702ba)) (q (w 0xf94117857682af 0x17442787430aa6 0xb5c150860902a6 0x62428c87a7057a) (w 0x21440ab816d0f02 0x9e43e880930026 0x214202ec71d1092 0x17442980130c02)))) (q (q (q (w 0x24e11c810680bb 0x2222083c3ed0dc5 0x1644113415793f6 0x12e4570415d814e) (w 0x4c3e0416d897e 0x5fc0bd800c8317 0x57605c815c801b 0x1eba0bdc353089d)) (q (w 0x62a0bfc60d086a 0x5fe0bf87ab0c12 0xcfa0c5c15f0e6d 0x23d427841a591d6) (w 0x10d418687128373 0x5fc1be837306ee 0x2dc30e41d58ad2 0x83c1ff41d78156))) (q (q (w 0x2a420efc50f0a16 0x182436641f180be 0xddc0ea8a210026 0x7560bf837306fa) (w 0xfb431889a7044d 0x171c035850a83f7 0x2a1c2a985990b8a 0x29ac05d88f880d7)) (q (w 0x185205dc8d511c2 0x29cc05e42098152 0x86612f809d01c6 0x86e130800903a9) (w 0x8763b78b21028d 0x5ee1f6817b1131 0x63e0548189031d 0x222210fc0131111))))) (q (q (q (q (w 0x56406e42298c16 0xbe11c802e81bb 0x8b60cd81f314a1 0x87c117c60b10d9) (w 0x87e21988610872 0x188211ec53909f9 0xa6c0514045808a 0x9761d1882084af)) (q (w 0x98e09582b70261 0x102414a85910371 0x16c446a888f1546 0x9fe1de83c28373) (w 0xa1e2c785950da9 0xa3e27589ef1385 0x107a148c6031109 0x37c44d85290e1e))) (q (q (w 0xaae30487f28553 0x1fda156c0130fd5 0x10cc15642af8c02 0x2b7457042ad8fea) (w 0xace46e89bd0972 0xc1415ac05f1059 0x1f1c3f487e70a0a 0x46421b87e104f2)) (q (w 0xb060dd827c856f 0x1f1c0c9c4eb0325 0x97c08e85070582 0x1fd41568659056e) (w 0x230415681190566 0x242a159c7f50bca 0x11e457084bf0aca 0xacc3ab80e11252)))) (q (q (q (w 0x17943cb88c10cb2 0x1fd415681190b7e 0x11e41888ae081c3 0x2992159c79701f2) (w 0x26a424682b7889a 0x84c0f1828b0566 0x15140b688dd1216 0x13342df87970a86)) (q (w 0xace3fa82ad0232 0xa0c160c21303c5 0x5b2164c8dd1216 0x3840f782c915ba) (w 0x1e5c15988c10cb2 0x1fd415681190bca 0x38421a87ec81c3 0x3863fa82ad0232))) (q (q (w 0x1fd415684350231 0x1f342168a428567 0x76c0f089910426 0xb263fa82ad0232) (w 0xb4615981d10fd9 0x11e40b68a1315c1 0x5c43bb42d98912 0xb4416c8963135e)) (q (w 0x1f8416489a908b6 0x1fbc2d685bf0f2e 0x58c07087e9057a 0x1fb43fa82ad0232) (w 0x1d5a0b8c2790566 0xb643f38979056a 0x1e5c4d482d1086e 0xab408c87e90b7e)))))))) (q (q (q (q (q (q (q (w 0xacc3f680e10fea 0x742070c1710f8e 0x298424488c10a7a 0xb743e6816d05f6) (w 0x1fb407081e11322 0xab408c85e50566 0x19ac0e840e18fea 0x46407081370fda)) (q (w 0x2e02070c7f5055a 0x384412411987be 0xf441ed8ae081c3 0x5b621a87ea826f) (w 0x1fd407087ed0026 0xb020b8c60901c3 0xa0c2bc857703ee 0x7de4dd8a4a83a3))) (q (q (w 0x642156c0a104d5 0x165445380db034e 0x1240d241918b0e 0x10f427589c30a1a) (w 0x18c44d388ba8093 0xad629c8a508567 0x4f6566813d067d 0x242a160c60101c1)) (q (w 0xb462ac82c9897e 0x1fb20d8c4eb0361 0xa3416942d98c16 0xb6e10983fe851b) (w 0x8e01183970649 0xb4a104c0b50411 0xc5a0f5c28303d6 0x266c3de4017802e)))) (q (q (q (w 0x1f04141c17902fe 0x7560ea86fa85a7 0x24d20bfc17f0f79 0xf7404842dd87f2) (w 0x44c25581408123 0x172c1bc83fe8227 0x210430088428283 0xb8e24285e085c3)) (q (w 0x7263e981c910b9 0xbae3e880010fa5 0x17741c986a515a5 0x150c2df85f11686) (w 0xa5c35282e285df 0xbbc289833d0602 0x1f0c13a82d70326 0x16fc0db827709d6))) (q (q (w 0x150c52742978a86 0x1a940f7892085c7 0x9dc27582e305f6 0x2c440078297048e) (w 0x17bc13a4297836e 0x295c0ea42e38b4a 0x21741f688e685df 0xbce42788850ed6)) (q (w 0x1f4c41a87cb0e89 0x23cc34283ed0d6e 0x216c2d8896304aa 0xaac3fa42f385e6) (w 0x22ac182818105e6 0x13fc09681e90112 0x151c26e84d909fa 0x9b44ad81e30bee))))) (q (q (q (q (w 0xb8c11b859d048e 0x287c18080cb0056 0x9dc275843904f2 0x5fc14b800f036e) (w 0x11c01f8339067a 0xfe0ea82ef0086 0x9e418f822d0959 0xcf413b803f087e)) (q (w 0xfe0ea82ef0672 0x2261cd839714a1 0x32e2a781e10b95 0xde19880371619) (w 0x14dc52887ad1335 0x8b60b58a80825b 0x9b61338b0d04d1 0x51214bc7710811))) (q (q (w 0x6840bf41118222 0x42e085817e8343 0x11f2155c4b71601 0x16dc07442e38b6e) (w 0xbbe2d683d881d3 0xda0e8c1eb03a1 0x59402640378076 0x2661118098809b)) (q (w 0xd20f5c5b1052d 0x2e40dc40358832 0x14841a588068373 0x2e43fa42978a46) (w 0x98c0f7813085e7 0x171403742ff8ff2 0x11d425582f480df 0x744146812e85eb)))) (q (q (q (w 0xc261e883b68607 0xcfc007804311f9 0xf6c1e886c2861f 0x3fc06d8b128627) (w 0x2c4c55643158202 0xc5402b80510c3e 0x8e42d5825280a3 0x140058062862b)) (q (w 0x16ac15288bc80c7 0x11bc4998106854b 0x8041664107823a 0x29cc13484210746) (w 0x8e444f889b089e 0x1082166c0df0b6e 0x37c2db844f04ba 0x1b040a980ce84bb))) (q (q (w 0x2dc07e40cf8dda 0x12dc543431980aa 0xc7e2cc8a62863b 0x70a18ec843063a) (w 0x1b144ab828d014a 0x17d4072893d0e36 0x124426d84b30aee 0xc7c0378a870aa6)) (q (w 0xc743bf881702a6 0x210c3e787a30ffa 0x1a403880808387 0x1d044ab818713c2) (w 0x93c35a86330cfa 0x19041b7822d1596 0x128c3fd88e10c7a 0x116c235845f0922)))))) (q (q (q (q (q (w 0x1b8c108864b0c9e 0x2e4150815301f6 0x1dfc06c82770fce 0xfb43e788111076) (w 0x47400088410b52 0x171454786c480e3 0x59c54e82df1196 0x210c0e18071096e)) (q (w 0x3640a6810680e3 0x41e00088410b52 0x25a43fe80df028d 0x1b6c32981070efe) (w 0x1c43af8933129e 0x442083ed1086 0x41e1ed829080e3 0x40c42f84b10f19))) (q (q (w 0x10e4428414780b2 0x16d406f888b029b 0x51c348892f0922 0xfb411341478fea) (w 0x165c14e8174830f 0x160c44c82bf0586 0x1454348868714e6 0x12dc21e8841020a)) (q (w 0x16c403288270f1a 0x20ac43e83ed05e6 0x37c13d87f50472 0x203421a885f0b6e) (w 0x180c44487dd04f2 0x12dc0354175829a 0x41434880591112 0x209c3c6843d1082)))) (q (q (q (w 0x22140a682f30b62 0x217c06f85b702ea 0x9e43fa880d086a 0x20ac43e87dd04f6) (w 0x17c0ff40598f82 0x12dc3c68175858a 0xa420e1c49100b2 0x120409c82a700ee)) (q (w 0x1d2c3b683dd00da 0x52c0af815915be 0x3fc25584b5014a 0x5d4324878d0c62) (w 0x51c06f805f132e 0x12440e18889058e 0x21d209cc0590f82 0x1db452880b303f6))) (q (q (w 0x12041c9839910a2 0x110a0a3c05908f6 0x272c2d689611672 0xd04415887d10ea) (w 0x68c31141c387da 0x70c5668951110a 0x222c227832b065a 0x17c06f85b707da)) (q (w 0x192444d864b11aa 0x5360a6864f0c32 0xcac075895110e9 0x16541b7844f0c3e) (w 0x254c24e84a10b26 0x226c4cb80e304ce 0x68c0d3888f113e 0x3fc450864b0c92))))) (q (q (q (q (w 0x37c2db882b10fa 0xb1c083889300be 0x51c02c83810272 0x13941ee874a81c7) (w 0x3fa075c14b02be 0x38c44480eb029a 0x133406f805f028e 0x38e1c0813900b2)) (q (w 0xc944ca80030995 0xb92083c911060a 0x1144a88075036a 0x57c195874b0c42) (w 0x24bc07f844f0296 0x13ac06f825f0ca2 0x2ca40a58a88808b 0x180c329888501fe))) (q (q (w 0xeb4227833f0dca 0x68c4a8850d0656 0x13ac0228691033a 0xb1c2f2825f082e) (w 0x116057878d01be 0x614336888f05dd 0x164c11f80a31562 0x1d628c8267033a)) (q (w 0x15ec44583850385 0x235435b892f12c2 0x1d4346868f0d22 0x265405b80ab065a) (w 0x21d44e5851903f6 0x37c02f83ed008a 0x21f4163843910a2 0x1640dd84cd1056)))) (q (q (q (w 0x11609c83410b6e 0x222c196861b0385 0x37c02f89950af6 0x146427683ed0b6e) (w 0x1adc34688d50616 0x1334348892f0d1e 0x158436c40af80b2 0x17dc2fc81e5028f)) (q (w 0xcbc30e82bd0e46 0x265405b80ab00ea 0x2bc06f805f03f6 0x20ac43e85190616) (w 0x4e42db80590f82 0x2be1f680451112 0x2214071851b020d 0x17c18884eb027a))) (q (q (w 0x97c20b80590376 0x100402288890682 0x116057887507da 0x2be053859311e5) (w 0x217a071c43b1081 0x10f44208045086a 0x382022c43910a2 0x114083c80d04ee)) (q (w 0x2b7c24080ea8273 0x1e3425b8a9d0b8a 0x3ae022880d02a6 0x192c0c088d51345) (w 0x1db20a6c1011416 0x8940a6815901d6 0x298c18888850a36 0x3ae275805900be))))))) (q (q (q (q (q (q (w 0x44c467809115bd 0x6dc02180470a1a 0x20340ef8a9b14f6 0x16c407584eb008a) (w 0x217c1f681390172 0x210421c8851086a 0x2b7c29c83d68123 0x6ec04883e505ea)) (q (w 0x4e4275824d00b2 0x1434139804c8123 0xf4c25a8555127a 0x244400f8324809b) (w 0xdc41e98079009a 0x1d2c3b6878d0122 0x1f040af815902a6 0x13ac21c8045101a))) (q (q (w 0x115c08d401f8296 0x284135816714ca 0xa54012812f05fe 0x93c0cd82370eda) (w 0x1fe40f9825501ba 0x116c2568a510302 0x235420488bb060a 0x7c080864b11c2)) (q (w 0x210402f81bb09d6 0x10d442f83ed00b2 0x4e42d880b9049a 0x2ba00fc43910a2) (w 0x7c43a89cb0312 0x21441f681390172 0x16421a843910be 0x164c313401f9082)))) (q (q (q (w 0x6240ae80a70db6 0xcfc0ef40458172 0x7e21e801e809b 0x21aa02cc5530c8d) (w 0xb5a048c01f0c8e 0x21aa053c55303ea 0x2be444801f0c0a 0x18841b880031679)) (q (w 0x159a075c4eb03be 0x194c31580fd037e 0x2e444583590dca 0x8e42db83ed01be) (w 0x124424b81568227 0x251a08dc01f10d6 0x154c27583c108a6 0xf8c4448a6313f6))) (q (q (w 0x14243a5843f0c0a 0x37c44586e50ca6 0x100420b87c10236 0x16dc3ee801f10d6) (w 0x41e083811b8122 0x2384566836d10e9 0x16cc195864b1112 0x1eec0e980fb0b12)) (q (w 0x5362a981f68273 0x1e34057815785be 0xbcc0b1813901b2 0x46c406801f10d6) (w 0x2be3ee8107049a 0x125c3c681571111 0x7c43580af0932 0x246048811b101a))))) (q (q (q (q (w 0x37c4548b370e35 0x2e42d883ed0b6e 0x20ac43e86eb02c6 0x2be048801f10d6) (w 0x244057827b01c1 0x2be10382328123 0xbe2083c01f10d5 0x6441d0811b8e72)) (q (w 0x89c2bd89710b22 0x11b446a888f0d6e 0x404414864b0c9e 0x17c185851902b2) (w 0x1d14195804a8273 0x26e43c181a3019a 0x240c133818b12e2 0x194c35b86fd12fe))) (q (q (w 0x1b5c06180bf0d26 0x60411389fd0db6 0x13c427c85930b22 0x2d6c18585ad0a32) (w 0x1d8c15885e30a5a 0x1143f588590272 0x1912025c2c70b6a 0x89c1d0838507de)) (q (w 0x23c42bd8971080a 0x2184025870512b2 0x1d8c24182b111ae 0x217c13b88010272) (w 0x133418588591032 0x100421f80450fd6 0x11ac364404b8682 0x10143c883a1017f)))) (q (q (q (w 0x23c40c5857b12e2 0x1c1c382865312b2 0x16442e840c38616 0x16b428c8405044e) (w 0x133430480c30616 0x2fa0abc81910b2 0xbb420540bf88be 0x5761858701070e)) (q (w 0x18d430a80670035 0x2fc0ae83cd0d96 0x9dc40080d10037 0x25c40ac80390742) (w 0x3f40c58ab10af6 0x194c33a86b70202 0xc2c28c86db0dae 0x30c02287eb00be))) (q (q (w 0x10fc266804b0c12 0x206442c84010682 0x10041a0843f02ae 0x28c49f404b8096) (w 0xf3436e406793c2 0xdac1b3845f0147 0x54c03a81090b0e 0xc2c28c85ad01ea)) (q (w 0x2c4c36780b300be 0x2dc05587270caa 0x28a03ac223044a 0xdac1b3845f07de) (w 0x1d407f80d7012e 0xc2c2d682250446 0x1b3c05986530d26 0x2ac39386551626)))))) (q (q (q (q (q (w 0x19d45588723016e 0x1d60eb851900be 0x1e0c42683e513ed 0x54c42e88610e8a) (w 0xbc4304860102be 0x16f411f828100ea 0x21643d5872300ce 0x1143f5808710aa)) (q (w 0x19d4558869f09da 0x2dc055851900be 0x20640eb80b30ec6 0x1d602287eb0dee) (w 0x1d414c80670ded 0x1fac42c881903ae 0x17c33a8ab1008a 0x19e05b80ab0a32))) (q (q (w 0x69c0ce82e9127d 0x9dc40080db114e 0x1143f5851900ce 0x12c33a86530d26) (w 0x1d61f7827e80cf 0x29405981610ec5 0x6ec033885f0096 0x1143f5808710aa)) (q (w 0x58442a406789da 0x2cc3f58763010e 0x13b40dd80a50172 0x46a04bc85f0096) (w 0x28e28c85910e02 0x28c393822112c1 0x15ec4b883a10072 0x19c35d86db0e0e)))) (q (q (q (w 0x216440c80ab016e 0x288a01cc0970616 0x16444b040a39626 0x188207ac70108d6) (w 0x1fac0dd84e704ee 0x28c016832b008a 0x25c440c857b0742 0xc2c02580670d76)) (q (w 0x57c1118332805b 0xb4278852f079a 0xec07a86430d96 0x25c43c883a10146) (w 0x1aec36d87070af6 0x12c01c8067010e 0x17c02287eb012e 0x16b427688591032))) (q (q (w 0x1492016c30b0a32 0x17d201cc1f90736 0x1bc2cc8137002a 0x563cb8a630aa6) (w 0x108c1958a0d055d 0xc0a025c0e10dbe 0x15c449e839b014a 0x23b44b185f50aee)) (q (w 0x166426d84d915c2 0xf24035806f0fd2 0x1fdc21c8a630aa6 0x235430586010fda) (w 0x17343cb81a30096 0x169c3f085b701be 0x2722025c0e10fde 0x19e2db889f1136))))) (q (q (q (q (w 0x1ddc3f3804b1309 0x298c25b843d09d6 0x5c43f9879700d6 0x1f8421c87e907da) (w 0x1b9434982c10fee 0x10e43f483ed089e 0x136c4e0404b8fc2 0xcac0358553141a)) (q (w 0x12c0b887f30f2e 0x12e13c82c10fee 0x1fcc0708015055d 0x184c4eb401582e2) (w 0x5413e409781b2 0x38416c816d0096 0x12e188813c802b 0x27e050809f0b49))) (q (q (w 0x28e0f186d91259 0x8e414f88cd04a5 0x11cc23f8a2081c3 0x12a42598a2081eb) (w 0xb601688448213 0x17da08dc4eb1489 0x24442841378b8a 0x10ec427413d90be)) (q (w 0x57600987dc82af 0xa3a0b0c4331069 0x10dc42e416d8aa6 0x50c1d9813e82e3) (w 0x544b18a40827f 0x6160058a9a8287 0x62e21980131001 0x24aa0c8c24b05b9)))) (q (q (q (w 0x4b451c41c3825a 0x3240e9c19316aa 0x7960c5879b04fa 0x3240fac12d0129) (w 0x7960c581e504f6 0x7e621d843702a1 0x200c21c843502a1 0x29b20f2c1f903ca)) (q (w 0x79440684eb14c6 0xa60148b5283ff 0xc9427f8199121d 0xcfc1b889110a9a) (w 0x143428581db036a 0x2d820ccc4eb01ce 0x6d60f2880d03fe 0x2adc3b58ad501f1))) (q (q (w 0x40432588e111aa 0x20fc427805f0172 0x10cc0b183110056 0x21743ed88f7086e) (w 0xb4c3068279002a 0x3e613b80130c16 0x9dc07c80c50eb5 0x298c44440f984f2)) (q (w 0x182c30280f90c8e 0x243a07cc1b509d6 0x10a42fb41e58a9a 0xac05186d905ae) (w 0x9e40e141ff89d6 0x255c4c741c384ee 0xc026422d9342 0x24440f9819b06e2))))))))) (q (q (q (q (q (q (q (q (w 0x1362758a51095a 0x10d4119c5fd10d9 0x2341738746846f 0x20dc01e80b90a36) (w 0x10d43ea8869108e 0x78c5b4848b042a 0x242e083f9125a 0x540bf84eb0a86)) (q (w 0x7421b84330ff2 0x9dc52881f30336 0xf619d832b095a 0x6bc2d1842f04e9) (w 0x179401580a305ae 0x5fc275803d046e 0xf652884ad03e6 0x1d1c05c851b0131))) (q (q (w 0x1f544348847106e 0xeec1da808d086a 0x6cc11a81ff03be 0x10dc01e850f0a16) (w 0x7cc0cd8433003a 0x294425681810ff2 0x5fc13b801509d6 0xf61908008803b)) (q (w 0x194c27482ed0201 0x17c05c86bb0d66 0xa8403a40998faa 0x23542748409080a) (w 0x23944a081590cda 0xd34195850f0346 0x17c28d809906a2 0x20dc11285b10172)))) (q (q (q (w 0x20743ea8869108e 0x13ac21a84370866 0x105c03f801d060a 0x6d407c8277002a) (w 0x2384150824e803b 0x540a181010c96 0x172c13785a480eb 0x79400281dd0602)) (q (w 0x1341b88379064a 0x9dc21c843d1536 0x13ac28681b70a16 0x2a6a03fc28f0bfa) (w 0x9bc5324099875a 0x77400281410602 0xdc41bc81e5167a 0x13ac28781df0366))) (q (q (w 0x28e21e843904ee 0x76c487839503c9 0x10f402680a30a9e 0x1fc119827709d6) (w 0x2cf41ba803e809b 0xc4404c800b0006 0x10f421c84eb143e 0x1fe2548136807f)) (q (w 0x7aa04cc0091679 0x213c57882a107da 0xc140c08609002a 0x1b642a384fd09fe) (w 0x28e21c817f0bee 0x60408b822d00e9 0x22c095839509fe 0x14031809b0c22))))) (q (q (q (q (w 0x169403e80a10602 0x13642f684dd096e 0x26404480a309b6 0x295c137827100fe) (w 0x10e421e803f0a1e 0xc4450f802b1286 0x41c00e84eb009a 0xae0da827701f2)) (q (w 0x1acc0e48b4d0699 0x146c02f8aa30cda 0x217201fc85d0fa6 0x74015804d8c12) (w 0x1e52015c0f9020e 0x4bc09885c10b86 0xc9424187b1000a 0xa7c3d48763004e))) (q (q (w 0xc14011803f052a 0x93a01fc835108a 0x1d8c470848315b2 0x282c06e866d0296) (w 0x6043fc80250396 0x146c01f84ad0a02 0x211441a80b900be 0x21541128439087a)) (q (w 0xac009885d0fa6 0x9dc00a84eb003a 0x70a00ec1b501f2 0x14dc04a820501ee) (w 0x11c2015c27709d6 0x41c2758a630872 0x2e4429403f8056 0x194404782e080c7)))) (q (q (q (w 0x180403140758d0e 0x28ea031c2a1049e 0x2182031c06300ea 0x1e3a031c0630c02) (w 0x18e00a80630c02 0x44400483af0181 0x172422a407588ea 0x1d415c848f00fb)) (q (w 0x9dc27584e109b2 0x1fe0b3826280eb 0x545ac828701dd 0x20cc02f80dc8113) (w 0x16e404487610fa2 0x1d403f82b908aa 0x10f421a806305aa 0x1fe401281e308e2))) (q (q (w 0x14b429d81790302 0x294425683c7047a 0x28745318277002a 0xfc015810709d6) (w 0x13fc01483d6804b 0x138c2b680488053 0x1f2031c43509be 0xec4287800904e2)) (q (w 0x139402481a50572 0xc13b84eb04c6 0x1d630088528013 0x192c08089a105c1) (w 0x5ac03a80b909d2 0x52c00a82950572 0x1554300828e80eb 0x254201ec5c9007a)))))) (q (q (q (q (q (w 0xc0413883791536 0x1d401e8a650526 0xc140158a630012 0x1412380270046) (w 0x18c29c83250006 0xa429d81e3055a 0x10f40068a1d04ee 0xada004c4eb086a)) (q (w 0xa24094403d8b92 0xf4180848f125a 0x14156800909c2 0x78c0138325048e) (w 0x34014853b0a72 0x9dc21e84350046 0x11c401584eb143a 0x13ac531803f004a))) (q (q (w 0x6d400e802b020e 0x260da827901f2 0x22b200ec05d1065 0x3244014023835a) (w 0x1454032402584f2 0x10d408687ff1002 0x201c01284cd0872 0x9e44058009100a)) (q (w 0x10e43038802804b 0x62c40640279016 0x4c4064027804e 0x200c21a88008053) (w 0x1ff40228015010e 0x2401288050f92 0x200421b80270ffe 0x430480908057)))) (q (q (q (w 0x202c01387ff0056 0xae13b8014804f 0xf63b080010ec5 0x211401fc0451069) (w 0x10d402ec2eb10ae 0x2413b80150026 0x7c21e8027004a 0x20fa031c4390c12)) (q (w 0x1f6c4398015008a 0x1d62d9841c80cb 0x10e4427843d00c9 0x564414406584ee) (w 0x19203ec46f0166 0x9c012800900c6 0x1960b8883e80c7 0x213c31680450026))) (q (q (w 0x7da03fc01510e6 0x4c32340898a56 0x1fc219885d011f 0x2443487db04ee) (w 0x1fe0318027004a 0x10dc41b40958c1a 0x26e21988468133 0x28642a8099008a)) (q (w 0x54304886b0026 0x25443187d504ee 0x94013806300fe 0x54c0be40258012) (w 0x17c19583b901b2 0x283449e87850a32 0x9c416b82df106e 0x154c2cc85f5014e))))) (q (q (q (q (w 0x41c300886d14c6 0x9405087af0026 0x9e00488631006 0xac01382170fa9) (w 0x7442240279006 0xae01f8856803b 0x1f7c43b80451085 0x298c2a989ba807f)) (q (w 0x1d6402d807c80c7 0x1fe0b481670e7a 0x25600a801300b9 0x1dd43008969007d) (w 0x1f3c557864b0cc6 0xa8405c87d30fae 0xc4c2a082d68143 0x1142cc85f50d86))) (q (q (w 0x298c2a9806f0792 0x54004803f00e2 0xac300802504ee 0x7404a801f0142) (w 0x9dc00a84390012 0x10f413c8025004e 0x760138435004e 0x1e8a015c601003d)) (q (w 0x1ecc3d38045087a 0x5413c801d0f26 0x9c21c800904ee 0x1be21e8026803b) (w 0x10e421a81510055 0x54c15082108057 0x5443bc8085003e 0x10d424884b71002)))) (q (q (q (w 0x1e6c015880f00d6 0x5402287c915ce 0x9c01284390ffe 0x24402806f0ffa) (w 0xcb400d402b803a 0x2ac44b8857b01a6 0x2aec0a7810101fa 0x1b5c32986750d6e)) (q (w 0x14640c380c30db6 0x174a00dc05f00fa 0x1c04298858b05da 0x2c4c05f86cf079a) (w 0x25c42bd8053065a 0x23c435b87030e52 0x57c28c85ad0dae 0x1dc153813080d7))) (q (q (w 0x139425a8b0b00da 0xbd4035896108b6 0x15a40af873d07ca 0xfb4403879b013a) (w 0x124403a406d814a 0xf9435784e5101e 0x88c1df808280e3 0x2ac403480710e7a)) (q (w 0x1ac433a863f1136 0x88419689710d76 0x201c04e845b08d6 0x17c03e83ed0a32) (w 0x202038c63700fe 0x24fc03481ab0406 0x1a602f8223078a 0xe044a386011711))))))) (q (q (q (q (q (q (w 0x25c41968069079a 0x18fc35b82f51562 0x1b6c36b83b90cea 0x18dc03889610e2a) (w 0x2c4c39386690d9e 0x1fc036840d03ae 0xfb428c89d70ef2 0x2ac02f807d0eb2)) (q (w 0x201c402801b016e 0x2c6a034c569013a 0x1adc4b0897100a6 0x1a4325864f11aa) (w 0x7c00d80ab016e 0x20040a8851907da 0xac13d84350f92 0x15a403787fd12f6))) (q (q (w 0x244028807013a 0x9421c801d0ffe 0x21c00a401b804e 0x6a00ec805008a) (w 0x9e014801f8c16 0x6c06a84b913f5 0xa601280271002 0x2c2c015c1cf1161)) (q (w 0x154c25f842d0a22 0x1ffc00e87c913f6 0x1ff401388010866 0x6c00f880d03f2) (w 0x760148009004a 0x352013c02b0a21 0x9e400ec01b003a 0x1f7402288508053)))) (q (q (q (w 0x181401f402b90ea 0x1143c980538042 0x1a43d9805280d3 0x9dc00a80290036) (w 0x1a60048025003a 0x1b623c84890d8d 0x1a43d3802107f9 0xa4219801b0056)) (q (w 0x9400e8277002a 0x14c420402b8012 0x10cc01587a31066 0x9dc00a801b0012) (w 0x2600e80250052 0xae42080131069 0x4c010c0210cf1 0x14e00e80250036))) (q (q (w 0x1e32034c6050035 0x22416f832b1232 0x1a44448553029a 0x14c3ee885f00be) (w 0x6c004800d0056 0x2600e80250052 0x4f400987ab0041 0x6c004843b086e)) (q (w 0x2600f801d004a 0x6e000860b0121 0x21b200ec27b0029 0x24e200fc43d0036) (w 0x37c010c0b9020a 0x16dc440825f013a 0x5400080910b52 0x2400f884304f6))))) (q (q (q (q (w 0x904390402590c2 0xc6422783a3006a 0x194c44d82a91576 0x2cc420486db0da2) (w 0xfb42db825f013a 0x37c00080910b52 0x418380908053 0x2e24147405390c2)) (q (w 0x1a61828813056a 0xa9c15a82ad1149 0x29142ab8b8903c6 0x116c43b804909d6) (w 0xbd4034840312e2 0x1d343c7814b07ca 0x43c04b80ff014a 0x210c21f805f0c62))) (q (q (w 0x2442d484010f8a 0x1adc36f88d50002 0x1b94329821d0dc2 0x37c1f685b70846) (w 0x2401287df10c2 0x10f4117405380a6 0x2184000809100a6 0x7e00f886080a7)) (q (w 0x1be235845f105d 0x100c43b806901d5 0x1004004825f12c2 0x404885a907da) (w 0x1c6421802510c2 0x2e243a680790611 0x194c465810f0dde 0x1c43c786db02ce)))) (q (q (q (w 0xcac06f8441093e 0xc1c2488401087e 0x7c42182b31642 0x2401287df00a6) (w 0x218400080910b52 0xbdc51889d680eb 0x2c4c3788075094e 0x97c04e82b30156)) (q (w 0x2442d483ed1102 0x1f7c02f80090002 0x210c197832d004a 0x7c21f84cd10c2) (w 0xbda03ac40100a6 0x235444f84091276 0xb1432586491626 0x117c03780cf06de))) (q (q (w 0x97c04e807508d6 0x16a41f685b71102 0x943ef80010122 0x210c197832d0012) (w 0x7c21f84cd10c2 0xbda037c40100a6 0x88420180710882 0xc6431880ab0e4e)) (q (w 0x1b9436f865311aa 0xcb4197806f1116 0x14c195801f1086 0x220412f809d01be) (w 0x2442d483ed0b6e 0x943ef88610002 0x117c166401f8012 0xacc324818308d6)))))) (q (q (q (q (q (w 0x97c04e81f1005e 0x404885a907da 0x21b456d80b901be 0x5443088810036) (w 0x2401287df003e 0x6c21a822e8037 0x960028190803f 0x243c2a182cb0dde)) (q (w 0x13ac0ed81e10ac6 0x18841b882ce805f 0x14e275854f07fe 0x97c147802f03ea) (w 0xfc00d84010012 0x9340dd801f1112 0xbe21a801a803f 0x204a01fc5690c4a))) (q (q (w 0x1bba037c30514a2 0x1d343c784bb07aa 0x20a4411805b01ae 0x1d60d68b2880e3) (w 0x1c422d811f16b6 0xa5414f876f11c6 0x1bba038c0b90f8a 0x4643c7839f0976)) (q (w 0x35c22e876f0462 0x14452f8a7d0e9a 0x192c478814f14ee 0x1c444c8aaf0d0e) (w 0x22240e988771026 0x27405c860b02c6 0x100444087c504be 0x1f7c01f88870036)))) (q (q (q (w 0x7e0048843003e 0x6c00f843510d9 0xa9c0b78228803f 0x10043e286250aae) (w 0x6c20b8087051e 0xbc436801f002a 0x1f7c00f801c807f 0x24240f1403f807e)) (q (w 0x964312855700d2 0xc1403784ad03e6 0x9ec3ef805f105a 0x6c3e284eb051e) (w 0x1dbc421801f002a 0xfe017886d007e 0xfc043827b0fbd 0x7c00a802f10da))) (q (q (w 0x6c21b801b082e 0x6c10f88528037 0x7e019825c8037 0x191c00a8aa90299) (w 0xbe004801304f6 0x135a019c649113e 0xd141b784f10716 0xfcc19683470686)) (q (w 0x108420f80e50c3e 0x24bc37c840f0b5e 0x139c24882bd111e 0x1a34348884110ea) (w 0x298c2a989fb029a 0x191c017843b0096 0x2d4305887d027a 0x105c12f809d0152))))) (q (q (q (q (w 0x6c00480df0b6e 0x29da017c01302c6 0x2406f802f0066 0x6a017c01d0036) (w 0x27c0a440338c0a 0x146300801a807f 0x177c21680231251 0x2372011c5bf1686)) (q (w 0x1a625c82dd0516 0x1be2e1824914c9 0x95a038c3ff01cd 0x1de12f809d0546) (w 0x158c029407984a2 0x14e004825f0622 0x114a03ec1ed03d1 0x1fe4a3893d0f6a))) (q (q (w 0x1f4a040c0df0379 0x3c10d4083810e 0x2160418854801f 0x4e2044c60310d1) (w 0x21c3eb40918166 0x130c3c2409590c6 0x1b6c0358a26812f 0xcbc393822112c2)) (q (w 0x2dc0558995065a 0x1ae43981fb0616 0x3a016c02d10ad 0x1cb459e400f8022) (w 0x1f5a008c4eb0332 0x28613287db0a2a 0xcda051c0d713a5 0x32c07540a789d6)))) (q (q (q (w 0x65c12c8a65028e 0x441ba8301014e 0x9ec4f8800b001a 0x46004825f09d6) (w 0x150c23f825b0bc5 0x170409a40ab9246 0x2de07685df0ac6 0x2dc23985d50229)) (q (w 0x12b4528825904b6 0x444f680ab064a 0x97c4f8800b0006 0x9ec00684eb0012) (w 0x167c4f388a0801b 0x46288850b0346 0xaf416380630035 0x5d43c040ab8012))) (q (q (w 0x1f445438491096e 0x6c531827b0b32 0x41c42d8601109e 0x10d441988450026) (w 0x540048847087a 0x2bc01c808a816f 0x10c4fb8571127a 0x29ec19f84db09ba)) (q (w 0xe61d58553087e 0xe421e835700fd 0x1a4c0ce81a30a22 0x2a1c248888b0dca) (w 0x298c2a980630b32 0x180400d810b02da 0x16dc20b85cd0156 0x5413d800901be)))))))) (q (q (q (q (q (w 0x54c4504039816e 0x1e1402f81a301ae 0x130c3ea8837141a 0x2421a8437085a) (w 0x22e016883480ff 0x1fc42a87d3087a 0x298c2cc807f950e 0x2ac300801b02da)) (q (w 0xe600a827b0072 0x6c0b685bf00fd 0x7d4045407f8156 0x22e42a87d3087a) (w 0x13043a3815f0021 0x68c2a4878507aa 0x1c4c47f85551106 0x2443b282450f42))) (q (q (w 0x20dc0fa805f10c6 0x10d421b88650faa 0x4c055807f0116 0x2413d8039020e) (w 0xb22008c0b7002a 0x1a41a440398abe 0x1d94048886309d6 0x244c17d87130f42)) (q (w 0x5412f890b0ac2 0x2194004817f016e 0x41c01c8437106e 0x10d431288690c12) (w 0x484051407f8022 0x1e1417d82c502a6 0x1fc25c84c30e26 0x20dc004822500be)))) (q (q (q (w 0x18240838039086e 0x4421a862510d2 0x5413d88550faa 0x36006828e80ff) (w 0x1f4c42e802d0c06 0x1fc21e8435106a 0x1fe00a827b0022 0x97c04e80a100d5)) (q (w 0x17c43c83ed01be 0x1f6a035c609107e 0x34035408b8c12 0x180420b8009087a) (w 0x1fc00081070116 0x4400a827b016e 0x1fc00081070576 0xf02006c0b70022))) (q (q (w 0x1e143a382ab07be 0x394543815302be 0x298c2a980ab0b32 0x182402f801b10d2) (w 0x9ec08387d50c02 0x20dc3d780150026 0x10e421988550876 0x191a006c009001a)) (q (w 0x105c21f8011818e 0x541a0800d099a 0x1ac0a6803280d7 0x1814006406b801a) (w 0x22e2f288f680ff 0xbec35f4091801a 0x1f7401c82b10f42 0x3400a87d30c16))))) (w 0x143 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(3,76473450412173452610125981),(4,54),(6,786484),(7,131956026753228),(8,1080981020705267809),(9,2072663),(10,1474612),(11,11953868503918762827785),(12,10330613578273650876436),(13,2080894),(14,1384500),(15,56826646978078644877256099149243670537),(16,170160791926429042850007756575958551142422),(17,77078356043844033784856733),(18,626465972267852926118792691845),(19,1085498365838934185),(20,37552841063956165616520950116811874324),(21,117661166960712),(22,8412679184485817327657),(23,92917189058647),(25,2080865),(26,93700089376344875878244402),(27,2878016373708751700007),(28,140204712845519),(30,1139528367697264668),(31,340319922115044221764348138932622530363534),(34,454910296507981865),(36,8781681627110238240928),(37,1148550411500306632),(38,131955757654102),(40,2080893),(41,5132043913184496885427392197591208),(44,140204645933153),(46,626466576546281789593043517493),(48,730469250679269276163846062086),(49,17114734782),(50,131948912230472),(51,15237402456538739040278),(52,9408979012557108601019),(53,855770246702243892),(54,9335047913376740253780),(55,1139536613900509331),(56,76775645000611110877249704),(57,140204712927439),(58,132506319184041),(59,2535563662182935433296210846433284),(60,3434484921033132443516923968822504812766707716),(61,131401304367238),(62,8449626698242686558376),(63,1040436),(64,117658347823127),(65,8412679167448890220630),(66,8412724221587978780758),(67,1026920227353051177),(68,131956428759136),(69,16107167841),(71,16106922071),(72,16107167796),(73,35062058781549237465686036),(74,8412724203445163950166),(75,9408848406518378004510),(76,123159731503176),(77,123159731503188),(78,1491011),(79,75566202618122520841584795),(80,9408596168646704136232),(83,15369609380),(85,1974335),(86,5172564146903238229817440710402198),(93,15385107021764349042717),(94,207993875794555023565875363844),(98,1139543212245557345),(112,287220829493792815807532867604),(113,138552760303688),(114,8781042026341879513096),(115,1071980968343355560),(116,11437373169107428777991),(122,9335065932723589333078),(129,1396185707164639263),(131,16912449632),(132,9408852910117939150934),(137,3468379745757912539177),(141,132506520559789),(143,9335137989765186732189),(145,954873081829687305),(146,105015575683230),(147,1148557009375322271),(150,9335137994716143583432),(153,1148550410762043596),(154,9335034403677772824780),(157,109957605916744),(158,138552828133500),(159,7637807818416556556438),(161,116560313417749),(166,140203907334241),(167,153936526999569),(170,169881056231444),(171,131954885132372),(173,123159530430548),(174,92367298945064),(176,117111410835528),(182,140203907653758),(185,131956696973409),(187,138554573168781),(189,3210116313280722427957),(191,1966243),(194,123708884181139),(199,35062575402969442787000339),(201,139103590260905),(205,810742502202318980),(207,37887338825617033654401516684835102886),(208,2089123),(212,1324083581899038726),(216,125908511170695),(220,1032518465439133596885661024309),(226,4280081504504597684246),(232,1085481872224919714),(233,76473450452709699627589794),(234,131951194325124),(236,32038674249289998237229062),(239,1144046261915730118),(241,102266259734690),(242,623994323798635247736668389544),(243,1148550411097661479),(250,9335137994715539505320),(260,1769950940997263366),(262,26297162157928486757777430),(268,6287762404088583343477207077011460),(275,12544240880419607224340),(277,140204712886445),(285,3505205672211856277508),(290,1139543210634682525),(293,837769598330101906),(302,6936846554941240829743176165548038),(304,1080983771162443888),(309,124258908332187),(310,767611684758356772547232710662),(321,16980418723),(331,126037232120380733033979986),(338,1387177408264028189),(339,851279847053607069),(340,1860110897226899511),(341,1148540514217484384),(347,1126025815756857522),(349,131956428742752),(357,5132016674573996467982646822371460),(360,1148557009375387855),(361,15369265276),(365,1144046262788145343),(369,1540282755446136851),(381,140204712763580),(382,887298196832829572),(384,981902380739747986),(390,1080983771162443873),(391,36890417828779555712522323762173157526),(392,17114636495),(394,11363757332347545362452),(395,11953868503918762827780),(402,954875284611965060),(404,9408979012007419461791),(408,1468216364308684806),(428,28412966863738020437475350),(433,131955623206996),(434,1396185707164639254),(438,11363649242107862130708),(462,9335178518313542369437),(490,1085485721589112977),(496,56826890384325049247278468474989518852),(504,77078356138419626764943519),(511,1144046262788145326),(514,1531274456545656852),(519,423386198627844103),(527,1540282755446259734),(530,9408979005406457356445),(547,12544308439912179998740),(553,1008928926440464542),(560,1139536614974521517),(598,15369535652),(605,1139531116677685405),(611,11363649245956488470569),(615,9335178533710396670133),(637,981897982156251301),(644,10330613578273650974737),(691,1387155418165714980),(780,3481897),(782,1823994134176776196),(784,1017922379652071558),(786,17047617760),(789,3547445),(790,138554572144737),(803,16913399905),(806,12618144956902162350135),(808,3514649),(809,3547417),(824,131955757424726),(827,11363757363133736697892),(836,138552827191382),(841,3547447),(842,126035018231867610875183154),(863,981897982156013608),(865,1026940575633997924),(866,981897982156275784),(867,981901280825409620),(876,1148555905367113890),(890,250091696365723697946879582228),(897,3481957),(905,1008926177124515936),(913,1819512527802261548),(975,9335178533160573698252),(976,139102919237789),(986,1148522919883980959),(988,140203907711152),(1020,98967322140813),(1041,3394583752916426997780),(1043,531471488965320735),(1054,132504440135849),(1098,1540284404713701407),(1100,1387155418501275701),(1101,3383639),(1103,3383607),(1104,2287643984012358369288),(1105,35666447904377508301373462),(1114,11437512784544503603222),(1116,140204713017564),(1119,169330361147421),(1124,140204712886460),(1130,3416405),(1136,3416373),(1144,3514709),(1145,25692699239112873404039188),(1147,17047617633),(1151,123159531086023),(1153,1396185707164614694),(1156,1017933926738911410),(1158,76473450484239292985262237),(1159,8707894651362471149736),(1161,1139514621721690274),(1168,9408857393373782548642),(1170,11437512784544503603238),(1171,1396185707164639270),(1175,3514711),(1181,1396180759832092691),(1192,15369552038),(1206,9298244511516996272300),(1227,1860038328989499447),(1236,9335178522162974015650),(1237,1751936540138848260),(1239,287229897544285106193853308948),(1240,140204713033918),(1251,1148548761762971814),(1261,1261048030589878294),(1262,2793783),(1270,1139536614974202029),(1274,9298163434072474353694),(1275,140203907481776),(1277,140203907596385),(1286,140203907399846),(1288,1139543212849471689),(1296,981902380337037398),(1305,8228216247351033626654),(1307,8153843723933491298312),(1308,1139548160853319900),(1310,940872213290279993158461399100),(1317,15973761121),(1320,15839568068),(1321,138549740183592),(1322,118208774864936),(1324,15973785697),(1326,153933708443668),(1327,12544240884268099248148),(1329,17114734818),(1330,137454323122354),(1337,1396163717401862197),(1338,8707894651364618895560),(1339,153938137628692),(1340,15973761063),(1342,1531277205324726301),(1343,15973761159),(1347,140204511731934),(1350,140204712517791),(1357,123708884181126),(1367,15385039467770274086965),(1402,76472823227379098217324640),(1415,1139548706112372898),(1419,8892344074404334141599),(1441,1148557008100360354),(1453,139103456428220),(1461,169876023050248),(1471,8191210140077751648279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562896 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x18b417d87a104c1 0x1584051c2a70c1a 0x2840438a590622 0x684035800d002a) (w 0x6c0a6807f0036 0x5413d800d00fe 0x1fe048801a80d7 0x10fc20b80870142)) (q (w 0xd0400684cd002a 0x5452c8011003a 0x84c0514011801a 0x44035855f02fe) (w 0x4603f800d002a 0x265c1958491138d 0x228432481a300ce 0x19e02f80df13b6))) (q (q (w 0x2f4348892f05c5 0x15c20080fb0432 0x394207843f0c92 0x27420b80df132e) (w 0x294a02bc34104be 0x12e425f86bf048a 0x540b18057010a 0x1ac15e811d099a)) (q (w 0x17940b68009003a 0x344fd84910aa6 0x58c03340578022 0x5b42a98057010e) (w 0xaf400680150bca 0xcc008800900d6 0x125c00d4011801a 0x2407289970aa6)))) (q (q (q (w 0xb1c00d4057801a 0x17c02b82bd029a 0x340b189db0c92 0x34047800901be) (w 0x15c305815c80af 0x12c0194057801a 0x15c041860d10ba 0x15e1a0800d002a)) (q (w 0x78c18682431211 0x191c48989ed05f6 0x6c0b683110ac2 0x13ac305860505a6) (w 0x15c20b808714b2 0x1dd2033c00d002a 0x2ac1f880950dea 0x1f743ed801b03ea))) (q (q (w 0x2cc305860d0c0a 0x1e4c3aa87d108ce 0x15c20b843300ce 0xd0426680150012) (w 0x9ec006801102c6 0x55c41f4011802a 0x10ec219802a80af 0x2144009808680cf)) (q (w 0x6c0b680670fa2 0x15c00e860b0c0a 0x76008800d002a 0x54041808714a9) (w 0x2c3a02bc011001a 0xb4c08d84cf0aae 0x9ec02b84eb14b2 0x542e6800100ca))))) (q (q (q (q (w 0x600e8011001a 0x5609e84371081 0x4420080010c16 0x582000c00d003a) (w 0x10dc42240118876 0x3200ec0111066 0x52000c0010c1a 0x9c362400d81c6)) (q (w 0x10dc168842d0972 0xd5c41e40158aa6 0x16fc46489a903a2 0x4d4093878280af) (w 0x15c22d844b135e 0x540158a1102c6 0x5344fd827d057a 0x97c30680650aa6))) (q (q (w 0x2e400885cd0012 0x934009801d0b62 0x4600d81a10002 0x1734015843d10a9) (w 0x10d404c40158026 0x1814008c011002a 0xae21a8437106e 0x2dfa012c0250595)) (q (w 0x24941348783057a 0x15e2da82390206 0x4401586050029 0x56301885c8023) (w 0x1840d4402b8026 0x38405d81fd0c96 0x2e412f809d02b2 0x2884255830e80c3)))) (q (q (q (w 0x47c58b853d107a 0xf42418167121a 0x33406d802b00c2 0xb1c1b289031276) (w 0x211402e802d0616 0x1e0c30288550872 0x441a082390206 0x4c42b85af0f56)) (q (w 0xae00485b50002 0x145442e8075023d 0x116c5ad803d0372 0x89c2028295117e) (w 0x17405c830b155e 0xd0442a8439108a 0x4c42b87ab0022 0xf646a88e10002))) (q (q (w 0xae015868d0c0a 0x1834510812710b9 0x19c202ec477090a 0x2a3402e89a9029a) (w 0x243b181c50102 0x16fc42b85af0f56 0x10e442a802b0036 0x67a02ec0010026)) (q (w 0x82c506827d0756 0x114c4d8879f040e 0xe745a1822b0ac2 0x10e402e8425090e) (w 0x441a0800904be 0x412680130f56 0x176015801b0b7e 0xca43c1808114b9)))))) (q (q (q (q (q (w 0x1cc01e80f50c96 0x211421f80b9099a 0x24015801b00ba 0x4c3d580110682) (w 0x150c084402b8002 0xf63d588b91686 0x77c14281850495 0x114451c85df14ca)) (q (w 0x1241d881350b82 0x13ac004825f09ba 0x441a0843f007a 0x412680130056) (w 0x227c08187828093 0x10c33f82db0292 0x2a6c44c804714fe 0x27c2ef81df052a))) (q (q (w 0x97c09a85c11472 0x6c42284eb0012 0x441a0843f007a 0x412680130056) (w 0x29e402b40438092 0x15a023c3af075a 0x254428581a3076a 0x226433f889f008e)) (q (w 0x97c04f85df052a 0x4c42284eb0012 0x9f202bc001049a 0x78c2b1850d035a) (w 0x12402180570b86 0x11843d5800904be 0x10fc01e801b09d6 0x4c01580110682)))) (q (q (q (w 0x52021c001049a 0x10c2a1890f03a6 0x1eac230803d0036 0x4126801309d6) (w 0xac0088341087e 0xf62758a74802b 0x254428581cd00a5 0x159c33f889f008e)) (q (w 0x211427580090302 0x10e000824d0026 0x92c145813f0f05 0x3cc3498a650206) (w 0x1400186db0602 0x12b41828325080a 0xf42ea809f0086 0x3d426c80730036))) (q (q (w 0x11cc23f84e1025a 0x10fc05c801508b6 0x4c004825f108a 0x441a08001049a) (w 0x19c200ac02b09d6 0x5421c8855018a 0x3a009c0130056 0x7d200ac4790912)) (q (w 0x10cc008834103a6 0x1892015c2830026 0xa0c27581931242 0x10e00984350056) (w 0x1c2012c025001d 0x243c1c981db1172 0x10c012854314a2 0x4126800904be))))) (q (q (q (q (w 0x4c21980110682 0x3a012c02b09d6 0x39c2a183ff00d2 0x934004825f121e) (w 0x7840ee84eb0002 0xffc52c80888087 0x13ac21a80690036 0x4c015802503c2)) (q (w 0xbf41fd806e808f 0x150c0538a51032a 0x10c0d88047001e 0xac1418013004a) (w 0x249c4ee8408801f 0x23dc42380b90b62 0x7540ca84ad060a 0x6c00483eb07f6))) (q (q (w 0x6c44a881a30622 0x10d447f850b00a6 0xac008834109d6 0x3c000824d0866) (w 0x59409140258026 0x3ec07f80b90286 0x514348814b0ca2 0xa2c06680f104d2)) (q (w 0x9ac0378a650862 0x78c0d885c3004a 0x14c1d883b50b6a 0x6c2a281a3041e) (w 0xc4401e89510a16 0xac007837111fe 0x93412f84eb0506 0xd0400480010472)))) (q (q (q (w 0x4c21984350022 0x10cc21a815a801f 0x16c51b40258026 0x20f43a3811f02be) (w 0xae3d788ff07aa 0xac3898489000d 0x240a003c7af0976 0x1a3406880db00c2)) (q (w 0x1d940ac80bb1146 0xb1c4138785000e 0x16c405c85b50472 0x4418586050376) (w 0x940098433086a 0x934004825f04fa 0x181443140078002 0x3c0098435000e))) (q (q (w 0x1c044808b000f 0x1d92003c013086a 0xa7c17d85df15ea 0x2d0a012c5bf052a) (w 0x161c22d8827012e 0x1a1c4788227080a 0x218c18580251132 0x3c21a80110012)) (q (w 0x1c00d80390342 0x9600080b90026 0x130c3ba80230e9d 0x29f452f845b1686) (w 0x1a1c53b88f101ae 0x4c55788990c96 0x2e4003801b0342 0x240008045004a))))))) (q (q (q (q (q (q (w 0x4ca011c0110616 0xe43a7878b08f2 0xae00980070036 0x130c4fd80150ed5) (w 0x208c06b860d0056 0xa7c17d85df08b6 0x240b18023052a 0x1c00d80390b7e)) (q (w 0x9400080b90026 0x55200ac0110616 0xa543c3889901ae 0x16fc5a185df0986) (w 0x8c43dc40238172 0x1d2402f88730fae 0x19440a781010c1a 0x176444c868702c6))) (q (q (w 0x5ca015c0b9052a 0xbec36184b913f6 0x9400a80230056 0x3c00880090002) (w 0x1c00d80390342 0x27ec1b140118026 0x1d840e280d71466 0x6c01c800900da)) (q (w 0x16bc21a8847000e 0x10cc00780111092 0xd8a007c0010026 0x2d0c25c86c70a7a) (w 0x44423800f1172 0x1c00d81a10072 0x1e00984350866 0x762007cb6b06d9)))) (q (q (q (w 0x3f41b682010062 0x1a4c329862b116a 0x834151829b0dca 0x2e41f6817b0846) (w 0x218c42385b701be 0x4611c885510ca 0xaa2009c517038d 0x226433f889f006a)) (q (w 0x97200ac23902f6 0x219447984070712 0x182c1f680e9088e 0x2e42d582390226) (w 0x23c433f889b113e 0x2152011c5670d0e 0x2401180258c16 0x1c0068437087a))) (q (q (w 0xae00081890682 0x13d42798531002d 0x26ac13486a30382 0x13c02a889f0e06) (w 0xdb4007867f0d0a 0x16ac11c825f013a 0x11a451e40178312 0x13dc29987228063)) (q (w 0x1dc3518031062e 0x3a4134861d1356 0x227c381872b14e6 0x27433f86850c56) (w 0x6242d5823904be 0x10ec425843d108e 0xfd400b80b50b1a 0x742db80df0b22))))) (q (q (q (q (w 0xd04003800d0056 0x8e433b80010012 0x624003800d0b56 0x5e00483410002) (w 0x2d442783e10025 0x6c12a89fb0152 0x125c4708619125e 0x1a3434786910922)) (q (w 0x16ac11c826906b2 0x40c48007001a 0x16dc21e843b108e 0xd04015801d01be) (w 0x1082009c0170012 0x19fc44d84230476 0x69c2db8077098e 0x2d402a800e8063))) (q (q (w 0xc40b1818e801f 0x37c00b8013001e 0xac00e88471096 0x10ec21e80090472) (w 0xd04003800d0b56 0x173c049400f8002 0x1aa434682090d2a 0xdc19884e704ce)) (q (w 0x108419583a30a1e 0x8e412f809d0846 0xd04003800d0b56 0x37c2db81a30002) (w 0xa6c0ec40138012 0x82412a8315031a 0x29cc13682010cca 0x4c37286930c56)))) (q (q (q (w 0x16ac11c825f013a 0x41a08007001a 0x2406f85b7001e 0x1f442ff802e802f) (w 0x10f43058010803b 0x1c00684370876 0x2427680010682 0x1b7c14b884a8023)) (q (w 0x4401d8013002e 0x934004825f0b6e 0x4e007843b0002 0x3421b843d0049) (w 0x7a00bc341000e 0x111c14b80fd08d6 0x93412f80b9080e 0x235406f85b70b56))) (q (q (w 0x1f4424b802e803f 0x1944497801f108e 0x9a41ac868d0d22 0x16dc06f80110026) (w 0x240008239002e 0x1c006843b087a 0x211a008c00f0682 0x5c1f68013803a)) (q (w 0x10ec21e800f0022 0x3e1a08007001a 0x3421d843d0025 0x52008c341000e) (w 0x182c43184eb0542 0x3421e80090022 0x3c0008341000e 0xa2009c0170023)))))) (q (q (q (q (q (w 0x218c25684eb060a 0x8c305818110ca 0x10f400480010172 0x3c1a08007001a) (w 0x29da00ac0170026 0x68c13486910ca2 0x411c835512a2 0x2400b80df0b6e)) (q (w 0x54424843d108e 0x3ea00ec00f0876 0x1a1c154865109a6 0x12b40c082550cfe) (w 0x342d58239003a 0x37c0008341000e 0x10f44238009002e 0x10ec00a884909d6))) (q (q (w 0x1584056401d801e 0x1e04248801b02ca 0x37c44a841f0c9a 0x1d843d38009002e) (w 0x212421e884714b2 0x7e007843b002a 0x1a4c315807904d1 0xfa012c5ab0472)) (q (w 0x1ec2b087b50db2 0x7c3c084910036 0xcac44a841f0c9a 0x1400180f30c42) (w 0x10dc126825f0336 0x211c52c87a70376 0x3c42484eb087a 0x2d40c080250dca)))) (q (q (q (w 0x54425801d0152 0x5c2db80df0876 0xd04003800d0026 0x4ba001c0090002) (w 0x2c04f824b056e 0xd5427d86210b8a 0x6c52883110636 0x17fc0ee81f303de)) (q (w 0x93412f87f90006 0xd04003800d086e 0x1d8400480130376 0x212421e884709d6) (w 0x294007843b002a 0x232001c001003a 0x5b40f2817700fa 0x14242ff87430036))) (q (q (w 0x10413486910ca2 0xd744a886210346 0x29c27f835b06aa 0x21242758003095a) (w 0x16dc06f8015108e 0x97c00981bb002e 0x240008239049a 0x1c006843b087a)) (q (w 0x8a001c00f0682 0x9a407e8847037e 0x16dc06f80110032 0x227c058843b087a) (w 0xa9434386510cfe 0x1c00682390006 0x5c00480010682 0x1600386888007))))) (q (q (q (q (w 0x35c005c9f50be5 0x89c36d865301f6 0xc42088750172 0x6c00380090002) (w 0x161c413800a801b 0x58c5258599001a 0x400386050036 0x181400d80590012)) (q (w 0x10cc0038851000e 0x13ac53180328017 0x182c003800b0c8e 0x1c02881068017) (w 0x161c0f38924801b 0x89c2cc80ab150e 0x21a434688f114c6 0x22643048aaf0d0e))) (q (q (w 0xc41b80090172 0x41c00082a110c6 0x10d4006809b000e 0x13ac53182ba801b) (w 0x1440038107001a 0x2c21a8007020e 0x1c026885e8017 0x12c028400d8016)) (q (w 0xc003885f001a 0x27dc028400d8016 0x1f4c42e823107ca 0x1d14006802d0c12) (w 0x22643438651029e 0x20d400488450172 0x217c00082a10006 0x3621c80070016)))) (q (q (q (w 0x2c006800510a9 0x18243068106800b 0xbc13e400b800e 0x4126825f0bca) (w 0x1c08380050012 0x3600381070066 0x182c006400f80a2 0x25b415581248023)) (q (w 0x1c12f81cf004e 0xc20b804b0022 0x107c1958a0d0aa6 0xaf45398691125e) (w 0x2a1c248800100c6 0x2406f8a630b32 0x97c13e800f000a 0x1e0048001049a))) (q (q (w 0x21a421c8021109d 0x274008800710f2 0x1406f85b704be 0x342d5800b0012) (w 0x2e409d40078002 0x2ac13e8093005e 0x1794003883f0542 0x2c00685ab001e)) (q (w 0x41268003000a 0x904be 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have good : Claims4 f s1562896 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),Z2117,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z374,Z4160,Z374,Z374⟩,Z1470,Z2370,Z3564⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R (R Z2591 u116 116) u122 122),Z3776⟩,⟨Z883,Z1905,(R u57 Z2918 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1195,(R Z2193 u44 44),Z3328⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),Z2399,Z3620⟩,⟨Z697,Z1757,(R u37 (R u21 Z2719 21) 37),Z3866⟩,⟨Z934,(R u37 Z1959 37),(R u121 Z2943 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1251 57),Z2276,Z3401⟩,⟨Z492,(R u32 Z1557 32),Z2426,Z3665⟩,⟨Z772,Z1818,Z2795,Z3906⟩,⟨Z999,Z2022,(R u121 Z3137 121),Z4014⟩⟩,⟨⟨⟨Z164,Z4132,Z164,Z164⟩,Z1358,Z2336,Z3467⟩,⟨Z525,Z1599,(R u108 Z2474 108),Z3721⟩,⟨(R u12 Z795 12),(R Z1867 u116 116),(R u115 Z2850 115),Z3950⟩,⟨(R u85 Z1066 85),Z2054,(R Z3209 u122 122),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),(R Z2141 u44 44),(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,(R u85 Z1482 85),Z2375,Z3570⟩,⟨(R Z640 u5 5),Z1724,(R u115 Z2639 115),Z3794⟩,⟨Z898,(R u37 Z1910 37),(R u57 Z2922 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,(R u108 Z2197 108),Z3338⟩,⟨(R u12 Z462 12),Z1533,Z2411,Z3644⟩,⟨Z718,Z1763,(R u101 (R u85 Z2745 85) 101),Z3878⟩,⟨(R Z959 u51 51),(R u101 Z1987 101),(R u57 Z2952 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3432⟩,⟨(R Z508 u76 76),(R u32 Z1562 32),Z2430,Z3689⟩,⟨Z776,(R Z1839 u44 44),Z2799,Z3910⟩,⟨(R Z1014 u28 28),Z2029,(R u121 Z3150 121),Z4018⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4137,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1365 u28 28),Z2343,Z3505⟩,⟨Z532,(R u32 Z1614 32),(R Z2511 u51 51),Z3746⟩,⟨Z812,(R u37 Z1878 37),Z2859,Z3955⟩,⟨(R u85 Z1103 85),Z2059,Z3227,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1169 85),(R u108 Z2154 108),Z3317⟩,⟨Z404,(R u85 Z1493 85),Z2382,Z3578⟩,⟨Z647,Z1729,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3829⟩,⟨Z906,(R u101 Z1934 101),(R u57 Z2926 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,(R Z2222 u123 123),Z3353⟩,⟨(R u12 Z471 12),Z1545,Z2415,Z3652⟩,⟨Z723,(R Z1788 u51 51),Z2770,Z3889⟩,⟨(R u115 Z972 115),(R u101 Z1998 101),(R u57 Z2956 57),Z4001⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4122,(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1310 u28 28),(R u101 Z2313 101),Z3437⟩,⟨(R u12 Z515 12),Z1571,(R u64 Z2443 64),Z3707⟩,⟨(R u12 Z782 12),(R Z1844 u44 44),Z2806,Z3941⟩,⟨(R u92 Z1023 92),Z2045,(R u64 Z3172 64),Z4023⟩⟩,⟨⟨⟨Z308,Z4143,Z308,Z308⟩,(R u92 Z1372 92),Z2353,Z3512⟩,⟨(R Z559 u76 76),(R u32 (R Z1627 u28 28) 32),Z2562,Z3757⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R (R Z2906 u116 116) u128 128),Z3961⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),Z3257,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,Z2187,Z3322⟩,⟨Z429,(R u32 Z1504 32),Z2389,Z3615⟩,⟨(R Z669 u69 69),Z1735,Z2663,Z3840⟩,⟨Z929,(R u101 Z1939 101),(R u121 Z2939 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1239 57),(R u124 (R u108 Z2261 108) 124),Z3384⟩,⟨(R u12 Z475 12),(R Z1549 u96 96),Z2420,Z3658⟩,⟨Z754,(R u115 Z1801 115),Z2791,Z3900⟩,⟨Z983,Z2011,Z3105,Z4008⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4127,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u92 Z1316 92),Z2325,Z3454⟩,⟨(R u12 Z519 12),Z1595,(R u108 Z2462 108),Z3713⟩,⟨(R u32 (R u12 Z789 12) 32),(R u108 Z1853 108),Z2840,Z3945⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2050,Z3204,Z4028⟩⟩,⟨⟨⟨Z335,Z4154,Z335,Z335⟩,(R u124 (R u92 Z1429 92) 124),Z2365,Z3521⟩,⟨(R (R u12 Z587 12) u44 44),(R u37 (R u1 Z1677 1) 37),Z2567,Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R (R Z2911 u116 116) u128 128),Z3965⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R (R Z3262 u123 123) u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1141 21),(R Z2138 u44 44),(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z379,Z4161,Z379,Z379⟩,(R u85 Z1475 85),Z2371,Z3566⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3780⟩,⟨Z894,(R u37 Z1906 37),(R u57 Z2919 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1199 32),(R Z2194 u44 44),Z3331⟩,⟨Z455,Z1518,Z2400,Z3632⟩,⟨Z707,Z1758,(R u37 (R u21 Z2720 21) 37),Z3868⟩,⟨Z936,(R u37 Z1969 37),(R u121 Z2944 121),Z3994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3403⟩,⟨Z502,(R u32 Z1558 32),Z2427,Z3666⟩,⟨Z773,Z1822,Z2796,Z3907⟩,⟨(R Z1010 u28 28),Z2023,(R u121 Z3138 121),Z4015⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4133,(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1362 u28 28),Z2340,Z3495⟩,⟨Z528,(R Z1600 u96 96),(R u108 Z2479 108),Z3722⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1873 37),(R u115 Z2851 115),Z3951⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2056,(R (R Z3210 u122 122) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2142,(R u64 (R u32 Z3280 32) 64)⟩,⟨Z401,(R u85 Z1484 85),Z2376,Z3572⟩,⟨(R Z643 u5 5),Z1726,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3817⟩,⟨Z899,(R u37 Z1913 37),(R u57 Z2923 57),Z3977⟩⟩,⟨⟨⟨Z87,Z4099,Z87,Z87⟩,Z1218,(R u108 Z2198 108),Z3339⟩,⟨(R u12 Z463 12),Z1536,Z2412,Z3645⟩,⟨Z719,Z1765,(R u101 (R u85 Z2746 85) 101),Z3879⟩,⟨(R Z962 u51 51),(R u101 Z1995 101),(R u57 Z2953 57),Z3998⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,Z1282,(R u101 Z2304 101),Z3433⟩,⟨(R Z509 u76 76),(R u32 Z1563 32),Z2432,Z3690⟩,⟨Z777,(R Z1840 u44 44),Z2802,Z3916⟩,⟨(R Z1015 u28 28),Z2030,Z3155,Z4020⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R Z1366 u28 28),Z2346,Z3508⟩,⟨Z551,(R u64 (R u32 Z1615 32) 64),(R u121 (R u115 Z2516 115) 121),Z3749⟩,⟨Z818,(R u37 Z1879 37),Z2882,Z3957⟩,⟨(R u85 Z1104 85),Z2064,Z3237,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1170 85),(R u108 Z2156 108),Z3318⟩,⟨Z405,Z1496,Z2383,Z3579⟩,⟨Z648,Z1730,(R (R u115 Z2646 115) u123 123),Z3830⟩,⟨Z922,(R u101 Z1936 101),(R u57 Z2927 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1229 u96 96),(R u124 (R u108 Z2252 108) 124),Z3372⟩,⟨(R u12 Z472 12),Z1546,Z2416,Z3653⟩,⟨Z724,(R Z1791 u51 51),Z2771,Z3896⟩,⟨(R u115 Z980 115),(R u101 Z1999 101),(R u57 Z3011 57),Z4002⟩⟩,⟨⟨⟨Z151,Z4123,Z151,Z151⟩,(R Z1311 u28 28),(R u101 Z2317 101),Z3439⟩,⟨(R u12 Z516 12),Z1572,(R u64 Z2445 64),Z3708⟩,⟨(R u32 (R u12 Z783 12) 32),Z1845,(R u115 Z2837 115),Z3942⟩,⟨(R u92 Z1026 92),Z2046,Z3183,Z4024⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4144,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1375 92),Z2358,Z3514⟩,⟨(R Z562 u76 76),Z1659,Z2563,Z3758⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R (R Z2907 u116 116) u128 128),Z3962⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R (R Z3258 u123 123) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨Z61,Z4084,Z61,Z61⟩,(R u32 Z1187 32),Z2188,Z3323⟩,⟨(R u65 Z441 65),Z1507,Z2392,Z3616⟩,⟨(R Z670 u69 69),Z1750,Z2666,Z3841⟩,⟨Z930,(R u101 Z1941 101),(R u121 Z2940 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R u124 (R u108 Z2263 108) 124),Z3385⟩,⟨Z478,(R Z1552 u96 96),Z2421,Z3660⟩,⟨Z764,(R u115 Z1808 115),Z2792,Z3901⟩,⟨Z989,Z2016,(R u57 Z3106 57),Z4009⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4128,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1325 92),Z2329,Z3458⟩,⟨(R u12 Z520 12),Z1596,(R u108 Z2466 108),Z3715⟩,⟨(R u12 Z790 12),(R u108 Z1855 108),Z2841,Z3947⟩,⟨(R u85 Z1060 85),Z2051,(R (R Z3205 u122 122) u128 128),Z4030⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4155,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u124 (R u92 Z1435 92) 124),Z2366,Z3524⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2586,Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u57 Z2914 57),Z3967⟩,⟨Z1129,(R u121 Z2106 121),(R Z3263 u123 123),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),(R Z2139 u44 44),(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z393,Z4163,Z393,Z393⟩,(R u85 Z1478 85),Z2372,Z3568⟩,⟨Z619,Z1712,(R (R Z2593 u116 116) u122 122),Z3782⟩,⟨Z896,(R u37 Z1907 37),(R u57 Z2920 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1200 32),(R Z2195 u44 44),Z3335⟩,⟨Z459,Z1519,Z2401,Z3635⟩,⟨Z709,Z1760,(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z941,(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),(R u37 Z2285 37),Z3408⟩,⟨Z503,(R u32 Z1559 32),Z2428,Z3668⟩,⟨Z774,Z1825,Z2797,Z3908⟩,⟨(R Z1011 u28 28),Z2024,(R u121 Z3143 121),Z4016⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,(R Z1363 u28 28),Z2341,Z3500⟩,⟨Z530,(R Z1601 u96 96),(R Z2485 u128 128),Z3724⟩,⟨Z805,(R u37 Z1874 37),Z2852,Z3952⟩,⟨Z1076,Z2057,Z3211,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),(R Z2143 u44 44),(R u64 (R u32 Z3284 32) 64)⟩,⟨Z402,(R u85 Z1487 85),Z2377,Z3574⟩,⟨(R Z644 u5 5),Z1727,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3823⟩,⟨Z901,(R u101 Z1932 101),(R u57 Z2924 57),Z3979⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,Z1221,(R u108 Z2201 108),Z3341⟩,⟨Z465,Z1543,Z2413,Z3649⟩,⟨Z721,Z1770,Z2753,Z3880⟩,⟨(R u115 Z969 115),(R u101 Z1996 101),(R u57 Z2954 57),Z3999⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,Z1288,(R u101 Z2307 101),Z3434⟩,⟨Z512,Z1565,Z2435,Z3692⟩,⟨(R u12 Z778 12),(R Z1842 u44 44),Z2803,Z3917⟩,⟨(R u92 Z1017 92),Z2035,Z3158,Z4021⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u92 Z1368 92),Z2347,Z3509⟩,⟨Z555,(R u64 (R u32 Z1622 32) 64),Z2541,Z3752⟩,⟨(R (R Z828 u76 76) u96 96),(R u37 Z1882 37),Z2888,Z3959⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z3251,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4081,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),(R Z2168 u122 122),Z3319⟩,⟨(R u1 Z411 1),Z1500,Z2387,Z3596⟩,⟨(R Z666 u69 69),Z1732,Z2659,Z3833⟩,⟨Z925,(R u101 Z1937 101),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1230 u96 96),(R u124 (R u108 Z2255 108) 124),Z3373⟩,⟨(R u12 Z473 12),(R Z1547 u96 96),Z2417,Z3654⟩,⟨Z747,(R u115 Z1797 115),Z2777,Z3897⟩,⟨(R u115 Z981 115),(R u101 Z2000 101),(R u57 Z3012 57),Z4006⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4124,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1312 u28 28),(R u101 Z2320 101),Z3445⟩,⟨(R u12 Z517 12),Z1591,(R u64 Z2449 64),Z3710⟩,⟨(R u12 Z784 12),(R u108 Z1846 108),(R u115 Z2838 115),Z3943⟩,⟨(R u92 Z1032 92),Z2047,Z3192,Z4025⟩⟩,⟨⟨⟨Z331,Z4146,Z331,Z331⟩,(R Z1393 u123 123),Z2359,Z3515⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1666 1) 37),Z2565,Z3760⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R Z2909 u128 128),Z3963⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),(R (R Z3259 u123 123) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,(R Z2191 u44 44),Z3325⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),Z2394,Z3618⟩,⟨Z671,Z1754,(R (R Z2672 u51 51) u60 60),Z3854⟩,⟨Z931,Z1957,(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4109,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R u124 (R u108 Z2266 108) 124),Z3395⟩,⟨Z484,Z1553,Z2424,Z3661⟩,⟨Z765,(R u115 Z1811 115),Z2793,Z3902⟩,⟨Z990,Z2017,(R u57 Z3112 57),Z4010⟩⟩,⟨⟨⟨Z160,Z4129,Z160,Z160⟩,(R Z1339 u122 122),Z2330,Z3460⟩,⟨(R u12 Z521 12),Z1597,(R u108 Z2468 108),Z3716⟩,⟨(R u32 Z793 32),(R u108 Z1859 108),Z2842,Z3948⟩,⟨(R u85 Z1062 85),Z2052,(R (R Z3206 u122 122) u128 128),Z4032⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2367,Z3525⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u116 116) u122 122),Z3774⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u57 Z2916 57),Z3968⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),(R u64 Z3266 64),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),(R Z2140 u44 44),(R u64 Z3278 64)⟩,⟨⟨Z396,Z4164,Z396,Z396⟩,(R u85 Z1481 85),Z2374,Z3569⟩,⟨Z621,Z1723,(R u115 Z2636 115),Z3783⟩,⟨Z897,(R u37 Z1908 37),(R u57 Z2921 57),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4095,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1214,Z2196,Z3337⟩,⟨(R u12 Z460 12),Z1532,Z2406,Z3637⟩,⟨Z714,Z1761,(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨Z944,(R u101 Z1986 101),(R u57 Z2951 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1274 121),(R u37 Z2287 37),Z3417⟩,⟨Z504,(R u32 Z1560 32),Z2429,Z3670⟩,⟨Z775,Z1828,Z2798,Z3909⟩,⟨(R Z1013 u28 28),Z2028,(R u121 Z3144 121),Z4017⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4136,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1364 u28 28),Z2342,Z3501⟩,⟨Z531,(R u32 Z1609 32),Z2488,Z3742⟩,⟨Z807,(R u37 Z1875 37),Z2856,Z3953⟩,⟨(R u21 Z1080 21),Z2058,(R u64 Z3221 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R u108 Z2144 108),(R u64 (R Z3285 u60 60) 64)⟩,⟨Z403,(R u85 Z1490 85),Z2380,Z3577⟩,⟨Z645,Z1728,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3828⟩,⟨Z903,(R u101 Z1933 101),(R u57 Z2925 57),Z3980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4101,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1224,Z2211,Z3351⟩,⟨(R u12 Z470 12),Z1544,Z2414,Z3651⟩,⟨Z722,Z1774,Z2764,Z3881⟩,⟨(R u115 Z971 115),(R u101 Z1997 101),(R u57 Z2955 57),Z4000⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4120,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1309 u28 28),(R u101 Z2311 101),Z3436⟩,⟨(R u12 Z513 12),Z1566,Z2439,Z3696⟩,⟨(R u32 Z780 32),(R Z1843 u44 44),Z2804,Z3940⟩,⟨(R u92 Z1020 92),Z2043,(R u64 Z3162 64),Z4022⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1369 92),Z2348,Z3510⟩,⟨Z556,(R u64 (R u32 Z1626 32) 64),Z2557,Z3756⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),Z2889,Z3960⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z3252,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2170,Z3321⟩,⟨(R u1 Z417 1),(R u32 Z1501 32),Z2388,Z3614⟩,⟨(R Z668 u69 69),Z1734,Z2660,Z3835⟩,⟨Z927,(R u101 Z1938 101),(R u57 Z2929 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,(R u124 (R u108 Z2257 108) 124),Z3375⟩,⟨(R u12 Z474 12),(R Z1548 u96 96),Z2418,Z3656⟩,⟨Z749,(R u115 Z1799 115),Z2790,Z3898⟩,⟨(R u115 Z982 115),Z2009,(R u57 Z3015 57),Z4007⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4125,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1314 u28 28),(R u101 Z2322 101),Z3446⟩,⟨(R u12 Z518 12),Z1592,(R Z2457 u44 44),Z3712⟩,⟨(R u32 Z787 32),(R u108 Z1849 108),(R u115 Z2839 115),Z3944⟩,⟨(R Z1038 u116 116),Z2049,Z3193,Z4026⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,(R u124 (R u92 Z1424 92) 124),Z2361,Z3519⟩,⟨(R u12 Z576 12),(R u37 (R u1 Z1672 1) 37),Z2566,Z3761⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R (R Z2910 u116 116) u128 128),Z3964⟩,⟨(R u85 Z1111 85),(R u121 Z2096 121),(R (R Z3260 u123 123) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),(R Z2192 u44 44),Z3327⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),Z2395,Z3619⟩,⟨Z694,Z1755,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z932,Z1958,(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),(R u108 (R Z2271 u76 76) 108),Z3399⟩,⟨Z491,(R u32 Z1554 32),Z2425,Z3663⟩,⟨Z771,Z1813,Z2794,Z3904⟩,⟨Z992,Z2018,(R u121 Z3132 121),Z4013⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4131,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1341,Z2335,Z3465⟩,⟨(R u12 Z522 12),Z1598,(R u108 Z2472 108),Z3718⟩,⟨(R u32 (R u12 Z794 12) 32),(R u108 Z1862 108),(R u115 Z2849 115),Z3949⟩,⟨(R u85 Z1064 85),Z2053,(R (R Z3207 u122 122) u128 128),Z4033⟩⟩,⟨⟨⟨Z360,Z4159,Z360,Z360⟩,Z1447,Z2369,Z3563⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u116 116) u122 122),Z3775⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),Z3969⟩,⟨(R u21 Z1133 21),Z2112,(R u64 Z3267 64),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
