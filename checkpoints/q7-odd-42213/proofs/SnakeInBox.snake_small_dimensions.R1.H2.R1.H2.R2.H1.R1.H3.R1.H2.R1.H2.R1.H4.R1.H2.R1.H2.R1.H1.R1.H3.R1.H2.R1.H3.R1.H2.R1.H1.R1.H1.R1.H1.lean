import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1562745 : Store4 := (node (node (node (node (node (lf 155655) (lf 16040583343) (lf 53332287234073) (lf 3547567)) (node (lf 7674638247921714299016) (lf 12416524441) (lf 9445746397716005191840) (lf 83572547584016)) (node (lf 7969822186296669536392) (lf 35738356162593) (lf 141303419363537) (lf 7969822186296669536392)) (node (lf 3020234789) (lf 14832738445) (lf 3195139) (lf 3020234789))) (node (node (lf 13221666949) (lf 106114751783057) (lf 1810525) (lf 3359055)) (node (lf 86321931657349) (lf 532541) (lf 15973810342) (lf 117658213859356)) (node (lf 8117414157133615939724) (lf 9445602263833815416992) (lf 8523800663) (lf 8117414157133615939724)) (node (lf 12282355879) (lf 13893165199) (lf 3375385) (lf 12282355879))) (node (node (lf 40133852209159) (lf 3959873587) (lf 69825364451415) (lf 3391845)) (node (lf 100615582834835) (lf 35738356146207) (lf 132506789159081) (lf 109964048269376)) (node (lf 18143888220177) (lf 963883583378350214) (lf 208915397443644) (lf 18143888220177)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 3457321) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 105015777091751) (lf 140202699579551) (lf 3187075)) (node (lf 7896026202252887867526) (lf 106115691372703) (lf 1648386740299874350) (lf 7896026202252887867526)) (node (lf 123705863954585) (lf 1695949) (lf 140754603065534) (lf 123705863954585)) (node (lf 12684992677) (lf 103367511432038939215151126) (lf 3522869) (lf 12684992677)))) (node (node (node (lf 9798992004) (lf 62125695688745) (lf 14564384969) (lf 3227975)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 7315726373) (lf 1179664)) (node (lf 10404369013426501148690) (lf 11806208975238779502624) (lf 9445818464106941382832) (lf 10404369013426501148690)) (node (lf 303109) (lf 7449747535) (lf 3293443) (lf 303109))) (node (node (lf 2617319431) (lf 132503030833321) (lf 123709890977949) (lf 3490135)) (node (lf 30238650343447) (lf 499757) (lf 1908841) (lf 131951999451166)) (node (lf 7010483411371519295630) (lf 112713432342661) (lf 2105529) (lf 7010483411371519295630)) (node (lf 26940786663461) (lf 53331750412361) (lf 3490073) (lf 26940786663461))) (node (node (lf 22541666230281) (lf 169328817618964) (lf 105785658223678075989245982) (lf 3211631)) (node (lf 118208171548823) (lf 69823216705591) (lf 7584194637) (lf 139650862661696)) (node (lf 53328528777233) (lf 48933166948361) (lf 2089087) (lf 53328528777233)) (node (lf 1532077) (lf 132505178546321) (lf 3195179) (lf 1532077))) (node (node (lf 7379454313395251101828) (lf 104465954168998) (lf 1843297) (lf 3416479)) (node (lf 13745439023113) (lf 140200686117023) (lf 17114718415) (lf 13745439023113)) (node (lf 88521223381137) (lf 5436448837) (lf 17249067233) (lf 88521223381137)) (node (lf 3288719399) (lf 122610110881991) (lf 3473719) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 62126769446957) (lf 14564270233) (lf 3424585)) (node (lf 1220629) (lf 104466222637210) (lf 1603338648525766692) (lf 100065759117336)) (node (lf 981886983952621714) (lf 141300197744801) (lf 974931) (lf 981886983952621714)) (node (lf 1368103) (lf 7449862223) (lf 3449251) (lf 1368103))) (node (node (lf 11208302727) (lf 106114751733905) (lf 53332690034775) (lf 3375457)) (node (lf 47832447000599) (lf 103916332482716) (lf 62129453998121) (lf 1376296)) (node (lf 1318945) (lf 47834058006599) (lf 15638143161) (lf 1318945)) (node (lf 10920940892388331929636) (lf 62128917192781) (lf 3490077) (lf 10920940892388331929636))) (node (node (lf 92918464454791) (lf 1499191) (lf 123710025162959) (lf 3375473)) (node (lf 100615985488019) (lf 69823216607263) (lf 893005) (lf 1835104)) (node (lf 53330676293657) (lf 119311039013063) (lf 14093884496544365527102) (lf 53330676293657)) (node (lf 3288703013) (lf 8855446076609906966672) (lf 3326251) (lf 3288703013))) (node (node (lf 95118293082253) (lf 106115288719513) (lf 53332555800657) (lf 3539325)) (node (lf 10330573011789929414664) (lf 105015642808479) (lf 1974385) (lf 10330573011789929414664)) (node (lf 123708011454621) (lf 7315497029) (lf 141304358772929) (lf 123708011454621)) (node (lf 7449468967) (lf 122060287959190) (lf 3277119) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 62126769446929) (lf 8255135771) (lf 3195211)) (node (lf 1677893637) (lf 4094124061) (lf 16040927399) (lf 117657945423896)) (node (lf 88521223397517) (lf 9445602264933595545776) (lf 1007667) (lf 88521223397517)) (node (lf 1324087980348203014) (lf 14966989007) (lf 3383707) (lf 1324087980348203014))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 53332690001951) (lf 3490145)) (node (lf 47832447049751) (lf 69823350956091) (lf 1908905) (lf 1490998)) (node (lf 35736342749209) (lf 14430052551) (lf 1007675) (lf 35736342749209)) (node (lf 97318121824393) (lf 62128917192721) (lf 3326247) (lf 97318121824393))) (node (node (lf 84122371432581) (lf 11437512784544503578646) (lf 140202833862815) (lf 3482023)) (node (lf 118209782210711) (lf 106115691405495) (lf 1957999) (lf 139652339056726)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 141304358887615) (lf 106113677910173)) (node (lf 11879686309) (lf 65427317907527) (lf 3391797) (lf 11879686309))) (node (node (lf 927837190414786694) (lf 12416639129) (lf 12986944728738600452128) (lf 3441023)) (node (lf 119307280507029) (lf 9371810785588751548590) (lf 13577312605488510992432) (lf 119307280507029)) (node (lf 123708011454609) (lf 15906513101) (lf 141303419248833) (lf 123708011454609)) (node (lf 16040468655) (lf 1777753) (lf 3440961) (lf 16040468655))))) (node (node (node (node (lf 141838207991812) (lf 16040452239) (lf 123709622509769) (lf 3178821)) (node (lf 7674638256168252850316) (lf 864792845495894168) (lf 9445746397716005126304) (lf 85771570872336)) (node (lf 7969822190145161576584) (lf 11806208975238779502624) (lf 9445818464107210014928) (lf 7969822190145161576584)) (node (lf 335909) (lf 15906480269) (lf 3227907) (lf 335909))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 6510321755) (lf 3359063)) (node (lf 1237015) (lf 4362575917) (lf 15570878630) (lf 92369580261406)) (node (lf 8117414155484147122316) (lf 5167980613) (lf 8523800631) (lf 8117414155484147122316)) (node (lf 12282290311) (lf 16040845519) (lf 3408153) (lf 12282290311))) (node (node (lf 22541666164741) (lf 3691405331) (lf 69825364418639) (lf 3424613)) (node (lf 118207768879251) (lf 69823350956079) (lf 15638012073) (lf 1572928)) (node (lf 35736342732825) (lf 1646665) (lf 208915397312572) (lf 35736342732825)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 3506473) (lf 8560118009301034107016))) (node (node (lf 110511187435657) (lf 105015777091735) (lf 9371954918371161194702) (lf 3219847)) (node (lf 7896026205551489900678) (lf 140200686117047) (lf 17114734831) (lf 7896026205551489900678)) (node (lf 106113677910161) (lf 1794253) (lf 140754602934462) (lf 106113677910161)) (node (lf 15906349229) (lf 103367511405016791359471638) (lf 3359031) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 62126769446959) (lf 14564384921) (lf 3342663)) (node (lf 10134659219) (lf 12819341499) (lf 7315431461) (lf 117657408552976)) (node (lf 87421711769747) (lf 1441187619047604256) (lf 9445818463007429755056) (lf 87421711769747)) (node (lf 95119098552453) (lf 6375989319) (lf 3326211) (lf 95119098552453))) (node (node (lf 4764803079) (lf 106114751766673) (lf 123709890863261) (lf 3539287)) (node (lf 47830836387863) (lf 499741) (lf 7584161865) (lf 139648580960286)) (node (lf 8191075032088930599054) (lf 13691846853) (lf 1777849) (lf 8191075032088930599054)) (node (lf 26940786663433) (lf 62127843434569) (lf 3522841) (lf 26940786663433))) (node (node (lf 40133852274697) (lf 169328146415636) (lf 123710025195735) (lf 3244399)) (node (lf 100615582834823) (lf 69823216705567) (lf 7584194605) (lf 1638472)) (node (lf 53330676293661) (lf 99135754527527676485877828) (lf 14093884496544902529118) (lf 53330676293661)) (node (lf 1532079) (lf 132506252353681) (lf 3244331) (lf 1532079))) (node (node (lf 7379454317793767399558) (lf 104465954168982) (lf 53332690051161) (lf 3441021)) (node (lf 48929945346057) (lf 105015911309471) (lf 17114718383) (lf 48929945346057)) (node (lf 106113677893785) (lf 6241787981) (lf 17249067201) (lf 106113677893785)) (node (lf 4228259887) (lf 119311441649815) (lf 3506487) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 35737416572945) (lf 1008925627905540248) (lf 3457353)) (node (lf 1677893651) (lf 1548349) (lf 1603340847549022244) (lf 105563317338136)) (node (lf 85837127663781805736280084) (lf 106115557171377) (lf 974899) (lf 85837127663781805736280084)) (node (lf 30239724216359) (lf 7449731087) (lf 3482023) (lf 30239724216359))) (node (node (lf 13355786375) (lf 132504104607913) (lf 69825498701915) (lf 3408225)) (node (lf 47830836371475) (lf 1564735) (lf 1974505) (lf 123156577386536)) (node (lf 18144022470681) (lf 47833655336967) (lf 140753059381432) (lf 18144022470681)) (node (lf 10920940888539839889416) (lf 62128917192777) (lf 3211559) (lf 10920940888539839889416))) (node (node (lf 92919001325703) (lf 34638307581975) (lf 140202833862871) (lf 3408241)) (node (lf 118208171532435) (lf 96111964126363120197550110) (lf 892973) (lf 1966192)) (node (lf 53330676293649) (lf 119310502125705) (lf 14093884494345342271550) (lf 53330676293649)) (node (lf 4094042157) (lf 6107619411) (lf 3178801) (lf 4094042157))) (node (node (lf 112710479126669) (lf 12953526455) (lf 53332555800609) (lf 3359103)) (node (lf 10330573015638421454856) (lf 140200551833775) (lf 62129856946257) (lf 10330573015638421454856)) (node (lf 106113677861009) (lf 7315628109) (lf 17248952545) (lf 106113677861009)) (node (lf 7449600047) (lf 118761685827734) (lf 3350935) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 14967087323) (lf 3244363)) (node (lf 1946329093) (lf 499771) (lf 15637995687) (lf 86871887822876)) (node (lf 103914386186389) (lf 9445602264933595545760) (lf 811091) (lf 103914386186389)) (node (lf 11745435815) (lf 16040730831) (lf 3178773) (lf 11745435815))) (node (node (lf 1122313) (lf 450611) (lf 69825498701903) (lf 3514795)) (node (lf 47832446984199) (lf 35738356211759) (lf 15638012073) (lf 117659958689846)) (node (lf 53328528793625) (lf 13490512007) (lf 8523833435) (lf 53328528793625)) (node (lf 101716168335497) (lf 123709085573321) (lf 3375401) (lf 101716168335497))) (node (node (lf 92919001325701) (lf 11437512780695877238806) (lf 122610245099679) (lf 3539313)) (node (lf 118209782145159) (lf 106115691405471) (lf 69826572574799) (lf 131956428636256)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 141304358756543) (lf 123705863954589)) (node (lf 12685025453) (lf 52232641372183) (lf 3424565) (lf 12685025453))) (node (node (lf 927837191354310790) (lf 106115288604825) (lf 12986944728738332016672) (lf 3473791)) (node (lf 119307817394327) (lf 9371810785588751483038) (lf 13577312605488510795824) (lf 119307817394327)) (node (lf 7084274890716363292816) (lf 14832738501) (lf 1157564758318907584) (lf 7084274890716363292816)) (node (lf 12819226791) (lf 53332287348809) (lf 3473729) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 15101272279) (lf 3227973)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 9445746397715736690848) (lf 86871082516496)) (node (lf 7969822190145161560200) (lf 1441187619047702576) (lf 9445818464107210014896) (lf 7969822190145161560200)) (node (lf 2751766533) (lf 1695823) (lf 3252619) (lf 2751766533))) (node (node (lf 1105927) (lf 106114751766697) (lf 6510321741) (lf 3408215)) (node (lf 30238247673875) (lf 4362575901) (lf 130857454583974) (lf 1294366)) (node (lf 8117414157133615890572) (lf 4899512325) (lf 7986667575) (lf 8117414157133615890572)) (node (lf 819750800968704134) (lf 16040714383) (lf 3424537) (lf 819750800968704134))) (node (node (lf 40133852209157) (lf 4093943829) (lf 69825364418591) (lf 3457381)) (node (lf 87421443301511) (lf 69823350956063) (lf 1941613) (lf 117660629778496)) (node (lf 53328528777241) (lf 48933166964805) (lf 1711434935858593852) (lf 53328528777241)) (node (lf 163831125229612) (lf 132506252353737) (lf 3522857) (lf 163831125229612))) (node (node (lf 110512261177481) (lf 101717107859607) (lf 8265145767599913156766) (lf 3375485)) (node (lf 1253401) (lf 106115691307167) (lf 16175194319) (lf 1253401)) (node (lf 123705863954577) (lf 1794255) (lf 140203706269886) (lf 123705863954577)) (node (lf 15906218125) (lf 103367511432038939215052822) (lf 3408183) (lf 15906218125)))) (node (node (node (lf 872488965) (lf 35737416605737) (lf 15101272265) (lf 3375433)) (node (lf 10403094675) (lf 12685107355) (lf 1603340847951921220) (lf 86871619387416)) (node (lf 102815008792731) (lf 1441187618913386528) (lf 1007735) (lf 102815008792731)) (node (lf 11275640964) (lf 7449731143) (lf 3350935) (lf 11275640964))) (node (node (lf 2617434119) (lf 132504104607917) (lf 123160135155916) (lf 3211615)) (node (lf 30238247673863) (lf 106115557187741) (lf 7584161833) (lf 105564391079976)) (node (lf 8191210140627843104910) (lf 13691822212) (lf 17248887001) (lf 8191210140627843104910)) (node (lf 57727112241161) (lf 62128917192783) (lf 3244315) (lf 57727112241161))) (node (node (lf 40134926016521) (lf 1387141673934684180) (lf 140202833862875) (lf 3285391)) (node (lf 118207768879239) (lf 69823216672815) (lf 7584194637) (lf 131954818023496)) (node (lf 35736342700049) (lf 99135754527527676485877768) (lf 14093884496544902529086) (lf 35736342700049)) (node (lf 12483674284) (lf 8855446076609906966728) (lf 3260715) (lf 12483674284))) (node (node (lf 7379454317793767399556) (lf 101167352037526) (lf 53332690051153) (lf 3473789)) (node (lf 10330320810210796666888) (lf 140200551866551) (lf 16040714415) (lf 10330320810210796666888)) (node (lf 106113677893777) (lf 7315529805) (lf 141304358904033) (lf 106113677893777)) (node (lf 7449485359) (lf 122609976533143) (lf 3522871) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 62126769446953) (lf 1794139) (lf 3490121)) (node (lf 1946329107) (lf 4362575931) (lf 1603340847951675428) (lf 109961363914776)) (node (lf 85837127663781805736230924) (lf 141300197630113) (lf 1007715) (lf 85837127663781805736230924)) (node (lf 30239321546759) (lf 100949364644900102929432590) (lf 3514795) (lf 30239321546759))) (node (node (lf 11208417415) (lf 132503030800529) (lf 53332690001999) (lf 3440993)) (node (lf 47832446984211) (lf 35738356244535) (lf 16175145161) (lf 131952670539816)) (node (lf 53328528793629) (lf 1468216364308684806) (lf 1040507) (lf 53328528793629)) (node (lf 10920940892388331913224) (lf 53331750363153) (lf 3227943) (lf 10920940892388331913224))) (node (node (lf 110511187370119) (lf 11437260579116744491030) (lf 123710025162911) (lf 3441009)) (node (lf 118209782145171) (lf 96114251527134608856825886) (lf 132507057627309) (lf 2080894)) (node (lf 88521357631641) (lf 119311039013001) (lf 115457101795695841518534718) (lf 88521357631641)) (node (lf 7315234853) (lf 5839151123) (lf 3211569) (lf 7315234853))) (node (node (lf 112711552966797) (lf 101717107875993) (lf 12986944728738600517712) (lf 3383707)) (node (lf 10330573015638421438472) (lf 140200551833759) (lf 62129856946225) (lf 10330573015638421438472)) (node (lf 123705863905425) (lf 14027432133) (lf 17248952513) (lf 123705863905425)) (node (lf 11879702695) (lf 999917878962077846) (lf 3375425) (lf 11879702695)))) (node (node (node (lf 13221568645) (lf 91882494649641645491191824) (lf 14967070875) (lf 3293515)) (node (lf 10182728842672787832836) (lf 4362575917) (lf 16040648871) (lf 109961632350236)) (node (lf 6936696433977169445004) (lf 9445602264933595480224) (lf 811059) (lf 6936696433977169445004)) (node (lf 12282306727) (lf 14966972615) (lf 3326229) (lf 12282306727))) (node (node (lf 13745036271623) (lf 483379) (lf 53332689936415) (lf 3539297)) (node (lf 84022336846697872777953286) (lf 35738356211743) (lf 16175145161) (lf 131953610063926)) (node (lf 53328528793617) (lf 14430101703) (lf 8523833403) (lf 53328528793617)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 3408169) (lf 8560118009301034123428))) (node (node (lf 110511187370117) (lf 11437512784544503480342) (lf 140202699612319) (lf 3252619)) (node (lf 6715326495144419672198) (lf 140200686117051) (lf 69826572574767) (lf 139653010145376)) (node (lf 88521357598865) (lf 8560262142083443753096) (lf 140203773386943) (lf 88521357598865)) (node (lf 11879686285) (lf 103367511432038939215151174) (lf 3473717) (lf 11879686285))) (node (node (lf 6493974569610265067656) (lf 12953526441) (lf 12986944727638820388896) (lf 3506559)) (node (lf 6789122479188201341064) (lf 9371806279240076607646) (lf 13577312605488242360368) (lf 6789122479188201341064)) (node (lf 1351717) (lf 13758931085) (lf 3162371) (lf 1351717)) (node (lf 11745419407) (lf 53332287348761) (lf 3506497) (lf 11745419407))))) (node (node (node (node (lf 1204357) (lf 35737416622121) (lf 123709622509721) (lf 3342661)) (node (lf 7674638256168252833928) (lf 8254873627) (lf 9445746396616225063072) (lf 109960827043856)) (node (lf 10404368998033204142098) (lf 1441187619047702560) (lf 8892402629997261095088) (lf 10404368998033204142098)) (node (lf 368677) (lf 5436465223) (lf 3260675) (lf 368677))) (node (node (lf 1543577607) (lf 97318390276241) (lf 6510321693) (lf 3424599)) (node (lf 47830433718291) (lf 4094009373) (lf 15973531814) (lf 117658348077086)) (node (lf 105014032031887) (lf 1459208065542299652) (lf 2105561) (lf 105014032031887)) (node (lf 1384489) (lf 1712209) (lf 3473689) (lf 1384489))) (node (node (lf 40134925950981) (lf 169328817618980) (lf 105785658228184424664121374) (lf 3539301)) (node (lf 100615985504407) (lf 34638576148511) (lf 925805) (lf 123158187999296)) (node (lf 35736342732817) (lf 44535120437257) (lf 208914457788476) (lf 35736342732817)) (node (lf 1433773) (lf 123709085524113) (lf 3162411) (lf 1433773))) (node (node (lf 110512261243017) (lf 105015642742935) (lf 9371954918371161129118) (lf 3391869)) (node (lf 18143619768341) (lf 140200686117039) (lf 16175194287) (lf 18143619768341)) (node (lf 123708011454623) (lf 14631420108) (lf 17249067249) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 103367511432038389123694614) (lf 3424567) (lf 8707709976289488437388)))) (node (node (node (lf 1409359877) (lf 62125695672361) (lf 15101272217) (lf 3408201)) (node (lf 84672462880915) (lf 12819325083) (lf 1603340847951921188) (lf 92369177608216)) (node (lf 120407194837147) (lf 106115691389105) (lf 974947) (lf 120407194837147)) (node (lf 11544076420) (lf 5302181903) (lf 3416479) (lf 11544076420))) (node (node (lf 4765048839) (lf 132503030833297) (lf 1826911) (lf 3318163)) (node (lf 47830433718279) (lf 106115557073053) (lf 7047028777) (lf 109962437656616)) (node (lf 8191210140627843072142) (lf 1630279) (lf 17248755897) (lf 8191210140627843072142)) (node (lf 10920688686960707141640) (lf 53331750395977) (lf 3277083) (lf 10920688686960707141640))) (node (node (lf 40134926082057) (lf 169328817504276) (lf 123710025195679) (lf 3342703)) (node (lf 118209782161559) (lf 69823216672799) (lf 7584194605) (lf 1753174)) (node (lf 53328528744465) (lf 99135754527527676485861384) (lf 14093884496544902398014) (lf 53328528744465)) (node (lf 1417261) (lf 8855378520966094717072) (lf 3309867) (lf 1417261))) (node (node (lf 86321394720901) (lf 104465886920854) (lf 53332690051105) (lf 3506557)) (node (lf 10330573015638421454868) (lf 140200551866527) (lf 1144046262788145326) (lf 10330573015638421454868)) (node (lf 123705863938193) (lf 6241755205) (lf 141304358904001) (lf 123705863938193)) (node (lf 4228243495) (lf 122060287959238) (lf 3440955) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 62125695639569) (lf 6376104027) (lf 3539273)) (node (lf 1946361877) (lf 4362575931) (lf 16040927431) (lf 1245208)) (node (lf 88521223397525) (lf 7121298999747529801888) (lf 1007699) (lf 88521223397525)) (node (lf 1324083581899038726) (lf 14027448519) (lf 3547567) (lf 1324083581899038726))) (node (node (lf 13355901063) (lf 132504104607889) (lf 69825498701911) (lf 3473761)) (node (lf 47830836371463) (lf 35738356244511) (lf 1908937) (lf 139649252048936)) (node (lf 18144022437905) (lf 13893181639) (lf 1007707) (lf 18144022437905)) (node (lf 101716705222823) (lf 62127843385361) (lf 3309863) (lf 101716705222823))) (node (node (lf 110512261111943) (lf 11437512784544503578662) (lf 140202833862863) (lf 3457393)) (node (lf 100615985488007) (lf 96114251522628260181950494) (lf 15906472108) (lf 131955757547606)) (node (lf 88521357631633) (lf 8560262142083443769540) (lf 141304358887647) (lf 88521357631633)) (node (lf 7315365933) (lf 1761367) (lf 3375413) (lf 7315365933))) (node (node (lf 87420906365063) (lf 12416639145) (lf 12986944728738600517664) (lf 3408255)) (node (lf 84122774184073) (lf 7084410014100092207262) (lf 13577312605488510992464) (lf 84122774184073)) (node (lf 123708011454617) (lf 14832771277) (lf 17248821441) (lf 123708011454617)) (node (lf 12819243183) (lf 122060220711062) (lf 3408193) (lf 12819243183)))) (node (node (node (lf 11074183301) (lf 106114751783081) (lf 122060556427418) (lf 3342667)) (node (lf 86321931657363) (lf 4362575901) (lf 15973810374) (lf 1277980)) (node (lf 8117414157133615939732) (lf 9445602264933327044768) (lf 679987) (lf 8117414157133615939732)) (node (lf 11342766215) (lf 16040714439) (lf 3211543) (lf 11342766215))) (node (node (lf 22541666164743) (lf 417811) (lf 69825498701855) (lf 3375461)) (node (lf 87421443301523) (lf 69823350956087) (lf 16175145129) (lf 139650191573046)) (node (lf 53330676293663) (lf 14430036103) (lf 208915397443676) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 123709085556937) (lf 3424553) (lf 8560118005452542083208))) (node (node (lf 110512261111941) (lf 93696104730988573316399126) (lf 140202699579599) (lf 3449251)) (node (lf 7895918115861830975622) (lf 106115691372719) (lf 1648379043718479918) (lf 139654083887216)) (node (lf 106113677910169) (lf 181425459019852) (lf 140754603065566) (lf 106113677910169)) (node (lf 15906250925) (lf 103366625961301253300994070) (lf 3506485) (lf 15906250925))) (node (node (lf 7674566190327676371080) (lf 12953526425) (lf 9445746397716005191888) (lf 3539327)) (node (lf 7969822190145161576596) (lf 1581121) (lf 13577312604388730732592) (lf 7969822190145161576596)) (node (lf 3020234789) (lf 15906611405) (lf 3187075) (lf 3020234789)) (node (lf 16040452263) (lf 48934106505241) (lf 3522881) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa370c2bd060d 0x18d2371c0b50176 0x1b9e2d286e58cbe 0xb3c374c5350a9d) (w 0xb9c0e646eb8a46 0x145c2a746ed85ba 0x17400446ef8a22 0x19a4320405580aa)) (q (w 0xf9428883de80bb 0x16842cc862307bf 0xff41ef43e581e6 0x117c1f745118872) (w 0x1bc633a862288bf 0x19d42f146f38c1a 0x96437bc5a10deb 0x1baa37cc23b01de))) (q (q (w 0x19a433346fb887e 0x14fc37fc6330dfb 0x134421284770e03 0x153c28c82588e07) (w 0x16442ca86790bd6 0xf82382c6270c52 0xd9a383c5130a3e 0x962384c457089a)) (q (w 0xfc2385c0b90476 0x19d4339470d8192 0x22388c6650e1f 0x2fe03780bf018a) (w 0x14fc062c6fd0ca5 0x25c124471389ee 0x144605585108e2b 0x40a356c2810d59)))) (q (q (q (w 0xb940e6471784f6 0x57c08142e585b6 0x1c6e20886ca8e33 0x19a42fb471d8d2e) (w 0x1ab613f86ac8e3f 0x198c30c47218a66 0x1c9633a86308e47 0x1ca623d87278ce6)) (q (w 0x176a395c5710901 0x198c2e4472d8cbe 0x1cc617485628e5f 0x14ca399c6f50bad) (w 0xbd413547358986 0x1ce639286228e6f 0x18e239dc19d0945 0x11ec2fe873d8c76))) (q (q (w 0x1c7c2ec43098612 0x106414381088e7f 0xa1e31984788213 0x1a4a20cc33907e5) (w 0x11e6356868f04fa 0x152a347c45507e1 0x1ab61ee86938a2e 0x17d23a0c2bf0a9d)) (q (w 0x5ac34d47438cea 0x2f62cf80bc8e8b 0x93a2cfc6f50be9 0x1d1e18185f90e5a) (w 0x7323a4c4bd0a65 0x1bb436a474b844a 0x1d603a81208e9b 0x16c23a7c6750ca1))))) (q (q (q (q (w 0x18bc30e45b18b2a 0x1d460e2835f0b9e 0xe3e1c783930d59 0xe4e0e2858d0ba1) (w 0x1b0c358816b0e2d 0x1bbc1ee45d18d3e 0x1c36230870c8d5b 0xdd61ac837506b5)) (q (w 0x73238bc6690bb1 0x1d0c339475385da 0x1b440bb86c28e87 0x1d5e11981c28eab) (w 0x4a23acc53b0a9d 0x173c0e2408d811a 0x1d3e3a786728eb7 0x67c0e0475d8a9a))) (q (q (w 0xcdc1b3475f8976 0x12ec1ae835b06f6 0x1d8e37783e08ec3 0x2208ac4270229) (w 0x7023b2c0cb0182 0xc1a3b3c4c10466 0x1cb433547698b3e 0xaac2a182490ed7)) (q (w 0x150a3b6c097084e 0xce4367476f884e 0x1dce20086cb0ee3 0x1dd610281310619) (w 0x9523bbc7110a81 0x1bd433247798b3e 0x1de63bc83068ef7 0x1df618384730a85)))) (q (q (q (w 0x178c33a85f50cca 0x14d415f852304ae 0x150c3bd82568eff 0x1dee29a82bf0a46) (w 0x1e0634b82790d71 0x143c36a82bf04ad 0xd2436984910ace 0x19140d881b3042a)) (q (w 0x163c2c985e30b7a 0x175c2ec85dd0b32 0x12bc0c1823b048e 0x17dc335877c8f07) (w 0x17642ed858f0b22 0x16642fa83068efb 0x153c07f86730262 0x91c12785130122))) (q (q (w 0x10bc36a85350efa 0x9ac1f882b30ab6 0x60c3c186b9019e 0x14a415086970d96) (w 0x1b4a3bec3f90322 0x15043618575098e 0x14741a484928f07 0x1b4c12381b3098e)) (q (w 0x1b2c2ba8183095e 0x16f42ed86430d86 0x199c335858f0b22 0x7d418b43498f06) (w 0x27c004478583f6 0x1e2607f87878142 0x5ac3c281a5019e 0xa4c15586c30d3e)))))) (q (q (q (q (q (w 0x69c1fc81910692 0x15ac36a43498a52 0x14d41a4478b8d86 0xe43be86970f16) (w 0xd263b987710d9e 0x148c15f876904ad 0x1e3614086b08efb 0xc1c38fc71f0ccd)) (q (w 0x24159808c8f1f 0x18402d854f00f2 0xfc407f8103085e 0x1bec35280c902be) (w 0x1d4203cc5350a46 0x109421182a90536 0x14fc2a084dd09b6 0x1664328866509ee))) (q (q (w 0x131c25580790ce6 0x14d42ba86d30766 0x1b2c1fc878b0d86 0x95c286854080f3) (w 0x16642c785e30cce 0xaf418385f50bee 0x1b4c35284c7027e 0x1dfc36a85670e1a)) (q (w 0x1ae411d80790542 0x1e34358819d0336 0xe40c883490d2e 0x1dc4367833d07f2) (w 0xa843bf40798ee6 0x23611d86c30daa 0x1ae41a4c1fb0ac2 0x9fc13c8281034a)))) (q (q (q (w 0x1dcc03c85330d2e 0x127424d80390322 0xd240d2407987f2 0x1e0413f82790502) (w 0x1a5c1fc81910a66 0x176433485bc8693 0x12b412381b10ee7 0x96a3bfc183042a)) (q (w 0x814051830d0b3e 0x24423981c30202 0x91c124854702fa 0x8ec1fc85d90cce) (w 0x86418644738542 0x40c0ae81310d12 0x96c15e80a30d4a 0x163c2f285f704ae))) (q (q (w 0x1dfc358806708e6 0x1e2c36982a1098e 0x14a41fc85490ace 0x24408044738476) (w 0x176c12d82490146 0x19ac2cc85910bc6 0x1e0611d87830cca 0x41404580a10011)) (q (w 0xaac34f85d102d6 0x14a40d380670f02 0x5ac34f408b85fe 0x174614982ab0f0a) (w 0x1e063c1876b048d 0x1ac40d281830ba2 0x1b5417f85350116 0xfe40c88473011a))))) (q (q (q (q (w 0x149435c823b0a52 0x1a5c1fd86cb0d72 0x284082408b87fa 0x3043b28055011b) (w 0x3fc04f80548143 0x5ac04fc0a10206 0xa8415586c30d3e 0x9ac05183e68143)) (q (w 0x1ba424782b30a36 0x164431186730c86 0x1e0c332866b0b32 0x148421b84c7095a) (w 0x15d43c586d30a6a 0x163c143447385fe 0x93c1ae85d9074e 0x10e408280910042))) (q (q (w 0x3043b286a500aa 0x84c3444055818e 0xacc03180910e8e 0x154135810301fe) (w 0x27c34f84270296 0x159c36a40558142 0x11ac263854f0da6 0x144c28c85430a82)) (q (w 0x19cc2ec8667048e 0x17d42fb85990b1e 0x197c2fc4063860e 0x6c4186809f8b7e) (w 0x159c36984ad042a 0x31c35282c50daa 0x4c403182b304d6 0x28423986c300aa)))) (q (q (q (w 0x22c0ce86b10306 0xfe40c8832f0a52 0xd2434b83fb0d96 0x126c24e807907fa) (w 0x107423140558072 0x18e0978129073a 0x1df203cc5970ce1 0x1922045c29f0296)) (q (w 0x28626f835f0e46 0x165433c86290d59 0x95c2f385eb0b22 0xa1e29282bf086e) (w 0xf7433c865f0c4d 0xa1c28c851f0e82 0x1842143c523086e 0x107631a83498cbe))) (q (q (w 0x1502231c47b069a 0x179a03cc5ed00f2 0x95c235c6790cbe 0x18441a644738a9e) (w 0x13434045e78b22 0x172c32e85828d5b 0x197c2df47238006 0x11d23c2c6550e8f)) (q (w 0x199c2a147018e02 0x1bfc2a1478d8b1e 0x11ec39285e28f23 0x4fc15e843904be) (w 0x166433285408e4b 0x1e5611d82468f27 0xf723cbc515091d 0x95a3ccc521086e))))))) (q (q (q (q (q (q (w 0x1e76291879b8476 0x10fc23d87270a9d 0xa3c17c4727858a 0x162a095c12f0256) (w 0x18ec314412f8b1a 0x6c22c5c5eb05f3 0x1e722c6c4ad0306 0xb3c239479d857e)) (q (w 0x1e7e29a8523087e 0xc6a3d0c6ff08f9 0x1e3c2a147a385b2 0x1e9e39f83068f4b) (w 0xecc23e47a98492 0xe5c26a83668f57 0x140a3d6c5090a0a 0x1e4423b44d589aa))) (q (q (w 0x1ebe13085608f23 0x77e28481df0a05 0xfa629983e90abd 0x2a411d82a10ef1) (w 0x69413e86b90d86 0x158415981fb04c2 0x64409d86cf07d2 0x11842af47798072)) (q (w 0x1de63bc86cf0d4a 0x1e6c3d8c58b07bd 0xbd435c85250162 0x157c2b0842f0566) (w 0x1de402a8191065e 0x1c2a3d9c49b093a 0x854185470b8a4a 0x67417186b10d86)))) (q (q (q (w 0x17d42f5870b0d72 0x188c31485990b2a 0x1a94159813b0a22 0xcbc3bc87b30ac2) (w 0x14123d9c49d0936 0xbdc0e486d309ae 0x1ed60fd827d036e 0x1ede28181df09ad)) (q (w 0x1ed429983510da6 0xe74232834106c6 0xe40fd81a50abe 0xd4428486d288cb) (w 0x1b4c3d681cc8f6b 0x73426a83668f5b 0x6dc29983510da6 0xe7422e83410f5a))) (q (q (w 0x69423282ef0abe 0xf5c01c846903f6 0x7d40db81a488bb 0x117622e8560836f) (w 0x1b4c0e6835103bd 0x98417685330826 0xf5c22e81a10ac2 0x1ecc24e849b08d2)) (q (w 0x127424d87790d2e 0x1c7c2a041df8d2e 0xbb6150830d04c3 0x8ec0a882a10ef9) (w 0x11962c5825a88bb 0x1356058823b07be 0x18523bcc521086e 0xd342e187ad8c76))))) (q (q (q (q (w 0x1ae422e86c28f67 0x1ee60c8819d04fa 0x1b4a2d5c5970b55 0x150426284c70a0a) (w 0x91c2ed85910cd6 0x1a7c0ac831d0526 0x8ec3cf876d0d4a 0x69435c81fb03ea)) (q (w 0x60c29a819104e6 0x131428247bb8d62 0x19ac1868541040a 0x176c2c785910bee) (w 0x1dfc12386d30bb2 0xfc22edc2a10306 0xf241a087bd88b6 0xd9c35282130d12))) (q (q (w 0x13141bc872705da 0x142428283a7072e 0x131c17647278a6a 0xfc436747bf842a) (w 0x18e423d842f086e 0x17f42818595074e 0x814176830d098a 0x144c3df86d30e4e)) (q (w 0x54415082650bb6 0x1ac43dd86c30506 0x14ac36a85350f72 0x127424d80390322) (w 0xa0e0ef869700aa 0x17e402784af0bcd 0xe9c1a8830d0d96 0xcbc2828503040a)))) (q (q (q (w 0x179e257834c8bb7 0xe9c365860f009e 0x199c28487b50b1e 0x13141768541040a) (w 0xcbc3df86d30bb6 0x8ec3be45db8542 0x176c358819d0d72 0x126c0c881510542)) (q (w 0x176e29a8055093a 0xc8418f82af05c9 0xab418d472782b2 0x1eee11281cd05ca) (w 0x1a9434f81590e4e 0x1ae411d879f0eda 0x14d40c8819d0336 0x12411b86888f7f))) (q (q (w 0x60c2c681af0da6 0x28c07941af840a 0xb640a7804904d6 0x8b411b81cd0d12) (w 0x1b2c1ee87708f83 0xecc236850f0a36 0x12b429f84ff091e 0x169c3e086d3098e)) (q (w 0x188c32086670caa 0x16642c785910b26 0x16ec2de85bf0b82 0x8140fa81a5035e) (w 0x60c01c8191065e 0xee423d41af8d62 0x1a94344843f08db 0x1a7c170813102da)))))) (q (q (q (q (q (w 0xa4c15583190642 0x14d431b866d0a82 0x5b403d80848c83 0xcdc1a8869f0e4e) (w 0x147434486cb0eda 0x123c10b803b009e 0x1704322858d0366 0x6440d086410b26)) (q (w 0x131c0c185350072 0xd463df86b1095a 0xac42c9c7270d49 0x7ec11d83190f3e) (w 0x69435c81c70396 0x1ecc0d943198322 0xe9c0278641895e 0x1b4c3da85090d96))) (q (q (w 0x60c0d7831906a2 0x64419787bf0d62 0x14d402a849d0072 0x126c29985db0d86) (w 0x77c34b82830daa 0xa0e0ac87ba83bf 0xc662c285830005 0x1414284837909ad)) (q (w 0xde626386cc86a3 0x193a2c2c04901e5 0x131428345db8726 0x14fa3d9c3a70ee3) (w 0x1b942df47bb86e2 0x17162cb85c48dcb 0xd322f6c5970bd9 0x13c3dfc3b30962)))) (q (q (q (w 0x1f0e2cb85e08f83 0x712391c7230389 0x145424645cb8b96 0x1f1e30d835e8f8b) (w 0x195a3e4c71f0a8d 0x13fc31b86578cb2 0x1f3621785648f97 0x19a42d147cf8566)) (q (w 0x1f4607a85d98bb2 0x196a3e9c2150b19 0x165e2ff84ff0b2e 0x169c309c6590c25) (w 0xecc1dc86868fab 0x1f6628c854e8faf 0x15f62bf857d0005 0x169c2bfc6590b81))) (q (q (w 0x1f7623283e28fb7 0x1f7e29280b10476 0x11da3f0c2e30ac1 0x17f42ca86390f9a) (w 0x58c18b47cd861a 0x169632f85a48fc7 0xaf412e47e58bf2 0x144c12a47e78a4a)) (q (w 0xae42ed425584ba 0x152c2a781f309be 0x1fa62ec824a84bb 0x14243da83970681) (w 0x60c32047b589e2 0x135629284d48c83 0x1fae1f1851f04b5 0x1faa28fc51f07c5))))) (q (q (q (q (w 0x1fae29285e30c46 0x1f9618687e501e5 0x1b4c3f6c4c70a81 0x159c15086650fdf) (w 0x1fac36a878b0b32 0x1f7c05887790a2e 0x19f417c85108ef3 0xacc17086e90d4a)) (q (w 0xf923efc4370a42 0x5b405186890092 0x1f7c18b826b0262 0x1e2c1398437035e) (w 0xa4c150869f0d86 0x1ac429f8541084e 0x77c3bc86b9033a 0x1a5c197819100aa))) (q (q (w 0x28c13541af898e 0xb843c5843707be 0x1de435c82ff04e6 0x1a940c8805503be) (w 0x1f7e19786970a22 0x1b0c0a8821505d9 0x19942cc86230fbe 0x1ae40ce86b1035e)) (q (w 0x64402a81df0ef2 0x6be2638697065e 0x1a9421782f50ac9 0x1664311851107ba) (w 0xa8410a830d0bea 0x14d436a878b02a2 0x12740d7850d0a2e 0x1de435c819d0d62)))) (q (q (q (w 0xcbc0c8805503be 0x14a413541af8d2e 0x1fc604c80f48fbf 0x1ba43f9c2b30fbd) (w 0x1fd636985670daa 0x11ec2a082050f65 0x17d43188665061a 0xf7c05187f48f67)) (q (w 0x1ecc2cc86230ce6 0xa8429a8521086e 0x159c36186d502a2 0x1ae40d786d30aea) (w 0x126c0c8832f0ef2 0x77c34b8055093a 0x170c0c181b2835f 0x1efc25886150b2a))) (q (q (w 0x1656365804f065e 0xcbc28383a70c81 0x12bc0d945078d96 0x28c3f946158306) (w 0x168c2fb80f3060e 0x13142a086670b1e 0x15d436182a1009e 0x19062b386d50a6a)) (q (w 0x17e42c885bf0c29 0x19042838205061a 0x544150845d0d72 0x15d42b386c30daa) (w 0x64402785950da6 0x1a5c02a849d0936 0x1b3c19c86cb03be 0x117436a4507835e)))))))) (q (q (q (q (q (q (q (w 0x16562ba85670d86 0x1a7c1598159062d 0x1db412b86a50526 0x148c3cf857b0f06) (w 0x152422e87b90a6a 0x1ae42ca823b08d2 0xc1a320c191033a 0x544150847b0f9e)) (q (w 0x81432086d50f16 0x17e431a865509fe 0x163c2c885e30cce 0x183430786110b32) (w 0x1ae42ca86d3098e 0x96a2c8c191033a 0x2a42ccc5990bc6 0x118423d86a50c62))) (q (q (w 0x1da43cd460d885e 0x143430685650566 0x18b2306c1510476 0xe4422481c50e5e) (w 0x13dc15e82b5082e 0x194c183847b08fa 0x199c2c785f70c66 0xbb42a082110416)) (q (w 0x1e2c0a882a10c1a 0x165436986cf0daa 0xddc093812085db 0x1c4043807d079a) (w 0x1e04149831705ca 0x1a7c0ac81c302fa 0x15ec3b686a50462 0x11743dc85350f3e)))) (q (q (q (w 0x12c34482ed0a92 0x12ac2c8834d0076 0x165436983b3098e 0x1ac40ce86b90476) (w 0xce419e86cb0a0e 0xcbc0ef81af0d9e 0x127424d819108d2 0x18a093c69700aa)) (q (w 0x95c12d82b30146 0x20e038808280c7 0x1dc20d7c5190a85 0x1ce423d41df840a) (w 0x1f5407942ed87be 0x112600b8008879b 0x11762f186750b75 0x141e36b82870d79))) (q (q (w 0x4ac03080bf00fd 0x64414386b880ff 0x1fc34540bf865e 0x52c0a986a70d42) (w 0x21203fc2ff027e 0x81410c868b00c2 0x1a2a03fc07f0616 0xa7c10c86a102d2)) (q (w 0x1fc098877d0616 0x1e742f186750bea 0x2fc35d823b057e 0xd041d08397073a) (w 0xcbc28385490072 0x8ec045407f8322 0x22e29287dc810b 0x1e1c05fc15501fd))))) (q (q (q (q (w 0x69403383408257 0x28c0fe83a10e32 0x19d42f287eb00c6 0x64433386650cd2) (w 0x57c2928039065e 0x1e1c0dc810480c7 0x174418b869f034a 0x18c3c182930556)) (q (w 0x1b0c35282b302be 0x644143879f08e6 0x14a42348039065e 0x14d4292823b0a4e) (w 0x15436786d5086e 0x8ec3cf4063824e 0x12ac1d9834c8373 0x19a4369803b0c1e))) (q (q (w 0x1b0c33385750e32 0x1a7c15580850f06 0x6e435280c90256 0x64436a86cb0a6a) (w 0x149c2948039065e 0x49c02a80630672 0xa8409f879080c7 0x18e03186b8810b)) (q (w 0x1a7c213814b0f49 0xacc09581b98542 0x4ae29485270d86 0xb8409585350da9) (w 0x91a095c0c70fbe 0x17240e241fd8f4e 0x176c26f45078cc6 0xb441c484f30b1f)))) (q (q (q (w 0x153c2a581d70536 0x19e429f854308ea 0x19d432f86650c62 0x14841ef86230c4e) (w 0x1b3c0ebc43f0a6a 0x13ce06780a3065e 0xa4c08280170249 0xb14361878302d6)) (q (w 0x197c33286790a9e 0xf7c31186270cea 0x1a7c36787870a42 0x1d942798421084e) (w 0x14d419780a3019e 0x112409144f3887e 0xbec147828b011e 0x1e1c07f810102d6))) (q (q (w 0x48e21084270d3e 0xbee15581350f21 0x1b0c34f83110f11 0x1f7c091808505f6) (w 0x10fc29a85270a52 0x1b54293852909e6 0x48e263853e810b 0x68409580850d49)) (q (w 0x49c02a803900c6 0x9fc14386c280c7 0x133c1548540810b 0x173c0e284df0257) (w 0x18bc16882cb0c92 0x18742a586e90cc6 0xd7c33286790c32 0x109421186750cbe)))))) (q (q (q (q (q (w 0xf7c0eb86230c4e 0x75e21f85210a6a 0x104414080670209 0xc46109830c850f) (w 0x1126031856b0d85 0x1504237851707b9 0x199431483070a8e 0x17ac33a863b0bea)) (q (w 0xacc26382570bc6 0x1f321eec5250aca 0x1a2434f8219084e 0x1b4a267c15d02aa) (w 0xcbc0c8823b07ba 0x18c2b38055093a 0x16321eec4490542 0xc342fc865f0b7e))) (q (q (w 0x1cda279c215027e 0x1ac427986a5018e 0x64435c86d3033a 0xf7429482a1024e) (w 0x1b3c22480630ace 0x150432c866c87bb 0x1dfc3e985190b82 0x133a279c4c70542)) (q (w 0x2e408186a50262 0x145c3c944cf8146 0x8ec267808b0fd6 0x1ac40ce80670d72) (w 0x1274197819109e6 0x1b3c36984c70542 0x156c1a084110a52 0xe422483dd073a)))) (q (q (q (w 0x18c2b3812700aa 0x1b843ef86b887bb 0x11ec31c863b0bfa 0x11842ad86a5027e) (w 0x1da2224c42f07da 0x28c3528255027e 0x159415983f10e1a 0x133e150840b0322)) (q (w 0x133c35c80cf07e1 0x1b4c36583b30892 0x1e2c150840b0ace 0x18c1ee83390a92) (w 0x18e0938055093a 0x694361807f0da9 0x4b4352407f8072 0x109c3c882fb0262))) (q (q (w 0x1b5434f84370a6a 0xab4145828d0d9e 0xa3614983a1073a 0x14d421381490f21) (w 0x1b5434f8689086e 0x76c0e180610d9e 0xa340e682af03c2 0xa0c17e41c38526)) (q (w 0x47c190831b051e 0x1c02141c78702d6 0xecc2638535084e 0x1b54369869f086e) (w 0xa0c146c6cf0d96 0x157c3db807f0386 0xd941ce8397085a 0x102c208834106c2))))) (q (q (q (q (w 0xe40d282810a66 0x154234849d0936 0x13e203fc063024e 0x1374104854b0e9e) (w 0x123c28d87988387 0x19d432f863f0c4e 0x1a92141c6730cf2 0x9ac05180c703ae)) (q (w 0x14d4141854f0566 0x148426384af0306 0x1b5436986b1086e 0x157c3db86cf0d96) (w 0xd841c2839d072e 0x14cc20584110682 0xe4197819d04f2 0x49c02a849d0936))) (q (q (w 0x9fc39341d780c6 0x1bec3a086a50d86 0xd9629084370a6a 0x61431386e307bd) (w 0xd9433c82830cbe 0xd7c30d865d0b06 0xf5c2a486b9051a 0x1c042128423086e)) (q (w 0x12c421b8535098e 0xe1436986cb0766 0x1ed41eb832f0682 0xf5c04285330822) (w 0x1ae401c832f0322 0xd4427986d2810b 0x102c299827f0d86 0x1b540c880850d9e)))) (q (q (q (w 0x7ec0cd85610d62 0x75c03f81c703ea 0x126c02a812700c6 0xd4436f4055893a) (w 0xa8411d81c70efe 0x1afc0d286b70d92 0x9e4140827f036e 0x64436e840f0a66)) (q (w 0x157c1ce834080c7 0x1fe29983e90822 0x1fc13c82810349 0xe4031856103f6) (w 0x6940fd856080c7 0x1ccc124407f8072 0xa84093c7e7010b 0x1b0c352823b0162))) (q (q (w 0x2e409341858d72 0x11e4346823b0542 0x952093c1850d22 0x2a410c830b0b3e) (w 0x1b1435386bb0d16 0x24409386990dae 0x4c40048081011e 0xd74243832906fa)) (q (w 0xd4438483bf0ec2 0xbdc03d81c9051e 0x1034226845901c6 0x158415981a70322) (w 0x6ec2af839d0682 0x6dc03f819b04fa 0x1b4401c849d0936 0x114c368407b80aa))))))) (q (q (q (q (q (q (w 0x15424e807b0abe 0x1b4203dc49d0f5e 0x157c1ce8341081a 0xe403d853307d2) (w 0x1b5402a849d0936 0x126c24e805500c6 0xa940a1830c80c7 0x1fe0aa828680f7)) (q (w 0x18c36a85690da1 0xb142a7406380aa 0x31c1354081888a 0x1474247408f84f2) (w 0x190c093c24b01c7 0x19ac300865f0bc2 0xcdc20941858ce2 0x1d7427c41d7867a))) (q (q (w 0xc8411586ec8507 0x1d3c27e42f78636 0x1406f43298a96 0x76c11c4365800e) (w 0xdf618f831b03f2 0xfba1cbc45107dd 0x12434343a18896 0xabc0e643dd809e)) (q (w 0x11642b143e9855a 0x4942148110885b 0x5c419081dd023a 0xdc01c826c8223) (w 0x7761cf84ee823b 0xc7c19082df07d1 0x7341f487a28893 0x11e6224822d0446)))) (q (q (q (w 0xca2267c65f0c85 0x8b417243298a6a 0x1212279c31b0642 0x10ac24344f988aa) (w 0x112c21484808a53 0x136419784a68ab7 0x158424c8268894f 0xd1c24a449985c6)) (q (w 0x73411584488b07 0xfcc24d826c8b1b 0x1964322449b819e 0x40c00c80fe8b23) (w 0x40e25985328033 0x7d418f45958ae6 0xc8411582e483eb 0xcbc251459f8636))) (q (q (w 0x7322e0c1910b7f 0x43414845c985b2 0xce01984a28523 0x31629f80c509fd) (w 0x312097c12f0005 0x7d413440c58a6a 0xbcc3a941f585be 0x173e0ff826885e7)) (q (w 0x17fa2e8c45307e1 0xedc27f45db8c02 0x178e29a85428bc3 0x17fe34482170da5) (w 0x72e0e381cb0561 0x1652158c4b70a65 0x1ddc3744601881e 0x125e24b855e8c1b))))) (q (q (q (q (w 0x202308c40d0e91 0xacc2b140818a6a 0x158a30dc51904b2 0x1ba2177c1cd05de) (w 0x15cc3084623888a 0x189e02b875e8c23 0x1f02314c5230e81 0x148404046358802)) (q (w 0x188e29086228103 0x167a31cc5230e09 0x110c1c7459f82c6 0x11ce2918472871f) (w 0x186a17dc42705f5 0x724088461b8a1a 0x16360b6858c8223 0xa320c5250e49))) (q (q (w 0x160400145898b12 0xe2c380028b03 0x7122c3c5c70389 0x17bc14441c58b9a) (w 0x171e30c835e8513 0xd7a2e6c61d06bd 0x18841ca435f8c3e 0x18ec2d443958cea)) (q (w 0x161e33085868b53 0x171a2c0c6630b01 0x19742da45c78cc6 0x17be32e86048b6b) (w 0xa302c65d0c11 0x19340e240038c9a 0x16263178588838b 0x16e22e6c62f0b99)))) (q (q (q (w 0x17cc2ce45b98be6 0xe3e290838e8b3b 0x1902088c2af0221 0x60c09345f38172) (w 0x18260c18494824f 0x186611f823d0e45 0x6d230ec05d091d 0x38c123461f809a)) (q (w 0x19c433587c3099e 0x60c25684c70a82 0xaf405c82588c43 0x19fc2f682588c5f) (w 0x6fc0ec818e8c77 0x189e0cf84bb0c4e 0x178610c84c70bc1 0xf7c1ea83330631))) (q (q (w 0x1e1427f464187c2 0x1241dc81b50c87 0x16442474645842e 0x188412385150bba) (w 0x19362638183095a 0x172232ac2e7063d 0xc8418d82210456 0x188428c864c8457)) (q (w 0x193620087aa8c43 0x1bf424785150a7d 0xecc1a7465980ba 0x197e05283188cbb) (w 0xd7a330c4330eb1 0x13da1d6c3ad0762 0x90c12c46638992 0x19a6170826a8ccf)))))) (q (q (q (q (q (w 0x1f2339c19504b5 0x153a038c07700e2 0xe4427b40778596 0xb2e056865e80fb) (w 0x96232fc04f01e5 0x14d43f646758152 0xb540e285f08d0f 0x161c2e942d5850a)) (q (w 0x4bc303421d843a 0x95a00ac015064e 0x138c284425783d6 0x11ec1c4854a8b0f) (w 0x74c2a043898876 0xae418341d389a6 0x181e3e285408ba7 0x74a345c3a90699))) (q (q (w 0x137a346c4d30f2e 0x10ec2a7464b8c96 0xa5e14b85d28d23 0x174e103820d0eb5) (w 0x107623d841d069d 0xb5a34cc4df0aa1 0x14f434c42d78be2 0x171c3a886490572)) (q (w 0x154c28685508c93 0xc2c2a9c7430aa3 0x1a862d580f28d33 0x1ade2d38613069d) (w 0x1af624785150a89 0x15bc11686ed0ac1 0x8dc0b1831c8adf 0x1afe23586fa82c7)))) (q (q (q (w 0x157a362c78f0bc5 0x1e42364c56709c6 0xa943d246d78a6a 0x98418346dd884e) (w 0x10ec21985cc84c3 0xc0e04f83028867 0x1a9236fc5230a99 0x3b2370c6d508c2)) (q (w 0x1f6c07946e38b52 0x8b411181cc8e0b 0x1c6619f83f28e13 0x1c962fa86f504b1) (w 0xc32397c5370a7d 0xcb41ac471f8e3e 0x7fc0d2473386ea 0xd5a39bc4a3093e))) (q (q (w 0xd5a00ec35b003a 0x14d42a54357865a 0x1d061cd84ee86b7 0xea41a5838b08f5) (w 0x1d2602080f28697 0x1d4e19184d10919 0x1d7605482bd04b1 0x12823afc32f07dd)) (q (w 0x1d862a4849f00c6 0xd023b2c2a10a81 0xe7601b839d07da 0x14ca1f6c4e30fc1) (w 0x1dde25e87718aea 0xa0e26385350505 0x15122b7c4e30add 0x324347454589a2))))) (q (q (q (q (w 0xc40194407880e 0x1de63e1824c8067 0xc613680310201 0x1ce623b873907c1) (w 0x1dfe21f853505f5 0x1ba429a878d0ced 0x9b23c0c4270556 0x15ac398478380aa)) (q (w 0x1e363d085468f13 0x15d41f643b98772 0x1e3e159878087db 0x1e4e24f80550941) (w 0x10e423d479d89b2 0x1484374479f827e 0x173e10085ce8f43 0x136c198838f0729))) (q (q (w 0x14ca1c7c70f0de2 0x1d3c27b43958826 0x1e8e1e2850a8e9f 0x1ce2158c40d0561) (w 0x1e96211843107a6 0x133432686ff0a8d 0xf1424246ff884a 0x1eae05883e28f4f)) (q (w 0x12023d7c2a10c41 0x16c04647b38aee 0x23604b80ee80b7 0x1ce23dac15101dd) (w 0xd5a39cc439026a 0xef42424357803a 0x1ee63e18646877b 0x9fc207817701fd)))) (q (q (q (w 0x1a3e202868e8f7f 0xc1a33ac23b0ce9 0x5ac07f47c18e4a 0x12dc1ba47cd84fe) (w 0x14d431443758672 0x9fc2bb85328c53 0xb3c33a47cf881e 0x5960b284848ceb)) (q (w 0xfca3eac33f0945 0x12923edc0350812 0xcc39947dd89b2 0x1f7e00284b70676) (w 0xc5a3f0c4370c51 0x4e418347e785ca 0x1ce03981208fd7 0x592090c2bf04b1))) (q (q (w 0x12e4299416588b2 0x1cdc3ed84a28fe7 0x15423edc4b70672 0xafc31c47298e52) (w 0x10e423b47f5886e 0x1fe60ce826c8fef 0x6fa1aec3c506b9 0x32c01847fb833a)) (q (w 0x1ff62da81988063 0x96a3ffc2a1060d 0x11bc23948018e0e 0xafc29a877d0ef6) (w 0x1df60fc84ee88e7 0xd7a3a5c21f0e95 0x1d42401c373082e 0xd9a402c2c9059a))))))))) (q (q (q (q (q (q (q (q (w 0xeee1dd83bf877e 0x2c4292870704b1 0x232403c6f10dea 0x186412448098266) (w 0x14d4155876e8c33 0xed409e847a8edf 0x20360ce82689017 0xc6a349c69307c1)) (q (w 0x10dc2a5480f82be 0x57c3f348118a6a 0x204e0a080f48fcf 0x2056250839f0681) (w 0x10b23fbc13b0fed 0x138c3b048178ad2 0x206e20785329033 0x121a407c27b101d))) (q (q (w 0x145c3cc43998732 0x20621c3c389070e 0x1dd424347998966 0x32405f47758f46) (w 0xdd62048374817f 0x1782317c5250c5d 0x14943d545e18956 0x189e00286268f47)) (q (w 0x1a3236ec14b0db9 0x110c1c7468d83a2 0x1eae2928800871f 0x1b2349c5210d25) (w 0x2042035c06b000a 0x15c313406d8a42 0xe3e1d5838e80af 0x861ac80210e65)))) (q (q (q (w 0x189e14d82a90439 0xf761ee86ad0d29 0x115e27484570abd 0x1eaa34ac1890495) (w 0xf8a356c6f50de2 0x1e323d5c3d5014e 0x3c2400c3b3098e 0x196431948118162)) (q (w 0x111a40cc4c70c9a 0x1232223c5c70c5a 0x123628d83230992 0x90e05a824304b5) (w 0x1b620f8c1f109c1 0x1aaa264c43f0872 0x132626486a7086e 0x52634281490d35))) (q (q (w 0x52409a813d0d05 0x9d613a87f88293 0x11ce11d82a108e5 0x120a1ccc3990901) (w 0x10b22e3c3c10856 0x174093462d85d2 0x8ec3928304824f 0x1d42353c2bf0a46)) (q (w 0x124424783710996 0xe8619c83a086e3 0x132e29d84410a95 0x1d42305c60b0669) (w 0xc1236cc4410886 0x11da392c6710bb6 0x1d421b5c47b06d6 0xb143f5481d8752))))) (q (q (q (q (w 0x1f6628987d88fd7 0x154426c84b90f25 0x1a5a40fc2c5087e 0x65a410c6cf0816) (w 0x9d2411c5890b6e 0x60c3584275819e 0x1f6440f81fd104b 0x207e09f843f058a)) (q (w 0x1b3a413c0550381 0x176c183427584ea 0x4fc162881f0cfe 0x13f61d984fc903f) (w 0x92a414c12f06bd 0x6c0de482b8306 0x50434d401b8382 0x25c34f4137826e))) (q (q (w 0x2f62c080bc905b 0x1f1a0cfc19f0fa9 0x19e23eac4350862 0x2c412c46798e8e) (w 0x6d23a3c23b0a4a 0x181419a482f8306 0x15ac2b043358f8e 0x20c606180fe8c0b)) (q (w 0x8ec0da8773048d 0x2c435648338306 0x20de05883de906b 0xf82305c12f0c15) (w 0x1cfc1824839816a 0x10b617a842c8e7f 0x1d1a41dc04f0369 0x18ec2a847698ed2)))) (q (q (q (w 0x2c415f87f50e0e 0x18ea3fac43707fa 0x18a431c863b8e0e 0x20f629082bf0162) (w 0x6d241fc183048d 0x1fb204fc30d013e 0xb2c2e547258e4a 0x20de21b88369083)) (q (w 0x874421c23d048d 0xdbc23e421d8c4e 0xd3a1d7c3af069e 0x65418c4627809e) (w 0x105c29f48458b96 0x108c1d648478a6e 0x1502424c47708f6 0x1d4429cc5390536))) (q (q (w 0x1ffe0a887fe9097 0x21360cb85070b65 0x213e16182b90eb5 0x18ba428c4230ea1) (w 0x18be21c80b90e0e 0x1e6a429c0bb0631 0x15020d4c3050352 0x7a40cc485589a6)) (q (w 0xd9a0ccc1b3036a 0x6d242bc4290856 0x64425140498092 0x60c14f824e90b3) (w 0xa740c3824e90b7 0x2156151885490bb 0x9aa42fc7fd0b95 0x662138c27105c6)))))) (q (q (q (q (q (w 0x14f403b48618b66 0x14f629d835e80ef 0x82610782090b95 0x172a421c29b1085) (w 0x158a15bc2b70582 0x84c340486385c6 0x199e05a86668d03 0x1d6a044c0890179)) (q (w 0xb1c22340bd8576 0x1422163c8050ea2 0x894376444789b2 0xc5a402c31b0642) (w 0x57c3a2474b8e96 0x151e15085468e8b 0x1d6a28cc519048d 0xf8a432c295053a))) (q (q (w 0x1a0a433c0bb0666 0x1a12434c15502ba 0x5a6434869b02d2 0x1252342c0610209) (w 0xf40794495898e 0x1a6e0558808807b 0xbae17882eb0399 0x1422086c10d0e95)) (q (w 0x91a178c3c50982 0x1e6a260c29d030e 0x7c627081f10576 0x199c270c1ef032d) (w 0x894172474b8486 0x203e4078321044b 0x91a2e4c2df0b91 0x15e423c41d583aa)))) (q (q (q (w 0x4361f4810c90d3 0x15e62bc82330e4d 0x21ae00d818f0379 0x3fa436c21f07d1) (w 0x128a0b0c0c702c2 0x128240ac4b9102a 0x474251486f83ba 0x103439a4871902a)) (q (w 0x146028807090e7 0x1c625f85730a65 0x1d823e2c7c50245 0x205243ac4b909d6) (w 0x176c32d405380a6 0x146113805090ef 0x76440a8005031d 0xc2a113c1bf0382))) (q (q (w 0x14541b8487790ee 0x1456014882286e3 0x21c235bc6b701e5 0x14c1134871833a) (w 0x89e27a876480a7 0x2052414c3331051 0x9dc3fc4879833a 0x21f62ec80ee90f7)) (q (w 0xb5243fc2f304d1 0x10343d3488183de 0x12e413b88708f4f 0xbd617a808e90e3) (w 0x220e1eb834310e1 0x1c9a440c2a91101 0xfa4402486d90da 0x5ac1f48320910b))))) (q (q (q (q (w 0x22160b58884910f 0xc7a3eac5b50fa9 0xb9e44282e7043e 0x63a42cc85904b5) (w 0xd4c0e048858036 0x1fca444c19d0e76 0x5ac17347f384fa 0x1f7619787dc85cf)) (q (w 0x1c8a2cbc5970609 0x482391c2b50576 0x4f423641218476 0x2f615a80bc9117) (w 0xe3e1c7865109ed 0xc6a446c40f0909 0x5643938225844a 0x59c1128320911f))) (q (q (w 0x119623283e0844b 0x1612448c6e50369 0xf242854585829e 0x6d42da82089127) (w 0x139425242098332 0x225e2ec80f0912b 0xa4618e82910e11 0x153c26e84db06e1)) (q (w 0x128a1b8c0770aa2 0x21bc2514035806a 0x22662ec824e90df 0x1f6244ac3371129) (w 0x6443ee489b8e86 0x227601f80f28fbb 0xa416087fd056d 0xc2c3e981b5053a)))) (q (q (q (w 0x8542ed85c5061a 0x91a14ec4ad0306 0x1c3c3ec42b782fe 0x1f6644d87a88583) (w 0x8ec15f873f0491 0xe8620183a08ffb 0x52201c4b51129 0x1484265401586de)) (q (w 0x1236255848c8997 0x90a2b8c5710c59 0x149433342438a4a 0x48629181208c5b) (w 0x1fda333c5730f4d 0xff441b47a787fa 0x20de0b888688fef 0xb9a433c52510cd))) (q (q (w 0x10fc44542e784f6 0x203e0af880e90d3 0x432444c4bb1111 0x43a5410d82b2) (w 0x119629284648e97 0x14240cc4ab1031 0x9ec407405182ae 0x1fd629187f484f7)) (q (w 0x20423a5c5250e95 0x1044299480f809e 0x206e140881a9023 0xc1a445c14301dd) (w 0x17b409047d98fb2 0x21fe0ce887e912b 0x8fc053887d0495 0xe261c4825c847f))))))) (q (q (q (q (q (q (w 0x217412781890c31 0x49e38b81268c33 0x1cea42ec38b0c15 0x21e625c8879006e) (w 0x73216bc1c505ad 0xd04252487d83ee 0x226e3a1830c894b 0x98c175818b0ff5)) (q (w 0x35e06b80d10012 0x1d6a0c5c1e10399 0x1f1a0f0c299054e 0xf8432083d3091a) (w 0xf7c25386928533 0x1a4a153c6f10e1e 0x1c3c3fb86ad0fba 0xbae21b80b10de2))) (q (q (w 0x129e15e81390ed1 0x20a20f8c64f03e1 0xd3e1a7834d0646 0x1a4c320838d0c95) (w 0x182a1c6c52107be 0x1604430402b8056 0x1bc08580088c17 0x2272037c11f024a)) (q (w 0x7cc377411f815e 0x14841c6869307c2 0x192e01783de871b 0x1ab625784ad0d99) (w 0xe32377c5210ec5 0x189a1c6c6f10e1e 0xae42e946278962 0xd9a3b1c30d060e)))) (q (q (q (w 0x10d401547dd8786 0xf82015c3e107c6 0x166c04e47f787a6 0x2dc320459b8afa) (w 0xf5441c40b78632 0x2241ea83e09053 0x64c3cd40898b36 0x2ec3394839859a)) (q (w 0x60c071883e8ce7 0x22762e4826a90c3 0x25604a809b0b11 0x78204dc773049d) (w 0x1cfc41f4095812a 0x1cfe11d883e83c3 0x1c5c37887070491 0x227e07785a30b42))) (q (q (w 0xb3c05c87b10e15 0x1bd4378862e8f63 0x71c0e482fc8c5f 0x20242ec882a85fb) (w 0x1bc43834809812e 0x1a6c05585a11012 0x202644c80f48d37 0xd3244cc29f012e)) (q (w 0x11143d8434d879a 0x1ec6055889e879b 0x203a042c0850e8d 0x60c44c47e98fd2) (w 0x8d40e048998286 0xc2e103830a9143 0x18ee31c863b0ddd 0xc2a377c2cf0172))))) (q (q (q (q (w 0x20a42cd430b8586 0xc1c10880bc8b37 0x2cc05b4211861a 0xc9432e40b38c82) (w 0x7cc26f4047808e 0xcc414c40b78a96 0x2d605a88528533 0xf6e19783db10b1)) (q (w 0x482046c0b10119 0x2642c444df8162 0x2ac09980f28a97 0x12610b804890a7) (w 0xf7a3f1c2310fc5 0x25441f42998532 0x224423d40959056 0xa7431e4859809a))) (q (q (w 0x216214ec13f0f3e 0xed60a98213076a 0x97612e853b0c91 0x174c427823d03f9) (w 0xc2c12e423d841a 0xc8c19885db0e1e 0x1074231863d0c62 0x97621b84af08f6)) (q (w 0x1bba1b8c75906e1 0xa54123441d888a 0x208c2d981890a0e 0x96405d84c1032e) (w 0x17b43e1879b0c5a 0x12ec25141978476 0x102c1f942958672 0x14cc13185628977)))) (q (q (q (w 0x1eca131c40508a6 0x9cc334453b82e2 0x127a316c0d90ba7 0x9cc3b84669896e) (w 0x109c15587908ddf 0x1dc60c988448eb3 0x1c3c33882270a99 0x9243fe85d70f86)) (q (w 0x1ece29185350476 0x20023fec76f0da1 0x1c443434801884e 0x4741a048458102) (w 0x128c13684e507d6 0xb2c12d411d8942 0x8ec04980990ee2 0x127c01c81a490b3))) (q (q (w 0x148c33a41a58942 0x1a2402586ca8ceb 0x1ec604b87b08097 0x13c30a81e90369) (w 0x11441de48918306 0x10ec26d8550877b 0x35606a80088877 0x3c07740db81b6)) (q (w 0xa8c04f400f81e6 0xada04fc151041a 0x166c04442b78552 0xafc29a87248113) (w 0xec61d8866288a3 0xecc14f82150611 0x1e6413886d30d86 0x10e409a877f0daa)))))) (q (q (q (q (q (w 0x1fe4358826b0566 0x208438e83f904f2 0x4d620786d101ca 0xa7c0a584370fb1) (w 0x174c17a86c30daa 0x208436881350d4a 0x9ac15980e5081e 0x16543fe413584f2)) (q (w 0x15fc33887d30da6 0x1b5442d85dd0f86 0x6442e982f50d86 0x4d43fc86b104da) (w 0xa7c40f421584f2 0x19c42898778853f 0x10fc155876f0f02 0xc263d786d285eb))) (q (q (w 0x9c4289c7990d86 0x166e15586208aa3 0xbd436885950da6 0x85435285510daa) (w 0x1e1c34f81350306 0x1fe415981a30d62 0x24413c826b04da 0x9343b58686826b)) (q (w 0x126436142158556 0x9e436a87af0f16 0x12e435884b30da6 0x1474267848e849b) (w 0xaac3f682150cd6 0x1b0a10ac535098e 0x93214fc6d1053e 0x1b4c3588183042a)))) (q (q (q (w 0x24425484b30972 0x4d406587870d3e 0x60c256821485eb 0x16542ba829e842b) (w 0xc2210ac2150da6 0x1b543c5829f8f32 0x14cc3fd86b1042a 0x2434f801f05ea)) (q (w 0x3e407b86a50f0e 0x4d406380cb0182 0x1ac207bc2790122 0x1d843d78559101a) (w 0x1b4c12685330f16 0x3e613c86d50f32 0x3e4208840b10e1 0x8561f4869e826b))) (q (q (w 0x196407d831b084e 0x1b0c329827105c6 0x60c26387af09ee 0x149c3b084d90b9e) (w 0x12c420786d10766 0x3e438e81350d62 0x1b543cc86d301ca 0xa74361424d84f2)) (q (w 0x94406386a50932 0x1ac214ec6b107f2 0x9c436142f58f5e 0x934296829d05ea) (w 0x208436883b3026a 0x1b4c07c840f0e3a 0x9e407286d50f32 0x3f402c868881f3))))) (q (q (q (q (w 0x172a09ac131027a 0x2cc03b837105a2 0x18c402e86f10e1e 0x148409a847b0c66) (w 0x1de00583b3086e 0x16340b5806901f9 0x1a9403b877f0d3e 0x73c13685d30346)) (q (w 0x9e444e81c70392 0x1b4c25480f901ee 0x60c25b86cb0966 0x20841fc84b90d62) (w 0x1a620786d101ca 0x18c42c688690d11 0xb7c3bf82a70d3e 0xfe413c826705b2))) (q (q (w 0x1b4421b84b30da6 0x39441080f9081e 0x1a406386a50146 0x6841f4828c80ef) (w 0x3ec03b831b04d2 0x102c20786d100d2 0x3e42a4827907f2 0x492034c4b3096e)) (q (w 0x7d4004801707d2 0x5ac21080c1020a 0xfec14687010f9a 0x1b2c2a484370766) (w 0x12cc36984c7096e 0x3dc01880f90a6a 0x1a413c849b0d9e 0x1a7c08885c8802f)))) (q (q (q (w 0x30414982ab0636 0x1d543df81610c42 0x9e403480170da2 0x1ac425986d301ee) (w 0x21a200bc6c30972 0x16434485ff0f96 0xfec146816b020a 0x30436786a50012)) (q (w 0x152406780c70196 0x1b2c36983b3098e 0x17fc21380c48063 0x3fc3e681730d3e) (w 0x1b4426383b30062 0x1b0c00b852d0aee 0x12a407c80f704f2 0x12e435884b30da6))) (q (q (w 0x1ac43d784b70d96 0x5e25984b90da6 0xec40e1829b10a1 0x12b4343853f0256) (w 0x19ec35886fd0cae 0x1b41c2873b0cee 0x173c27781dd098e 0x148429a879309b2)) (q (w 0x33c06386cf0992 0x13c400b854904f2 0x5ac041403181f2 0x1b0c10285ff113a) (w 0x1ebc25683a50506 0x136427787410566 0x5c13c879304d6 0x21ec358852109e2)))))))) (q (q (q (q (q (q (q (w 0x16601880f90a92 0x164034c1a104d9 0xd6a02cc2790062 0x1dbc332870f0f3a) (w 0x148400b80590d3e 0x12ea02cc0f9086e 0xc402c86cf0f06 0x9d4358403184f2)) (q (w 0x1a9415087af108a 0x103c3e781610d86 0x3dc13c80310da2 0x6e2018c01701f2) (w 0x23c07f82b302aa 0xa8440f86a5018e 0x5c07b86ef0d86 0x180436880f90a6a))) (q (q (w 0x16613c80310da6 0x171407e803b0c29 0x1b741da867f02d2 0xacc0c184af00da) (w 0x47413584d90322 0x14d400b80f70f26 0x208421b871d07f2 0x10443fc86b101ca)) (q (w 0x1b44150881f00b2 0x9e401886d30c02 0x1e3c34f401781f2 0x2274116888704d6) (w 0x1a400b86c30aea 0x16441084370a42 0x180436880f901ca 0x5e13c80310da6)))) (q (q (q (w 0x207a034c57508f1 0x1a436180778542 0x3ec352877f0d3e 0x1641fc8017018e) (w 0xc436986010da2 0x6d200bc27901f2 0xc6109804d0606 0xc6a02cc5690859)) (q (w 0x1b0c139817107d2 0x1a6c369869f0f5e 0x158421784e309d6 0x1a942b486970ac6) (w 0x1422034c01700b2 0x12cc27183cb045e 0x4e401886d30d12 0xbcc36182a10f5e))) (q (q (w 0x5c34b82b305c6 0x1a940c184af0ad2 0x1a5c1ff806900b2 0xd0c43886b1002e) (w 0x9cc289405987ae 0x1ac400b84130a66 0x5b434f406990e2 0x1b0c13984988107)) (q (w 0x1a425986d30f5e 0xf5c1a188710d62 0x1ebc43886b080d3 0x1a42b3878b0da6) (w 0x1641eb83430a92 0x2ac09d86a080b3 0xb8437486a50cfe 0x1a621b85210566))))) (q (q (q (q (w 0x7cc14287530ea1 0x20fc15b851b07a6 0xf84349854f0662 0x1bc438783df0e0e) (w 0x16f42dd871700ba 0x9ac0c880a30c2a 0xffc139806904d2 0x13c29a84370a42)) (q (w 0x1a625780170d2e 0x136411e884f0d31 0x108c1d487930b9a 0x1b4c3c8825d0966) (w 0x1ebc150809f0e06 0x60c03486c302a2 0x14d4358804f095e 0xffc1eb834310e2))) (q (q (w 0x10dc29080170d2e 0x188a034c0590daa 0x81435281b50cf2 0xc6c22482b305c2) (w 0xa4c155869f02e2 0xc42047c1830c42 0x10bc1ad40b3829a 0xf2c281848309b2)) (q (w 0x1a940ad80b30d12 0x178c04084c50842 0x1bf438785fb10c2 0x16ec2bf871700ba) (w 0x1b4c15085210b7a 0x133c43040c18f5e 0x1d94338866b0f86 0x1a241e5850b098a)))) (q (q (q (w 0x3040da82050426 0x1b4c15085350306 0x1b4c25985730f5e 0x1a7a060c6970f5e) (w 0x30634b80c11132 0x25c155809b0c29 0x165408e869f0322 0x23c36984b3106e)) (q (w 0x30436182730aee 0x1b541ff83430306 0x5c34b804f00b2 0x16625780690da2) (w 0x1a613b84b90ff5 0x16602c88830d61 0x212038c40500e1 0x12fc3ab40858476))) (q (q (w 0x26e25e8810811f 0x1d7a060c2a10609 0x15d404d40c7885e 0x814141409b84fe) (w 0x33e43b84fc8197 0x1cba03ec07d0ea1 0x38c34a40f78846 0x38e0c4871700ba)) (q (w 0x3e62bb827d10e5 0x120207dc16709f1 0x10141f740fd86ee 0xa843e0411188a6) (w 0x7fc27741258476 0x146209ac4a3093e 0x4f609582a9030e 0xf8a0aac1770e55)))))) (q (q (q (q (q (w 0x16120b0c50d0a2e 0x24c2c041698152 0x121c22683be82e7 0x10342b484810732) (w 0x12dc19b83568313 0x1bf40d7883e8343 0x1f5441441a38e2e 0x60c11f41af8e96)) (q (w 0x1c140da41b98126 0x7d6212847c8393 0x3ca116c23b0fd1 0x8be05887950bb2) (w 0x7f2110c22107d1 0xea417641fd8542 0x814190423d886a 0x127c1d183ee847f))) (q (q (w 0xe7c1d183f4849b 0x10401680f284bb 0xd601a8736805b 0x99e02787050c29) (w 0x93a138c33d072d 0x1dc213ac0970556 0xe2c19a42838536 0x2bc01e821a850b)) (q (w 0x1d6c28385890baa 0xf6186830703d6 0x51e15281470619 0x197a0f5c44b07e1) (w 0x15b42c3421b8802 0x98e13185d0851b 0x68214ec4370dad 0x19a409a83610736)))) (q (q (q (w 0x11ec373821a854f 0x20d42e083de85a3 0x51a16fc0b10de2 0x1c4409141478f92) (w 0x1582091c5350dd6 0x8040e642e186fa 0xbce069800885db 0xbb2181c339054d)) (q (w 0xa2c285850903c6 0xc162bb87f285db 0x1dc2188c4b30f25 0x195444342418482) (w 0x102439a433582d6 0xdde3ce806c86e3 0x40a1bec3b309ed 0x71c43541038aea))) (q (q (w 0xabc2738350872f 0x148431d439987d2 0x13cc11183e88753 0x12c410784fe8447) (w 0x10dc05883a88763 0x1124110822a876b 0x128401c81b68443 0x73c1204039893e)) (q (w 0xacc172825904aa 0x1140208318836f 0x90615f86de8457 0x11ea1fac1d910fd) (w 0x592209c43f0276 0x53c2364165878e 0x2de05b854e878f 0x1f2216c4450245))))) (q (q (q (q (w 0x14d43ac407d8416 0xa3e147887c8893 0x112e02e86fd0c0d 0x131c25584f70ca6) (w 0x126610084ee88fb 0x110c42783730b99 0xd6c2a685410a86 0x1f0c38786710996)) (q (w 0x110e29a85210bae 0xe1a0b9c09902e5 0x11ec38786f10a42 0x76c43e4387886e) (w 0xa0445041db8516 0x102c029406180c2 0x1fe2029c4b90822 0x44193441181b2))) (q (q (w 0x33e09f80ce8023 0x204a09fc1790779 0x108c40e449b812e 0xdae1b5847708f6) (w 0x12ee12c84e104b5 0x7ce3d081f306b5 0x1062047c27d011d 0x12fc030435b8812)) (q (w 0x12fe292867280c3 0x93220ec5210839 0x76c176424d867a 0x11e257804683b7) (w 0x8f20d0c3610341 0x55c037423d8662 0x51e152814680df 0xb420abc3fd05d5)))) (q (q (q (w 0xf641ed42d18802 0x65e292819685d7 0x2da146c56f0519 0x14f4327835f0882) (w 0x2043a187ea816f 0xbb611d82488103 0x1c520d8c2570361 0x9e430042578556)) (q (w 0xe2c0f782c687b3 0x1e8c3a3825b07c2 0x149411d86f50de2 0xa141f042c78162) (w 0xa1605885250f46 0x3f622a80fd09f1 0x98a1c5c6e30bbd 0x2032131c569080a))) (q (q (w 0xd9407080d704ee 0x5d434240d7800e 0x5d6257882e81c3 0x8b21b2c3a30f6d) (w 0x15a40b2422d87fe 0x10a420f4165881a 0x176c0d4410f821e 0x222408e41a98bda)) (q (w 0x18f41c343db833a 0x1e4a214c5a10b56 0x1a8432d444189c6 0x133e25e84408997) (w 0x18ba13dc86d04f5 0xeb40fa44e187f6 0x212421a843106be 0x7941c184d683eb))))))) (q (q (q (q (q (q (w 0x7ce21b81f283cb 0xe0e26380f70759 0x20f2198c3310d15 0x9621d6c3fd086e) (w 0x149437a86f10a3e 0x138e0ad852889af 0x1d4433f85db052d 0x1c7c42a42978c92)) (q (w 0xe1a106c2a3041a 0xa8e2fa85fd0e7a 0x6fc0ec801f031d 0x130c01080550382) (w 0x52c1528800803f 0x11d41b6853e8043 0x108c05041bf884a 0x17b42e281b08383))) (q (q (w 0x12d414641b18326 0xdbc3dd41d9878a 0x54e0a98306851b 0x6a63e181a90f29) (w 0x149405c85170e71 0x10e435c842705f6 0xa9635280170d3e 0x1b32111c2230e4d)) (q (w 0xbee38d827f0206 0x209a1b6c09b0da5 0x7c08282a7062a 0x26e261809b04fe) (w 0xac217dc36d05f5 0x9cc39b43158aee 0x12dc3ef82b10672 0xac6206857701f2)))) (q (q (q (w 0x62a1b6c27d06e1 0xd543b3808f03f6 0xc7c190828b03b6 0x15d413e82330e6a) (w 0x14d4306408f897a 0x1314367874d0a42 0xb9410084c90a0a 0xa2c15986ed039a)) (q (w 0x53c344418b8526 0x10dc36741cd8e52 0x1b520e6c2b3039a 0x1e6426441fb85d2) (w 0x1a943d8869e8517 0x7ec0a4828b0d9e 0x78c28284d9039a 0xe9c1e4818b055e))) (q (q (w 0xc7c190829303b6 0x1ddc2048575097a 0x1a240b486b08293 0x1ae440385a10d4a) (w 0xb7416d86cf0992 0x11220b4c2b305b2 0x1a2434f8437029e 0x1e6436a414f8d9e)) (q (w 0xc6c156814f0317 0x524384823702d2 0x1ddc2048575011e 0x55c2eb883e8293) (w 0x53e367823b0526 0x16840b185850d11 0x10740ab82b30d4a 0x53c21b80b10752))))) (q (q (q (q (w 0x133c36a414f8d9e 0x15d435886b9029e 0x524139808f097a 0x6d415b821c82c7) (w 0x16ac2e287c30b0a 0x6d6262889282d3 0x1e220b1c1630da5 0x1f6c0b141cd88c2)) (q (w 0x1b4c047814904e6 0x58e18983988293 0x76e12b85d90935 0x1b3a0a4c1490d95) (w 0x12f41fc86ef0fb6 0x1b2c04781e387fa 0xbec34b86d30292 0x5260c586d2811f))) (q (q (w 0x1ae413986110da1 0xd9a0fdc6d3011e 0x121c20d84bd06ca 0x199c2068575078a) (w 0x5041c58256843b 0x8dc344869f012e 0xdfc1ae850b0076 0x2c410e842b06f6)) (q (w 0xf14243823b097a 0xac4367840d0aea 0x23c34b81fb0da2 0x23e36582fb0da6) (w 0x2120fdc6bf0ce9 0x1a9404b82ab059e 0x1b540b881670d3e 0x1b52042c6d10d72)))) (q (q (q (w 0x23c04286b9029e 0x53e36584bd0aea 0x1b540ec84410da1 0x78c0a74167897a) (w 0x1b3c0b38549010a 0x1b2c3ed808f0d96 0x174c352414f8d62 0x1aaa0b3c0a30156)) (q (w 0x10dc21c815910c6 0x9d4383869f085e 0x168438b86f11056 0x60c09880ef0b46) (w 0x10a40f9858e83b3 0xfb436a852100da 0x1c3c4218707056e 0x168c2d087170de2))) (q (q (w 0x1a9434484390b0a 0x25c34f815902da 0x1b440c1816703b2 0xfe420486b10d9e) (w 0x53c13986ef0c22 0x1b2c25e85750262 0xbb435d414f811e 0x109c338829d0f86)) (q (w 0x25c15586d10ede 0x107435241678262 0x1ae434f815903b3 0x3e444481670d9e) (w 0x1cd41fc836d0466 0x53c047857504fa 0xbec34b818b0d96 0x113c087408f8da6)))))) (q (q (q (q (w 0x19d423586ea81f3 0x12d419c801c821f 0x3cc09b8682829f 0x1a7a055c0ab10a6) (w 0x24c00a4137884e 0x15d42b584ee802b 0xcfc01a871882cf 0xc2c432876283c7)) (q (w 0x8de00b8696843b 0x1a92145c26507e5 0x11342b140818102 0x1b3c04086d4853b) (w 0xfd403440818d2e 0x22241cf83530efa 0x9dc25c873b0942 0x156424c42ad833a))) (q (q (w 0x1284156839f0e6a 0x9dc25c82690e76 0x156429942ad833a 0xe7c43c849907d6) (w 0x9a439d84a10ff2 0x9a60ce82770972 0x9a202cc0590d95 0x1e22134c6b9055a)) (q (w 0x183c32e42ad885e 0x114192809901c6 0x190c02440e38956 0xbc31a4217842e) (w 0x16f430786150412 0x8260c1804f095a 0x121a157c33d08bd 0x1d3c03642d98786)))) (q (w 0xb7611b86b885b7 0x1b0a174c2730629 0x85a17dc26905ea 0x8843658689076e) (w 0x9cc2bb817105d2 0x131c256818305f6 0x9a435886b905ba 0x443)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(7,10330573015638421454853),(8,1459208065542299657),(10,3431418694817976328198),(11,1499289),(12,7969822190145161576581),(13,8560118009301034123397),(14,8560262142083443769477),(15,65289410679062856842936417),(16,4169401058205624705053),(21,465525886028393280825310219089605591900164),(22,84628054328765230532993031),(24,2109551357672841624852033526038545),(25,15570378887),(26,1044943977416294551),(28,1071984267079631025),(30,239478005787909949887104313097480914553539721615785988),(35,99136086609457797950414853),(36,89464680084040120937947153),(37,109960826658825),(40,6383334645262242160775),(41,977382285551911065),(42,13356032097),(43,110513268007047),(44,13423272023),(45,65288783422205409042309253),(46,3416421),(48,1085460430070161553),(49,13356032126),(52,100616656683144),(53,900812294652559497),(54,1720444884026662999),(55,66497856770734981748236422),(56,1085491219684327593),(57,66498484090639526938230929),(58,66498484090646673965162650),(59,69825498456095),(60,170982246285372),(61,1441187618107924505),(62,4103490942106170471159012912400285994743898156),(63,7416352313389977116820),(64,9371909846636329181244),(65,106113677795356),(66,76773910808485053791395865),(68,465525885967546052012436548276814153302020),(69,217903744076384856869003640854),(70,84628054391824421409234969),(71,12952928328),(74,11363419554677971460102),(77,5213208206967846991729346093318241),(79,257520847020764166044382339080),(80,4132570621552836050990),(85,5679465925228301922500462692737032),(89,11806208974137992618001),(90,1787976884513071108),(91,1010274529158647982460615901260),(94,1819489987813892140),(95,65289927187891423689253012),(96,175926223028272),(98,38387564223371075190915120),(99,118761684983879),(101,53499653522428949026373694),(103,2292184663456931848695686485114911),(106,968374535333134468),(107,574468861995449957293484982405),(109,118209782145156),(112,68010047175517984041107601),(113,34156139337730742714310661),(123,208914457829467),(124,123709756268701),(125,77379554463065167451660447),(126,77379554463065167250063519),(129,132505648242872),(132,1270082716897075218),(134,477902285929774019376542097563),(135,572008833413799961),(136,140202833797318),(138,85837312131222542831747084),(142,72846340898422691659702438),(143,84628054391816724827807751),(144,1396185707835744278),(145,4685981953163339948063),(146,4353724369459784974358),(147,1878060425221054484),(149,208915397484589),(151,224851335888900),(154,1144046262318383302),(155,10469777501),(158,208927879733293),(159,77379554463065167384551569),(163,3984911086824330600465),(164,1032304),(167,8892303539258976182405),(169,11806353092076257116177),(170,77077323035185857238147225),(171,124830150736471148349284377),(176,12618126937555850543126),(177,77380144830921024292200605),(178,1148541613527785617),(179,1157556509699743918),(180,39553137043572261252352956250976029167473257529352),(185,216055712751622),(186,1333105625097641992),(194,1715930838635675668),(196,1148541614803198112),(197,1974398),(203,130869429999520497954832424),(204,732949363141852782238491541510),(207,127557778612359),(208,118761216139465),(209,229254348898345),(210,1071984266878238888),(212,130870573697653068282650665),(215,56830784658965454553963387034158825491),(216,1072091741169988442425332670500),(218,77380144830925421465968749),(219,51511499814660149009438613842946048004),(220,3247018792682598375443),(223,114860939920710150283526221),(224,33854018563294276792975406),(225,2576168112700828905866535981408297),(226,220455974060076),(228,2109588490735310581555671108599816),(229,12685009052),(230,140202162528415),(233,208915396960301),(234,1387168612640768045),(235,1008925627435770008),(236,711638566019194935),(237,3246852152898846072840),(238,1144046262788087982),(239,8892402627796626415665),(240,2398355985747843350569),(241,8560262145930459152519),(242,1941645),(245,1013430327178879126),(248,1010252768457001430437692186679),(249,14093884494344469798959),(250,123323420617480157457473568),(253,572010482681241625),(254,292768063995281440),(260,1030000268418837646952169283609),(262,549474891687338016),(264,122113314206227216806109216),(266,106115557081116),(267,279807093712908614959100010513),(269,84628386370159656816549910),(270,14906410433261427040288),(272,1080987616164061238),(273,77380144655275689076056221),(274,77379554359467531004354719),(275,14020074997303655014449),(277,1787969185918369801),(278,26296830048973468054265876),(279,217903743264660553184804282376),(283,1499160),(286,29319698144468333557448726),(287,9445602263833815285809),(288,14093884496544365289527),(289,1396163716931960851),(294,127557846098127),(298,1396149973036613654),(299,169328146358297),(302,1076479072627450006),(304,4501491978483175751712),(305,1148545463429554359),(307,26599061440825081028878358),(308,16107511862),(312,123709555400911),(314,169327206834201),(317,77378373727303969908433049),(321,18438148089152129175011332),(322,56826322454573226293387794892552609798),(323,905316444572688532),(324,126941712344346214680379418),(325,7969961822626478743719),(326,208915397189701),(327,105015240130715),(328,633898145016045481902046699677),(330,118210990252198),(331,21103766295721079564062624819146227744),(332,59157582688701210109642512751053160452),(334,1153061707440677054),(335,17113292841),(337,97020982933966261701959712),(338,5829873772953237913687),(339,9372026980912867123398),(342,140200685854815),(343,140202229817551),(344,123709488177345),(347,169328146489385),(352,1860056471401119795),(355,68623342616574039148522515526821707801),(357,1787959290313760772),(360,240188780329932554224498057238),(362,38083524784862568542208030),(363,38083487868852574695555102),(364,77379554481080115515359377),(365,314470926191660845255535288400),(366,442392),(367,124830150587847412843733017),(368,5192928280497533648345992797618320),(370,106115691282591),(371,9445881489758484668569),(373,93700310737273760392863794),(374,169328817659924),(375,9445881505701738938527),(376,77380144857960215047700649),(377,968361341193601156),(378,11275214913),(379,77380661164111953577377937),(380,3514711),(381,131954281160758),(382,1144019320927789214),(385,9372026980912867238089),(386,123709555220649),(388,16106659881),(389,11806488200064071442464),(392,16175186017),(396,218254266122244),(404,314472437459624835183314337840),(408,812120101421584155593287475208),(410,77380661164109754017226905),(420,3449161),(421,7140220300586809573380627290947616),(422,2109588500407897883215809248149512),(423,446467747189851236042948206516780794970116),(424,9445818464106941120684),(427,8560262142083645120710),(429,14430052502),(431,224306412503116),(437,7139648369266013069698183092076576),(442,118211258949768),(443,1720502609527971927),(444,131954817998920),(446,111225344864161882050404425),(449,1837677562760536145),(451,1022644862607760086704482541600),(452,4259921471595942880634766381053451164476342304),(454,8376949636931509705140114309693444),(455,21103786617750205598338230519790690377),(457,224854020571180),(458,77379812753510446111588504),(459,8560118009301436801190),(462,122608969900183),(464,123709756727497),(468,38386863157014933818236950),(470,4685909891719199383577),(471,7140220300586809573379527779024904),(472,111225344855139287552073769),(474,38386973837479376075546649),(476,279807093454708266962828656657),(477,123709689569481),(478,77379554463065167384281233),(479,1013429776953229513),(483,106389641527148872540037137),(486,4685869359322888593439),(492,132506252140697),(493,72846340898413895499514025),(494,900803498021822473),(495,12617996333166656798742),(498,232759326963731751916120752136),(500,106115557081245),(513,132505044328614),(515,123709487833241),(520,968375087236718751),(521,106390158035979637335777305),(524,118761685852310),(526,572005537026596895),(532,84931724737819969954897952),(534,4685981952063492775967),(537,1824027674583752780),(541,14093884491595690663998),(544,140203907678305),(545,93394205533668618101293100),(547,9445818460806795624559),(549,1878060425221275708),(552,4685981937218273861680),(555,140754602959055),(558,2548009),(561,2109610787560398836092710112460808),(562,232759326963785807757710770198),(565,3137847),(566,106389641527148872540094481),(569,572010483352526886),(572,77380144655275690619568285),(574,4169459600602734035004),(582,1603343595321532489),(586,1603343596730744868),(587,1153061707977572551),(588,1144046262788145343),(594,71939646520204220505047174),(595,3210026235790281138201),(605,767611684758356772547232710662),(607,11437373169107428777991),(608,169329153163309),(613,13614093460758721642504),(618,28413003779752412666183705),(619,124824837894019089818902550),(623,11437553330685716389913),(624,124825169935414066059599903),(625,77379554463061318959358109),(643,216057927548972),(648,12618009843414641926169),(650,1697280620208058343428),(668,25502253115),(669,8302034753247350628509),(674,1711434934784729148),(675,208914457788481),(677,1823971594389831686),(681,1445725306757038142),(685,77379554476576516559077533),(696,140202833617055),(700,72846082535910471569236125),(702,213856219611140),(703,3481897),(705,107598382910840814178697225),(708,222652312633348),(709,2810167),(711,4132570614954423861292),(712,3481957),(713,9445602261634255134750),(714,132506252411064),(715,279807093712908628154984661040),(716,15237542059880044871702),(717,7583637533),(718,3350805),(719,9445602263833815277713),(722,3449113),(724,3514649),(725,3547417),(728,3514653),(730,3252519),(732,3350823),(735,15570616391),(738,3547433),(739,77380144799411770892746909),(741,217707194990636),(742,222657145061452),(748,2531609),(749,3547457),(752,1657386790178791441),(753,208915732856892),(755,99135164195684672269000712),(758,3547447),(759,3252549),(761,1967611635298214606485459403325471),(767,131951059410985),(770,140203706032318),(772,1603340847951675433),(773,6003850750531077164536586167173124),(776,132506252288184),(777,3481929),(778,1333105624627855368),(780,11363487116369298882566),(781,93701196901639459355156502),(782,1878060425221521444),(783,89464347903039054343864337),(784,7583793193),(787,812122821172600858687819816985),(788,1720444882952658999),(790,118210453495967),(796,12655038443398636167190),(800,8052963399303364421297108674592772),(802,279807093712985176152765308945),(805,103366625961301250414919687),(806,106389641527147772021833753),(811,3481969),(812,1878060425221472292),(816,14093884494344469831742),(820,15973556422),(826,1396185707164459033),(832,5608458752491461615640),(835,208915733028924),(838,1711563578450255917),(839,123709487833238),(840,115457101795695840645996606),(842,169328146284549),(851,4685765761687045406742),(854,131954817966121),(859,2109588500407897874208609993408520),(862,114861087431616193333002276),(866,4685887361626233339936),(868,17114734814),(876,38386900045993434027507756),(880,122609975935006),(882,2892073),(884,1720444884563509310),(885,1720444882952577055),(888,3383639),(889,2810185),(890,3383607),(891,2547993),(892,292180447927025247431390576660),(893,1720444883153903647),(894,3416445),(895,34155733419280881347199001),(896,36876222431866958167867472),(897,4501442454831938248736),(901,1396163717401862175),(902,1148536666664984729),(903,3383679),(905,36876406957862187805933648),(907,3416373),(909,14563876936),(910,14563213336),(912,9445777919610364362792),(913,19647369106213181461676036),(918,3449141),(920,1153061707239137439),(921,8560262138234951237764),(923,1044943977416294534),(926,3514721),(927,169328817659945),(929,3137857),(930,869283249036443676),(931,1396163717401862169),(932,84628054328761381772509191),(933,11438305431822816051219),(936,3320765255823988736044),(941,222105241501740),(942,93696104744499372198453273),(944,17114710248),(946,208915397443649),(948,26296534932603932728623129),(950,549492484208828441),(951,208915732897821),(952,17531453724441157293981700),(953,2531625),(954,3568467720956407339791542307979041972538581052),(957,38386789266441003673731110),(958,1144046262788145329),(960,4686004472810878517277),(962,3023145),(963,86321931657350),(965,17248010304),(966,32644576212324836968988704),(968,36875816589985437895327776),(969,15973810273),(971,1603349094557614116),(972,2089201),(973,1396180759832092710),(974,15570165857),(975,106389051190802268360810527),(976,1720444882952839230),(977,103366404595866019574505497),(978,35666890756857810747916310),(979,12986944727638752878617),(980,2398355985747843219476),(981,103367511405016790553796627),(982,3514697),(983,7583834153),(985,38387564029693199322112020),(986,84628386437726844896854036),(988,2924853),(990,986407080079646870),(992,292173496603584993957834391574),(993,3547445),(994,114861087454136391298678852),(995,217709342736460),(998,7969862720892540469396),(999,127558449897625),(1000,11400484171913575432200),(1003,900799097895395409),(1005,118210990358696),(1006,1013429776953229457),(1007,14497161351),(1008,14093884482798926438455),(1009,58337681405931763667296401),(1010,217897094172621145327458762760),(1011,58337607600936672474423449),(1013,11806488200064943775769),(1014,208915397484604),(1015,208923316404284),(1016,10330573015638421340165),(1017,140751985451177),(1018,38387453493357689371549721),(1019,103367511432040588549742614),(1020,101167352062102),(1023,1441205211435089945),(1025,1837528577726980174),(1026,77380661164111953577451680),(1028,26598581802957867438997512),(1029,106389051217824415410806801),(1031,693273021577906737622934560788),(1034,963880282762821766),(1035,140202833592479),(1036,34155733486834874147143705),(1037,1153049063056547993),(1040,14563328024),(1041,1697280620208058318852),(1042,1376293),(1045,169328146456596),(1046,10469187605),(1048,65289927187891973176590483),(1049,3837193013549020291080),(1052,11437553347727475466281),(1053,89464347903039054343864345),(1055,169328817618985),(1056,17531453733450004876681220),(1057,20670013476),(1059,208914457813083),(1061,114851937765476545377714220),(1062,2140029502325107515398),(1063,1819524072808636460),(1066,208915397091373),(1067,123709890871453),(1068,8052884171139521842743778692243477),(1069,1387144422109716500),(1070,3505205672211856277508),(1071,2140065532221906542598),(1075,103366404595866019775832071),(1079,1144046262318121126),(1082,17114194089),(1088,4648867771589668954142),(1090,70124486732195721007906981),(1093,84628054292730935486103572),(1094,9445746397715199426713),(1095,77378373745326615426228381),(1096,10920940906132629954585),(1098,1950128462002315286),(1099,11400484168065083408392),(1101,1724914395437727776),(1103,232759326963686715919847047188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562745,get4 s1562745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88434f859b0d61 0xd3a110c6d304d2 0x1f1a174c3fb0662 0x24c074822b047a) (w 0x9a435840e987f6 0x1b0a184c3090627 0xc2618486b904e6 0xc0e25b84090605)) (q (w 0xfc4197842f08c5 0x31c1a6431587e6 0x100418a80a305a2 0xbec36940c7809e) (w 0x14cc2ab830285a3 0x102419c879307de 0x1f4441542fb896e 0x185437284128607))) (q (q (w 0x9b417181910daa 0x13c1d983f904d6 0x18b4352835b0d96 0xc2418982dd0da6) (w 0x4ec18a426b8d72 0x1a941d98401009e 0x1ae4135862d0d96 0xd6c35682dd0da6)) (q (w 0x217a135c2d10626 0x99c0e481e9005e 0xecc200804f069a 0x28c36581c98306) (w 0x1ab4310829b0552 0x1b4c18982dd05f6 0x1a920f4c30904d6 0x9ac06c81e90276)))) (q (q (q (w 0xba20f4c2dd0d72 0x170c37e87ad01ee 0x16242db81990b7a 0x1b3c02780a7015e) (w 0x100407183b303d2 0x29e3698183098e 0xa620ccc1e90d9d 0x24c28782e90de6)) (q (w 0x49c237848f01ee 0x72402e86fd0cb2 0x13c1d981830412 0xaa420084c701c6) (w 0x29c0cc86210536 0x1e82053c6ad0da6 0x19dc1c1841305a6 0x60c09381850c66))) (q (q (w 0x7142f8839307fa 0x10dc26385350386 0x1884154829b0a42 0x8dc05386ca830b) (w 0x136c1c740a78d72 0x1d6c21284230b9a 0x148429a81c30e02 0xc9a0ccc3fb0766)) (q (w 0x17437e8495051a 0x189432581b2838b 0xfc05781c50b7a 0xa6c2e585ef0632) (w 0x188404c80930552 0x70c11b83fd030a 0x14843d784c70a6a 0xd0c0c18437095a))))) (q (q (q (q (w 0x1b3c35c86d3014e 0x20c18d40a783d2 0x188434482930556 0x1b543c5864505c6) (w 0x1ebc26382370d86 0x1b4c1848183095a 0xa9a041c0a70d72 0x1ac2053c4b703ba)) (q (w 0xf9a041c2690106 0x20c36840af868a 0x13640ef40838442 0x19c4221807b0eca) (w 0x1c5c3e1820d0bee 0xa8404b885b0286 0x164367407b8a6a 0x1654308840500b3))) (q (q (w 0xd9a0e1c083030b 0x1a020e2c55b0b8e 0x176c2d5830d01e6 0xe9c2f386ca8393) (w 0x19c42f1842108fe 0x5bc1ee81c90c2e 0xcbc1ce81c50262 0x16420284a3049a)) (q (w 0x15cc05186c30542 0x9cc13c80830966 0xd9a0e4c1c304ca 0x37c0efc0f909c6) (w 0xf142068403029e 0x37e00280070ae6 0x1a2425782c50061 0x8c0be86cb0d4a)))) (q (q (q (w 0xd9c20f8119022e 0x215c23f83c10656 0x364098816f00d6 0x13941ce8341038a) (w 0xa841fc84a10946 0x1406f86c30392 0x20c2598573034e 0x70c132827304f2)) (q (w 0x8dc05986888047 0x10842a186710bb6 0x1b0c150817b0902 0x1b1416286a48063) (w 0x11fc24284210262 0x128c1ce80310796 0xa8429a840501b2 0x20c25985730d86))) (q (q (w 0x1ec34f403180b2 0x53c36782370d86 0x8c01883c5081a 0x70c13c827304ca) (w 0x8e35c80830966 0x61401182770d61 0x20c0c586b90106 0xc60c580828047)) (q (w 0x34436182a10101 0x9cc13c80090a92 0x128c01b80d5006e 0x20c25980310046) (w 0x20c35c818504ca 0x61436840238da2 0x13143ba40318106 0x19c42f187650842)))))) (q (q (q (q (q (w 0xf1438b87c30bee 0x202035c2a10a6a 0x1ee150882d03be 0x1ac03d8825049d) (w 0x68436183c50542 0x10343cc84b3078a 0x1e6436a80830ae6 0x20c36883d900b2)) (q (w 0x1ae018827704e6 0xb142fa82c103f9 0x1a940c181390fd6 0x10bc15086b10daa) (w 0x98c1f8868f0d86 0x1b44011806b080a 0x9dc13980830966 0x8e35c82370062))) (q (q (w 0xe1c23b87030381 0x10dc290806d03e6 0x1cf4332870f0a6a 0x35c0c740318cde) (w 0xce41a9822900d2 0xf6c08e87f9006e 0x67429980530946 0x20c25986b904ee)) (q (w 0xa8444d806c806f 0x1b0c36a86cf02a2 0x1a240da876480d3 0x54429a82130062) (w 0x1b0c36a86cf0d62 0x23c38e8069040a 0x11a427883950686 0x1e4c26c8799006e)))) (q (q (q (w 0x12cc29983f90046 0x5e35c80170106 0x87408f854b049d 0x6e42ed85ab0f86) (w 0x54415081830cfe 0x1b0c35883fd00da 0x9cc11b86d50d9e 0x1e6401b86b9002e)) (q (w 0x12cc011879309b2 0xebc21940178106 0x27c10e830b06d6 0x1a22034c04f02a2) (w 0x1a940b6843f1016 0x1a4361862d08f2 0x17ec13a88430d3e 0x15fc38b87ad0e7a))) (q (q (w 0x60c0d985bd0b86 0x1ac436584af009e 0x4740c882370daa 0x8c29983f90812) (w 0x1e6401b84b30d72 0xa2a01bc0170106 0x15635c802300aa 0x8dc36a85530ffd)) (q (w 0xfc4137842f0566 0x1b5403b86a480d7 0x154361806b01b2 0x1ae401b82730a56) (w 0x8c3c984d90f32 0x5e00b80830966 0x1d441b5843d05ad 0x108c44887ff00d2))))) (q (q (q (q (w 0x17f431e8843084a 0x1c5c0d1857f0c26 0x168c2d385a90b56 0x13c04f81510542) (w 0xb43054037895e 0x15602784af0c2a 0x1ae31986770711 0x20c00b85750d85)) (q (w 0x168c2de805480f7 0x17ec03440818306 0x170c2bf87ad0e7a 0x1c5c421803700aa) (w 0x202404980990102 0x10040a884af0306 0x8c03d82a1009e 0x1b2c35c82370d62))) (q (q (w 0x15602c86b8806f 0x1dc02a84110d49 0x1ec35c802304ee 0x81400d4037806e) (w 0x1ffc3a187a08037 0x47c01e4055886e 0x16604c80930b12 0x3d444f80270c31)) (q (w 0xa5c151842900b2 0x15416182b9109e 0x2154211806b0e2e 0xff438180310f22) (w 0x8dc21b852102a2 0x9e15085350d9e 0x9c20c814f01b5 0xdc29387930a02)))) (q (q (q (w 0x8c25984f100f6 0x1b5404180170d72 0x5e04180170ace 0x1fda011c4050609) (w 0x87c0de40278862 0x6c40b440318336 0x1ee424a40378476 0x1f1202ac1831056)) (q (w 0x166263805d0dfa 0x1af2034c3ff101d 0xd3a035c4c70556 0x1bd43788613035e) (w 0x1adc2d085a70646 0x149411e87a501e6 0x1bdc25d407b8162 0x173407485b701de))) (q (q (w 0x2c411e823b0a4a 0x922040c04107fa 0x177c3a3825b1102 0x8ec05885250bd6) (w 0xe4c0fa803c8107 0x17d4123830d03a2 0x1bd438b85a90e7a 0x5441fe85e50bd6)) (q (w 0xf615080990126 0xe4c3b288030a85 0x10d437e86f102c2 0xf942d185a103a2) (w 0xbc079822f0fca 0xf412d88230052 0xa843b482bb056a 0x5441fe80b10a4a))))))) (q (q (q (q (q (q (w 0x69c04c80930476 0xbb2014c6c3002e 0x1ed42d187170542 0xff400b80b10052) (w 0x18c43cf40298d86 0x16a4041403d89c2 0x109c04b808d0f4e 0x10e4236408387fa)) (q (w 0x223c0b686a50d12 0x20c34f83e9100a 0x2012041c3fd05fe 0x2360988145042a) (w 0x3c3d581ef0a29 0x1d1c175825b01e6 0x17b42d586f105be 0x234041863d0c62))) (q (q (w 0x21d411d8343011e 0xa42b5827d072a 0x1b5407280b107fa 0xf5c23484b9034e) (w 0xdf2007c0170a4a 0x20e38e84c70956 0x15ac3f986370cae 0x2ce25c879309b2)) (q (w 0x4dc15282ad08e9 0x1a5c38e82e70766 0x15ac3f983f90166 0x65a059c7990da6) (w 0xf7a068c3010416 0x27206ac0bb0666 0x2762dc859d0e96 0x27432b81f109f5)))) (q (q (q (w 0x151c0a5866d01a2 0x149421284cd0f1a 0x92412380130bda 0x346150823b0f86) (w 0xd7c108814b0139 0x10d421880d10b9a 0x91c00985ed0bb6 0xa8411d87c30492)) (q (w 0x128426c8240813b 0x1dec33281910e1e 0x1a5a068c5350bc6 0x38434440d78502) (w 0x1ecc22880910432 0x152417f86d30af6 0xa8434b8017057e 0x1e1c05f40d981ae))) (q (q (w 0x1b4403b81370d4a 0x67c06880d90ae6 0x5c11d86cf1042 0x12e406b82a10d2e) (w 0x176c0a9868880ef 0x1f840c8867f00c2 0xa842b986d108e6 0x103c06c4061857e)) (q (w 0x5c03b80610af6 0x1862a4869705fe 0x14c368819108e5 0x5c03085331036) (w 0x18625c80d70d2e 0x1bc412480d50111 0x196c32887c3013a 0x11f40418077864a))))) (q (q (q (q (w 0x14941d984d90be6 0x1b443b081910042 0x14c1fc88210e3a 0x8ec0d385331036) (w 0x1b543cc86d3002e 0x35c150869700c2 0x4c2c440838972 0x92426080bd0176)) (q (w 0x1e6c12d8243048e 0x149411d85ed0f86 0x22629380828027 0xf423e807709ed) (w 0x8ec1d984ab0042 0x8629284c70542 0x57409b83b90d11 0x1f0415e86a500fe))) (q (q (w 0x40414380a30262 0x843658067003e 0x1e4c26c823b034e 0x131c04185690da2) (w 0x1b4c15086970112 0x35c03086d50f32 0x8600b85250972 0x4dc3448219028d)) (q (w 0x1a9403f815d0d3e 0x28c09887c1057a 0x19c00f8101050e 0x149401083fb0d96) (w 0x15a436880170476 0x1a5c04484c70106 0x1b543cc86d30542 0x2200fc0d700c2)))) (q (q (q (w 0x12ac15e80cf0036 0x1b2c35280c300c6 0x67c38683f107de 0x155c00f86cf05f6) (w 0x1b44044879309b2 0x1e6436980830ad2 0x5c34b80610daa 0x212a00dc0d70972)) (q (w 0x1e7416d401f8256 0x8626383b30956 0x1b2c01ec0670135 0x15d436980210e36) (w 0x2cc36a80d704f6 0x12e43e786d10d9e 0x18600d86c30d2e 0x1c6c365803d0e41))) (q (q (w 0x1f3c36881a70042 0xf636a84b90d86 0xf436980530205 0x19fc2f6825f0322) (w 0x1a9437580b9059e 0x2cc36a843700c2 0x1b4406b86cf0a4a 0x12e400d86c30f9e)) (q (w 0xf600b823b0d2e 0x67c00487871061 0xf425c840b00b6 0x1b0c34b80d702d6) (w 0x1c3c1bb403d8036 0x2cc36a876f0cca 0x1b4401e869f0d9e 0x12e400d86c30f9e)))))) (q (q (q (q (q (w 0x12ac38940538d2e 0x14d426386cb0766 0x1e2c17d84d90da6 0x102c39087930206) (w 0x1b4401e813700a6 0x69c34b86c30f9e 0x6e00d80d70972 0x7743be849d072d)) (q (w 0xfc2029c135007b 0x8fc0ba405b8186 0x41441f803b0526 0x191c04885c50f86) (w 0x1560c1849500aa 0x442030c0cd0011 0xf3a031c453092e 0x19e0aa888d0856))) (q (q (w 0x1de36887cf0d2d 0xc6c19082b30195 0x19a03fc6210526 0xfa418d82f70aba) (w 0x5dc207827f0aee 0xb843ee848680cf 0x1ac1598421053a 0x1bd42c8867104b2)) (q (w 0x20fc2eb85dd0f86 0x1a7c35282ab0172 0x115c27580670ae2 0x5dc26c807f0daa) (w 0x1ac420781830476 0x5c292857704fe 0xa6428d80ae80cf 0x17ac02e82f9091e)))) (q (q (q (w 0x10bc05c870b0bca 0x18142af86a50566 0x149419285770ae2 0xd141d44083802e) (w 0xf4c159863907ce 0x1d4418d86d9016a 0xa4c154829b0b96 0x1fc31084dd09b6)) (q (w 0x149403380830daa 0xc8c1928183098e 0x8ec358817700aa 0x9fc3658017081e) (w 0x10ac03940678aee 0x7dc1b38239051e 0xc8434f841505fa 0xaac14d87510636))) (q (q (w 0x137426d82930552 0x1b54291807f0c42 0x1b3c203827100c6 0x8ec02a832300ce) (w 0x103c0bb86b10d96 0x12a400b825104fe 0x1a5c2bb84b70966 0x12cc36986d10036)) (q (w 0xafc361405580ee 0x1aa2031c0170daa 0x158c22c86a30f5e 0x15a43cc86c3057a) (w 0x1b6a033c2b3002e 0x1b1c35987990f5e 0x6c02a806300ce 0x28410381e080c7))))) (q (q (q (q (w 0x153420b83730722 0x19fc2f185410c52 0x148c29a81a90ce2 0x524033c2a10476) (w 0x6c358801700c6 0x18603083f080c7 0x1b0c00d82f500c5 0x71c1a8405580aa)) (q (w 0x25201cc039034a 0x17b43e181b1097e 0xa0a031c1830476 0x9443ed40738552) (w 0x16c0304077802e 0x18622086d480b7 0x20ac04887cd0d3d 0x17b412c80a30f86))) (q (q (w 0x1fe358823b0a46 0x10fc167867f0f02 0x20e291840b0df6 0x4a40e5811b01fd) (w 0x71c0af87e70192 0x1df410180830d4a 0x1e4c12681670932 0x6c00b80550a66)) (q (w 0x152413f840b0206 0xaac3a283168107 0x1a8c044c6210526 0x1a1c36940958d52) (w 0x8ec12487c30ce2 0xc5c07f82930122 0x5c04a815f0192 0x9fc20581030036)))) (q (q (q (w 0x8ec41586b0812b 0x148c374867f0f86 0x3fc02d8091085e 0x26e0af80c90032) (w 0x102c00d82b30d4a 0x7a04ec01704fe 0x136c21184250dfa 0x13fc19480c50ca6)) (q (w 0x1b2a050c4c70a6a 0x1b4c10280a10766 0x64166805b085e 0x1a940af80c90136) (w 0x9443ed809d012a 0x9fc20581030036 0x12a402a80170a46 0x109c03f40198106))) (q (q (w 0x19fc167840b0036 0x5c02a80190df6 0x16c09186d280b7 0x102c0818019087e) (w 0x6602a801704fe 0xbdc10287d709fd 0x194c34e816b066a 0x188432c82930556)) (q (w 0x16e35783790306 0x1a7c27f82050669 0x188432c82ab0ca6 0xecc3588183098e) (w 0x1b4c12887db00b6 0x15ac29984a9002e 0x102c08180190daa 0x16e02a801b04fe)))))))) (q (q (q (q (q (q (q (w 0x196c34485c50c3d 0x81414984ff05ee 0x60c26386210766 0x1b2c358816b066a) (w 0x12a4369805b026e 0x6436a856b0a66 0x5c12887db00aa 0x9fc20581030036)) (q (w 0x16e29280628033 0x1a7a031c0190d9d 0x12bc0af822300b6 0x1b435886a50cfe) (w 0xc4436a84d9083a 0x6c00b85750f32 0x18c1fc827f00aa 0xbda03fc6d300b7))) (q (q (w 0x662041c6d50f16 0x25625584c7086e 0x13427f878502e9 0x25404186890bfe) (w 0x188414982a90536 0xecc361827f0d62 0x12ac263801b00aa 0x57c0b582a4809b)) (q (w 0xfe402a804d0107 0x1b0c03f805b00c6 0x11c416d405b8e36 0x131c256842d079a) (w 0xcbc35886cf0112 0x1b5415381f90402 0x1e4c2b584d9014e 0x23c36584b70a66)))) (q (q (q (w 0x6402a801b002e 0x20a031c27f0206 0x1b3c369804d07f6 0x9fc081801900aa) (w 0x66361805b00c6 0x17a432b879d09ed 0x6600c8696809b 0x16e259844100a9)) (q (w 0x7f2031c2bf00cd 0x18203fc23b0306 0x6402a8017057e 0xbd436940558966) (w 0xbd2030c0190036 0x1d92041c0190036 0x19c35840898f2e 0x6c00b805b0daa))) (q (q (w 0x18400c80550106 0x6e1dd801c8033 0x7619d803306b1 0xd9a019c16f05b1) (w 0x5bc019855b077a 0x1ab425586b48067 0xcf401a825c80ab 0x16e20086ca806b)) (q (w 0x20ea030c46b0481 0x20e10780678302 0x12c404187850761 0x12bc0e980668107) (w 0x25620486ce80cf 0x176434a409b8d96 0xc0a04ec0450fe2 0x26404e40a1809e))))) (q (q (q (q (w 0x2b40ca8266813b 0x20ac073825a814f 0x16f42dd87170dea 0x2be027823b0c2a) (w 0x189c18c83230f8d 0x184c330843b008e 0x20ac2eb85dd0e1e 0x8ec05280e704a6)) (q (w 0x11e29180af0766 0x1b0a059c8971055 0x5c36a86cf0fea 0xa436740b58032) (w 0xd5a014c6d10032 0x2e625b86690a02 0x59c3f987df0e6d 0x128c0ff801704a2))) (q (q (w 0x7205dc669096e 0xf4200ec005065a 0x6ec03285330172 0x19a41ab839b0946) (w 0x5c128801d0e6e 0x116c06e4065896e 0xd9c014841907de 0x1cdc0328733000e)) (q (w 0x19a41ab839b0176 0x64072801704a2 0x1b42003c4b7003a 0xa7c358401d8f26) (w 0x136417f8029016a 0x1252032c4b7003a 0x1740938659002a 0xf8c0458625032a)))) (q (q (q (w 0x131c05885250476 0xb5200ac183095a 0x1bc426b851102ae 0x123c323863f0362) (w 0x188415480150a36 0x149411d84ad0306 0x5626383fd0162 0x9f43f9856b0079)) (q (w 0x23c27880150d62 0xcdc1a180650d86 0xce436884b7003a 0x5600b8019065e) (w 0x1e00383390d9e 0x14a00ec4ad0365 0x1fcc27887930ad6 0x12dc1a1808f04fa))) (q (q (w 0x119a01ec00706c2 0xfbc02f879905e6 0x106419c837505f6 0xd8c1b080570052) (w 0xdd202bc03d000e 0x1c01482950376 0x482014c057007a 0x1b4201ec53500c2)) (q (w 0x5405d40298052 0x1dc367800706c2 0x19436840078052 0xa400b82510fb6) (w 0xbc2003c0070d86 0x81436986b10ae6 0x2c401e86a709b2 0x5c03182a10032)))))) (q (q (q (q (q (w 0x560a480070d9e 0xacc15f88170da9 0x89c01e4029802e 0x3040b286d50a6a) (w 0x53437e85f50d12 0x1d1c3b485e50dea 0x2c425386a50052 0x1c1508019002e)) (q (w 0x5636180150d9e 0x4440dd80710269 0x1ccc3ed84a3049a 0x5419c83a10036) (w 0x1c25b801704a2 0x11a404286ce802b 0x43c22286ce8037 0x3e41df84868053))) (q (q (w 0x1884155869f10ae 0x6c01486a50d62 0x23c15880190daa 0x1f7c39b83370686) (w 0x15dc182801704a2 0x6e25b8007002a 0xa60b888570311 0x1a2421081790311)) (q (w 0x60c256804900d6 0x17742c8857f0036 0x8ec12b87c30ce2 0x23c0038019002e) (w 0xc143588343002a 0xa434f8007002a 0x1f7c39b83370036 0x9440038015060a)))) (q (q (q (w 0x42003c4b7002e 0x6b4248848f09a2 0x16442be825b0c06 0x177401f80430dea) (w 0x8ec41580b30bae 0x10942a240118306 0x2f404786c2802b 0xc9c24984d3098e)) (q (w 0x15f40398603002a 0x1d1c25f825b0b12 0x1f0c37a85910ce2 0x60c11d85d70bba) (w 0x26428b840d0da2 0x2c428d83d50022 0x1c1fc809b0a4a 0x6e00c80170686))) (q (q (w 0x179426384ad0c39 0x1cc361825b011e 0x26400d82470542 0x8ec28d83d50022) (w 0x2c4292818307f2 0x641a180070136 0xac00e4011802e 0x1b2404980990da6)) (q (w 0x15fc17c86d50496 0x17ac21784370e2e 0x96c23285e50bd2 0x1b440c183f90476) (w 0x26c0588525081a 0x5c00c8343000e 0x21741f0401b8022 0x1cfc2eb86f107c6))))) (q (q (q (q (w 0x760ca852500e6 0xa604c80430165 0x131c304836909fd 0x164432b8027050a) (w 0x6b40d5808f0de2 0x2cc36185d70bba 0x6e404981511056 0x6c0ca8029003a)) (q (w 0x1b4429280b10022 0x6400b823b0136 0xd0c003840d07f2 0x12dc2df83e28023) (w 0x14940c8800707f2 0x6e00b80190162 0xbb40c3829b1099 0x7bc2d981730496))) (q (q (w 0x17b43e187470976 0x4411d801b0c56 0x5c00c80b10a4a 0x19f41bb800e8037) (w 0x1b443d182f90d62 0x10341fc84b70032 0x7600b8011000e 0x6e00e802f0035)) (q (w 0x3a00ec095000d 0x119436886b1086e 0x8ec00e80b10036 0x10341fc8019002e) (w 0x1a2200dc011000e 0x1fb41e382930fc6 0xacc352808f04fa 0x107436186650c62)))) (q (q (q (w 0xeb40ab8437076a 0x7436886b1001e 0x5c008801b0a2e 0x10341fc84b70032) (w 0x1db2003c343000e 0x3400185af0212 0x44c05480a5015a 0x16c407a80ef022a)) (q (w 0xaac21385df0b52 0x25c00b823b04ae 0x1c02d8019028a 0x4fc1b340038032) (w 0x10140f5857701fa 0x1b4436786a50d12 0x2a409881430d86 0x76c07880f50146))) (q (q (w 0x95c2ef85a9012e 0x6400b823b0006 0x2a434786a4801b 0x1b0c44580118146) (w 0x1b2c02786b10046 0x1c00686d10d9e 0x95c2ef85a9012e 0x6400b823b0006)) (q (w 0x1e6430d87ee801b 0x48436a856908a6 0x13c35880230d86 0x5c36886cf0d96) (w 0xaac00c80eb000e 0x1f0c33885d70dea 0x5c11d800304ae 0x6200dc00d0032))))))) (q (q (q (q (q (q (w 0x1aa008c0170022 0x12bc0c186d30842 0x115435883cb0902 0x1a242bb830501f6) (w 0x4cc0a086c30d4a 0x4407681310286 0x6c36886cf0d96 0x16a4338800d07f2)) (q (w 0x17742ef87c30b22 0x5c11d800304ae 0xe00c8097000e 0x88a006c24d00a5) (w 0x1c8a008c1590aea 0x1fc0538093013e 0x13c25780a10306 0x6e11d8151013a))) (q (q (w 0x1f0c2c886710111 0x7615082470bba 0x17b42d587490975 0x159426c84f70cb6) (w 0x24c11540238a1a 0x19c42d587b501e6 0x16d416580230fda 0x131c00e81870b96)) (q (w 0x110436983b30956 0xaec15e86d50dc2 0xa8415982b5057e 0x6c11d8151013a) (w 0x64003805b0d96 0x3dc03e401d802e 0x1bfc2cb847b0a72 0xa840a883b3098e)))) (q (q (q (w 0x17ec32b85f70dfa 0x8e3ff85fd0e7a 0x1d7436a86e10d91 0x8ec00c850d0a6a) (w 0xb412a4027802e 0xd7c3e3812f0596 0x150c24584230696 0x1b4c0138261002a)) (q (w 0x1b2c02d809d0046 0x24c0fe8187000e 0x8ec0a882a10f52 0x1bf42fa86f5002e) (w 0x17e42d283490bee 0x643ff85fd0e7a 0x1b4c0138260802b 0x1bd400a84ab0912))) (q (q (w 0x8ec3ff81fd0bea 0xa8400c8151002e 0x7200ac0070d96 0x6c35880150972) (w 0x6400b805b0d96 0x2ca00ac6c3000e 0x1b84398401b809e 0x7617f86d50f16)) (q (w 0x1cc02380930035 0x148c011c0af032a 0x1ac431080c7003a 0x5c11d83b30956) (w 0x1c352801900b6 0x9c09d80c6804f 0x1b2c35884ab0766 0x1ca013c019000e))))) (q (q (q (q (w 0x4ec00d82670126 0x1ba015c23b0152 0x206405084210122 0x85c34486210526) (w 0x12ac1d984c70306 0x1a9400e85230046 0x1a7c35886210056 0x16c00b823b0d96)) (q (w 0x2c0028019000e 0xdc4218840800b 0x73c33f87c30362 0x136415982e50a9a) (w 0xe414885230a6a 0x1e640ac81630daa 0x1a9425985750206 0x12bc0c1869f0da6))) (q (q (w 0x5c11d8251009e 0x64003805b05fe 0x76358808f0016 0x168c01587170e7d) (w 0x4ec35880238436 0x14047801d0152 0x64003805b002e 0x1c36540058016)) (q (w 0x131c07180268017 0x64005800700b6 0xd9c03a82e4803b 0x5643de82910216) (w 0xe040f3402781a6 0xd9c172830f06fe 0x5643de8291004e 0x240fd86a501a6)))) (q (q (q (w 0x1b5401c803503c6 0x15d4081879902c6 0x1a7c00e86d30966 0x63400c801704a2) (w 0x15ac0064005800a 0x9f43f981030f26 0x4b2002c0050972 0x1a7c352810d02b2)) (q (w 0x17b433f854d0566 0x260fd85350a46 0x2412d80a307ed 0xe9427684a30322) (w 0x39402981d70746 0x136429184690476 0x3644280308013 0x1400c8009002d))) (q (q (w 0x2613e84b90daa 0x71c0cd821f0019 0xfa441682ec801b 0x243c9401d8526) (w 0x164c34f40098972 0x9f400485750466 0x5c00c86d503f6 0x7ec00886a48013)) (q (w 0x6a013c019002e 0x20e42e588590596 0x167c296804d0057 0x20c149829b0d12) (w 0xecc31080e30c8a 0x1ac436984c70306 0x16c11d802700aa 0x5c0fd86a50a46)))))) (q (q (q (q (q (w 0x9e0058019000e 0x134041829b0055 0x131c1d9862101c6 0x8ec02a86b10da6) (w 0x148c00c800700b6 0xa6c2a1402b802e 0x1534033846f0b1e 0x15fc33886e90d22)) (q (w 0x1f0c0c982530e1e 0x20ac05785d70bba 0x148c11d801b0142 0x1984083402d8a6a) (w 0x175c39682890e1e 0x8ec14d88430592 0x163a018c5350a46 0x20e4348854d0d1a))) (q (q (w 0x1c3c2c886710566 0x17743e1831d0dea 0x20cc39f82050bae 0x20e201ac5350a46) (w 0x1cc2e5861508ba 0x16b401880350552 0xc625781830a46 0xc640ca80af014d)) (q (w 0xb404980990062 0x7ec29186b1009e 0x14c401584f102c6 0x56400580270a5e) (w 0x7ec00486a50d3e 0x1c02d80170daa 0x2012002c0050032 0x132a004c56b04fa)))) (q (q (q (w 0x5b405484f70096 0x12ac26386a509b2 0x7343b080090766 0x1e6404683e90da6) (w 0x1ac425c827d001a 0x1c02d80170d3e 0x1b2c002856b0032 0xa40114027800e)) (q (w 0x8e11d80a90276 0x2c01181cd0d49 0x16c00b8005004e 0xc00a8019000e) (w 0x114c08786d4800b 0x3f429d86a5085e 0x156c13883670856 0x101400c801702e2))) (q (q (w 0x56368869f0aee 0x49421081310901 0x8ec15082bf01a2 0xfc405186c30a46) (w 0x115408786a48047 0x12cc2b98023085e 0x8e2028019002e 0x98433880e71129)) (q (w 0x1b4c26387b30d0e 0x8c36182a1057e 0x5400c80170a6a 0x1a2432b85e08047) (w 0xc1c2fd86cb0da6 0xacc09886c30542 0x215c2b184810066 0x15a422982af0f32))))) (q (q (q (q (w 0x101400380230daa 0x1436880150d3e 0x1662001c6cf0006 0x3cc1a685a1005e) (w 0x1d6a002c0ad0082 0x14e427b84ff03da 0x1c5c37e8657027a 0x5626385e50bd2)) (q (w 0x8ec04e808100f5 0xffc05885250f4a 0x193402c86328047 0x9e25584250646) (w 0x12ac0018023002d 0x8e00c80270766 0x20c13381b90505 0x2c41d980230c42))) (q (q (w 0xc1ff809d098e 0x8e00c80170476 0x188413381b900e5 0x8ec1ff809d0162) (w 0x541a3844a804f 0x16242d984bb0bca 0x3cc077804102e6 0x8ec04e84ab098e)) (q (w 0x145c29b82c68057 0x112c09e87ed0646 0x168c2d087170dfa 0xb625583ff098e) (w 0xb407780930055 0x9c1ff80b10a4a 0x96c0f7884c8057 0x1be407785a10dea)))) (q (q (q (w 0x611d80010126 0x58424683ab003d 0x208c1998867000a 0x96c14c81ef108e) (w 0x1bf437a86f10e8e 0x14942d185a100ba 0x27425584c70162 0x16013823b07fe)) (q (w 0x179400a805d0b05 0x5cc2c485b30976 0x3cc0778041048a 0xaa414d8001000a) (w 0x27401180270056 0x149411d83ff0956 0x5c00c80030162 0x8b2000c00b098e))) (q (q (w 0x64c2e588590306 0x2c429286f504b6 0x1dcc41d40058476 0x12c4107817f056e) (w 0xf427a8078802b 0x2c415086a709be 0x84007401f8a6a 0x1a92007c0030032)) (q (w 0x15c4016804b0156 0x21bc14983e90462 0xacc0c8831b063e 0x149411d874704b6) (w 0x341ff84f10162 0x8940ec86d48043 0x179438b801d0012 0x9f42bb800d0042))))))))) (q (q (q (q (q (w 0x40988007002e 0x1b4400c800307fe 0x13dc009865a8013 0x120c40a83a70322) (w 0xbbc26c885700a2 0x1d8443a84e90ad2 0x1a7c34486d508b2 0x50c0a6801f0d4a)) (q (w 0x2436182a1094e 0xf5c0038019002e 0x131c00081310006 0x1ac400786d10956) (w 0x3625c86b08013 0x24c3b840098012 0x54014801b0536 0xffc0048621015e))) (q (q (w 0xc05885250476 0x2c00080170032 0x21642c586408003 0x26405885250b96) (w 0x4047800980d2 0x6400b800307fa 0x2c00486c08017 0x8ec2d085d7056e)) (q (w 0xc1fe8017000e 0xa41c640098032 0x240ab84b30d9a 0x405880070476) (w 0xb341648437075a 0x6400183fd076a 0x162c25d4009802e 0x149402280410c82)))) (q (q (q (w 0xe14252400b8162 0x1b405b819109b2 0x94199867d09aa 0x172c320831905f2) (w 0x2c429283d70726 0x6fc1da82cd0592 0x10dc29a83fd0cca 0x26404981570c62)) (q (w 0xaa40ea8540801f 0x3c00580f08027 0x172c2d084370162 0x175c00985070b66) (w 0x8ec29a81570cca 0xff41da82c9059a 0x3e1d686c10017 0x34007800b011d))) (q (q (w 0x1c00c80170012 0x21a004c0010006 0x8d41e5850b03ca 0x1c00c86b10096) (w 0x4c4005c03b0ae6 0x2c403480f101de 0x6400183ff002e 0x56c027800a801b)) (q (w 0x15e2005c019105a 0xf2c223400f84fa 0x1a9c344803d040a 0xc72009c2a1029a) (w 0x175c10286f5036e 0x58c257873f1066 0x5403980ae802b 0x1b0c008800f0d62))))) (q (q (q (w 0x56c00580f30026 0x340498099105a 0xffc00b80b10a4a 0x15cc00186d50032) (w 0x8ec15b80048017 0x1b0c00786b0800b 0x137c16480050d3e 0x1c5c37a82570e8e)) (q (w 0x8ec00585a30b42 0xc36a8019002e 0x1636a80090da2 0x14004c0010da5) (w 0x2e25986d2800b 0x1c3658001000a 0x155426c849e800b 0xf342f6832f0cfe))) (q (q (w 0x1a9433a82cf088a 0x1b2c29a83ff0a4a 0xc36a8005000e 0x400580170032) (w 0x43cc80088003 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h42 h64 h115 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u26 := (R (R (R Z4039 u42 42) u90 90) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u62 := (R (R (R Z4122 u42 42) u106 106) u126 126)
  have good : Claims4 f s1562745 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),Z2241,Z3620⟩,⟨Z402,(R u124 Z1440 124),Z2484,Z3895⟩,⟨Z615,Z1614,Z2893,Z615⟩,⟨(R u50 Z896 50),(R u101 Z1940 101),Z3319,(R u50 Z896 50)⟩⟩,⟨⟨(R u65 Z70 65),Z1216,Z2329,Z3680⟩,⟨Z496,(R u62 (R u26 Z1513 26) 62),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3951⟩,⟨Z721,Z1658,(R u57 Z3011 57),Z721⟩,⟨(R u115 Z980 115),(R u101 Z1997 101),Z3432,(R u115 Z980 115)⟩⟩,⟨⟨Z150,(R u57 Z1248 57),Z2394,Z3776⟩,⟨Z541,Z1561,Z2692,Z4067⟩,⟨Z788,(R Z1813 u97 97),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z788⟩,⟨Z1040,Z2051,Z3512,Z1040⟩⟩,⟨⟨Z184,Z1372,Z2427,Z3866⟩,⟨Z562,Z1585,(R (R Z2832 u51 51) u53 53),Z562⟩,⟨Z810,(R u101 Z1889 101),(R (R Z3259 u123 123) u125 125),Z810⟩,⟨(R u85 Z1107 85),Z2193,Z3570,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1189,(R u124 Z2257 124),Z3645⟩,⟨(R u1 Z408 1),Z1470,(R u50 Z2554 50),(R (R Z3907 u42 42) u106 106)⟩,⟨(R Z644 u5 5),(R Z1630 u64 64),Z2910,(R Z644 u5 5)⟩,⟨(R u50 (R u26 Z903 26) 50),(R u37 Z1961 37),Z3325,(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨(R u1 Z91 1),Z1221,Z2359,Z3722⟩,⟨Z518,(R u62 (R u26 Z1518 26) 62),Z2647,Z3977⟩,⟨Z771,Z1751,(R u124 (R u122 Z3091 122) 124),Z771⟩,⟨Z990,Z2016,Z3437,Z990⟩⟩,⟨⟨Z158,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2408,Z3820⟩,⟨Z545,Z1566,(R u50 Z2765 50),Z4078⟩,⟨Z792,Z1833,Z3211,Z792⟩,⟨(R u85 Z1062 85),Z2056,Z3519,(R u85 Z1062 85)⟩⟩,⟨⟨Z190,(R (R Z1389 u89 89) u123 123),Z2435,Z3875⟩,⟨Z567,Z1589,(R u115 Z2849 115),Z567⟩,⟨Z814,(R u37 Z1906 37),(R u124 Z3296 124),Z814⟩,⟨(R u21 Z1130 21),Z2201,Z3577,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1197,(R u124 Z2269 124),Z3654⟩,⟨Z459,(R (R Z1496 u89 89) u125 125),(R (R u50 Z2565 50) u58 58),Z3924⟩,⟨(R Z670 u69 69),Z1642,(R u57 Z2921 57),(R Z670 u69 69)⟩,⟨Z936,(R u37 Z1972 37),Z3333,Z936⟩⟩,⟨⟨(R u65 Z117 65),Z1225,Z2383,Z3758⟩,⟨Z522,(R (R Z1551 u90 90) u126 126),Z2666,(R (R Z4023 u42 42) u106 106)⟩,⟨Z777,Z1770,(R u124 Z3098 124),Z777⟩,⟨(R Z1011 u28 28),Z2025,Z3456,(R Z1011 u28 28)⟩⟩,⟨⟨Z173,Z1341,Z2413,Z3826⟩,⟨Z550,Z1573,(R u62 (R u50 Z2770 50) 62),(R (R Z4115 u42 42) u106 106)⟩,⟨Z796,Z1849,(R Z3235 u64 64),Z796⟩,⟨(R u21 Z1077 21),Z2061,Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨Z287,Z1426,Z2446,Z3879⟩,⟨(R Z589 u28 28),Z1596,Z2859,(R Z589 u28 28)⟩,⟨Z819,(R u37 Z1911 37),Z3300,Z819⟩,⟨(R u21 Z1142 21),(R (R Z2219 u105 105) u123 123),Z3610,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1202,(R u37 Z2296 37),Z3663⟩,⟨(R u26 Z473 26),(R u26 Z1506 26),(R u115 Z2627 115),Z3930⟩,⟨Z699,Z1654,(R u57 Z2925 57),Z699⟩,⟨(R (R Z962 u17 17) u51 51),(R u101 Z1986 101),Z3341,(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨(R u65 Z130 65),Z1231,Z2389,Z3762⟩,⟨Z531,Z1557,(R u124 (R u115 Z2682 115) 124),(R (R Z4054 u42 42) u106 106)⟩,⟨Z783,(R u115 Z1799 115),(R u62 (R u57 Z3112 57) 62),Z783⟩,⟨Z1021,Z2031,Z3506,Z1021⟩⟩,⟨⟨Z178,(R Z1364 u28 28),Z2418,Z3830⟩,⟨Z557,Z1580,Z2806,Z4132⟩,⟨Z806,Z1868,Z3246,Z806⟩,⟨(R u85 Z1103 85),Z2187,Z3564,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u124 Z1430 124),(R Z2459 u64 64),Z3883⟩,⟨Z595,Z1601,(R Z2881 u64 64),Z595⟩,⟨Z823,(R u101 Z1934 101),Z3310,Z823⟩,⟨(R u85 Z1159 85),Z2223,Z3616,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1171 85),Z2254,Z3632⟩,⟨Z403,(R Z1441 u90 90),Z2485,Z3896⟩,⟨Z616,(R Z1627 u28 28),Z2906,Z616⟩,⟨(R u50 (R u26 Z898 26) 50),(R u101 Z1941 101),Z3321,(R u50 (R u26 Z898 26) 50)⟩⟩,⟨⟨Z87,Z1217,(R u62 Z2332 62),Z3716⟩,⟨Z512,(R u62 Z1515 62),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3963⟩,⟨Z722,(R u50 Z1724 50),(R u57 Z3012 57),Z722⟩,⟨(R u115 Z982 115),(R u101 Z1998 101),Z3433,(R u115 Z982 115)⟩⟩,⟨⟨Z155,(R u57 Z1251 57),Z2399,Z3778⟩,⟨Z542,Z1562,(R u124 Z2693 124),(R (R Z4068 u42 42) u106 106)⟩,⟨Z789,Z1818,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z789⟩,⟨Z1041,Z2052,Z3514,Z1041⟩⟩,⟨⟨Z185,Z1373,Z2429,Z3868⟩,⟨Z563,Z1586,(R u115 Z2837 115),Z563⟩,⟨Z811,(R u101 Z1891 101),(R (R Z3260 u123 123) u125 125),Z811⟩,⟨(R u85 Z1111 85),Z2194,Z3572,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,Z1191,(R u124 Z2259 124),Z3651⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R u50 Z2560 50),Z3908⟩,⟨Z645,(R (R Z1631 u28 28) u64 64),Z2911,Z645⟩,⟨Z921,(R u37 Z1969 37),Z3327,Z921⟩⟩,⟨⟨(R u1 Z92 1),Z1222,Z2370,Z3724⟩,⟨Z519,(R u62 (R u26 Z1519 26) 62),(R u50 Z2659 50),Z3980⟩,⟨Z772,(R (R (R Z1759 u97 97) u106 106) u114 114),(R u124 (R u122 Z3094 122) 124),Z772⟩,⟨Z995,Z2017,Z3439,Z995⟩⟩,⟨⟨Z159,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2409,Z3821⟩,⟨Z546,Z1569,(R u50 Z2766 50),(R (R Z4103 u42 42) u106 106)⟩,⟨Z793,Z1839,(R Z3232 u64 64),Z793⟩,⟨(R u85 Z1066 85),Z2057,Z3521,(R u85 Z1066 85)⟩⟩,⟨⟨Z192,(R (R Z1390 u89 89) u123 123),Z2436,Z3876⟩,⟨Z574,Z1591,(R u115 Z2850 115),Z574⟩,⟨Z815,(R u37 Z1907 37),(R u124 Z3297 124),Z815⟩,⟨(R u21 Z1131 21),Z2205,Z3578,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1199,(R Z2271 u106 106),Z3656⟩,⟨(R u26 Z462 26),Z1500,(R (R u50 Z2566 50) u58 58),Z3925⟩,⟨Z694,Z1643,(R u57 Z2922 57),Z694⟩,⟨Z941,(R u37 Z1974 37),Z3335,Z941⟩⟩,⟨⟨(R u65 Z118 65),Z1226,Z2385,Z3759⟩,⟨Z525,Z1553,(R u124 (R u115 Z2678 115) 124),Z4025⟩,⟨Z778,Z1774,(R u124 (R Z3103 u123 123) 124),Z778⟩,⟨(R Z1013 u28 28),Z2028,Z3500,(R Z1013 u28 28)⟩⟩,⟨⟨Z175,Z1358,Z2414,Z3827⟩,⟨Z551,Z1574,(R u62 (R u50 Z2771 50) 62),(R (R Z4120 u42 42) u106 106)⟩,⟨Z797,Z1853,(R Z3236 u64 64),Z797⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3545,(R u21 Z1078 21)⟩⟩,⟨⟨Z288,(R u124 Z1427 124),Z2448,Z3880⟩,⟨(R Z590 u28 28),Z1597,Z2862,(R Z590 u28 28)⟩,⟨Z820,(R u37 Z1913 37),(R u124 Z3307 124),Z820⟩,⟨(R u21 Z1144 21),(R (R Z2220 u105 105) u123 123),Z3613,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1205,(R u101 Z2304 101),Z3665⟩,⟨(R u26 Z476 26),(R u62 (R u26 Z1507 26) 62),(R u115 Z2630 115),Z3940⟩,⟨Z703,Z1655,(R u57 Z2926 57),Z703⟩,⟨(R u115 Z969 115),(R u101 Z1987 101),Z3412,(R u115 Z969 115)⟩⟩,⟨⟨Z141,(R u57 (R u26 Z1239 26) 57),Z2390,Z3763⟩,⟨Z532,Z1558,(R u115 Z2683 115),Z4055⟩,⟨Z784,(R u115 Z1801 115),(R u57 Z3117 57),Z784⟩,⟨Z1023,Z2042,Z3508,Z1023⟩⟩,⟨⟨Z181,(R Z1365 u28 28),Z2421,Z3832⟩,⟨Z558,Z1582,Z2814,Z4137⟩,⟨Z807,Z1869,Z3247,Z807⟩,⟨(R u85 Z1104 85),Z2188,Z3566,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1437,(R Z2460 u64 64),Z3884⟩,⟨Z598,Z1603,(R Z2883 u64 64),Z598⟩,⟨Z824,(R u101 Z1936 101),(R Z3314 u126 126),Z824⟩,⟨(R u85 Z1166 85),Z2228,Z3617,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,(R u124 Z2255 124),Z3635⟩,⟨Z404,(R u21 Z1449 21),Z2486,Z3897⟩,⟨Z617,(R (R Z1628 u28 28) u64 64),Z2907,Z617⟩,⟨(R u50 Z899 50),Z1958,Z3322,(R u50 Z899 50)⟩⟩,⟨⟨Z88,Z1219,(R u62 Z2343 62),Z3718⟩,⟨Z515,(R u62 Z1516 62),(R (R u115 Z2645 115) u123 123),(R (R Z3970 u42 42) u106 106)⟩,⟨Z723,(R u50 Z1728 50),(R u57 Z3015 57),Z723⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),Z3434,(R Z983 u81 81)⟩⟩,⟨⟨Z156,(R u26 Z1305 26),Z2401,Z3780⟩,⟨Z543,Z1563,Z2753,Z4069⟩,⟨Z790,Z1820,(R u62 (R Z3183 u58 58) 62),Z790⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2054,Z3515,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z186,Z1375,Z2430,Z3873⟩,⟨Z565,Z1587,(R u115 Z2838 115),Z565⟩,⟨Z812,(R u101 Z1895 101),(R (R Z3263 u123 123) u125 125),Z812⟩,⟨(R u85 Z1112 85),Z2195,Z3574,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1193,(R u124 Z2266 124),Z3652⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R (R u50 Z2562 50) u58 58),Z3919⟩,⟨Z647,(R (R Z1632 u28 28) u64 64),(R u57 Z2919 57),Z647⟩,⟨(R (R (R Z933 u81 81) u90 90) u114 114),(R u37 Z1970 37),Z3328,(R (R (R Z933 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z102 1),Z1223,(R (R Z2376 u106 106) u126 126),Z3752⟩,⟨Z520,Z1529,(R u50 Z2660 50),Z4019⟩,⟨Z774,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u124 Z3095 124),Z774⟩,⟨Z999,Z2019,Z3445,Z999⟩⟩,⟨⟨Z160,(R (R u26 Z1313 26) u58 58),Z2411,Z3823⟩,⟨Z547,Z1571,(R u62 Z2767 62),Z4110⟩,⟨Z794,Z1843,(R Z3233 u64 64),Z794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2058,Z3522,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z193,(R (R Z1391 u89 89) u123 123),Z2437,Z3877⟩,⟨(R Z586 u28 28),Z1592,(R u115 Z2851 115),(R Z586 u28 28)⟩,⟨Z817,(R u37 Z1908 37),Z3298,Z817⟩,⟨(R u21 Z1133 21),Z2214,Z3579,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1200,Z2276,Z3658⟩,⟨(R u26 Z465 26),(R u26 Z1501 26),(R (R u50 Z2567 50) u58 58),Z3928⟩,⟨Z697,Z1652,(R u57 Z2923 57),Z697⟩,⟨Z944,Z1983,Z3337,Z944⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2387,Z3760⟩,⟨Z528,Z1554,(R u115 Z2679 115),Z4030⟩,⟨Z781,(R (R Z1788 u33 33) u51 51),(R u62 (R u57 Z3106 57) 62),Z781⟩,⟨(R Z1015 u28 28),Z2029,Z3501,(R Z1015 u28 28)⟩⟩,⟨⟨Z176,(R Z1362 u28 28),Z2415,Z3828⟩,⟨Z554,Z1577,Z2795,(R (R Z4123 u42 42) u106 106)⟩,⟨Z804,Z1862,Z3237,Z804⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),Z3546,(R u21 Z1083 21)⟩⟩,⟨⟨Z293,Z1428,(R Z2456 u64 64),Z3881⟩,⟨(R Z591 u28 28),Z1598,Z2863,(R Z591 u28 28)⟩,⟨Z821,(R u101 Z1932 101),(R u124 Z3308 124),Z821⟩,⟨(R u85 Z1156 85),(R Z2221 u123 123),Z3614,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1206,(R u101 Z2317 101),Z3668⟩,⟨(R Z481 u42 42),(R u26 Z1511 26),(R u115 Z2639 115),Z3949⟩,⟨Z718,Z1656,(R u57 Z2927 57),Z718⟩,⟨(R u115 Z971 115),(R u101 Z1995 101),Z3420,(R u115 Z971 115)⟩⟩,⟨⟨Z146,(R u57 (R u26 Z1242 26) 57),Z2391,Z3764⟩,⟨Z533,Z1559,(R u124 Z2690 124),Z4061⟩,⟨Z786,(R u115 Z1808 115),(R u57 Z3118 57),Z786⟩,⟨Z1037,Z2046,Z3509,Z1037⟩⟩,⟨⟨Z182,(R Z1366 u28 28),Z2424,Z3854⟩,⟨Z559,Z1583,Z2815,Z4140⟩,⟨Z808,Z1870,Z3257,Z808⟩,⟨(R u85 Z1105 85),Z2191,Z3568,(R u85 Z1105 85)⟩⟩,⟨⟨Z400,(R u124 Z1438 124),(R Z2461 u64 64),Z3885⟩,⟨Z612,Z1605,(R Z2884 u64 64),Z612⟩,⟨Z883,(R u101 Z1938 101),Z3317,Z883⟩,⟨(R u85 Z1167 85),Z2230,Z3618,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1187,Z2256,Z3641⟩,⟨Z405,(R u21 Z1467 21),Z2487,Z3906⟩,⟨(R Z640 u5 5),(R (R Z1629 u28 28) u64 64),Z2908,(R Z640 u5 5)⟩,⟨(R u50 (R u26 Z901 26) 50),(R u37 Z1959 37),Z3323,(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨(R u1 Z90 1),Z1220,(R u62 Z2345 62),Z3719⟩,⟨Z516,(R u26 Z1517 26),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3971⟩,⟨Z764,(R (R Z1734 u33 33) u42 42),(R u124 (R u122 Z3090 122) 124),Z764⟩,⟨Z989,Z2011,Z3436,Z989⟩⟩,⟨⟨Z157,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2406,Z3783⟩,⟨Z544,Z1565,(R u62 (R u50 Z2764 50) 62),Z4070⟩,⟨Z791,Z1831,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z791⟩,⟨(R u85 Z1060 85),Z2055,Z3517,(R u85 Z1060 85)⟩⟩,⟨⟨Z187,Z1384,Z2432,Z3874⟩,⟨Z566,Z1588,(R u115 Z2839 115),Z566⟩,⟨Z813,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 Z3295 124),Z813⟩,⟨Z1128,Z2196,Z3575,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1195,(R u124 Z2268 124),Z3653⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1487 85),(R (R u50 Z2563 50) u58 58),Z3922⟩,⟨Z648,Z1637,(R u57 Z2920 57),Z648⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u37 Z1971 37),Z3331,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z104 1),Z1224,Z2382,Z3756⟩,⟨Z521,Z1540,(R u50 Z2663 50),Z4022⟩,⟨Z775,Z1765,(R u124 Z3097 124),Z775⟩,⟨(R Z1010 u28 28),Z2022,Z3446,(R Z1010 u28 28)⟩⟩,⟨⟨Z161,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2412,Z3825⟩,⟨Z548,Z1572,(R u62 Z2768 62),(R (R Z4114 u42 42) u106 106)⟩,⟨Z795,Z1844,(R Z3234 u64 64),Z795⟩,⟨Z1076,Z2060,Z3524,Z1076⟩⟩,⟨⟨Z284,(R (R Z1393 u89 89) u123 123),Z2439,Z3878⟩,⟨(R Z588 u28 28),Z1595,(R Z2856 u117 117),(R Z588 u28 28)⟩,⟨Z818,(R u37 Z1910 37),Z3299,Z818⟩,⟨(R u21 Z1140 21),(R (R Z2217 u105 105) u123 123),Z3593,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1201,(R u37 Z2278 37),Z3660⟩,⟨(R u26 Z471 26),(R u62 Z1504 62),(R u115 Z2626 115),(R (R Z3929 u42 42) u106 106)⟩,⟨Z698,Z1653,(R u57 Z2924 57),Z698⟩,⟨(R (R Z959 u17 17) u51 51),(R u101 Z1985 101),Z3339,(R (R Z959 u17 17) u51 51)⟩⟩,⟨⟨(R u65 Z129 65),Z1228,Z2388,Z3761⟩,⟨Z530,Z1556,(R u124 (R u115 Z2681 115) 124),Z4033⟩,⟨Z782,(R u115 Z1797 115),(R u62 (R u57 Z3111 57) 62),Z782⟩,⟨Z1020,Z2030,Z3505,Z1020⟩⟩,⟨⟨Z177,(R Z1363 u28 28),Z2416,Z3829⟩,⟨Z555,Z1579,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4129⟩,⟨Z805,Z1865,Z3245,Z805⟩,⟨(R u21 Z1085 21),Z2170,Z3563,(R u21 Z1085 21)⟩⟩,⟨⟨Z331,(R u124 Z1429 124),(R Z2458 u64 64),Z3882⟩,⟨Z593,Z1600,(R Z2880 u64 64),Z593⟩,⟨Z822,(R u101 Z1933 101),(R u124 Z3309 124),Z822⟩,⟨(R u85 Z1157 85),(R (R Z2222 u105 105) u123 123),Z3615,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1213,(R (R Z2325 u105 105) u125 125),Z3670⟩,⟨Z486,(R u26 Z1512 26),(R (R u115 (R Z2641 u113 113) 115) u123 123),(R (R Z3950 u42 42) u106 106)⟩,⟨Z720,Z1657,(R u57 Z2928 57),Z720⟩,⟨(R u115 Z972 115),(R u101 Z1996 101),Z3424,(R u115 Z972 115)⟩⟩,⟨⟨Z149,(R u57 (R u26 Z1245 26) 57),Z2392,Z3775⟩,⟨Z539,Z1560,(R u124 Z2691 124),Z4064⟩,⟨Z787,(R u115 Z1811 115),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z787⟩,⟨Z1039,Z2048,Z3510,Z1039⟩⟩,⟨⟨Z183,Z1367,Z2425,Z3861⟩,⟨Z560,Z1584,(R (R Z2829 u51 51) u53 53),Z4164⟩,⟨Z809,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3258 u123 123) u125 125),Z809⟩,⟨(R u85 Z1106 85),Z2192,Z3569,(R u85 Z1106 85)⟩⟩,⟨⟨Z401,(R u124 Z1439 124),Z2482,Z3886⟩,⟨Z614,Z1606,(R Z2885 u64 64),Z614⟩,⟨(R u26 Z894 26),(R u101 Z1939 101),Z3318,(R u26 Z894 26)⟩,⟨(R u85 Z1168 85),Z2232,Z3619,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
