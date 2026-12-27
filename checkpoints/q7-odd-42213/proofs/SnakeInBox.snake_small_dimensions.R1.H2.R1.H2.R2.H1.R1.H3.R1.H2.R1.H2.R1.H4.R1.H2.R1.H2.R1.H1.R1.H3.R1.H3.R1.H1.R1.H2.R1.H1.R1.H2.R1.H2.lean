import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255646) (lf 57349) (lf 57349)) (lf 16040583343) (lf 52232641372183) (lf 16980476092)) (node (node (lf 9887797121271134789636) (lf 109963242962996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8254873627) (lf 69825364418591) (lf 3440927)) (node (node (lf 50029859676187) (lf 15772319828) (lf 50029859676187) (lf 50029859676187)) (lf 125908377182341) (lf 132506789404901) (lf 3342673)) (node (lf 127005338427527) (lf 6241755205) (lf 62129856946225) (lf 3473785))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (lf 16174686381) (lf 66526963769429) (lf 8523817057)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 16980091067) (lf 55531981545509) (lf 3195179)) (node (node (lf 10551960982613777399830) (lf 1925216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 118210990497927) (lf 136905372803241) (lf 3342685)) (node (lf 1044931881915957412) (lf 5302181903) (lf 958515) (lf 3441023))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 93091568025198314593337364) (lf 8255135771) (lf 3326211)) (node (node (lf 14295408787) (lf 786499) (lf 14295408787) (lf 14295408787)) (lf 17114325179) (lf 57731273482279) (lf 3359031)) (node (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527527676485877768) (lf 68726792429613) (lf 3375461)) (node (lf 1053944579064430754) (lf 62128917192777) (lf 7852564533) (lf 14362001424))) (node (node (node (lf 22541129293829) (lf 11274838056) (lf 22541129293829) (lf 22541129293829)) (lf 11437260579666835947542) (lf 68725718556701) (lf 3490067)) (node (node (lf 10256777031044682629126) (lf 116561655005256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1613893) (lf 66528037642343) (lf 3260741)) (node (lf 30239724216359) (lf 876621) (lf 62129856897071) (lf 3342701)) (node (lf 3288719399) (lf 102762974726248130400632900) (lf 16712016089) (lf 13422362652)))) (node (node (node (node (lf 1106053) (lf 14227767326) (lf 1106053) (lf 1106053)) (lf 26941189333009) (lf 12617996333166656798742) (lf 8523833455)) (node (node (lf 25840603766799) (lf 125356405981236) (lf 25840603766799) (lf 25840603766799)) (lf 104466222637210) (lf 139652943790294) (lf 3195173)) (node (node (lf 12483518610) (lf 139652204838996) (lf 12483518610) (lf 12483518610)) (lf 1630279) (lf 132506789404873) (lf 3473749)) (node (lf 1384489) (lf 14027432133) (lf 111225344864161882050265136) (lf 3219847))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (lf 3959857203) (lf 14564384981) (lf 8389533793)) (node (node (lf 10403094675) (lf 12214689846) (lf 10403094675) (lf 10403094675)) (lf 16980091053) (lf 107598678058756990325784612) (lf 3326251)) (node (node (lf 303139) (lf 17046683744) (lf 303139) (lf 303139)) (lf 127008023044231) (lf 9150634525732254580904) (lf 3375457)) (node (lf 385069) (lf 14966989007) (lf 811091) (lf 3178881))) (node (node (node (lf 10134560903) (lf 1335403) (lf 10134560903) (lf 10134560903)) (lf 103915996881045) (lf 122060556427418) (lf 3449251)) (node (node (lf 14295670933) (lf 15435874371) (lf 14295670933) (lf 14295670933)) (lf 1144019321196298414) (lf 61029808136231) (lf 3522871)) (node (node (lf 99517413531813) (lf 16643981419) (lf 99517413531813) (lf 99517413531813)) (lf 128107132035271) (lf 132507057823949) (lf 3506533)) (node (lf 7315267629) (lf 132505178595529) (lf 2040023) (lf 16107044880))) (node (node (node (lf 9740205138888510980100) (lf 117659019165736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 104465886920854) (lf 121510666338508) (lf 3211543)) (node (node (lf 14429642887) (lf 126457259802696) (lf 14429642887) (lf 14429642887)) (lf 46734143692805) (lf 66527500754985) (lf 3227975)) (node (lf 56627600613383) (lf 1679555) (lf 110621361578709332567638062) (lf 3285391)) (node (lf 4228243495) (lf 102762974726246480931749908) (lf 8389615675) (lf 15301640220)))) (node (node (node (node (lf 1204359) (lf 15435874334) (lf 1204359) (lf 1204359)) (lf 62125695639569) (lf 1777753) (lf 69826438225983)) (node (node (lf 9961593105864873598982) (lf 131953475846196) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 68723570860061) (lf 6510338137) (lf 3211559)) (node (node (lf 51129237069845) (lf 15772336214) (lf 51129237069845) (lf 51129237069845)) (lf 47833655336967) (lf 128108608430249) (lf 3408215)) (node (lf 89464347826474012186542088) (lf 15906480325) (lf 1085498367919587536) (lf 3391869))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (lf 92484965266054652776169490) (lf 14564368585) (lf 1729450434685173856)) (node (node (lf 46731190509587) (lf 138550679928886) (lf 46731190509587) (lf 46731190509587)) (lf 34638576148511) (lf 128108474179749) (lf 3277107)) (node (node (lf 1351843) (lf 131956697071716) (lf 1351843) (lf 1351843)) (lf 8486466157489704943750) (lf 876643) (lf 3490145)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 8389599349) (lf 286736))) (node (node (node (lf 13355835527) (lf 16643981347) (lf 13355835527) (lf 13355835527)) (lf 103366241058964) (lf 51133398294557) (lf 3547567)) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (lf 12752224432) (lf 13208364209916567142438) (lf 3244349)) (node (node (lf 125905424130181) (lf 17046683755) (lf 125905424130181) (lf 125905424130181)) (lf 8560262142083443769540) (lf 139104127590605) (lf 3424615)) (node (lf 90673421238059478307602444) (lf 5839167571) (lf 2089143) (lf 245788))) (node (node (node (lf 11342520453) (lf 11275165736) (lf 11342520453) (lf 11342520453)) (lf 66524279119913) (lf 53332690001999) (lf 3277083)) (node (node (lf 1237129) (lf 136352864600136) (lf 1237129) (lf 1237129)) (lf 97926090784102505085681668) (lf 62129454227497) (lf 3424585)) (node (lf 88859811120685952352403462) (lf 1794255) (lf 132507192058031) (lf 3359091)) (node (lf 7449600047) (lf 120960776315076) (lf 114248139091603012690067514) (lf 16107044892)))) (node (node (node (node (lf 1597587) (lf 16643981342) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 53332287348809) (lf 8523849849)) (node (node (lf 10035389090457605750796) (lf 12214362166) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3408169)) (node (node (lf 10478164998020038557708) (lf 139652339056726) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 118211393167559) (lf 136904835899593) (lf 3539287)) (node (lf 92919941079177) (lf 5436465223) (lf 1085498367650955440) (lf 3506557))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 31339638464533) (lf 6376104027) (lf 3227907)) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (lf 69823216672799) (lf 127558718357668) (lf 3424565)) (node (node (lf 55528357437477) (lf 15435915366) (lf 55528357437477) (lf 55528357437477)) (lf 40136939708425) (lf 1941613) (lf 3195235)) (node (lf 1433763) (lf 53331750412361) (lf 8389566565) (lf 12214255632))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 31339772698647) (lf 53332555702301) (lf 3211535)) (node (node (lf 47830836371463) (lf 16912449603) (lf 47830836371463) (lf 47830836371463)) (lf 680003) (lf 62129454243941) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 139654083887216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 3178861)) (node (lf 15906218149) (lf 5839151123) (lf 1144050660230742198) (lf 12080021532))) (node (node (node (lf 15944059559941) (lf 138549740404776) (lf 15944059559941) (lf 15944059559941)) (lf 8254890043) (lf 69825364451415) (lf 3490077)) (node (node (lf 1777801) (lf 14227865684) (lf 1777801) (lf 1777801)) (lf 125908377215173) (lf 66528037642313) (lf 3195211)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 140203773255855) (lf 3375481)) (node (lf 12819243183) (lf 990910679573102740) (lf 68727731888189) (lf 286750))))) (node (node (node (node (node (lf 155653) (lf 548894) (lf 155653) (lf 155653)) (lf 16040452239) (lf 12617996333166656897094) (lf 16980345020)) (node (node (lf 13691617421) (lf 116560312827956) (lf 13691617421) (lf 13691617421)) (lf 94905178124558541550665754) (lf 105785658228184424664121374) (lf 3490079)) (node (node (lf 10404368998033204142098) (lf 131955623329876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7822338331541218279556) (lf 136904835916005) (lf 3375445)) (node (lf 8486322024707362447522) (lf 7315497029) (lf 7584211025) (lf 3506553))) (node (node (node (lf 4630585349) (lf 12080021539) (lf 4630585349) (lf 4630585349)) (lf 16174686377) (lf 66526426865737) (lf 8523751521)) (node (node (lf 1812127763) (lf 12214599734) (lf 1812127763) (lf 1812127763)) (lf 139100906021045) (lf 59930162274341) (lf 3244331)) (node (node (lf 10551960982613777399822) (lf 16107044960) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 127007083520135) (lf 132506789159081) (lf 3211615)) (node (lf 1044928033423917192) (lf 7449862223) (lf 1007715) (lf 3473791))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 93091568007182266614972436) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 117110136283283) (lf 1597536) (lf 117110136283283) (lf 117110136283283)) (lf 12819292335) (lf 57731273252903) (lf 3408183)) (node (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 99135754527527676485861384) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 1417261) (lf 53331750363153) (lf 7852433461) (lf 786448))) (node (node (node (lf 40133315338245) (lf 13087604776) (lf 40133315338245) (lf 40133315338245)) (lf 11437233557518980268054) (lf 105181121531399715726917660) (lf 3522835)) (node (node (lf 12282159251) (lf 117661166649416) (lf 12282159251) (lf 12282159251)) (lf 46734412161093) (lf 62129454243913) (lf 3293509)) (node (lf 56628003282983) (lf 745551) (lf 69826438291535) (lf 3162479)) (node (lf 4228259887) (lf 102762089264516544363790356) (lf 16712007896) (lf 14227767324)))) (node (node (node (node (lf 1204357) (lf 14362001438) (lf 1204357) (lf 1204357)) (lf 62125695688745) (lf 12617996332616565440534) (lf 8523735135)) (node (node (lf 43432789811215) (lf 126455917625396) (lf 43432789811215) (lf 43432789811215)) (lf 1548349) (lf 139652943790286) (lf 3227941)) (node (node (lf 14631002258) (lf 14362083414) (lf 14631002258) (lf 14631002258)) (lf 47834058006599) (lf 132506789404841) (lf 3490133)) (node (lf 26940786663461) (lf 14832771277) (lf 132507192107217) (lf 3277179))) (node (node (node (lf 78582687194285503361908741) (lf 1335363) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3557187603) (lf 14564384969) (lf 8121098337)) (node (node (lf 84672462880915) (lf 15772074038) (lf 84672462880915) (lf 84672462880915)) (lf 139100905971885) (lf 107598678076773038304034852) (lf 3522861)) (node (node (lf 319523) (lf 126459138850916) (lf 319523) (lf 319523)) (lf 8486466157489772093634) (lf 9150666052579047833768) (lf 3408225)) (node (lf 483373) (lf 16040730831) (lf 811059) (lf 3211649))) (node (node (node (lf 11208302727) (lf 1925283) (lf 11208302727) (lf 11208302727)) (lf 12617949348) (lf 1810525) (lf 3482023)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 1564861) (lf 13208364209916567371846) (lf 3359035)) (node (node (lf 125905692598437) (lf 16644923512) (lf 125905692598437) (lf 125905692598437)) (lf 119311039013061) (lf 132507057823917) (lf 3539301)) (node (lf 4094009381) (lf 132505178579145) (lf 2039991) (lf 16643981328))) (node (node (node (lf 11342520455) (lf 11275075624) (lf 11342520455) (lf 11342520455)) (lf 31339772813353) (lf 138553297944780) (lf 3277079)) (node (node (lf 14429905047) (lf 13422649416) (lf 14429905047) (lf 14429905047)) (lf 55530236715013) (lf 57731273269289) (lf 3342663)) (node (lf 56628540203047) (lf 1794253) (lf 110621361574202983892762670) (lf 3342703)) (node (lf 3154436111) (lf 102762974726248130400518164) (lf 8523833435) (lf 15435874332)))) (node (node (node (node (lf 1335431) (lf 876574) (lf 1335431) (lf 1335431)) (lf 11216124826914795126824) (lf 53332287348821) (lf 14093884496544365527102)) (node (node (lf 113811198697607) (lf 136351522422836) (lf 113811198697607) (lf 113811198697607)) (lf 33538661785629) (lf 6510321753) (lf 3227943)) (node (node (lf 51131384569883) (lf 131955757547606) (lf 51131384569883) (lf 51131384569883)) (lf 56630687948871) (lf 136905372803301) (lf 3424599)) (node (lf 89464347826477860678582280) (lf 15906611405) (lf 1085498367919587504) (lf 3416479))) (node (node (node (lf 13221666949) (lf 14227767331) (lf 13221666949) (lf 13221666949)) (lf 1482805) (lf 16711885013) (lf 3162371)) (node (node (lf 46732801122323) (lf 139650191573046) (lf 46732801122323) (lf 46732801122323)) (lf 69823216705591) (lf 130307497435301) (lf 3309875)) (node (node (lf 1368227) (lf 136354743648356) (lf 1368227) (lf 1368227)) (lf 1646665) (lf 1007723) (lf 3514795)) (node (lf 1433773) (lf 16040845519) (lf 8121131109) (lf 1335312))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (lf 103366241058964) (lf 53332555767885) (lf 3383707)) (node (node (lf 47830836371475) (lf 16107724912) (lf 47830836371475) (lf 47830836371475)) (lf 1597507) (lf 131407143297191) (lf 3326269)) (node (node (lf 125906229502117) (lf 17047576702) (lf 125906229502117) (lf 125906229502117)) (lf 7969930299079227113608) (lf 139104127590573) (lf 3457383)) (node (lf 11879686309) (lf 6107603027) (lf 1892567) (lf 286748))) (node (node (node (lf 13490004101) (lf 15771959336) (lf 13490004101) (lf 13490004101)) (lf 1531963) (lf 69825498701911) (lf 3375389)) (node (node (lf 1777815) (lf 138551887888456) (lf 1777815) (lf 1777815)) (lf 97926681079912863791333380) (lf 66527500738633) (lf 3457353)) (node (lf 100617059377319) (lf 1925327) (lf 140203907735759) (lf 3391859)) (node (lf 7449468943) (lf 120960776315028) (lf 2072701) (lf 16643981340)))) (node (node (node (node (lf 873787397950718084) (lf 16912449566) (lf 873787397950718084) (lf 873787397950718084)) (lf 16174686383) (lf 66526963769431) (lf 8523849841)) (node (node (lf 10035389090457605734408) (lf 13087719478) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11658900734477227884572) (lf 1876069) (lf 3457321)) (node (node (lf 52228882915351) (lf 15301640288) (lf 52228882915351) (lf 52228882915351)) (lf 127007486189767) (lf 136904835899561) (lf 3359067)) (node (lf 128104447402149) (lf 6376005711) (lf 1085497268139327664) (lf 3359103))) (node (node (node (lf 1543577607) (lf 786467) (lf 1543577607) (lf 1543577607)) (lf 33538661720085) (lf 8255152219) (lf 3252619)) (node (node (lf 46732801122309) (lf 14228676692) (lf 46732801122309) (lf 46732801122309)) (lf 69823216607263) (lf 129757741613220) (lf 3473717)) (node (node (lf 29139809902597) (lf 15772467302) (lf 29139809902597) (lf 29139809902597)) (lf 48933166964745) (lf 68727060930661) (lf 3228003)) (node (lf 1532079) (lf 53331750395977) (lf 8389566549) (lf 548880))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (lf 30239992635415) (lf 68725987057693) (lf 3244303)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 811075) (lf 66527500755045) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 138555109113976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8560262142083443753096) (lf 1957999) (lf 3195245)) (node (lf 15906349229) (lf 6107586579) (lf 2039929) (lf 12214255644))) (node (node (node (lf 24740957921293) (lf 139649252048936) (lf 24740957921293) (lf 24740957921293)) (lf 4228341787) (lf 52232909938719) (lf 3522845)) (node (node (lf 118757323341960) (lf 125358553464916) (lf 118757323341960) (lf 118757323341960)) (lf 117111478853765) (lf 66528037642281) (lf 3244363)) (node (lf 127005875314855) (lf 5436448837) (lf 9372022478413690945710) (lf 3408249)) (node (lf 16040468655) (lf 1761367) (lf 114852565098911132447113276) (lf 1335326))))) (node (node (node (node (node (lf 155655) (lf 1597470) (lf 155655) (lf 155655)) (lf 8781505959783715618958) (lf 12617996333166656897046) (lf 139104060407996)) (node (node (lf 1171471) (lf 117659824472116) (lf 1171471) (lf 1171471)) (lf 12819341499) (lf 140202699612375) (lf 3522847)) (node (node (lf 10404369013426366930962) (lf 136353669906516) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8412634141899923931268) (lf 128108608659657) (lf 3391829)) (node (lf 8486285992611741450374) (lf 5167947789) (lf 7584210993) (lf 3539321))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (lf 1080961229026328744) (lf 66526963769417) (lf 8389599345)) (node (node (lf 5570224147) (lf 125356540198966) (lf 5570224147) (lf 5570224147)) (lf 12685058221) (lf 107598678076773038304280644) (lf 3260715)) (node (node (lf 10551960982613777367054) (lf 16643981408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 127008023109831) (lf 136904835670185) (lf 3318163)) (node (lf 1044931881915957384) (lf 6375989263) (lf 1007699) (lf 3506559))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 93091568025196665124454420) (lf 14967087323) (lf 3375365)) (node (node (lf 12147925125) (lf 15301640259) (lf 12147925125) (lf 12147925125)) (lf 17114325175) (lf 61029808365607) (lf 3473719)) (node (node (lf 88255274378863047984037892) (lf 16107044971) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912455614661) (lf 110016824868412175078228012) (lf 3424613)) (node (lf 3288703013) (lf 62128917192721) (lf 2089209) (lf 15435874320))) (node (node (node (lf 40134925950981) (lf 109962437656616) (lf 40134925950981) (lf 40134925950981)) (lf 11437260579666835849238) (lf 139103053766869) (lf 3178773)) (node (node (lf 14429642899) (lf 13422559304) (lf 14429642899) (lf 14429642899)) (lf 55530505183301) (lf 62129454243881) (lf 3342661)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 69826438291503) (lf 3211631)) (node (lf 3288719375) (lf 102762974726248130400632852) (lf 8523849851) (lf 14362001436)))) (node (node (node (node (lf 1335429) (lf 786462) (lf 1335429) (lf 1335429)) (lf 26941055115281) (lf 14967038151) (lf 8523735103)) (node (node (lf 25840603750407) (lf 12080472116) (lf 25840603750407) (lf 25840603750407)) (lf 33539064504349) (lf 139652943757518) (lf 3309861)) (node (node (lf 14631256219) (lf 125358687682646) (lf 14631256219) (lf 14631256219)) (lf 56630151028807) (lf 136904835915977) (lf 3539285)) (node (lf 22542605918217) (lf 15906513101) (lf 132507192107185) (lf 3309947))) (node (node (node (lf 11074084997) (lf 1597603) (lf 11074084997) (lf 11074084997)) (lf 3959873587) (lf 16711885015) (lf 1729451534465302640)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 1135011022429913260) (lf 130307766132933) (lf 3457327)) (node (node (lf 417827) (lf 15301697636) (lf 417827) (lf 417827)) (lf 7896134315035445444742) (lf 893035) (lf 3440993)) (node (lf 483375) (lf 14027448463) (lf 679987) (lf 3342721))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 12617949332) (lf 53332555817045) (lf 3514795)) (node (node (lf 954862087049461892) (lf 1925187) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564849) (lf 13208364209916567371814) (lf 3391803)) (node (node (lf 99517145063557) (lf 16912449643) (lf 99517145063557) (lf 99517145063557)) (lf 114912455598217) (lf 139104396091597) (lf 3359079)) (node (lf 4094009357) (lf 114912791199944) (lf 2089191) (lf 16912449552))) (node (node (node (lf 13490004103) (lf 125355600674856) (lf 13490004103) (lf 13490004103)) (lf 66524279136309) (lf 1826911) (lf 3162395)) (node (node (lf 963870385950048390) (lf 15772221512) (lf 963870385950048390) (lf 963870385950048390)) (lf 55531042086981) (lf 66528037642341) (lf 3375433)) (node (lf 56628540137479) (lf 1925325) (lf 140203907735783) (lf 3457393)) (node (lf 7449468967) (lf 121510599237781) (lf 8523833403) (lf 876572)))) (node (node (node (node (lf 1597575) (lf 1925150) (lf 1597575) (lf 1597575)) (lf 11216124826914795126800) (lf 48934106603593) (lf 140203773386943)) (node (node (lf 13825597574) (lf 138550545711156) (lf 13825597574) (lf 13825597574)) (lf 68723570810925) (lf 12986944728738600517712) (lf 3309863)) (node (node (lf 10478164998020038606868) (lf 136353804124246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 56630687883271) (lf 132506789388489) (lf 3473751)) (node (lf 89464347826477860678565896) (lf 15906480269) (lf 8892402629997261095088) (lf 3441021))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (lf 29140480991253) (lf 16711885001) (lf 3187075)) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (lf 34638307647519) (lf 129757943210180) (lf 3375413)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 1941739) (lf 3539297)) (node (lf 1532077) (lf 14966972559) (lf 8121131093) (lf 11274616848))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 68725987057749) (lf 3178761)) (node (node (lf 47832446984211) (lf 16643981379) (lf 47832446984211) (lf 47832446984211)) (lf 565315) (lf 1071984270166769830) (lf 3277119)) (node (node (lf 125906229436549) (lf 136355548954736) (lf 125906229436549) (lf 125906229436549)) (lf 8560226109437932765320) (lf 8855504637150434525356) (lf 3506535)) (node (lf 15906250925) (lf 5704933395) (lf 1892535) (lf 1335324))) (node (node (node (lf 13490266249) (lf 131952670539816) (lf 13490266249) (lf 13490266249)) (lf 4228358203) (lf 53332690001951) (lf 3391773)) (node (node (lf 1220745) (lf 139651399532616) (lf 1220745) (lf 1220745)) (lf 97926681115943859833552900) (lf 66527500738601) (lf 3490121)) (node (lf 96218610196615) (lf 1794243) (lf 140203907735727) (lf 3539315)) (node (lf 91277957943850287122137102) (lf 118761551593620) (lf 8389615725) (lf 16912449564)))) (node (node (node (node (lf 1089541) (lf 17046683678) (lf 1089541) (lf 1089541)) (lf 11879686313) (lf 66526426882121) (lf 8523849825)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 11658900734476825231388) (lf 59930162520133) (lf 3522857)) (node (node (lf 52231030431759) (lf 15435874400) (lf 52231030431759) (lf 52231030431759)) (lf 113812943986823) (lf 128108474212521) (lf 3178845)) (node (lf 128104447385737) (lf 6375989319) (lf 958563) (lf 3383707))) (node (node (node (lf 4764803079) (lf 1335392) (lf 4764803079) (lf 4764803079)) (lf 93089501971846011145191444) (lf 6376087635) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3506485)) (node (node (lf 55528894308389) (lf 131956831289446) (lf 55528894308389) (lf 55528894308389)) (lf 99135754527527676485877828) (lf 62129722662957) (lf 3309923)) (node (lf 1925295) (lf 62127843418185) (lf 8389566517) (lf 1597456))) (node (node (node (lf 22541129293831) (lf 98967321215016) (lf 22541129293831) (lf 22541129293831)) (lf 34638307581975) (lf 68725718556749) (lf 3326223)) (node (node (lf 47832446984199) (lf 17046683715) (lf 47832446984199) (lf 47832446984199)) (lf 1614019) (lf 57731273498697) (lf 3178821)) (node (node (lf 8412526040113556504708) (lf 139654620758136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 647245) (lf 69826572574823) (lf 3244397)) (node (lf 15906218125) (lf 1744981) (lf 8121032761) (lf 548892))) (node (node (node (lf 42333143965709) (lf 100067638165556) (lf 42333143965709) (lf 42333143965709)) (lf 8254906427) (lf 69825364418639) (lf 3359007)) (node (node (lf 17044376608787) (lf 126458065109076) (lf 17044376608787) (lf 17044376608787)) (lf 125907571875973) (lf 62129453998121) (lf 3293515)) (node (lf 127004935774343) (lf 6241787981) (lf 1974385) (lf 3424633)) (node (lf 12819226791) (lf 52232775721031) (lf 139104127525053) (lf 11274616862))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362654) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 12617969311018801217558) (lf 2089087)) (node (node (lf 17043571204103) (lf 12080382004) (lf 17043571204103) (lf 17043571204103)) (lf 12685107355) (lf 122610177982670) (lf 3178789)) (node (node (lf 10404369013426501148690) (lf 138552693194836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8412670172895966150788) (lf 136905372803303) (lf 3424597)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 7584194609) (lf 3187075))) (node (node (node (lf 4630683653) (lf 12214255651) (lf 4630683653) (lf 4630683653)) (lf 3691421747) (lf 119311441764553) (lf 8389599329)) (node (node (lf 82814444134824463330082835) (lf 126456051843126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16980091061) (lf 107598678076773038304280612) (lf 3309867)) (node (node (lf 1335331) (lf 16912449632) (lf 1335331) (lf 1335331)) (lf 118211393151111) (lf 9150666052579048063176) (lf 3342687)) (node (lf 1044931881915941000) (lf 14027448519) (lf 1007667) (lf 3539327))) (node (node (node (lf 9597689991) (lf 1925155) (lf 9597689991) (lf 9597689991)) (lf 93091568025198314593222676) (lf 14832853147) (lf 3416479)) (node (node (lf 14295408773) (lf 15302418532) (lf 14295408773) (lf 14295408773)) (lf 17114325167) (lf 56631493189671) (lf 3506487)) (node (node (lf 88255274414894044026257412) (lf 16108052592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 110514274869385) (lf 139104396091621) (lf 3457381)) (node (lf 4094042157) (lf 101553901283135817486237712) (lf 2040039) (lf 1925136))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 11437260579116744491030) (lf 139103053717709) (lf 3227925)) (node (node (lf 12282159239) (lf 125357748158536) (lf 12282159239) (lf 12282159239)) (lf 55531042054213) (lf 66527500755017) (lf 3211591)) (node (lf 56628540153895) (lf 1695949) (lf 110620845065368920025317422) (lf 3244399)) (node (lf 7449485359) (lf 102762974708232082422267924) (lf 8389615707) (lf 786460)))) (node (node (node (node (lf 1597573) (lf 15301640222) (lf 1597573) (lf 1597573)) (lf 62125695672361) (lf 999917878962077846) (lf 69827243532351)) (node (node (lf 9961593105863934074886) (lf 15772057652) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723570860085) (lf 6510338141) (lf 3162407)) (node (node (lf 33537051025429) (lf 126458199326806) (lf 33537051025429) (lf 33537051025429)) (lf 56630687899719) (lf 136904835915945) (lf 3359063)) (node (lf 89464347826477860678582308) (lf 14832738501) (lf 132507057856689) (lf 3342715))) (node (node (node (lf 13221568645) (lf 13422362659) (lf 13221568645) (lf 13221568645)) (lf 3691405331) (lf 136903762026697) (lf 1729451534465237088)) (node (node (lf 29139004465171) (lf 136351656640566) (lf 29139004465171) (lf 29139004465171)) (lf 1564735) (lf 130307766132901) (lf 3178801)) (node (node (lf 811043) (lf 15772450916) (lf 811043) (lf 811043)) (lf 8486430125394151096454) (lf 909419) (lf 3473761)) (node (lf 876603) (lf 14966972615) (lf 13651140117477859147826) (lf 245776))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 12148048020) (lf 68725718605909) (lf 3522821)) (node (node (lf 1237015) (lf 1925315) (lf 1237015) (lf 1237015)) (lf 1548465) (lf 13208337187768711561254) (lf 3178813)) (node (node (lf 125906229469349) (lf 16913358972) (lf 125906229469349) (lf 125906229469349)) (lf 128107668971721) (lf 139104396091565) (lf 3408231)) (node (lf 7315365933) (lf 131955422773452) (lf 2089175) (lf 17046683664))) (node (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 66524279136297) (lf 53332690034775) (lf 3244315)) (node (node (lf 1237141) (lf 131954818023496) (lf 1237141) (lf 1237141)) (lf 55531042021381) (lf 62129454227529) (lf 3408201)) (node (lf 88858040197222780681601030) (lf 1695939) (lf 132507192058063) (lf 3482023)) (node (lf 4228243471) (lf 121510330671253) (lf 8255135803) (lf 1925148)))) (node (node (node (node (lf 1335443) (lf 16107044894) (lf 1335443) (lf 1335443)) (lf 11879702697) (lf 66526426882133) (lf 140203706269886)) (node (node (lf 44531361898505) (lf 139650057355316) (lf 44531361898505) (lf 44531361898505)) (lf 68723570810909) (lf 6913040483) (lf 3375401)) (node (node (lf 10478164998020038606860) (lf 138552827412566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 98531217785703672605851654) (lf 132506789388457) (lf 3490135)) (node (lf 97318121824421) (lf 1695823) (lf 1085498367919390896) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538930286629) (lf 1794139) (lf 3195139)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 69823216672815) (lf 129757943210148) (lf 3391797)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 48933166964805) (lf 1958123) (lf 3162467)) (node (lf 1925293) (lf 1712209) (lf 8121131061) (lf 12080021520))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 34638441930791) (lf 53332555767837) (lf 3178765)) (node (node (lf 30238650327047) (lf 16644595832) (lf 30238650327047) (lf 30238650327047)) (lf 581699) (lf 1908841) (lf 3326271)) (node (node (lf 6641602578041397330052) (lf 138554572243056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8560262138234951729288) (lf 9298240007368015970476) (lf 3539303)) (node (lf 12684992677) (lf 6107619411) (lf 1761463) (lf 11274616860))) (node (node (node (lf 900812293645844612) (lf 136350717116456) (lf 900812293645844612) (lf 900812293645844612)) (lf 4094124083) (lf 69825498701855) (lf 3440925)) (node (node (lf 1777813) (lf 117661971955796) (lf 1777813) (lf 1777813)) (lf 117111747322053) (lf 57731139051561) (lf 3162443)) (node (lf 127005338443943) (lf 1925339) (lf 132507191861423) (lf 3252619)) (node (lf 11879702695) (lf 120960574849172) (lf 68727732019293) (lf 17046683676)))) (node (node (node (node (lf 1409359877) (lf 11274616867) (lf 1409359877) (lf 1409359877)) (lf 132503030833321) (lf 53332287332425) (lf 8523817073)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 12685107381) (lf 59930162520101) (lf 3162411)) (node (node (lf 10551816850382935736334) (lf 876640) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 127008023060679) (lf 136905372803273) (lf 3277149)) (node (lf 792726454291169416) (lf 7449731143) (lf 958547) (lf 3408255))) (node (node (node (lf 4764852231) (lf 15301640227) (lf 4764852231) (lf 4764852231)) (lf 93091568025198314593337380) (lf 8255168603) (lf 3293443)) (node (node (lf 12147925139) (lf 14362894422) (lf 12147925139) (lf 12147925139)) (lf 12819325111) (lf 1892455) (lf 3522869)) (node (node (lf 55528088969221) (lf 136354877866086) (lf 55528088969221) (lf 55528088969221)) (lf 99135754527523827993837576) (lf 68726792429645) (lf 3342691)) (node (lf 1532067) (lf 53331750395921) (lf 7852564565) (lf 13422362640))) (node (node (node (lf 40134925950983) (lf 100066832859176) (lf 40134925950983) (lf 40134925950983)) (lf 11437260579666835947558) (lf 51132995575837) (lf 3522833)) (node (node (lf 10256632915856606773254) (lf 17047249022) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1630403) (lf 57731273498665) (lf 3227973)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 745549) (lf 62129856897103) (lf 3309933)) (node (lf 1433647) (lf 51132995510293) (lf 13872496542763149099064) (lf 1597468))) (node (node (node (lf 24740957888517) (lf 12080144436) (lf 24740957888517) (lf 24740957888517)) (lf 3959840795) (lf 52232641437727) (lf 3408159)) (node (node (lf 32437673631771) (lf 14227955796) (lf 32437673631771) (lf 32437673631771)) (lf 125908377247941) (lf 66527500509225) (lf 3342667)) (node (lf 100617059360903) (lf 7315529805) (lf 7584211053) (lf 3449251)) (node (lf 16040452263) (lf 48934106488855) (lf 16980476124) (lf 12080021534))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23822f8c5330be1 0x100a4b0c4250842 0x100a4b1c30f0832 0x22b24b2c31308e2) (w 0x23e24b3c8a709c2 0x242a4b4c8f70836 0x25a64b48421082e 0x7024b5c3d10809)) (q (w 0x1d0a4b6c2c1058e 0x1e74387496f8f26 0x98a4b9c6ed12e3 0x1d4c36384cf0b56) (w 0x1c5438b864b0c9a 0xc3c27581670812 0x25d63ce86c08c97 0x97a3c8c7930f21))) (q (q (w 0x5140d882b702c2 0x18d431d86870d46 0x25de00386330c72 0xfcc2a380330609) (w 0x4224bcc5ff07e2 0x16b420240a98152 0x25f6113826092f7 0x10541f2497f81b6)) (q (w 0x1e743cd498187a2 0x105406d84068f37 0xbec1fa498387a2 0x151c44449858196) (w 0x23ea4c3c891112a 0x262648189070a8e 0x262e219843511c1 0x262c47884311209)))) (q (q (q (w 0x263e21a88e4931b 0x1e4c33a4991924a 0x220421888828ceb 0x265606483f29327) (w 0x265e387879d0e05 0x26662e2860112bd 0x1ae635c877f0ced 0x171447a851f12b1)) (q (w 0xa9c301499b8bc6 0x267e3ce8728933b 0x105c201899707cd 0x16ba4d0c3d10b6a) (w 0x23e23b8c6530ee2 0x242a4d1c8e50862 0x1c524d2c8e50856 0x1ad24d3c7530ede))) (q (q (w 0x26ae12f89a992ea 0x12a24d6c5250bc5 0x1e4c38249af8b52 0x12524d9c72b1363) (w 0x151c25a49b58e52 0x267e4cf870e936f 0x9b412149b9892a 0x46435c82449377)) (q (w 0x1cc639987308d73 0x41e2208281020d 0x1252220c77f0e0d 0xbdc1f849b39366) (w 0x2274218889e937b 0x270626d891a937f 0x178a06fc66901bd 0x8740e046698a3e))))) (q (q (q (q (w 0x220421a88929387 0x7bc0f5825e938b 0x2726360825e938f 0x8f24ddc2271375) (w 0x246211ec2470b42 0x16862e282478b92 0x272e43380c910b9 0x273644980c91209)) (q (w 0x3ea4e7c5470c09 0x193433c49d18192 0x225c06489088c9b 0x1a9c39286fc8cf3) (w 0x7024e9c1b106ca 0xa8415485370aea 0x9324eac6010b26 0x88c16849d78186))) (q (q (w 0x276e190801a93b3 0x151c4eec5750b25 0xf8c2cf83ea93bf 0x6c432186a887c7) (w 0x9b44d589ba87d7 0x1adc3c9877a8d53 0x27864ce87f49357 0x89c35449e38fb2)) (q (w 0x27960bc82688d53 0xd624f3c5ab0951 0x1ada4f4c3570712 0x235c00d46b78f26) (w 0x1ccc35e48d790a6 0x27b612189eb8e16 0x27be21584351229 0x27bc478842d11c5)))) (q (q (q (w 0x1d1c3b7870893df 0x27ce25483e713e3 0x1c2a4fac17304d1 0xb7c4ed470b8e66) (w 0x27de11181a693b7 0x27e609881330345 0x1df24fdc5390c09 0x26c43bd477d8efe)) (q (w 0x27fe3ce874c93fb 0x280e2678a018e82 0x692353c6a70361 0x15ea502c51102fa) (w 0x5240d34a078762 0x87c2cd4a09843a 0x201400d4a0b8a9e 0x175c41448058ff6))) (q (q (w 0x69c0ec8592941b 0x106c2044a0f8a46 0x148c11181a49423 0x285617c84b89427) (w 0xfc250bc5ad0481 0x1dfc3784a198896 0x1bc41a04a1b8e5a 0x192639680670c92)) (q (w 0x1a8c378c7770c71 0x7642ab4a1d800e 0x7022abc4b50972 0x1bea151c2a30556) (w 0x1bc61b280070de2 0x1bea50fc227047d 0x11cc2014a218eee 0x2896145824c9447)))))) (q (q (q (q (q (w 0x12a2513c22704bd 0x190c3204a29827a 0xf842d484a48c83 0x190e32387050e86) (w 0x1b1c323c7330e2d 0x28ae09e818e8e87 0x2e41f244f189e2 0x100a516c5c308ae)) (q (w 0x1d0c2044a2f87a2 0x28ce3a182629463 0xf8237ac7330de9 0x11043ca4a3585ce) (w 0x18ec31c80068883 0x18ee32989c88c73 0xf441f289971445 0x7f40fb82d08f2b))) (q (q (w 0x28de1e685909393 0x28e612185ad07c9 0x156251dc3b70b21 0x28f62c98599071a) (w 0x222251fc3b70b31 0x1a72520c88105ce 0x1944364469d8ca2 0x290e0bb81c08d93)) (q (w 0x6c2328c6510d7d 0x1a8c0d846bf943a 0x28762d5825e8d47 0x70237dc6fb06c9) (w 0x1dbc3b64a45853e 0xb9c277833c8edb 0x291e4b786ee89df 0x932524c96f0d31)))) (q (q (q (w 0x75c1264a4b8062 0x1bce3b786f2949b 0x1a527c553096d 0x1a6a319c6350c66) (w 0x28cc20346358ede 0x29461e88a228d37 0xd6a529c22704c5 0x13dc0c84a5585ee)) (q (w 0x1b041314a57827a 0x1e1c33646538ca6 0x170c22b87948cdb 0x296621685e28d83) (w 0x178a360c0b90d81 0x1e7434b4a5b886a 0x129c4f883e494bb 0x99c3a1840694bf))) (q (q (w 0x29161528a448e87 0x902530c62912b1 0xb841fc4a639352 0x299e34e818e94cb) (w 0x129a534c79d0e81 0x1d0a535c2430b56 0x164a536c2b901b6 0x184a537c599071a)) (q (w 0x132a538c4cb0b46 0x2602539c4070b52 0x12bc1254a7588c2 0xf9253bc5e30c02) (w 0x4044e94a7988c2 0x292c1254a7b81fe 0x25ac4cb83e49497 0xa9c4a78a4494fb))))) (q (q (q (q (w 0x2a06056824c94ff 0x92a541c2e10975 0x1d3a542c1b502b2 0x15944e94a878f26) (w 0x16a42674a898ac6 0x25ce4b9833e9517 0x10544c08997080d 0x102a4c0c3d1061e)) (q (w 0x1b1438a82670b5a 0x184c2d38266951b 0x1dfc3b787a10d8a 0x133a3a8c7510ea6) (w 0x1c5c2d587330eaa 0x2a3238bc4070e86 0x1d0e15c80db0902 0x17ea3a8c7510999))) (q (q (w 0x1e861f484418882 0x251a3a2c77f0e89 0x1292546c8ed0a3e 0x14e430049f193e2) (w 0x1d4e3b78752951f 0xf9a543ca870e09 0xccc1e88a41082a 0x1d3652e874c9523)) (q (w 0x2976459826b112d 0x1afa549c08914f5 0x3fc07e80870112 0x1d1a54ac121024a) (w 0x141c2f147478ede 0xf842258602952f 0x2a6e54584069533 0x102454ec9710ef1)))) (q (q (q (w 0x13fc27488e8953f 0x2a8e2a386009543 0x2a96489830f11dd 0x101c2548a690e1d) (w 0x29a624b830f05ce 0xd0a553c0c907e9 0x19040034aa985c2 0x46403d8a7a8c83)) (q (w 0x19c1a14aab822a 0x2abe1878716955b 0x2ac645680db102d 0x19dc201811b0229) (w 0x1c1c3c9877f0e22 0x554127411b8e0a 0xf8408881208e0b 0x1dfc381868107ce))) (q (q (w 0x101438787130f3a 0x16fc1e8841505ce 0x1a0624b84cc8223 0x3b2383ca4d049d) (w 0x133a387c00b0012 0x1dfe1878713892e 0x93c1fa82f902b1 0x2ace20a896a949b)) (q (w 0x16c420b83d114f1 0x283612a8a0c956b 0x2ade15482a10381 0x2ae62e180b914f1) (w 0xab60d981bb0559 0xfd253ec3d114f9 0xc3c2014abb805e 0x1a1636d8684957b))))))) (q (q (q (q (q (q (w 0x2afe449826f10f9 0x2b06138826b115d 0x288436f4abf957e 0x23ba510c2f306ca) (w 0x22c2561c4ff09f6 0x229a562c81b01b6 0x24d2563c81101b6 0x60a564c8f305ce)) (q (w 0x14dc2bd41838266 0xcc616f83308af7 0xcba195c2df0655 0xb7c196432f85be) (w 0xc1e16e8306865b 0xc12181c2dd0605 0x4cc0c3430585ba 0x6160998184830f))) (q (q (w 0x15622aac5350aa9 0x4c40ac45598a6a 0x55e098815682b3 0x5720adc13102b5) (w 0x14dc503415d8262 0x2b2e2148aa6940f 0x150a2a2c52d0a89 0x4ac0b745438a5a)) (q (w 0x5c6095817082df 0xbd2118c12d0461 0xb5417942f585aa 0xc5e16b831685e7) (w 0xbc22b4c52f0ad1 0x14bc2b542f185aa 0x159e29785668ad7 0x51224cc5310931)))) (q (q (q (w 0x4a40a341458252 0x26ee2db89ba828f 0x2942502c06f1409 0x13743bf4a518826) (w 0x1aa62db86a88eff 0x283a53cc5bb14f1 0x104c3ca421f843e 0x6fe0df8a848f2b)) (q (w 0x2a224bcc37512f1 0x4a44bb4a0f8a5e 0x18fe31f800692ef 0x1a31bc637000d) (w 0x191401540078c7a 0xae327802a8c7b 0x29a322c661014d 0x1a7c0d840a78cc6))) (q (q (w 0x198635081b08c9f 0x7420d8c6a50361 0x1ab40fa41d18d56 0x198e358823083eb) (w 0xa0a118c6b30461 0x1b34141469f8d96 0x1a8637b83648507 0xd92352c6f906c9)) (q (w 0x1bfc1b246ab8dfa 0x110e38d844286cb 0x1262356c73b0931 0x1ce424c46b18e7e) (w 0x1b2e39e84988d67 0x16ba24cc7370931 0x1dd42d746cd8ee6 0x1bde3c585f08b5f))))) (q (q (q (q (w 0x17c237cc78f0be1 0x1e7433e45f18f1a 0x1a7e3ce869e8cfb 0xa0a221c79d0885) (w 0x1e4c36642838f26 0x7d63b781f48d9b 0x1912341c7330d05 0x1b6c33d46458e66)) (q (w 0x197e36d865e8cf7 0x29a015c6db0055 0x1b6c0e840a78db6 0x1a3e3c3868e83a3) (w 0x193a36dc7870ec5 0x1e1c350464f8f0e 0x12663c384988d43 0x1d6a344c7890d11))) (q (q (w 0x1e2431b46fd8f12 0x19863c486608c6f 0x1aca352c7890d49 0x1ddc33346b38f12) (w 0x1a2e3bb868a8ccf 0x1b7a349c7770d25 0x1ddc37446df8eee 0x1ab63bb86ac8dd3)) (q (w 0x1a370c7690dc1 0x1da40d840078ed2 0x1b8e39286e28363 0x1aaa31fc7250c7d) (w 0x1b6436b46ab8e4a 0x197636c865c8daf 0x6a369c6d90da5 0xdbc00d46d9919e)))) (q (q (q (w 0xb7616e801a86df 0x6a169c2d30035 0xda400d42df85be 0xdd61ba801a86d3) (w 0x6a37fc8630035 0x22dc00d471b918e 0x1cce45d801a8e4b 0x6a39bc8db0035)) (q (w 0x234c00d473991be 0x1cf645f801a8e77 0x6a39fc89b0035 0x230c00d475b9196) (w 0x1da63de801a8ec7 0xde200dc7df0035 0x20b41bc40198032 0x3e00783788edf))) (q (q (w 0x1dba00ac01506f1 0x212c36c43799096 0xb4e41582d28db3 0x1b2a358c12f0d61) (w 0x4bc24c46cb825e 0x1ace09786b28933 0x1bfa356c12f0d59 0x210438d46ff9042)) (q (w 0x1c9641887248e37 0x1cda399c8350e65 0x216c39c473790ae 0x1cee427873a8e73) (w 0x1cfa39ec8390e79 0x21143ad473f9052 0x1d8e41e87628eb7 0x6a3b4c7b30ed1)))))) (q (q (q (q (q (w 0x104c360401b8faa 0x1dbe1b589788d83 0x29aa3b9c4dd14d1 0x4f42554775827a) (w 0x4f44f3823e8eef 0x8ac11486be8f0f 0x1e2611e82410276 0x93c383802d02b1)) (q (w 0x1adc4b787868f17 0x6446b47878b82 0x1e364a5800f002a 0x1e3e07380e305b9) (w 0x1e4e07380e311ad 0x26023cec6c904c1 0x2e414b8ab90236 0x46e230830f07a2))) (q (q (w 0x15543d9c1db0c05 0x68c0e9815c8f7b 0xae4136897e8fbf 0x212e0a7824e905b) (w 0x218e2da85b311f5 0x14b40e4838313a5 0x222a44dc4a70952 0x164a45bc881061e)) (q (w 0x18e245dc50b0ada 0x101420483d90622 0x22442ae888a917f 0x24dc17388f49187) (w 0x1e3c16f8356918f 0x93a3c7c0e301ce 0x13cc49b48cb829a 0x13e447348cf91ea)))) (q (q (q (w 0x105c4b548d389da 0x136c276893c91b7 0x1ef63de85fe91bf 0x25e62d885b31269) (w 0x279e2d985b71111 0x49208dc4150235 0x49404581211526 0x89c531897e94d3)) (q (w 0x29ae17083f694c7 0x6fe0df80310495 0x1bc2542c6dd05e1 0x2572378c3d507a6) (w 0x4d42544a898c3a 0xf8405685a904a6 0x1552549c5bf07c6 0x25bc5494acd83b2))) (q (q (w 0xe4c5664a939362 0x2b3630086030496 0x2b3e0b181690d7d 0x13320dfc1bf0499) (w 0x2b4624b855d02ce 0x1a02051c0a30205 0x4a40c74ad382ce 0x8bc1304ad58256)) (q (w 0x2b6631a878095af 0x133a56dc44b13f5 0xc741a94add82ce 0x26f623389bc95bf) (w 0x1ce2570c16504c5 0x2b8e4a9800f002a 0x125c572c55d0995 0x236429d84a495cf))))) (q (q (q (q (w 0x2ba616a82db118a 0x9d415e81b10da9 0x2bae05683f28363 0x2bb616c82d507c1) (w 0x150a577c54f0c01 0x2bc629686a10eb2 0x85610a864f0d5d 0x150a579c0270955)) (q (w 0x19043724af58392 0x2bde16a802705e2 0x99257cc531094d 0x97a57dc1e303c2) (w 0xbb43214afd83c6 0x10c26746438a7e 0x79c0f0868095ff 0x2c0e15382509603))) (q (q (w 0x177c25387470f01 0x932582c5b3092e 0x10457f4b07854e 0x2c2613e82bc95ff) (w 0x2bca585c4970949 0xa9c3004af3827e 0x2c3e153824a961b 0x2c461c083870955)) (q (w 0x14b457a83eb0ec1 0x2c4e2b6861687d7 0x2bfa58ac99d11b1 0x14e42ff4b17892e) (w 0x2be62968af89633 0x56258dc03505b9 0x940c84b1d8a9e 0x2c8601a8306963f)))) (q (q (q (w 0x29fa591c6f50f05 0x2c6a53fc2a710ae 0xe3c2354b1b8262 0x1d4c3c04b2587ea) (w 0xaae1558aee964f 0x6400780150e79 0xb0c1684b299222 0x30c3838a4c9657)) (q (w 0xf4c1f04a4d930a 0x12a45248190965b 0x133a524c49702ce 0x125c26f8ad3073e) (w 0xf2c3c64b2f82ce 0xe3c1824b318792 0x30c599c3f307ea 0x1b243ab4b358016))) (q (q (w 0x18ee31d8696966f 0x2b8e4a9801915c5 0x70259cc72f0929 0x92a110c2210436) (w 0xaac4b64b3b8262 0x2cf611082d08557 0x129259fc72b0929 0x5439d4b4192de)) (q (w 0x12925a1c9470032 0xc1c1ab4b4586f6 0x27a41e74b4793d2 0xa2c54749e986b2) (w 0x153423385fe951f 0x2cf60df8b3c9693 0x18045258b1d0495 0xb9429f84a49497)))))))) (q (q (q (q (q (q (q (w 0xe44182453f8b72 0x1d2438583e0963b 0xb5419e88b49697 0x16d453e4b4d85ae) (w 0x19a62178668969f 0x2d460af80cf04d1 0x1e825a9c5470bfd 0x17ea3d0c5a30b52)) (q (w 0x1c2c3cb83e90b4a 0x1e5e25287490e8e 0x16943a4870b07d1 0x16e43d085fb094a) (w 0x16a412c84ce96ab 0x25c44ff84030812 0x147c311887496af 0x2d6e310887a96b3))) (q (q (w 0x21ea5aec62710f1 0x21ac3fe84770b8a 0x12541708a1896bf 0x1bb450cc729067a) (w 0x106418783c316ae 0x21d428f87b510ca 0x217c437887b0c46 0x172c2e385c509ae)) (q (w 0x2d7c2e485e310d2 0x17445ad4b5790d6 0x5fe0bf826896b7 0x2d7e1368b5b10bd) (w 0x2d5e4358b5710ee 0x21da5adcb5b10d5 0x21da5adcb5b0b96 0x28b43eb4b618c42)))) (q (q (q (w 0x10143888b639362 0x104c3fe80db08ea 0x219c435886907a2 0x2d5e5ad885f16ae) (w 0x2d5a5b2c61d10f5 0x217c13688770b92 0x144c5254b5796b6 0x188c43c8875054e)) (q (w 0x178c2e2887b0c3a 0x18042a38b3c96cf 0x21e443a82a70556 0x1884313862b10f6) (w 0x21cc5b3887716d3 0x36c46d4b679042 0x2194273886e96d7 0x2d5c5b3885c96db))) (q (q (w 0x292c5664b5790d6 0xd4258815896cf 0x20844398b6896df 0x18cc36e82f296d3) (w 0x2dce383815896e3 0x2da44354b75849e 0x2d5c21a887716ef 0x2dee4d88a2c96f3)) (q (w 0x21dc5bc8b5f10b9 0x2d7e5ab886b086a 0x1ff25bcc62310f5 0x258a5bec86908ea) (w 0x2da442e4a8b9516 0x21ac216887704da 0x2df45ad885f16ae 0x13e443a4b7d90d6))))) (q (q (q (q (w 0x2e0606d8a7c96ff 0x115c5c1c0b914f9 0x21a443380db0b86 0x9b443b842d0866) (w 0x217c5ab841110d6 0x1ff43eb8b7d16b6 0x2e1e06d8ab2970b 0x10b4219886910ce)) (q (w 0x1ca44b88b6910ee 0xa9c43c845b092a 0x1ff41e18b8510ba 0x104443587d70f6a) (w 0x217c5be8b5f10ca 0x1ff25b4cb5716b6 0x171443b4b8981b6 0xf0c3da4b7796ee))) (q (q (w 0x36c4b88ab28f6b 0x219c24a87fd0e52 0x1044216843310d2 0x2d5c5ad885f16fa) (w 0x21ac5af88650f6a 0x2ddc43d886b16c2 0x8cc4e5824c8f6b 0x272c22b87d69397)) (q (w 0x1ed65b4886b0f6a 0x1ed63da8b8510b9 0x28d24e5c2390951 0x258c4cb8a358b7e) (w 0x32c06186fe96af 0x2d7e1db859696b7 0x9a25b0c30f0811 0x163c1684b6982be)))) (q (q (q (w 0x10244d384ca8b1f 0x1c1e3838b6e96ef 0x29ca5b7c2e713e5 0x185a539c97113fe) (w 0xb9c1f14b7d83f6 0x10f41f24b85883e 0x4b412f443d8872 0x25d43bc4b8b8256)) (q (w 0xfc401983f2971b 0x11542dd8aec971f 0x2e464f5824095db 0x16dc21080b9145a) (w 0x2e562ba86169727 0x18ac46e88d1058e 0x53c1294b978c42 0x6400782d29733))) (q (q (w 0x2e6e05c824085a7 0x23723ddc3c30f75 0x23625cec6210b9e 0x55a5cfc8c10c4e) (w 0x1d407d4ba183b2 0xb6c16b8adc9747 0x2c563138b14974b 0x18025d3c2f907e9)) (q (w 0x2eae2a98ba98552 0x29423cec79d0e31 0xf8445e870312e2 0xb6416b8411085a) (w 0x14344644bad85aa 0xb6c16a8a28975f 0x2ec6533874a9453 0xfd25d9c6510e95)))))) (q (q (q (q (q (w 0xfca5dac3f3071e 0x13ac5d24b25964a 0x2ee62e488bc976f 0x2ba65748a011749) (w 0x21fa5ddc327081d 0x1a0c3634bbd8b86 0x2bb620f8aec977f 0x178a5e0c547096d)) (q (w 0x16e45744bc389ae 0x149446288d110c2 0x236426b85190a3e 0x1d4c5e18ba495d3) (w 0xb6423a840b0e2a 0x21825e1c0db05ae 0x22f44018bc3135a 0x171c46488990b92))) (q (q (w 0xcf2401c4351182 0x1eee16a82d70f76 0x9025e1c06b0349 0x136c4644bc5852e) (w 0x89c1368b92978f 0xa2c153887f0fba 0x13fc2ef47dd85b2 0x2f2619183569727)) (q (w 0x2efe0908bbf04c1 0x9025e5c2270d99 0x88c2cd4bcd844e 0x39405f80aa979f) (w 0x9bc27a85de97a3 0x233400a82d297a7 0x2eee0748bba85a7 0x2f562da84170bbd)))) (q (q (q (w 0x185a5c8cb9107cd 0xfc25ebc3a90756 0x2edc4644bd98712 0x2f6e28f8507116a) (w 0x178a574cae9175d 0x138c5724baf8a42 0x17142e388dd1192 0x2ee2572c2db05ae)) (q (w 0xccc1e08b4d0832 0x2ee637984d71182 0x14344308ba51191 0x1d4c5dc88b50a4a) (w 0x28a25dcc4d71132 0xa9c5b34a298b82 0x25bc514887f17bb 0x23145d28ae90e9e))) (q (q (w 0x143428c88611192 0x28a626b88990a4a 0x106451185c511b9 0x28a445a85c9117a) (w 0xb6416b8bb90e2a 0x27fc5724a299182 0x138c2e388c895cb 0x106457286ed169a)) (q (w 0x296c46088b50782 0x296445e4ae59452 0x296a514ca2915ca 0x11cc4b14a598a3e) (w 0x17242e288bd11ba 0x23245ed87550c8e 0x178c290850710c2 0x2344460889905b2))))) (q (q (q (q (w 0x2b9640188b51452 0x12dc5d6814f1779 0x23145a985470896 0x236443087bb09ba) (w 0x1bcc3a98aed176e 0x288c38887151362 0x171c2f088dd1192 0x10cc45e88b90b8a)) (q (w 0xb5c5728411085a 0x2344460889905b2 0x178640188b51452 0x100c26d8b410e21) (w 0x173423688bd1192 0x16cc2b986170b9e 0x153c46282d312da 0x2a8c23384650a72))) (q (q (w 0x20ac16b86030c02 0xb6c16a82d9119a 0x16623ddc5e111aa 0xeac2c948038792) (w 0xbe41a848b58b36 0x28a618c83c90a2a 0xd4a572c5770b25 0x3a4207806d0752)) (q (w 0x2bb65eb859695d3 0x17f455b821b058e 0x2d062b988cd1056 0x1eec20d85cf1179) (w 0x119423382d31682 0x189c46888dd11b2 0x2354460862b0c42 0x2f1c2ef42d38bc2)))) (q (q (q (w 0x21fc2a7826d1176 0x88c16882ab12da 0x2a8c4628bd310c2 0x1dec44c88cd1056) (w 0x16d421083e11362 0xb6422582d31172 0x237431588d105aa 0x230431388d90c42)) (q (w 0x23643ee85e111aa 0x235446088990c4e 0xb4e16988b90bc2 0x1eee2f08b9f11a9) (w 0x1f763dd82d30c05 0xb6c16a84db0949 0xb542a388c485ab 0x1c44464853912de))) (q (q (w 0x11b420185cd0bfe 0x16dc3ee8ab7172e 0x234446e8b1510fe 0xb5c20d862b0c42) (w 0x230416c88cd1056 0x1eec16985e111aa 0x22f45ce88c085a7 0xb4e2f088d505a6)) (q (w 0xb56064842907e5 0x12d22f0c2f907e1 0x23723ddc4b91742 0x230416986210ba2) (w 0x21860608ba68fbb 0x177a3eec7dd11a9 0x1d450948998ef6 0x12942258b18917b))))))) (q (q (q (q (q (q (w 0x232611a86cc918b 0x9a2466c4351359 0x3241274b15858a 0xbc01980fa9633) (w 0x2d361b5848a9683 0xb4a5cbc0c9160d 0x93a3eec7dd0b96 0x22625cec14f017e)) (q (w 0x2ada44cc27112de 0x151c55185930436 0x2e864bd8262973f 0x5400780190e65) (w 0x53c1254ba59202 0x270e10b89c2975b 0x2ede0bb82190349 0x2ee601983ef060d))) (q (q (w 0x1dfc187818d067d 0xe1c21c8364977b 0xacc15b89d2978f 0x2f7e01a815697b7) (w 0x132c26781ed02dd 0x2cc05d864097c3 0x30e06180aa97c7 0x2f9627384f91279)) (q (w 0x7025f3c97b04c1 0x180c2ff81db050a 0x251c0078b42850b 0x37457081449687) (w 0x1a9c351863f0d16 0x98c022840697d3 0x1e143bc86c912e2 0xe6418b4beb81ba)))) (q (q (q (w 0x1dce1e8877297db 0xc3c3bf89a70811 0x2fc6062870497df 0x4bc095830f099d) (w 0x20cc2198aa697e7 0x25bc25482e105ce 0x13325fac12f0252 0x32c4654bf78aba)) (q (w 0x2fee17384a897f3 0x20ea5fec12f0252 0x18844284bff8c4e 0x174442c4c018b96) (w 0x2b52600cc011807 0x300441d42118422 0x232e06288ca9803 0x185a4c2c4311309))) (q (q (w 0x2ffc42a4c0588da 0x300e3108c02980f 0x1574417851f1099 0x4bc09584cd17e6) (w 0x11cc5f74c0989ae 0x17142e388591086 0x10cc4e84c0b8256 0x13bc1a0883300b6)) (q (w 0xf0406787550dea 0x1064605877f061e 0x20bc41f8843109a 0x149428d850f0a42) (w 0x20dc41d812b09ae 0x2f0442644ef8b92 0x2fcc41f84e3029e 0x28bc38a87530efe))))) (q (q (q (q (w 0x20cc4178473061e 0x10cc21a88591086 0x178c2e285c70822 0x4ac2e4883709de) (w 0x10cc41944ef9076 0x2fcc3aa864714a2 0x20ba4e8c4eb061e 0x20dc42189d1086a)) (q (w 0x17142e485c710b2 0x13bc40f883b0bc6 0x29462e2885893a3 0x300441387f90572) (w 0x303628c8b669817 0x20bc5f985c71085 0x99c3628753181a 0xa9c3fc80db1816))) (q (q (w 0x3004413812d0256 0x13be4e884d709de 0x13bc4e8c5c9106d 0x2a8c1118b3c89df) (w 0x211c09382a705a2 0x216442381270556 0x20ec27788510c42 0x2cf4315884c967b)) (q (w 0x13be41d84ef10a2 0xc0a59ec55b1809 0x187442c4c018722 0x16ec1e886cc9817) (w 0x2942606c12f025a 0x129c3a089ff1812 0x213441f85b90a76 0x143428f85191086)))) (q (q (q (w 0x13bc42a812f0252 0x294626b85c9106e 0x2fcc2dc8bf50e9d 0x141c2898843107e) (w 0x172441b84ef10aa 0x16e6528882f09ae 0x21542dc86291099 0x2fda2dcc83b09de)) (q (w 0x296a528c12f0256 0x1c445174bf58b72 0xc3c2198833181a 0x216442185e508e6) (w 0x21542f185c50b8e 0x20bc20c85b909de 0x172441b883b17ea 0x2b6656c81908b73))) (q (q (w 0x2eb25fac56d1479 0x13bc6034bf7853e 0x200a277c5b910a2 0x294442145b98ae6) (w 0x200e2e285c710b2 0x302a528c4330bc5 0x2ff2603c83b0b8a 0x20fc421877f1402)) (q (w 0x147c2898507105e 0x1fe2604c4d70256 0x30361318c0b81b6 0x105c607c26d0bbd) (w 0x2ffc60388509823 0x301e05c87d297ff 0x28b43e94c138486 0x105c27788231076)))))) (q (q (q (q (q (w 0x194411f4c1587a2 0xa2c1224c178f0a 0x306e14589fa9833 0x304a60acc1510a1) (w 0x208c2e18129025a 0xa2c1684c1389de 0x9141628223183b 0x18ac05c8859109a)) (q (w 0x209c41d87d30c42 0x304c138826d103e 0x208c2e18129025a 0x3054386865109de) (w 0x304e2e587d390a2 0xc3c1358c0b0d35 0x140c28d8843103e 0x208c1e8812d0256))) (q (q (w 0xf9a605c7d309de 0xb9c3a4870b180e 0x13bc41185c317fa 0x2ff4605883e97fb) (w 0x30725fec3d109ae 0x2b5411f82af040e 0x1b2434e86511716 0x208c1358129025a)) (q (w 0x1d5c4014ad589de 0x20bc292881f15aa 0x135c604884d17fa 0x1f4c27788230b86) (w 0xc3c53687f895ab 0x21644218435105e 0x2b542f185c50b8e 0x1f4c1e8812d0256)))) (q (q (q (w 0x20ea3e9cc13104e 0x20ca3e9c7d30826 0x29923fcc7d314a2 0x2b460c4a65815a) (w 0xb8429c83f50c02 0x19444b784a9094e 0x200c2e087570e9e 0x146c290883f109a)) (q (w 0x4b4135881f0866 0x13bc411812f0252 0xb841fa480389ae 0x90c25480ad15ab) (w 0x1d5c3a7865112de 0x210c2e0877f0866 0x146c287882f107e 0x4a4096812b0a4a))) (q (q (w 0x135c2778823025e 0x1fe42e588271006 0x2ffc42a87d31066 0x4ac3648c0c9717) (w 0x172c4138803025a 0x20cc5ff88550ff2 0x25d46064bfd8fa6 0xfd405682430d6a)) (q (w 0x2ff43a584a905c2 0x4a4096812b0866 0x1f4c4198803025e 0x2ffc42a85cb104e) (w 0x208c2e087f909ae 0x8443d8412989de 0x20bc5f987570d3a 0x140c28c884d1086))))) (q (q (q (q (w 0x207c094883f0a26 0x172c41388031716 0x2ffc42a87f909ae 0x2ada094c7d31066) (w 0x21345cf8aa30aea 0x49c310862b10b2 0x4ac6064127908e 0x1734421412b825a)) (q (w 0x2164093883f09b6 0x106c2ef862109ae 0x4ac4ba87791076 0x21442db8bff10aa) (w 0x49e27788230252 0x21440938c03104d 0x20ea093c83b0252 0x49c13688271806))) (q (q (w 0x13bc411812910a2 0x2b6a094c9d1024f 0xeac2bd412b8516 0x2162096c5930b36) (w 0x49c41b86210b9e 0xc0a093c12910a2 0x153c3024129806a 0x49e093883a825f)) (q (w 0x1b2a108c6530d69 0xb6c35644ef85b6 0x194e16d86b08a07 0x1aca24cc2db0931) (w 0xe3c5dc42db85b6 0x178621385e08d5b 0x1c4a358c43110c1 0x136c34046b389b6)))) (q (q (q (w 0x1c4e26d8b168d97 0x2f623d8c5b317a5 0x142c5db47d38716 0x200e2138a288ff3) (w 0x1dba40fc52d178d 0x1394568476f88ca 0x209e26c8ae69047 0x2c123bbc5c10eed)) (q (w 0x5c526482f89b6 0x1dce20a87729067 0x1e82321c5bb0c85 0x17043ba459d8b3a) (w 0x46e2e1811a8eeb 0x12323d0c4df1491 0x2b4a244c48906e2 0x16fc3b9448d89be))) (q (q (w 0x190e22e86428ee7 0x2d1a41bc417169d 0x24aa41dc3570066 0x2c3a41fc4e909ea) (w 0x114c1b248438292 0x17042544847889a 0x2db2426c497027a 0x226442648519542)) (q (w 0x23241f3485589b6 0x27c57f86be90b3 0x90c11f81e304ea 0x19445138263031e) (w 0x59c11386c90d3a 0x71c11f46bf824e 0x1a7432886bf031e 0x63a35fc167044e))))))))) (q (q (q (q (q (q (q (q (w 0x137c58081f10c76 0x18fa31dc48d02ce 0x98c0138aff013e 0x25bc4ba82430952) (w 0x170434c86970d6e 0x125c12a82d3044e 0x49c0b384df027a 0x1afc00f824290c3)) (q (w 0x95416982270ca2 0x179c1ea85ae8d7f 0x160457a863f05e2 0x226c01183390706) (w 0x1afc3a584a9094e 0x21840c8818f007a 0x1a9c32786e30eb2 0x2cbc12a82d30b82))) (q (q (w 0x125c0b384df099e 0x14bc09e82270c76 0x16ba1eac127091a 0x16ba1edc5ef07b6) (w 0x1b7c2f482f10de2 0x49c1c186fb15e2 0x18cc1e98a8485e3 0xbc42f783db0b5e)) (q (w 0xe0c2c081c907aa 0x1d2c25484a70672 0x95416985c10d7e 0x63c246852f165e) (w 0x137c2678191007a 0xbc6093849702ce 0x1dc21e9c5c50fed 0x50c12143db8ca6)))) (q (q (q (w 0x16be0938b708b03 0xa2c1f289eb0479 0x1b7e2ff86010896 0x12a2430ca870efd) (w 0x1bcc3a38899977a 0x28d4381870913fe 0x16fc24b841507a2 0x23261c886049137)) (q (w 0x32455387071631 0x25c45d047078866 0xe3c09449d192ea 0x151c5a984b5096e) (w 0x90c5d984a88253 0x9dc12f49eb8b82 0x2874266427784ea 0xc1250ec1e703c6))) (q (q (w 0x2ed4514c0350962 0x132a524c0c9154e 0x24da526c497061e 0x2562542c91b0c42) (w 0x257a550c62b16a6 0x39439c4ad18c4e 0xb241684ad381d2 0x2b9e27a887a95b7)) (q (w 0x332582c62b12b1 0x120a58bc0110012 0x101a597c6a50e46 0x2cdc1314b4f861e) (w 0x8bc1314b6d8efe 0x199405e422f81aa 0x51a332c1270c66 0x25b45ca4147838a))))) (q (q (q (q (w 0x1de25b8c2a5148a 0x2a745ea4b8b93a2 0x2dcc58c48db91b6 0x20325cfc0c916e7) (w 0x11ac1fb4bb38e86 0xda41ba82dd176f 0x2ef618283f69773 0x2f1e23b84751231)) (q (w 0x2f1c40584731039 0x2f4e3158956978f 0x25545ecc62912b5 0x24c427988ee97e7) (w 0x189c5e948d391a6 0x257a5f9cbf317a7 0x3244254bfd8c42 0x2ede1828bb697ff))) (q (q (w 0x10c4064836d06ee 0x189c5fe4c03854e 0x256a604c2a7180f 0x162604cc091512) (w 0x80e10185770656 0x121c1b584451779 0xcac30b8c088657 0x149c10182050126)) (q (w 0x2fca049c175054e 0x5d45e180930ff2 0x10cc21484311772 0x300c4e18a45054e) (w 0x2c64098829f17f2 0x32407982cb17fe 0xdac2238bbc8127 0x24c061c0c3021a)))) (q (q (q (w 0xa7c2188bf90192 0x2ee2049cbff01e6 0x24a5dec1310192 0xdc45db409381f2) (w 0x267c2044bb786ce 0x324049824c933f 0x2fce064824c8127 0x185a195cbb70655)) (q (w 0x173419585270406 0x5d45e186191252 0x2fe406480c30ec6 0x10cc49284290862) (w 0x270c1538927148a 0x24c41e8921053e 0x3e40798bf30596 0x1d8c0ba819e8187))) (q (q (w 0x3e40618b9d029e 0xa7c4e18a4517f2 0x24c41e892117e6 0x30e30c89288127) (w 0x5cc195c0f304d1 0x2e7459a4bb78586 0x300e312892297ff 0x111430c892916e2)) (q (w 0x26b44938b25124a 0x26541268b35054e 0x20f449080c9173a 0x15d46014b718126) (w 0xb2c1678927040a 0x20f449082a7148a 0x3ec029804f049a 0x1d8c04980c900d6)))))) (q (q (q (q (q (w 0x248a027cbf916e2 0x18644934c098c3e 0x24a45f982a71817 0x26b4524404f809e) (w 0x303616781a5033e 0x14c0278925049a 0x2dc43b1806b01f6 0x13e0498bf90192)) (q (w 0x148c5b8c62912a9 0x674606895b1492 0x13c5f982a70336 0x2f0c5de4c0d8126) (w 0x2cd25dec2a717f2 0x53c0d28bbd00ea 0x27a25dec093059e 0x28f41b889e98662))) (q (q (w 0x3940ff8177164a 0x252c46b81c1166a 0x66407d80530bc6 0x53c60682cf177a) (w 0xa9c15280c90262 0x2fe40498bf3053e 0x27a2606c0c9049e 0x7040ff8177147a)) (q (w 0x394592837706e2 0xa9c14f8bb9166a 0x5240a7813117f2 0x3ec029819b032e) (w 0x24c0648b190332 0x29220cbc0c9049a 0xa9c0278bd31426 0x2fcc5de819d181a)))) (q (q (q (w 0x13e0498b19032e 0x5400780190ed1 0x37433240938f8e 0x134207419781aa) (w 0x1bac18b40498092 0x66e0938a948333 0x2aaa0cec12714f5 0x49c50747c7824e)) (q (w 0x1e26093878893d3 0x18ca507c127159d 0x49c0034633824e 0x18de0938636800f) (w 0x1902378c1270de1 0x49c31c4641824e 0x18fe093863e8c73 0x29a2353c1270d4d))) (q (q (w 0x49c3514a49824e 0x193e093864e8d47 0x22fa330c1270cc1 0x49c4e948bf824e) (w 0x856093821493a7 0xfaa534c12715ed 0x49c0d843eb824e 0x29ee0938bda8363)) (q (w 0x2fa254ac12717c5 0x11142434127824e 0x2b3e1db859a9557 0x2bde21984291229) (w 0x2cd64e982e50949 0x240a216c42d11ed 0x11142454bb98866 0x18fc34a816e977b))))) (q (q (q (q (w 0x10b20b7c09f15fe 0x67a216c5db15ee 0xf0c3e6469582be 0xf044aa4bdb91e6) (w 0x2f8e28e851711e2 0x213425383830a85 0x2fa609e85c1092e 0x22ca32ac6330ca9)) (q (w 0x30362e58bf98b8a 0x250a5b7c49716dd 0x1d8a609c5c50b8e 0x248400c800f002a) (w 0x15341e58590982b 0x307632083649833 0x307e1dc830b0679 0x127e122849f0b39))) (q (q (w 0x1c3438186510ee2 0x127a1f4c5bd07d2 0x2e4a24fc5bd0b56 0x2c9c246459d84e2) (w 0x30862a3859a9727 0x90a464c38f1191 0xb40d04c23827a 0x1074201402d834a)) (q (w 0x290e0998a42984b 0xcbc2074c2789aa 0x2a543294c298ba6 0x37a615c30f0622) (w 0x27c33240df8c6e 0x11c423786fa985b 0x20e0ee8082985f 0xfe20eec2e31839)))) (q (q (q (w 0x30c617d80c70862 0x1dec32889b11471 0x88c4394a398f0a 0x14d43004c33928e) (w 0x30de313894e986b 0xc5a196c04d0659 0x1e1261cc6fb0dd2 0x299e3d8826f14ce)) (q (w 0x248261dc16716d9 0x14ec3cb4c3d8c4e 0x14ee2e1829708c2 0x254a3cbc167144d) (w 0xdb460a86230b8a 0x248261fc37706e6 0x18ac60a4c418c56 0xdb429b8a369887))) (q (q (w 0x251c51bc53506e6 0x30ca61fc435187e 0x12d2619c4e109d2 0x28da622c53505f2) (w 0x12d42c885e30696 0x311e29a85370a26 0x14d423485ff186d 0xddc1b68373182a)) (q (w 0x252c51b8c45186f 0x4d45414a37988e 0x1a7437a81950686 0x9c42ce87850f06) (w 0x29fa541c5350b6e 0x223c0de8bf30c4e 0x19c1e184251506 0xdb460a8c371296))))))) (q (q (q (q (q (q (w 0x23b44a5837706e6 0x21cc1038a370a2a 0xdb41bb83730126 0x24e623894b1866) (w 0x24c0de81b70449 0x188c60a4093925e 0x251c1bb837306da 0x92c61e8a7e946f)) (q (w 0x299c09a813d111e 0x1b62541c1bd040e 0x106c49046d98182 0x22ac0b38a8317e7) (w 0x137c2e785d11222 0x24c2e2894b10e6 0x9bc0b381929507 0x30de31089529867))) (q (q (w 0xf5261ec9211506 0x1e5c11f82b3039e 0x27fc4ba86b7044e 0x1a644b784a70d2e) (w 0x311e26f8497027a 0x2ca25d8cbb1094d 0xdb41b983770b92 0x30d261ecc3d1296)) (q (w 0x6f60de894f14fe 0xdb40de861d1829 0x2a0c4a9837706e6 0x312e31089209893) (w 0x29a24c2c985173d 0x1014187824307b2 0x120446d840912f6 0x5a413480cf102a)))) (q (q (q (w 0x19444b8818f02be 0xe0c3c287790d3a 0x81c42a85df105e 0x2a0c4a984df059a) (w 0x24c09e85c1187a 0x3124447887304e2 0x252a42acc3d17e6 0x63a42ac8550b96)) (q (w 0x59c1358a69988e 0x170409e88551156 0x137c1038c49111e 0x2a0c4a988730126) (w 0x88c62089468127 0x21562e2894b0126 0x30d2541c51d1889 0x251c30d894f059e))) (q (q (w 0x21544a980930446 0x66632081988127 0x24ec2e68c4b12a5 0x171c4a548558126) (w 0x24e049893b10aa 0x215625b8bdf0969 0x3ea5f9c0d50809 0x1bea61ec0e50182)) (q (w 0x18e4332845108be 0x1b6606386d89883 0x72e0e581cf094d 0x139c4978c4511d9) (w 0x17045344c4589b6 0x29a626f8167027a 0x2a2a624c13b0329 0x19540344a8b861e))))) (q (q (q (q (w 0xc5406e8a9a80d3 0x2a6e06d864a8cab 0x2a2e4b889ff1515 0x1a02625c4eb1135) (w 0x178a626ca2b0e9a 0x4d40d34c3f987e 0x14843118946989f 0x208c5464c51987e)) (q (w 0x8fc35a89ff1516 0x3144439813d02ce 0x89c61f84d708e6 0x171c49d89210b82) (w 0x24442e289530516 0x223c2e588ab0b92 0x28da546cc35054e 0x24ba51bcc3f0a26))) (q (q (w 0x17144a98a37151a 0x171430e8952925f 0x2484497894f146f 0x9ac2e588aa925f) (w 0x253e43981bd111e 0x24842e28c5112a5 0x2482497c92f129e 0xcf2497c92f146e)) (q (w 0x208a4a7c4a5148e 0x26a411f482393fe 0x4f42e0823e946f 0x4f42e08a36948f) (w 0x2a365918340946f 0xd0c254805b189d 0xb9c2278b2c9647 0x4fc17784a8986b)))) (q (q (q (w 0x5a418a86b2987f 0x1a8c0b2863882d3 0x2e860b38ba0989f 0xcf2628c5d112a5) (w 0xa2c1294c5385ca 0x315e01783f898ab 0x9b4157897f1029 0x251a40ac92f1296)) (q (w 0x23b427c8c598b26 0x3176291859298b7 0x24844978c371295 0x30dc3038c50986f) (w 0x6f631381bc98a3 0x24bc4a58921111e 0x318606e863898bf 0xdcc29b84870c2d))) (q (q (w 0x30dc1fd881506ee 0x22ac60787850d92 0x106c62f85b718a2 0xdde497894b1242) (w 0x3ea40ac16d0ca9 0x62c11f4c37818e 0x173c4a94c5f944e 0x2484497894b0c42)) (q (w 0x318e2158ba292a7 0x248449781bd1295 0xddc4a98910837b 0x125c35f819086ef) (w 0xb9c4d746bf827a 0x14dc27d8c58935f 0xddc26b80930a6a 0x22aa62cc92f1296)))))) (q (q (q (q (q (w 0x69c09a89bb18a2 0x21cc1bb84d70126 0x1c3432880b918b2 0x252c210888f145a) (w 0x24841e887ef125e 0x251a0dec911037a 0x23b41e684f90b2a 0x316443981bd00ea)) (q (w 0x14d41b9836d0a6e 0x135c497894b0126 0x3ea0dec95306ee 0x57436c800b01da) (w 0x1d45418a05034e 0x175404981b70862 0x24bc4a58c451276 0x21cc027837709ae))) (q (q (w 0x316c0de890118b2 0x252c04985350a6e 0x174c1bb84d7125e 0x6f44808c451276) (w 0x24bc4a5837709ae 0xf402281928127 0x10c61641b7862e 0x105c1e888db0806)) (q (w 0x1f745ea877912e2 0x7c09f8194837b 0xdb62d783e0827f 0xd9417984391659) (w 0x9fc22143738dca 0x6bc331877084ff 0xe7c2b441af8a66 0x20bc0c586810d66)))) (q (q (q (w 0x2c043b0876b15ea 0x14d621d877086ef 0x6ba29bc36308c5 0x30d418b41af8a62) (w 0xf822cac6eb06ca 0x14bc60e466385da 0x1b660b3848d045e 0x8c62d3827f0461)) (q (w 0x6440ca81e102e1 0x116022819084ff 0x6422f8c5f10ee1 0x1a340b38c33028e) (w 0x64a3f7c63f0332 0x16ba0a3c191028e 0x64a439c0230672 0x1b439b488f83da))) (q (q (w 0x23b64ce89269157 0x2ad43f34901910e 0x26c41f2844b1202 0x105c1e88bd50ef6) (w 0xa40c849118b6a 0x21cc18781670b5e 0xba41858c1c9243 0x24ee30f8890925f)) (q (w 0x251e189816313a5 0x24f24a5c2790ee1 0x17344a049538b9a 0x115422589e09507) (w 0x2c0622b87d908ae 0x1dec4d883e51222 0x105c1e885b517aa 0x1f9c23088ec9223))))) (q (q (q (q (w 0xa9c52548ed8896 0x186430f89271246 0x292e24d85d11252 0x2cb630f89cf1245) (w 0x249c49182a71545 0x174449486190c3e 0x221c4518a4b1236 0x30b62e888b09497)) (q (w 0x30d65ee8c3392be 0x225c622c5d1157d 0x1744551895898a3 0x2a8c4564c59854e) (w 0x30cc61a82a718b2 0x189c310862b18a2 0x176c488826f1496 0x292e00f8b1e9223))) (q (q (w 0x2c7e29985310ee1 0x17ac309861f0acd 0xb8c1b24c5186c6 0x82610486a298b3) (w 0x8cc48880ad160d 0x2c1c6054c5b9816 0x4dc0e3823c98cb 0x6b41598c5098cf)) (q (w 0x16bc4908977125e 0x190409e81370ed6 0x1b2411380d51376 0x1e6c3c286510d3a) (w 0x1de44b884030086 0xf941f3838111b6 0x26c41e884170b6a 0x1dc2628cbd50ef6)))) (q (q (q (w 0xb8c4978c2b0bd6 0x31a605983d105ce 0x150a635cc5b110d 0x4f43ba823d039e) (w 0x26ec09d8c5098db 0x184c0f3888e98a3 0x1dc411486a30576 0x9fc329843b026e)) (q (w 0x16bc439830f125e 0x194434e861f18da 0xe043cd896f0f0a 0x26c42da83e507ce) (w 0x19043b086390ef6 0x100c02186370d22 0x105c5ea877912e2 0x1f7406f88db07a2))) (q (q (w 0x1de44b884030086 0x236c1e8841717aa 0x1ddc095878683cf 0x264034412b87c2) (w 0x71c0e681950133 0x4dc11f81cd8fba 0xadc15986a30122 0xd741bd81990f2e)) (q (w 0x2a543728c6905e6 0x2cc05d86390cb6 0xf441138b1f0fba 0x89c09b89768577) (w 0x90c11581e68cb7 0x1e14328813d05de 0x1dec4d883d107ce 0x223e2da841717aa)))))))) (q (q (q (q (q (q (q (w 0x904634c28b1659 0x194409d81e70456 0x16d41f2844b0f0a 0x1dec4d883d1082e) (w 0x247c447891b17aa 0x31a411e41e78be6 0x1944447891b03ce 0x112c48f85f30f0a)) (q (w 0xf4420b85b507ca 0x31445ea877b1362 0x2f543c286510fba 0x4f432d41e7923e) (w 0x223e05c87e68cb7 0x79e6058c6b03ce 0x316c0f38271110d 0x251c349827e83cf))) (q (q (w 0x28824a3c1910d46 0x79a628c96512c6 0x180c49341e78c42 0x22a42e8895098b7) (w 0x1b8418582f298d3 0x118c38e871f0d42 0x1aac27746a18702 0x1262370c30b061e)) (q (w 0xbcc51086dd0626 0x1a842fc87710dc2 0x1aac2f844998702 0x1f6a2f8c30b0dc2) (w 0x31ae494871f8ba2 0x82c3514c6f8172 0xe1c2a2420b841e 0x117422786fa841f)))) (q (q (q (w 0x8261068208870f 0x12f2106c28b18b5 0x228a227c5470a2a 0x316e49485458ba2) (w 0x8240f080690321 0x31c63ee86390d46 0x9fa639c1e718b5 0x2c1c443427f80d2)) (q (w 0x17ea63bc92718eb 0x14da148c5e90522 0x7ac091453786ba 0x78c09141e983d2) (w 0x1a740f4818f03ca 0x2640c941e58d0a 0x283c638818e8133 0x1f7404c41e98fba))) (q (q (w 0x7c40f981228133 0x4040cc8a0f0d02 0x1f7431c86a306c6 0x24bc277853483d7) (w 0xf941f3813d0702 0x89c58f84171376 0x14d618785b507a2 0x283e513818d0685)) (q (w 0xf941f383810b5d 0xd7429b836c98f3 0x31ee13c86f886db 0x17f425d4c7d8876) (w 0x320606d880c98ff 0x320e05d813b1375 0x1be41be827d141d 0x1c841ef843b08c6))))) (q (q (q (q (w 0x78c0c9443b8172 0x17bc0938161144e 0xf8419c82e306ca 0x89c1e881370876) (w 0xce40ca443b8616 0x31f414d83e1038e 0xf4421d823f04f2 0xf8219cc0b9044e)) (q (w 0xce41c385e718b2 0x89c58f8c2b0ee2 0xce618586d107a2 0xdb6320872106d9) (w 0x1a8a0f7c1ef0121 0x320446d443b83c6 0x12322f3cc7304de 0x19043b581990ad2))) (q (q (w 0x316613e8770941f 0x9ec08b4c7384be 0x824116827704be 0x6643f7816700d2) (w 0xf7c2d7835d070a 0x9ee3ee863904de 0x90214ec29d0d3d 0x24bc11585f11296)) (q (w 0x24e21aec3d10dc2 0xf9a3f7c9510b9a 0x114c4238a9506ba 0xc2e18583d1089a) (w 0xf84642c3350929 0x1f742da87ef0616 0x1e0c39887850ca2 0x100c021877b1362)))) (q (q (q (w 0x25c44b188db082e 0xf441388bd50ef2 0x21cc624430b8c4e 0x314427747ef8b5e) (w 0xa6c13c8b1f0ee2 0x1b9437181370da6 0x8ac17982410486 0x251a624c9710006)) (q (w 0x64411481e118d2 0x4ec6418c670486 0x31242d788730fde 0x1a743ee85b507be) (w 0x26c451687850ca2 0x25c420180430ef6 0xf4420b8bd50ef2 0x1134185827111b6))) (q (q (w 0x7940b847ef88a6 0x8a411a8105031e 0x9f409141058d3a 0x7963b886f90502) (w 0x19bc06f8685020a 0x27c31b86910c72 0x173449541058fba 0xa045a98a828503)) (q (w 0x2a8449b428192a6 0x83c2c4828112be 0x89c3b886f90356 0xe7c1d084ef020a) (w 0x112c13889650732 0x10c04f87610c7e 0x4163ee89710806 0x8a411a820904fd)))))) (q (q (q (q (q (w 0x1f7431b86910c72 0x18fc27780df03ca 0x317a0d5c7dd013e 0x1dc437c8c7d04fa) (w 0x41427781ab044e 0x1fb442389650742 0x27c05d8a950c7e 0x16d422687ef07ce)) (q (w 0x1a1434e86c90fba 0x1e043b687850ca2 0x10c3bd89b1145a 0x2f543bc89710806) (w 0x9c446d83d1082e 0x113c3f041058616 0x16bc1bd84948357 0xf8404f80bb03cb))) (q (q (w 0x1f742da810507ca 0x1dec4d887830e62 0x1de44b884030086 0x236c1e8841717aa) (w 0x79c2f3830b04e2 0x2242082c5e70c4e 0x83e444889516a6 0x8d60828b010bcd)) (q (w 0x1de44b88c850805 0xf443bd89b107c2 0x2f543c187310b6a 0x9fe20b85e7046a) (w 0x10c13f87dd03c9 0x1cc41f08403004e 0x1e0c04f89b112e2 0x2f5446d877b0ef2)))) (q (q (q (w 0x179c20b83d10b6a 0x79611a81051222 0x225a11acb071889 0x30cc11a827f960e) (w 0x2b40f2826f0c4e 0x79c2ed81051222 0x1b4414d41058bce 0x73c11582290c72)) (q (w 0x90c11e845505de 0x1f741f283e70eea 0x16d409e8a2d04e2 0x73c315854283cb) (w 0x114c1ef87770f0e 0x7943ee8a950ec2 0x25c420188db0086 0x1e1432889b10ef2))) (q (q (w 0x1dec4b783d1082e 0x1fda0e7c27117aa 0x2fb424a42358e3e 0x8d411382f10503) (w 0x1e0c39889ff03ce 0x1f7454a86eb145a 0x236c02181e50176 0x19443bc89710806)) (q (w 0x4f44b787850d3a 0x26c42f381cf146a 0xf441388bd50ef6 0x179c3138105082e) (w 0x974051829c839f 0x1a3c369817101b6 0xfac3ac87610cda 0x7240f0804315ea))))) (q (q (q (q (w 0x16ac2d184970c56 0x4fc61f8af30322 0x115c0de801f004a 0x179c2da844d08a6) (w 0x236c0e78911020a 0x1dec4b787850d3a 0x2f543bc89710806 0x45a051c3d1082e)) (q (w 0x17bc0f5807b0396 0x125c11881010ee2 0xe645f68365078e 0x27fc06f81af092a) (w 0x1c0437580070c7e 0x4fe3ee80430c82 0x10c32086eb0501 0x28d41f082ef0fba))) (q (q (w 0x25c420180a31362 0x27c3bd87830e62 0x73c5ea87791222 0xf4420b85e7020a) (w 0x94a0b8c8db0b6a 0x4d43ff81af94fe 0x59c5078a6703be 0x36c0b8896506ee)) (q (w 0x1a1405681e7027e 0x27fc4b787850cf6 0x179c51a87830e62 0xbbc32081bd05da) (w 0x1dec4d880a307c2 0x100c02181050b6a 0x105c5ea877912e2 0x236c04f87dd07a2)))) (q (q (q (w 0x179c31581cf1222 0x257a04fc5e70c4e 0x30d462240a384fe 0x79c2ed849b0146) (w 0x73c48880ad020a 0x179c313809f04de 0x2d4c2e888ac813f 0x416188835c8147)) (q (w 0x24ba09fc0a3101d 0x12d20b8c2e30622 0x2a520dec5470a2a 0x5c41b2840701b2) (w 0x11ec05983d105c6 0xf402241cf88fe 0x2a5406c8407008b 0xf4423f847b06ca))) (q (q (w 0x1f74176880d03c3 0x26c409541e5827a 0xf440f2812b92de 0x7964b7813d15f2) (w 0x5a440085d51021 0x4ac1768c2f0c72 0x1de44ff841707a2 0x1dec4b7813d15f2)) (q (w 0x11d42da827117aa 0x1f7420b85b503ca 0x25c43c2869d0ef6 0x2ec1388bd50ef2) (w 0xec0c8412b8166 0x11602284070082 0x249c0f2cb531235 0x24c4051895883cf))))))) (q (q (q (q (q (q (w 0x4fc49b40a392ae 0x79c23a881b16a6 0xf441f2844b0146 0x28c05c82348147) (w 0x249c0f288168147 0x1f4209fc3e50896 0x120409f81e58172 0x28e1e880a308e6)) (q (w 0x8ac63686390eb9 0xf9c1218b1105de 0x1fd209fc13d07ca 0x11409f80b90256) (w 0x1a740518971027a 0x26c44b7809f0ef2 0x2f543c286510ef6 0xf4420b87dd04e2))) (q (q (w 0x36420340a38b6a 0x8ac5108641020a 0xf4411e82410276 0x11fc106836512e2) (w 0x20341c0844b0fba 0xf441f283e7087a 0x16d43158c6f123e 0x19443bc809f082e)) (q (w 0x2f543bd89b10f0a 0x8f2095c0a304e2 0x4aa09fc1370526 0x1902095c0a30c3e) (w 0x90c177881f0456 0x4f41f283e70eea 0x11fc06f840683cf 0x79c177822b073a)))) (q (q (q (w 0x1f741e883e70486 0x8a40f441e7827a 0x20bc21f87710a7a 0xe740cc8365092e) (w 0xbb40f080df080e 0x2cc05d8af905ce 0x26c44b781e7152a 0x1f742da86510ef6)) (q (w 0x1de44b8813d008a 0x9c45ea87850d3a 0x118a06fc3d1082e 0xf845888439185e) (w 0x2a5431c872101be 0x79c05c80bb0166 0x4ac09e8af9008a 0x105c1e885b50146))) (q (q (w 0x194434e809f0fba 0x1dec4b789b10f0a 0x9c45ea877912e2 0x101c06a86328147) (w 0xe0423186a10e3a 0x4ae06a864481bf 0x1dc41d184d109dd 0x1bdc29a836502c2)) (q (w 0x31e4320865b024e 0x44c09580070c7e 0x27fc3648783051a 0x2fac3bc8b1f1906) (w 0xe041138241087a 0x105c2da83e507ce 0x4dc3bd89b107a2 0x2f543c286511376))))) (q (q (q (q (w 0x35420341e184e2 0x30bc5108639020a 0x78406f847108e6 0xf941f3843d0702) (w 0x320c4b8877b1362 0x1de458f87850ca2 0x2f541138beb0b6a 0x37e13883d1082e)) (q (w 0x98c082c1670331 0x11fc0e7840703c3 0x2cc11383d101b6 0x13440f88568839f) (w 0x30ac27781670f2e 0xd7c21f83730ee2 0x89c58f89ff06c6 0x1be20f3c76b07a2))) (q (q (w 0x1344329877104fa 0x7ae11389ff144e 0x194c11f8c7b0ee1 0xd040f58167031a) (w 0xe741cd83a306da 0x7ae39382270906 0x4d430b84b9126d 0x158415e8277047e)) (q (w 0x14ac26882af0ab6 0x13bc25f81670f2e 0x1dc42be83331856 0xd7c21f81e706e6) (w 0x27fc23681eb06c6 0x1b5431f8a950172 0x73c17080b3000e 0x25c41e88227163e)))) (q (q (q (w 0xacc2f6869e841b 0x89c09b823b12ee 0x1e5c30884d08463 0x2440e6423582ce) (w 0x1dc413c829b0352 0x8fc048c2350ca6 0xd94171837b0462 0xaec23c847d0206)) (q (w 0x27fc4b881cf041a 0x2e41e88227163e 0x19c431986cf152a 0x2cc31b8659000e) (w 0xce408241a98fba 0x7ac06d840704c6 0x2e4113897107a2 0x4160598639152a))) (q (q (w 0x9840b3860f07b5 0xcf404841cd84c6 0x8c411f81cd0802 0xdf408284810206) (w 0xf8421c84630a6e 0x1a7436485db0352 0x27fc3bd89b10cbe 0x1de458f87830dea)) (q (w 0x2a5439080b90b6a 0x1c33886330d9e 0x37c05986370cb2 0x1e143288c83013e) (w 0x105c5ea822717d6 0x1f74051827107a2 0x40e20081e08123 0x2b1440781ab1561)))))) (q (q (q (q (w 0x289c09a818b0b12 0x9e413e856b047e 0x194c3b886f9035a 0x4163b5822704aa) (w 0x13440f8862b0ad1 0x101c08281670f2e 0xb8c1bd83830206 0x30bc42383e105c2)) (q (w 0x11d4238847308de 0x2a5431c876b0122 0x1f7406f80b90166 0x1dec4d886c9013e) (w 0x1e043b689ff12e2 0x2c7c3c286511906 0x89c5f585b50ef2 0x9c41e8841717aa))) (q (q (w 0x17343f540918146 0x25c40e7880c81bf 0x1f741e88227163e 0x2c4421c84628207) (w 0x41408183e0820b 0x1c8405c813d07a2 0x198a081c7dd152a 0x40c2388c2f108e)) (q (w 0x26ec0598a950c72 0x2c7c5f58091027a 0x16d405182271906 0x27c3ee841707a2) (w 0x1e1432886c90ef2 0x2f543bd896f1362 0x27a4268409184e2 0x1c8c06981630906)))) (q (q (q (w 0x1a944e986410a06 0xd02051c3650df6 0x194c17984d1031a 0x1bd43bc89ff0dca) (w 0x189c63541038f06 0x26c420b8ab90c32 0xf441388bd50ef6 0x190408141058122)) (q (w 0x28c06a839b0746 0x17e424c8771080e 0x115422e8137051e 0xf9c4dd843d0482) (w 0x2ae44ff897107ca 0x1944641877b1362 0x16d43bc8b1f0f0a 0x105c5ea822717d6))) (w 0x51c27107a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(21,130868728892618215167950853),(22,1044931881915957381),(34,56830500670565962210576654018210463751),(36,999917878961578119),(39,14295670953),(52,21763099804354644795244548),(65,15906472077),(72,415985334364876313903940149289),(73,235),(76,221518342828355277054409305934823943817506024302100484),(79,50779349004306307181355049),(81,1393961288855746101961474917185036840251760660),(83,130869245464505973024653331),(84,12483518613),(97,139646366326880),(111,17113595932),(130,415984427043245742130677063721),(131,1270082716897075218),(136,2048756128993477216217928327995414),(141,309516142871316460355549650973),(147,231979223440663917566649083371293077455485437705601028),(148,9335137996365947896008),(149,1062178850868946647605405974547),(150,76775681939149551442460846),(151,1139543211641372845),(159,93089354384378223936118804),(162,10773348923201055662084),(163,49187358565167906968323662714765377540),(171,810742502202318980),(172,1026915284316102788),(173,1026919682362613892),(174,1026919682631049348),(180,108203325431501441642864647),(183,3991974965117418938032051443494425045818843140),(184,2150158273491421285300415744196626),(191,855784546259615879),(193,1035927981531660455),(194,1035923583082487942),(195,1035927981531652230),(203,215421516141055859897210675204),(204,252563344724350999821138575364),(205,389300641935207681905832873525591345864708),(206,2150128559605231334346751075393563),(215,815247201072742524),(216,38085074311364760144543774),(219,54172044679000361373051270024059551785),(222,1139543212245459140),(223,1026924081684324520),(229,107598678058756990325727277),(231,140706207513116080378550032371876405518075874944943284916097957892),(232,130870204740245898366582796),(238,17614096571487847391846150224063021060),(242,46732801196053),(243,6268898579707202989113519569767744869263368446104683143436900732687194453497455222788),(244,27038962371691806019827911825009506821073671340036),(247,9961593115210722435078),(250,128452426897000134244352014),(257,40047841438432966402568670886589694087),(260,14610298719827592028177),(261,14610330271413866733609),(263,8117378108542367334452),(264,11400340069371561164822),(266,33853833920188962826453008),(271,8892402610751847866504),(272,1085496165540438178),(279,11437373169657520111635),(286,11363464596172608667668),(291,139654687866966),(317,70116664155208778745716111363428525324994653948062677563392663634421059993604),(321,126035017979635242799349786),(322,9335106464568936087714),(328,114852565071885135562367005),(337,9335106447525834768546),(341,77078356138430072796651682),(342,138551150149807),(361,1491011),(362,120960709206197),(365,216060880781411),(366,887298196832829572),(367,896305396087570564),(376,487333532955966191557898434356806246760452),(377,11953940561512800755716),(378,11953940565911115702276),(385,954875284611965060),(386,1026932878649892996),(387,1026937276964839556),(395,12027736546106405347334),(405,119309763797158),(406,963883583378350217),(407,1035941177416278150),(408,1035945575865442438),(434,15053020595190753755202),(436,923326993851793540),(439,932334193106534532),(442,986377388634980484),(444,119860593524899),(451,119688268305299409180672066),(489,16711139356),(490,7261357684282907819923501408944169),(497,12544200349672429617172),(500,170161456236156128327495548679529095905300),(501,307042983687456031321362907180),(534,136903760986196),(541,14610298722576975142956),(544,103065538357668497993728060),(545,124826092304153396034289690),(580,17047478486),(582,13208364209366676987945),(591,51177813389013529809865595747207389204),(632,732894659137843769623208861734),(669,20771479603946580317128939724305834004),(671,107599010100150317097787465),(673,13429788193594314162220),(674,17113546806),(682,1080994217999302828),(683,76171182126846890114384068),(684,1135037413527748780),(691,13503521126143398363182),(692,13503584177088541343790),(701,1144045712428351662),(704,762606126775057607192802918405),(711,1085497817962102972),(714,305332904335624061228844036931020502881422935216111622),(718,113643491678306920319852585),(720,16711139414),(732,9408924972659309617328),(752,1031445275377049801),(760,2531776929232007162049401587246516127550989543988460470322),(793,1751936540138848260),(794,3481897),(795,1769950938648330244),(796,1787965337157812228),(797,7261357684282834028440857761620004),(798,124521868339641412000743429),(799,1823994134176776196),(800,1842008532686258180),(801,126035128849273411341033549),(803,3514711),(804,874017103053775739517267157009),(805,2089320948503085798942478038278166),(806,3514653),(807,1751958533056086060),(808,3547445),(809,224307217989731),(810,7261949420530040947505289327067143),(813,28318010464897041616727438137292993056726893772804),(814,3350799),(815,3547409),(816,1769972931565568044),(818,19949194611137382822494212),(819,3252501),(820,136905372639433),(826,3416349),(828,1143996227424780340),(829,3547421),(830,3383583),(832,13208364209916567396390),(833,3514655),(834,3547423),(836,3219749),(837,3252517),(841,3252519),(842,792726454156722215),(845,1785067471473744751977227037753366),(846,3547433),(849,1783483730447679532),(851,1819512527466643500),(852,36572293687334791633207316),(853,14942340130748496445506),(854,125359158239381),(856,125908377215123),(857,13208413748962578186278),(859,3416373),(860,2352987313126665153439487945244684),(863,39555880296571695595952518348562627324733364183078),(864,38386973832974677473402909),(868,3547447),(869,13208413752811003355174),(870,15385134060406556999730),(875,3350847),(876,267915721859054334295245677776965804546315922719162372),(877,3187055),(879,42041622302593114893358513941060550676),(880,2150183035919168982243682177048642),(881,3318085),(884,3252551),(888,262468981064678267941168398340),(889,3481929),(890,3514697),(892,15053110685878018850874),(893,14610298737421724516418),(894,3219821),(895,756685010740740136),(898,125906229297285),(899,1121524414615560360),(901,3514709),(903,117659959222405),(905,13208413748962577801223),(907,17282053251296826546188019068156821526),(909,1026900988382969956),(911,17113202716),(914,900800198816596040),(920,3514721),(921,954843394345042004),(923,1134987379439861884),(924,1143994578694602878),(925,1080944183911415920),(926,963850593599782998),(927,819735405523927094),(929,128150822743997068924469279),(930,3449189),(931,3481957),(934,2941225),(936,21103725755664602793293956060455157782),(937,3481959),(941,1035908187637710950),(945,80273342496864),(948,80273342496784),(951,9335137989218249908424),(952,15237560107816880586802),(953,31133566489239492302766102),(954,7221300422609028972431230869250068),(955,107598382910851808959569961),(958,3449209),(959,13208332683068834390054),(963,1032473428561865710277509947433),(964,3434472669205577010997255577311419464090288134),(965,1026920232118288521),(966,1117012568181407864),(967,574469467639091002962252726404),(968,3416445),(969,1116993323036344440),(970,314471832406338143370275766292),(971,93695551328666912121331753),(973,3383679),(974,12654745688531666354198),(976,2353014560199572512209739983388680),(984,13872496534515737878569),(985,139104127516845),(986,11274756136),(989,8560320682280120287364),(990,1139542662422692044),(995,3166850113202627131669033295454382120826470417),(1001,118761551700173),(1006,67),(1007,574473093641759578005508784260),(1020,1085494515534733448),(1025,8892362086054467592393),(1026,80273342496798),(1034,886468435123296014099766763527),(1041,124826276857168574034665513),(1043,13208440776058035019846),(1046,93696437038111870624899103),(1047,36573991003988746660413476),(1049,7969952817076222886035),(1051,36573474445607390108893204),(1053,574473094970082794893888102536),(1055,1035953266741813289),(1057,139100369035433),(1059,123314344747336099095494722),(1061,125906229469332),(1062,107598235332395619655786537),(1064,1035937876733272169),(1066,8707908163810620702888),(1068,567647482688687419338054847308033073520677),(1072,12581143384562709635110),(1073,125358553636981),(1095,52782262820885),(1100,32705069114394032561562431790843370025581464289321),(1101,2109625644956638050465994297081897),(1109,9298064316948259307644),(1114,1085497268139319472),(1115,8486403092793753395252),(1117,9408924974859943280809),(1118,132504641413286),(1119,8052963392049588138169152433209348),(1121,8855473082259450224692),(1122,881489776809394436017253752900),(1123,9371972920119111884869),(1124,139101979844796),(1125,12148088965),(1126,16711753897),(1127,9371972920119112179817),(1129,1080989268317249641),(1131,1116972980930379896),(1133,36573843389496063554945046),(1135,1080990362527146085),(1142,99512245526613),(1152,120954601340980),(1168,221502997050040155056564727992885249834809685857943558),(1181,1080962875139235892),(1189,124825870961233410457559090),(1191,19275996696640531701773554442528407620),(1193,140203839586406),(1200,954873080286290009),(1201,103366958043230825345597513),(1202,103366958043227526810714191),(1203,8855473083358559150134),(1204,117661972242521),(1205,12617996333166656921622),(1206,1148546560659128482),(1207,3416421),(1208,3383639),(1209,103669226351078687398985736),(1210,3383607),(1211,231981141728482844655400983932343267865469223761395716),(1212,138553766912117),(1213,12617996333166656643094),(1214,11437260579666835972118),(1215,93694961032856553415680031),(1216,287233222348656069942127542292),(1217,103366367693365725098336287),(1218,1026937826519195816),(1219,8744567407048492089396),(1220,8744711522236567945300),(1221,136903760969800),(1222,119305065365576),(1223,136903761068104),(1224,119305065463880),(1225,977380080823631924),(1226,120960776315061),(1227,2810197),(1228,1121526062204829820),(1229,1121515062927687752),(1230,16980345013),(1231,13023824702788266934294),(1232,36573474423088291454156820),(1233,119303454752840),(1234,119303454769224),(1235,2941271),(1236,2548021),(1237,3088693),(1238,136903694819497),(1239,881448370657337257603008897060),(1240,3416405),(1241,12581116359116990382160),(1242,15200554017583746711632),(1243,1139543212447015108),(1244,12654903335411828588624),(1245,11363739315200122454036),(1246,1139529467276402889),(1247,977381180335259702),(1248,1026887242541228128),(1249,1053944579265732770),(1250,977380083239551028),(1251,11437233557518980341775),(1252,12617900199),(1253,7220825052424906872822396629721109),(1254,1116974629257904180),(1255,1139543212245614780),(1256,1022566885453503851782761398294),(1257,262470492037476332793191841836),(1258,77078356138431175059701922),(1259,117110606307475),(1260,132503903371433),(1261,7933005284632488460420),(1262,9408924974860010389679),(1263,77078356138428975835119791),(1264,120958426775580),(1265,120954600980508),(1266,855784545856962695),(1267,125356406153333),(1268,314470321470415540720478142508),(1269,2109620692288900960889202582781972),(1270,103065206019002957306298388),(1271,119305065381960),(1272,103065206253218178899132484),(1273,19275915559573569796066474858350149652),(1274,855784546259771542),(1275,1085495064887853192),(1276,127554691555464),(1277,139102986403949),(1278,3088725),(1279,3383655),(1280,2941285),(1281,13171443699621292458022),(1282,1040442026653720711),(1283,1144045712428294318),(1284,1044934630963486856),(1285,9335137996364538290345),(1286,14429905059),(1288,103367622126017478889357334),(1289,1085478022457639048),(1290,1044961021927170212),(1291,93091568128783305247465492),(1292,560839843415061637619577194424145860436038),(1293,2892105),(1294,7261870192367526539034915118637094),(1295,93091568025198314727579684),(1296,2150183033198643116711202311913476),(1297,103367843486943064869191750),(1298,12147916861),(1299,11437260579666835972134),(1300,1049450876786745509),(1301,732891939054749636707565772838),(1302,102762273731957281459183645),(1303,12617996333166656921670),(1304,11474298200596664598550),(1305,12654718666383810674710),(1306,102762421323925919114084425),(1307,93997708987587075187818537),(1308,7646755650474334818982092440109076),(1309,1085498367919587409),(1310,623994626362167588914137006252),(1311,1085498367650693201),(1312,8412616116498780954676),(1313,8634116660276118233255),(1314,1053946228801650850),(1315,93091014622876103306788905),(1316,389300641935232441916208542080267184160785),(1317,89464347826474012186419205),(1318,108202919607636520111628361),(1319,1139538264442904740),(1320,16712007893),(1321,11437233557519181594646),(1322,70125667490469418257424520),(1323,732891031327367257607480066056),(1324,16712081609),(1325,16712007881),(1326,9371765743541136334889),(1327,157908964938879235701076567981177285410836),(1328,1144046255204180065),(1329,2352974934330993490893130210467860),(1330,990910679572062229),(1331,2454429084098647300345526502080548),(1332,314467903544836201234215338025),(1333,120960574455877),(1334,2576083923407838528698169916964895),(1335,1085498367650930864),(1336,7748766872050519959116362566647870),(1337,1022571721747150195846537592854),(1338,841837009925958029095454613524),(1339,9335174023512826806453),(1340,102763306749625409193877524),(1341,2576128490155799620174094440783916),(1342,287230502265566441726428758036),(1343,103915996954748),(1344,12617949205),(1345,140204644991078),(1346,139653278539876),(1347,2941269),(1348,1144050653183541345),(1349,1022569908321500267456127115302),(1350,113945095817806883876028424),(1351,16979435581),(1352,6896583820305423996690734640431124),(1353,8458230324885248585012813404741700),(1354,15089819494550180372486),(1355,136905372786904),(1356,841875698208647449882487570500),(1357,2089320948503085798942478038278175),(1358,3088727),(1359,13909268418326325411862),(1361,139104396026044),(1362,8855401035659521876039),(1363,118761551593653),(1364,99139185693987379016704008),(1365,122610379309262),(1366,812120101089506725772176728081),(1367,17282053251296826546201529867038933014),(1368,1080963973643952151),(1369,12617996332616766791702),(1370,102763306898245296610058260),(1371,1139539361270186146),(1372,102763306749625409194074141),(1373,972894627433619589),(1374,103366958029716727928602697),(1375,1116992775226073129),(1376,1116992766971650089),(1377,1080973869852729385),(1378,1135007169977704471),(1379,1035927976699158551),(1380,9298185943824139460677),(1381,118211795779765),(1382,1139542662422429877),(1383,1085497268139065425),(1384,1144052852273913953),(1385,1144032512986611838),(1386,118761551200325),(1387,11437260579666835718163),(1388,113945095673670252974342152),(1389,9371792768441194512558),(1390,108202698242201285109932073),(1391,65289669037080275546341511),(1392,93693817303195486557224967),(1393,1144034165945630846),(1394,8892393620597305114799),(1395,9371702663459204046949),(1396,65289927291497307614773383),(1397,120960776314901),(1398,77077913403062605470744752),(1399,139104395690157),(1400,307042983687519092713074475052),(1403,119311306784854),(1404,13134604256868827963428),(1405,11437233557518913232918),(1406,93693817303195487094300710),(1407,13208337187768711176199),(1409,139100368961684),(1410,1144046255204147297),(1411,16980025492),(1412,11732696752056516853790),(1413,107598678076773038438522948),(1414,16980476085),(1415,16980025508),(1417,1148550411634589886),(1418,140200014823574),(1419,116560313360519),(1420,14295670948),(1421,108312969494662),(1422,1067478469435760772),(1423,1860050424959746098),(1424,1026937276964839589),(1425,32522069068636431898779818170994034525895846862916),(1426,1135026967362052244),(1427,3088743),(1428,981902380337037398),(1429,103366375375023),(1430,76473007690306334913142880),(1431,2555846082366163931527589801771038),(1432,9150670547930928717944),(1433,8412688192242478907524),(1434,266401423530833523479219857332663364526229284976967724),(1435,2941239),(1436,15643275875352775950416),(1437,12617949347),(1438,140200484135007),(1439,15348127970173423124560),(1440,118760477474949),(1441,1080983771162443888),(1442,881448370804924729788667142221),(1443,574473094970082794893887996036),(1444,139104395894989),(1445,107900909459610304393134148),(1446,139652943691981),(1447,103366958002694580072947734),(1448,104465885880343),(1449,139104396026076),(1450,63140865368410444705342629295335899156),(1451,17115859209289541455071325853751853129),(1452,75264229359064907378335784),(1453,7859128219301800099880),(1454,1134999473195065384),(1455,1085498367919128657),(1456,103366958029716727928528918),(1457,1032492771227495677492816420904),(1458,1144006672718241832),(1459,1139536062668251304),(1460,104465886789671),(1461,103367622112502831582208031),(1462,2089338279360887753966861708214294),(1463,19275915564526236647572706930163220500),(1464,1117024657372807265),(1465,8412674663849263267972),(1466,1026920232118288516),(1467,2231322579063310946033274303594518),(1468,1144006671912935464),(1469,126034095759538893072277533),(1470,1148539963522293935),(1471,8855193826645483528232),(1472,2352992274559520290622906600513556),(1473,2352992274559520290622906466279446),(1474,102762421346446116274118676),(1475,103366625956796553557893151),(1476,756652569845366807),(1477,933435202624956471990024454166),(1478,3088695),(1479,120960776315013),(1480,19275591001400993670946697155134767124),(1481,13909340484167639949353),(1482,1148550411030347951),(1483,16980287669),(1484,1031427680908943508),(1485,762606126184779812882075762717),(1486,125906229469331),(1487,1026937825176912004),(1488,56830784621826346681037256820187799574),(1489,972888031773245588),(1490,981901280825409620),(1491,1031443076219478164),(1492,16980476077),(1493,16980418733),(1494,125906699329705),(1495,136905372663977),(1496,19275996696640531701629421660118761508),(1497,128150822784538812426412070),(1498,118761551667348),(1499,119309293969577),(1500,1121528263174127700),(1501,999917878962151559),(1502,139652943814862),(1503,232751467802138580158089740310),(1504,1139543212447015076),(1505,1044931881915957383),(1506,762608847411554062319732629524),(1507,139652338819167),(1508,70126220906298579530875015),(1509,126035018222850514941829173),(1510,93091568025198314727579668),(1511,1085497268139327657),(1512,118209647952019),(1513,138554572218465),(1514,13872496536164938457144),(1515,140201759989950),(1516,1135043453593198689),(1517,1135017065582436433),(1518,139103523217576),(1519,887308094182588581),(1520,7261830578286269596025549368918022),(1521,74961998030262588937085009),(1522,1080990362527146057),(1523,6937351635686232000508412083757078),(1524,60487094653075555714904357878188310569),(1525,933433389199311043900706537479),(1527,255046176938117856474140295190),(1528,15369412741),(1529,103366625961301253300871187),(1530,5172638443557390542735124527972524),(1531,125906632220841),(1532,136901412503606),(1533,881448370657337264749968695332),(1534,1144052852139696225),(1535,7969952816526467080339),(1536,1067469673342738564),(1537,131949784932448),(1538,140203706007647),(1539,139654889152609),(1540,131949919150176),(1541,138546988916832),(1542,16711139382),(1543,113643491678315717419524149),(1544,930967483828762356552999297077),(1545,16711139430),(1546,119860593524832),(1547,113945538413550667857018916),(1548,9335137999664684048585),(1549,139102985756733),(1550,262470492037476332790507159556),(1551,812120101421584155593287475268),(1552,9335137996365947863216),(1553,762606126775057607192803090452),(1554,103367622112502831381028934),(1555,589330189420618157237992784041),(1556,67103352950438944727810182),(1558,140204644991030),(1559,119687567288493311217205314),(1560,120960574890117),(1561,138546921832502),(1563,972894627567829125),(1564,2150187984958800258232302042628102),(1565,2089338279360887753966861708238870),(1566,972895731307405448),(1567,881448370657337264749968433157),(1568,17614157418716658088526419101206233092),(1569,981897982155628657),(1571,6024190124117173855499940625031209),(1573,255046176864326375480163336233),(1574,2231322579063421455341686649856038),(1575,17613609726801645310645872814238875652),(1577,812120101569158104334538973254),(1578,99516809379901),(1579,8117540287059636330629),(1580,124825870961233410591776818),(1581,8456503350),(1582,8892402629995180458153),(1584,119989097627488584571437060),(1585,968384432145875092),(1586,815232904938332256),(1588,8456593462),(1592,27038962371686654977385556949101292786752914767876),(1593,68627683116605124778811016582646874150),(1594,139098153812020),(1595,81372182741044),(1596,3791284591385592259339281184908107224923029508),(1599,9335083947120890716324),(1600,52782397054999),(1601,93091752605228492617228293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262081c16709a1 0x49c0b08a2703c6 0x195c11381370102 0x8fa040c7dd0c66) (w 0x1dc42f480810bf2 0xe8c19e81030ca6 0xe1c1ce839b074a 0x1a7436483df08ba)) (q (w 0x1e0c37a89ff0cbe 0x2c7c3bd89b11572 0x18e454a85b50ef2 0x89c5f580a30166) (w 0x320c3ee83d1082e 0x9c45ea87850ca2 0x1b2431281e68103 0x320c059863f1362))) (q (q (w 0x2a5430c87850ca2 0x89c20b8beb0146 0x1dec2da83d10ef2 0x120a0b1c27117aa) (w 0x1fda0c5c7270c4e 0xe741d1810301be 0xf840e781630316 0x28c54a86190102)) (q (w 0x25c4364809f0fba 0x26c40488ab913fe 0x1e143288c830ef6 0x2fac2da8779163e) (w 0xf4420b8bd5044e 0x289a040c10504e2 0x1a9c0b08a2b03c6 0x2cc14782950c7e)))) (q (q (q (w 0x20409e89bb047e 0x89c6418b1f17d6 0x1a743288091020a 0x2f543c287790d92) (w 0x105c1e885b504e2 0x2a8c49140818fba 0xa9c2e889290c3e 0x249c451891b110e)) (q (w 0x28e240880c8123 0x24206fc47f1019 0x1b8c34640918102 0x1041a0814705e6) (w 0xe741cd84070076 0x104203403b8002 0x1a34188805f028e 0x401d86ab1442))) (q (q (w 0xee24783e48003 0x4165ea877b1362 0x11d45e385d11001 0x24604f83fb0122) (w 0x30720b1c0e70e6d 0x623d847f0002 0x225c0c5c5d110f9 0x6ae06a8ad68353)) (q (w 0x190401480230321 0x267444341ad845e 0x105c2da83e50896 0x2f543bd89b107a2) (w 0x6620e6c92704de 0x31d20e7c02702e2 0x78649381cd015a 0x5940f3c03d028d))))) (q (q (q (q (w 0x5940f3840683d7 0x79e344863701ba 0x25b2106c55302ad 0x24c0e042318126) (w 0x8d60498a3c8383 0x291211dc0930aad 0x24c55b42778126 0x9fe04982a284fb)) (q (w 0x52007c093001d 0x24c00c40158126 0x88604982208033 0xa12140c0930555) (w 0x24c4e142858126 0xa6e0498bf4852b 0x290a14ec093184d 0x71410a40938126))) (q (q (w 0x8b43458afb0412 0x2fac02281eb036e 0x79c37381cf02e2 0x1e1434e86c907a2) (w 0x716013877912e2 0x6dc116868b0415 0x5c43738beb03d6 0x1a741e881e7039e)) (q (w 0x9c3bc89710f0a 0x24404081e082e3 0x1dc20f0c1890be6 0x4d458141eb845a) (w 0x31ca105c25b031e 0x82c3b842a3845a 0x1a415186f90412 0x18e432085f3028e)))) (q (q (q (w 0x1a63ee86330d0e 0x1be40838279022d 0x17cc034825b0ee2 0x1f7400386710c82) (w 0xd9420382e3070a 0x199432081cf0ca6 0x11d433d86c90b6a 0x784237847308e2)) (q (w 0x9c1ef80ad013e 0x1e1434e877912e2 0x17cc048826f17aa 0x105c0c487dd0102) (w 0x5c40e2406987a2 0xf4403480dd080e 0x25c43ee8081082e 0x2441378bd50ef2))) (q (q (w 0x78423784710be6 0x11d44098189013e 0x1a60c4809f03c2 0x1b5c083cb090ee1) (w 0x45e37386eb05b6 0xb8c3708c590be1 0x2c7c0b08117062e 0x28411781ab080e)) (q (w 0x1ffc034800501aa 0x20420b85b507a2 0x25c43c286c90fba 0x2441378bd50ef2) (w 0x11cc23884750be6 0x62404f81e108de 0x16ac0f8825e80d3 0x59c08184cf0ad2)))))) (q (q (q (q (q (w 0x9940f78098822f 0x18ac08b840104f6 0xd941bd82e3070a 0x11c423a865f0cf6) (w 0x27c0f0846f08e6 0x19640d6876b0cca 0x27fc32a83d103ce 0x8bc20b877912e2)) (q (w 0x59c04087dd0d92 0x2f543c2869d004e 0x6242f9809104de 0x14bc4908102822f) (w 0x8bc32a811706c2 0x1f7420b806902ce 0x25c43c2869d0d92 0x9bc5ea877913fe))) (q (q (w 0x1a60c485f30122 0xf44034848f07c1 0x1dec4d884170b6a 0x17cc048826f17aa) (w 0xec0c4809f03c2 0x26c420b85b507a2 0x2441378bd50ef6 0x62404f81e10be6)) (q (w 0x1a6116894a8077 0x58405081070355 0x1b5c01381ad0c82 0x41e313881a8143) (w 0x62404f84750076 0x51e2ea891c822f 0x47a0b8c317080d 0x1734422411f821e)))) (q (q (q (w 0x45c40641c590b6 0x7862e6891c839f 0x28942fd41e79252 0x1e442968533111a) (w 0x12040f341ef8ef6 0x62408b81cf013e 0x7ae2f481ea839f 0x41a105c4610fd9)) (q (w 0x1744494425b88ea 0x228c151c61904f3 0xaee08b826f0557 0xb6e30c811718b5) (w 0xe1408e827b0131 0x9945a7840706f6 0x27c1e880db0002 0x1e0c37a865f0cf6))) (q (q (w 0x1f7434e8a4b0cca 0x27fc32a81890102 0x8bc20b877912e2 0x2f543c286c902ce) (w 0x199423083e1101a 0x59c11786551496 0x105c2da83d105b6 0x73c0c487dd0102)) (q (w 0x1e1434e86c9022e 0x27fc4b8877b1362 0x615d8bd50ef2 0x2f54000820b03dd) (w 0x62404085b50576 0xec08b8927015a 0xee3138c5a8003 0x26c455a86270fcd))))) (q (q (q (q (w 0xec1378bd50ef6 0x4140e6403b8002 0xf4401d809104de 0x20404f84170b6a) (w 0x186401dc0010312 0x2640e680908133 0x27c000803b08e6 0x1cfa000c1890102)) (q (w 0x78c0db403b8ba2 0x5a406c811f080e 0x274c3748639011a 0xaaa046c6fb165e) (w 0x11843f340918c4e 0x127413a85fa8133 0x11e436b80a1057a 0x30e42ca847b087e))) (q (q (w 0x8bc0d5816102ce 0x1de413787dd000a 0x1e443c2869d0d92 0xf8451a83e50c86) (w 0x2443d8877b1362 0x105c2da83d10002 0x2860c4809f073a 0x99409c843b0325)) (q (w 0x594022803d045a 0x2f4332866717d6 0xbbc0cb84070142 0x16d41e883e507c2) (w 0x9bc0c487dd0102 0x26c43c2869d0d92 0x1ec43bc89710ef6 0x28600084170122)))) (q (q (q (w 0x29ec4e982b1165d 0x28422a87e6817b 0x1a8c0b08a668143 0x15040f5810598e2) (w 0x1a743bc826f093a 0x1f7431c87b10f0a 0x1a741378104822f 0x1f7431c87b10f0a)) (q (w 0x168c14c85fa820b 0x45c14884a7020a 0x1e1434e826f008a 0x25c43bd879112de) (w 0x2032082c7b10ef2 0x30bc37d811788f6 0x1f7431c809f0c86 0x26c453c80b1016e))) (q (q (w 0x62405087b10ef6 0x24400083d1082e 0x1f7431c8c2f01be 0x2c405b8643013e) (w 0xf444d8818914f2 0x2443d8877b0142 0x6c206fc001082e 0x189c57d808d08f6)) (q (w 0xe7401e85fb0326 0x59420382650b4e 0x186406f80dd17d6 0x4e425084a303d6) (w 0xf8405880b7020a 0x2842308a79146a 0x1f7404f85b507a2 0x1a74364826f0312))))))) (q (q (q (q (q (q (w 0x1e444d887850d0a 0x27fc4b8877b0c86 0x105c04887b10ef2 0x2b462a403d8002) (w 0x1fb42308a790bf6 0x14cc4468af9026a 0x16d41e8803d0a5a 0x25bc4d881890102)) (q (w 0x2443d8877b0f22 0x6a201ec001082e 0x11d4239881b17ba 0x1204494408d8312) (w 0x234451880d0ba2 0x126c0c48081013e 0x5c2046c03d0002 0x24600280d50db2))) (q (q (w 0x4e40db81e30d4d 0x5a4203822d04ca 0x3745f58165008a 0x1aac37480910c72) (w 0x9bc238846f185e 0x25c43c2869d0d92 0x2463d8877913fe 0x59c1ce81171871)) (q (w 0x1406a822f080e 0x9bc3ee841707a2 0x11fc23d86fa800b 0x28617687dd101a) (w 0x6dc0f181170179 0x101c1328139073a 0x3740b2804502d2 0x9bc05086e90c72)))) (q (q (q (w 0x24400289ff0d3a 0xf8417687dd05de 0x16d43bd89b1146a 0x1b243bc897107a2) (w 0x420b87b10f0a 0x60c4809f011a 0x11d422b89e10ffd 0x4225803d0102)) (q (w 0x112c4808189013e 0x624040803d0002 0x3c00c873e8003 0x6400a875a800b) (w 0x11d448f403d801e 0x40c4809f1026 0x1162ba82768003 0x2032040c0fd014d))) (q (q (w 0x9b45f5408d820e 0xe6c19e4091844e 0x4435409f873a 0xa6c2ba81868143) (w 0xe45048a13046a 0x239432080750a46 0x26c43218a3506ca 0x29e11187dd0936)) (q (w 0x8c411a804505a1 0x88c03a85231412 0x23945a781e0808b 0x29c38880bd808a) (w 0x2dc05885d101b6 0x1f9c41e8c5b1246 0x1894050849b07a2 0x2f2053c927082e))))) (q (q (q (q (w 0x20f462d892301b6 0x16d41f2870312e2 0x249a058c3d1082e 0x29c05880bd8c4a) (w 0x1512053c49b0142 0x26c43bd80b19822 0xf4444387e71572 0x37e23a84170b6a)) (q (w 0x249a082c997169d 0x11fc23d80a701be 0x11d4494808d08ea 0x145c25c408d811a) (w 0x189c05040a7829e 0x246a06fc00110f2 0x2b412d81179096 0x47e4478886823b))) (q (q (w 0x68445d806b030d 0x8c40a5854b034e 0x88c44488250a2e 0x47a09cc2c7058a) (w 0x23406f811d04b6 0x1e14364897e823b 0x257c313892882e3 0x53c07a81a6832f)) (q (w 0x246c1118517022e 0x2f644380bd1246 0x5c00680130075 0x96c05880bc8077) (w 0x105c1f289b10ef6 0x4740cb85b507a2 0x1ff2046c08d01be 0x2762058c4750002)))) (q (q (q (w 0x205c05ecb3b0502 0x304440040df854e 0x2f615380bc822f 0x228a08ec2a7159a) (w 0x18ac06f41979822 0x26c43bd81168353 0x6a43ff87d1145a 0x16d41e884750162)) (q (w 0x2c604685d1082e 0x2eac14a823105a1 0xa9c08e8bf71676 0x26c43bd8196822f) (w 0x45c443811f07ca 0xf442e880b10142 0x23604684170b6a 0x2c649483fb178d))) (q (q (w 0x125c253408d811a 0x65e57f8be0823b 0x12a20d4c311080d 0x156c30b41ab892e) (w 0x6a606e81a88363 0x2320dbca871499 0x118448041cd891e 0x734046844b0fce)) (q (w 0x78e07389e4839f 0x1bea0f7c1cd0a89 0x4ac406863908fe 0x9041f380290226) (w 0x1f9c05c845f1376 0x1dec3c186511362 0x9b404882270f0a 0x1f740e681ef181e)))))) (q (q (q (q (q (w 0x10e420b85b507a2 0x23605881cf011a 0x2462e880bd1159 0x2c600085d110bd) (w 0x18ac61980910315 0x1dea048c0b10c4e 0xf443da8bd516c6 0xc1a058c001082e)) (q (w 0x166c1c880350966 0x1d42918355034e 0x1ee411183c3113a 0x12542e883b7115a) (w 0x1cac20183090c56 0x28b438189b112e2 0x105c1e883dd0e3e 0x148c1ab40b18162))) (q (q (w 0x2c422b871e8227 0x2e2446d40918122 0x23404880010f6a 0x29c0228ac88163) (w 0x189c44a885717a6 0x134c198412b85c2 0x284c1aa859900ae 0x220403a85230b72)) (q (w 0x12543db83b70786 0x4ac58388910446 0x26c439483e105c2 0x9b43888971015a) (w 0xfec46d896b106e 0x18ac20b85b507a2 0x62e3138ac48257 0x1ffc60789fd1459)))) (q (q (q (w 0x36c0c580df0fa2 0x16d41e8862b0256 0x1f4206fc255082e 0x278c13688db01b6) (w 0x37c225845508ae 0x246058808d0122 0x18042cd81fb04fd 0x2c62a683cb1832)) (q (w 0x11448d82e711c9 0x249c3128923014e 0xf8458382e1107a 0x20dc38880ad1362) (w 0x105c2da83d112d6 0x151405088ed1902 0x244443808d0122 0x37e0b188b08143))) (q (q (w 0x1512040c22b0101 0x228a095c8db04da 0x23409585d11902 0x12048c0a10122) (w 0xafc0e04005802a 0x4ae1688b2b0143 0x58e42182a70446 0x189c315895f12b2)) (q (w 0xefc60e418b90b6 0x21c08080fd016e 0x48441b84950116 0x20741578457024a) (w 0x88c16887f70f9e 0x25643428729054e 0x18ac38c897112be 0x23420b896b0c4e))))) (q (q (q (q (w 0x244000887b11ba 0x21ec0c588b2810f 0x1fda05bc8970002 0x36c40e418b88ae) (w 0x24a404380b7039b 0x1fda043c091112e 0x2c8205bc71116f6 0x69c1aa85470a9a)) (q (w 0x23d403a85230b36 0x88c18483b70786 0x1cac4ac8403092a 0x1c0c4d8862b12e2) (w 0x1fdc3e78457145a 0x257c20b83d107ba 0x73e000887b0c4e 0x24a20f7c2ef1839))) (q (q (w 0x21c048808d039e 0x236310886a810f 0x21a048c0870002 0x14e452f41cf8c32) (w 0xa540d341fb8896 0x82e0a78bf70a3a 0x8ae04384730145 0x282116c62118c9)) (q (w 0x210c0f180a18586 0x22c07e81ee84b7 0x273c09281211236 0x114434289b11532) (w 0x1c44491844b08be 0xae430f88370e32 0x96c45180db16d6 0x1d8c4938039054e)))) (q (q (q (w 0x1f9c406883d0f86 0x2fc06281cf0c42 0x16d41e8822d015a 0x1f740488087082e) (w 0x1ac0cf40918456 0x26c454c41ef82ea 0x9d63108886845b 0x9d213dc5170b25)) (q (w 0x772048c0870122 0xa4c12241dd85d2 0x27cc25585ab15e2 0x1c243a3870d0ca2) (w 0x25cc201429187ce 0x2cb45424299861e 0x5cc09a827d0522 0x1d42918a13034e))) (q (q (w 0x2474187831311ca 0x268422f84510baa 0x249c111811f0fce 0x187c3108923107a) (w 0x181c20b85b507a2 0x8ac0488233010e 0xa463ee844b039e 0xa44155c6211145)) (q (w 0x5740d04291810e 0x7640e042bb805a 0x9f41688605057e 0x148c50981a702e6) (w 0x2a1417388e500ea 0x249c491822316a6 0x181c30f8621107a 0xa4422581cf010e)))))))) (q (q (q (q (q (q (q (w 0xaf634986fa8523 0xa4614882ab010d 0x87c161c3c90af5 0xb4415f81c11416) (w 0x148c0d2817304fa 0x247418788e500ea 0x1c0c4b884030baa 0x249c111811f07ca)) (q (w 0x187c3108923107a 0x181c20b85b507a2 0x8ac0488233010e 0x21c1558291039e) (w 0x2360438001011a 0x1e14364882d1019 0x16d460780870c42 0x21e0468091082e))) (q (q (w 0x21c046c621123d 0x247a0e7cc690123 0x253210fc0870c4e 0x4438821f022e) (w 0x21c0488951111a 0x303c58f87788003 0xa5c2204091844e 0x73a10fcab908c2)) (q (w 0x16d420b80010122 0x1dfa000c08707a2 0x2062043cb4f134e 0x269c413409188ea) (w 0x8ae0ee83e6839f 0x8aa148c32d0349 0x2184548422b9362 0x52c52742bf9112)))) (q (q (q (w 0xb6e02d833e8297 0xb8e06d847512d5 0x8662918219034d 0x235a179c5770b2d) (w 0x41451a430b80d6 0x145c25b410587a2 0xe3c18143118a8e 0x7dc13f8bac862f)) (q (w 0x1d428e81a3034e 0x3540ee432d829e 0x1c403587368673 0xcf4237833886ab) (w 0xc3c4b18965169e 0x310219cc3d10352 0xcfc51a809f003e 0x25c437a870b145e))) (q (q (w 0x35406e87410e92 0xc3c5b787730952 0xb9c2df83d1092e 0x16fc5a584a8813f) (w 0xd7e1538acc86bb 0x253a1b0c15f0345 0x156c51d4363861e 0xdb61878a4d067a)) (q (w 0x12e425b80331801 0x1c5a1b9c24f0067 0x7ea1bbc31502da 0x18044ce8135015a) (w 0x2474125824d092e 0x246c2df85c7054e 0x22dc4b98b4e83f7 0xd821bec8811116))))) (q (q (q (q (w 0xf443b98087026a 0xd864f883e0810f 0x211a1c3c7df0349 0x26c43798a35183e) (w 0x8438887150c82 0xf4404f89630532 0x12d40a883168043 0x22444c38b530622)) (q (w 0x27e28d849b0be6 0xa662df88c507c1 0xf4451a89970351 0x1d4c3d28a708353) (w 0x158c20187150c8e 0x249218bc31308fa 0x172c451439b8002 0xdca1d1c39b073b))) (q (q (w 0x25721b9c51b029e 0xf1e30e83a58ba2 0x2c1c12d80bf11ad 0x214c1e3895b1196) (w 0x172c12dc001115e 0xf6e30e8c0c878f 0xf7e5d780f70499 0x22c41538623115a)) (q (w 0x3dc583440187b6 0xf1c2008bf88873 0xd8212dc3a304b6 0xb9c24b836d0a72) (w 0x1c24379870313fe 0xc421b0c3d1146a 0x1c3c5a0436d829e 0x29c02288f08747)))) (q (q (q (w 0xf8424a82e10786 0x1c444b889b10e52 0x1f2c06d847512d6 0x214c20983d11032) (w 0x1154314895d12aa 0x42f985bb0c3a 0x36c5408a7c808b 0x1fcc40c85bf08ae)) (q (w 0x11cc4aa836d1266 0xf1e15384130c46 0x2572200c44508d1 0x2a6208bc3c7022e) (w 0x2e621e3c5bf05ce 0x24cc0a785170066 0xa9c1ee88f1078e 0x16fc0488a7c8067))) (q (q (w 0x267422584131266 0x11408b895a8877 0x11612d80010736 0x21a21ec5c51251) (w 0xc3c49a8ac905b6 0x23cc5a787150de6 0x2641b042db87a2 0x249c1b985bb1236)) (q (w 0xf744c78435123a 0x14842f184110b8e 0x249c30d89228133 0x2660228099087f) (w 0x10f2220c5c511e9 0x7ea04cc0450132 0x2ebc20882a71546 0x246c0db83c683f7)))))) (q (q (q (q (q (w 0xf441ee837311ca 0x157415385c7123a 0x7ec2e3891d1246 0x11446683d10132) (w 0x6de20a88e48133 0x10f402288cd0132 0x3740104099808a 0x24d4564802181aa)) (q (w 0x23341b988f305b6 0x96c12a82d307ba 0x171c4a084730826 0x187431189570a42) (w 0xd820fdc0450132 0x23d449b84570b76 0x171460983d312be 0x23341b984130a42))) (q (q (w 0x36c08242db87ba 0x18a449e8931102e 0x4121e3c41308aa 0x24d43fa8457158a) (w 0x104c12a83c71282 0x23cc31488ee878f 0x23341b982db078e 0x96c0fd85c707ba)) (q (w 0x2eba0fdc099008a 0x8b4388425b8872 0x258c2df82e7054e 0x96c49e88ef1262) (w 0xf441ee88cd06e6 0x11cc116c4130b8e 0x62c1b042db8c46 0x304c47a89370b7e)))) (q (q (q (w 0xdcc20985210b8a 0xdcc1af83dd119a 0x7ec16d83dd119a 0x21a022c0450132) (w 0xf44445837d00b6 0x21e52088891102 0x8d204cc61d110d 0x171444b418b8aea)) (q (w 0x225404cc09903f7 0xb6e00080451126 0x22040438a410041 0x11cc444888b10fe) (w 0x171c5d78411110e 0x171444b85cb10fa 0x11400088930a42 0x44498baf086a))) (q (q (w 0xd2c25a4021808a 0x27c2a380878b36 0x14841118baf0042 0x224c16d83dd0afa) (w 0x7ea010c001008a 0x444988870c46 0x188c44341fb9122 0x11401081fa85b7)) (q (w 0x1c444d888588043 0x170c1e88b4f0ee6 0x11624b82e7082a 0xd5c1ad83a70661) (w 0xcc6187882683f7 0x1e521bec3d116ad 0xce21e3c83b0612 0x1c0c38489710de6))))) (q (q (q (q (w 0x4142fb84a48673 0x170c24b82e7008a 0xf445a7871112de 0x10e62e18b90808b) (w 0x1f2c51683c31365 0x2e43f9444d8fe6 0x174445780db14fa 0x18744ae881908ea)) (q (w 0x42e1892508aa 0x25543148924889f 0x84227895a88bb 0x104c492444f8002) (w 0x113e000844f08bf 0x11bc0cb853f0579 0x50c31c419788e2 0x14fc1ae80d5185e))) (q (q (w 0xb9c24b804506fa 0x28d438487470352 0xd820d4c3d108aa 0x118429d89230a42) (w 0x170c17387e70172 0x26b447242bd892e 0x24721b0c99106bb 0xd8415e84638b8e)) (q (w 0xaf622780210002 0xd86290850f1279 0x204456384751565 0x2c8c29c8ace88df) (w 0x2e414b849f16aa 0x187423785cd0fee 0x1c3432882e70446 0x1c243a386f312e2)))) (q (q (q (w 0x1c0c38587990b96 0xd842e18455146a 0xfa21b0c3d10c52 0x2e414b8b550bea) (w 0xd8445682270fe2 0x1e6422780210b96 0xb9c22a8a350e16 0xd861e882bd0c52)) (q (w 0xc3c022819706f9 0x840c484970352 0x1c243a3870313fe 0xd8422a83d1146a) (w 0x23d2022c2bd0fba 0x2e43f041978b9a 0x201c23a80db14fa 0x11542e185cb113a))) (q (q (w 0x8415e8045119a 0x4cc0d04045889e 0x4d412241a98262 0x1c3429c8651096e) (w 0x1f9c55c8297043e 0xf444518227111e 0x87e29085cb0b86 0x171410f85e51251)) (q (w 0xf0c3e7421f9236 0x250c3fb8a2d0672 0x841e885c5181a 0x233447a42bd889e) (w 0x18742e382bd0b8a 0x1142278021043e 0x10f421f80458fba 0xaf630e821f889e))))))) (q (q (q (q (q (q (w 0x11422785c514c1 0x1fd2022c2bd043e 0x171c4a0830f0d82 0x29f210fc8cd11e6) (w 0x1fd405c8457158a 0x8410f8926857b 0x257a10fc045089e 0x11410f83398b8a)) (q (w 0xc4c60e4045889e 0xd74227421f862a 0x11420a84130822 0x31e401483e6808b) (w 0x170c35b89b10486 0xdf63ce896a86c3 0xfa60b683150d35 0x113e00080910735))) (q (q (w 0x1fca237c62312a9 0x25ac38889b1145a 0x4010847187a2 0x22ba23dc39b089e) (w 0x1a0449f447d8ba2 0x16640af817b0ab6 0x25541118a130a46 0x125403a83b7078a)) (q (w 0x11344ff872b11e2 0x115c3e587031362 0xf4445787f3145a 0x36c40c447f8002) (w 0xe6c23d847f0907 0x113e0008021089e 0xf144aa82231841 0x1cac24a83b717c6)))) (q (q (q (w 0x20643e589b108ea 0xf443f98a2d08ae 0x206406d8470878b 0x11fe23a8b8088f7) (w 0x113c49983c50735 0x11600080450042 0x4ae111854f0255 0x23920eec5eb03b9)) (q (w 0x172c453439b919a 0x123e3208652889f 0x172c24cc8cd1139 0x26c44b78298893b) (w 0x127e05c87f68533 0xa6624b82e70531 0xc3c36085cb0fb5 0x30342e3844f0943))) (q (q (w 0x127624e8021073a 0x211c36681dd07c1 0x29c418b8a95098a 0x170c53682b902da) (w 0x1c444d88473044e 0x191c3d287150ea6 0x2cc18783d11446 0x4c4188884e8167)) (q (w 0x4d4059824483bb 0x2a8c18887d10516 0xa643f486230fe2 0x288c38c87110ca2) (w 0x1f742e183d10d82 0xc3c010849d044e 0x207405b89828167 0xc3c05983d10b8a))))) (q (q (q (q (w 0x24f2059c49d0042 0x28b43f540b78c46 0x11d420287111362 0xf440598ac71022) (w 0x127412a85c70042 0x26c451687e08167 0x36c23a84050e22 0xa661e888cd100e)) (q (w 0x2ce24e80210166 0x1c4422880810455 0x26041bb83170e32 0x203406d82b91306) (w 0x170c1e887e70172 0xe6c18787dd0042 0x171c48e849d0166 0x206059843d0166))) (q (q (w 0x219421a8b590bc5 0x8ae4ff82f08167 0x90c4f586b505de 0x170c09e8497188e) (w 0xf9218bc26b044e 0x1af4490870b08a6 0x170c1e882410872 0x196a1bbc26b044e)) (q (w 0x81c0c784398276 0xacc1bb828b05a2 0x1c443cb8a23055e 0x3741b086c30d32) (w 0x59c11383d101aa 0x10121bbc31704d6 0x7941bb44519466 0x59c135845101b6)))) (q (q (q (w 0x1f741e884730166 0x79643580b3844e 0xf9c00183811441 0x11e44d8836107ca) (w 0x1a6c22886c30626 0xc5c64083e904c6 0x89c2e187dd07a2 0x79408f826b02ce)) (q (w 0xe11980810166 0x9ac081860d0f2d 0x1c5436487530fae 0xf443608a230e32) (w 0x29b440640b3861e 0xc3c059886b02ce 0x89c04083d10006 0x2ce2e3886e8007))) (q (q (w 0x1c0c36480690871 0x1f42034c26b0e1a 0x123c03441e58572 0x194412082430276) (w 0x1a613582270e1a 0x1a41b0ca2d0fa1 0x171c3f540698b86 0x1af4385836086ef)) (q (w 0xf44034813d0486 0x35413582270b86 0x792034c0dd01b6 0x1a453e837d08ae) (w 0x9ac23982270b86 0x1a405c837680d3 0x20400184630166 0x171c22740038fba)))))) (q (q (q (q (q (w 0x2ce31188ac80d3 0x2272034c00300d1 0x7962f184350b96 0x2ce44e851f0165) (w 0x87c2f581010885 0x172c059436181a6 0x1a400184a103ca 0x8aa001c003073a)) (q (w 0x129c3a587410d3a 0x1a61138497027a 0xf4a059cbab0461 0x14e403441e58172) (w 0x4f44f986df05de 0x178c28c8937092e 0x23d44598a5d086a 0x17142e58c1310f6))) (q (q (w 0x8ae2e1823307a2 0x89c0b381cd0d35 0x21ec4598a5d061e 0x8ac2e285cb1826) (w 0x8cc04083d103ca 0x75456d40038006 0x147c2aa81b3036a 0x27141c985e30a32)) (q (w 0x93430186011102 0xb6c44841e58bb6 0x147c1bbc8970457 0xa9c44089c50bc6) (w 0x176c05685cb03ca 0x208c44841e58006 0x178c1f2851f0e06 0x222c44089c50b7e)))) (q (q (q (w 0x2d9c444885d10fa 0x112c2e585c70bb6 0x10d453b43818c06 0xfa628c85e287cf) (w 0x188c4c84443886a 0x110c44088ef14ee 0x176c1e883811546 0x23d41f38b668703)) (q (w 0x221a1c0c381112e 0x1d3c4d883e508ae 0x16fc24b88c3099a 0x110c2f188890a3e) (w 0x220444b89c502ce 0x1f6442e887d1116 0x171c2e58381054e 0x2042ed83d103ca))) (q (q (w 0x1d4c44c41e58006 0x1c4438a896f0de6 0x290451185bf092e 0xf4442e88871112) (w 0x226a1c0c30f0666 0xf9e19988891482 0xf9c24d82db130d 0x217444b888b0896)) (q (w 0x17cc12686010c06 0x261c42a42db8b8e 0xf9e24d88870c46 0x8ae1f385130455) (w 0xa9c44b888b0702 0x17cc2e382db0552 0x217444d888a85b7 0xccc5b388891482))))) (q (q (q (q (w 0xdde55183768703 0xe041bb80f714ed 0xdde2e386030896 0x8ac44485bf057d) (w 0x225c445887d02ce 0xddc15482a710ba 0xb6c05685c70b96 0xc04085f303ca)) (q (w 0x27b451640038b8a 0xdf2040c5c30172 0x1e220f2c4810572 0x194411e422b827e) (w 0x8f460d8774857f 0x133412e861285b7 0x1c443a7879f080a 0xf9e2e18bca8703))) (q (q (w 0x110c0a7837711d5 0x2b41f285bf125a 0x26c42e2824d0496 0x22344ce844b054e) (w 0x14c42e588a907ce 0x11cc1c083d10a66 0x14c4297853307a2 0x171c49c85c512a2)) (q (w 0xc48f85cb1152 0xdde2b784d48007 0x1faa1c0c54f0461 0x204456382b90222) (w 0x11cc2f1843511d2 0x171c26b8c13114e 0x10d443241118b96 0x114e154815c889f)))) (q (q (q (w 0x57c16881a1005a 0xf441be8451055e 0x113c14c849886fb 0x137426f84d70bc6) (w 0x11e62e580030222 0x2714153825b1599 0x137c2f1844f08f2 0x135c2ed811109ba)) (q (w 0x178a088c49b0006 0x44448e84dd1322 0x171c00184d70bb6 0x110c09480b68223) (w 0x135c1ee8c131256 0x4a447340b78b8e 0x1394275843511de 0x21d223cc4d70bc6))) (q (q (w 0x21b421a84e30252 0x21a227c4d7089e 0x2222043c5470446 0xc3c239822d0d82) (w 0x239c49b87e909c6 0x135c2f184350b8a 0x126414c89c4845b 0xc26b85e30bb6)) (q (w 0x256436087f08533 0xa64271830f013e 0x10d411683730252 0x2dc2f18479089e) (w 0x171400184d707ba 0x248a04fc1110b96 0x264419984e30252 0x27c48e891b0bc6))))))))) (q (q (q (q (q (q (q (q (w 0x135c2ed83dd0222 0x55a001c5c70006 0xe04300409f83ae 0x4462b78598816f) (w 0x12d425b8ba917bd 0x8b628281578a8e 0x36c0f2429988de 0xc0c15488c883cb)) (q (w 0x12d425b803517be 0x1fca227c5470a02 0xf44113826b0102 0x11e609e80030002) (w 0xbbc03c80610055 0x12541cc87cb0332 0x29f4021872b01a6 0x115c360870d1362))) (q (q (w 0x20643f980b9145a 0x24409e85bf07a2 0x10e2ea88ae8057 0x11443b893f08f2) (w 0x224a0ccc0030002 0x4022819917ba 0x1fca0ccc49b0006 0x1136226839988ae)) (q (w 0x66449244798122 0xa620ccc0030002 0x17344ae80450466 0x24fc0cc893311e2) (w 0x11ba14cc0030002 0x224c15386010a8e 0x24cc2e6895d0532 0x4001893f0332)))) (q (q (q (w 0xf0c4dc896a8333 0x123e3e5829981b6 0x1fcc22b84731032 0x17344ae81990086) (w 0x6660018001127e 0x249224cc22703c9 0x66600180010332 0x83625a820d0971)) (q (w 0x11ee239800308f5 0x88c03a817b0349 0x11ec457802b10ee 0x24fc0cc84d70fba) (w 0x8b2015c00311e2 0x24fc0158933078a 0x11bc00188f10466 0xae00189250006))) (q (q (w 0xac0bdc5cd12b9 0x1132015c003127e 0xc49283d108e6 0xc49f802b02f6) (w 0x3dc07a83c68057 0x16fc1e3cb07015a 0x1fcc22b83dd1266 0x22ba226c2a71546)) (q (w 0x249208bc0a1022e 0x2492226c8f1089a 0x1134237c9550c46 0x24fc0cc817b09ae) (w 0x1136001802b1126 0x55423dc8c90605 0x151c25b84b5093b 0x13dc27e893312aa))))) (q (q (q (q (w 0x1252250c33309ae 0x1cac3e584a38786 0x115c4aa80331362 0x21dc4928bc70c46) (w 0xfec1ee87f30942 0x181c19982a707a2 0x224c22685cd12ba 0x664001893f0056)) (q (w 0xce13684988057 0x113643584f51235 0x113224cc2710f69 0x2f0442044a19546) (w 0x135c098882109ea 0xac31084a08953 0x2b0c43244a18332 0x203401988a28957))) (q (q (w 0x134e3108c088973 0xac2ea86210971 0x27e414a81a48973 0x13de310891c89df) (w 0x24da25cc02b0972 0x140e55185cd15ce 0x173443d84fb12b1 0x24da295c5030a1f)) (q (w 0x15c427a85930a8e 0x8842e6827d10f6 0x14b615084d70952 0xdf2287c52b0a1e) (w 0x36c23a826d044e 0x207449488b31546 0x8cc11185cd0baa 0x248c276891a86fb)))) (q (q (q (w 0x14ae2e68b0489db 0x14ac297c5cd1251 0x27e21bec4d706fa 0x65a295c83100ea) (w 0xa5404981a500ea 0x14ac1be82a90542 0x27720cbc4d70a1e 0x2a8c150827d0442)) (q (w 0x20fc27d893d0a8e 0x2b1a1bec84509ae 0x115c23a88370ba2 0x1fac40880b9123a) (w 0x66425c81971286 0x13d442e41978056 0x13ec42e44b99112 0x128426945319122))) (q (q (w 0x15c42c944a18056 0x14c413e85470442 0xa8415388250972 0xac0cc84d70942) (w 0x2fc12644a1832e 0x28140d3814d0ec6 0x9d431088e500ea 0x65c015819909ae)) (q (w 0x68213ac4a10446 0x53c0a582950126 0x1884276414b97ee 0x9d426b893b0296) (w 0x128429581970056 0x13ba13ac19909ae 0xa9c049888100ea 0x128413a82a90542)))))) (q (q (q (q (q (w 0x13dc0cb819909ae 0xdf443742758056 0x1286287837d9286 0x115c06d8a81106d) (w 0x175449488b308ea 0x173444b87f7103a 0x2f446f892a8973 0x250c474888b065a)) (q (w 0x220403a81a489a7 0xa8415382950126 0x14ac26984b90552 0x135c0cb82750942) (w 0x12720cbc02b0332 0x113c25b84b5054e 0x214443a886d0a8e 0x11ec25a427589ae))) (q (q (w 0x546188854702a2 0x181c26b83dd150a 0xcc2ea88ac889f 0x246a227c44f102e) (w 0x11ee1ee81510c42 0x2244469884f0295 0x52e26b844f08f6 0x135c2e68151119d)) (q (w 0x5442e6895882a3 0xf320a5c3dd0296 0x166c2c9838b0756 0x24ac1118547139e) (w 0x9d426b814b17ca 0xccc27f84f909e6 0xe9c148414b87ba 0x9f42b88599053a)))) (q (q (q (w 0xaa404982230352 0x20449141518542 0x1754456826d044e 0x224414a81a1026a) (w 0x24c0a8884f0fe2 0xa8415483d107f6 0x9a44534081854e 0x250c277803301e2)) (q (w 0x164c2ba81ff0402 0x88c13e85471022 0x2f94422892b1116 0x52c15082a70102) (w 0x13fc27c84f304ea 0x135c1ee81970666 0x13ba015c02b0332 0x2344a840818126))) (q (q (w 0xc4a489390b9a 0x1d4040402b8056 0xbb41b088188103 0x27cc3818a7d05de) (w 0x2e451686c108ae 0x4f449284730fe6 0x11443b87dd07a2 0x23624b85bf1292)) (q (w 0x180c22583c71249 0x16fc1ee808d1126 0x52e4788aa31266 0x18d43a98c3f05e1) (w 0x16fc36186c512de 0x546113813d092e 0x59c0a8848304c5 0x224a0cbc22704d6))))) (q (q (q (q (w 0x22bc0cb819996ce 0x24cc0a5895d0ba2 0x252402288771546 0x65c23e895c8297) (w 0x25240228877011a 0x23c40a585151266 0x23c40a585150332 0x2492046c949008a)) (q (w 0x206406d845108ea 0xf440b3822704d6 0x252402288770297 0x666046846e832f) (w 0x65e0cb88af074a 0xb4413489c90449 0x1e4c56681530142 0x214c5838b0f018a))) (q (q (w 0x36c056843a82a7 0x764492881904a6 0x180c30083930aaa 0x8942228b7c8403) (w 0x2cc112c2d108d2 0x180c1c982011756 0x22bc0cc895d0c02 0x2340cb889302a6)) (q (w 0x214c4a483dd008a 0x54e5518932811b 0x65e27284df12aa 0x22bc24a812b159d) (w 0x11c44d880db0e56 0x206423a83d1145a 0x88c3f9845710a6 0x224c50481168333)))) (q (q (q (w 0x88c168819910a6 0x45e4788075124a 0x24920ccc4711249 0x24cc1968893078a) (w 0x21dc08b895509b2 0xac04684d7032e 0x23600188f110a6 0x45e43a8aa310d9)) (q (w 0x65e3038aa31509 0x65e0cb86211245 0x8060af81350d51 0x229427781a70172) (w 0xb1416080750272 0x24dc47387e90502 0x88c16882af1546 0x20dc2e88ab08273))) (q (q (w 0x1fc444884570172 0x205c491832d08ea 0x4e447789591262 0x135c08b852b032e) (w 0x13a427084db0002 0x236015808d0002 0x1f2c40c83bf0f8d 0xc4c33d872b092a)) (q (w 0x28b4360870d1362 0xf44492847308ae 0x77c4a480b90fba 0x25740a5847c822f) (w 0xac0228877022e 0x214c13e89490516 0x23415388930fe6 0xedc59f40458006))))))) (q (q (q (q (q (q (w 0x115c516859b1362 0x884492854708e6 0x139426f89551266 0x45e26b885307a2) (w 0x5cc45780db0331 0x1d440c84ef0902 0x135c478811710ee 0x24cc11089de822f)) (q (w 0x214c27284df12aa 0x115c23f413989ae 0x13bc0b98925115e 0x4e443b80751032) (w 0x11426b811712ba 0x9f447882a10056 0x170c3f980b910a6 0xc04682a71126))) (q (q (w 0x13bc0ff8592808b 0x1d413e8547022f 0x1f543f087e9052a 0x4e615087d70fe2) (w 0x7fc2c985471235 0x52e472807509de 0x135c110862110d6 0xcc4b341978002)) (q (w 0x1d4277881702e6 0x9f40cb88ef10ea 0xce00084d70542 0xcc0cbc52b1041) (w 0x13a426b808d097e 0x11400084db09c2 0x277c43d40338056 0x151c452419990da)))) (q (q (q (w 0x5cc09a85931376 0x9d627781a703fe 0xa4608c807d0f8d 0x1d43df88eb100e) (w 0x19ec4b8896504ea 0x28b438687030ca2 0x136c26b83d108ae 0x52c0ef80b90002)) (q (w 0x13a426b82210332 0x20da0a5c00109b6 0x115c0b984751562 0x1d449184ef102e) (w 0x9f40a588ef10ea 0x13a426b82a10516 0x65c05c800109c2 0x2343ee80330272))) (q (q (w 0x136c27084e909ae 0xce01580450002 0x1d413e8295022d 0x209442e8891130e) (w 0xa842f980331102 0x13a426b808d054e 0x11400084db09c2 0x11e449240338056)) (q (w 0xc019804587a2 0x180c225889a811b 0x11ba08bc4eb05ce 0x4e608b89331546) (w 0x2cc55183930449 0x257430086031756 0x62408b89330272 0x255208bc85307ba))))) (q (q (q (q (w 0x1374271893306da 0x224c08b88770042 0x2524019802b011a 0x114449408d8006) (w 0xc019808d054e 0x11627380008007 0xe01580330006 0x248c015caa31235)) (q (w 0x624254884e8067 0x54392408d89f6 0x24da08bc019001e 0x5cc15d41399546) (w 0x24c4270892a8297 0x89618d83768333 0x44213ac26d1799 0x15bc57141118792))) (q (q (w 0x142447842bb8ada 0x7dc2c942c18a0e 0xbb60a8879683ef 0x1d1c08ec4df0239) (w 0x7de0ff81f68637 0x12da0abc51302ad 0x172c456432d8a02 0xdde26f831686c3)) (q (w 0xe362ff838d0f79 0x20a02fc05f0325 0x14241124083872a 0x89626f884c8327) (w 0x30f21c9c5b7181d 0x16dc13a43958852 0xe9616c86f084eb 0x16021e2c1c907d5)))) (q (q (q (w 0x16dc2ce43c78b82 0x10ee1358a6887d7 0x202082c4150209 0x9ac1ea40818a22) (w 0x113e2e18a3887ab 0x87a237c26b188d 0x144c094421f85ae 0x54613581508253)) (q (w 0x2872101c5710405 0x137c5f4447182d6 0x11ee26f8c4c88f3 0xbc2034c4df00d1) (w 0x9ac21c42f1827a 0x11fe26e8a4c8873 0x312a241c26b0f2d 0x1704237449d85ce))) (q (q (w 0x54626f815088df 0x1a2101c1ff0405 0x9ac17840698b82 0x12860af8a8a85e3) (w 0xef61de80651839 0x12a61e485770b31 0x222a25cc3030979 0xc6c35d44d38b8e)) (q (w 0x23d428c89368637 0x13e64d4848289ef 0x24a426b83171235 0x24742f184431146) (w 0x221c2e385cb0b8a 0xbc218bc86b11ca 0x40a283c9ff0c6a 0x1b0c3a7826307fe)))))) (q (q (q (q (q (w 0x104418b450f82ce 0xc5e0018413082a 0x1d3c13283ff099d 0x14641af42658d86) (w 0x10444728a590bc6 0xc5c1afc413082a 0x10441ae43178006 0xc2098415062e)) (q (w 0xd7659b84ce862f 0x13f419e83bd067d 0x117e22f8002877b 0x8742aa4317862e) (w 0x104c1af811e8a63 0x6da08fc3170006 0x47c22f41b78826 0x7e42228616823f))) (q (q (w 0x1454058859308d2 0x9fc2ba8b530a8e 0x13ac55740b19546 0x9fc12641f982ce) (w 0x21b426d886e84ff 0x13a448e4317907e 0x13ec491435f90d6 0x13a44a1445f90d6)) (q (w 0x2dfc255446990f6 0x23441044ab9586 0xd141c48302811b 0x47c20b80028607) (w 0xcb40eb88548007 0x24dc26d8942823f 0x222426d888a882f 0x14d64e0891c8a67)))) (q (q (q (w 0x14de42084db1089 0x14ee27984db11d1 0x14ec47384e71255 0x66646f81988a77) (w 0x14f647784e111d1 0x4f435b896f05b5 0x14fe3d985fe85b7 0x5722a5c5051429)) (q (w 0x154e0d0802d03b2 0x155e23284670f19 0x158614682930d4d 0xb722b5c5c11845) (w 0xbfc1bc80150032 0x4dc093457b8602 0xd9c1b58486824f 0x18e406c88be8b03))) (q (q (w 0x16561ec8bf28b13 0x167615b8161144d 0x169e06080c70ec5 0x2b82185c0710615) (w 0x2b453540dd81ba 0xfe216dc2db0f0e 0x299411e45af815a 0x246c226813d0f0e)) (q (w 0x2d431f45e790d6 0x291a2f4c561015e 0x1adc2b545ef844e 0x25fc5df86c3021e) (w 0x36c1138233157e 0x1fe42ab8284821f 0x88c03a82d10222 0x22bc15c810f10ee))))) (q (q (q (q (w 0xa2c55189330baa 0xa1640c87f310a6 0x24cc55f8a3712fd 0x89c1198189045a) (w 0x9f4301422d915e 0x4443fc85570be3 0x214c43b822300ea 0x22bc15c822c8beb)) (q (w 0x17d414285d51032 0x171c4aa88f10582 0x124420c841b0c46 0x8b420d817a845b) (w 0x5740d3422d8b8e 0x155c5a98c310a7e 0xa1603a85230b72 0x170409e831b148d))) (q (q (w 0x2d4c2ff89330a72 0x125c09e8bb08583 0x151c49985c109be 0x16e42c882070a72) (w 0x88c142431b8ae6 0x18ec2b4428590ee 0x1adc4ff850f0bef 0x24cc09e8a470d6a)) (q (w 0xe5c18d84d70a2a 0xb0423285571662 0x59c113895d0afa 0xb061198abf115e) (w 0x24cc23c8a0107a9 0xa2c149828d1546 0x15f42f988af0582 0x1b6c14285d10fe6)))) (q (q (q (w 0x18b43d587a90dfa 0x15f411985f312ba 0xc6e25485568583 0x3ec02983f3030e) (w 0xb240da815c88f3 0xa2c0ba8aa305a2 0x304063829111ae 0x2240458479015a)) (q (w 0x1b1c33a8683024a 0xae406d82670d86 0x252411988af044e 0x57c40c81a70c0e) (w 0x148c0d287cb0fe6 0x180223cc22300ea 0x5cc13e812b8256 0x88c03a81a508f2))) (q (q (w 0x214c3ee88770a46 0x143c306826488f3 0x137c24b8a470d6e 0x2d4a132c167044e) (w 0xa84110827d0636 0xc6e28a88531546 0x167406e85e90ad5 0xf543ab86c90ca2)) (q (w 0x9940e387f3051a 0x22bc55f82270876 0xfca0e3c9490466 0x5fa2fcc8d70182) (w 0x17e4301827d0596 0x5fe4298c310f26 0x9f42fe82cf05e5 0x38c0c282688bf3)))))))) (q (q (q (q (q (q (w 0xb34144810b0022 0x2820c2c21b0442 0x614166c2d115de 0x11942ab8b310bf2) (w 0xc6c49981c702fe 0x104416084790312 0x214c3ee84910926 0x106c49f841911e2)) (q (w 0x5d427741c7845a 0x1d4358851d11ae 0xb044de87bc8583 0x30c430182a104fa) (w 0x2f5c1ad42c190a6 0x17ee05982f90a3a 0x1d4c252857f0999 0x136436186c512de))) (q (q (w 0x272c1484605892e 0x18362e0867512de 0x1a9c0e8c07b03a1 0xa4411c80b50c7e) (w 0xc54252874b0cf6 0x133426785850afe 0x98c158860d0e9e 0xb7404e860504ce)) (q (w 0x57c0ba82e105f6 0xed41d7820506a6 0x77c2bc8bd70c2e 0xa2c13e82cb059e) (w 0x125c26c85c1072e 0x66a04ec0db044e 0x25bc34184a70286 0x57c13386c30d8e)))) (q (q (q (w 0x764168819f055e 0x14e42aa81c303aa 0x89c06d809d0c02 0x125c26c85c10bf6) (w 0x17ec499847d02eb 0x1f2c16084670aae 0x1f7443b80751032 0x1fcc4aa88531292)) (q (w 0x143c2c28a2a8387 0x139435d86b70c6a 0x1a211cc167044e 0x2d430083158a72) (w 0x8e4523856b0516 0x8cc4578abf044e 0x1fcc4aa89330ba2 0x13360368ade875f))) (q (q (w 0x2f5c5d380c711ae 0xfc22c2c6b105f2 0x2cc17c85850aae 0x25740e183af0b0b) (w 0x24fc0e389550c46 0x124c208885311e2 0x8b424884190836 0x26b45bc8874838f)) (q (w 0xc544cc43af8b8a 0x291c2b5828b016a 0x89c13584f70472 0x171460985e31336) (w 0x17cc2e583d317f2 0x1b2424142398822 0xf541688757055e 0xa4c14682070516))))) (q (q (q (q (w 0x1fc4132c43b04ca 0x24f413584431262 0x106411c862306c2 0x10440e383af045a) (w 0x14e44b7811c8473 0x71c3348238862b 0xebe31184408473 0x239c13582650fc1)) (q (w 0x2ebc4cd815710ca 0x10442e5889d0466 0x8e447483af11de 0x71e20c822d038e) (w 0x2c1a116c15904a1 0x106c0018893139a 0x188c44b4239838e 0x178c38382519122))) (q (q (w 0xebc47742658b8a 0x178a132c265119a 0x22045d783af8e0e 0x8e413283d38cd2) (w 0x71e2088419038e 0x11d42e681c3127d 0x21dc16088190896 0x8e605a83c68387)) (q (w 0x12541eb83bf043e 0x1cc45088595080a 0x1de43c1865112e2 0x89c13683930f0a) (w 0x11d44a288ad1562 0xb3c34a421f902e 0x14fc30189d102ba 0xe4c22587791862)))) (q (q (q (w 0x22b4558821f04da 0x1444498893d0ba2 0x1d411984d70a3a 0x1f2440b84750fe2) (w 0xe3452a87bc84cb 0x24c42e8821f0896 0x87e49e87f10332 0x17ec1ad87d3079d)) (q (w 0x173410f42c185f2 0x1d43e482650582 0x70c315884f10ea 0x214c2c241c3838e) (w 0x13c42c3811c843f 0x36c4e886970e82 0x11d44578abf02ce 0x8cc0e388190ba2))) (q (q (w 0x24fc09e85c112aa 0x2ec2132c9330b9a 0x4f42e0847b0afe 0x87c13242c1892e) (w 0x2ac45d042658386 0x11941f8438d915a 0x11d42e8838c877f 0x1de43648971102e)) (q (w 0x16dc27485df0f0a 0x994315895304e2 0x25720e1c1c70386 0x2c12132c9550c46) (w 0x68a132c2650c42 0x28620d1c13500b6 0xf3e38a89710de6 0xf3c20480db08f9)))))) (q (q (w 0x71c49f84e3061e 0x25540e188f10782 0x1734132881908ea 0x2a74508444184ca) (w 0x11d44568ab10726 0x12462e8847b902e 0x124e5f2893d061e 0x124a278c77d0725)) (w 0x110431588ef0b9a 0x70e13281c70386 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,981897982156128310),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(16,6235476935654773530676),(21,1139543209493168224),(22,1044931881915957381),(25,1139514067334758496),(29,17114095670),(30,1035947774888738918),(33,136354944974902),(34,544992185599828041),(36,999917878961578119),(39,14295670953),(47,732891938021731965830582026247),(52,267426182051991750788048560132),(64,1040442027324833961),(65,1941645),(67,76473450466229845499650217),(70,1139503075641204841),(72,1116958684795887703),(73,1040433780048076967),(76,136901278277684),(78,3870629458963845921982991746055305369142320257001053569788602646694134210340407451665),(79,851279296895164548),(80,105015642783906),(81,69825431593047),(83,1085493417432490153),(84,12483518613),(88,631425893485996649898248151202),(89,1148557008569884834),(91,9408979020801566539938),(94,1148557009375109289),(97,139646366326880),(110,93694961005834405560000519),(111,9297839136966555172918),(129,108202919607636518030991401),(130,31133566511758590756855830),(131,138546586066974),(135,2765540146964325921459443991563721028195835933),(136,8892375605649040023728),(137,72845750530553640209686664),(139,981897982156275784),(141,309516142871316460355549650973),(142,107598678076772488547999780),(143,596758434119240263244606505128),(147,1900373798425918812705989290977633797357284378645394243588),(148,9335174030110769184968),(149,9335137972173604724898),(150,76775681939149551442460846),(151,1139543211641372845),(156,9372085532653945602148),(159,93089354384378223936118804),(162,10773348923201055662084),(163,12281757792),(165,574473093752453557095543177385),(168,93997782959226897801060393),(169,9335169526508389597284),(171,9335174030110768922792),(172,1026915284316102788),(173,1026919682362613892),(174,1026919682631049348),(177,9335137969424691437730),(180,108203325431501441642864647),(183,3991974965117418938032051443494425045818843140),(184,113944468511401592092008479),(186,259753546320254293565023033599113991126916086022602946501893569872522010635621002289573240849),(189,136354945024120),(191,626472621396758813170982117496),(193,1035927981531660455),(194,596756620213808327163427225762),(195,1035927981531652230),(197,631425591254555265834251837612),(201,1085494517682479270),(203,127554288156712),(204,1080990369707925609),(205,389300641935207681905832873525591345864708),(206,2150128559605231334346751075393563),(209,1044928033422876681),(212,127555161366691),(213,107598678058758090038738980),(214,4560924392418039826201839283701726798888091654),(215,815247201072742524),(216,140202632265839),(219,109957136179285),(222,1139543212245459140),(223,1026924081684324520),(224,102266259734690),(225,626472622134628576112384073781),(226,10939777126),(227,1139527810223382615),(229,107598678058756990325727277),(230,1143983580423577623),(231,12655038453846748471366),(232,1072088717232094399419046404113),(238,1139536611148849264),(240,17113596000),(241,104465886945415),(242,314463369556634417250026536991),(243,8456552544),(244,27038962371691806019827911825009506821073671340036),(245,124826203083700328024465463),(247,792729753027379335),(250,128452426897000134244352014),(251,1085497268139057319),(252,2089306092920198452038083394478102),(253,574473699433001609407595872390),(256,50478740939424735659728916),(257,596759340149382546285063635079),(260,14610298719827592028177),(261,8449514108801221148808),(262,76473118411307575420452996),(263,8117378108542367334452),(264,11400340069371561164822),(266,33853833920188962826453008),(268,8892235963271715520648),(271,631425893744251069130010599544),(272,132503634845858),(274,13134545706772720951337),(277,3434472669205577010997255577311417814017540102),(278,68915708509051679579209860),(279,11437373169657520111635),(280,140200551743650),(282,76171219038349435975631020),(284,93091014604860055328366597),(285,9298240004618901356740),(286,11363464596172608667668),(291,139654687866966),(296,1144046258827829300),(301,1139547611097112745),(306,139654621692001),(314,11363739317949035880468),(315,103915996954786),(316,12281954400),(317,8892402629997059506345),(318,139100905914530),(319,1139510223205318804),(320,9408979020801566482594),(321,126035017979635242799349786),(322,5172640921553347466653418499538984),(328,386578382959305066761281567924922548912145),(330,102266461036706),(332,16118796223202415022636319000456585233),(333,631425591254555267487008948396),(334,71939646596761015184359593),(337,100613703540832),(341,100064081944630),(342,138551150149807),(349,8892407130847169839230),(350,41874373572816906771121950268590825525),(351,15975150614599996571668),(352,2292169807874376466613528403714086),(353,76775681952659249403863214),(358,9335137972173604782242),(361,1491011),(362,120960709206197),(365,69291141274676460170567665513914605609),(366,887298196832829572),(367,896305396087570564),(369,103366736641765695759507487),(374,2109625644956379683443027552411689),(376,7261835529744121302002566739337220),(377,8892393607403165581487),(378,11953940565911115702276),(385,954878033323925636),(386,1026932878649892996),(387,1026937276964839556),(389,1116985626119446648),(392,1139543212245196964),(394,126039260973990218192724004),(395,1035953269896061033),(397,76473708761179273811271800),(405,119309763797158),(406,1085497268072390820),(407,1035941177416278150),(408,108203546837467422882717769),(412,138555176239228),(426,1135000024628928636),(430,11474343244840013709350),(431,1035920281392980064),(432,136905304703030),(433,157908964938884188368149435143232655269956),(434,15053020595190753755202),(436,923326993851793540),(438,1139543212245295273),(439,932334193106534532),(441,9187509989583680348329),(442,986377388634980484),(443,314467903544966805623409025044),(444,119860593524899),(446,76473044349573216445735014),(448,9408979020804653572258),(451,70126110063686956488917124),(454,465557790400909432412395667533198749270057),(457,13872496536165005320245),(458,118211795378312),(460,1116958684795871317),(461,136900539842632),(462,16710893622),(465,972895180478136453),(466,32039670540121858879045636),(471,1121515068766724264),(478,29962043701681905977858710483761782964475029241862),(479,1139531116745236676),(482,37480832969660160073408558),(483,93091014604860055328292869),(487,56995031847146549197536014829873602630),(489,9187564034979103572020),(490,886396201694690895436865437737),(493,136897587060790),(495,1121528810984349865),(497,12544200349672429617172),(499,126035018141778574823579701),(500,136904567357641),(501,13872496527367905648681),(512,122610379292876),(523,9371981942711529709673),(534,136903760986196),(540,421971238626495623837783361260723659489286),(541,38387195256937462955900969),(542,16711139424),(543,138554572267616),(545,16711983305),(550,1026913082138239072),(551,933434598162037657476048125972),(552,1906764406487333341657515841339414),(553,9335079425928003362948),(558,136355548995704),(559,1080956277666685024),(561,16710942816),(564,9371981909726180876393),(567,89767428043307229095829545),(568,886458763716739079472035536943),(572,189339732056227361501648564675673885454613349543616552),(573,39880531571710684058502271230416568373),(574,140204376522806),(575,13208364209366677250121),(577,11437445230550093045801),(580,17047478486),(582,13208364209366676987945),(583,337580048373134221583899720246128305168415),(584,42374010443564413117081498409016803381),(588,92367097372725),(590,31133566511758590756855849),(591,1143983580289343509),(592,1022588948940079709260549382217),(593,106389051217826615441039377),(596,8892375592454497632431),(597,1080973873006977129),(604,584377824689800799288105926788),(614,7969930302377963323527),(617,136901278089268),(630,1080989263015518304),(631,1044937379474096264),(632,15532703502798864965685),(635,9372067513853228646472),(636,11400551742402673942569),(641,626470506182276731657924845673),(643,8621046651157975999391358970568708),(647,69122087103394688369871064290384298025),(661,127554691555400),(662,626470506182281235257552216169),(663,15503179872),(664,8855504633850288808105),(665,8486529193585601749044),(666,1035953266741813344),(667,1035953269560516713),(669,1035953272043544681),(670,8855473093254163800136),(671,16980345005),(673,13429788193594314162220),(674,17113546806),(677,1040457422299799716),(681,71637415128336662732808358),(682,1080994217999302828),(683,9335169515514951745656),(684,1135037413527748780),(688,14905446626656480772125),(691,13503521126143398363182),(692,13503584177088541343790),(693,93091014604860055328464916),(701,1031444175731146949),(704,14967029965),(708,65969876107670226027881696733455073284),(711,1085497817962102972),(714,12617996333166656675859),(718,93696436745360302525505577),(720,16711139414),(723,117107988676704),(727,990910679573102613),(732,9408924972659309617328),(752,1031445275377049801),(755,4650124639657142066034568352445063787587239989),(756,262463237855265752723526688774),(759,93091014622876103441031209),(760,139102986289314),(762,5132063720829699127355238949781544),(763,33435841958855865607148112031400328547272652824612),(764,76473450416678704055296162),(765,42374274382315745167634795615640371336),(793,1751936540138848260),(794,3481897),(795,1769950938648330244),(796,1787965337157812228),(798,124521868339641412000743429),(799,1823994134176776196),(800,1842008532686258180),(803,3514711),(804,874017103053775739517267157009),(805,2089320948503085798942478038278166),(806,3514653),(807,1751958533056086060),(808,3547445),(814,3350799),(815,3547409),(816,1769972931565568044),(820,136905372639433),(826,3416349),(828,1143996227424780340),(829,3547421),(830,3383583),(832,13208364209916567396390),(833,3514655),(834,3547423),(837,3252517),(842,792726454156722215),(845,1785067471473744751977227037753366),(846,3547433),(849,1783483730447679532),(851,1819512527466643500),(852,36572293687334791633207316),(854,125359158239381),(856,125908377215123),(857,13208413748962578186278),(859,3416373),(860,2352987313126665153439487945244684),(863,39555880296571695595952518348562627324733364183078),(868,3547447),(869,13208413752811003355174),(877,3187055),(889,3481929),(890,3514697),(893,14610298737421724516418),(895,756685010740740136),(898,125906229297285),(905,13208413748962577801223),(909,1026900988382969956),(914,900800198816596040),(920,3514721),(921,954843394345042004),(923,1134987379439861884),(924,1143994578694602878),(925,1080944183911415920),(926,963850593599782998),(927,819735405523927094),(929,128150822743997068924469279),(930,3449189),(931,3481957),(934,2941225),(936,21103725755664602793293956060455157782),(937,3481959),(941,1035908187637710950),(945,80273342496864),(948,80273342496784),(951,9335137989218249908424),(952,15237560107816880586802),(955,107598382910851808959569961),(959,13208332683068834390054),(963,1032473428561865710277509947433),(965,1026920232118288521),(966,1117012568181407864),(967,574469467639091002962252726404),(969,1116993323036344440),(970,314471832406338143370275766292),(973,3383679),(976,2353014560199572512209739983388680),(984,13872496534515737878569),(986,11274756136),(989,8560320682280120287364),(990,1139542662422692044),(1006,67),(1025,8892362086054467592393),(1026,80273342496798),(1034,886468435123296014099766763527),(1046,93696437038111870624899103),(1047,36573991003988746660413476),(1049,7969952817076222886035),(1061,125906229469332),(1064,1035937876733272169),(1066,8707908163810620702888),(1073,125358553636981),(1109,9298064316948259307644),(1114,1085497268139319472),(1118,132504641413286),(1119,8052963392049588138169152433209348),(1123,9371972920119111884869),(1126,16711753897),(1127,9371972920119112179817),(1129,1080989268317249641),(1131,1116972980930379896),(1152,120954601340980),(1191,19275996696640531701773554442528407620),(1200,954873080286290009),(1201,103366958043230825345597513),(1204,117661972242521),(1207,3416421),(1208,3383639),(1210,3383607),(1211,231981141728482844655400983932343267865469223761395716),(1212,138553766912117),(1213,12617996333166656643094),(1214,11437260579666835972118),(1215,93694961032856553415680031),(1216,287233222348656069942127542292),(1218,1026937826519195816),(1219,8744567407048492089396),(1220,8744711522236567945300),(1221,136903760969800),(1222,119305065365576),(1224,119305065463880),(1225,977380080823631924),(1226,120960776315061),(1229,1121515062927687752),(1230,16980345013),(1231,13023824702788266934294),(1233,119303454752840),(1234,119303454769224),(1236,2548021),(1237,3088693),(1238,136903694819497),(1239,881448370657337257603008897060),(1240,3416405),(1242,15200554017583746711632),(1243,1139543212447015108),(1244,12654903335411828588624),(1245,11363739315200122454036),(1246,1139529467276402889),(1247,977381180335259702),(1251,11437233557518980341775),(1252,12617900199),(1254,1116974629257904180),(1255,1139543212245614780),(1256,1022566885453503851782761398294),(1257,262470492037476332793191841836),(1258,77078356138431175059701922),(1259,117110606307475),(1260,132503903371433),(1261,7933005284632488460420),(1267,125356406153333),(1268,314470321470415540720478142508),(1269,2109620692288900960889202582781972),(1271,119305065381960),(1274,855784546259771542),(1275,1085495064887853192),(1277,139102986403949),(1279,3383655),(1281,13171443699621292458022),(1283,1144045712428294318),(1286,14429905059),(1288,103367622126017478889357334),(1290,1044961021927170212),(1291,93091568128783305247465492),(1293,2892105),(1295,93091568025198314727579684),(1299,11437260579666835972134),(1300,1049450876786745509),(1301,732891939054749636707565772838),(1302,102762273731957281459183645),(1304,11474298200596664598550),(1311,1085498367650693201),(1315,93091014622876103306788905),(1316,389300641935232441916208542080267184160785),(1317,89464347826474012186419205),(1320,16712007893),(1321,11437233557519181594646),(1323,732891031327367257607480066056),(1324,16712081609),(1325,16712007881),(1326,9371765743541136334889),(1329,2352974934330993490893130210467860),(1333,120960574455877),(1334,2576083923407838528698169916964895),(1335,1085498367650930864),(1336,7748766872050519959116362566647870),(1337,1022571721747150195846537592854),(1338,841837009925958029095454613524),(1339,9335174023512826806453),(1342,287230502265566441726428758036),(1343,103915996954748),(1345,140204644991078),(1346,139653278539876),(1348,1144050653183541345),(1349,1022569908321500267456127115302),(1350,113945095817806883876028424),(1351,16979435581),(1353,8458230324885248585012813404741700),(1355,136905372786904),(1356,841875698208647449882487570500),(1357,2089320948503085798942478038278175),(1359,13909268418326325411862),(1361,139104396026044),(1362,8855401035659521876039),(1363,118761551593653),(1364,99139185693987379016704008),(1365,122610379309262),(1366,812120101089506725772176728081),(1368,1080963973643952151),(1372,102763306749625409194074141),(1373,972894627433619589),(1374,103366958029716727928602697),(1375,1116992775226073129),(1376,1116992766971650089),(1378,1135007169977704471),(1379,1035927976699158551),(1381,118211795779765),(1382,1139542662422429877),(1384,1144052852273913953),(1385,1144032512986611838),(1386,118761551200325),(1388,113945095673670252974342152),(1390,108202698242201285109932073),(1393,1144034165945630846),(1394,8892393620597305114799),(1396,65289927291497307614773383),(1397,120960776314901),(1398,77077913403062605470744752),(1403,119311306784854),(1404,13134604256868827963428),(1406,93693817303195487094300710),(1411,16980025492),(1413,107598678076773038438522948),(1414,16980476085),(1417,1148550411634589886),(1418,140200014823574),(1419,116560313360519),(1420,14295670948),(1421,108312969494662),(1422,1067478469435760772),(1426,1135026967362052244),(1427,3088743),(1428,981902380337037398),(1433,8412688192242478907524),(1434,266401423530833523479219857332663364526229284976967724),(1435,2941239),(1436,15643275875352775950416),(1437,12617949347),(1438,140200484135007),(1439,15348127970173423124560),(1441,1080983771162443888),(1442,881448370804924729788667142221),(1443,574473094970082794893887996036),(1444,139104395894989),(1446,139652943691981),(1448,104465885880343),(1449,139104396026076),(1453,7859128219301800099880),(1454,1134999473195065384),(1455,1085498367919128657),(1456,103366958029716727928528918),(1458,1144006672718241832),(1459,1139536062668251304),(1460,104465886789671),(1461,103367622112502831582208031),(1462,2089338279360887753966861708214294),(1464,1117024657372807265),(1465,8412674663849263267972),(1466,1026920232118288516),(1467,2231322579063310946033274303594518),(1473,2352992274559520290622906466279446),(1474,102762421346446116274118676),(1475,103366625956796553557893151),(1477,933435202624956471990024454166),(1478,3088695),(1479,120960776315013),(1481,13909340484167639949353),(1482,1148550411030347951),(1483,16980287669),(1485,762606126184779812882075762717),(1486,125906229469331),(1487,1026937825176912004),(1489,972888031773245588),(1490,981901280825409620),(1491,1031443076219478164),(1493,16980418733),(1494,125906699329705),(1495,136905372663977),(1497,128150822784538812426412070),(1498,118761551667348),(1499,119309293969577),(1500,1121528263174127700),(1501,999917878962151559),(1502,139652943814862),(1503,232751467802138580158089740310),(1505,1044931881915957383),(1506,762608847411554062319732629524),(1507,139652338819167),(1508,70126220906298579530875015),(1510,93091568025198314727579668),(1511,1085497268139327657),(1512,118209647952019),(1513,138554572218465),(1515,140201759989950),(1516,1135043453593198689),(1517,1135017065582436433),(1518,139103523217576),(1522,1080990362527146057),(1523,6937351635686232000508412083757078),(1527,255046176938117856474140295190),(1528,15369412741),(1533,881448370657337264749968695332),(1534,1144052852139696225),(1535,7969952816526467080339),(1537,131949784932448),(1538,140203706007647),(1539,139654889152609),(1540,131949919150176),(1541,138546988916832),(1545,16711139430),(1546,119860593524832),(1547,113945538413550667857018916),(1549,139102985756733),(1554,103367622112502831381028934),(1556,67103352950438944727810182),(1558,140204644991030),(1561,138546921832502),(1563,972894627567829125),(1565,2089338279360887753966861708238870),(1569,981897982155628657),(1575,17613609726801645310645872814238875652),(1577,812120101569158104334538973254),(1579,8117540287059636330629),(1582,8892402629995180458153),(1584,119989097627488584571437060),(1585,968384432145875092),(1595,81372182741044),(1599,9335083947120890716324),(1600,52782397054999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a220c16713a1 0x112c5a9893309ba 0xf0c4b88729092a 0x23c418787cb0812) (w 0x206423a8189050a 0x4f42fb848c850b 0x87c20489330626 0x1b1c47887530c8e)) (q (w 0x9ac131864b0d8a 0x36c142887702ce 0x181c2be8233044e 0x87e40c8475127e) (w 0x1d4c2b580b505e1 0x1b0c36286b70c6a 0x6b2142c26b044e 0xf1c4f586bb0c6a))) (q (q (w 0x3741178637016a 0x4f426f8497050a 0x6b61358167044e 0x1b6c2e8821f115d) (w 0x71c2f9862d0f52 0x173430381c30afa 0xf1e1d48596843f 0x1dec20484c30725)) (q (w 0x1ad435b897113a2 0x2e2c2ef43cf84da 0x124e274848d82ce 0x185c1da81ef0129) (w 0x8fc2ba8205026a 0xabc168828b04fa 0x1b244e8897f02be 0x36c11387850ef2)))) (q (q (q (w 0xe0416844c38446 0xd341e643818c02 0x16641fa81a717ae 0x8fc2ba80ad026a) (w 0xa2c13e82cb04ea 0x130c1c984d70702 0x89c2db8b490446 0x2d144e9434d84da)) (q (w 0x131c1eb887110da 0x59c0b584950626 0x27443988409080a 0x1de43c1896f12e2) (w 0xc5c29c85df0ef6 0x180c55186010896 0x16dc1458293051a 0xc4e12a82d304da))) (q (q (w 0x21940a08ba710d9 0x18fc18788710d4e 0x10240b3816b0562 0x27fc4e8897f102a) (w 0x1e143bc86c912e2 0xb4c13685b70bbe 0xc5a1ebc0db04aa 0x2d41eb8851174e)) (q (w 0x9d411f80ad015e 0x36c1e7834d0626 0x9b411385b708ea 0x17f462e83048627) (w 0xfd41f983110746 0x9d411f80ad026a 0x9b411382550b6e 0x151c40743118516))))) (q (q (q (q (w 0xe4c26b84db0b26 0x15d418886b70ef6 0x2d24111838104fa 0x2a8c1ea880e8623) (w 0xe8e1458293051a 0x201c2ba8c051515 0x2b45518ba704fa 0xe8c5238275101e)) (q (w 0x19444ff8483055e 0x177c3c287790d92 0xc443fe84e902ce 0x89c2db83fb0626) (w 0x2f0c04a431184da 0x185c10284d7076a 0x1dec2ba815f0726 0x1adc13e82cb13a2))) (q (q (w 0x88c1a683810d6a 0x15ac495409584da 0x24e414585e91546 0x8fc05a81268627) (w 0xac41898a4704ea 0x25fc06e859502c2 0x1b24328897113a2 0xdf42ef87850ef2)) (q (w 0x204423a809510de 0x181c1888939158e 0xb4c13682270b6e 0x124c3eb412784aa) (w 0x1f4423a80db012a 0x9b42db81270fd6 0xc3c4b88a10812b 0x148c2ef88310ef2)))) (q (q (q (w 0x88c0ee81a10a6e 0x211409981310afa 0x2084046848c824f 0x1fec23a80db024e) (w 0x9b42db8095108a 0x17f45af8494811b 0xb8458540958896 0x17fc1f888a50a72)) (q (w 0x25bc398809516a6 0x7762ef877b0f06 0x11942fe8aed090d 0x3d410c43118c2e) (w 0x2e3c1f98b1d02ba 0xc445a985ff07e2 0xb2c154827d0aea 0x77210cc2230702))) (q (q (w 0xa8413e82210aea 0x14e409e882e83bb 0x7745518601114a 0x86424c885f09d2) (w 0xec2e8880108ea 0x7762db823307f6 0x2340ee85d1114d 0x70c0e3821f0b9a)) (q (w 0x254187899e811b 0x155c23c857711e2 0x77649f84730896 0x10142cf8aeb14c5) (w 0x36c4bf86c70c8e 0x168c3d28612843f 0xc3c2048b770c8e 0x156c0ff88bd11e2)))))) (q (q (q (q (q (w 0x112405483f28627 0x23c418d8932869b 0x9542ec431b850a 0x98a1bec08d07f6) (w 0x59c113864b0636 0xd41fc431b90ee 0x3bc3c981dd033e 0x5cc4fa80cf01e2)) (q (w 0xaa4050827d0312 0x77642982a10442 0x135c10284a111e1 0x164c1d683c90e52) (w 0x17f42bb85f9012a 0xa84110827d0aae 0x2d4420443a390a6 0x1bcc37687151516))) (q (q (w 0x13ac03383c30682 0xe8c0bf88f1061e 0x2840ee88770f96 0x24fc23988530552) (w 0x776429812a82ff 0xb340c284650c05 0x214c0bf81dd059b 0x71c1be88af12ba)) (q (w 0x1e320bfc08d0386 0x29bc2fe83a7069a 0x142c2c98599053a 0x1b1c3988094853b) (w 0xae4135897f043e 0x21dc021828b08e6 0xfec2448819053a 0xa8411082a912ba)))) (q (q (q (w 0x87e429827d0ae2 0x47e2a38501023d 0x151c133815f0aa5 0x15bc39a85930d92) (w 0x142c2258557092a 0x89c06d83c30c06 0xa762ea88af0f96 0x27642fa82af11e2)) (q (w 0x8cc0c482230a16 0x206410f895d08e6 0x198405a813e843f 0x7cc2b387650c6e) (w 0xe8401f85a50c26 0x1e9c0928409080a 0x3fc35b86830c8e 0x1b0c36386c901fa))) (q (q (w 0x36c135897f177e 0x10c01fc2270572 0x252423984bf0087 0x21dc09fc57d11aa) (w 0x257440c87f3043e 0x2340e181c702fe 0x1cb426b84f082ff 0x2b8c2bb80950b26)) (q (w 0xfcc23284670bfa 0x36c1e78241015a 0x2f1c2db822704da 0x7ce145881d07f6) (w 0x3bc0cf8b1b07e9 0x78c4fa80e301e2 0x7cc45980a102e6 0x88c42d82a904fa))))) (q (q (q (q (w 0x78e26d813881df 0x5c613681710725 0xabc0b8812b1165 0x78c40e885b13b2) (w 0x1102077c0ef03c7 0x15dc57141f381b6 0x87e2328467012a 0xdf64bd8aeb0481)) (q (w 0xdf406c8aeb0455 0x1fdc11081df043e 0x216c14582a104fa 0x1e1432888dd12a2) (w 0x1de43c1873112e2 0x12642db84690bbe 0x20744a180ef10f6 0xb3206cc3fb178e))) (q (q (w 0x22cc06c822b90b6 0x11a42ef877903e6 0x250c077887b0932 0xfec5e385b7038e) (w 0x154a06cc621103a 0x142c04985930a8e 0xb8410f85ae8127 0x1e1c3288731047a)) (q (w 0x1e143bd8783027a 0x14b408f85df150a 0x15c4049887b0932 0xaa4150827d0442) (w 0x16dc11981c70516 0x18841fd8bc710b6 0xaec51f40ef81b2 0x112c2328467092a)))) (q (q (q (w 0x1b1c3988603043f 0x1754459826d12fe 0x142c11189d9055e 0xcd42d48c24859b) (w 0x2a1409e8777094e 0x1424280853911ea 0xaec2db821f0b2e 0xedc310846708ca)) (q (w 0x87e0e3844b092a 0x64e515815f0325 0x2a8c1e18a8511ea 0x2b8c10f82070f9e) (w 0x112c2328467092a 0x180c10fc621038e 0x1a744b789710e62 0x1e143bd87790f06))) (q (q (w 0x21ec24c85030bbe 0x207406c80ef059a 0x16dc0e383fb178e 0x2340e1817f0c42) (w 0x1374170894e811b 0xf0c1fb85c1092e 0x17fc3e589330a72 0xb2c1d180f716a6)) (q (w 0x11d44c68381061e 0x214c2e6893f0006 0x2afc43b40d98446 0x11d406d80d90636) (w 0x1734457893f1032 0x23411981c70ba2 0x112c1fb40d98fe6 0x1ca419e849505c2))))))) (q (q (q (q (q (q (w 0x102438a89710de6 0x3dc2e888af01b6 0x26341e084e3061e 0x255400185cd127e) (w 0x23406c881908ea 0x2afc54d40d9838e 0x2a2c40340ef915e 0x19444e884c3158e)) (q (w 0x9b41c987850ef2 0xf0c1b1417f8b6e 0x22943dc89bf092e 0x67c0af817f114e) (w 0x14ec1708b1d006a 0x11b45a983f70a72 0x15d430b83110bfe 0x10c42db800307f6))) (q (q (w 0xa8414a823104fa 0xaa42e880f901ee 0x2a945f2847a82ff 0x17440bf893d11de) (w 0x49a0bfc43107f6 0xec23a80db04da 0x16dc0bf884f0ff6 0x5fe1118380824f)) (q (w 0x23bc5528be50921 0xea0e1c3fb127a 0xabc29d87fb02e2 0x70c4ec8aa302fe) (w 0xf32093c1270862 0x14a40bfc59917ae 0x8842ba831116a6 0xaa4150827d0462)))) (q (q (q (w 0x70e5a4843107f6 0x10240f9830f10c9 0x23a215dc97101b6 0x201a18dc7c50786) (w 0x26fa19ac7af0786 0xcd415d87b90786 0x185c23684950636 0x153c11883810b1a)) (q (w 0x70c30186010896 0x1cc43bc80030ba2 0x10c442885df0f06 0x2d420e1c5b70932) (w 0xe345458409058a 0x23bc552887508ea 0x25c41fd8817127a 0xec23a82ba8637))) (q (q (w 0xc6c0e188450ff6 0x177c3c287790d92 0x49c24c843110a2 0x36431585cd0b6e) (w 0x2da206cc08d038e 0x3cc1158a8b0596 0x22cc234843111ea 0x126443d881d03e6)) (q (w 0x1de41fd8bc71286 0x16dc24c84690bbe 0x36c54f8392824f 0x5cc050832a8387) (w 0xaa413e81c31166 0x23d4273830f03c6 0xfec5e3885b0862 0x71c4a18127103a))))) (q (q (q (q (w 0x3643108265011a 0x15c404a82da824f 0x47c13e8221150a 0x8cc0e3828b0542) (w 0x21ec1fd8bc710b6 0x87a0f1c4990c42 0x188443d83fb178e 0x1cc40f186030932)) (q (w 0x1e0c34e896f12e2 0xfac3c2877b0ef2 0x71c21888f509fe 0x994046862110f6) (w 0x24a0f1c0d9024e 0xaa4150827d0ae2 0x20740f18223059a 0x8cc0e383fb178e))) (q (q (w 0x364310885b04ca 0xb2c0974127824e 0x1254134844b0142 0x1bcc545872f02be) (w 0xf0c03383410dda 0x13ac07780f30f96 0x214c001898d061e 0x3be239823310ee)) (q (w 0x8fc120802502dd 0x16b42cf85a901b6 0x27fc54589630812 0x1e143bc865112e2) (w 0x28c44bf412f861e 0x18f20b7c2b901b6 0x23c05a82eb00c6 0x1974320807f0282)))) (q (q (q (w 0x40407e8365033a 0x18c1dd8c5280c7 0x24cc2a3827a80ff 0xc4c538856300fe) (w 0x25c40ef894911aa 0x1e9438a87530de6 0x1a1409281210c8e 0x11cc18784090e32)) (q (w 0x13ba047c2230fe6 0x5b404784d701f2 0x1c64364826702be 0x89c15c80db0812) (w 0xa8413e8bb7115e 0x2634187847310a6 0x18c499408f8006 0x22c2258459139e))) (q (q (w 0x49424a816b02da 0x1a1439482670242 0xf0c38c89710d92 0x89c06d87cb0812) (w 0x27640ee82af115e 0x263418787f3011e 0x11cc4a488d50006 0x21da031c81901de)) (q (w 0x8842b880930086 0xaa4150827d0fe6 0x252446a857d0466 0x10e49f847310a6) (w 0x1fca01fc473007d 0x2064031893f027e 0x2764157829c8117 0x10c04588770446)))))) (q (q (q (q (q (w 0x11cc1198003131a 0x2574031893f1032 0x71c06c8265024e 0x2a2c35a4043811a) (w 0x13741138167148e 0x177c12b812480c7 0x8143428779010a 0x10240af871912e2)) (q (w 0x21606d830f17de 0x83c4f385331326 0x1744188887d16a6 0x8840e084750aea) (w 0x20943ff888b0462 0x17cc15382a90542 0x22e1fd85cd0006 0x217406d826f0c95))) (q (q (w 0x2c0ac81af0ffe 0x86c11082890216 0x17cc1c082310446 0x236300854f1546) (w 0x4c40dc81af1049 0x234126888a811f 0x2362e685f3011e 0x8b2047c24d1325)) (q (w 0x366300854f017a 0x23a077c00d104a 0x21f2046c003011a 0x3c06c408f849a) (w 0x11d430b87ff0ae6 0x1744047808d08da 0xfb42a780ef0462 0x180c3008aa308ca)))) (q (q (q (w 0x2172045cb490116 0x1dec3d8808d8432 0x14e417084a512de 0xfc44f38533092e) (w 0x21f45a9820f0bfe 0x8c42ba85d10622 0x209444582210382 0x17cc15382a90542)) (q (w 0x7cc3bc408f8b9a 0x23406cc26f0f62 0x18042f987ff130e 0x2d9a046c3fb011e) (w 0x2a8c04680fd817a 0x2d6a046c3fb011e 0x210407780bd01b2 0x23400988250ff6))) (q (q (w 0x2361fd808f1546 0x173404680fd1115 0x2361fd808f1546 0x185c3d8855b1725) (w 0x203c05e82810ffa 0x11d43ff87fb1022 0x2a8c2e6808d08da 0x21f2046c3fb011e)) (q (w 0x23455185d101fa 0x22e1fd808b011e 0x3243158b071121 0x10c0e3808b1122) (w 0x2e5c44b408b8c56 0x22e31080430116 0x1de4364897117cd 0x13d4046c5df0f0a))))) (q (q (q (q (w 0x2d9a047c5b304de 0x224a06cc2a71546 0x10e0458043172e 0x22e0d981b50591) (w 0x1ed2077c5c50085 0x2c741f840fd84d6 0x5ba093c5ff171e 0x1ff4432813f861e)) (q (w 0x201a0acc0fd10f6 0x291c03186b50576 0x21ba031c0fd044e 0x20443f58939007e) (w 0x4fc473403f9826 0x180209fc937101e 0x18c09f416f8b1e 0x2f1c07e803f02b2))) (q (q (w 0xedc324406387f6 0x15dc2fc80950f72 0x2274110827d061e 0x1441488a710be) (w 0x5bc14582a100c6 0x2f1c26b87dd0afa 0xc54361400587f6 0x120c2e0813d0c02)) (q (w 0x18c0ac813f0516 0xfec5e380fd007e 0x1cc425187b8807f 0x180429c811d0e92) (w 0x22742e0813d0596 0xfc45288a710be 0xfec5e38005055e 0x172c54b87dd0afa)))) (q (q (q (w 0x119c225876f0bc6 0x162198669024e 0x1201fc2850905 0x292c2b5400582ae) (w 0x4743a5869d0ca2 0x170426f813d00d2 0x18e2031c167044e 0xacc351821500c2)) (q (w 0x8bc06e859d0392 0xa140318a270322 0x59c237843b09be 0x4f412a82d3044e) (w 0x2fbc06d87fe80c3 0x172c269887d02ce 0x10c0e3843307a6 0x3bc44b84731112))) (q (q (w 0x71c0ab800510ba 0x291a002c0ef0086 0x1a61138063151e 0x2563bf874d14ad) (w 0x68401684530c01 0x10cc5d7402d8aa6 0x160218005027f 0x59c03185870581)) (q (w 0x98c2d4835c82b3 0xc3c0e6816f8d36 0x89c0ac84f7033b 0x22cc52e84d702ce) (w 0x10cc2e585e31826 0x144ac8043038e 0x192a0dcc0ef10f6 0x24c422188ef1562)))))))) (q (q (q (q (q (q (q (w 0x171c49e87f100c2 0x3f412a894508e6 0x6e4311836110ea 0x6e60028043038e) (w 0x49c204844b1371 0x146c1e0830f01b6 0x172c2f188f51166 0x10cc4668bc7103a)) (q (w 0x7262e3894307f6 0x25620e6c42f1359 0x6e402181c70392 0x726077800504a2) (w 0x484092839700fd 0x1bcc5a1816d02d6 0x11942338bef0d0a 0x1c6438a89710fe2))) (q (q (w 0x102409382b91262 0x205c45684d70a36 0x2ee42e585e31562 0x251446884730006) (w 0xfec0e68aa511de 0x72431185c7127a 0x3bc00282510372 0xeba002c043038e)) (q (w 0x119c571407f8866 0xa9c53b8bdc81df 0x1403f80428243 0x1512002c005009e) (w 0x246c48e87e7035a 0x1eac44388c110d6 0x10e49485cd0f5a 0x30540598bd70bf1)))) (q (q (q (w 0x2d4c3008465107a 0x10c49485471692 0x15f400285f30c5e 0x49e16d877a8087) (w 0x49e093828b0c05 0x20b20dcc41d11c9 0x71e113823f1352 0x7a429c820903a1)) (q (w 0x8a40b485ff0c72 0x291c3a780b5015e 0x1a7432885e7047a 0x1264226891f1182) (w 0x2d6435891b027a 0x1d2c11282e107e1 0x51c48d886b016a 0x20343e181c71146))) (q (q (w 0x104409e828b0fce 0x246c09385df083a 0x180c24c844d10d6 0x1a7452b40b5800a) (w 0xfac0af80670f0a 0x239410287c3083a 0xb2c2fc83c9075a 0xa8413e82210aee)) (q (w 0x43c0e34127907a 0x4f449288a30572 0x4740a3410f8902 0x180408ec13d0a72) (w 0x2034087877b12de 0x246c492849913ce 0x6120a3c88710d6 0xb4434e82070326))))) (q (q (q (q (w 0x153c08e80a10e96 0x2394300886b107a 0x43c0a385df083a 0x12644f3844d101a) (w 0x221c435891b124a 0x119c3f38c15024e 0x12644f380b508ca 0x221c492886b1236)) (q (w 0x177a021c043000a 0xc3c03380b5951a 0xf2447287c3083a 0x30542bb8597076e) (w 0xd7c5a9846508ce 0x47c13e8221123a 0x151c435883d0542 0xcc44385b70932))) (q (q (w 0xce24d857d124a 0xa8413e822105e5 0x140198042821f 0x10e0b3877e8067) (w 0x8cc2f980c918ed 0x232019c0050066 0x23606d84810572 0x10444d1846d0109)) (q (w 0x247429a88a30c2e 0x17442ba82310432 0x16cc00183fb0b9a 0x20f440682231236) (w 0xae40b840858366 0x268c5db84f31146 0x246c1f9880d0006 0x4760428929110e)))) (q (q (q (w 0x305408fc5230951 0x17fc1a688e50a9a 0x122408e8411083a 0x88c1fd81bb010a) (w 0x31c0ae81ee823b 0x6cc111811d0b4e 0x13c492883d0be2 0x49e136808c823b)) (q (w 0x276410283ad0bf1 0x6cc11181730142 0x47c47240a18aee 0x2844518127083a) (w 0x21404989290a6a 0x16cc0d981bb0aee 0x119460a82231236 0x20f4406888708ce))) (q (q (w 0x14d408888e4810b 0x24e48d84d709e6 0x16cc093812b1145 0x20f41c08929101a) (w 0x281c2cc40a18446 0x1d41e4811106b2 0x104420e88e50a46 0x21413e83810142)) (q (w 0x3054049891b107a 0x221c111846708ca 0xcc08e804f000a 0x3052042c005124a) (w 0x2d4c049c46508ce 0x88c572827c8143 0x145c05081119546 0x1441e80850a8e)))))) (q (q (q (q (q (w 0x18c2a240338066 0x246c492886b0932 0x173448e85f31202 0x21649485ff0a72) (w 0x194412080ad07ed 0x9b411383930f0a 0x149c20e814b1146 0x246c2d984ed11ca)) (q (w 0xa2c2e6899d124a 0x20f4301827d042e 0x28421889bc8143 0x17fc29f8391010a) (w 0x24a42f987bd1202 0x9bc0ac81e0810b 0x187c49485d11146 0x3240d740a1924a))) (q (q (w 0x18042aa81b303b2 0x17cc0508887054e 0x214233891b09da 0x249401989230c3e) (w 0x68c41740a1800a 0x160c2bf815f0682 0x149c187847f0efe 0x284435892311ca)) (q (w 0x1bd43bc89ff123a 0xcc27685df0f06 0x14492891b0b66 0x180429882d0823b) (w 0x1d421887c3013a 0x247c4608171055e 0x246c27687e7107a 0x187c49485d11146)))) (q (q (q (w 0x47440680051246 0x28443584670896 0x24c2e888a304da 0x248c30f8929010a) (w 0x1448e89250066 0x57c1ae897e823b 0x764168819f055e 0x18041fe8555043a)) (q (w 0x20343e1809d02ea 0x104420e88e500ea 0x230448e8497023a 0x13b43f3883d123e) (w 0x21ac233844b1236 0x1744451826d0142 0x187c49480850126 0x1449280331246))) (q (q (w 0x248c30f89290b9a 0x21600289250066 0x21ac042804f110d 0xef2042c0050142) (w 0x8bc056855f14d6 0x59c06e82750206 0x1e1432886c9044e 0x1e0c37a877913fe)) (q (w 0x151418785b70bbe 0x173448e891f1182 0xefa04ec6030516 0x27447282f91346) (w 0x239204ec4370006 0x104420e83bf05f2 0x12642a88c15013a 0x17cc04989010bfe))))) (q (q (q (q (w 0x98a04ec86b1252 0xe4c3c286c91902 0x2860b3826f044e 0x117c0508b97110d) (w 0x228c43585cd123a 0x13342d340a18ba2 0x107447282f9174e 0x2745eb80a10822)) (q (w 0x20f4059892308be 0x3dc1fb409d9252 0x3e41f940a1877e 0x12cc0f781a70b4e) (w 0x305410b80a1095a 0x17fc301855104fa 0x28604e883d0126 0x15e430b83b50409))) (q (q (w 0x29ca08ec27d059e 0x239418781c3167a 0xa54144810b0d62 0x98c0af811d05a2) (w 0x24741b8880d01b6 0x9b441e80b30b9a 0x1e143648779044e 0x24a42e888a30726)) (q (w 0x47e1538bac823b 0x107447280750bf5 0x47c443811d0822 0x2842e6891d09c2) (w 0x187c4948085013a 0x1441e89251246 0x2f9429e40338066 0x221c0d6891c810b)))) (q (q (q (w 0x4fc03f8a9710d6 0x1eb43d588c10866 0x17cc318839d1236 0x15f400280330bb6) (w 0x102a04ec0050fce 0x36c15c86130b4a 0x203432387a30902 0xcc418787550ea6)) (q (w 0x228c494891d0aba 0x23942e585c50b8e 0x27401989231236 0x1fc0ab409d800a) (w 0x20f45a980930222 0x1401985130a8e 0x1d4c5d940a1813a 0xc3c0b3855d09a2))) (q (q (w 0x171423188a31252 0x2394019886b0b96 0x28600280a11246 0xcc050851b14a1) (w 0x19a4491409d813a 0x228c44380fd02b2 0x23342e5807f10d6 0x2742e3891d1236)) (q (w 0x10bc1f480050066 0xca002c033013a 0x1600284d714a2 0x1ec2019c5d1113d) (w 0x174444f8043164e 0xc43385cd11fa 0x11d4097409d800a 0x22e41c088090516))))))) (q (q (q (q (q (q (w 0x88c0c48419106a 0x173447e80bd1106 0x1dfc0f680050006 0xe4c3bc89ff08fe) (w 0x2f444184f304da 0x173447e8419013a 0x1884484862b1206 0x242401980050006)) (q (w 0x27600280030c42 0x2022050c5c51209 0x10c0b387530e86 0x242443388fd061e) (w 0xc47d809d0142 0x172c44f4111800a 0x27448285c70222 0x1447088fb11f2))) (q (q (w 0x171448441118006 0x47e4818623023b 0x20240af80db17dd 0x2424239825b005a) (w 0x88c2e380a111fa 0x172c44f85210832 0x23e404e89050222 0x1400188e111f6)) (q (w 0x23e404e8905023e 0xc00288fb11c2 0x1de42368a8a805b 0x227c1f5861702ce) (w 0x9f42e888830aea 0x173455188fd054e 0x13fc48489030166 0xb441a86210c56)))) (q (q (q (w 0xc00288e10832 0x2414094802c813b 0x1447c8867013a 0x274482811f0006) (w 0xc00288f910ce 0x88c28b89d4813b 0x18ac48489031312 0x126c41a85f30c42)) (q (w 0x242431189028223 0x24142e28129024f 0xc00288f90222 0x1afa016c09d005a) (w 0x220a04ec69d02ce 0x1de44ff809d17ba 0x23fc13787b10f0a 0x219c47d84f510c6))) (q (q (w 0x1400185cd11fa 0x106c31089090066 0xce001800511f2 0x4ae00280030142) (w 0x1f8a097c5c711f9 0x219c47f80fd00c2 0x227c09780050006 0x188c5ee88830b96)) (q (w 0xcc482812b1212 0x1400188f911f6 0x145405888548067 0x242448189891756) (w 0x20d42f986210c56 0x55a030c49b11f2 0x144828aa3054e 0x14482811f0006))))) (q (q (q (q (w 0xb401980610006 0xce002800311f2 0x23e440484750985 0x174444f80bd1106) (w 0x1400188350066 0x136c1c987850ca2 0x220c44f88fd04da 0x240c05e85d10b9a)) (q (w 0x188431588631212 0xcc47c89050836 0x2334001800511f6 0x49a030c033005a) (w 0x24144d685c5010e 0xb4030851d0222 0xcc002800311f2 0xb627c8068800b))) (q (q (w 0x272019c41b0371 0xfc2030c13d15f2 0xb6420140878862 0x15ec63f40b185ae) (w 0xbe404340bd88ca 0x44659d8824810f 0x34e45f80d30b11 0x47e09988bd1061)) (q (w 0x3182093c4311745 0x15ec25a412b81aa 0x2f3c2c9876f0756 0x23d20a3c5470446) (w 0xd420a5c94309ce 0x70a026c35b009a 0x156c264861708da 0x29cc12e84d082af)))) (q (q (q (w 0x1064478415993fe 0x18c49b4169924a 0x1cc61b41739286 0x32e065870482eb) (w 0x8820c2ca1707c9 0x313a0c9c2d10512 0x3fc14141a382c2 0x6be2408b86835b)) (q (w 0x2c2a0dcc0051071 0xec42cb41c785ce 0x2ca40018ba48393 0x7465c68a26839b) (w 0x140eec61d12b5 0x78e002890683c3 0x78a0f4c61d11f1 0x9dc12641e38c52))) (q (q (w 0x8662e98838841f 0x1eea10ec0051109 0x88c0d4421f8a26 0x8a6310883c8353) (w 0x2c62115c5470659 0x2854418422d8262 0x8be09884d709ce 0x8f609885470975)) (q (w 0x5140b6871304c5 0x20ac351868b0c72 0x188442d41459092 0x946315884e847f) (w 0x94205ac4e70169 0x177a128c19f0446 0x8bc29b425789d2 0x145450a422f897e)))))) (q (q (q (q (q (w 0x2f1400d425b8262 0xa0e313883c84bb 0x3400b80ad04b9 0x1442b425d8026) (w 0xa56311884e8513 0x171442d86231079 0x1bfc61d8724853b 0x144c290851f0e36)) (q (w 0x3400b829d0e76 0x20c214ec2270026 0x54418788410886 0xf4411382630d36) (w 0x171439c415182ce 0x3400b861d0577 0x14aa160c8570026 0x65a166c3330a4a))) (q (q (w 0x426b84e709d2 0x1bfc07e8150832f 0x546009800d002e 0xb34392811b0035) (w 0x36c001885702a2 0x6e009800d002e 0x6c08dc5c90e79 0x4c00b800d0ff6)) (q (w 0x36c14e8a508037 0x54607e85c91072 0x1c6c42781cf0811 0x148406d8481061e) (w 0x172452888390a36 0x216c0a882cd0e4a 0x5c00d87330b8a 0x6e3fd8013001a)))) (q (q (q (w 0x29cc18781271061 0x59c0ab825d1042 0x1ce413182af10ae 0x23406d8171000a) (w 0x89c12a883901da 0x1e1432886c90ef2 0x34399822f0bbe 0x16dc1368013002e)) (q (w 0x3b61418856811b 0x216a046c5cf0119 0x1fec04681518452 0x5c006801b11ae) (w 0x173c39c408d8026 0x1fec0e7c2b902af 0x235c04681970e7a 0x4c00b800d0036))) (q (q (w 0x33c0668c628453 0x8a424182611042 0x13842ef87850d92 0x16dc1138233109e) (w 0x65c39e83dd04da 0x3400d88d7011a 0x120a066c013002e 0x95c3c286c9039e)) (q (w 0x4cc06688bd0dfe 0x1cf413685b70ff6 0x6c46b808d032e 0x3360098017001a) (w 0xe943af81eb0a85 0x5040a181450c7e 0x71c5fd834306fe 0x1c6c02d849705ce))))) (q (q (q (q (w 0x6a41118517033e 0x208406880d702d6 0x8a42418261144e 0x20ac09981310afa) (w 0x2343fd82271092 0x1dec4b787850d92 0x1e0c37a877913fe 0x33439284e70bbe)) (q (w 0x6c46b85b704da 0x2360098017001a 0x6c46b862b1079 0x213c0098017001a) (w 0x173c0a8401b811a 0x3400b80050e7a 0x216a046c0ed0026 0x106408d40cd8c32))) (q (q (w 0x50e009800d002e 0x51642d861d1079 0x1c6c28786b700d1 0x215c2e484431072) (w 0x213c2ae84e5028a 0xb3437f80fd14b2 0x216c41e81431062 0x89c009800d002e)) (q (w 0x6c04688530b8a 0x342e5873e8037 0x332034c0170026 0x20e400288570076) (w 0x5c009873f141a 0x6c03488d7001a 0x6e009800d002e 0x1a641282a70221)))) (q (q (q (w 0x1a407682c110a5 0xa5200dc83d0036 0x235a046c83114b2 0x3400b808d0c42) (w 0x173c39e408d8026 0x1ce43138857000a 0x340098017011a 0x4462e28852819b)) (q (w 0x5c0468739019a 0x942046c013001a 0x1da2066c1330262 0x16c06686ff00ce) (w 0x10942db826d016a 0x3400b85c511ae 0x23418683b90026 0x44200dc03b0036))) (q (q (w 0x6e00d806901da 0x1408d403b847e 0x3400b861d10ae 0x216c01d88530026) (w 0x1d6c00dc83d0036 0x46c31482888077 0x3400b862b10a6 0x5c01d408d8026)) (q (w 0x25f201dc013001a 0x8cc03440b584da 0x1ad428386ba80d3 0x23441e40cd844e) (w 0x112c4fd84a4811b 0x187c46b40ed8b52 0x310a088c2bb0b92 0x2341ba836906de))))))))) (q (q (q (q (q (q (q (q (w 0x3052088c11111ae 0x2ca400287370c52 0xdd41b4836f0222 0x16ec4ad4111811a) (w 0x144ad411b8006 0x51627e89548287 0x4420a8c0c707e9 0xfd2007cb43001e)) (q (w 0x27aa0cbcbb51452 0xf820e3c8b3044e 0x16fc4d8896f135e 0x2424027807e839f) (w 0x76409641eb912e 0x2572096c1b303a6 0x59c52941d383d6 0x59c20c819c83d7))) (q (q (w 0x22cc26b84f7044e 0x21ec2e58a510b42 0x6762e389430936 0x56c0ce85cb14b9) (w 0x676119892910f6 0x674063803507e9 0xc3c0b7419d8866 0x6744ae416f82ce)) (q (w 0x257c00285a0833b 0x257449489590c52 0x74c0ce895d027e 0x174c0a5419d9212) (w 0x200c1df80ee83a7 0x176c313826512be 0x24a42f082f9084e 0x51a077c909033a)))) (q (q (q (w 0x109449442298a2e 0x26ec35b877b0726 0x19e40e985d71166 0x23d40ce8135015a) (w 0x51c4af41d381de 0x51e2ed862704ca 0x124379846d1671 0x21ec03b84ff155a)) (q (w 0x1f3c1e18425028e 0xb840cb80fb11ea 0xd456983f30896 0x3bc0e9842907ea) (w 0x3be494819d1212 0x51e1d883b3081d 0xc401a842907e9 0x3bc5cf815a832f))) (q (q (w 0x56e48481971212 0x2b4c01a8c631665 0x19e40cbc429006a 0x74e48480ef02b6) (w 0x250c2eb8497038d 0x2b41708937026a 0x2424077815b032e 0x3bc2e9841703a6)) (q (w 0x175c4594197833a 0x6740e9826d038f 0x125c4f54197832e 0x8be2e9841683a7) (w 0x24a457183bf15a1 0xd5c1ad83190796 0x56c0cb852300ea 0x24a20adc909033a))))) (q (q (q (q (w 0x6742ed815b04ca 0x19e44dd81c682b7 0x1e1432880ad026a 0x8bc49b85b30bbe) (w 0x24a4212819d01de 0x65c0ad88f507ea 0x24242148909033a 0x9b4565889681df)) (q (w 0x24240cb80ef038e 0x1456840ef833a 0x67407789191252 0x56e1bd82f481df) (w 0x25720cbc13d03a5 0x107c21088f514b2 0x10442be899a833b 0x74c20c824683a7))) (q (q (w 0x54617d815083a7 0x8be291807513ed 0x11141e483cb15c5 0x24da11fc3f106a6) (w 0x8fc17082f9032e 0x19e41908227081e 0xe5407d8739015a 0x174c4a185d71166)) (q (w 0x1e8211fc90915a6 0x279c49b813d15aa 0x30441986b1112e 0x8fc02d806d0e72) (w 0x5442e9894308d2 0x22cc117887b04de 0x106c47a89190bae 0x3bc0e9895d084a)))) (q (q (q (w 0x6760ce84111212 0x125c11281671405 0xbac06641d389be 0x74e1138a4703a6) (w 0x8be1b3837108d5 0x221211fc0051129 0x2ab211fc23f0b92 0x8fa123c4951436)) (q (w 0x189c44a40998132 0x9762e7889684a3 0xa0e10d827d1545 0x874443862104b9) (w 0xd9c5a6421d84a2 0x9760638aba84a3 0xfca144c0c718ad 0x8ac427429595ee))) (q (q (w 0x1cea098c131011a 0x234427429d8222 0x21dc0a288f0811b 0xc48a41458956) (w 0x31c1b742bb920a 0x10c40ba42c18182 0xa74284835682eb 0xd6a166c2df05ba)) (q (w 0x71216bc2f70796 0x8c430382d98036 0x71627381c485b7 0x23211ec23d0119) (w 0x16d408d425b84b6 0xce01981688237 0x23208fc11f0119 0x9ac03141698352)))))) (q (q (q (q (q (w 0x1a6034816280c7 0x5ca0b1c22705e1 0x9ac0e9417384d6 0x73e17381ce8353) (w 0x34a0cbc4df032d 0x13ac0b740b18162 0xb6135802c81a7 0x272030c4df00c1)) (q (w 0x139c4a0409d89be 0x136c407416f91e6 0x136c49a41d39022 0x13d443c42eb9282) (w 0x71441842f1926a 0xf42738116838b 0x23cc27f8878822f 0xbd62eb873e85e7))) (q (q (w 0xbde48d82251239 0x1d8a0c7cafd031d 0x177a186c0e501d2 0x27aa188c5b50846) (w 0x6440668023003e 0x89c0b3846f143e 0x45a00fc13d092e 0xeac5a9846708ca)) (q (w 0x135c2a38bcf0b26 0x21442882230a76 0xd040ad833e8047 0x56e3a98162822f) (w 0xc4e4938bfd12b5 0xbaa18acbd3124d 0xedc05385990ada 0x22541f0849505c2)))) (q (q (q (w 0x2e44d887290446 0x29f4388897117a6 0x1fd423a845716d6 0x1744458881b158a) (w 0x46c493841307a2 0xc4c4ad800109ae 0x21e42748a82814f 0x256c0008313014e)) (q (w 0x29a08dc5c7014f 0xbbc06643138b8a 0x46e08d894085df 0x22aa18dc4570fe9) (w 0x188c4af432b80e6 0x23cc52c85c512ae 0x249c49a831b093a 0xc6e05388790236))) (q (q (w 0xce2196c2551589 0x23cc0fc881b0572 0xcb4053887907a2 0x110c49384130236) (w 0x22c208dc31b014e 0x46e053811b0b96 0x104c15e85cb014d 0xc4c4af84730b86)) (q (w 0x137449a42bd924e 0x250452d88f306e6 0x29c11f83dd0b8e 0x46c15e802109ae) (w 0x13c48340a7929a 0x15c44ab411b814e 0x9bc325862b1282 0x23cc10288b1158a))))) (q (q (q (q (w 0x12c036804704d2 0x11e40d84750836 0x11c39b86b100ed 0x32c53f82cf0596) (w 0x29c483878b049a 0x11e07d892710f2 0x60426a80510409 0x59c619404b8a02)) (q (w 0xd0437686211516 0x12a028c41b061e 0x250431589570406 0x29fc16782cb00a2) (w 0xfec39b824d16ea 0x19c5ed80f905e6 0x10c447988790f9a 0x11d40538907008e))) (q (q (w 0x12ea025c9271036 0xc040aa80370106 0x6540588208806f 0x1de4158869d12e2) (w 0x9bc3d8808f0f0a 0x4d42ea88b1158a 0x74033881b129a 0x106c01b8935049e)) (q (w 0x21e43e680f905e6 0x46c023843111e6 0x206c23a80a7120e 0x166c4ab4037924e) (w 0xfdc25884b30c56 0xdc41b58447079a 0x2dd4143810d059e 0x12c05589d7049e)))) (q (q (q (w 0x11d40288941006e 0x1f345ed881b00ce 0xbcc479892710f2 0x29c48380470862) (w 0x1fc4ad40378236 0x29c4838037008f 0x2e9c4c240378236 0x3cc05389070236)) (q (w 0x112c123404b806e 0x2f6c553899505c2 0x106c02588f305e6 0x1f3440d8475008e) (w 0x29c48380f3124e 0x11e01b811b10f2 0x16dc50f85e91375 0xc45d3404b84da))) (q (q (w 0xcac1ab83230e6e 0xbe42a584310d62 0x13a44a080a7120e 0x135c17882f310f2) (w 0x249c2e78bfc8063 0x1cda018c031122e 0xcaa028c0e901ca 0x32407d81271066)) (q (w 0x1dc22280488107 0xb54565802f164a 0x32407d8037122e 0xd5407d402f8106) (w 0x20c01780c917fe 0x14401a824e805f 0x32402389171596 0x324023402f805e))))))) (q (q (q (q (q (q (w 0xbe0178429122e 0xde05385cf122d 0x1460178047920e 0x1de493862112be) (w 0x256a041c1cf167d 0x29c48b80770b92 0x492017c02f120e 0x8744494077812e)) (q (w 0x882047c8870132 0x88c1538283037e 0x4d40e7872a812f 0x13ac129890d092a) (w 0x3dc21681290786 0x1fc471890f0822 0x245452c85c70242 0x21a4301844b0c42))) (q (q (w 0xa044858bc71232 0x20e404b87c105a2 0x188448a4099854e 0xa0448c809907be) (w 0xa9c04b890b05a2 0x189c48540999072 0x1b2434e818e8163 0x43c30040cb82c2)) (q (w 0xa2c05c82748237 0x49e30181258fca 0xe4a0aac277011d 0x15ec47b416183a2) (w 0x2e463f844517ae 0x1f9409a86170b2e 0x9f450f82750aea 0xa0c5a98aa30516)))) (q (q (q (w 0x27fc030890d0a8e 0x1dec3bc865112de 0x23c2db83930f0a 0x13a441c826f0132) (w 0x23a0c0c5cd121e 0x10441f940998132 0x1dec13a85df015a 0x9b43a5896f0ca2)) (q (w 0xfdc07b83f0831f 0x22840c78b0b05c2 0x243c14585d109b6 0x17fc2e686030a72) (w 0x2d4c4f3890d011e 0x242c3108919133a 0x2674093808e831f 0x6564ec8868824f))) (q (q (w 0xe4c3c28651024d 0x25a447b899d011e 0x136c2e6890e824f 0x63c2e888a1024e) (w 0x188448c8b53121a 0x2e45c241279216 0x57c45e87e511c6 0x26c413682af02c2)) (q (w 0x27620c7c3930ef6 0x184434818f024a 0x1de4328896f13fe 0x9b41c987850ef6) (w 0x25a42258b0d011e 0x243c26d88f70b6a 0x188448c81270b9a 0x6040ca40619216))))) (q (q (q (q (w 0x1842a785fd0462 0x242c3108919024e 0x9ea030c9691072 0x60413e88690aea) (w 0x151c14180b31546 0x20e44b48061121a 0x18648586211232 0x2f5c08d85fd13b1)) (q (w 0x18423384651652 0x242c3108919024e 0x18c04c40b39072 0x151c48680b310d2) (w 0x243c5eb811b0a72 0x242c31089190b9a 0x119c2328b291072 0x2da030c12700c2))) (q (q (w 0x246441c80610596 0x2282030c90b0c42 0x188448c80610ba2 0x18ac48540619216) (w 0x245a030c0611226 0x23a058c0610162 0x189c48340b3854e 0x296447a40b7800a)) (q (w 0x1874053412592b2 0x187409241278006 0x27bc00180a70b8a 0x6064c585db1322) (w 0x63e479861d11c9 0xabc51382850fc1 0x81c00f828b05a2 0x59c21d85c101fa)))) (q (q (q (w 0x4840c7419590ca 0x2a5c4748195011e 0x144c473852109ae 0x172c44e899b0bc6) (w 0x289a090c18111de 0xb4415787f1050a 0x7c21d828b040e 0x3f449e85c102ce)) (q (w 0x135c286893110ea 0x29642f18443119a 0x48452c88ad0302 0x2b320c7c5c5024a) (w 0x248a0cac2a714ee 0x6544ab81bf8c3a 0x29640c0818f011e 0x172c2e281250242))) (q (q (w 0x245c05389068243 0x15ac1778196824b 0x11541f24181844e 0x73e0fe8186831f) (w 0x7462cd82c30b25 0x15940b5847103e9 0x25520b5c2b7138e 0x9920fac12117a6)) (q (w 0x7d400289130b9e 0xd420fac9230242 0x39463141fd863a 0x1d41054203817e) (w 0x18842e888f4840b 0xa0c2cd420791ca 0x1e3a104c5010a8e 0x1d40d3814d01e6)))))) (q (q (q (q (q (w 0x3ce1118523023e 0x87622a845b0fc5 0x23e4064817516e5 0x2e9a0bac44d0002) (w 0x447c89a30192 0x5d60ba85d506be 0x81447c85350001 0x20f40ba804f0baa)) (q (w 0x5d42eb890a82eb 0x44c288f882eb 0x242c3b18bf1089a 0x3ac07380e301e6) (w 0x81c0fa862102ea 0x189c02840e3811e 0x23c071827915a2 0x14403480d880a3))) (q (q (w 0x182028c1f5011e 0x144854061800a 0x36610d82d080d3 0x24a2071c5d700c1) (w 0x18a44af40f38c52 0xc9426a41758c46 0x104c0c742078ade 0xc05385bb07a2)) (q (w 0x8fe31481f4831f 0x91e113813d13d5 0x23a0e5c1cb1669 0x54007424d849a) (w 0x3e23284670032 0x660018a75014d 0x12da0fdc2fb03f5 0x171c2898855025a)))) (q (q (q (w 0x9a62e48868825b 0x9de43585c516c9 0x9dc43c800504d1 0x9de4f4861284d3) (w 0x21a203fc07f011d 0x21dc5ae80050b9e 0x1884435887b04d2 0xa0618c8ae884f7)) (q (w 0x2f32134c26910ed 0x9ec43542a78b7a 0x524047426984d2 0x92e125808e8293) (w 0x23a127c24f011d 0xa94047427b853e 0x326064808e853f 0x23a129c253011d))) (q (q (w 0x31404740bf817e 0x5360a6808e818b 0x5720a7c14f011d 0x924047415d8466) (w 0xa964ca808e8493 0x23a15bcaa7011d 0x8cc15642bd9596 0xb0e549808e855b)) (q (w 0x23a177c84b011d 0x267404742f196ce 0xc4e5e8808e85e7 0x23a16ac2d5011d) (w 0x13c0474319973a 0xc6e1198b16809f 0x23a105c20b011d 0xdb4047432586e6))))) (q (q (q (q (w 0x836119820c8657 0x23a13fc27f011d 0x83c047432d930a 0x87e119821e841f) (w 0x27a116c22d011d 0x8cc1c3409f8466 0xbe017808e8663 0x23a04bc097011d)) (q (w 0x81404742038406 0x23e0ca808e840b 0x2412096c2330259 0x89c5cd412f825e) (w 0xac415a86a6832b 0x1c31f866b01c2 0x3861598438800f 0x15242cd83890979))) (q (q (w 0x4bc001890e8467 0x436223810c825f 0x17e0d1805f0c7d 0xace222838b0f19) (w 0x27fc12f85ab15b9 0xcd63c287790d92 0x98a050c0a11211 0x249a19cc22704da)) (q (w 0xc053402b8056 0xcd60b38334814f 0x27fc15781b10205 0x25720d8c779066a) (w 0xd0e2e8833583c2 0x170c35b89b10309 0x59406b8262830b 0xd363a381aa82cb)))) (q (q (q (w 0x242a1aac4570fc9 0xd7648a85a10c46 0xd5409a84dd0105 0x10b407c81a7121a) (w 0x148409483c30822 0x4845d7813f0446 0x245c1ae88cd1226 0x17143e08bc70c3a)) (q (w 0x24542e3890f0b42 0x151c09640839216 0x2642418285121a 0x20c43485c7121e) (w 0x188c48987e5122a 0x20e15c86071216 0x245404185cb1141 0x20e48a89170b42))) (q (q (w 0x20a04cc5c51229 0x242c04c89190c3a 0x9c0b140839016 0x9e113856b044a) (w 0x58204cc0b10105 0x3e613681ed03e2 0x8ba094c0051229 0xa5c458412d800a)) (q (w 0xe2c235413f8fb6 0x7b63138c0282c7 0x1404141f1862a 0x8be6018926844b) (w 0x58a18ac5051791 0x103c1a9800f088a 0x10c407483210502 0x140f8416380da)))))))) (q (q (q (q (q (w 0x1ac414e81630162 0xbe4043843102a2 0xe9c007823a83e3 0x21c1c582f90692) (w 0x24940078bd88477 0x1464096800f92aa 0x20c036823b06ae 0x1ac414e816303e2)) (q (w 0xbe4043843102a2 0x146418e800e825b 0x7c4096835b06a6 0xbe4358829d00da) (w 0x3e043843102a2 0xd6c1a8806d05bd 0xd5c03a821e825b 0x1ac412d82df11ae))) (q (q (w 0x10c40a882f9056e 0x3a0f8c00f0a2a 0x844153421f94b2 0x2b04113816701b6) (w 0x18744ae8b15115e 0x1fcc14b89251032 0x20c49f80ad10ee 0x15c10f88bd12b6)) (q (w 0xd5c232832100aa 0x7c40368015062a 0x21c1c58ba7056e 0x54428a812d0792) (w 0x96c17c86b10862 0x15c45e41f1801e 0x1b4007851506ae 0x22c2108c2f90862)))) (q (q (q (w 0x257c12b81b1162a 0x189c20d89410062 0x16dc05882690c42 0xce2018c4990612) (w 0x9d406d86b512ea 0x2c54451880d02ce 0x1f9c14b86191252 0x242c4358927123a)) (q (w 0x15402b82110062 0xd5c22284650642 0x2b40368015062a 0xf24043838b174e) (w 0x1ac40a88515025a 0xadc0f8800f04b6 0x832018c2f90862 0xdd41ab846b00ea))) (q (q (w 0x4b41c5803105be 0x21c0a8800f0a2a 0x96c3588431056e 0xf240fe400f85f2) (w 0xf2c0264031802a 0x30c49340318062 0xb6c4ec404d980e 0x21e314814280ab)) (q (w 0x4b618b800f10a1 0x10651380410169 0x26ea0a1c6510329 0x24520f8c3931356) (w 0x1a9a0fec8f116c2 0x17e12a82d300be 0xb9c16180ed1531 0x1c22076c96f1362))))) (q (q (q (q (w 0x2e1417384dd069a 0x33450f42118b7e 0x3c19640cd8b82 0xd4127421f809e) (w 0xaf421480c91666 0xc4a10fc099043e 0x93416e827b021a 0x32415e82d5045a)) (q (w 0x934059846a8477 0x3a407d8049088a 0xaf41c784290192 0xc0410f404985aa) (w 0x26415e80490476 0x172430c89248093 0x8ee2e48924843f 0xbc12dc0b30499))) (q (q (w 0x24a2140c0c5043e 0xa0614082a78b9e 0x26215bc1a704d1 0x173c02642818502) (w 0x1d8c05f825b057b 0x26411d82810132 0x182c12c80768477 0x133c19f833d0622)) (q (w 0x1bbc3a7877b0996 0x3b424b82e70cfe 0x16d41848aa31236 0xbca03bc4e70846) (w 0x96620782510802 0x228c19480771239 0xb4415782590bae 0x181c47c8013012e)))) (q (w 0x24944728c090166 0x1dc190825880ef 0x3a4303821f005e 0xa9c3e1880d0b92) (w 0x1de02480990476 0x19c0b38ad90621 0x4bc26904de 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,2072663),(3,17614015394803177156301048845757890564),(7,15369674953),(10,119860593524871),(12,102762974703728482190598164),(13,1335399),(15,21103847450122224813843838500354826281),(16,6235476935654773530676),(17,9335088446322739454057),(19,59490174111854413818046196602341072937),(21,1085470872611618912),(22,76468358574802130384101417),(23,16912449588),(24,72846340902935088521052295),(25,136352864346199),(27,140204644991061),(29,1884323),(30,1035947774888738918),(31,31133566376633007601950749),(32,93696215411453565665189895),(33,108202661339699891323461673),(34,544992185599828041),(35,140204645711996),(36,14294892596),(37,51177732271744540592822693277680771078),(38,17047715961),(39,14295572532),(40,824225259779063860),(42,1148550408748499113),(47,27038962371686821130885031877121731659566615248900),(48,16980295801),(49,3984960646211910934569),(52,16980295776),(59,118753698955316),(63,136903493222452),(64,1040442027324833961),(65,14362280022),(66,1080990367828877417),(67,1116958685869645911),(69,139650796011693),(70,1966243),(71,1139547611030290484),(72,1116958684795887703),(73,1139532216055480416),(74,2089338279360887753965761592606728),(75,3407744426338859415355310706294801),(76,1753174),(78,71951726661730808367842515239909629993),(79,851272699623800885),(80,116556689244244),(81,69825431593047),(83,8322211925),(84,12483518613),(88,14362288214),(89,16980090932),(90,11437526295343385714710),(91,954829647966298196),(94,76473007694823683738017956),(95,10000425012),(97,139646366326880),(98,10000310324),(100,14295408692),(101,1072087508158732360147104243748),(102,2089338271200011277764908911198212),(105,2089306092919866334079714331009046),(108,132503903371439),(110,93694961005834405560000519),(111,9297839136966555172918),(112,421971238626495625348940635779010127872006),(113,16980041849),(118,69291141195418981205177688557993140276),(119,139649050722388),(121,139646433468529),(124,36574101688949639504896047),(126,92362802389045),(129,108202919607636518030991401),(130,31133566511758590756855830),(131,138546586066974),(134,14832582811),(135,76473450484232698465853602),(136,80273342496881),(137,72845750530553640209686664),(139,54504919585414888494128210767748595716),(141,9335137998563561824418),(142,136903425769556),(143,11342733384),(144,16711024712),(146,138552828133500),(147,69825498636373),(148,139104865665144),(149,14647106643980540108804),(150,1035945023558852713),(151,9335088446873300566118),(152,139103724937379),(156,9372085532653945602148),(159,1135007165749575733),(161,1072091136006124881606991061021),(162,1117024662406365289),(163,1076479072627450006),(164,95119098552372),(165,9371981927318366920809),(166,92919806599220),(167,125905424130100),(168,118761551634565),(169,9335169526508389597284),(170,103915527094324),(171,968354193227153534),(172,8376907544552654404374835960995895),(173,1052338497703708889209842769924),(174,1026915284114505781),(176,299612924825278217823925477414),(177,72543703606149361467687047),(178,93693817303195486557298695),(180,15570641059),(181,70622499146272974635121726990330511407),(183,9298194951023394496617),(184,299612924825390811113144623135),(185,628943061603883831368224251945),(186,139654889087073),(189,136354945024120),(191,631422266597870847969235288240),(192,255046176605932330365764313108),(193,1035927981531660455),(194,1032469801304868081667202785300),(195,1035927981531652230),(197,631425591254555265834251837612),(199,1531277205459083284),(201,1085471976418721946),(202,762606126184779812882210005021),(203,255046175978743030759926603796),(204,1080990369707925609),(205,389300641935207681905832873525591345864708),(206,1144046804959764569),(209,2150098843603716459575852614696964),(212,255046176163273525740431646761),(213,107598678058758090038738980),(214,1032478867289171909012273487901),(215,103367843441905418388299807),(216,7647099837095935669056811355791401),(219,109957136179285),(220,16980295843),(222,1139543212245459140),(223,131949919182960),(224,102266259734690),(225,2454429081983027260147209089753119),(226,900809544128471145),(227,139652406165558),(228,8892393607403165769904),(229,266401423530833523479219857332663364526229285178392622),(230,9335034403677772824780),(231,1035932929870848134),(232,628946386445513125418316988590),(233,1035953266741813278),(238,1135043454063018081),(240,1116962534630105175),(241,954825249919787092),(242,314463369556634417250026536991),(243,8456552544),(244,116556756394068),(245,93695551301644764466978838),(246,16107151481),(247,792729753027379335),(248,36573843362456871457030164),(249,8376890210369236453171560085528607),(250,16107044936),(251,1085497268139057319),(252,2089306092920198452038083394478102),(253,4706088545755149238312969694134405),(254,6937198167393267421107041015103510),(256,50478740939424735659728916),(257,968384432145850420),(258,1031434826929160244),(259,8892375605649576943782),(260,9335137995816192049314),(261,8449514102203681407028),(262,76473118411307574614851637),(263,95668384464948),(264,255046177048816334215395442708),(266,33853833920188962826453008),(268,15503482966),(270,116556621946973),(272,132503634845858),(274,16980295800),(276,76473450452711899523514537),(277,1139543212379906212),(278,14295523380),(279,138554572218464),(280,140200551743650),(281,8892375604549393973412),(282,76171219038349435975631020),(284,93091014604860055328366597),(285,73673722216500),(286,139103590449315),(287,131949784735816),(291,2109620692288900960890302295777300),(292,103914923008052),(293,12617809972),(294,12617678900),(295,11007066164),(296,17047478477),(297,103365100077108),(299,113643491678315167663718441),(300,628950012485025635267987554356),(301,16979755060),(302,118761551110277),(306,139654621692001),(308,1376296),(314,11363739317949035880468),(315,519972560624336073418192845337930704044076),(316,12281954400),(317,12685107252),(318,139100905914530),(319,1139506374109200436),(321,1139543212245262498),(322,93997782959210404992327709),(324,990910679572619397),(328,386578382959305066761281567924922548912145),(330,990909025942962262),(332,16118796223202415022636319000456585233),(333,631425591254555267487008948396),(334,131951194325124),(335,12684992564),(337,100613703540832),(338,120960776314932),(339,14429438048),(341,100064081944630),(342,138551150108725),(345,9150589484786903531640),(347,1044931881580167208),(349,1139547059529613432),(350,16913195129),(351,15975150614599996571668),(352,959380530956247174),(358,571993587560425658023180025988),(361,1491011),(363,72846340893926240267346056),(364,1335422),(365,17114325164),(366,887298196832829572),(367,896305396087570564),(369,103366736641765695759507487),(373,9298194966416557285481),(374,2109625644956379683443027552411689),(375,125905423990836),(376,1139536062668144692),(377,16980344884),(378,968354193227153462),(379,107602884474849399105036329),(385,954878033323925636),(386,1026932878649892996),(387,1026937276964839556),(389,1116985626119446648),(390,118207634505824),(396,125905423982644),(397,116558232870965),(402,9187509989583680249908),(405,1139543212245196852),(407,1035941177416278150),(408,70126110014145709307101237),(410,1144050652847808599),(412,11437526291494960676886),(417,1116993320955682903),(431,1035920281392980064),(436,923326993851793540),(439,932334193106534532),(442,986377388634980484),(443,314467903544966805623409025044),(444,119860593524899),(457,13872496536165005320245),(458,118211795378312),(460,1116958684795871317),(461,136900539842632),(479,1139531116745236676),(482,37480832969660160073408558),(483,8892402629996657107120),(493,136897587060790),(497,12544200349672429617172),(499,126035018141778574823579701),(501,13872496527367905648681),(523,9371981942711529709673),(542,16711139424),(543,138554572267616),(550,1026913082138239072),(551,933434598162037657476048125972),(552,1906764406487333341657515841339414),(558,136355548995704),(567,89767428043307229095829545),(574,140204376522806),(577,11437445230550093045801),(583,337580048373134221583899720246128305168415),(588,92367097372725),(591,1143983580289343509),(592,1022588948940079709260549382217),(604,584377824689800799288105926788),(663,15503179872),(666,1035953266741813344),(669,1035953272043544681),(674,17113546806),(683,9335169515514951745656),(684,1135037413527748780),(688,14905446626656480772125),(692,13503584177088541343790),(693,93091014604860055328464916),(704,14967029965),(723,117107988676704),(732,9408924972659309617328),(759,93091014622876103441031209),(760,139102986289314),(793,1751936540138848260),(794,3481897),(796,1787965337157812228),(799,1823994134176776196),(803,3514711),(806,3514653),(807,1751958533056086060),(808,3547445),(815,3547409),(826,3416349),(829,3547421),(830,3383583),(832,13208364209916567396390),(833,3514655),(834,3547423),(842,792726454156722215),(846,3547433),(849,1783483730447679532),(851,1819512527466643500),(852,36572293687334791633207316),(854,125359158239381),(857,13208413748962578186278),(859,3416373),(860,2352987313126665153439487945244684),(868,3547447),(869,13208413752811003355174),(890,3514697),(893,14610298737421724516418),(909,1026900988382969956),(914,900800198816596040),(920,3514721),(921,954843394345042004),(923,1134987379439861884),(926,963850593599782998),(927,819735405523927094),(930,3449189),(936,21103725755664602793293956060455157782),(937,3481959),(941,1035908187637710950),(945,80273342496864),(951,9335137989218249908424),(952,15237560107816880586802),(966,1117012568181407864),(967,574469467639091002962252726404),(970,314471832406338143370275766292),(973,3383679),(984,13872496534515737878569),(1006,67),(1026,80273342496798),(1064,1035937876733272169),(1073,125358553636981),(1114,1085497268139319472),(1118,132504641413286),(1123,9371972920119111884869),(1126,16711753897),(1127,9371972920119112179817),(1129,1080989268317249641),(1131,1116972980930379896),(1200,954873080286290009),(1204,117661972242521),(1207,3416421),(1208,3383639),(1210,3383607),(1211,231981141728482844655400983932343267865469223761395716),(1212,138553766912117),(1216,287233222348656069942127542292),(1234,119303454769224),(1240,3416405),(1242,15200554017583746711632),(1243,1139543212447015108),(1252,12617900199),(1254,1116974629257904180),(1257,262470492037476332793191841836),(1260,132503903371433),(1261,7933005284632488460420),(1275,1085495064887853192),(1279,3383655),(1286,14429905059),(1295,93091568025198314727579684),(1299,11437260579666835972134),(1301,732891939054749636707565772838),(1302,102762273731957281459183645),(1316,389300641935232441916208542080267184160785),(1317,89464347826474012186419205),(1320,16712007893),(1324,16712081609),(1334,2576083923407838528698169916964895),(1335,1085498367650930864),(1336,7748766872050519959116362566647870),(1345,140204644991078),(1346,139653278539876),(1348,1144050653183541345),(1361,139104396026044),(1364,99139185693987379016704008),(1365,122610379309262),(1372,102763306749625409194074141),(1374,103366958029716727928602697),(1376,1116992766971650089),(1378,1135007169977704471),(1385,1144032512986611838),(1390,108202698242201285109932073),(1403,119311306784854),(1413,107598678076773038438522948),(1417,1148550411634589886),(1418,140200014823574),(1421,108312969494662),(1426,1135026967362052244),(1427,3088743),(1433,8412688192242478907524),(1435,2941239),(1438,140200484135007),(1443,574473094970082794893887996036),(1449,139104396026076),(1462,2089338279360887753966861708214294),(1464,1117024657372807265),(1473,2352992274559520290622906466279446),(1474,102762421346446116274118676),(1479,120960776315013),(1482,1148550411030347951),(1495,136905372663977),(1501,999917878962151559),(1502,139652943814862),(1503,232751467802138580158089740310),(1505,1044931881915957383),(1507,139652338819167),(1513,138554572218465),(1515,140201759989950),(1517,1135017065582436433),(1537,131949784932448),(1540,131949919150176),(1541,138546988916832),(1545,16711139430),(1546,119860593524832),(1547,113945538413550667857018916),(1549,139102985756733),(1556,67103352950438944727810182),(1558,140204644991030),(1563,972894627567829125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1dc07b82cb0499 0x9fc312802e843f 0xb4411182171246 0x25bc3bd87b104d2) (w 0x139c2da82e70356 0x25a137c253026a 0x4d4137891b029e 0xa9a04bc4e704a6)) (q (w 0x25c059802f0c32 0x228c3e18013123a 0x174c2e489250bae 0x10444d280f7043e) (w 0x8ec02488f900ee 0x1de31380498132 0x96a04bc2190599 0x2a8c178421f817e))) (q (q (w 0x1242ed82650166 0x2642e78077005e 0x5344ed8b468477 0x148c08f89f70416) (w 0xccc101842b00ea 0x80e313802e823f 0x96a105c5cf0131 0xcf4184825901ee)) (q (w 0x1f3c07683c30dde 0x23d44678ad3118e 0x25843108a851212 0xcac43180b3023e) (w 0x92c0a6802f009e 0x26403b802f0166 0x99411d820b0092 0x1de02485db0416)))) (q (q (q (w 0x53c28b830b034d 0x5dc10740f78632 0x137405681a5127e 0x26c40768b8509ae) (w 0x11dc1e184950e56 0x112c40c85bf0f96 0xbcc499841f0616 0x3dc47880b3043e)) (q (w 0x1874111811f005e 0x2414429895d04ca 0x12404c804f0b92 0x2cdc56e40ed80ee) (w 0x3b424d82f0823f 0x12430e802f0166 0x2cc0a9807712ba 0x124132861d005e))) (q (q (w 0x235a024c07712ba 0x12203bc0e501d2 0x2642e780990b92 0x39610b81ee8093) (w 0x4226814900a9 0x124101892311f2 0x3b6043892480ab 0xba0a4c62711f1)) (q (w 0x14024414d83da 0x69e0df895882ef 0x24920dfc61b01e5 0x49c49b41ed9512) (w 0x52448241ef9236 0x80e002802e8293 0x82e41e862710a5 0xbbc26b818b11a5))))) (q (q (q (q (w 0xa7c05980490002 0x3dc0c5420f849a 0x3b4010895509ae 0x82c0aa820f1292) (w 0x2cc017829f059e 0x5fa0c5c049049a 0x514110857514de 0xf0c4da414589ae)) (q (w 0x123a0bfc7cb12e2 0x874024881908ea 0xbc49288f1115e 0x1240db824d0166) (w 0x5140aa420b87ba 0x82c00082db038a 0x9ec14f80490316 0x23920a2c607049a))) (q (q (w 0x17140a2418b847e 0x3b40cc8000828b 0xa7c02482050102 0x7d404685c504f6) (w 0x13ec07640818666 0x4076408d8092 0x204134808d01db 0x1242e2833303ea)) (q (w 0x166428a85588103 0x1ca424a83b70b2e 0x160440c82e312e2 0x8842ba8b9508da) (w 0x104c10e81550462 0xfec4928853115e 0xbc13d829f0092 0x2042e283dd0166)))) (q (q (q (w 0x1734313835e811b 0x5542ba8235040a 0xa7c26b80b3005e 0x23400082d90442) (w 0x9ec02481450102 0x522040c607049a 0x16645eb83cd001e 0x8c42ba823514de)) (q (w 0x2cc017829f02aa 0x8842e28081049a 0x181c126827b05b2 0xd3c1528148811b) (w 0x16045eb8aab079a 0x1564257824e828b 0x17142c081450b2e 0x5541188575172a))) (q (q (w 0xbc14f804907f6 0x234040824d0166 0x5161168834811b 0x93413d82210119) (w 0x240a046c081028a 0x2cc01788f90c52 0x234059814c828b 0x13c03f845d049a)) (q (w 0x234059802f028a 0xba040c24d0102 0x24a2046c0b30c52 0x2cc0468145887e) (w 0x23612680810afa 0x2cc01786270185 0x2392061c24d0102 0x7b20a4c8f9001e)))))) (q (q (q (q (q (w 0x934059802f0186 0x13c03f40c38102 0x1f3c14c881c809f 0x87430e88b31212) (w 0x1fe1fd8bc70832 0x7e40f7832504d1 0x105415c80db020a 0x203448e846107a2)) (q (w 0x24a445187e711f2 0x48452c804f00fe 0x2340d380c30b8e 0x2cc01780490102) (w 0x2524010404f849a 0x172c02740218002 0x2042e881ec8103 0x13c12680b3005e))) (q (q (w 0x2cc151802e8103 0xbc313804f049a 0x13e040824d0166 0x10d404781bf005d) (w 0x122040c57d0b8a 0x23604084e501da 0x20404686251399 0x9a40248203009e)) (q (w 0x1744544802e8103 0xfec02889250576 0x48402780c90092 0x25c4171881880a3) (w 0x22bc209818f0e06 0x48402780ad124a 0x146024833300a2 0x12402884e90001)))) (q (q (q (w 0x23e2046c08104d2 0x234047c9cd016e 0x32402480810242 0x122040c333009e) (w 0x13c09080c9011e 0x186420b408d8666 0xc028802100aa 0x27dc124808d014e)) (q (w 0x12409081f50a46 0xccc25f804f0192 0x6c040820500ea 0x156270800080a3) (w 0x8602488cd0041 0x8426c88cd1265 0x204102804900aa 0x23e200dc0510036))) (q (q (w 0x324028801b03c6 0x23a00dc049009e 0x86024804f0192 0x5dc028c61d005d) (w 0x47402780c911f2 0x8602780c90042 0x17140c5807f0289 0x13c064857d0b96)) (q (w 0x8400180a70036 0x8743ca40558092 0x2af203fc0a70b76 0x1c0c4b880818146) (w 0x2b403f87e70032 0x16ec1e8804f0192 0x6c01081b7014e 0x12402a8121061e))))) (q (q (q (q (w 0xfec2e28bc680ff 0x1c0c4b88abd0092 0x2b403f843d031e 0x840db83d1009e) (w 0x15409080490036 0x1ac0a789f680ab 0x135c042853b10a2 0x12447887250002)) (q (w 0x12fc02780bf018a 0x1fe02a80210036 0x2dc4499822301ed 0x13ac27384dd04d2) (w 0x84053807f00aa 0x440c40858092 0x25c455e8475010a 0x13c056818f0e06))) (q (q (w 0x6c01081b707a2 0x6e03f80550092 0x1fc00d80451249 0x6e024802100aa) (w 0x29c00d86271239 0x173402640458092 0x114024800300ab 0x11603582688007)) (q (w 0x5ea035c6270ec5 0xc49f804903c2 0x8400189250036 0x32409780508007) (w 0x12402785db07f6 0xc2e3801b123a 0xe00d80031826 0x89c13480fd01a5)))) (q (q (q (w 0x171430e87f68037 0x186c49440218fce 0xf4404040498b8a 0x25c4494891d082a) (w 0x12409080190e06 0x2e42e285c30b8e 0x661ed80210006 0x207406d849f1301)) (q (w 0x49c4a180030b86 0x115431481210b8e 0x10f4010c0190b8a 0x13142608a708093) (w 0x191c1f387530f4a 0xae453687110e2a 0x89c1e881af0902 0x171c48e880d061e))) (q (q (w 0x179401080030032 0x13e010839b0092 0x1240f280211019 0x64113804f01fa) (w 0x186c09040198006 0x660248019082a 0x64010c5c90105 0x29c01040198bb6)) (q (w 0x48200cc0190bb6 0x249c2e2833302ea 0x2ebc562801a8093 0x23cc20c862312ae) (w 0x257c2e588b10092 0x250449384330b8a 0x20c2e38003024a 0x89200dc5db0b92))))))) (q (q (q (q (q (q (w 0x6e00d85db0b92 0x6400d81e90141 0x85402f40198bb6 0x19c147869d0196) (w 0x6a43ab80d500ca 0xc3c0218b6d012a 0x4f40b384dd044e 0x3f4021c0630a82)) (q (w 0x13e30d801a8093 0x2472028c61d0035 0x17e00d85c70c3a 0x19645181a91235) (w 0x9a42e580510006 0x29442898433175e 0x642e48083061e 0x13c090805f0bb6))) (q (q (w 0x1fa43f6804880cf 0x144c0338297027e 0x172452882690106 0x176c00185cb175e) (w 0x64219801b0be6 0x248c02f804f0242 0x24da024c04f00a2 0x9a407e85130086)) (q (w 0x172c5d78a511166 0x6c001812112b2 0x171c024894312a2 0x6600c84330b8a) (w 0x171402480f30035 0x662ed80210032 0x148c23286ad0061 0x574072401b8be2)))) (q (q (q (w 0x22ba010c0030366 0x173c0e385d70556 0x1dbc13240318032 0x6449284850087) (w 0x256c02c83b50916 0x24942e7895d0c3a 0x122a024c01901d2 0x10e00c89250086)) (q (w 0xc142ff854704c9 0x26a028c3f1009f 0x125419d863900f2 0x1cc413384cf014a) (w 0x1b2432f89ff0ee2 0xf0c3a587410e92 0x18fc0688bbe80bf 0x72c01482370202))) (q (q (w 0x84c02f84a5094e 0x1584351864f0d5e 0x125c2e082270526 0xcdc24a405f89ba) (w 0x1d1439584cf094a 0x19cc33b867513fe 0x17a033c4dd092e 0xae414889d30bd6)) (q (w 0x129417283c300ce 0x170426e84a70282 0x40437d407f892e 0x34434286390246) (w 0x22434087510eae 0xa4172807f0aca 0x170415c84a5094e 0xa42014c4dd092e))))) (q (q (q (q (w 0x1a042b2860900be 0x19c014874113fe 0xb242e084dd04e6 0x15f411489d91266) (w 0x27240c1818904ca 0x9543ee85390bfa 0x206415c893f1292 0xf0c4ae861d12b6)) (q (w 0x57c00c800311e2 0x46c13240298896 0xe5c1d480510052 0x18744ad80490086) (w 0x10342e7825112ba 0xe4009803108da 0x174c3f980fb015a 0x3a400c87cb124a))) (q (q (w 0x17fc1c880508053 0x18744ad855707e2 0xa42e78bbb12ba 0x132014c019124a) (w 0x112405481bb0be2 0x17fc0098391002a 0x3ec2e78bbb009a 0xe61f8802901d2)) (q (w 0x64128804f0099 0xe41f880290b9e 0x133c19b8b0a8087 0x1b1424b896f0ea6) (w 0x289c0b0891b0d86 0x46c0af85390a8e 0xc9c1da83a900b2 0x187c491876f0916)))) (q (q (q (w 0xaf42e789290572 0x2474472880d09ce 0x16dc07485d30026 0x672024c00304da) (w 0x64c15781610c42 0x994136811b0bfa 0xea4011805902be 0x2ef42358327076a)) (q (w 0x174c009801904a2 0x111408580490006 0x10c2e7839501d2 0x8e01880290092) (w 0x5623384650029 0x173c5dd8039009a 0x6a011c0290046 0x248c01682690042))) (q (q (w 0x246c02682b90c3e 0x4c48e880d1252 0x1884014c003001e 0xe607480fb0b9e) (w 0x6e010801b04c9 0x173c00780fb0032 0x17fa010c0e90026 0x14e4170819d02c6)) (q (w 0x4f40b9819703e2 0x250c49b802104d2 0x3c05682270072 0x173c014800304da) (w 0x173c02680e901f6 0x27dc15c82008043 0x74c20b81990662 0xc01084d7025a)))))) (q (q (q (q (q (w 0x173c00780fb015a 0x6c07d402181d2 0x249430e895b001e 0x3a400985cf12ba) (w 0xfc134401b8032 0x24cc4ae82b90036 0x843f9893f1032 0x174c011800f0b9e)) (q (w 0x6e01880190006 0xad431a83c51455 0x17cc1c186bb0562 0x11ac0cb856b0d52) (w 0x89c1fa83f1015a 0x18c09e84db04da 0x148c134802182ce 0xb7c1b4837506ae))) (q (q (w 0x25c01d875b05ba 0x1c6c088829d100a 0xc00783950036 0x44a011c42b07f6) (w 0xa614e82dd05be 0xc640682b91251 0x17cc18780551239 0x2c4c0d8891c8073)) (q (w 0x58415780e11252 0x18cc36e8117031a 0x100c203846d01aa 0xb4c09d813d0072) (w 0x25c427f891f04aa 0x3743c186f50ef2 0x10741f587850d92 0x1f9a01fc26d044e)))) (q (q (q (w 0x95416980cb0096 0x1b2406e84ff123e 0x10741f587850ca2 0x14ba021c26d044e) (w 0x24740c6816101c2 0xe436e8add022e 0xfc2d483d90c66 0x374021813b027a)) (q (w 0x1e0c36489ff0dea 0x41f587850ef2 0x247c12a82d3083a 0xe627f826d044e) (w 0x246c3ab81430291 0x22f4134801f0206 0x9b42db892911ca 0x2f425c403f9146))) (q (q (w 0x194119854716a6 0x245e1809f04d2 0xa2c01f8333065e 0x1f9c15082210166) (w 0x24742bb81ff0ab6 0xc2441e827d0ae2 0xd7c45e88e4807f 0x24740ff803f09ce)) (q (w 0xfe41e827d0ae2 0x26da021c92301c6 0x10ac01440498a2e 0xa2c300402980ea) (w 0x60429c80bb019a 0xbd42e9803d00c6 0xdd41b780050e7a 0x9a438d813d06d2))))) (q (q (q (q (w 0x84402404f8932 0x10a417a85d3007a 0x1cf4088804f0e66 0xdd416e836f000a) (w 0x86134871b06d2 0xb7401ec2190075 0xec2858168809f 0x14313873680a3)) (q (w 0x13c3b1801911ae 0x146028829c809f 0x1cfc1fa80ad03e1 0x6e42128a0d0852) (w 0x142409e88d70e4a 0x135c01d822d0032 0x13c11e871b053a 0xde202ac2690ec6))) (q (q (w 0x6e42148207077e 0x4cc027829d0076 0x15602a88348077 0x119c0dc842907e1) (w 0x20d402880550076 0xf201dc737009e 0x58201dc03b014e 0x276415780f50d2a)) (q (w 0x4d432882410516 0x13cc1c981f10f0a 0xa41118725084a 0xa7401d871b0042) (w 0x9b42db87370ec6 0xc113801911ae 0x10940f84021815a 0x834392813509ae)))) (q (q (q (w 0x1240de85470976 0xbd41fa80ad0042 0x235c002873d0852 0xa743b180030032) (w 0x9a2010c737009e 0x18840ab40298a46 0x1cdc1ba8021039a 0x1d8c01d836f06d2)) (q (w 0xf42e4878c807b 0x1cdc1ba8021039a 0x8601d836f06d2 0x78201dc0170075) (w 0x18ac043403d8c42 0x13e1d482b28093 0x17ba028c1310411 0x10c40a8405584d6))) (q (q (w 0x17e16380d880b3 0xbb2032c5c30329 0x9ac123406784d6 0x206135809c80ff) (w 0x9a00fc4df003d 0x1f74003402784d6 0x20e1118268800f 0x9a2042c51704d1)) (q (w 0x1d413440878a16 0x1c6038826880eb 0x9a2037c06f04d1 0x5e4134408982fa) (w 0x23e0d08268811b 0x9a204ac19f04d1 0x26e0418097834a 0x276215807506ad)))))))) (q (q (q (q (q (q (q (w 0x27e03a802906ad 0x287a050c0f5056d 0x82051c7850ca2 0x10c404f402180d6) (w 0x29615c80b480d7 0x86010801911ad 0x24d42ef8b270d95 0x10c40fd40a792f2)) (q (w 0xa41ac40a98012 0x9b400140b380ea 0x116022801a816f 0x228a05dc0c10041) (w 0x29606780eb014a 0xb404f801b060d 0x247448d8619124e 0x228c15c842b0ba6))) (q (q (w 0x1b430382510bae 0x2ef45a9804c8037 0xf2417e830d081e 0x10ac30380b3013e) (w 0xa2c03287e680db 0x1b0c35b86190056 0x9b415c806d0906 0x23e424d85d3123a)) (q (w 0x175c451402b801e 0x64492402b8056 0x98c1ff8adc80db 0x27e0b3897513fe) (w 0x17142e780331215 0x27c35a40b38666 0x137c24b822700aa 0x246c1388545013f)))) (q (q (q (w 0x173448e890b001e 0x249c14b80b311ca 0x6449280690fce 0x25a2059c0030b9e) (w 0x1b603680b30b9e 0x226191808909a9 0x2c52059c071186d 0x8ba05ec0e7011a)) (q (w 0x2fe00c892500d2 0x1a041368b37144d 0xabc162855b1146 0x75c0ec82d10b26) (w 0x25c15b815d02be 0xa448e85350152 0x246c05f85cd0106 0x25a4019800f00ea))) (q (q (w 0x249403680031216 0xfd2036c5cf0032 0x302449240c38602 0x31603689290032) (w 0xc346148bbd07e5 0x3262d3806d0822 0x32414480930099 0x108c47c806d0822)) (q (w 0x32600c892511ca 0x108c47c841104b9 0x432066c019124a 0x2ccc0558aa3050e) (w 0xc343b183f3164a 0x3140648371019a 0x239421188f90b4e 0x3262088019124a))))) (q (q (q (q (w 0x57c0cd860b0d95 0x6ac04180950282 0x247c460891d05ee 0x13cc2e9891b0b6e) (w 0xb841808b1b1236 0xae400c89250006 0xfd41ca8021003a 0x33c2eb88a3018a)) (q (w 0x1b0c4b787c30fce 0x1b1c34186c50ea6 0x203400180fb014a 0x249421188f90b4e) (w 0x1b449484110032 0x17fa064c8e50192 0xf1a00acbbb002a 0xa0c00a848b0766))) (q (q (w 0x2402240158a8e 0x1343b78014808b 0x18d43a980271236 0x1b0c36286b712de) (w 0x203415c80450906 0x23e406485d3123a 0x104441e88e50846 0x228c062806d1252)) (q (w 0x6449280030bae 0x24a400d880c802b 0x64492800300da 0xc842078009018a) (w 0x6e20880e9002a 0x1b4494802b1019 0x31400c89250006 0x6e00d80150642)))) (q (q (q (w 0xae40338083056d 0x23e448d8535101a 0xd5c17d82fd1636 0x24a4208800b00e6) (w 0x64492800300da 0x542eb88a3018a 0x2e2e9891d0036 0xb403a8023168d)) (q (w 0xac48d8619124e 0x31403689290572 0x249400185d71146 0x174c48e80150032) (w 0x2e40684110016 0x1aa43628a4b02b5 0x11bc40682b90906 0x14540b3891b027a))) (q (q (w 0x1b449484d70052 0x175c451826d018a 0x5400c89250006 0x120a00dc5d3123a) (w 0x2cdc359402b823e 0x20c04b815f04be 0x9b426d84970056 0x1642016c003044e)) (q (w 0x151c17e8303007e 0x3c02681bd1546 0x314036802d1236 0x6449285d71146) (w 0xc242e9891d002a 0x246a016c01b0016 0xac24b804d037a 0xb403a834709d2)))))) (q (q (q (q (q (w 0x175c45180c500da 0x5400c89250006 0x2c18485d3123a 0xae4406400b8036) (w 0x24a42eb88a30016 0x1a4026400b80da 0x1b400c89250016 0x56046809a8017)) (q (w 0x24941fd80691815 0xae297801b8032 0xb638685dd057d 0x1e3a01fc01b04f1) (w 0x2fc07d80290152 0x169c41e80750862 0xe46014067817a 0x9c48d800f11ca))) (q (q (w 0x447c803f1146 0x1e14328869d09d2 0x1de44ff877b12de 0x2c001827104ae) (w 0x249c2d8802b123a 0x6449283fb00d2 0x56459e8408804f 0x6c4948261055e)) (q (w 0x1e143648227016e 0x24941c9877912e2 0xc3c001800b0032 0xb201cc02b123a) (w 0x4d455c82970172 0x23e415b83d10fce 0x14d4491800f0106 0x249c00584d709c2)))) (q (q (q (w 0xfec00c892500d2 0x1d4015891d0006 0x4d460b402d804e 0x2dc1138393052e) (w 0xa445187e7056e 0x23e405f80670106 0x239403a802d0002 0x1a449385b10016)) (q (w 0x24a400c892507f6 0x9c01580030036 0x228c06d80388003 0x6c494880d0ba2) (w 0xac48e800109ce 0x242c000c019124a 0x9e2a382bc8037 0x2c401385d30a69))) (q (q (w 0x20c26b859b0002 0x1734028804c8003 0x13a427a891d1236 0xae18f809c804f) (w 0x6a000c0270001 0x10c04e401b8b9e 0x14d42a38aa30b26 0x15f4034808309ae)) (q (w 0x15c413e8600804f 0xac013402d8b16 0x135c00d804d00d2 0x17340de804c804f) (w 0x13a427a891d1236 0x174c0344027804e 0xc34207402b809a 0x14d417e8b53088a))))) (q (q (q (q (w 0x305402680690056 0xd2c1a283c90796 0x600d8001004e 0x1442a3802d0b25) (w 0x246c2e6804d004f 0x139c2798083123a 0x20f400088e509fe 0x187c0f3400189ae)) (q (w 0x6000892309c2 0x187c49485cf00d1 0xae4918625124e 0x1a2016c3a70391) (w 0x17410a40398bae 0x2bc0d18a2b0322 0x32c149828d0096 0x1a7402a813d0ad6))) (q (q (w 0xfe11386510472 0x12c0b585d31239 0x89c05b891f1182 0x1de44ff86510f02) (w 0x2c1c987850d92 0x1a8c2f681ac8087 0x21c48e816b0ac2 0x10c09a8141011e)) (q (w 0x57c06886390c7e 0xc40b08041016a 0x8e401f8083101a 0x27fc551891b0fce) (w 0x1de43c086c90ca2 0x89c1c987850ef6 0x181c01c88a3016e 0x4005891f1182)))) (q (q (q (w 0xc034802b0afa 0x103a018c069054e 0x43c1d4880d014a 0xfcc2fe8093005a) (w 0x19405688f90852 0x1e14364865104ea 0x175c45180b70726 0x1f9c10d85cf1252)) (q (w 0xc018828b04fa 0x4005883d00d2 0x6c02640018056 0x4c01d40018002) (w 0x113c2ef400b801a 0x13d42d980b908ae 0x6e210813d04e2 0x14015c5cf0161))) (q (q (w 0x1de44ff80808063 0x189c01b40398f0a 0x1d9a01bc0010062 0x173c2b480990256) (w 0xce435980f9073e 0x8e404b815f014e 0x1de4364865113fe 0x89c13683930f0a)) (q (w 0x20c014806f11b2 0x5201dc93509b6 0x2c200ac06f0052 0x106208841b008a) (w 0x54458803b0fe9 0xa42b68088802b 0x250400a802e8077 0x11200ac00f0076))))))) (q (q (q (q (q (q (w 0x30b201dc9070852 0xbc18784750386 0x23cc273803b0132 0x10440d8907002a) (w 0x189c310862b120e 0xba00ac6271506 0x16cc4a687b10072 0x1de42508b14805f)) (q (w 0x70c1f588b101be 0x11d421284e90006 0x23cc2e78099061e 0x240088935001e) (w 0xe62e68941120e 0x26420d802f1859 0x250408380390b9e 0x189c01b80150b9a))) (q (q (w 0x30b200ac0010062 0x95c3bc847503e6 0x206c2db841b04e2 0xc404c80031506) (w 0xbe2e780010c4e 0xde175800f02dd 0xda01cc2ad00bd 0x206c20d81710b9a)) (q (w 0xabc313802b1162 0x20c00182d1058a 0xee0188001005e 0x1bd41a0830f0055) (w 0x174445883930f06 0x10944a0805b17b6 0x61a015c62711e6 0xa401580950ba2)))) (q (q (q (w 0x20c01c84d7010e 0x15b401b802a8083 0x10415b859300ea 0x10e041862703b6) (w 0x1c407880ab0041 0xa1c02082b70142 0x20c01c80430382 0xe4a020c6270016)) (q (w 0x22c4021c26d0146 0xa447985d1084a 0x12e09a85b709ae 0x25a021c5b70085) (w 0x12c2e8802b030e 0xe42e680370516 0xbc00180410106 0x189c018803b002a))) (q (q (w 0x173c054402b8002 0xac007807502ba 0x1040eb804b0b9a 0xbc00a803b0516) (w 0xc400086270006 0x43138031008e 0xaa404582d0802b 0x2e1414581388057)) (q (w 0xe4c3bd89b1030a 0x9b40ce814b11ea 0x151c0fb81d0805f 0xadc09a81f1082e) (w 0xbc0148075012e 0xc0ce849f08ae 0x8a017c7f70106 0xce2011c07500b2))))) (q (q (q (q (w 0x840af80b3019e 0xde2148395012a 0x3041e18aa907e9 0x16c03880210f9e) (w 0x1e0c36486f5006e 0x52c47a83930f0a 0x242421480450046 0x38c459802f01de)) (q (w 0xc0ce80830ba6 0x1ec401f87848047 0x1a017c27109ea 0x3440b28025026e) (w 0xa2c40e82750086 0x89c138895105a2 0x7ac15780031166 0x1e140b086c90ca2))) (q (q (w 0x250c0a5825702ce 0x24dc141822b001e 0x3bc48487f7005e 0x9c42db895111ba) (w 0x1fda003c0031166 0x1944551828b00ca 0x1fda012c00304e2 0x1e140128a850036)) (q (w 0x1c00188b30726 0x13403080050046 0x189c0058015033a 0x1600086210c56) (w 0x250c49b8283004d 0x1426b84e909ea 0x5402680610046 0x431086270016)))) (q (q (q (w 0x1600a804d01c6 0x144ac803117a5 0x600086210c56 0x5c00680130041) (w 0x7540ec82b6800b 0xa403a82d6800f 0x18c60d801e8017 0x11405d400d8b82)) (q (w 0x241457b8295171e 0x112c1cc801387f6 0x5e2e7895c802b 0x6e49289550c46) (w 0x22ba00fc44b16a5 0x175c24b84df00fe 0x2b42e982e1127e 0x241457b829507e2))) (q (q (w 0x24cc1cc844b07f6 0x256c00d8015003e 0x116c3f94015924a 0x5600c8925002a) (w 0x2142a388b50aad 0xa0a00fc08316a6 0x141604023800a 0x9606380c2800b)) (q (w 0x1141ca80590041 0x8603a842b120a 0x1a0c0d581410335 0x99c36186c712de) (w 0x33c04a815f0f96 0x97405982e1006a 0x137459983f5003a 0x11dc15c80050b82)))))) (q (q (q (q (q (w 0x7c40c85571266 0x252404180450026 0x23c400d87f311aa 0xfec4828af7044e) (w 0xfc417f8932800b 0x165a006c467001a 0x17fc0a3840f009e 0x8c2a38077005a)) (q (w 0x120c1428933004a 0x343c688190572 0x1fcc3b780051582 0x24fc45789250036) (w 0x7741fd890515ee 0x169413b4005924a 0x40407f838500f6 0x45408c83e3145a))) (q (q (w 0x1ca433d89b10f36 0xf0c24a87350e56 0x3623b841f0172 0xa2c11b821102a5) (w 0x4e3f980b9124a 0x5b406882e912ed 0x98412183e3170a 0x1b2432889b104be)) (q (w 0xa3400987350e56 0xf0c00684950526 0x206423b82b90f96 0x6c46a8949002a) (w 0x1fcc05c85c3044e 0x24940ee8925083e 0x24fc45788f1000a 0x162eb85d3002e)))) (q (q (q (w 0xc6c35381df030d 0x34407f80fb0c7e 0x292408a80cf01ae 0x1f403c867d0c9a) (w 0x1ae435a86bd00f6 0x73a006c227048a 0x2a8c168815d0012 0x170c3e5800d0516)) (q (w 0x8401583dd0172 0x22bc15c861d12b6 0x25c4a488d5002a 0xa404182b7026a) (w 0x257423b87f30036 0x1421580751032 0x2062004c5cf0bae 0xa14006c4830572))) (q (q (w 0x143f9800f1266 0x25d40064005915e 0x2a8c14580650d6a 0x241405c83771266) (w 0x257400d87f3000a 0x2456088af127e 0x257449281dd124a 0x642e985cf0bae)) (q (w 0x14094895a800b 0x245402489548013 0xcd448a400d800a 0x5fc0fe4013800a) (w 0xcc47885cd127e 0x11d422d8013122a 0x1fcc00289151032 0xa6c0038592802b))))) (q (q (q (q (w 0x112200bc0830ada 0x42407d806b07de 0x61c008805300ae 0x164c16882c50c2a) (w 0x5740da800703ae 0x2c3c680170152 0x25c0028431001e 0x20c2dc8075056e)) (q (w 0x2e0a003c0390052 0x116c00389050826 0x206423a80130fe6 0x1448a800d002a) (w 0x1e00485bd0be6 0x2e499800f1209 0x89c06985cd127d 0x9ac4788005122a))) (q (q (w 0xcc01e895d08fa 0x2452006c005122a 0x2a008c0050122 0x1ad4228805507a2) (w 0x1448a81f302ce 0x2452005c26b044e 0x5645780050686 0x4440c893f0016)) (q (w 0xf44ae85cd001a 0x27a005c005122a 0x245449f847d04d6 0x24140078933000a) (w 0x2c20980130b9a 0x1448a8007001a 0x245406d8014800f 0x160038819000a)))) (w 0x1400482970fe5 0xc0008019124a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h64 h76 h80 h92 h96 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3965 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),Z2188,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z272 u5 5),Z4038,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1467 21),Z2401,Z3463⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1758,Z2674,Z3696⟩,⟨Z981,(R u37 Z1910 37),Z2863,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1223 96),Z2235,(R u64 Z3270 64)⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1530 96),Z2551,Z3519⟩,⟨⟨(R Z747 u16 16),(R Z4136 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1800,Z2691,Z3749⟩,⟨(R Z1037 u92 92),(R u37 Z1971 37),(R u57 Z2918 57),Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1311,(R u37 Z2296 37),Z3327⟩,⟨⟨(R u76 Z489 76),(R Z4085 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u96 Z1583 96),Z2598,Z3572⟩,⟨⟨Z901,Z4152,Z901,Z901⟩,Z1843,Z2771,Z3775⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2028,(R u57 Z2955 57),(R Z3908 u72 72)⟩⟩,⟨⟨⟨Z153,Z4020,Z153,Z153⟩,(R Z1364 u59 59),Z2348,Z3408⟩,⟨⟨(R Z534 u12 12),Z4103,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1712,Z2652,Z3637⟩,⟨Z941,(R u37 Z1876 37),Z2813,Z3817⟩,⟨(R u21 Z1130 21),Z2138,(R u123 Z3086 123),(R Z3949 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3970 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1188,(R Z2195 u59 59),(R u64 Z3213 64)⟩,⟨⟨Z308,Z4042,Z308,Z308⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2431 u79 79) u112 112),Z3489⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z4123,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,Z1765,Z2679,Z3712⟩,⟨Z989,(R u101 Z1932 101),Z2882,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1242 57),(R u76 Z2253 76),(R u64 Z3278 64)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1541 96),Z2565,Z3525⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4140 u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1811,Z2697,Z3758⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u57 Z2926 57),Z3887⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1331,(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨⟨(R u76 Z501 76),Z4089,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1605 u79 79),Z2613,Z3579⟩,⟨⟨Z920,Z4156,Z920,Z920⟩,Z1850,Z2791,Z3782⟩,⟨(R u21 Z1080 21),Z2043,(R u123 (R u121 Z3028 121) 123),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4024,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2377 u78 78) u112 112),Z3424⟩,⟨⟨(R u76 Z547 76),Z4107,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1727,Z2656,Z3645⟩,⟨Z946,(R u101 Z1890 101),Z2830,Z3823⟩,⟨(R u21 Z1140 21),Z2142,(R u57 Z3112 57),(R Z3953 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1201,Z2223,Z3231⟩,⟨⟨(R Z326 u5 5),Z4046,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1510,(R u64 Z2441 64),Z3500⟩,⟨⟨Z678,Z4128,Z678,Z678⟩,Z1774,Z2683,Z3718⟩,⟨Z1013,(R u101 Z1937 101),(R Z2906 u128 128),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1256,(R u76 Z2264 76),(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨Z466,Z4063,Z466,Z466⟩,Z1565,Z2583,Z3559⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4144,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1817,(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u57 Z2947 57),(R Z3898 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1339 u89 89) u122 122),Z2336,Z3339⟩,⟨⟨Z524,Z4095,Z524,Z524⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2619 u59 59),Z3601⟩,⟨⟨Z925,Z4160,Z925,Z925⟩,Z1865,Z2796,Z3787⟩,⟨Z1102,(R u57 Z2067 57),(R u123 (R u121 Z3038 121) 123),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4028,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1409,Z2387,Z3446⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4111,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1734,Z2660,Z3654⟩,⟨Z962,(R u101 Z1895 101),Z2839,Z3833⟩,⟨(R u21 Z1144 21),(R (R Z2164 u105 105) u122 122),Z3129,(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1215,Z2228,(R u64 Z3265 64)⟩,⟨⟨(R Z377 u16 16),Z4051,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1520,Z2511,Z3509⟩,⟨⟨(R Z697 u16 16),Z4132,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1796,Z2687,Z3724⟩,⟨Z1018,(R u37 Z1959 37),(R Z2910 u128 128),Z3878⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z1302,(R u37 Z2278 37),Z3321⟩,⟨⟨Z478,Z4081,Z478,Z478⟩,Z1572,(R (R Z2591 u113 113) u122 122),Z3566⟩,⟨⟨Z896,Z4148,Z896,Z896⟩,Z1822,Z2753,Z3767⟩,⟨(R u85 Z1065 85),Z2016,(R u57 Z2951 57),(R Z3902 u72 72)⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,Z1349,Z2344,Z3384⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,(R u37 (R u1 Z1677 1) 37),Z2648,Z3613⟩,⟨⟨Z932,Z4164,Z932,Z932⟩,Z1869,Z2804,Z3810⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),(R u123 Z3050 123),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z258,Z4032,Z258,Z258⟩,(R u21 Z1456 21),Z2394,Z3456⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4115 u112 112),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1752,Z2664,Z3663⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),Z2852,Z3858⟩,⟨(R u85 Z1157 85),(R Z2169 u122 122),Z3168,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3967 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),(R Z2191 u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4039,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,Z1470,Z2406,Z3465⟩,⟨⟨(R Z640 u5 5),Z4120,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1760,Z2675,Z3707⟩,⟨Z984,(R u37 Z1911 37),(R u64 Z2867 64),Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1226 96),Z2237,(R u64 Z3272 64)⟩,⟨⟨(R u1 Z417 1),(R Z4056 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1533,Z2560,Z3521⟩,⟨⟨(R Z748 u16 16),(R Z4137 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1801,Z2692,Z3752⟩,⟨(R Z1039 u92 92),(R u37 Z1972 37),(R u57 Z2923 57),Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1312,Z2299,Z3328⟩,⟨⟨Z495,(R Z4086 u112 112),Z495,Z495⟩,(R u96 Z1584 96),Z2604,Z3574⟩,⟨⟨Z903,Z4153,Z903,Z903⟩,Z1844,Z2777,Z3776⟩,⟨Z1076,Z2029,(R u57 Z2956 57),(R (R Z3909 u72 72) u112 112)⟩⟩,⟨⟨⟨Z154,Z4021,Z154,Z154⟩,(R Z1365 u59 59),Z2353,Z3410⟩,⟨⟨(R u76 Z541 76),Z4104,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1723,Z2653,Z3639⟩,⟨Z943,(R u37 Z1879 37),Z2823,Z3818⟩,⟨(R u21 Z1131 21),Z2139,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3971 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1189,(R Z2196 u59 59),(R u64 Z3219 64)⟩,⟨⟨Z309,Z4043,Z309,Z309⟩,Z1500,(R (R Z2432 u79 79) u112 112),Z3491⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z4124 u112 112),(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,Z1770,Z2680,Z3713⟩,⟨Z990,(R u101 Z1933 101),Z2888,Z3870⟩⟩,⟨⟨⟨Z61,Z3991,Z61,Z61⟩,(R u57 Z1245 57),(R u76 Z2258 76),(R u64 Z3281 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4060,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1544,Z2567,Z3534⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4141,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1812,Z2698,Z3759⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u57 Z2927 57),Z3888⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2329,Z3335⟩,⟨⟨Z505,Z4090,Z505,Z505⟩,(R u96 (R u80 Z1635 80) 96),(R Z2615 u59 59),Z3589⟩,⟨⟨Z922,Z4157,Z922,Z922⟩,Z1855,Z2792,Z3783⟩,⟨(R u21 Z1081 21),Z2049,(R u123 (R u121 Z3029 121) 123),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4025 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1396,(R (R Z2379 u78 78) u112 112),Z3427⟩,⟨⟨(R u76 Z548 76),Z4108,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1728,Z2657,Z3651⟩,⟨Z954,(R u101 Z1891 101),Z2832,Z3825⟩,⟨(R u21 Z1141 21),Z2143,(R u57 Z3117 57),(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1204 u32 32),Z2224,(R Z3237 u59 59)⟩,⟨⟨Z345,Z4047,Z345,Z345⟩,Z1517,(R u64 Z2447 64),Z3501⟩,⟨⟨Z681,Z4129,Z681,Z681⟩,Z1782,Z2684,Z3719⟩,⟨Z1014,(R u101 Z1939 101),(R Z2907 u128 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1288,(R u76 Z2265 76),Z3317⟩,⟨⟨Z469,Z4064,Z469,Z469⟩,Z1566,Z2586,Z3560⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4145,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1818,(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u57 Z2948 57),(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1340 u92 92) u122 122),Z2340,Z3341⟩,⟨⟨Z525,Z4096,Z525,Z525⟩,Z1659,Z2639,Z3604⟩,⟨⟨Z927,Z4161,Z927,Z927⟩,Z1866,Z2797,Z3789⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R u123 (R u121 Z3039 121) 123),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4029,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1447,Z2388,Z3451⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4112,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1735,Z2661,Z3656⟩,⟨Z967,(R u101 Z1896 101),Z2840,Z3835⟩,⟨(R u21 Z1145 21),(R (R Z2166 u105 105) u122 122),Z3158,(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3979 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1217 96),Z2229,(R u64 Z3266 64)⟩,⟨⟨(R Z379 u16 16),Z4052,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1524 u32 32),Z2541,Z3512⟩,⟨⟨Z737,(R Z4133 u112 112),Z737,Z737⟩,Z1797,Z2688,Z3733⟩,⟨Z1019,(R u37 Z1960 37),(R Z2911 u128 128),Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3999 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1305,(R u37 Z2284 37),Z3322⟩,⟨⟨Z479,Z4082,Z479,Z479⟩,Z1573,(R (R Z2592 u113 113) u122 122),Z3568⟩,⟨⟨Z897,Z4149,Z897,Z897⟩,Z1827,Z2764,Z3769⟩,⟨(R u85 Z1066 85),Z2022,(R u57 Z2952 57),(R Z3904 u72 72)⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z1355,Z2345,Z3385⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,(R u37 (R u1 Z1678 1) 37),Z2649,Z3620⟩,⟨⟨Z933,Z4165,Z933,Z933⟩,Z1870,Z2806,Z3811⟩,⟨(R u85 Z1111 85),(R u57 Z2083 57),Z3052,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z261,Z4033,Z261,Z261⟩,(R u21 Z1461 21),Z2395,Z3458⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4116,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1753,Z2665,Z3665⟩,⟨Z971,(R u37 Z1906 37),Z2858,Z3859⟩,⟨(R u85 Z1159 85),Z2170,Z3183,(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3968 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1180,(R Z2193 u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,(R u85 Z1475 85),Z2420,Z3467⟩,⟨⟨(R Z643 u5 5),Z4121,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1761,Z2676,Z3708⟩,⟨Z985,(R u37 Z1912 37),(R u64 Z2868 64),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1231 u72 72),Z2240,(R u64 Z3275 64)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1537 96),Z2562,Z3522⟩,⟨⟨(R Z749 u16 16),(R Z4138 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1808,Z2693,Z3756⟩,⟨(R Z1040 u92 92),(R u37 Z1973 37),(R u57 Z2924 57),Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1313,(R u101 Z2304 101),Z3329⟩,⟨⟨(R u76 Z499 76),Z4087,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u96 Z1586 96),Z2607,Z3577⟩,⟨⟨Z906,Z4154,Z906,Z906⟩,Z1845,Z2778,Z3778⟩,⟨(R u21 Z1077 21),Z2031,(R u123 (R u121 Z3026 121) 123),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z157,Z4022,Z157,Z157⟩,(R Z1366 u59 59),Z2361,Z3412⟩,⟨⟨(R u76 Z542 76),(R Z4105 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1724,Z2654,Z3641⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),Z2824,Z3820⟩,⟨(R u21 Z1132 21),Z2140,(R u57 Z3106 57),(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3972 u79 79) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1194,(R u123 Z2213 123),(R u64 Z3220 64)⟩,⟨⟨Z317,Z4044,Z317,Z317⟩,Z1506,(R (R Z2433 u79 79) u112 112),Z3495⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z4125,(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,Z1771,Z2681,Z3715⟩,⟨Z992,(R u101 Z1934 101),Z2889,Z3871⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1248 57),(R u76 Z2259 76),(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,(R Z1551 u78 78),Z2579,Z3540⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4142,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1813,(R u37 (R u21 Z2710 21) 37),Z3760⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),(R u57 Z2928 57),Z3892⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2330,Z3337⟩,⟨⟨(R Z510 u78 78),Z4092,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 (R u80 Z1640 80) 96),(R Z2616 u59 59),Z3591⟩,⟨⟨Z923,Z4158,Z923,Z923⟩,Z1857,Z2793,Z3784⟩,⟨(R u21 Z1084 21),(R (R Z2059 u72 72) u112 112),(R u123 (R u121 Z3036 121) 123),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4026,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1398,Z2382,Z3441⟩,⟨⟨(R Z564 u79 79),Z4109,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1729,Z2658,Z3652⟩,⟨Z956,(R u101 Z1892 101),Z2837,Z3829⟩,⟨(R u21 Z1142 21),Z2156,(R u57 Z3118 57),(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1206 u32 32),Z2225,Z3257⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4048,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,Z1518,(R Z2457 u16 16),Z3505⟩,⟨⟨(R Z694 u16 16),Z4130,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1785,Z2685,Z3721⟩,⟨Z1015,(R u101 Z1941 101),Z2908,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1296,(R u76 Z2269 76),Z3318⟩,⟨⟨Z476,Z4079,Z476,Z476⟩,Z1570,(R (R Z2588 u113 113) u122 122),Z3563⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,Z1819,(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),(R u57 Z2949 57),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2341,Z3351⟩,⟨⟨Z528,Z4097,Z528,Z528⟩,(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),Z3610⟩,⟨⟨Z929,Z4162,Z929,Z929⟩,Z1867,Z2802,Z3791⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),(R u123 (R u121 Z3040 121) 123),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4030,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1449 21),Z2389,Z3452⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4113,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1737,Z2662,Z3658⟩,⟨Z968,(R u101 Z1898 101),Z2841,Z3841⟩,⟨Z1154,(R (R Z2167 u105 105) u122 122),(R u64 Z3160 64),(R Z3959 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3980 u79 79),Z35,Z35⟩,(R u96 Z1219 96),Z2231,(R u64 Z3267 64)⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,(R Z1526 u32 32),Z2547,Z3515⟩,⟨⟨Z744,(R Z4134 u112 112),Z744,Z744⟩,Z1798,Z2689,Z3742⟩,⟨Z1031,(R u37 Z1969 37),(R u57 Z2916 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4000 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1309,(R u37 Z2287 37),Z3323⟩,⟨⟨(R Z480 u12 12),Z4083,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1577 u32 32),(R Z2593 u122 122),Z3569⟩,⟨⟨Z898,Z4150,Z898,Z898⟩,Z1839,Z2766,Z3773⟩,⟨(R u85 Z1068 85),Z2023,(R u57 Z2953 57),(R Z3905 u72 72)⟩⟩,⟨⟨⟨Z147,Z4017,Z147,Z147⟩,Z1358,Z2346,Z3390⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,(R u101 (R u65 Z1692 65) 101),Z2650,Z3632⟩,⟨⟨Z934,Z4166,Z934,Z934⟩,(R u37 Z1873 37),Z2811,Z3813⟩,⟨(R u85 Z1112 85),Z2117,(R u64 Z3070 64),(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z262,Z4034,Z262,Z262⟩,(R u21 Z1462 21),Z2399,Z3460⟩,⟨⟨Z619,Z4117,Z619,Z619⟩,Z1754,Z2666,Z3668⟩,⟨Z972,(R u37 Z1907 37),Z2859,Z3860⟩,⟨(R u85 Z1166 85),Z2175,Z3204,(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3969 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R Z2194 u59 59),Z3211⟩,⟨⟨Z305,(R Z4041 u112 112),Z305,Z305⟩,(R u85 Z1481 85),(R (R Z2430 u79 79) u112 112),Z3488⟩,⟨⟨(R Z644 u5 5),Z4122,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1763,Z2678,Z3710⟩,⟨Z988,(R u37 Z1913 37),(R u64 Z2874 64),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1239 57),Z2251,(R u64 Z3276 64)⟩,⟨⟨Z429,Z4058,Z429,Z429⟩,(R u96 Z1539 96),Z2563,Z3524⟩,⟨⟨Z830,(R Z4139 u112 112),Z830,Z830⟩,Z1809,Z2694,Z3757⟩,⟨(R Z1041 u92 92),(R u101 Z1985 101),(R u57 Z2925 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1314,(R u101 Z2311 101),Z3331⟩,⟨⟨(R u76 Z500 76),Z4088,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 Z1588 96),Z2610,Z3578⟩,⟨⟨Z908,Z4155,Z908,Z908⟩,Z1848,Z2790,Z3780⟩,⟨(R u21 Z1078 21),Z2034,(R u123 (R u121 Z3027 121) 123),(R Z3913 u72 72)⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,(R Z1367 u59 59),Z2372,Z3415⟩,⟨⟨(R u76 Z546 76),Z4106,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1726,Z2655,Z3644⟩,⟨Z945,(R u101 Z1889 101),Z2829,Z3821⟩,⟨(R u21 Z1133 21),Z2141,(R u57 Z3111 57),(R (R Z3952 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3973 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1195,(R Z2218 u105 105),Z3227⟩,⟨⟨(R Z323 u5 5),Z4045,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1507,(R u64 Z2438 64),Z3498⟩,⟨⟨Z677,Z4126,Z677,Z677⟩,Z1773,Z2682,Z3716⟩,⟨Z1011,(R u101 Z1936 101),Z2898,Z3872⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1251 57),Z2263,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,Z1553,Z2580,Z3545⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4143,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1814,(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨(R u21 Z1057 21),(R u101 Z1995 101),(R (R u57 Z2929 57) u59 59),(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2335,Z3338⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,(R u96 (R u80 Z1646 80) 96),(R Z2618 u59 59),Z3598⟩,⟨⟨Z924,Z4159,Z924,Z924⟩,Z1861,Z2794,Z3786⟩,⟨(R u21 Z1085 21),(R (R Z2061 u72 72) u112 112),(R u123 (R u121 Z3037 121) 123),(R Z3917 u72 72)⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,Z1403,Z2383,Z3445⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4110,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1732,Z2659,Z3653⟩,⟨Z957,(R u101 Z1894 101),Z2838,Z3830⟩,⟨(R u21 Z1143 21),Z2161,(R u57 Z3124 57),(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1213 96),Z2226,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z360,Z4049,Z360,Z360⟩,Z1519,(R u57 Z2490 57),Z3508⟩,⟨⟨(R Z695 u16 16),Z4131,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1788,Z2686,Z3722⟩,⟨Z1016,Z1958,(R Z2909 u128 128),Z3877⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,Z1299,Z2276,Z3319⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,Z1571,(R (R Z2589 u113 113) u122 122),Z3564⟩,⟨⟨Z894,Z4147,Z894,Z894⟩,Z1820,(R u101 (R u85 Z2742 85) 101),Z3765⟩,⟨(R u85 Z1064 85),Z2011,(R u57 Z2950 57),(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1346,Z2342,Z3372⟩,⟨⟨Z529,Z4098,Z529,Z529⟩,(R u37 (R u1 Z1672 1) 37),Z2647,Z3612⟩,⟨⟨Z930,Z4163,Z930,Z930⟩,Z1868,Z2803,Z3792⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),(R u123 (R u121 Z3041 121) 123),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4031,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u21 Z1452 21),Z2392,Z3454⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4114,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1749,Z2663,Z3661⟩,⟨Z969,(R u101 Z1901 101),Z2842,Z3854⟩,⟨(R u85 Z1156 85),(R (R Z2168 u105 105) u122 122),Z3166,(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1221,Z2234,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1527 96),Z2548,Z3517⟩,⟨⟨(R Z745 u16 16),(R Z4135 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1799,Z2690,Z3746⟩,⟨(R Z1036 u92 92),(R u37 Z1970 37),(R u57 Z2917 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4001,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1310,(R u37 Z2290 37),Z3325⟩,⟨⟨(R u76 Z488 76),Z4084,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1580 96),Z2594,Z3570⟩,⟨⟨Z899,Z4151,Z899,Z899⟩,Z1842,Z2770,Z3774⟩,⟨(R u85 Z1069 85),Z2026,(R u57 Z2954 57),(R Z3906 u72 72)⟩⟩,⟨⟨⟨Z151,Z4018,Z151,Z151⟩,(R Z1363 u59 59),Z2347,Z3399⟩,⟨⟨(R Z533 u12 12),Z4102,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2651,Z3635⟩,⟨⟨Z936,Z4167,Z936,Z936⟩,(R u37 Z1875 37),Z2812,Z3816⟩,⟨Z1129,Z2135,(R Z3076 u59 59),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z264,Z4036,Z264,Z264⟩,(R u21 Z1464 21),Z2400,Z3462⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1755,Z2667,Z3670⟩,⟨Z979,(R u37 Z1908 37),(R u64 Z2861 64),Z3861⟩,⟨(R u85 Z1168 85),Z2179,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z3964 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
