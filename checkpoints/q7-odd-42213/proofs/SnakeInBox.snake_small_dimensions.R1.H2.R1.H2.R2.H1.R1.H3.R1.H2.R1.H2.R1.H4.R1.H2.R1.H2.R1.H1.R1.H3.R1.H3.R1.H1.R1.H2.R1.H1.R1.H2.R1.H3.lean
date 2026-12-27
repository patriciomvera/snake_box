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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640222) (lf 155653) (lf 155653)) (lf 7449468943) (lf 121510330671253) (lf 8389615725)) (node (node (lf 9887797121271134789636) (lf 12080472116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228358203) (lf 1826911) (lf 3440927)) (node (node (lf 118757323341960) (lf 125358687682646) (lf 118757323341960) (lf 118757323341960)) (lf 125907840344261) (lf 62129454227497) (lf 3195211)) (node (lf 127005875314855) (lf 1794243) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 2483134469) (lf 13422362659) (lf 2483134469) (lf 2483134469)) (lf 62125695639569) (lf 122060287959190) (lf 17114710206)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 68723570810909) (lf 53332690051153) (lf 3244331)) (node (node (lf 52228882915351) (lf 126459138850916) (lf 52228882915351) (lf 52228882915351)) (lf 98530627489893313900199942) (lf 128108608430249) (lf 3539287)) (node (lf 128104447385737) (lf 14832738501) (lf 8892402629997261095088) (lf 3539327))) (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (lf 33538661834789) (lf 14564384981) (lf 3195139)) (node (node (lf 12147925139) (lf 1925187) (lf 12147925139) (lf 12147925139)) (lf 69823216607263) (lf 13134568226422339960868) (lf 3522869)) (node (node (lf 55528894308389) (lf 16644923512) (lf 55528894308389) (lf 55528894308389)) (lf 48933166964805) (lf 1007723) (lf 3228003)) (node (lf 1433763) (lf 14966972615) (lf 2039989) (lf 16643981328))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 93696104730989123407855654) (lf 1810525) (lf 3244303)) (node (node (lf 12282159251) (lf 15772221512) (lf 12282159251) (lf 12282159251)) (lf 581699) (lf 127558852591782) (lf 3547567)) (node (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 139104127393965) (lf 3244397)) (node (lf 15906250925) (lf 131955422773452) (lf 7986667575) (lf 15435874332)))) (node (node (node (node (lf 1204357) (lf 16107044894) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 52232641372183) (lf 8389501021)) (node (node (lf 112161729912964) (lf 138550545711156) (lf 112161729912964) (lf 112161729912964)) (lf 8254873627) (lf 53332690001951) (lf 3227941)) (node (node (lf 50029859676187) (lf 131955757547606) (lf 50029859676187) (lf 50029859676187)) (lf 117111747289221) (lf 66528037642313) (lf 3342673)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (lf 11879686313) (lf 53332287348821) (lf 8523849841)) (node (node (lf 82814444134824463330082835) (lf 13422362691) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107381) (lf 6913040483) (lf 3522861)) (node (node (lf 10551960982613777367054) (lf 136354743648356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 127008023060679) (lf 136904835899593) (lf 3277149)) (node (lf 1044928033423917192) (lf 14832738445) (lf 974931) (lf 286736))) (node (node (node (lf 79187223900077411688054791) (lf 16912769148) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11363464596172608782372) (lf 14564368585) (lf 3293443)) (node (node (lf 14295670933) (lf 16643981379) (lf 14295670933) (lf 14295670933)) (lf 17114325179) (lf 56631493189671) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 17047576702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135754527527676485877828) (lf 68727060930661) (lf 3391845)) (node (lf 1417261) (lf 16040714383) (lf 1876181) (lf 286748))) (node (node (node (lf 9740205138888510980100) (lf 136350717116456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 93696104730988573316399126) (lf 53332555767885) (lf 3522835)) (node (node (lf 14429905047) (lf 139651399532616) (lf 14429905047) (lf 14429905047)) (lf 1630403) (lf 62129454243941) (lf 3293509)) (node (lf 56628003282983) (lf 8560262142083443753096) (lf 62129856897071) (lf 3244399)) (node (lf 15906349229) (lf 6107586579) (lf 8120901689) (lf 16643981340)))) (node (node (node (node (lf 1335431) (lf 11274616867) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 103367511405016791359471638) (lf 16980484317)) (node (node (lf 25840603750407) (lf 109963377180726) (lf 25840603750407) (lf 25840603750407)) (lf 12819325083) (lf 69825364418639) (lf 3227943)) (node (node (lf 14631002258) (lf 15301640288) (lf 14631002258) (lf 14631002258)) (lf 47834058006599) (lf 132506789404901) (lf 3424597)) (node (lf 26940786663461) (lf 7315497029) (lf 7584194609) (lf 3391869))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 1080961229026328744) (lf 66526963769431) (lf 8523751521)) (node (node (lf 29139004465171) (lf 14362001475) (lf 29139004465171) (lf 29139004465171)) (lf 16980091053) (lf 59930162520101) (lf 3178801)) (node (node (lf 417827) (lf 15772467302) (lf 417827) (lf 417827)) (lf 118211393151111) (lf 136905372803241) (lf 3342687)) (node (lf 483373) (lf 6375989319) (lf 1007667) (lf 548880))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 11363464596172608667668) (lf 8255152219) (lf 3514795)) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (lf 140200551866551) (lf 108203214782563847118569510) (lf 3391803)) (node (node (lf 99517145063557) (lf 138555109113976) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485861384) (lf 110016824881924623630434348) (lf 3539301)) (node (lf 4094009381) (lf 62128917192777) (lf 8121147495) (lf 12214255644))) (node (node (node (lf 11342520453) (lf 12080144436) (lf 11342520453) (lf 11342520453)) (lf 12282282134) (lf 68725718556749) (lf 3277079)) (node (node (lf 1237141) (lf 126458065109076) (lf 1237141) (lf 1237141)) (lf 55531042054213) (lf 66528037642343) (lf 3227975)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 3482023)) (node (lf 4228259887) (lf 51132995624981) (lf 8523849851) (lf 11274616862)))) (node (node (node (node (lf 873787397950718084) (lf 12214255651) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941189333009) (lf 119311441649815) (lf 69826438225983)) (node (node (lf 13825851535) (lf 125356540198966) (lf 13825851535) (lf 13825851535)) (lf 68723570860085) (lf 140202699612375) (lf 3457321)) (node (node (lf 10478164998020038606868) (lf 16107044960) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 56629748359175) (lf 132506789404873) (lf 3359063)) (node (lf 89464347826474012186542088) (lf 14027432133) (lf 132507191877809) (lf 3506557))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 3959873587) (lf 66526426865737) (lf 8121098337)) (node (node (lf 46731190509573) (lf 15301640259) (lf 46731190509573) (lf 46731190509573)) (lf 69823216705591) (lf 13134568226422340206660) (lf 3391797)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 3490145)) (node (lf 1433773) (lf 6375989263) (lf 13651140118577370775602) (lf 786448))) (node (node (node (lf 7305658333200028598407) (lf 116559507521576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 34638441930791) (lf 14967087323) (lf 3522823)) (node (node (lf 47832447049751) (lf 13422559304) (lf 47832447049751) (lf 47832447049751)) (lf 1564849) (lf 131407143297191) (lf 3244351)) (node (lf 125906229502117) (lf 128106595147913) (lf 132507057823917) (lf 3457383)) (node (lf 7315234829) (lf 101553901283135817486237712) (lf 8523800663) (lf 14227767324))) (node (node (node (lf 15944059559941) (lf 117659824472116) (lf 15944059559941) (lf 15944059559941)) (lf 66524279136297) (lf 139103053766869) (lf 3440925)) (node (node (lf 1220745) (lf 136353669906516) (lf 1220745) (lf 1220745)) (lf 55531042021381) (lf 66527500754985) (lf 3424585)) (node (lf 100617059377319) (lf 1925325) (lf 132507192058031) (lf 3252619)) (node (lf 3154436111) (lf 12544200349672429731860) (lf 8523833403) (lf 13422362654))))) (node (node (node (node (node (lf 155655) (lf 15435874334) (lf 155655) (lf 155655)) (lf 91277957943850287122137102) (lf 990910679573102740) (lf 8389615709)) (node (node (lf 11543879812) (lf 15772057652) (lf 11543879812) (lf 11543879812)) (lf 8254890043) (lf 53332690034775) (lf 3490079)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 112713432342661) (lf 66527500738633) (lf 3244363)) (node (lf 127004935774343) (lf 1925339) (lf 140203773255855) (lf 3506553))) (node (node (node (lf 4630618117) (lf 13423108168) (lf 4630618117) (lf 4630618117)) (lf 11216124826914795126800) (lf 118761685827734) (lf 17114579134)) (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 68723570745373) (lf 6510338141) (lf 3260715)) (node (node (lf 10551816850382935736334) (lf 15301697636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 98531217785703672605851654) (lf 136905372803301) (lf 3178841)) (node (lf 792726454291169416) (lf 15906480325) (lf 1085498367919390896) (lf 3211649))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 29140480991253) (lf 136903762043081) (lf 3227907)) (node (node (lf 14295408787) (lf 1925315) (lf 14295408787) (lf 14295408787)) (lf 11732696719070832541742) (lf 130307497435301) (lf 3359031)) (node (node (lf 55528088969221) (lf 16912449643) (lf 55528088969221) (lf 55528088969221)) (lf 40136939708425) (lf 1941739) (lf 3309923)) (node (lf 1532079) (lf 16040714439) (lf 2072805) (lf 16912449552))) (node (node (node (lf 22541129293829) (lf 11275165736) (lf 22541129293829) (lf 22541129293829)) (lf 93696104730989123407855638) (lf 53332555817045) (lf 3522833)) (node (node (lf 14429642899) (lf 131954818023496) (lf 14429642899) (lf 14429642899)) (lf 680003) (lf 1071984270166769830) (lf 3178821)) (node (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 3309933)) (node (lf 12684992677) (lf 5839167571) (lf 2039929) (lf 876572)))) (node (node (node (node (lf 1335429) (lf 16643981342) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 103367511432038939215151174) (lf 8389369917)) (node (node (lf 17043571204103) (lf 139650057355316) (lf 17043571204103) (lf 17043571204103)) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3309861)) (node (node (lf 10404368998033204142098) (lf 136353804124246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8412634141899923931268) (lf 66528037642281) (lf 3342675)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 1974385) (lf 3277179))) (node (node (node (lf 78582687194285503361908741) (lf 14362632278) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132503030833321) (lf 48934106603593) (lf 8523849825)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 16980091067) (lf 106993846205060452603936802) (lf 3440943)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 118210990497927) (lf 136904835899561) (lf 3342685)) (node (lf 1044931881915957384) (lf 5436465223) (lf 974899) (lf 1335312))) (node (node (node (lf 10134560903) (lf 17046683683) (lf 10134560903) (lf 10134560903)) (lf 11363464596172608782356) (lf 16711885013) (lf 3326211)) (node (node (lf 954862087049461892) (lf 16644595832) (lf 954862087049461892) (lf 954862087049461892)) (lf 12819292335) (lf 108203214782563847118798918) (lf 3522871)) (node (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (lf 99135164195684672269221896) (lf 62129722662957) (lf 3424613)) (node (lf 3288703013) (lf 1712209) (lf 1876149) (lf 1335324))) (node (node (node (lf 11342520455) (lf 138549740404776) (lf 11342520455) (lf 11342520455)) (lf 104465886920854) (lf 68725987057749) (lf 3178773)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 1613893) (lf 66527500755045) (lf 3342661)) (node (lf 30239321546759) (lf 647245) (lf 69826438291535) (lf 3285391)) (node (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 13872496543862660726840) (lf 16912449564)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 103367511432038939215052822) (lf 139104060407996)) (node (node (lf 9961593105863934074886) (lf 116560447045686) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 104466222637210) (lf 52232641437727) (lf 3326247)) (node (node (lf 14631256219) (lf 15435874400) (lf 14631256219) (lf 14631256219)) (lf 56630151028807) (lf 128108608659657) (lf 3473749)) (node (lf 22542605918217) (lf 5167947789) (lf 111225344864161882050265136) (lf 3416479))) (node (node (node (lf 13221601413) (lf 15302156388) (lf 13221601413) (lf 13221601413)) (lf 3691421747) (lf 66526426882121) (lf 8389599345)) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (lf 1135011022429913260) (lf 55531981545509) (lf 3277107)) (node (node (lf 811043) (lf 131956831289446) (lf 811043) (lf 811043)) (lf 127007486173319) (lf 132506789159081) (lf 3375457)) (node (lf 483375) (lf 7449731143) (lf 811091) (lf 1597456))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (lf 103915996881045) (lf 6376087635) (lf 3522821)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 140200551833775) (lf 131407277777095) (lf 3178813)) (node (node (lf 125906229469349) (lf 139654620758136) (lf 125906229469349) (lf 125906229469349)) (lf 114912455614661) (lf 110016824868412175078228012) (lf 3359079)) (node (lf 7315234853) (lf 53331750363153) (lf 8121147479) (lf 548892))) (node (node (node (lf 13490004101) (lf 13087703092) (lf 13490004101) (lf 13490004101)) (lf 104465886920854) (lf 51132995575837) (lf 3162395)) (node (node (lf 1237129) (lf 14227955796) (lf 1237129) (lf 1237129)) (lf 46734143692805) (lf 62129454243913) (lf 3342663)) (node (lf 56628540137479) (lf 1695949) (lf 110621361574202983892762670) (lf 3359091)) (node (lf 3288719375) (lf 51132995510293) (lf 8389615707) (lf 12080021534)))) (node (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 122609976533143) (lf 115457101795695841518534718)) (node (node (lf 44533509398537) (lf 126456051843126) (lf 44533509398537) (lf 44533509398537)) (lf 68723570860061) (lf 140202699579599) (lf 3522857)) (node (node (lf 10478164998020038606860) (lf 16643981408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 56630687948871) (lf 132506789404841) (lf 3408215)) (node (lf 89464347826477860678582280) (lf 14832771277) (lf 132507057660081) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 1335403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691405331) (lf 66526963769417) (lf 1729451534465237088)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 34638307647519) (lf 13134568226422340206628) (lf 3424565)) (node (node (lf 29140078370853) (lf 16107044971) (lf 29140078370853) (lf 29140078370853)) (lf 8486466157489704943750) (lf 893035) (lf 3514795)) (node (lf 1417379) (lf 14027448519) (lf 2072825) (lf 15301640208))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 31339772698647) (lf 14832853147) (lf 3178761)) (node (node (lf 47832446984199) (lf 125357748158536) (lf 47832446984199) (lf 47832446984199)) (lf 1548465) (lf 130857454854342) (lf 3277119)) (node (lf 125906229436549) (lf 119311039013061) (lf 139104396091597) (lf 3506535)) (node (lf 90673421238059478307602444) (lf 132505178595529) (lf 8523800631) (lf 14362001436))) (node (node (node (lf 24740957921293) (lf 12080382004) (lf 24740957921293) (lf 24740957921293)) (lf 66524279119913) (lf 139103053717709) (lf 3490077)) (node (node (lf 1777813) (lf 138552693194836) (lf 1777813) (lf 1777813)) (lf 97926090784102505085681668) (lf 57731273269289) (lf 3457353)) (node (lf 96218610196615) (lf 1695939) (lf 140203907735759) (lf 3375481)) (node (lf 7449468967) (lf 12544182333624451366932) (lf 8255135803) (lf 14227767326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876574) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 1761367) (lf 68727732019293)) (node (node (lf 13691363460) (lf 131953475846196) (lf 13691363460) (lf 13691363460)) (lf 8254906427) (lf 53332690001999) (lf 3522847)) (node (node (lf 17044376608787) (lf 14362173526) (lf 17044376608787) (lf 17044376608787)) (lf 117111478853765) (lf 66527500738601) (lf 3293515)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 3539321))) (node (node (node (lf 2483200005) (lf 14227767331) (lf 2483200005) (lf 2483200005)) (lf 11879702697) (lf 122060220711062) (lf 140203706269886)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 11658900734477227884572) (lf 6510338129) (lf 3309867)) (node (node (lf 10551960982613777399830) (lf 15772450916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 118211393167559) (lf 132506789388489) (lf 3359067)) (node (lf 1044931881915957412) (lf 13758931085) (lf 1085498367650955440) (lf 3342721))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 33538930286629) (lf 14564384969) (lf 3252619)) (node (node (lf 12147925125) (lf 16107044931) (lf 12147925125) (lf 12147925125)) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3408183)) (node (node (lf 55528894341157) (lf 16913358972) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453641) (lf 1958123) (lf 3342691)) (node (lf 1925295) (lf 16040845519) (lf 2072789) (lf 17046683664))) (node (node (node (lf 40134925950981) (lf 15771959336) (lf 40134925950981) (lf 40134925950981)) (lf 93696104703966975552176150) (lf 68725718605909) (lf 3358995)) (node (node (lf 12282159239) (lf 136352864600136) (lf 12282159239) (lf 12282159239)) (lf 811075) (lf 130857387475110) (lf 3227973)) (node (lf 1368103) (lf 8560262138234951729288) (lf 1957999) (lf 3342701)) (node (lf 15906218149) (lf 6107603027) (lf 8121032793) (lf 1925148)))) (node (node (node (node (lf 1597573) (lf 16912449566) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 103366625961301253300994070) (lf 68726792364093)) (node (node (lf 25840603766799) (lf 12214362166) (lf 25840603766799) (lf 25840603766799)) (lf 12819341499) (lf 69825364451415) (lf 3162407)) (node (node (lf 10404369013426366930962) (lf 138552827412566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8412670172895966150788) (lf 62129453998121) (lf 3375445)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 7584211053) (lf 3309947))) (node (node (node (lf 10000343173) (lf 786467) (lf 10000343173) (lf 10000343173)) (lf 16174686381) (lf 66526426882133) (lf 8523817073)) (node (node (lf 84672462880915) (lf 14227767363) (lf 84672462880915) (lf 84672462880915)) (lf 12685058221) (lf 1876069) (lf 3457327)) (node (node (lf 303139) (lf 139653278580836) (lf 303139) (lf 303139)) (lf 127007083520135) (lf 128108474212521) (lf 3211615)) (node (lf 1044931881915941000) (lf 6376005711) (lf 1007715) (lf 12080021520))) (node (node (node (lf 11208302727) (lf 17046986878) (lf 11208302727) (lf 11208302727)) (lf 11363446580124630417428) (lf 16711885001) (lf 3350935)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 17114325175) (lf 108203214782563847118798886) (lf 3277113)) (node (node (lf 95119098552453) (lf 138554572243056) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527523827993837576) (lf 68726792429645) (lf 3457381)) (node (lf 4094042157) (lf 53331750412361) (lf 1745077) (lf 11274616860))) (node (node (node (lf 13490004103) (lf 139649252048936) (lf 13490004103) (lf 13490004103)) (lf 12752183462) (lf 53332555767837) (lf 3227925)) (node (node (lf 118209782145159) (lf 14227865684) (lf 118209782145159) (lf 118209782145159)) (lf 46734412161093) (lf 57731273498697) (lf 3162439)) (node (lf 56628540153895) (lf 745549) (lf 69826438291503) (lf 3342703)) (node (lf 1433647) (lf 1744981) (lf 16712016089) (lf 17046683676)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 122610110881991) (lf 2089087)) (node (node (lf 9961593105864873598982) (lf 117659958689846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1548349) (lf 69825364418591) (lf 3375401)) (node (node (lf 33537051025429) (lf 876640) (lf 33537051025429) (lf 33537051025429)) (lf 56630687899719) (lf 128108608659625) (lf 3490133)) (node (lf 26940786647049) (lf 7315628109) (lf 132507192107217) (lf 3441021))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 53332287332425) (lf 8389599329)) (node (node (lf 46732801122323) (lf 786499) (lf 46732801122323) (lf 46732801122323)) (lf 1564735) (lf 57731139018789) (lf 3309875)) (node (node (lf 1351843) (lf 136354877866086) (lf 1351843) (lf 1351843)) (lf 127008023044231) (lf 136904835670185) (lf 3408225)) (node (lf 876603) (lf 5302181903) (lf 811059) (lf 13422362640))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (lf 103366241058964) (lf 8255168603) (lf 3547567)) (node (node (lf 30238650327047) (lf 116561655005256) (lf 30238650327047) (lf 30238650327047)) (lf 1144019321196298414) (lf 131407277777063) (lf 3244349)) (node (node (lf 125905424130181) (lf 139654889193596) (lf 125905424130181) (lf 125905424130181)) (lf 119311039013063) (lf 139104396091621) (lf 3408231)) (node (lf 4094009357) (lf 62127843385361) (lf 8121147447) (lf 1597468))) (node (node (node (lf 110512261111941) (lf 109963242962996) (lf 110512261111941) (lf 110512261111941)) (lf 31339772813353) (lf 68725718556701) (lf 3244315)) (node (node (lf 1777815) (lf 15772319828) (lf 1777815) (lf 1777815)) (lf 55530236715013) (lf 62129454243881) (lf 3375433)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 140203907735783) (lf 3391859)) (node (lf 7449485359) (lf 12544200349672429731908) (lf 8389615675) (lf 12214255646)))) (node (node (node (node (lf 1409359877) (lf 1335363) (lf 1409359877) (lf 1409359877)) (lf 26941055115281) (lf 122060287959238) (lf 140203773386943)) (node (node (lf 10035389090457605750796) (lf 12214689846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 33538661785629) (lf 122610177982670) (lf 3162411)) (node (node (lf 10478164998020038557708) (lf 16912449632) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 56630151012359) (lf 136904835915977) (lf 3473751)) (node (lf 89464347826477860678565896) (lf 15906513101) (lf 1085498367919587536) (lf 3359103))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 92484965266054652776169490) (lf 12691792317210438565960) (lf 3162371)) (node (node (lf 46732801122309) (lf 15435874371) (lf 46732801122309) (lf 46732801122309)) (lf 69823216672815) (lf 13134550210374361710628) (lf 3473717)) (node (node (lf 55528357437477) (lf 16108052592) (lf 55528357437477) (lf 55528357437477)) (lf 1646665) (lf 909419) (lf 3539297)) (node (lf 1532077) (lf 14966989007) (lf 2040037) (lf 15435874320))) (node (node (node (lf 22541129293831) (lf 11275075624) (lf 22541129293831) (lf 22541129293831)) (lf 34638307581975) (lf 14967070875) (lf 3178765)) (node (node (lf 10256632915856606773254) (lf 126457259802696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12752224432) (lf 130857454854310) (lf 3326271)) (node (lf 6641602578041397330052) (lf 114912455598217) (lf 139104396091565) (lf 3539303)) (node (lf 11879686309) (lf 132505178579145) (lf 7986798679) (lf 786460))) (node (node (node (lf 42333143965709) (lf 125356405981236) (lf 42333143965709) (lf 42333143965709)) (lf 1405154423445291048) (lf 121510666338508) (lf 3522845)) (node (node (lf 14563844233) (lf 139652204838996) (lf 14563844233) (lf 14563844233)) (lf 97926681079912863791333380) (lf 66528037642341) (lf 3490121)) (node (lf 127005338443943) (lf 1794255) (lf 140203907735727) (lf 3408249)) (node (lf 4228243471) (lf 12544200348022960848916) (lf 114248139091603012690067514) (lf 14362001438))))) (node (node (node (node (node (lf 1106053) (lf 1925150) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 48934106488855) (lf 68727731888189)) (node (node (lf 13691617421) (lf 136351522422836) (lf 13691617421) (lf 13691617421)) (lf 3959840795) (lf 69825498701911) (lf 3178789)) (node (node (lf 32437673631771) (lf 15772336214) (lf 32437673631771) (lf 32437673631771)) (lf 125907571875973) (lf 57731139051561) (lf 3342667)) (node (lf 127005338427527) (lf 1679437) (lf 9372026984762365821102) (lf 3187075))) (node (node (node (lf 4630683653) (lf 14228414548) (lf 4630683653) (lf 4630683653)) (lf 16174686383) (lf 1777753) (lf 8523849849)) (node (node (lf 3422740499) (lf 139650191573046) (lf 3422740499) (lf 3422740499)) (lf 11658900734476825231388) (lf 12986944728738600517712) (lf 3326251)) (node (node (lf 10551960982613777399822) (lf 131956697071716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 113812943986823) (lf 132506789388457) (lf 3178845)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 1085497268139327664) (lf 229392))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 33538661720085) (lf 16711885015) (lf 3260675)) (node (node (lf 14295408773) (lf 16107724912) (lf 14295408773) (lf 14295408773)) (lf 12819325111) (lf 1892455) (lf 3473719)) (node (node (lf 55528894275589) (lf 17046683755) (lf 55528894275589) (lf 55528894275589)) (lf 48933166948361) (lf 1941613) (lf 3375461)) (node (lf 1053944579064430754) (lf 14966972559) (lf 2072757) (lf 245788))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 93696104730989123407757334) (lf 51133398294557) (lf 3490067)) (node (node (lf 14429642887) (lf 138551887888456) (lf 14429642887) (lf 14429642887)) (lf 1614019) (lf 1908841) (lf 3260741)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 62129856897103) (lf 3211631)) (node (lf 12684992653) (lf 5704933395) (lf 8121032761) (lf 16107044892)))) (node (node (node (node (lf 1204359) (lf 17046683678) (lf 1204359) (lf 1204359)) (lf 12819226767) (lf 103367511432038939215151126) (lf 14020088513050138345532)) (node (node (lf 43432789811215) (lf 13087719478) (lf 43432789811215) (lf 43432789811215)) (lf 12685107355) (lf 52232909938719) (lf 3211559)) (node (node (lf 12483518610) (lf 139652339056726) (lf 12483518610) (lf 12483518610)) (lf 1630279) (lf 66527500509225) (lf 3391829)) (node (lf 1384489) (lf 6241755205) (lf 62129856946225) (lf 3342715))) (node (node (node (lf 11074084997) (lf 1335392) (lf 11074084997) (lf 11074084997)) (lf 16174686377) (lf 53332287348809) (lf 8523817057)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 59930162520133) (lf 3522863)) (node (node (lf 319523) (lf 15435915366) (lf 319523) (lf 319523)) (lf 127008023109831) (lf 136905372803273) (lf 3318163)) (node (lf 385069) (lf 7449747535) (lf 1007699) (lf 12214255632))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 11363464594523139899412) (lf 6376104027) (lf 3416479)) (node (node (lf 30238650327059) (lf 16913031292) (lf 30238650327059) (lf 30238650327059)) (lf 17114325167) (lf 108203214755541699262988326) (lf 3359035)) (node (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485877768) (lf 68726792429613) (lf 3506533)) (node (lf 7315267629) (lf 53331750395921) (lf 8523817079) (lf 12080021532))) (node (node (node (lf 110512261111943) (lf 100067638165556) (lf 110512261111943) (lf 110512261111943)) (lf 12752183446) (lf 68725987057693) (lf 3211543)) (node (node (lf 963870385950048390) (lf 125358553464916) (lf 963870385950048390) (lf 963870385950048390)) (lf 55530505183301) (lf 57731273498665) (lf 3211591)) (node (lf 56627600613383) (lf 745551) (lf 110620845065368920025317422) (lf 3457393)) (node (lf 3288719399) (lf 48933972369477) (lf 16712007896) (lf 1335326)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 122610110881943) (lf 69827243532351)) (node (node (lf 13825597574) (lf 12214599734) (lf 13825597574) (lf 13825597574)) (lf 33539064504349) (lf 105785658228184424664121374) (lf 3408169)) (node (node (lf 51131384569883) (lf 1925216) (lf 51131384569883) (lf 51131384569883)) (lf 47833655336967) (lf 136905372803303) (lf 3539285)) (node (lf 89464347826477860678582308) (lf 7315496973) (lf 132507192074417) (lf 3473789))) (node (node (node (lf 13221666949) (lf 15436374118) (lf 13221666949) (lf 13221666949)) (lf 3557187603) (lf 66526963769429) (lf 8389533793)) (node (node (lf 29139004465157) (lf 1597536) (lf 29139004465157) (lf 29139004465157)) (lf 34638576148511) (lf 59930162274341) (lf 3375413)) (node (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 7896134315035445444742) (lf 9150666052579048063176) (lf 3440993)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 679987) (lf 14362001424))) (node (node (node (lf 13356032135) (lf 109962437656616) (lf 13356032135) (lf 13356032135)) (lf 1499191) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 47830836371463) (lf 117661166649416) (lf 47830836371463) (lf 47830836371463)) (lf 1564861) (lf 128108608413863) (lf 3326269)) (node (lf 99517413499013) (lf 119310502125705) (lf 132507057823949) (lf 3424615)) (node (lf 7315365933) (lf 62128917192721) (lf 8523800679) (lf 13422362652))) (node (node (node (lf 13490266249) (lf 116560312827956) (lf 13490266249) (lf 13490266249)) (lf 66524279136309) (lf 105181121531399715726917660) (lf 3277083)) (node (node (lf 14563860617) (lf 131955623329876) (lf 14563860617) (lf 14563860617)) (lf 55531042086981) (lf 66527500755017) (lf 3408201)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 132507192058063) (lf 3539315)) (node (lf 4228243495) (lf 102762089264516544363790356) (lf 8523833435) (lf 548894)))) (node (node (node (node (lf 4630585349) (lf 1597603) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 999917878962077846) (lf 17114710238)) (node (node (lf 1204243) (lf 15772074038) (lf 1204243) (lf 1204243)) (lf 68723570810925) (lf 139652943790286) (lf 3195179)) (node (node (lf 34636696870935) (lf 17046683744) (lf 34636696870935) (lf 34636696870935)) (lf 56630687883271) (lf 136904835915945) (lf 3490135)) (node (lf 128104447402149) (lf 14027432077) (lf 1085498367919587504) (lf 3383707))) (node (node (node (lf 1543577607) (lf 16107044899) (lf 1543577607) (lf 1543577607)) (lf 1482805) (lf 119311441764553) (lf 3187075)) (node (node (lf 10182836931262867980292) (lf 15436636262) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 69823216672799) (lf 13134568224772871192612) (lf 3506485)) (node (node (lf 29139809902597) (lf 16643981419) (lf 29139809902597) (lf 29139809902597)) (lf 44535120453701) (lf 876643) (lf 3162467)) (node (lf 1925293) (lf 16040730831) (lf 2040021) (lf 16107044880))) (node (node (node (lf 40133315338247) (lf 125355600674856) (lf 40133315338247) (lf 40133315338247)) (lf 93694038668630720082395158) (lf 122060556427418) (lf 3211535)) (node (node (lf 10256777031044682629126) (lf 13422649416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 565315) (lf 1071984270166769830) (lf 3350935)) (node (lf 8412490009117514285188) (lf 8560262142083443769540) (lf 132507057627309) (lf 3178861)) (node (lf 12685025453) (lf 114912791199944) (lf 7986798647) (lf 15301640220))) (node (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1531963) (lf 138553297944780) (lf 3359007)) (node (node (lf 1777801) (lf 14362083414) (lf 1777801) (lf 1777801)) (lf 117111747322053) (lf 62129454227529) (lf 3162443)) (node (lf 100616656707719) (lf 1925327) (lf 140203773452495) (lf 3449251)) (node (lf 7449600047) (lf 12544200349672429617172) (lf 2072701) (lf 786462))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23522fec5410bf9 0x102a4abc43b086e 0x102a4acc315085e 0x22824adc31b090a) (w 0x23b24aec89b09e2 0x23fa4afc8eb0862 0x257e4af8437085a 0x71a4b0c3e3081d)) (q (w 0x1d224b1c2c9059e 0x16a420649658f26 0x126c20e440d8826 0x259e3cf87188827) (w 0x25a626785b504c9 0x1e424b5c79f0d85 0x59c13047918f26 0x1a840a481b7057a))) (q (q (w 0x190c31f86450d0e 0x1a1e2ed80050c7a 0x25b62d585b7081d 0x3644b7c23304c5) (w 0xf8c21583f892e3 0x1e763cf879c92e7 0x2214444855510f9 0x25de2e3895092eb)) (q (w 0x12a426549798b82 0x112c22688d492f7 0x25fe22688d892fb 0x1e7c38649819236) (w 0x1dfc33c49838e32 0x260c1fd49858d76 0xf8c216840b130f 0x195c3b985b89313)))) (q (q (q (w 0x236422488ec8ee7 0x1aee3bf86ba9317 0x263646c844511fd 0x1c724c7c32b00b1) (w 0x1ada4c8c7590ee2 0x18824c9c26112d6 0x265e16689958aea 0x12f24ccc5350bdd)) (q (w 0x1e4c387499b8b66 0xfdc4cfc735133b 0xfde1f18429094e 0x9324d0c733094d) (w 0x261412749a384ee 0x1cec39c4985823a 0x269619484228e73 0x129a4d3c77f0e21))) (q (q (w 0x10dc1ff899f933e 0x26262e989889353 0x3724d5c4eb1221 0x8a40e340dd8cde) (w 0x21d422688868cdf 0x23d44b188fc935b 0x7e413049af904e 0x1b0c13041fd83fa)) (q (w 0x268e11989a28d87 0x26c62e085bb1111 0x26ce44380c911f1 0x19ea4dac5550c25) (w 0x171447c46518ca2 0x21da4dbc5bb0cf7 0x26ee2e389b98b8a 0xdc4352872f0e09))))) (q (q (q (q (w 0x16ec44349bd836e 0x5fc13849bf8b8e 0x23942e088749383 0x271611782dc9387) (w 0x167a4e3c32b0031 0x1a9a4e4c5550afa 0x268a353c1b70c9a 0x1df24c9c2771326)) (q (w 0x1faa4e5c6b90f26 0x273e3e789cd8b8e 0x264e11985d51325 0x12f24e8c17f04d5) (w 0x17644a949d38b6a 0xd941cc836693ab 0x27660ee81c693af 0x624edc7930d71))) (q (q (w 0x1afa465c8451196 0x9344eec7150e76 0x242a4f0c3fb13bf 0x235a4f1c445089a) (w 0x278e4f188e5088e 0x27963a687710e25 0x9aa4f3c4bd07f6 0xb440e349e982f2)) (q (w 0x93c2db83fc93d7 0x27be39d871493db 0x6b24e3c2e9138d 0x4dc0d449f1845e) (w 0x151c30949f3826a 0x27de4ce877c93eb 0x1d1c4fcc79f0ea5 0x6da4fec4cf13f7)))) (q (q (q (w 0x60c0d546a58d4a 0xf0c2c449ff8a42 0x280e1d1859c9403 0x6b2502c22b0359) (w 0x169a503c2290296 0x1b12504c55d0456 0x8cc35c82630c9e 0x1ae62ea89a304ee)) (q (w 0x206a505c46f0239 0x167a506c13704e2 0x14cc0d68a0f83ca 0x14cc11781aa9423) (w 0x28563bf87949427 0x285e473843511f5 0x286643a843510ed 0x286e42b843510b1))) (q (q (w 0x287626b84270bdd 0x1be250fc5b70495 0x288639b86f98efe 0x1a84511c7790c85) (w 0x288c3814a25800a 0x922511c371000a 0x1de43814a278466 0x28ae243840a9453)) (q (w 0x1e4c37b4a2d8bb2 0x8cc1304a2f8e1e 0x28ce0a084bc9463 0x1bfa325c64d0c95) (w 0x19361b8865d0f0e 0x1d241fa85b30971 0x1c7a327c64f0e1e 0x1d26364871f8e76)))))) (q (q (q (q (q (w 0x140451ac141032d 0x11b405d83f8946f 0x50428384bc9473 0xf8c2f0840a9477) (w 0x16940f0859c947b 0x17bc20a861e947f 0x25c62f089709483 0x28fe2ce8a3f0ac5)) (q (w 0x1bf23a4c74904c9 0x151c2cf46fd8e76 0x291617883f49487 0x123cac9a70f29) (w 0x1b0a321c6450c86 0x28bc1a546458cae 0x260c515434b87fe 0x195e1f185d907f2))) (q (q (w 0x1b0e105820505b9 0xfe24d3c3df0b39 0x1672515c24d0b6e 0xe742b14a2f8796) (w 0x21f2523c59f0b4a 0x2242524c87505e2 0x1a6a525c89905e2 0x1954365469b8caa)) (q (w 0x29360be81c68d97 0x236a32ac6550d81 0x6da360c2f905e6 0x1a840db4a25944a) (w 0x293e2da82608d43 0xdc2528c507124d 0xaa40e347038e06 0x1dbe3b8876e94a7)))) (q (q (q (w 0x295617884ff0691 0xd2252bc9650ded 0x259434b4a598dfa 0x1bee3b886fa94b7) (w 0x29761e883d70f69 0x18f631f863d0009 0x104231fc7710d31 0xb3431046998e92)) (q (w 0x28b61f18a2c94bf 0x97e13385ab04bd 0x662133c23304c9 0x19ca530c1410a0e) (w 0x121c43646738f0e 0x11b432b4a6390b6 0x299622385ee8caf 0x17ba32bc0bb0cad))) (q (q (w 0x1e7c34a4a67889a 0x1a662f0869894d3 0x1c34535ca390fd5 0xf8c51687190f3e) (w 0xf04533833694db 0x243453689550c3e 0x135c02b82e9061e 0x23ec4d88a1d09b2)) (q (w 0x135c53285bb0b7e 0x29b637a8348943b 0x23f2529c2ad14a5 0x18ac4454a6f8c56) (w 0x18ac31b894e94e3 0xeec30f8a3f14e7 0xcdc1bf83730782 0x17bc2de8447089a))))) (q (q (q (q (w 0x136426b805705d2 0xcda50eca1d0bfe 0x2904226861f0782 0x15c48f82e90bde) (w 0x290650e84d909ae 0x65a53ac2eb0805 0x1e7c3a34a778d36 0x9342da84ba94f3)) (q (w 0x16941ce859e94f7 0x10442d984ca94fb 0x2a0623a897294ff 0x26f2541c47507f1) (w 0x1d2a542c1070212 0x260c1fc474b942a 0x25145294a1592c2 0x1e4c3aa4a87855e))) (q (q (w 0x15402b82709513 0x15ac2b689bc9517 0x2a362d984ce8ad7 0x9bc545820b0315) (w 0x2a3e074842304e2 0x10ac4b989830821 0x25ce1f185dd062a 0x27b2548c56514bd)) (q (w 0x27b605d82a108ea 0x183a549c6291091 0x2a561fe87958f2a 0x1d6254bc9e50971) (w 0x2a2438747598ee2 0x28360748a0c9513 0x29a43a94a8f951e 0x235429788f68ea7)))) (q (q (q (w 0x229c13a888a94d3 0x26c413a88a49533 0x9d443e4a9b8b76 0x2345424a9d9132) (w 0x22c0468a24953f 0x4940948107020a 0x188426a826c9543 0x1af44f644d5859a)) (q (w 0x135c1384aa38e26 0x9c226bc0e90846 0x1d32552c165019a 0x145c2f74aa78ee2) (w 0x16d435f824e9553 0x1d3438a8a3b0e76 0x11d405d877107ea 0x1c560a082f11546))) (q (q (w 0x10343a6c9670ef5 0x2ab6166826c9557 0xb6016802f04a9 0x2372557c6271291) (w 0x1c62558c50f09f2 0xbc420884bd14f2 0x227a38cc4a9062a 0x276253cc94104f2)) (q (w 0x13c27049d9840e 0xf561ea83509567 0x1255ac2090c41 0x1ec542464b8c96) (w 0xa8c55bc119023a 0x494047808d150a 0x1a0633c86810252 0x249a55cc06706a1))))))) (q (q (q (q (q (q (w 0x202255dc50b0a0a 0x62a55ec8a101b2 0x1884136857d0aea 0x102c0908118957f) (w 0x1e4c3bf871b0cf2 0x27aa090c70f0e22 0x159431042d385a6 0x9bc10582708cf3)) (q (w 0x1c4625484cc8e1f 0x133a4f5c2d304dd 0x177418a8ac18952 0x2b16166826e9587) (w 0x1d5a563c42b12c1 0xf8c54147578efe 0x95c506477f885a 0x2b26313888a941b))) (q (q (w 0x2b2e15882ab038d 0xaca566c0bb1505 0x28520e1c1b90386 0xc5420542b387c6) (w 0x1a163708684942b 0x2b3e443827910dd 0x2b4613d82751145 0x174c4ea4acf959e)) (q (w 0x2b4e187836093ab 0xbf41b88a290dc9 0x143c28588e29453 0x203406c88a495ab) (w 0x200c06c889a95af 0x239c178892a95b3 0x16262a2858895b7 0x161219dc2e90675)))) (q (q (q (w 0xba419c45858a8a 0xcde17483368673 0xc2a186c2e70619 0x4dc0c4430b85ce) (w 0x63609b818c8313 0x161a0c5c1370315 0x150c2b145878a8a 0x57e09a815e8ac7)) (q (w 0x5820aec13502b9 0x4d40b14161826a 0x28062a28a0082c7 0x154a4ecc13513b1) (w 0x14ec2a845538a76 0x5d609781748aa3 0x8f20bbc12f02ed 0xb8c1f5423d8262))) (q (q (w 0xbf616f82fc87d7 0xc8a190c2e10641 0x14f42b8432385c2 0xbee16f82fa8ae3) (w 0x15ba2b9c53d0ae5 0x14fc255456f8a7a 0x52609681488957 0x28b24ffc06f13fd)) (q (w 0x13b45614a2d8852 0x25662ee89589587 0x28424adc5dd12b5 0x14f42b54a118456) (w 0x2a3e12b8a8e8ad7 0x1a1a38cc5dd0e31 0x19240024687825a 0x190632080048c93))))) (q (q (q (q (w 0xaa002c6470009 0x1964024402b8ca6 0x191e33280a88093 0x2a2329c6670151) (w 0x1a740db40a98cd2 0x199634f81b68cb3 0x76a0dbc6a3036d 0x1ab410141db8d52)) (q (w 0x19a635582028ccf 0x8f2101c6af0405 0x1ad411e469d8d66 0x1a7e367828a847b) (w 0xdc2145c6d10515 0x1c041b846a38dfe 0x1aae38283708d53 0xfaa1b8c70706e1))) (q (q (w 0x1c9422b43eb8e16 0x1ab63a084aa88af 0x12aa357c7450955 0x1cfc25546b38e86) (w 0x1ad63ba85b88957 0x17f22dcc7770b71 0x1e3c2fe46cf8f16 0x17f63c685fc8da3)) (q (w 0x191a33fc79f0cfd 0x1e7c34f46478f3e 0x115e3cf84568d3f 0x1ad2145c7930515) (w 0x1dc433346b58f26 0x1a0e39d86828ccf 0x19f2329c73b0ca5 0x1b84331467d8dc2)))) (q (q (q (w 0xae370802a8cc7 0x2a2024c6e10091 0x1b840ed40a98dc2 0x80e370820283b7) (w 0x1bb2346c7870d19 0x1e1c32c46e18f0e 0x1a8e3c386a28cb3 0x1902255c7870955)) (q (w 0x1e2433246418f12 0x1aa63c486a88ccb 0x1a22336c7790cd9 0x1de434846898ef2) (w 0x1b963bc86e48d23 0x1ab2376c7790de1 0x1dac37346ad8ef2 0x163b580048dcf))) (q (q (w 0x1ba20dbc76b036d 0x1cbc32446e98e5e 0x1aae39786aa8c93 0x1a4a36ec6df0db9) (w 0x1b7c36b46938dbe 0x1b7e46180188daf 0x621bdc37b0031 0xba400c42e785ce)) (q (w 0xdd61ba801885d3 0x621c0c3810031 0x22ec00c46f190aa 0x1c0645580188dff) (w 0x62382c8af0031 0x234c00c4707919e 0x1c9646380188e17 0x62397c8b30031)))))) (q (q (q (q (q (w 0x22fc00c473b911e 0x1d0645b80188e7f 0x623a1c8730031 0x1f5400c47458f66) (w 0x5e00b83848033 0xe123b5c81f0709 0x4c1c2400d801a 0xe1641e876a8027)) (q (w 0x1aba36fc83d0dbd 0x4cc35946af8266 0x12ae09984aa8d67 0x1bc2356c1330d59) (w 0x20cc37f46f19026 0x1c0641187008dff 0x1c1a382c8270e09 0x213438547079092))) (q (q (w 0x1c9642087248e17 0x1cea397c82b0e5d 0x20dc39f473b9036 0x1d0641787408e7f) (w 0x1d123a1c8170e85 0x1f2c00c47458f56 0x195e21486568033 0x1c6238ac2a10e29)) (q (w 0x50453d471989da 0x1dc60a084c08ed7 0x25940a089d30491 0x5c465477593b6) (w 0x1dde4a0800d0026 0x1de607280e105cd 0x1e1e07280e11195 0x98a3c4c18109c1)))) (q (q (q (w 0x4844b9478b8d96 0xf8c05d82a1159a 0x58a090c475062a 0x25c23c6c1a903ba) (w 0x9ba3c7c2bf04ee 0x26f23c9cabf01ca 0x12f429d81cf0722 0x15d42cf479f8976)) (q (w 0xba41b247ab8a36 0x1ece07080e50ef2 0x1f5644284fd10f9 0x207e47485031259) (w 0x20f627e850911b5 0x21562e9842d12c1 0x21ce27584fd1265 0x223e495850311cd))) (q (q (w 0x191e11b81050c8d 0x6a413682d113b1 0xb460c0851b0356 0x48621585dd0241) (w 0x23c0928a9f0251 0x3843a148ab8252 0x60426e48af81ca 0x22de37182fa9167)) (q (w 0x22ee1f383e51445 0x289245fc62b12a5 0x42a461c16902de 0x5b438840a5814a) (w 0x1594240861e918f 0x4bc0968196919f 0x274e11d826291a7 0xfd24ecc63f0f01))))) (q (q (q (q (w 0x11844fa4a2388c6 0x1fd4166880e94f7 0x2b7624c8776953f 0x133a044c3a50111) (w 0xc9420943a582da 0x2b860b5826495bf 0x4b409984bb1061 0x2b962a484b895c7)) (q (w 0xb7c17288b9119a 0xb140db86da95cf 0x116423f41b78502 0xb8c16f83f48db7) (w 0x1a8c3af855095d3 0x19643584aeb8a76 0x9c26042238446 0x2bb6194841c8d63))) (q (q (w 0x1baa577c1cf0aa1 0xb7c01382fb0c96 0x2bce2ba861e95e3 0x188a57ac53f0975) (w 0x16d42674af7859a 0x7c40f7825e95f3 0x2bf60f8826095f7 0x2bfe2a682f70c9d)) (q (w 0x1c42580c045099d 0x1e02581c1f503de 0x12a42f584bb154e 0x10c5804b058ba2) (w 0x2c1e14282c49603 0x12e2584c5750b49 0x4340934b0b8952 0x1ac60a186b0961b)))) (q (q (q (w 0x1302587c2cd05b9 0x1d92588c38f072a 0x1a9e29d8aef0d4e 0x12e2589c5c71285) (w 0xca426d4b15872a 0x15d458cc519162f 0x17442548b009637 0x2b062e88ac0963b)) (q (w 0xb9a57ac53b15e9 0x940cc42e78072 0x2c8601c830c963f 0x1e0a591c5d10e21) (w 0x21245434b258dfa 0x15d42714a87855e 0xb9e09a82e6964f 0x2ca629d853f0971))) (q (q (w 0x17ac595c7590f01 0x9ce0b28272965b 0x1cba597c01705d1 0x241c00b800d0026) (w 0x2cce16582dc9663 0xd8259ac57509b5 0x12c3bb83dd05fe 0x2b7c20e84230932)) (q (w 0xf941fa4b378656 0x1a0e34181289673 0x188a59dc5df118d 0x1d4c0cd4b3d92c6) (w 0x12ec2d6860e967f 0x25940e781cb039a 0x258c31041cb8f22 0x6625a1c22d1683)))))))) (q (q (q (q (q (q (q (w 0x12a40b684bd14b6 0x231c1d984ce94b7 0x5b42ef84a909de 0x14642ba8a7c918f) (w 0x129a5a2c5751686 0xca41b34b478796 0x1b2c3ae4b498a32 0x288a5a6c2611697)) (q (w 0x191434a4a2387ca 0x5b459f84ce8c8b 0x2cfe27784a90bbe 0x71a528c50d14a1) (w 0x25225a7c22d044e 0x129a5a8c5450c3e 0xcac5974b538e6a 0x177c1d24b2f864a))) (q (q (w 0x5c009872496ab 0xc341b24b57927a 0x8340c44b5993ae 0x2cfa5adc4e109b6) (w 0xc41af4b3f842e 0xc341af4b5d86ce 0x187c108858496bf 0x3b420f4b618c46)) (q (w 0x15f43104b638656 0xbbc2a684b896cb 0x2d9e57488ac85df 0x2da63a789ef07e9) (w 0x132a5b5c17304c9 0xd221d7c3af0756 0x1d9c2b84b6d861e 0x2dc60bc826c96df)))) (q (q (q (w 0xc7618e8173099d 0x136a5b9c4990839 0xc725bac5750a32 0x290426e431d8bbe) (w 0xce2520c61509b6 0x219a5bbc4d30786 0x7841184b798c6e 0x16cc54a42318c26)) (q (w 0x16bc3074a958b5a 0x2a9c4f7879707fa 0xff23cbc4b90e9e 0x16bc3a78b7b93de) (w 0x2df654a860f0972 0xd325bfc5751685 0x13c19c4b8185e2 0x2ace0268ab29707))) (q (q (w 0x93a5c2c5570b4d 0x96c2674b878caa 0x2e2e07484209713 0x2e3642f84fd10cd) (w 0x21a431a85c510d5 0x2e4642e8b8f8b7e 0x15c10684d90315 0x21b43c988669727)) (q (w 0x204c3178639172b 0x18ac5ca4b9790ba 0x204c2dd886b0c6e 0x394106818a972b) (w 0x17bc137826d09aa 0x2e5443444d594be 0x21aa5cac85d172e 0x21b442e85bb0c56))))) (q (q (q (q (w 0x21a25cbcb95059a 0xb344368b970c5e 0x108a5cac85d172a 0x28e43e64b9781d2) (w 0x103c38d8b99933a 0x17843f880d90912 0x217442d83e30852 0x2e544288b9110b2)) (q (w 0x134e26985849737 0x10725cec62b10d9 0x129624084a516da 0xf4c1e6864d00fd) (w 0x51408484a5094e 0x282c08c82ef028e 0x1bec5538735049e 0x1c4c4ce86550cfa))) (q (q (w 0xbc425483ff0e2e 0x145c42b8a1b10c2 0x8cc43188530a5e 0x216405d84e708d6) (w 0x16f442f8b790542 0x21ac2f787cd0fe2 0x9dc4348b9b0b76 0x21745c88b9510a2)) (q (w 0x286e1e08338894b 0xc4c2654b6d8842 0x171c43545678ace 0x17044348b918c6a) (w 0x2e6e06c8854972b 0x2e7e42b84f710c1 0x21742528b95109d 0x2e8631a8868894b)))) (q (q (q (w 0x2e8e31e86e305f9 0x11344348b9110b9 0xb343c94ba5894a 0x18e443688670f27) (w 0x21445d3c8130c5e 0x21a45d2884f04ee 0x2e96252885d089a 0x2ea6166863110d9)) (q (w 0x112c5d5cba710d1 0x2e9e5d3885c975b 0x129c240862314c5 0x213c51c899d0e6a) (w 0x111c42d83e30b8e 0x21642368ba710d2 0x109c3e68ba9175a 0x2e9442b83d1094a))) (q (q (w 0x12043114a6390ba 0x298c31b886a974b 0x12243f84a6390ba 0x204c3c94ba790b6) (w 0x16ec4354793973a 0x25623c9c7931753 0x1e4c5d54a8d951a 0x1e4e42e8a6310ce)) (q (w 0x21a413b8b91109d 0x2144252885d088e 0x298e42e8ba70f26 0xaca5c8c50910cd) (w 0x2ec1594ba781b2 0x216406c846d1757 0x21a4223844b10b6 0x1294213885d04ee)))))) (q (q (q (q (q (w 0x1f34531879310a2 0x111c42d4a638fe2 0x2eb62ea85e110d2 0x21723f8c0d90fe1) (w 0x298c4274b95972a 0x1e4c4288bad172a 0x287426e44a5894a 0x260c522479389b6)) (q (w 0xf142c24a6392b2 0x2eb618a840c972b 0x62a5d7c1851559 0x74c5754bb180a6) (w 0x10344c884ca83a7 0x2b962548ae49767 0x4625dac5d90565 0x27e453f41038206))) (q (q (w 0x8140c54a7f92ce 0x10d417883fe976f 0x12a427484ba9773 0x113c22983f89777) (w 0x4bc098826088a7 0x2efe4b5877a977b 0x92a5e0c46b15d1 0x2ec51c89dd93ba)) (q (w 0x15f43124bc3886e 0x2f1e28284bc978b 0x1ec25e4c0bb0495 0xa3c08947b187a6) (w 0x2f3624084209797 0x18d45e7c5c51199 0x18d44664bd1916a 0x5045e34bd3916a)))) (q (q (q (w 0x1f4a5e3c2e505be 0x1dc0804bd588da 0x10dc2368b6697af 0x2d9e45688b50fa6) (w 0xe9617282e10749 0x10dc31a8bcf1159 0x2d745af4bcf8bd6 0x18d42e188cc96bf)) (q (w 0x1e2e3c5872097b3 0x22c438689671459 0xb84213844707ea 0x1d42516c2df05c6) (w 0x19543a84bdb94ee 0x10841e0842297bb 0x2f86197841297bf 0xe962ef84fb0749))) (q (q (w 0x22e2148c2910c45 0x10825f1c4ed0b7a 0x108a5f2c41d00aa 0x108a5f3c0530886) (w 0x18dc4664be980a6 0x28f44c18bc097d7 0x16ec45688cd0852 0x2b9a5f6c2e10b7e)) (q (w 0x231438984ff154e 0x233445c85751782 0x2fbe2dd85bd1482 0x28f41a484a107e9) (w 0x1d3c4b386fd13de 0xb8451d85070e8e 0x128617282df05c6 0x13fc1a48a5715cd))))) (q (q (q (q (w 0x28f616f82e11172 0xd2252bc4e70bdd 0x1ec616f82e10f62 0x21c25f8c06b0355) (w 0x2f545744bf38b8e 0x18bc4684ae9933a 0x2fd627588bc97ab 0x1f4c11982771785)) (q (w 0xb8c14a82af10e2 0x102c2408b3c97ef 0x2344574855d0e36 0xb8431c862f118a) (w 0x10c417188c1103a 0x143c2f54ae98c26 0x2fee2bd862497f3 0x169a5fec2330495))) (q (q (w 0x3040564bff845e 0x14142f54c0181c6 0x17aa601c5d504f2 0xefc3124c05885a) (w 0x1cc1b04c07877a 0x138e19484e29813 0x145c45483a51179 0x14c42f743a58a5e)) (q (w 0x22d42dd8bea9817 0x2d6c5f384e097d7 0x299a5f3c51d0652 0x2fac4628a678a5e) (w 0x28ec2e08870981b 0x22e41d2875512ca 0x17bc298852310a6 0x231444682e505be)))) (q (q (q (w 0xe9660688a917d6 0x16f443884a11171 0x22a445a888d0b82 0x111c4588427181a) (w 0x12861d2844b115a 0x1bec45e8be30f61 0x2f04468871317de 0x16ec5f688cd090e)) (q (w 0x22a425088530a62 0x22c422588ad181a 0x22d45f588c5088e 0xe9644683a5084e) (w 0x14e2250c3db0b49 0x2f444644539831e 0x2fd42f547b1874a 0x21c42ae82770f56))) (q (q (w 0x8bc16e85c712c6 0x170c45c8c0310a6 0x22342ea88c1103a 0x10dc1fa899d0efa) (w 0xb8c23087b1115a 0x234431c88c505be 0x22d431a88cd0c5e 0x23345fb83a51192)) (q (w 0x232445a888d0c6a 0x1ec63d888ad074a 0x2f461d28bd31191 0x2ba45e9c5c51159) (w 0x2f443d8888d0baa 0x2ba61d288c9116a 0xb9416f84eb0971 0x2fae1678b6497c7))))))) (q (q (q (q (q (q (w 0x23445748bed9596 0x207431c862f118a 0xe9446488b51182 0x166c0d64ae997a2) (w 0x22a403b84451692 0x139c27e8503118a 0x12e442988bd0272 0x25945e38be3097e)) (q (w 0x2ba445882e505be 0x12fe2a383a51192 0x20743178b4111a1 0xe9446488b51182) (w 0x166c2ba8bd48b37 0x23245e888b50aba 0x18e445a459b874a 0x2f3a574c3a51192))) (q (q (w 0x23142cd88bd09d6 0x22d425f877d15d2 0x232444682770baa 0x2fb446844bf874a) (w 0x230440e862f0c26 0x1ec41d288c9116a 0x2f0c5e9459b97a2 0xb8c30982950fa6)) (q (w 0x8cc5e887b1116a 0xe94464888d04ee 0x2f4445c8bf3097e 0x23142aa859a897f) (w 0xe9446488b50c72 0x22d21d2c4bf17a2 0x6040d444bf97b2 0x1ec616688d08b37)))) (q (q (q (w 0x12fe2de84bf1191 0x28f23fbc4890fed 0x223621483d10b76 0x233457389e51781) (w 0x113452b84290b76 0x22b2446c88d1152 0x12fc44688b98b7e 0x12fc31c88c8897f)) (q (w 0x223603b8a12897f 0x1fde4b387f70815 0x10c42e982e305c2 0x23342e28b669183) (w 0x2306460870d0c6a 0x22b45e085bb1199 0x1ad24f2c70d0b7e 0x1fdc4f246b58486))) (q (q (w 0xb862ee82e305c2 0x26623fbc4291171 0x1fdc17048b9889a 0x279655488bc85c3) (w 0x11ac5168bef11a1 0x113445485bb119a 0x145c2df88ad13ca 0x23243fb82e1117a)) (q (w 0xb8625f88c51182 0x1ec225fc2cd04d5 0x9bc3d8c3a50c5e 0xb8445883a501d2) (w 0x22a6074826e8fef 0x26640c548ad874a 0xf045458a1d0672 0x111c07484210846))))) (q (q (q (q (w 0x2324456820b074a 0x9c417088b10fee 0xb8445883a501d2 0x60413842e1916a) (w 0x22b60278b968fef 0x992458c377093d 0x5c38248bd92da 0x230647a8013001a)) (q (w 0x19ba2c3c2090b0d 0x64c1a6466f844a 0xdc21a6cac3062a 0x26f2468c395089e) (w 0x5d24f2c2b9057a 0x5d626584cf03f6 0x192a2b3c4f30acd 0x24ca516c0b5017a))) (q (q (w 0x188251ec4f70a12 0x25b41314a5785a6 0x24f40068b5695cf 0x2d0628a878895d3) (w 0x1a2406d8ae10291 0x2d2635286a10c92 0x259c13280470821 0x36c3c2877b0d96)) (q (w 0x2d9e1d5832296af 0x1c625e0c0e91031 0x2644206471987c6 0x2dc24c8c3151586) (w 0x3d45624b718596 0x135e26b8a8e9787 0x12f25e3c0ed1381 0x4cc0968bcf85e2)))) (q (q (q (w 0x2f4e31a882c97a3 0x2f662e08bd59086 0x211a5f1c62f1095 0x234a5eccbd90b8e) (w 0x12043124bed8442 0x614165826c97df 0xca45608834830b 0x20925f9c12f061e)) (q (w 0x52c0d24bf58b7e 0x2fbe2b28bee97ef 0x2b8a606c9d90331 0x291a571c8310a92) (w 0xf0c19b4c0f8aea 0x15ec2504c1189ba 0x2f4c2df88428943 0x18dc4164c13904a))) (q (q (w 0x29062ba8a40982b 0x2b0c2f888351096 0x291438689f90ee6 0x16f422688311042) (w 0x4cc098812f0bde 0x304c214846b07c6 0x4ce4168c15107e 0x20d456189fb17a1)) (q (w 0x148c28b88211062 0x4be273812f0a5e 0x4cc0978c15107d 0x9dc2f5412f9826) (w 0x210a609c42d0267 0x1f22097cbd3025e 0x1f225e9c24d0176 0x2f6440a882d1472)))))) (q (q (q (q (q (w 0x92260bc3e3085a 0x210a60cc7850caa 0x4c45e94c17982e 0x2f4e5ec8815025a) (w 0x8bc60dc29505b9 0x212c41f824f059a 0x1f2431786390176 0x9dc4088819105a)) (q (w 0x4b40988bd304f6 0x307632a8bd9102a 0x305e4218c170e2e 0x307e4108bd11061) (w 0x4bc42385bb182d 0xad410b8c1a982f 0x19545de88d30492 0x4b409886cb0d36))) (q (q (w 0x4c65ec881504ea 0x1ea2469c0af14e9 0x15f456547a997da 0x305c2e2882494eb) (w 0x210a097c12f108e 0x2ef609785d30b76 0x2ef65de8c15108d 0x20645de8997107d)) (q (w 0x212c2ee88350bc2 0x2902097c12f0bb2 0x141c5e8484b8a2e 0x20a42988a649483) (w 0x29944144bbd825e 0x177c0984bed825e 0x20642238a8e8263 0x20d452087510262)))) (q (q (q (w 0x14bc28b88311042 0x20a45f684e70a46 0x2fd45de8811025e 0x14ac29a8c1e8263) (w 0x14ae2df882509ce 0x4c441f84ff17a1 0x20c441085bf104a 0x20a42f785bd0886)) (q (w 0x1af4553852b025e 0x211c2808ae28887 0x20fc2de85bb1062 0x204435e8aa70262) (w 0x27b43e444438886 0x4b429a882105e2 0x16fc4128bd9102a 0x1d3c4f788310886))) (q (q (w 0x4c441f85bd15c6 0x4b62dd884709ce 0x135c40c82750f51 0x1d4434d812d1022) (w 0x16ec2de884715c6 0x20fc0978829088e 0x139c5ec88150262 0x2f4c412412d97da)) (q (w 0x140c5e841318b8a 0x2f02221c12d1086 0x2fcc2f584230baa 0x4b4421812f1052) (w 0x20d458d8be289af 0x135c27e84eb107e 0x210c0978829086e 0x110c410882d025a))))) (q (q (q (q (w 0x276c4fc8aa70efa 0x20c409886b70d7a 0x4c62e288250b86 0x284441f86391059) (w 0xce450081c700ee 0xf040c08179058e 0x108c138826f158a 0x20645e380e90842)) (q (w 0x4c413d82771022 0x2f6440a88390256 0x4b4421812f1052 0x4c614a8a7a8257) (w 0x16221e0c0e31349 0x135e2cf85a7077e 0x20c42218c1d0ea1 0x209409688430b86))) (q (q (w 0x4ac22288210882 0x2692095c12f1052 0x4ac423412f888a 0x4ac0968bd48257) (w 0x4b617286b28257 0x1aba221c2e50d59 0xb94255452b85ca 0xf0622283c085cb)) (q (w 0x2c8a255c4eb1581 0x13ac58e46ad89d6 0x1ace2e98c048d5f 0x191a3d4c53b11a1) (w 0x13ac58246478162 0x1c6621587188f93 0xaca408c43f166d 0x177453f48158ba6)))) (q (q (q (w 0x20862f08b569033 0x22f2412c4ef14b5 0x13bc59d48298bc2 0x20c61bc8b44905b) (w 0x205241ac47115fd 0xdc5ac4815885a 0x1414490403786ca 0x11a41b8483989f2)) (q (w 0x12a4519483f88c6 0x211e5588b9e9087 0x102a35ac6b507f5 0x1c6c18a84cb119e) (w 0x4c43b848bd8eaa 0x26744b28775148a 0x140c13d85eb0efa 0x2845808a24919f))) (q (q (w 0x93412481f10502 0x19545188265032e 0x177c11986cb0d36 0x922468c12b02da) (w 0x19544688197039a 0x23460b682330d36 0x2c0c0ff8645032d 0x20b40b685df09de)) (q (w 0x2c0405086488c8b 0x93425e8265004e 0x1a544ed896512d6 0x95c1d282330d2e) (w 0x13bc0a085df0952 0x9324d2c12b02da 0x8cc32a88d1003a 0x16e2468c257074a))))))))) (q (q (q (q (q (q (q (q (w 0x192417d85f307ce 0xd0c1c8858f15de 0x12f425d879f003e 0x65c02088d10ea2) (w 0x1ba43af89a50332 0x95c1d286a50cb2 0x5b427784cf118e 0x8cc32284a90bbe)) (q (w 0x4ac416853d0282 0x17ec1f485b88c8b 0xbec45d85b887d3 0x1c0c57586e50bea) (w 0x22da17dc12b0722 0xfa42dc863d07ca 0x73c32282fb0bf6 0x12ec1a183910b1e))) (q (q (w 0xe944688751097a 0x20b429e88c704ae 0x133c0cc8041032e 0x12a42ef816d09de) (w 0x14ac3b942fb8256 0x163e0a3824c87d3 0x12f22dcc12b1745 0x27e437d8aa7069a)) (q (w 0xf8c522870d0e26 0x184a1a6c4a90856 0x259c41446e58746 0x2f7425e479f92d6) (w 0x293c2664829849a 0x24d245bc1f503e2 0x132a4d2c5d30bba 0x24b24f6c4a9062a)))) (q (q (q (w 0x6a2500c9110c5e 0x2552512c06b02fe 0x14144364a338c6a 0x293e31c894e9483) (w 0x296e00780070195 0x29ee354872d092d 0x29fe2ee83150821 0x17845618b4b04c9)) (q (w 0xdc423283f49563 0x34c11d82649583 0x2b8e0fd85728477 0x4ac31e866b017d) (w 0x21543a686b28cd7 0x122c244890e8e9b 0x1ff4243880e95ff 0x18e44a647fd95fe))) (q (q (w 0x173c2ea88a695ff 0x2c7631b8950960b 0x20f4493850311c5 0x2bfe31a8afe907b) (w 0x168a591c62f12a9 0x18d45914b3787be 0x174c2ea88949677 0x228c2f0890a968b)) (q (w 0x189c48f4b45968a 0x2e7e319891896af 0x18b448c4ba38afa 0x2f06313891c977b) (w 0x238a5e3c6371295 0x19aa5e8c3d707a6 0x2ab25e9c0d301b6 0x15c20f4bd58302))))) (q (q (q (q (w 0x13c20f4bd980a6 0x36412f441f8096 0x1bcc1914be3857e 0x2a860958aa097db) (w 0x1a02542c12b1509 0x4ac55b46818256 0x15ae095856a956f 0x18f2461c12b1185)) (q (w 0x4ac002463d8256 0x19060958640800b 0x192a45dc12b1175 0x4ac321464b8256) (w 0x192609586488c87 0x22aa352c12b0d49 0x4ac35048ab8256 0x196609586588d43))) (q (q (w 0x26f2332c12b0cc9 0x4ac11149bd8256 0x2bc60958af08447 0x6da353c12b0d4d) (w 0x4ac4f241b78256 0x28b60958a2c93cb 0x1272095c12b1691 0xf2c2d34b4988b2)) (q (w 0x112c220890a97e7 0x1ac0bf81aa97eb 0x305622388ea980b 0x127a60bc44b11ed) (w 0x1924352449f88b2 0x24e04981269837 0x30562f18bf51829 0x14560c0851509b9)))) (q (q (q (w 0x3076480814110b5 0x307e47383d30f85 0x149c47283d11295 0x8045864c218a5a) (w 0x192432186a50cea 0x196e31e865a961b 0x1a2e0a486490d15 0x5c00680130e81)) (q (w 0xf742ce4c23922e 0x192c1b84c258ab6 0xf341888348984f 0x93c2588a949853) (w 0x1c3432a87730963 0x12c21fec3fd0e2e 0x9ec5fc44b18b6a 0x9942da84cc97f3))) (q (q (w 0x1e143bd86cb13f2 0x30b62aa85a69857 0x932372c3a10dc9 0x17540994c2f8282) (w 0x29d653a86208267 0x30c60d5802f0349 0x137c526c1371499 0x2f6420f898e9867)) (q (w 0x28b4295441f81ce 0x3724c7c315062e 0xcd427040dd8c82 0x2843354c358306) (w 0x12142418702986f 0x30ee1768c269873 0xc1406384490805 0x30fe31b8944987b)))))) (q (q (q (q (q (w 0x1df432a899d1455 0x13c19b4a2b8f0a 0x310e28884dc9883 0x311626e805709b5) (w 0x311e38186ed0645 0x300c13c8a770f09 0x3126074827094ef 0xe0c1bf849d16a1)) (q (w 0x17ac4ec819a96a3 0x312e2e2894493b3 0xa8423a85490f2d 0x31360b68a308f2f) (w 0x111c611863116a1 0x2d461c1837f06f2 0x308a627c639122d 0x15144d34c518c72))) (q (q (w 0x24f42a1837f06f2 0x2aba4d3c44d16a2 0x170c4a285450c42 0x249416c85bd1282) (w 0xde43188c22955f 0x2d4649e838306fe 0x245a36fc0c30dbd 0xb643104c538862)) (q (w 0x5b40cd4c558a8a 0x18bc4a44c5784f2 0x191262cc91718aa 0x313412482b903ae) (w 0x25ac4ed85d70466 0x259425d869513f2 0x13bc25481410d2e 0x9b45d8826e8d2b)))) (q (q (q (w 0x71434a889f0d2f 0x31544a484c705b2 0x9aa5d8caaf10ca 0x5b444f8c5b81d2) (w 0x5045d8819702ca 0x2abc27782d9042e 0xdfc1c18b3110ca 0x2f6c25d4bb186f2)) (q (w 0x17045d8888297b7 0x62a5d8cc591282 0x3a4135842300ae 0x71413a889f088e) (w 0x17044414c5d90ca 0x31644a08bb118ba 0xe0c1bf83791662 0x2512598c4c705b2))) (q (q (w 0x18ac6114bb18b76 0xe0c1bf83791762 0x201a5d8cc551292 0x300c3c286cb17c6) (w 0x25245578c5302da 0x29e44a08b3118aa 0x1a5c432889f1762 0x71626382d9038a)) (q (w 0x7141178c4f1279 0x29e62e38944900f 0x251440385bb1281 0x714117893d0c52) (w 0x2fb20e2cc551292 0x1e4c61148078c96 0x145c5a889488f27 0x31644a086210f26))))) (q (q (q (q (w 0xe0c1bf83790a8a 0x7160e2893105b2 0x1e4e07180c30201 0x1b7a459c5451165) (w 0x91c1ff46df818e 0x7440eb84ba955f 0x2d462e489249663 0x192c3794bb189d6)) (q (w 0xbc44214be38642 0x313e09f819c97db 0x1a2546c3151519 0x15c5f440698cb6) (w 0x259c4fc8a8c8cb7 0xd3627d834c951b 0x2fa651a87530e21 0x6b24d3c9a70bdd))) (q (q (w 0x151459b4c538272 0x14bc1bc837f0a86 0x14be49e81c5134e 0x245c29785bb187d) (w 0x269e0a082488a5f 0xd3a59bc54514bd 0x16c6294b25964a 0x92261fc351097a)) (q (w 0x119459c4c53846a 0xbe425e4c5585e2 0xc7c2554c598286 0x5ac321416f82de) (w 0x15419b4c5d8d42 0x13c458b893098bf 0x14bc4a0854509ce 0x318e14a825498c3)))) (q (q (q (w 0x24f2018c0310805 0x23842848c658b3e 0x31a6033834e98cf 0x190a53cc63514f1) (w 0x7fc2664c6b81b6 0x9cc0cb4c6d83ee 0x31c08042738d36 0x28c40c8824898df)) (q (w 0x18bc59b894898e3 0x252648b852f1282 0x250259bc44517ad 0x29e648b852f14f2) (w 0x10dc12489cb0265 0x171449288f50282 0x250413d89170b86 0x251444f82330a5e))) (q (q (w 0x220c48b86351292 0x2194297894114f2 0x2f5e09c81a2924b 0x168c2cf853307bd) (w 0x15144928639127a 0x7142a1837f06f2 0x249648b852f1282 0x50425488d10331)) (q (w 0x251423e861291a3 0xe0c1bc83ed0c6a 0x249414a89170a86 0x312a1c1c52f1282) (w 0xe0c47a87e50542 0xe0e53c8883124a 0x190a492c2f11335 0x142c6324945817a))))))) (q (q (q (q (q (q (w 0x139c0e285430a8a 0x266e29789410706 0x4e44d18949113d 0xe0c27381c5035a) (w 0x195405d899b10ca 0x10dc4418a390e2e 0xf8c3f2852f1282 0x1f964838a79122e)) (q (w 0xf7c28485a11279 0x21943f2807711c2 0xdfc1bc85451336 0x14bc4a081c50a86) (w 0x31921bcc38309ce 0x7142a1854518c2 0xde4633838309ce 0x139c0e285430a8a))) (q (q (w 0xde629789410706 0x1b7c00480ef0201 0x17244ff81ad02c6 0x7140df844900ee) (w 0x25045d889311166 0x17341c184e70a5e 0xde447a899b10ca 0x7142a1854518ce)) (q (w 0xe0c273852f1282 0x23842818b5081df 0x2ec449880ef162e 0xe0c273837911ea) (w 0x3be2a2852f1282 0xc8c02080470335 0x102c0228c36837f 0x10b41f185d30e9a)))) (q (q (q (w 0xb84359877b12ce 0x740a1819c838b 0xdfe2dc83f486f3 0xdc417e844f1671) (w 0xa1c22b43838dd6 0xbdc58a83f4850f 0x6d434e87728a5f 0xecc2b841b58a82)) (q (w 0x1f240c887110956 0x2c0c3b2876d15de 0x1bac17e8ac08a87 0x168622887728a8b) (w 0x6d234ec36f08ed 0x315419141b58a7e 0xfd236fc6f306e2 0x14f461347e585ee))) (q (q (w 0x21960b6882d0476 0x8f62d882870479 0x6640ce81ef02ed 0x11e0238198850f) (w 0x1dca349c693050d 0x171c49545fd8bfa 0x7c1a185b89107 0x22ce0fd819a913f)) (q (w 0x21ec470c5c71239 0x23d43bf87dc91eb 0x1dfe359877d133a 0x66426486930a55) (w 0x1a4e2898b268993 0x5b42dc80290331 0x309a483c89f062a 0x138248bc2f30622))))) (q (q (q (q (w 0x5a44de45138a26 0xa0c3b949318636 0x238c2898932927b 0x1a4c49b4513924e) (w 0x11ac4e6469391ce 0x1f3e23687cf08da 0x1df44ce83f90efe 0x1dfe21683e30d66)) (q (w 0x25063ee847511c1 0x247c470c62711c1 0x250440a80cd158a 0x18b44da89189293) (w 0x21ec4a488969337 0x1dfc13c87cf1293 0x255456288a493ff 0x2b3a560c5c714f3))) (q (q (w 0x2b06560888b158a 0x205431a862f019a 0x9e44a485e313fe 0x4dc0e3477f8efe) (w 0x9bc13882c70596 0x170c43e494981de 0x2c5600e8b1e93ff 0x2c7e2a0853f0ee5)) (q (w 0x15ba59cc519164d 0xdbc2fb861b0c5a 0x2d4617683708adf 0x94210cc2190d41) (w 0x15ba5d8c13b039a 0x1a1c48b81b30572 0x4ec3b685b9120e 0x34c4d1864b0282)))) (q (q (q (w 0x195434d86cb0466 0x102c022879d0f0a 0x1d342e9877b12ce 0x10b41fc83fb071e) (w 0x1acc3be899d07c6 0x263c2fb87728adf 0xf8c17882ed122e 0x238443d4907816a)) (q (w 0x9440eb8550986f 0x15ba625c1410ed6 0x22ca2b7c9a3027e 0x1a84160861b03ea) (w 0x114409d8773046a 0xc5448b82870a56 0x18b462585b9113e 0x25943c286550d36))) (q (q (w 0xfe41fd838f0f3a 0x1d94321877d133a 0x114320868f0c96 0x1acc3bd89670816) (w 0x1d341f185d3085a 0x102c02282e101ba 0x10b4359877b12ce 0x7d63a683e30ba6)) (q (w 0xfd43b881310ee9 0xd0c18a82868263 0x27604e80688583 0xb840e681d5033a) (w 0x25409d824903ab 0x313415e82b90d42 0xbf41b58389100e 0x198451686eb120e)))))) (q (q (q (q (q (w 0xb8405a80bd0c86 0x22ce1f18233163e 0x241e119813b0d0d 0xbe4126823703e9) (w 0xfec3c286550282 0x1acc3be899d07c6 0xa544cd4c61885a 0x7d411b824b18cb)) (q (w 0x11843c28655027e 0x26741f1842d07f2 0x318448886b30efa 0x9420fac5ff122a) (w 0x318448881f518ca 0x24542ff87850caa 0xf8c21683f908c2 0x15bc359877d133a))) (q (q (w 0x1acc3c2865505c2 0x50448341f5922a 0x241e05d87dc8adf 0xa920facc3703ea) (w 0x7d45e04c3788ce 0x7d413d887a83eb 0x1a4414341f591c2 0x24c60cc86a11262)) (q (w 0x31864ad89591451 0x319641f86d70549 0x164a0fac62f03e9 0x319e10d819b03f6) (w 0x18ea59ac5111669 0x154c11a86a518ce 0x4b422884650ee6 0x16e418a8917067e)))) (q (q (q (w 0x174c0a0813b113e 0x1e1434d877b07c6 0x9ec35987810ede 0x1e943b28649071e) (w 0x45c0934c738c96 0x1a9415281f903ee 0x312c5988591146e 0x8d430585b90ed6)) (q (w 0x93412882c10b6a 0x1d9436a868f18e6 0x192c32186410c92 0x1a1434d82e101ba) (w 0xe3c4b287850caa 0x1df44ce83f907f6 0x1dec4b3840b008a 0xf8c2e9842d0d66))) (q (q (w 0x244251bc27b0e9a 0x31d648e8c738b86 0x93412581410c16 0x30da63bc27b046e) (w 0x7bc32c89310da6 0x67411a860b1762 0x7c12682510332 0xe3c1708a37027e)) (q (w 0x259c2058c77008a 0xfe41fd85d30ef6 0xf8c216877d133a 0x1acc3c2869b0caa) (w 0x251a305c27b0e9a 0x334305889d158a 0xbf2305c27b0e9a 0x1ca435186e70622))))) (q (q (q (q (w 0x19661c784770e4e 0xc4418a86ab0259 0x1b8c18d82e48d47 0x1dcc35182fd1452) (w 0xb961c786590c0e 0xc4435186ab0bf9 0x7d4305877e8bfb 0x1b8e2888b268c17)) (q (w 0xd442b981950b25 0x1b441ca838b0366 0x180c228863b08ee 0xc4418a898f0ee6) (w 0x1db439580bb07c6 0x1b9e12183f30f4a 0x15143b9831b0259 0x180e1f184710c06))) (q (q (w 0x1ca63118b950c41 0x1f4452b820d04d5 0x3bc39481b90382 0x170c48e4a37859a) (w 0x1b9c301c6030fbe 0x2ec21685d30486 0x1bf43be899d0ef6 0x1acc3c0876f0f06)) (q (w 0x2f405a864904f6 0x1a82373c2e1145a 0x154a10dc21f0436 0x6bc2c9821f872a) (w 0x86c0cb817715c6 0x11943814ae38c76 0x24f4124446588e2 0x11945718235172b)))) (q (q (q (w 0xc544c78287068a 0x1d9432183e30622 0x1a3c51687a50eda 0xd1605a80bd0c82) (w 0x2b8e0b282710fa1 0x30de31d821b032e 0x9ca63bcac51131 0x87410c4273859a)) (q (w 0x226c37188a08433 0x8640cb827302ca 0xc6c143806918ee 0x30dc23886330a8a) (w 0x2ec21683e3046a 0x190c187877d133a 0x19043478a2d0f4a 0xd1448f80b5017a))) (q (q (w 0x19543c0876f0dce 0x1acc3bd87850d36 0x180c2e982e104f6 0x10b42e986e7068a) (w 0x195434d877b0176 0x1dbc3be899d0f0a 0x192413d86b30f02 0xb8451680bd016a)) (q (w 0xa54309891c868b 0x13043ba85470c1a 0xfcc3f183450282 0x259406680bb08c2) (w 0x11413d86b30efa 0x155429284c4868b 0x154c63386a08a8b 0x1dcc2f985fb0c76)))))))) (q (q (q (q (q (q (q (w 0xcfc4c782ed0e06 0x4ec1f183110686 0x7fc58645538486 0x16b435088c3099a) (w 0x1a1431d860f0bea 0x3744fc87910f0a 0xe441b687e30c86 0xfd42dc836b100e)) (q (w 0x1d34022877d133a 0x1dec4b3840b05c2 0xf8c2e9842d0d66 0x183652f87d08c07) (w 0x180c2c58a370fa1 0x247c1b58807098e 0x4ec12385530b72 0x1dbc3c2869b019a))) (q (q (w 0x2f405a86430f02 0x11451687a50eca 0x102c1a283f505c2 0x1d342e9877b12ce) (w 0x9ec359877d133a 0x2ec3f1842d07c6 0x180c14c88c28aa7 0x16e41b588070fc6)) (q (w 0x1143be899d07ea 0x259c20582e10e9a 0x10b413d86b30ef6 0x1b8e31d83e30ba6) (w 0x65c371829f03b5 0xb042dc83930722 0x1e1434d86410d1e 0x1dec4b3840b008a)))) (q (q (q (w 0xfd4170874d0ba6 0x9ec359877d133a 0x76e31d842d07c6 0xa640cc821900d1) (w 0x1f8c32186030dc6 0xb84320868f0582 0x1143be899d07ea 0x1dec4b3840b0e9a)) (q (w 0x1a6c1f185d3085a 0x18ec13d86b30f0a 0xb0c049460383b6 0x6c40d7821d021a) (w 0x37434281db0c06 0x190c33a86610db2 0xb042dc836d06d6 0x1e1434d86410d1e))) (q (q (w 0x1dec4b3840b008a 0x26741fa874d0ba6 0xf8c13d86b30efa 0x2e52049c2e1085a) (w 0x86c03482350992 0x18342b285930442 0x247c1c483910126 0x1a6c2a982c10b72)) (q (w 0x1e043b787850caa 0x1a3c51687a50c86 0x2d405e80450c82 0x102c1a283f505c2) (w 0x1d342e9877b12ce 0x9ec359877d133a 0x2ec3f1842d07c6 0x1d3406682728127))))) (q (q (q (q (w 0x225c13d86b30f0a 0x24c0edc91f0282 0x66210ec1f50c16 0x1a8410c81ef00d2) (w 0x314a139c2e10c86 0x72c13982c18532 0x2d405e863b043a 0x1e943c286550d36)) (q (w 0x1f8c1708045145a 0x24c17881410176 0x259c205834507ea 0x182c3a685d30ef6) (w 0x1acc3be899d03ea 0x72e21683e304f6 0xa1a0edc1f503b5 0x8845dd821d80d2))) (q (q (w 0xbc40e581db0b22 0xd141fa80930282 0x102c02286410d1e 0x1a6c4ce896512ce) (w 0x1d343c2877d0ef6 0x9ec05e80b50d66 0xb8421683e30ba6 0x21ea049c60b03ea)) (q (w 0xa6c30741cb8b8e 0x2afc48c41db8bea 0x2b1448e80e50c66 0x225c43d82cd0b8e) (w 0x7d4049882f123e 0xa6e1b5869c8127 0x7e60fb81f9024d 0x65c0f981f1024d)))) (q (q (q (w 0x7ce342869b03f2 0x65a04ec09d0335 0xb0e17088c304e6 0x49a04ec2e10139) (w 0x230c38881ff0402 0x1a841b78109100e 0x1682100c2e10c86 0x5041c78917025a)) (q (w 0x10b44d183f907f6 0x174c1f18233163e 0x64c1a84345862a 0xe3c2dc44c99462) (w 0xdfa2a9c3f907f6 0x1b421bfc36b0536 0x180e22885a18506 0x268a305c0d90ffd))) (q (q (w 0x1322306c0bd027e 0x11dc368838b050a 0x2ec39583f308a2 0x28c40f8819a88a3) (w 0xdc42fd812b02ce 0x11441fa834305da 0xc4411983e30276 0x7341a1819c88a3)) (q (w 0xa0c30182a507ea 0x8cc1f184510492 0x2d441fa41cd8176 0x1dcc0e684650be6) (w 0xf8c1198b1f131e 0xdfa0e6c3110daa 0x1a821a1c64b0e56 0x182c3a6437f83e2)))))) (q (q (q (q (q (w 0x20b2049c09304f2 0x192c3b688070ae2 0x984142877288a3 0xa9e153869e8993) (w 0x8dc2fe893d0495 0x17ce1f186a3122e 0x2c7c1198ac51139 0x17cc1fd45fd928e)) (q (w 0x118c234883f145a 0x129a188c31107c6 0x17f418883f5067e 0x1e1432a80cd05c2) (w 0x1df44ce87830e72 0x174c216840b008a 0x1acc3bd89670e9a 0xc4631a83e304f6))) (q (q (w 0xcfe2dc889f189d 0x2c7c3b98c610259 0x4ec36b82a50506 0x92c12686eb0dd2) (w 0x259c000823705fa 0x24c4138889c8003 0x66411a816503de 0x4fc3068bb1049a)) (q (w 0x42dc889f067e 0x1a6c06682e107e6 0x267451c87850caa 0x259c20580450efa) (w 0x174c21686b30ef6 0xc4413d874d07c6 0x5da000c46908c6 0x90c086819703e6)))) (q (q (q (w 0x49a086c69b046a 0x1dcc3688289050a 0x374342810d024f 0x190434786430cea) (w 0x2482086c2e10142 0x1a4a0f9c8db1672 0x7ce28981f30b86 0x2554144c5c31259)) (q (w 0x87c0b2859303e6 0x1b4414281b11462 0x4b408682330ee6 0x256c1d583b3076a) (w 0x192418786cb04f6 0x102c02280a10eca 0x43617085d312ce 0x8d412182190439))) (q (q (w 0xb84320868f0c86 0x192409680dd024e 0x31c2093c2e10142 0x1dcc3688603050a) (w 0x43409681270466 0x1f8c41f895b076a 0x28405e8a2d0c92 0xb84231800107f6)) (q (w 0x1954342869b0d96 0x28e43c0876f0f0a 0x102c022877d133a 0x10b4359877b12ce) (w 0x9ec3a683e30ba6 0x15143eb40018622 0x16e41c484a6821b 0xfe41fa80a1017a))))) (q (q (q (q (w 0x1e0c39c82e10002 0x102c022877d133a 0x10b4359877b12ce 0x9ec3a683e30ba6) (w 0x18d40fa80930622 0x170c44140018126 0x171c445412793fe 0x22242e5892a8363)) (q (w 0x431a8127824e 0x1b5415240018126 0x75c11b82350c86 0x934128846b05f2) (w 0xb841fc83fb0ed6 0x7ce0a08a3904f6 0x1dd40eb86390aa1 0x1d9423483f30ee2))) (q (q (w 0x1140f982e1145a 0x1dec4b3840b0e9a 0x1e1432a899d0ba6 0x1df44b283e3085a) (w 0xa1a10cc27b0d66 0x28d20cec19d0a86 0x1a4253809b15c6 0x1a6c066827b033a)) (q (w 0x114320868f0282 0x2d9c253406985c2 0x1a411982fb0137 0x1e0c39c89f903ea) (w 0xb8451686f31472 0x1140f980bd016a 0x1dec4b3840b0e9a 0x1e1434d86550ba6)))) (q (q (q (w 0xbdc522814112ca 0x2674049821907ea 0xf8c13d86b30efa 0x24c31c8001085a) (w 0xa9a034c0930c6a 0x5dc06c825d014a 0x1d94339868d0dae 0x11457786a70ebe)) (q (w 0x12a431c81cf03de 0x1ac40cc85b50b5a 0x74012837918b2 0x118c234846d038a) (w 0x1a43bf80010126 0x25943c2869b0e9a 0x1dec4b3840b0efa 0xf8c2e9842d0d66))) (q (q (w 0x1ec598811a803b 0x4243b985fb0402 0xdc41ec84a9047a 0x6d425383ab16ce) (w 0x1432489f901ba 0x11432587090de6 0x1bcc04d402585c2 0xbe417080450c96)) (q (w 0x744ce8a4507ea 0x1e0c39c89670816 0x1dec3bf80a10efa 0x24c00080690d66) (w 0x1d342e983e3085a 0x29654382548137 0x29dc0f681390fe6 0x256c2a1816d08a2))))))) (q (q (q (q (q (q (w 0x7d401280d90136 0x1e1433e8685015e 0x1e0c39c89f912ca 0x71417b8093148a) (w 0x741fa82f90c96 0x114000877d133a 0x1acc3bd89670816 0xb841f185d3085a)) (q (w 0x1a43bf874d0142 0x24c31a80930c72 0x760d889548003 0xb34072800b157d) (w 0x965678885115e 0x3945568137157d 0x171c4a688a5059a 0x18e4560801d004a))) (q (q (w 0x1a404981f50bc6 0x24c31a800104f2 0x7618b85f28003 0x245a012c5c31001) (w 0x28b2034c2ed062e 0x1a41b8841101ae 0x123c05a83e305da 0x10402340698926)) (q (w 0x28b406b8411008f 0xf8c249848f06e2 0xb8417b87ff0127 0x2674098409b8282) (w 0xf8c04d80a192ca 0x26e4b2814115ea 0x190c0b78af31005 0xf8c05082f71872)))) (q (q (q (w 0x1dec4fc8481085a 0x1df44b2814115ea 0x1f9c244827b0d66 0xb8421685d30136) (w 0x259c3c2869b0efa 0x2ec13d86b30ef6 0x66204dc0b5017a 0x11c2088043007e)) (q (w 0xdc458887e4807f 0x2862e18926808f 0x31d424480251019 0x46e31187ec804b) (w 0x8dc62586430ec1 0xfec1268b1105f2 0x2032098c14107f2 0x26c3f541778912))) (q (q (w 0xfc09880bb0fda 0x1a6c01289670282 0x25942e980010ef6 0x1e1432a877d133a) (w 0x10b4170827b0d66 0x1244023409b87c6 0x4c4516809b091a 0x940a08af5007e)) (q (w 0xb8421683e30ba6 0x1e1432a869b0002 0x259c3be8965133a 0x9613d86b30ef6) (w 0x170c023caf71131 0x26e240891d123e 0x247c098caf70fa1 0x431c809a833b))))) (q (q (q (q (w 0x26e012862d004a 0xbe43d482370c95 0xfe41fd876b049a 0x37420841b58282) (w 0xbe411b83b10926 0xf8c1fd824d036a 0xb0a0dac14105c2 0x11543b9854b046a)) (q (w 0x201c1b884a90f92 0x24c06e84110762 0x2f457a82f105ee 0x25940da8a2d016a) (w 0xb8432a877d133a 0x1dec4b38141007e 0x9ec35987850d36 0x24e2e983e3085a))) (q (q (w 0x2c442278c3908ed 0x190c395809307ea 0x2ec05e80b5145a 0x50457a803f036a) (w 0xf8c2e980250136 0x1a6c00082e1085a 0x25944ce87850caa 0x1acc3bd89670efa)) (q (w 0x34c31e402584f6 0x11dc32c87270822 0x34c3294093871e 0xedc268812c8137) (w 0xd141b881670ee6 0x192c2b7812b0d9e 0x26c00286490aa6 0x1b2c3c18297022e)))) (q (q (q (w 0x1dec58f860d13f2 0x92c22988210ba6 0xfe41fd838f0466 0x1df44ce83e3085a) (w 0x1e1432a89a30276 0x104206ec27b0d66 0x28a4321801d01a6 0x24c24284871872)) (q (w 0xfec229838f01ba 0x259c3be899d07f2 0x2c7c3c286550c1a 0x8cc41085d30ef6) (w 0x9ec1f1842d0d66 0x24e0b68806803b 0x1a420880dd84ca 0x8cc1f180d90926))) (q (q (w 0x7fc2b84069816a 0x4b40b68c4d09a2 0x11541c18773131e 0x2c7c4fc836f06da) (w 0x6d63b683e30466 0x14ac3b982850da1 0x8cc4fc8a3109a2 0x9242d08772838b)) (q (w 0x7140b681930a56 0xeb41db8343069e 0x1cc411984970762 0x7be3128288838b) (w 0x15940f7862512a9 0x5b462684d1056a 0xe0c3b9898f025a 0x7141b7836d08aa)))))) (q (q (q (q (w 0x28b405d89f90902 0x2c7c03480b50c92 0x4b64b383e30466 0x1a1c15c85f90d3d) (w 0x7be119813b048e 0x5b4626861909a1 0x6bc04a81d483e7 0x14ac3b98283054a)) (q (w 0x7bc124809583e6 0x42c1b882ed0712 0x4b4459848d0922 0x2c7c4fc896700d2) (w 0x28b405d83e30466 0x1433b863d0da6 0xb8405a86410cbe 0x9940e68092825b))) (q (q (w 0xf8c0e280d90822 0x28b405d823312ce 0xfa2049c0b50c86 0x994131816d0c2e) (w 0x10241a48094835f 0x42c0f78249035e 0xa6c1c58093092a 0x4b41fa844f08ee)) (q (w 0x2674331869b0d96 0x1e0c37e89f90efa 0x2ec2e9877b163e 0x18f43698a2d0e56) (w 0x190432f80050cee 0x1834000801d016a 0x8cc41087850caa 0x9ec1f1842d0d66)))) (q (w 0x372049c2e1004a 0x43455e40958812 0x6442c98ad71002 0x15cc1248a310272) (w 0x1b440d98283050a 0x8cc12b852b0ee6 0xdd8eda 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,50779349004306307181355049),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,80273342496796),(14,1382810916256480790390707058048712659498770452),(18,3407751859117066763501077770182697),(21,130868728892618215167950853),(22,103366240837765),(24,8117540287059636330629),(27,574473094970082794893888102536),(31,465555461777269711263840507267469782843399),(35,1148543264204030006),(36,130868802688602808906743815),(52,1152665252550116132100114551997228074852490522918411385516431635431428),(68,108313439215748),(73,27916303229887011406265732749775511593),(74,1900382777435259328443491637939643987514066411495585005572),(77,1062178850868946647605405974547),(78,221518342828355277054409305934823943817506024302100484),(80,139104327958628),(82,815247201072742524),(84,130869245464505973024653331),(110,28232609270922413470653796681883982388070257031031737960072921896284445415112764237202153108307935255),(119,235),(129,10478448742390829391892),(141,122058542399516),(144,309516142871316460355549650973),(147,8322318388),(149,1900382778440186671201445867715959339278727740152667586564),(151,127008023060630),(152,140202631151644),(153,13872496536165005320245),(164,10773348923201055662084),(174,810742502202318980),(175,1026915284316102788),(176,1026919682362613892),(177,1026919682631049348),(183,108203325431501441642864647),(186,59488916131983744046680402108340305926),(187,1134975282328625239),(194,15503646895),(196,819750800968704134),(197,1035923583082487942),(198,1035927981531652230),(206,999868392951693340),(216,139654956302388),(218,6268898579707202989113519670201372635450260667477313914759563390324881564922007429124),(219,38085074311364760144543774),(223,54172044679000361373051270024059551785),(225,138551150149807),(229,16979329076),(233,307042983687519092713074475045),(237,14020088505352482938909),(252,10551960974367977103386),(254,93696104703966975552249871),(257,130870278536229392593764366),(269,14610330271413866733609),(273,33853833920188962826453008),(280,76473413518675959879155880),(285,93696104843579114092019731),(303,11437260579666835849238),(307,93696104703966975753502742),(313,27038962371686654977385556949101292786752914767876),(324,139654956302436),(325,126035017979635242799349786),(328,140202632241307),(345,292182262422707962826025254932),(352,11363757331797856657444),(360,77077913385045456571408520),(361,9408893424920318804130),(368,67),(370,20740267550940634260273044239608326217690979229291307411406852),(371,108312969494662),(372,896305396087570564),(375,107599010100150317097787465),(381,487333532955966191557898434356806246760452),(382,11953940561512800755716),(389,1026932878649892996),(390,1026937276964839556),(398,108202698242201285713911815),(400,12027664488512367419398),(401,12027736546106405347334),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(421,1866199586675493380595453123526664),(422,255046176864326375480163336233),(440,15053020595190753755202),(442,923326993851793540),(445,932334193106534532),(447,14610298722576975142956),(448,986377388634980484),(450,119860593524899),(466,1491011),(471,108203214755541699263078479),(480,127008023060627),(490,812122821762932697843544236040),(501,15052948535398095282194),(507,240188780772717486580787871764),(510,1393962652311383053320290390642009411860971540),(518,12617996333166656798742),(521,1148536666665377990),(527,8191327264457542975623),(545,218259904036963),(553,12544213862120780636180),(555,124826092304153396034289690),(562,119688268305299409180672066),(591,139652943814862),(592,9408924972659309617328),(594,11274756136),(597,13208413748962578186278),(600,51177813389013529809865595747207389204),(607,140200014823574),(612,68627683121556884935952537682243371046),(617,8855513643798457016494),(618,9408960992659094560936),(619,76775681939149551442460846),(625,8781695141207319584934),(650,1071983720276615337),(661,224307217989731),(663,7221379649562506723196548432937037),(668,9150634525732254580777),(680,13429788193594314162220),(689,1135037413527748780),(691,108203214796074095909396553),(693,314470321470415540720478142508),(696,13503584177088541343790),(706,1080995317645164718),(707,1144046262788145329),(708,1144045712428351662),(711,93091014604860055328292869),(717,8560329682331811217544),(732,247610980104290664207699984388),(773,52782397054999),(774,93091752605228492617228293),(798,1751936540138848260),(799,3481897),(800,1769950938648330244),(801,1787965337157812228),(802,7261357684282907819923501408944169),(803,124824616379946375282081811),(804,1823994134176776196),(805,1842008532686258180),(806,9924825742699498405954),(807,1032474637598514425730978979908),(808,3514653),(810,3547445),(811,38386973832974677473402909),(813,118761685573767),(817,3547409),(818,1769972931565568044),(819,128452426897000134244352014),(820,126941269622481847775969294),(821,19949194611137382822494212),(822,3252501),(823,1053944579265732770),(828,17114316911),(829,139104864895060),(830,3547421),(831,3383583),(832,38365811920806453636391324482660539411576364630033),(833,15827729787694709129230),(834,3547423),(835,231981141728482844655400983932343267865469223761395716),(836,3252517),(837,247607956756593339174915981316),(840,3252519),(842,735374770530772821302925762601),(843,1035932380182200488),(844,1785067471473744751977227037753366),(845,3547433),(848,1783483730447679532),(850,1819512527466643500),(851,307042983687456031321362907180),(852,14499618272979467206722),(853,14942340130748496445506),(854,13208413752811003355174),(855,13208413748962577801223),(857,13872496536164938457144),(858,567647482688692371098211988829132670017573),(860,36572293687334791498874900),(861,3449141),(864,1026930671908069381),(865,12617900199),(869,3547447),(875,3350845),(877,138553432187084),(878,3350847),(879,37272083048780572420597276233285205777193980411910),(880,3187015),(882,139101979844796),(886,3252551),(888,756685010740740136),(892,3449161),(893,3481929),(894,3514697),(895,1026900988382969956),(896,900800198816596040),(897,14610298737421724516418),(898,954843394345042004),(899,1134987379439861884),(901,1143994578694602878),(903,12282355862),(904,108203214782563847118823462),(906,2535551290943898797158613677056029),(908,31133566489239492302766102),(911,3514711),(914,1080944183911415920),(916,1148549861811404974),(919,963850593599782998),(924,3514721),(925,819735405523927094),(927,1035908187637710950),(928,80273342496864),(929,810728206269186100),(930,80273342496784),(932,103669742715787666243502102),(933,3121509),(934,36573843389496063554945046),(937,2941225),(939,3449191),(940,3481959),(951,3481969),(952,107598382910851808959569961),(953,15237560108916392214578),(954,1032473428561865710277509947433),(955,1117012568181407864),(956,887309742778802308),(963,1116993323036344440),(964,1044962120432017577),(965,103669742742809814099181590),(966,574473093641759578005508784260),(967,93696437038111870624899103),(968,3416445),(969,972895731307405448),(970,12581242475300793319484),(971,20771479603946580317128939724305834004),(974,3383679),(975,1022566885453503851782761398294),(981,9408924974859943280809),(984,105011481419843),(985,574469467639091002962252726404),(996,36573991003988746660413476),(999,53332555767860),(1002,8855464075059792781364),(1010,102762421323925919114084429),(1016,756652569845366807),(1019,127005875314838),(1022,139652338819167),(1027,252563344724350999821138575364),(1032,631424382328659081766752018552),(1034,36573474445607390108893204),(1036,1022571721747150195846537592854),(1039,9371972920119112179817),(1040,933433389199311043900706537479),(1042,255046175978743031858834210824),(1044,2109620692288900960889202582781972),(1046,13208364209366676987945),(1048,9408924972109419585698),(1050,126035128849273411341033549),(1052,1035953266741813289),(1054,1080989268317249641),(1055,123314344747336099095494722),(1057,107598235332395619655786537),(1059,1035937876733272169),(1061,140204444623079),(1066,12618117933655130808342),(1074,2194765594839553207262495396354352888779693438820270784516),(1081,1080990362527146085),(1094,132504641413286),(1095,9298185943824139755625),(1108,14429962423),(1109,389300641935232441916208542080267184160785),(1110,972895729294057607),(1112,139652943691981),(1115,59489240650537402473218025833338626086),(1116,16711753897),(1117,262468981064678267941168398340),(1118,69125028087449841710086479250392236105),(1119,1144050653183541345),(1120,981901280825409620),(1121,2150190453584585897409895756611588),(1123,13208332683068297371689),(1125,1116972980930379896),(1127,344385862291000395595849876993720094990377),(1128,4828598669014896731004698670680720785988198438),(1129,990910679572062229),(1136,99514326130784),(1146,8322285620),(1155,52782262820885),(1170,107598235323379625314820132),(1184,99512245526613),(1186,119989023840511190087385094),(1188,12282331286),(1195,954873080286290009),(1196,103366958043230825345597513),(1197,103366958043227526810714191),(1198,8855473083358559150134),(1199,117661972242521),(1200,103367511432038939215175702),(1201,1148546560659128482),(1202,3416421),(1203,3383639),(1204,59489240650537402473281076778280206358),(1205,3383607),(1206,12617996333166656643094),(1207,93696104730989123407880214),(1208,93694961032856553415680031),(1209,31133234447846165530722324),(1210,8744567407048492089396),(1211,136351589564536),(1212,12147720312),(1213,108203214782563847118823494),(1214,136903760969800),(1215,136903761068104),(1216,119305065463880),(1217,2810197),(1218,227799103071384261606796066828),(1219,12654862798066708676628),(1220,36573474423088291454156820),(1221,119303454752840),(1222,119303454769224),(1224,255046176938117856474140295190),(1225,36572293687334791633207316),(1226,140203907670206),(1227,140203907670199),(1228,136903694819497),(1229,76473007690306334913142880),(1230,3416405),(1231,12581116359116990382160),(1232,15200554017583746711632),(1233,11363739315200122454036),(1234,136354877857879),(1235,93091014622876103306788905),(1236,299610809426589945040801923092),(1237,1026887242541228128),(1238,977380083239551028),(1239,954868135906754644),(1240,16711122996),(1241,1116974629257904180),(1242,1139543212245614780),(1243,16979525716),(1244,139100301197364),(1245,16979230772),(1246,262470492037476332793191841836),(1247,16979525684),(1248,100616656568455),(1249,109959216431156),(1250,132503903371433),(1251,7933005284632488460420),(1252,77078356138428975835119791),(1253,3088693),(1254,12147720220),(1255,8321925148),(1256,855784545856962695),(1257,93696104730989123407626259),(1258,139654620700759),(1259,8560262140434176327816),(1260,2454463747326441660207795185958920),(1261,3416373),(1262,12580949705037439189012),(1263,12580931688989460824084),(1264,1785062519713513823478733091405844),(1265,119305065381960),(1266,2576128490155799620174094440783916),(1267,2109620692289638961272484285153300),(1268,855784546259771542),(1269,9408893420521534013590),(1270,886400735498763035597402202185),(1271,3514709),(1272,1085495064887853192),(1273,127554691555464),(1274,139102986403949),(1275,3088725),(1276,3383655),(1277,2941285),(1278,107900983300638041969311782),(1280,139653278539876),(1281,8892402627796627202245),(1282,8892375573760652378248),(1283,1044934630963486856),(1284,9335137996364538290345),(1285,85838345315539249942134796),(1286,14429905059),(1287,8892402627794479456421),(1288,8892402610751847866504),(1289,1085478022457639048),(1290,846786653983331405525146026057),(1291,9298113886230101631065),(1292,7822320306140880773172),(1293,1035950523265114246),(1294,1121523314164293729),(1295,11363568181163262910484),(1296,2892105),(1297,12544222869320035377220),(1298,1044935730206638215),(1299,11363464596172743024676),(1301,933434598162037657476048125972),(1302,15089819494550180372486),(1303,1085498367919587409),(1304,93696104730989123407880230),(1305,1144052852273913953),(1306,732891939054749636707565772838),(1308,102762273731957281459183645),(1309,107598124629397786098835497),(1310,1080990362527146057),(1311,623994626362167588914137268428),(1312,9371702663459204046949),(1313,1085498367650693229),(1314,102762421323925919114084425),(1315,623994626362167588914137006252),(1316,8412616116498780954676),(1317,8412616117598292582454),(1318,8634116660276118233255),(1319,1144046255204147297),(1320,1080989261941514281),(1321,1053946228801650850),(1322,812122821652252239999162458182),(1323,9408911462958328283298),(1324,129661131472797063147208772),(1325,116560313360519),(1326,109958746873937),(1327,17114710199),(1328,732891031327367257607480066056),(1329,17115859209289541455071325853751853129),(1330,16712007895),(1331,16712081609),(1332,9187528003976283455560),(1333,841875393615923736397451247669),(1334,124523196739434889154707524),(1335,1144030861974052948),(1336,1144013269788008500),(1337,139654083879009),(1338,77078356138430072729608354),(1339,2454429084098647300345526502080548),(1340,1134989577926180918),(1341,2555846082366163931527589801771038),(1342,1085498367650930864),(1343,103366958002694580072947734),(1344,102763306745121808962527252),(1345,102763306749625409193877524),(1346,2150128559605231334346751075393563),(1347,103915996954748),(1348,2941269),(1349,13356163207),(1350,8376927351593283010995480424947750),(1351,1035946675980918952),(1352,17114259567),(1353,138549404885105),(1354,309517654471344368206515503124),(1355,12581165904211053658180),(1356,9371765743541136334889),(1357,1121496371095347241),(1358,8412535051706494820393),(1359,105011816611870),(1360,389300641935207681905832873525591345864708),(1361,128150748948012475185659933),(1362,12281241623),(1363,3481957),(1364,136905372786904),(1365,13909268418326325411862),(1366,17114259622),(1367,841827035254919523731119710245),(1368,2089338279360887753966861708214294),(1369,127558852092039),(1370,140200484675759),(1371,3166850113202627131669033295454382120826470417),(1372,812120101089506725772176728081),(1373,1080989263015518249),(1374,1080963973643952151),(1375,77077913186860683681349766),(1377,13208332683068834390054),(1378,17114259606),(1379,103367511432038389325045782),(1380,1144013269788205108),(1381,1139539361270186146),(1382,102763306749625409194074141),(1383,1116992775226073129),(1384,1116992766971650089),(1385,7969930299079092404295),(1386,1080973869852729385),(1387,1135007169977704471),(1388,1035927976699158551),(1389,9298185943824139460677),(1390,77078171589914098054824056),(1391,1148536666665377993),(1392,767558489734897463723628347399),(1394,107599010140684363347304516),(1395,56830784658964547859598668365763633174),(1396,1080983771162443888),(1397,307042983687519092713074475052),(1398,1040453574210543817),(1400,25390246441303524251942918),(1401,140203907670238),(1402,1603340298196131876),(1403,17114579127),(1404,108203214755541697383784486),(1405,11437233557518913232918),(1406,767558489734897463724165423142),(1407,138554572218465),(1408,108203214755541699262603271),(1409,108203214755541699464142895),(1410,139650191532151),(1411,11732696752056516853790),(1412,9408924972660920287408),(1413,13134568226422474448964),(1415,140200350507184),(1416,13134550210374026240036),(1417,12147720299),(1418,89464347826474012186419205),(1419,1071984270166909129),(1420,1085498367583903945),(1421,1148550411634532553),(1422,1135043453593198689),(1423,1860051524471373874),(1424,1026937276964839589),(1425,1144052852139696225),(1426,113945095817806883876028424),(1427,9408924972660920205478),(1428,1603340298196131908),(1429,3088743),(1430,13245307245356535971896),(1431,579421832775745762476176982148),(1433,103366375375023),(1434,1148550411634647238),(1435,968384432145875092),(1437,139654889152609),(1438,1148546562739503266),(1439,438261907473437279668800921608),(1440,1040457421293019305),(1441,9408924975959656243362),(1442,136353804632183),(1443,12987449133546267705432),(1444,122610379309262),(1445,2941239),(1446,108505446021268330798006310),(1447,1085496165540438178),(1449,15348127970173423124560),(1450,108202698242201285109932073),(1451,139646366326880),(1452,574473094970082794893887996036),(1453,8560329690579020873862),(1454,8560262142083443769477),(1455,574473094970082798742581878982),(1456,1148549861811667150),(1457,8191327264457543311495),(1458,140203907334319),(1460,13171389648178554486852),(1461,767558491468895913001336619015),(1462,69521204589664904475230342),(1463,14462814868921438027822),(1464,12282355881),(1465,1148538315999994054),(1466,1148550411634417862),(1467,1076488417469587590),(1468,1080956277935054888),(1469,15827720793143261036564),(1470,63140865368410444705342629295335899156),(1471,9408924973760431661218),(1472,812120101569158107083049582600),(1473,1035941177416278153),(1474,8892375604549595537584),(1475,15975150612950527803412),(1476,7261394823392441142168785078640663),(1477,122060287959223),(1478,8855464068462723014696),(1479,117109263441960),(1480,8855193826645483528232),(1481,131404995559591),(1483,118761685827767),(1484,1032492771227495677492816420904),(1485,103367622112502831582208031),(1486,1144006672718241832),(1487,131949784932448),(1488,1116985074954018856),(1489,9408915934118469902432),(1490,17114316895),(1491,2393557093766823631470801103085588),(1492,136900472963112),(1493,2393557093766823631470800968851478),(1494,103366958029716727928528918),(1495,140203236188335),(1497,19608344260406572436277187413438677014),(1498,314465183129844807774209490964),(1499,1035925232349929606),(1500,102762421346446116274118676),(1501,13134590746619634556964),(1502,131949919150176),(1503,3088695),(1504,138546988916832),(1505,17114538167),(1506,1148550411030347951),(1507,1117024657372807265),(1508,93090424327065744601137181),(1509,14631280795),(1510,118761685434463),(1511,107598235323386772274618404),(1512,1080973868241920017),(1513,215421516141055859897210675204),(1514,140203236188329),(1515,792726454290939941),(1516,999917878961823879),(1517,2190757759251544524219286053765156),(1518,2924853),(1519,118761685901462),(1520,1148544913069760719),(1521,212949263467218831024366600196),(1522,122060287959175),(1523,9187518998432269648040),(1524,19608344260406572546786495825784938534),(1525,17114734767),(1526,881444743842984925567394422825),(1527,140200484135007),(1528,1044931881915957383),(1529,1085497268139065425),(1530,119311306784854),(1531,8560104498502420471974),(1532,113643491687314119574593577),(1533,1148550411030487230),(1534,11363464596172743024660),(1535,1085497268139327657),(1536,118209647952019),(1537,13872496534515737878569),(1538,1044935730676441223),(1539,140201759989950),(1540,7969930299079227113605),(1541,136905372663977),(1542,113945095673670252974342152),(1543,5172638443557390542735124527972524),(1544,70126220897290830721892486),(1545,930967483902549332847837503541),(1546,136903760986196),(1547,1121528263174127700),(1548,13909115278344526905380),(1549,262463237744553761983627837444),(1550,8412679160296561352741),(1551,1135017065582436433),(1552,74961998030262588937085009),(1553,119860593524832),(1554,9335137999664684048585),(1555,262470492037476332790507159556),(1556,812120101421584155593287475268),(1557,7646760607675248525644175455338518),(1558,9335137996365947863216),(1559,93091014604860055328464916),(1560,1044931881915957381),(1561,589330189420618157237992784041),(1562,1044962121572753543),(1564,119687567288493311217205314),(1565,17614096571487847391846150224063021060),(1566,120960574890117),(1567,3969979134355033190765393884673595603453288516),(1568,963883583378350217),(1569,1085498367584018598),(1570,130857454854279),(1571,2150187984958800258232302042628102),(1572,14429905062),(1574,767558491468922935149192454185),(1576,981897982155628657),(1578,102763306808175503287689289),(1579,732897077100375133605813624840),(1580,107598235323386772274356229),(1581,118210252169382),(1582,17613609726801645310645872814238875652),(1583,963883583378350231),(1585,99516809379901),(1586,168797668231353642107220548741203415629852),(1588,812120101089506725772310945809),(1589,119989097627488584571437060),(1590,108203214755541699262930991),(1591,972894627567829125),(1593,16979361888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13440ff86390ae1 0x104406e816d189a 0xbb41c48391012a 0x30e441f83f505d6) (w 0x122424284870906 0x28b4321876d0126 0xb8400e80bb016a 0x1df44ce86cb0002)) (q (w 0x1e043b789f912ce 0x2c7c3c286550c1a 0x8cc41085d30ef6 0x9ec1f1842d0d66) (w 0x1a43ff401d804a 0xf8c1198b1f12ce 0x113c23b409385c2 0x24c1fa40959622))) (q (q (w 0x2ec0a083e3012a 0x24e1708a2d0e56 0x121461c883f0fc9 0x2d451686430126) (w 0x208400e81411346 0x94119860d163e 0xb8421683e30ba6 0x1954365877b0002)) (q (w 0x1df44b2899d0f0a 0x134200ec27b0d66 0x3440b484970ad6 0x26f432584430e5a) (w 0x961b887030d52 0xbf42688193069d 0x1dec4fc86eb0a56 0x1f72049c7830dfa)))) (q (q (q (w 0x15d46214095959a 0x42e57b889681bb 0x189c31a84810339 0x1df44ce842d159a) (w 0x741f1827b0d66 0x192c049410d8002 0x9406983ad076e 0x181c17287730822)) (q (w 0x11ac238813b0532 0xfec4d184530496 0x2b344fc896707f2 0x1954306877d133a) (w 0x174c3bd8b1f0f0a 0x10b435982331042 0x1342012c27b07c6 0x7c404e409382da))) (q (q (w 0x20409581671462 0x18f432e82330276 0x181c124408185c2 0x14ac3b985f50102) (w 0xee41db83490126 0x11c423283b1075a 0x198c34d86cb07e6 0x2b343c186fd13f2)) (q (w 0x1dec58f877d133a 0x2d43218a2d0ba6 0x10b41198821004a 0x195430682e107c6) (w 0x20613d86b30f0a 0x267436586330369 0x195430680b50c92 0x9451686270f0a))))) (q (q (q (q (w 0x1dec119842d1042 0x1acc3be85d307c6 0x18d424b409d84f6 0xad408d412d8e62) (w 0x6540c9812b0406 0xb842e982490276 0x1954365827b0902 0x46e1db83b90466)) (q (w 0x59c51881f1032d 0x46c123829f0d4a 0x24c29587730bea 0xeb41db82fd069e) (w 0x274096836b0762 0x189c04083f500d2 0x2d451686490dd6 0x1b2c00082e1004a))) (q (q (w 0x1bf44fc89670d36 0x267400e8acd0f06 0x1e1432a860d0efa 0x20842e9877b163e) (w 0xf8c21686b30466 0x28c2012c10d04f6 0x1a940b38a3503e2 0x2d414c829f0c92)) (q (w 0x940a089a30492 0x8cc3068b1f1042 0x1a6c32a801d021a 0x1acc3c2877b0d96) (w 0x10b41f185d304f6 0x3943a0401d85c2 0x1a624a87fe804b 0x49a040c4930ffd)))) (q (q (q (w 0x394383409d803a 0x222c57b886e821b 0x49e06989d28237 0x192c014801f0331) (w 0x374442401f8476 0x4ae43e888b10fe 0x71a096c0ef12c5 0x3bc523416981de)) (q (w 0x64e0778a528323 0xb4a0cac0ef147d 0x3bc565419d81de 0x6ce07789ea835f) (w 0x320dac0ef05a1 0x3bc009400d81de 0x5e07780168027 0x2cf20e2c0ef1685))) (q (q (w 0x3bc5a741c781de 0x7560778b7e839b 0x295a0f7c0ef165d 0x3bc33741f381de) (w 0x8060778c0e83eb 0x2932101c0ef1865 0x3bc53a421981de 0x63c2ff809c81df)) (q (w 0x87611c8772813b 0x1dca10fc2390991 0x59c0518127160e 0x1b74013801f0c96) (w 0x28e31a880c803f 0x63c0008489013a 0x960708024813b 0x8d648885cb10f5)))))) (q (q (q (q (q (w 0x48a11ec3230821 0x37441b4123822a 0x4dc419884d1082 0x91e0c982548487) (w 0x63c00e809d0469 0x8762fa821c813b 0xa0e09c8217032d 0x2b12143c4890145)) (q (w 0x42c48f429b804a 0xae60068742854f 0x6fa161caad0e75 0x35c091841103e2) (w 0x1bb4321809102de 0x174c3818a7b137a 0x18d431382a68123 0x48e0c780010902))) (q (q (w 0xb1425782810c1d 0x115424686dd003e 0x5b462386df091e 0xc11d812702ce) (w 0x1dec13c82e10ba6 0x1e443c2869b0d96 0xfd452283f9106a 0x48c601877d133a)) (q (w 0xec421683e3013a 0x66a00fc18f0002 0x8e412f813d06fe 0x20840b5803f0082) (w 0x7c05f866b0cda 0xfd417c8bd30822 0x742e983e307f2 0x1b2c13c818f05c2)))) (q (q (q (w 0x1df44ce87850d36 0x48c601877b12ce 0x29ea00fc09d085a 0x2fe4f289bd056e) (w 0x7e00f846b0fb9 0x9cc350816714ed 0x12bc2a7821d024f 0x1e1434d877b04f2)) (q (w 0x9ce17086431806 0x1e1434d8279024d 0x49e17086431806 0x49c2d682a30c1d) (w 0xfc13981db0976 0x1e1434d82790ba6 0x259c3be879112ca 0x1ffa093cc030ef6))) (q (q (w 0x30e438181db891e 0xb843218001106a 0x267454180b30172 0x63c00f8c030efa) (w 0x48c04e83e3085a 0xb843218c390102 0x2cc05c88350002 0xf8c4ce818f1506)) (q (w 0x48c601877d003e 0x6da040c09d085a 0x18d457d8091091e 0xec4020860f0336) (w 0x5ac208825f0b62 0x189c04080db1042 0x4f425984b7043a 0xfd405980b9024e))))) (q (q (q (q (w 0x7c23a8a83148a 0xb8400085d307c6 0x1a6c3658279031e 0x1e444ce87850d0a) (w 0x27e44b3877d106a 0x10b40918c030ef6 0x2bc631401f813a 0x1f8c23a8a830c1e)) (q (w 0x15044408af50272 0x741f1801f0a76 0x1e444b2899d031e 0x10b40918c030efa) (w 0x188c3fe401f813a 0x10142448487153e 0x7400088f50902 0x8f2040c01f031e))) (q (q (w 0x24600180d310ca 0x4f40df81f10d49 0x5bc208823904be 0x36c410816b007e) (w 0x1aac37680910c86 0x174c24284831872 0x1e1434d86cb04f2 0x300c3bd89f912ce)) (q (w 0xec40ed8c468123 0x34c11d841102da 0x10b42e983e30006 0x1c0a001c27905c2) (w 0xb843ff8493091e 0x76c05f412385ee 0x4f41d881bf03e2 0xfc0b7841104be)))) (q (q (q (w 0x1bb432180db02d6 0x1a6c13c85d30246 0xbe4048800313f2 0x29141fa82f705c2) (w 0x259c1f1877d133a 0x300c3c286cb0ef6 0x4040809d085a 0x27343f94003831e)) (q (w 0x7c00e848908da 0x23d40c780010006 0xe0c7801d003e 0x1cfa00ec0170e0d) (w 0x7e00680170026 0x440284891229 0x64a000c003031e 0x41405440038afa))) (q (q (w 0x20605187fe807f 0x24611982771041 0x63204ec00110b9 0x284c0c882010afa) (w 0x1dc299803d140e 0x29141b888d90c96 0xb84256899d106a 0xc16e40a3845e)) (q (w 0x14cc503812d0322 0x244a001c22f00ee 0xc46c8a7f15e6 0x364051871b0153) (w 0x246405c80b315ee 0xf8c3ee882f054e 0x10b4319809d095a 0x36405440a3923a))))))) (q (q (q (q (q (q (w 0x259c41782a71232 0xf8c21683f90e1a 0x2fe319891c8153 0x12b404e80a30152) (w 0x1df4609810a8147 0x21ec3ee8acd133a 0x120421685d307c6 0x260c53f40a98912)) (q (w 0x28c054891c8247 0x1224249848f0902 0x204244891f0102 0x5c00982b88103) (w 0xa1c2e589108147 0x49e483887a8153 0x6943d5806b0319 0x4b40a78559035a))) (q (q (w 0x8bc43e88170a4e 0x49a0b7c2cf059a 0x2a604080a9050e 0x1e140dbc6cb12e1) (w 0x255431a891e837f 0x42e240810a83b7 0x2c00881370585 0x304c085423b802a)) (q (w 0x26743be8287046a 0x174c1f1842d07f2 0x20604080a903b6 0x1bc2054cc130fe9) (w 0x225a0edc00d002e 0x1df4054423d9826 0x1fcc3e38a39133a 0x174c1f184890b8e)))) (q (q (q (w 0x12040408af7085a 0x26743be823c8153 0x171c43d812707f2 0x174c1f18af70152) (w 0x2060408481085a 0x2a648f84050ff9 0x12a425d40818102 0x5d65808174847b)) (q (w 0x7600680130039 0x12f2139c3170821 0x36c13942878952 0xa8e251808084e7) (w 0x2043ee847511e9 0x152426042a78546 0x54401281b28573 0x22f2012c82f0296))) (q (q (w 0x3944e842c3933a 0x42e151810a858b 0x1ffc32184930e05 0xfec01481170136) (w 0x2ec23989a30496 0x1e0c32a899d0fba 0x24411987850efa 0xa8c085813304ee)) (q (w 0x113c21683e305c2 0xa605482a70102 0x1d34040c0cd1589 0x24600084a510a2) (w 0x26e40685c70fe5 0xa054c10906e1 0x222457f8c1f0b96 0x3bc16e410b8476))))) (q (q (q (q (w 0x221408bc2cd045e 0x8ec08585c710de 0x1ccc085c4a70c72 0x10b42e9896112ce) (w 0x42a151c6350122 0x9f435987830e72 0x273c05c80050d9a 0x24400082e1085a)) (q (w 0x1cd4085427d8c6a 0x34413e83f9133a 0x18d4151809b01ae 0x1f3c048842d07c6) (w 0x1fac08b87e68137 0x18e431a823b0fa2 0x42e1e1861e81af 0x205425280bb01ad))) (q (q (w 0x1df213ec0010e9a 0xf8c25286b31732 0xc32151c001085a 0x169c1d180390986) (w 0x1dc2998363035a 0x1ebc11783d31122 0x129c56283cb1142 0x1cd4205830f0c72)) (q (w 0x28e4386899d12ce 0x174c1f183ed01ae 0xf1424e42a7885a 0xa8a168c6230c42) (w 0x9f613e80cd054e 0x11b400080d70f99 0x1d3204dc09b04fa 0x26c00084a50fe2)))) (q (q (q (w 0xc56d40d78052 0x22244248aff0b96 0x136419d427d8c6a 0x284c1b185a500ae) (w 0x21d403b85330942 0x129c3d683cb07a6 0x9f42e38885045e 0x267439983f505d6)) (q (w 0x258413b871b12ce 0x174c1f184050e9a 0x2b5a13ec639085a 0x27dc51c42a38c6a) (w 0x171c3e387f30266 0xf8c13e80d90546 0x1f1a13ec257085a 0x273c13b874d01b2))) (q (q (w 0x26c13e846b08da 0x6204dc0d70052 0x35e00680170026 0x15740d681e30c25) (w 0x91a13ec5330456 0x8ec5568179004a 0x21ec44b8ac501e2 0xbc446c40258122)) (q (w 0x24642e580031222 0x171c417891d0c66 0x91e2c68bba8123 0x2441fa42a38996) (w 0xf8c4b0871b133a 0x2504305842d0ba6 0xa404d8025013a 0x2292012c09b10f6)))))) (q (q (q (q (q (w 0x14cc1f04091821a 0xfa04ec36506c2 0xf841b4403f846e 0x27419d8521132a) (w 0x23641788c72813b 0xddc1fd82eb013a 0xb4409380f506fa 0x1d040388095123a)) (q (w 0x267416682c501c2 0x258413b871b112e 0xf8c20280cd0e9a 0x217411f842d0ba6) (w 0x6bc16e409d8002 0x2540dc8229123a 0x225c4ce82cd0366 0x1d344b082770e36))) (q (q (w 0x20bc21685d307c6 0x25604e800110ba 0x225a04ec09d1589 0xa404a809d0c16) (w 0x167a012c0250136 0x25628d85750456 0x5a204dc01303b5 0xb74599809d858e)) (q (w 0x18d42e38954821b 0x76e012891f1116 0xd8c2aa855b1641 0x1dc29985a7035a) (w 0xc3c1e583d311d2 0x253c20584a7045e 0x267431c89670e6a 0x1f142368a390e1a)))) (q (q (q (w 0x174c1f183ed0fda 0x21b431a8955085a 0x94014891f0002 0x18bc42e402583b6) (w 0x76e31380248053 0xa9e012848700d1 0x272162c62f11c1 0xb14012409d8596)) (q (w 0x5ec03581a2858b 0xb96317887a85a7 0x68c0d5852702c5 0x9416282e485fb) (w 0xc361798c3a858b 0x25944ce84a90a5d 0x2bac14e824e8623 0x19544f384c10b6a))) (q (q (w 0xfec3898aa70e2e 0xc8c4cd8a008647 0x6b40bc8139035e 0x236403b85331426) (w 0x1fdc48983150636 0x1c344b38855019a 0xfec4c4847308ce 0x247411781270fba)) (q (w 0x18b43178919105e 0x9430a842d07c6 0x76c15382c5047e 0x225a191c2e108c2) (w 0x94191833f8c5e 0xb1c0f281688647 0x5e40d782dd0c26 0x1dc2998a13035a))))) (q (q (q (q (w 0x170c50082f111b2 0x20bc48e8919045e 0x9430a862d0c5e 0xc8e191846103b6) (w 0x921a1c6910e05 0x1622191c323067e 0x2824508834587b6 0x6bc16e82c702d2)) (q (w 0x1dc29981ab02f2 0x1fdc489831511b2 0x1c3406689670816 0x8bc09383f9102a) (w 0x18bc48c882f123a 0x10b42e983e30c5a 0xb1411f80250c2a 0xcfc19181db054e))) (q (q (w 0x940008029004a 0x1b2c3c787fe8053 0x4cc012862f0f0a 0x9601482c5085a) (w 0x94014c62f1229 0x604266892e824f 0x76e29f853d02ca 0x120444e8af7128d)) (q (w 0x2152153c025024e 0x76c3ad871f0102 0x174c44e82a7155a 0x49c4a3800110c6) (w 0x9431a89148003 0x49e01288811626 0x8cc0998b1f0ef5 0x11d4150879483b7)))) (q (q (q (w 0x76c00042a7959a 0xf8c2e9842d024e 0x17044224001804a 0x1382093c817004b) (w 0x202a0edc51f1822 0xc0c1b042c58912 0xb0e1618a448647 0x64a19fc7870365)) (q (w 0x54419f436d96e2 0x232a19fc8450296 0x31406087871382 0xde662081aa86df) (w 0xdfe06c848912c1 0x48e1f181231489 0xe0e038806b0e0d 0x28ba1c4cb690979))) (q (q (w 0xc544f683490aca 0x15a40b884cc8717 0x76c0038162871f 0xe460d481ab03ba) (w 0x6aa1d6ca9707e9 0x260c13943b18f1a 0xb0a139c3e3148a 0x246a161c4a907c6)) (q (w 0xede2e083b58002 0x9521dcc9f912f5 0x254c1b7833f06da 0x228c4bb88450c56) (w 0xcfe1db85c10002 0x12a41c585470759 0x1bec38689f905e2 0xdbe1f18a450e26)))))))) (q (q (q (q (q (q (q (w 0xe2e2ab83010989 0xf4c2e5800311c9 0x25844b38733094e 0x202c3e080d90912) (w 0x252c42284290bc2 0x18ac235863712a6 0x11f2001c0010bfe 0xc4bc43b788b2)) (q (w 0xe19f8001076a 0xcfe48e86291231 0xa1d6c2f10759 0x10ac46c40038b82) (w 0xf8631b88e287b3 0x6421f4c62b10f5 0xb0c4d643f38afa 0x17bc43f887d0bba))) (q (q (w 0x2214298884b0b7a 0x21ec214846b0c6e 0x221c44483e91116 0x221c2dd80010006) (w 0x1ad2001c0010006 0x29fc38c871b133a 0x12a4178842b07c6 0xda41dd833a8813)) (q (w 0x6040ed440b86ca 0x147c29a88dc8823 0x113e54582e88887 0x2562228c3e314c5) (w 0x114e1f182f1130e 0x6b40d482050319 0x48c30284b888ab 0x259425482f10812)))) (q (q (q (w 0x10261f18a7f0e36 0x1f0451c83d3133d 0x202c24484658fd2 0x41f1891b08d6) (w 0x11a606682b288cf 0x78c3f481b30176 0xb340da82dd134a 0x1fa20dac22f108a)) (q (w 0x36415984718176 0x12240da88a3168a 0x11ac31589531016 0x1dc29981ad1236) (w 0x1014117846711ca 0x18dc48d41b58002 0x25440da84679296 0x169a0dac0010006))) (q (q (w 0x10a448d447387ba 0x6d600081b508ef 0xe42246c51f0bdd 0x147c0c084111566) (w 0xbbc1a143918b7a 0x5d6242848302ea 0x34c61c81470c85 0x102422882ef0712)) (q (w 0x178413982f10952 0x11ac5228713154e 0x14c41b7427387c6 0x2ec23a87971232) (w 0x12a41a1c2f10fba 0x123e4cc88d88713 0xe4448944919302 0x1014248833d0712))))) (q (q (q (q (w 0x26021c4c23f0002 0x147c1c885ef067a 0x10141c485dd1226 0xff21c4c23f0002) (w 0x241c3ee84750542 0x8cc17883e30be2 0xa8454a87968927 0x15243ee80bb08ea)) (q (w 0x124c48f884b1232 0x124e1788389112e 0x244c24985e1112d 0x110c2f743898712) (w 0xe2600083891302 0xe2425485dd0685 0x6d400180010922 0x17bc5e189388687))) (q (q (w 0xe4449985310c56 0x147c4994389880a 0x212c45344438a62 0x122456344919136) (w 0x2fca249c80315b2 0x12c45be8c3f0a8e 0x212c3f680bb0542 0x18ac24885e10926)) (q (w 0x1c5c32a82f1045e 0x1c4c55386fb12ce 0x1c344f787990712 0x8fc235833d148a) (w 0x110e1f186370886 0xa845be860107f9 0x178411987e70176 0x8fc1c484431142)))) (q (q (q (w 0x1e6419e81b50006 0xbc42358a4513de 0xe261f183430c6e 0xc54204817508a1) (w 0x63c2ee84a904e6 0x2a9c38689f90006 0x11ac1f18a450e26 0x5d61a182e10712)) (q (w 0x18ac474884b07c1 0x23a2139c8b911ba 0x17bc45c862b1786 0x2ec3eb43898a62) (w 0x122406c82b307fb 0x11ac1c488910ff2 0xf8445c82730bba 0xc1a181751172))) (q (q (w 0x4dc0d24175836a 0xd5c0d54273826a 0x24421a1c1810f12 0x2b343ef43898b7a) (w 0x12244ac871b133a 0x236c1c888011242 0xf8c20285bd1172 0x22e446d43e1847e)) (q (w 0x110e05d87de8813 0x248440080d912e6 0x5d400185bd1132 0x24b2249c1b508d6) (w 0x128e42584978b7a 0x128c24985bd0811 0xc1c483e10c56 0x6d21f0c175036a)))))) (q (q (q (q (q (w 0x249a204c1750712 0x10240ba83e10c6e 0x1faa0bac1b50b7a 0xe4449b83150cae) (w 0x22e4473823f080a 0x11b456b82b287c3 0x1764204c7eb0176 0xc48e83e1090e)) (q (w 0xb0a1f0c175036a 0x24dc2ee87eb08da 0x239c11f84050722 0x24da161c91d1172) (w 0xdbe298884b06de 0x25341e88177094d 0xb0c45285e106de 0x1cd423688b911ce))) (q (q (w 0x24743f58a39133a 0x25542de892b07c6 0x6d4001817507c2 0xc7c18d8c2682eb) (w 0xb0e0b98c1a82ef 0x10a4213848f0369 0x25820bac1750856 0xb141da41b58f16)) (q (w 0x364451431f8002 0xf86318894a86df 0x1c6c4ce8a390fd1 0x123e1f189d512c2) (w 0xacc4d28bd51689 0x123c3f480bb08da 0xc7c0008003080a 0x2a243884493876a)))) (q (q (q (w 0x11842b2816507f2 0x14cc13e8a110356 0x24d422988e500ee 0x15741158095134a) (w 0x21141f188a30366 0x1c4449a40958002 0x5940c089d50aca 0x284c04a85330b4a)) (q (w 0xf2c1eb894b045e 0x1cd447284a700ee 0x1c344ce846513f2 0x1fa451c846d0f82) (w 0x423883e31146 0x9f606c880a812b 0xed424980cd012a 0x40ba8003063e))) (q (q (w 0x252c1178c2c812b 0x129c1e58c2107ae 0x1f044ce84890e6a 0x1fa451c846d1016) (w 0x364247431f87c6 0x12245d344539016 0x24a418f83b488e3 0x40ba8003012a)) (q (w 0x8bc2ae810c812b 0x5d645c88d8821b 0xbea18fc0bb0fd9 0x1adc17c83b593f2) (w 0x12a434a824d1052 0x124e13a82330282 0xfe2251c749081d 0x1a62257c14113be))))) (q (q (q (q (w 0xf5218bc16b062e 0xf4c55c43d580ce 0x17dc08484568963 0xed20bbc0d102ee) (w 0x12ec3a887470d36 0xed611984a90282 0x188222bc5970389 0x1f7a259c12d0b02)) (q (w 0x25ac10f44b78b7a 0x18841e28622843f 0x113429485ee8987 0x2ec4ef8a388993) (w 0xc3616f830c89b3 0x144e24a82bf0369 0x14a613686c30d2d 0x4b2295c65504a1))) (q (q (w 0xac40b1452f8aba 0x59416e81a51862 0xf8c0da84a3056a 0x144e06c8512836b) (w 0x8cc13a84d90fd1 0x5042dd800107c6 0x1e4031802a8a77 0xeac3e0880705f2)) (q (w 0x11439a80d1094e 0x195c38b899d0566 0x1fa405d8a3908da 0xb140a083e31016) (w 0x11b4234402b8bb2 0xb7422c823080c7 0x2ebc4ca81af05a2 0xac4a98af7059a)))) (q (q (q (w 0xb84202853b1146 0x2544348935108a 0x44df85bb0002 0x8c623687e881a3) (w 0xeae16282d188ca 0x221a232c00107c6 0x34423284698b8e 0x448d85bb0002)) (q (w 0x170c49440d18b76 0x16ec00080d108cb 0x144e119851281a3 0x121c30a85bb08a5) (w 0x1dc0c081aa88a7 0x228c0158869045e 0x34427382e108a6 0x11942dd88e5126a))) (q (q (w 0x246c2dd83e10b76 0x14bc2cf402b8b76 0xf860ea8575132a 0x12244ce83d716a5) (w 0x28e423687c108a7 0x252c1f187e91016 0x16ec273884507c2 0x34401589531236)) (q (w 0xb42015c5bb126a 0x16ec48d83e3090e 0x24a427f894a85a3 0x254c2e183e10a5f) (w 0x344273802b05a2 0xae2dd8935108a 0xb464a586311235 0x26fa29dc077140d))))))) (q (q (q (q (q (q (w 0xf2c504402b8056 0x174c13b85128a7f 0x217428289108a27 0x150e13d84a48a83) (w 0x20ca2a2c5c30a81 0x154e40985050b86 0x344015862f0a89 0x155e55d8b8c8a8b)) (q (w 0x225a2b4cad510ad 0x1fda2b7c7ff0a26 0x15ce0c081ab01e6 0x8bc2b9862f0add) (w 0x3d40aa87b28adf 0x225c48887f70b36 0x1ffc48c851309fa 0x2364273807713e6))) (q (q (w 0xac2a2856f0c5e 0x6aa2a2c0d109ce 0x244a2b7c9f303ea 0x151601585450c5e) (w 0x170c1f08a411259 0x155a2a9c4e70aa6 0x6d22a9c5530b86 0x36424482770466)) (q (w 0x203c48f88a70b86 0x8bc13983e10ae6 0x2af20dac23f0ba6 0x122440a80cd0fee) (w 0x1f9c40480bb08da 0x13f448845578c72 0x170c2ab85739232 0x27ca0dac4e7036a)))) (q (q (q (w 0x154a2abc82300ee 0x170c41c41b5836a 0x24cc29f81b28b27 0x18e40668ad9094e) (w 0x12244ce88150e6a 0x2ec489846d1472 0x164c43087e11006 0x15140da8939106e)) (q (w 0xac06884e707c6 0x21f4282884e836b 0xac2e382e48a7f 0x164c4304545836a) (w 0xf840d845538aa6 0x164e2e187d48363 0x6c627381b10b8e 0x155c0d885c710fd))) (q (q (w 0x139c0da85450aa6 0x217a0d8c02b01a2 0x170c50041b58b86 0x170c41e45458c2a) (w 0xf842e1881e8aa7 0x1514121855309ce 0xe6c1df83de8aa7 0x15544da85a70b3e)) (q (w 0x154c51e8921045e 0x142428181b509ce 0xde22a9c33d0a1e 0x15e42d282030776) (w 0x8641178273035e 0x9ba101c2ab0562 0x24621bcc09d01c2 0x228413b823309b2))))) (q (q (q (q (w 0x2fc4392813906f2 0x22140fa8c31034a 0x86410188410fce 0xaac15883e3080a) (w 0x9ac44d4203855e 0x24e42b7851301e6 0x167c2be820d0422 0x8bc0d785551006)) (q (w 0x28f441b892110fe 0x154c15582af0406 0x143c2848503036a 0x34427381b1067a) (w 0x8642b7402b8056 0x6c62e1892281a3 0x20ec1f08029128d 0x24ec27e81b08053))) (q (q (w 0x4273892f0052 0xa601585bb127e 0x202a015c07701a1 0x2ed417c82f702ee) (w 0x195c23689e70e1a 0x121c3f480bb1472 0xb841f181411236 0x12a449f809510d2)) (q (w 0x3462e18929137e 0x18fc3ac8c5905f5 0x12a436286c712ca 0x9920bbc2330282) (w 0x9d40b6817704fa 0x14a20d8c5dd0466 0x6c42344203859a 0x3444a982031146)))) (q (q (q (w 0x21a426385c31252 0x246a068c93f012a 0x202c06c84a30912 0xf8c0b6823304ea) (w 0x8242c241b18bba 0x84627784648413 0x228c253810d17e5 0x123c4ce80d90e6a)) (q (w 0x202c24483e31472 0x8bc3f4846d108a 0xacc166836e821b 0x11b44df80bb021a) (w 0x8bc24482dd0fd2 0x246a086c80b1236 0x13a42324219891e 0x844434810d1296))) (q (q (w 0xa42ee80d109ce 0x4e44c940d18b76 0x15bc0d680bb02ca 0xb2403b816f1132) (w 0x236c3ef85c7059a 0xb7415a85c3125a 0x6d42a280a1045e 0x13c4275800109ce)) (q (w 0xa4068800109f2 0x202c1e78ab68143 0x19f439a84a70f82 0x195c38b899d0636) (w 0x246c243846d1472 0x24fc05d82e107c6 0x18c13540d183da 0x297c240820d1236)))))) (q (q (q (q (q (w 0x4b40d888a315ee 0x25443480d112a6 0xac414a80290bba 0x2ec42281af127e) (w 0x28415788870fd2 0xf2c5a940638b76 0x11b451c85a7133a 0x73448d8555090e)) (q (w 0x13d4277894b1252 0x256273884507c6 0x5e445180d90431 0x1dc405856f092a) (w 0x239430a809510d2 0x7344e4409589ce 0x13d4277894b1252 0x11c2068c4e7108a))) (q (q (w 0x5e448d88a308da 0x21a403b880b0ade 0x139c04a895301a2 0xaac01485dd00c6) (w 0x2ec42281af11ca 0x28415788870fd2 0x8342cf40638b76 0x6bc2aa80958ade)) (q (w 0x1f5c3ef81f500ee 0xaac3e687e70f96 0x167c2aa891081a3 0x236403b856f041a) (w 0x734317885d021b 0x25720b7c00109ce 0x15bc40481790a26 0x5bc471886700ee)))) (q (q (q (w 0x427382ab035e 0x6c62ab881282df 0x139c05084c702de 0x427584f109f2) (w 0x21b20b7c02900c6 0x22620dac85f1392 0x4e42cf89a30aaa 0x15bc0d6820d02f2)) (q (w 0x47403e8ab68423 0x1ed446f87f90433 0x259c4ad821100ee 0x1c5c38686550cfa) (w 0x139c1f1846d1472 0x7b405d800109d6 0x139c0e681b5021a 0x43600084eb09f2))) (q (q (w 0x5e42448abd1029 0x24642b7880908da 0x434471886700ee 0x139c1558295035e) (w 0x2ec00084f109f2 0xb840b780d10362 0x13c427c84e70142 0xa4031800109d6)) (q (w 0x6bc0fa809481a3 0x213c442897500ee 0x17fc0688875102e 0x139c05082af0556) (w 0x427584f109f2 0x246a031c02900c6 0x16ec03183e30756 0x13dc0004095937e))))) (q (q (q (q (w 0xa403180950143 0x18e28c83e08053 0x2560d782b10965 0x5c00680130e01) (w 0x249c278892081a3 0x5be13b8bfc821b 0x6d628b851911c9 0x3132102c2050b3d)) (q (w 0x13bc11e421182ee 0x8161068204847b 0x124a155ca590eb5 0x25ac4b842f789de) (w 0xdbe2ee8a148637 0x66a1bcc13b0491 0x36c18b419b80c2 0xce0198088862f))) (q (q (w 0x2e2a044c4990849 0x14941c543ab8882 0xf3e27788428717 0x1e4a20fc445083d) (w 0xb8c45d44698882 0x123e0e786a688e3 0x16e2249c5dd13d9 0x13e462b42df85be)) (q (w 0x13662838bec8967 0x313227ec42f1851 0x177c04945098bbe 0xfe058803e8127) (w 0xe3a091c42b0245 0x14341ea438f8bbe 0xae290802a87ab 0x2a32289c2750c89)))) (q (q (q (w 0x9d434a45458bba 0x114621484508aa7 0x5da1a1c5210685 0x17745d9417784ea) (w 0x165e0b888b68adf 0x2fa22d0c0bb0f2d 0x13bc1da45b189de 0x128e2f084a2876b)) (q (w 0x124a17dc14105f5 0x9d4284449389da 0xd36178834c8a13 0x165a0bbc4ef02ed) (w 0x9d417d45978bbe 0x16e617888ce85f7 0xbea1fdc2f107f5 0x24a2f9c9f90c7e))) (q (q (w 0x317a2fac25f1696 0x14545a087f70786 0x17de5a584ce8a2b 0xa22fdc7650aa1) (w 0xf6223bc5bb08ee 0x159441643d98852 0x180e05d87d08bfb 0x18163eb80bb10e9)) (q (w 0x1f82303c31f1115 0x13ac430460d8176 0x15a230bc83910be 0xa22b4cad51722) (w 0x24e2014c477085a 0x21fa216c92d09d6 0x244a30cc87d09d6 0x1dc502463d9356))))))))) (q (q (q (q (q (q (q (q (w 0x140c27588dc8c8b 0x236c27b89208ca7 0x15d426e46538ca6 0x43232bc137109a) (w 0x674136410d90e6 0x238a32cc181033b 0x13c446e465d80ee 0x141c43e465f91c6)) (q (w 0xb342614661909e 0x198e01a84028987 0x147c20880550f11 0x30c40f2816280ab) (w 0x11ec3bb4411834a 0x81c0b4466b88f2 0x19b61748788840f 0x19be14b829d0d49))) (q (q (w 0x2944471850111b5 0xdcc1bb849c8ce7 0x11e423d80a2893b 0x19d607087f688f7) (w 0xccc27283c900b1 0x30c06387408667 0x36e06d8ae08187 0xf263ba88d304a1)) (q (w 0x192233bc09d04dd 0x1a3633780b1016e 0x144a347c233134d 0x2dc2c7469193f6) (w 0x16c42c68bda8b1f 0x2bc2349c4a90282 0x254a11bc251046e 0x293a34ac94b0c62)))) (q (q (q (w 0x1ca234ac6950c5e 0x5b43cf4697841a 0x30bc05b82fa8d3b 0x1b1c4ed863f0eb2) (w 0x2de13a82330d8a 0x25a34fc3bd0b45 0x4e431283c705a6 0x6bc124857d042a)) (q (w 0x59415a82dd052a 0x1dec365879f12e2 0x8bc06c82330f0a 0x151c0a087c8812f) (w 0x9dc0df81328c4b 0x1a7606c869c837f 0x1a8e2d28c0707bd 0x1a9e3de83d311b9))) (q (q (w 0x1aae06c8aab0265 0x1dec365896715cd 0x14142e985eb0f0a 0x30ac2f546b184f2) (w 0x6e40de82d48d67 0xac409680ee85ab 0x1ad613a84a481df 0x1a6c32a8b15185d)) (q (w 0x5041da823d0ea2 0xed60b6823309de 0x9bc0b280cd1321 0x1d4c53046cd84da) (w 0x164434946cf9586 0x17da349c16d076a 0x17de34c82650b66 0x2362101c0ef0405))))) (q (q (q (q (w 0x2c942f546d18866 0x1b560b68ac28da7 0x141c0a182f50979 0x10345528ac28287) (w 0x1b6618a896713f2 0x168a32fca3d0cbd 0x2a4444945898b12 0x1fea36ec6d50926)) (q (w 0x297c15a889312e2 0x1b744788575132a 0x1e143bd86cb13f2 0x21644dd854317f2) (w 0x1b762e985c50052 0x187c24086ab0ff5 0x1dec4fc84930aca 0x140c2e280290266))) (q (q (w 0x146c1f046df862a 0x2c3c44986df11e2 0x8bc2e3887701de 0x18e447e88f70dba) (w 0xa42e288270c5e 0x235447689b7085e 0x170c01485c511de 0x1a6c0b688d08dbb)) (q (w 0x1b7c2e388768dbf 0x300c3c2877b13f2 0x23bc28288f304f2 0x1b7403188f110b2) (w 0x1b8e2e28029104e 0x18c37182031125 0x18bc31c88fd11ee 0x23b436e88270862)))) (q (q (q (w 0x1a4a101c0290b8a 0x26da349c5010d6a 0x26da101c0290406 0x170c10146e38052) (w 0x1fec24480968407 0x224c2e3887711da 0xa44138203022e 0x4cc3c286550b8a)) (q (w 0x224c478827709d6 0x171c08b806310ee 0x18bc31c88fd11ee 0x1b7441388f90862) (w 0x1714477820311da 0x80c36e88b90052 0x10c436840638b86 0x50457a86de812f))) (q (q (w 0x184c2a387c88407 0x269c11b87748a8f 0x223441142378282 0x34c63546d1826e) (w 0x14f4249892e8dbb 0x1aa40fd8b6e8a7b 0x124e29e84931586 0x14f649c84f711d1)) (q (w 0x1aa61b4804f06bd 0x32373c7b30201 0x1342374c3db07ba 0x9764fc881904ba) (w 0x1c0a268c18104d9 0x2392375c643070e 0x269a376c91b085e 0x4ba379cc2f0d1a)))))) (q (q (q (q (q (w 0x16dc4f3470381d2 0x50428382f11052 0x1c660398c6e8e13 0x136a393c2f11651) (w 0xbc42d0472b8aee 0x1cb650f83f88b43 0x1cc616e82930399 0xa2a3a1c16718b9)) (q (w 0xe5c03f428b820e 0x1064545833680ff 0x137427082710aee 0x136c02b8188872f) (w 0x290c307457789ba 0x2544315891a8e93 0x2774566447788ee 0x1404260474d8176))) (q (q (w 0x1d7e5f283388ea7 0x15743b0c2b10c25 0x1b8e371890a8ed7 0x20aa3b6c2f11615) (w 0x28c23b7c063141a 0x18ac4a8477f977e 0x136a3c6c0630f17 0x2623c7c57f065e)) (q (w 0x15c06e43c7878e 0xa7c1bc4793966a 0xde621c8b80853f 0x2e1a3cac06311f5) (w 0x18ac47d47978b56 0x16ec31b88fa8f33 0x23f442588f711da 0x1e942dd87988f4b)))) (q (q (q (w 0x18ac476479991da 0x122421786cc8f4b 0x16f416688ef11da 0x1e6447887a511fa) (w 0x23543fd80e911d6 0x16ec47d442f94ce 0x10be137842f0d9b 0x1b3421782cd14dd)) (q (w 0x2b1447e442f91da 0x10bc47b88ed0c62 0x1e5631b87948d9b 0x10bc47b80e911d6) (w 0xe42217c8ed0d9a 0x147c2cd43918b82 0x2894038866c8b37 0x19b633a81810352))) (q (q (w 0x14da366c53113e1 0x68c0d4822f0b96 0xca409b84e08f33 0x126405147a59056) (w 0x18c43c47a98936 0x9ce11782728f6b 0x11c4377821f0cc9 0x73c0cb421f8642)) (q (w 0x1e1434d813d047a 0x199209ec77d12ca 0x2c043b382650472 0x42ea821f0ae2) (w 0x73e3c286cb0ef6 0x98402080a717c5 0x165c63684b304be 0x1b2c0b682790baa))))) (q (q (q (q (w 0x4dc27240418d36 0xeac50d8422814f 0xd2210fc44101d2 0xe1211cc3af0626) (w 0x99211ec4990936 0x190c0a481730d5e 0x20ec40e86a10d12 0x111419c41498ba2)) (q (w 0x441c284210112 0x2d44a2425f847a 0x12ce1f383f8870b 0x26f2332c62f1099) (w 0x20742d983e518da 0x11ac63243e59076 0x7441f28a3907f2 0x20740b7824d0502))) (q (q (w 0x1e1432a82331076 0x1dec4fc877d133a 0x21020e8c5df0bd6 0x18d442442818c72) (w 0x1a2627b86d287cb 0xa060d1822f0501 0x20ba357c4f90bd5 0x18c442046d38c6a)) (q (w 0x20cc26488228ecf 0x99434c8177062a 0x5b41f182330bbe 0x1a6631b88408993) (w 0x155e19e85350aad 0x13dc0d8c4f90361 0x13223eac00109ce 0x2c00a86f10d6a)))) (q (q (q (w 0x48400c44c98022 0x212426485570e02 0x2c00a80d90052 0x302c34c41218022) (w 0x111c2dd8849105e 0x2c3f781210e5e 0x1a42090c011002a 0x13ec10884d9056e)) (q (w 0x299c41144c98bbe 0x15242a787250992 0x1ad42de86ff076a 0x16ec42481210de2) (w 0x1fbc008800b002a 0x4842df87048243 0x486008800b002a 0x1714264c6d31091))) (q (q (w 0x4400a800b0e0a 0x5400581211196 0x1ca438546918022 0x131c0e082b5057e) (w 0x4400a800b0fde 0x3340658b368d33 0x1a6428482631026 0x13c42f587850d96)) (q (w 0x8cc2ef823f1082 0x1f5439783ed04ee 0x2c09088cb0d22 0x2fea34cc011002a) (w 0x1c2c1c5825f047a 0xad415f80cd1066 0x27e428482650406 0x1df43bd86cb12ca))))))) (q (q (q (q (q (q (w 0x5b435784f90f0a 0x4d434c888d0de2 0x8cc2ef84c7026e 0x1f5439782770fde) (w 0x2c09088cb0d22 0x1f2a12fc011002a 0x20bc1c381d10176 0x1c0427b8623047a)) (q (w 0xafc38582b504ee 0x1fbc0058011002a 0x97c34887d50e5e 0x5400581211196) (w 0x8742a841d18022 0x52432484710ec6 0xd441c68145028e 0x12a4178876d179e))) (q (q (w 0x149c0d186ff00b6 0x3540b88273045e 0x98c5188813019e 0x4d42c581d10a12) (w 0x8cc41d881d026e 0x1e1436586910fde 0x1dec4fc877d12ca 0x13dc2f587830dfa)) (q (w 0x232c13b825f0e02 0x4400a800b0242 0x18e441741498bbe 0x5400581211196) (w 0x4860a488410022 0x10dc0a4c5c50e09 0x440058015105e 0x6c627381b083a3)))) (q (q (q (w 0x213210ec1d10991 0x10c4417423d8c4e 0x874090425f9056 0xd462dd8848843b) (w 0x299c37886931081 0x4400580150aae 0x10d4417438d8bbe 0x209c37f838d0e02)) (q (w 0x87442285bf0b7a 0x4400580150242 0x48c23588488243 0x16fc37f8063104e) (w 0x2c00a882f0b7a 0x334506882b0022 0x2102091c1bb1292 0x208c53385bb1526))) (q (q (w 0x1cec11d884d0246 0x48e00a80110016 0x18c424823b0479 0x4439d8a0d1056) (w 0x48c465800b002a 0x4400580150242 0x48e2e388168243 0x205c09184c90049)) (q (w 0x1d9a090c121004b 0x232a10ec82314ce 0x2c00a821d0c5e 0x48c1f2421d8022) (w 0x1dc16c81a28247 0x4d415a85091026 0x80c37f423d826e 0x1ca436885c30de2))))) (q (q (q (q (w 0x1b2c4b289f9047a 0x4cc3c2877d0ef6 0x9dc31a884903a2 0x131c0e081b10246) (w 0x874385823b1046 0x48e0058011002a 0x16ec42086371091 0x208c091884514ce)) (q (w 0x231c4fd84d88247 0x6c42de88328363 0x209c11d81230242 0x14c413941b18b7e) (w 0x1bd44fc85670e4a 0x12a427682f10692 0x6c440985bd0dfe 0x542df8827086a))) (q (q (w 0xc4c1e680110016 0x8ec2ef81210246 0x4dc09a82808363 0x7060338744826f) (w 0x1a2402d81370de2 0x6c4465843b04ee 0xf34008800b002a 0x177c09081230626)) (q (w 0x1994012c0250476 0x211431583508243 0x20bc012884d0242 0xd42090c73f004b) (w 0x48e31c88450c6e 0x4400580150241 0x4de13b896e8243 0x1af20d8c51d0bdd)))) (q (q (q (w 0x74611986b70be6 0x12e2091c123105d 0xffc2d9846113ea 0x16ec31b8706843b) (w 0xdd41c0837b1846 0xdec628423b8246 0x232c091838106ea 0x18c4a8423b8476)) (q (w 0xa06286894a847b 0xd462d785ad0759 0xe3656280531559 0xeb607080e50e5d) (w 0xf3626687570cd1 0xf96574800d0475 0x255225cc2a10e99 0xfd2264c02908d6))) (q (q (w 0x14364ce8965124a 0x1caa2abc5bf11f9 0x79426b432f865e 0x99a26bc1b903ba) (w 0xe4331426782da 0x5b418a85f68acf 0x17144aa45ad8bc2 0x12a441445f38c6a)) (q (w 0x299c4a945f78282 0x198e21a843711d2 0x108a332c07713e1 0x17cc4a946698656) (w 0x17ce33188fd0aae 0x12a41e7816d13f9 0xbd40e8466389de 0x177c11989a70cc6)))))) (q (q (q (q (q (w 0x1a262dd84648cc7 0x25ea239c55f08e5 0x38c2114691965a 0xdcc1be847e8d33) (w 0x7bc192800c88ff 0xef41cd80a283df 0x18dc43d46d388b2 0xc22388788de3)) (q (w 0x26c2382c87709da 0x1cae443887b0c56 0x21fa378c6f11361 0x302c42585bf0e0a) (w 0x16f443e86f1110a 0x1c16443872b1116 0x1cae43d83d30f59 0x1d6c3d686fd1571))) (q (q (w 0x2ae239fc565105a 0x12043d684a71442 0x2a3c437873f0c3e 0x29241a68879088e) (w 0x16fc43b8a1908d6 0x21f4330887f0e56 0xcf44d885bd1096 0x26c21a6c84f10f6)) (q (w 0x21ec1a688850c6e 0x1c144d8887b14e2 0x82416e434d910e 0x1bc444342098c42) (w 0x198453388848cc3 0xd36443834d10ea 0xa444489971591 0xd3400084f910fe)))) (q (q (q (w 0xa41f488888cc3 0x624167862087d3 0x4ac3c985750de3 0x21fc33083e91116) (w 0x4282853f09f2 0x4ae0c7858b069a 0x156c444863510f5 0xfa61ee834d0b4e)) (q (w 0x133c4638041039d 0x25944fc8c59105a 0x1e143be877b027a 0x12a443d84370bd6) (w 0xe1c1f4852510fa 0x2b3c2c5888110e2 0x5b419e85d50bc6 0x2c6c43f84f910de))) (q (q (w 0xd3409588791116 0x12ac187841c8083 0x18d4444413d82da 0xfa643e85c3039f) (w 0x17ac3bd89f9027a 0x17542f18acf086e 0x2c6c43f84f910de 0x4ac43c87a9069a)) (q (w 0x1ab41c5887c827b 0x7140cb85650272 0x27e409e8041042e 0x17ac3c2877b0d36) (w 0x5b427c887b086e 0x205c2228b1b10fe 0x2b3c09588791116 0xd3443785d50bc6))))) (q (q (q (q (w 0x12c417883e88083 0xd3421c850f0f5a 0x17ac3c186fd10f6 0x2b3c28785d50872) (w 0x10443a834d0bc6 0xb34454404190de 0x21e44458041027b 0xf745c240418256)) (q (w 0xc2e2e4830a8257 0xfa6317861f1115 0xefe36983bf10f6 0x26420f818d1119) (w 0x2bdc020884f07be 0x2214445857d0aea 0x1b4c31c862f07d2 0x11ec43b839b0f6a))) (q (q (w 0x2e2a1dfc3bf10f6 0xefc0e7441f888a 0x1e4c19b43bf90f6 0x1d0c1324337966a) (w 0x196229fc5b707ce 0x2c045b5466183ba 0x30943d48af28da7 0x1ed42c984e70aea)) (q (w 0x164e2ff89b1110e 0x18642c982e51115 0x170c2ff89b1110e 0x186603683608b27) (w 0x1dea382c2e706c9 0x18e444343b98772 0x1cae43d85ff1362 0x26e239fc3731161)))) (q (q (q (w 0x17fc4d88887086e 0x26c431788868e8b 0x2ffa3a6c87b0bfe 0x156c1ee87578a66) (w 0x213a3b1c72b110a 0x1cac44287630082 0x222c3d485c510ee 0x213a3b1c7b50e9a)) (q (w 0x300c1df87578eae 0x27e42ae877b0c26 0x46c4bd81c701de 0xfa431785651116) (w 0x205c3b1887b0e8a 0x22142e1887d0b26 0x21fc2e8830f0e56 0x26c444387b50652))) (q (q (w 0x11143da841d0bfe 0x1043ab411b8f6a 0x171443b872b110a 0x46c3d483dd0ab6) (w 0x1cac44287b51116 0x17fc4d8888705ca 0xb9624d861e8237 0xc440e943e98af6)) (q (w 0x74e4b28bcf0eda 0x184a188c511065d 0x164e2ad832f81de 0xa440b4855d065d) (w 0x187c2be881708be 0xa442c980a28523 0x164c3d440a3902e 0x222c3da88170146)))))))) (q (q (q (q (q (q (w 0x18742d140a38e9a 0x213c4e2822f0523 0x1ea42ad804101de 0xefc44587b5102e) (w 0x1062ff89b1110e 0xcbe21280f50839 0xcbc18782ab12f5 0x10ec28187ad07a6)) (q (w 0x187c2b2811b10ea 0x2bcc43f85d10f6a 0x17fc4d888871116 0x11ec43b8a490082) (w 0x46c3a6887b0146 0x1ed40e7404190fa 0xfa444540a3880a 0x108a020c62f0082))) (q (q (w 0x3ac138411b866a 0xc60638030839f 0x195405d8a1f1471 0xaae39a899d0e7a) (w 0x11141e083290e09 0xa340ef8206877f 0x108c1ac8b8283bf 0x131c249420797be)) (q (w 0x1c03583b0851b 0x113422385c103b6 0x8ec39241db8a3e 0xd6609188408477) (w 0x11ee42c802910b5 0x15a4434828111c9 0x23e4014890a8503 0x15a622487188927)))) (q (q (q (w 0xbfc2c9c3dd06d1 0x1c662b087608e0b 0x2c6c411843b105d 0x48c4208025106e) (w 0x1bf40e083788e4b 0x208c4098c030f06 0x2c6c273851b061e 0x90c32b8575014e)) (q (w 0x5430a8025106e 0x48c42080110016 0x29e39282cd1036 0x48c42085190cad) (w 0x212415080188383 0x50432a85c5144e 0x146c2f588130f0a 0x205c32b827709ce))) (q (q (w 0x942e688370486 0x2c00a8615135e 0x175409188410022 0x66166812d1036) (w 0x427386570241 0x185400c80a71056 0x6609681231082 0x4b400c872504bd)) (q (w 0x140c27b82428033 0x83c1e340258246 0x48e2dd86e2814f 0xd62107c0970dd9) (w 0x76403f42438da2 0x97e139835880ff 0x27a2139c0e90759 0x9d41da43798596))))) (q (q (q (q (w 0x4ae292812a875b 0x1aba06dc5e101b5 0x8cc17d43b58ba2 0xf1e0c7869285f7) (w 0x143232bc2750cc5 0x13bc2fb450d85e2 0x8462ef82108bef 0x972331c5df0d65)) (q (w 0x13ec2d6425d8bbe 0x1a4e2ef86d28b5b 0x80a2dcc4390b71 0x13bc36f420389de) (w 0x8de4ed82368d5f 0x24da171c2e30a7d 0x24aa29fc8e709ee 0x2fda359c93709d6))) (q (q (w 0x1344163809d03ea 0x25320fac25f0302 0x24da268c86b0a16 0x21aa368c94d09e2) (w 0x652369c92b0a0a 0x9441146df9406 0x239c287886a804b 0xba45cb873a8ddb)) (q (w 0x24441e789128e4b 0x1d1657e81968e57 0x424047808b0619 0x2674092812907ea) (w 0x1c8438d88d90d0a 0x2ed42078a670166 0x1ee415f80d9067e 0x247423a83e3122a)))) (q (q (q (w 0x12542ec87dd0052 0x39c3a0430d8ffe 0x31412a433f81c6 0x1d3621c85ea892b) (w 0x249c43382111265 0x1d7c20e47579142 0x1d862d98b7a8ebf 0x279a3b1c75905f5)) (q (w 0x25a23b3c9e10b6a 0x1e143bd86cb13f2 0x174427c816d076a 0x5b42ef85b08f53) (w 0x6041a183968b63 0x1eb653388e6872f 0x1ed648e8b2312a1 0x6ca3e5caff1239))) (q (q (w 0x2445128c0503ba 0x77612b88490e0e 0x1b423eac0e11589 0x2124336853f0c8a) (w 0x19d4359464589ce 0x19140a6814f03ba 0x5540d6464589ce 0x1acc1c181dd045e)) (q (w 0x6cc32c80e10da2 0x38627388490c8a 0x1eac4ca85590031 0x15d43594155845e) (w 0x129c1e585cb0b4a 0x2ec399822f1112 0x2e6c159896715fe 0x2b5c3f5848908da)))))) (q (q (q (q (q (w 0x10a407088a5101a 0x427385d3123a 0x1bc2070c7b512a2 0x1e4c06e8575132e) (w 0x134436984f9126e 0x43da80e110d6 0x7762de80e192a2 0x24ac280884b1299)) (q (w 0x77643580e103ba 0x13bc322c5bd1255 0x21ac07081dd126e 0x21ac28387ac83bb) (w 0x2534070864501c2 0x196428086448cb3 0x2472322c86b01c2 0xbe40e846598c62))) (q (q (w 0x19d605d87ea8cdb 0x28e2368c46d0fd5 0x20343e1846d08a6 0x247421483e30fd6) (w 0x3842e0888908a7 0x12c43e146f1929a 0x11b452287130df6 0x299c4738adb0fd6)) (q (w 0x21ac48e842907c6 0x1bc42de892b0c8a 0x13f40e946f181c2 0x13b423186f50e36) (w 0x12a422886d912b2 0xe444958adb126e 0xf8c20288cd0b7a 0x384378891d0852)))) (q (q (q (w 0x2ec4b941d391ce 0x2b143f58ad708da 0x212c47380f5126e 0x1bc448e8a671816) (w 0xe46229894d01c2 0x10a453381d30811 0x1764229894d01c2 0x24741c88955090e)) (q (w 0x74c4d880e083a7 0x289c34689a283a7 0x172447d439184ee 0x2c8a204c6d303a6) (w 0x1024486891d1636 0x134443584f9126e 0x38c38344098dda 0x172c447445381ce))) (q (q (w 0xdc29987ca88c7 0x1c1c195807702a6 0x74c48684450182 0x121e06285cd11f6) (w 0x2d740d68599162d 0x1152268c53308aa 0x2bfc29984d10652 0x39c2298151123a)) (q (w 0x24342228b3701d2 0x1dc2e688fb03a6 0x170457f895088ab 0x14cc4f844d1923a) (w 0x2544243807709a2 0x17044a884550b82 0xb5c5b2895488ab 0x24743178aff150e))))) (q (q (q (q (w 0x2f2c4e2448784aa 0x25540e380190932 0x52c424862f15fe 0x5443838453015a) (w 0x23ec0e9890d090e 0x2d4a243c91d0b9a 0x71c49584810a1a 0x212409c814b02a6)) (q (w 0x134416980a489a3 0x8bc60f87eb08da 0x24743178aff12aa 0x23ec2318439090e) (w 0x29622a88e70b9a 0x294243c5c112a1 0x2b6c24089a8814b 0x6b40d1852717b2))) (q (q (w 0x8bc4aa8c1f09a2 0x24342368aff0c5e 0xe0c3f580af03a6 0x3ec06280c10e0e) (w 0x254421c8463014a 0x23ec22a88e70b82 0x12aa052c91d0b9a 0x307c418893702da)) (q (w 0x129c00e830f15fe 0x126424d84231256 0x1ce421085cb0902 0x17ac3bd878313f2) (w 0x212453c85d504f2 0x10dc052840910d6 0x24743f5846d090e 0x23ec0e9890d0c2a)))) (w 0x3838b9a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,761165517469425716),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,140200551743609),(14,1135026966690889852),(15,1035947774888738918),(18,900809544128471145),(20,16979255381),(21,1040442027324833961),(22,103366240837765),(24,990910679572619397),(25,13221855373),(27,574473094970082794893888102536),(31,130869245478019521155612691),(32,626470506071717871002340565044),(35,1148543264204030006),(36,130868802688602808906743815),(42,75264155630653003640676503),(49,2072663),(52,69825431593047),(63,1207024624592855044),(64,17114259479),(68,1148538315932745878),(72,9297839136966555172918),(73,108202919607636518030991401),(74,1148557008704086178),(75,109959283679319),(77,981897982156013608),(78,105015642783906),(80,544992185599828041),(81,810714459890442292),(82,138550613188732),(83,14966841487),(84,1010191111469124477347149619227),(91,93997782959210404992327709),(95,138546586198112),(97,117107988676704),(104,981897982156275784),(107,119860593524764),(109,93694961005834405560000519),(110,1148550411634647206),(112,1135043453861421141),(119,1148557009375174818),(129,10478448742390829391892),(133,140202632405191),(134,1080990369707925609),(139,9408979020801029513378),(141,1040450275608019079),(144,1884323),(145,16980295800),(147,10939727924),(149,1085493418036633776),(150,140200551743650),(151,127008023060630),(152,140202631151644),(153,13872496536165005320245),(155,93696215663658443332821014),(158,17114521783),(161,13134536697924534214661),(164,1139490979067232340),(170,9408924972111029936249),(174,810742502202318980),(175,1026915284316102788),(176,1026919682362613892),(177,1026919682631049348),(180,102266259734690),(183,11363739317949035880468),(186,136900539842632),(187,93997782959226897801060393),(194,15503646895),(196,819750800968704134),(197,1035923583082487942),(198,1035927981531652230),(200,76171219038349435975631020),(201,103915996954786),(202,76171219038349435975893196),(205,732891938021731965830582026247),(206,1148518521837502626),(215,139100905914530),(216,136904701575369),(217,1148518521837469846),(218,1085495618804056136),(219,130869429986006400537894943),(223,299612924825390811113144623135),(224,127007083225214),(225,138551150149807),(226,1148550412103983266),(227,140202632118434),(229,16979329076),(230,132503634845858),(231,118209782268051),(232,93393320049403090404974596),(233,138546787311701),(234,1148550411634221218),(237,9187519005580168863910),(238,77078318916118673667842133),(239,105016045478050),(247,8043748802220925706402),(249,1148548759145513122),(250,1044962119425368233),(252,10551960974367977103386),(254,93696104703966975552249871),(256,631425591254555267487008948396),(257,8783169831047500055721520677691433),(258,1085497268139057319),(259,8597218685024631701641),(260,9408920467960103420092),(263,136352864346199),(264,2109625644956379683443027552411689),(268,386578382959305066761281567924922548912145),(269,14610330271413866733609),(270,484618587817152357510885721671666388992020),(271,8486470664937690030214),(273,33853833920188962826453008),(280,1116958684795871317),(282,6711672884),(283,567608270036801927830922425464164473708550),(284,59489605733910268203474826212166672452),(285,131951194325124),(286,136347764326487),(289,11342733384),(291,13134590748268901998628),(302,8376907544552654404374835960995895),(303,15570641059),(307,767558491468895913001538101270),(313,100615448461398),(318,1116958684124471319),(320,1117024662406365289),(321,89467041542035768988737574),(323,13134550211474074664996),(324,139654956302436),(325,1032478867289171909012273487901),(326,487305287043602413890328299680920874065986),(328,77077913394048259457540272),(333,140200014544992),(335,93091900048575593386975273),(337,59490173641381890570256842944502349860),(339,309521886043736398337828888605),(341,874014987433613924766583267357),(345,292182262422707962826025254932),(348,107599010140684363212816420),(352,11363757331797856657444),(353,17614360195764928077432756408097587204),(354,1116958684795887703),(360,136355549012088),(361,792729753027379335),(362,139650796011693),(367,30225949719762040749342724),(368,67),(369,3456776136663428424374814765077279076367122436),(370,140203706212559),(371,108312969494662),(372,896305396087570564),(375,107599010100150317097787465),(379,314467903544966805623409025044),(381,886454532439467932373360123908),(382,596741507091464576815783280772),(389,959378884239335556),(390,75260318176399336929927223),(392,1085494519158989007),(395,1785067471473855432441669295087623),(397,124824800887933254664364063),(398,108202698242201285713911815),(399,1143983580289343509),(400,12027664488512367419398),(401,65289669028073076425818245),(407,14899929286),(409,8523328098446211088519),(411,77077913371533560258347208),(412,1035941177416278150),(413,1035945575865442438),(415,118207634505824),(417,8523373153686153199785),(418,76775681952659249403863214),(421,1866199586675493380595453123526664),(422,12080578612),(424,304565894498710824090293936201),(428,1966243),(438,851280947035054242),(439,103366958029716727928602697),(440,15053020595190753755202),(442,923326993851793540),(444,100617059377302),(445,932334193106534532),(447,846786653761943454492976930847),(448,986377388634980484),(449,9408974503457372422268),(450,14647097636781151133702),(452,16710926432),(453,1085493418036633764),(454,17114259591),(455,108203030288100962167349295),(456,51177732271744540592822693277680771078),(459,72846340961482432224559273),(466,1491011),(469,122060220833975),(470,3984960646211910934569),(471,108203214755541699263078479),(472,70126110063686956488917124),(474,13872496535615249514537),(475,122610379292876),(476,113945612425733335698677830),(479,70126220901794977823129734),(480,127008023060627),(483,35667481106718509660282921),(484,4650124638327832933150651936424333198844305444),(486,19608344260406572436133050232445648910),(487,13134545706772720951337),(490,99136086568917154631327761),(492,109957136179285),(496,9408979020804318355618),(498,8855419053362740609158),(500,140203907539151),(501,15052948535398095282194),(505,631425591254555265834251837612),(507,240188780772717486580787871764),(509,102762421305909871135760404),(510,900766659550552085),(516,1134999473396588649),(517,574473699433001609407595872390),(518,12617996333166656798742),(520,71637415128336662732808358),(521,1148536666665377990),(527,122060220735671),(534,9371981942711529709673),(535,136903426236500),(545,1026875696326549525),(551,896316942033502340),(552,255046177048825345263880806473),(553,1135025313731870844),(555,1148550411768438946),(562,139104864895076),(563,136355548995704),(564,118211795378312),(568,32039670540121858879045636),(569,8892375591354986004653),(571,1116962534630023253),(573,1139528367697362984),(575,16913244367),(579,138550612820088),(582,136904701575337),(583,37480832969660160073408558),(584,9187564016281567674422),(585,1139547059529613432),(586,103366241058949),(587,139654687866980),(590,14967029965),(591,139652943814862),(592,9408924972659309617328),(593,1906764406487333341657515841339414),(594,11274756136),(597,13208413748962578186278),(599,16783369646371238462501565343279161364),(600,812120101421584147895967621137),(601,12544200349672429223955),(603,16710926364),(604,309511609325692409056575504413),(607,140200014823574),(609,17114456247),(612,9371513496330056687701),(617,8855513643798457016494),(618,9408960992659094560936),(619,9372031484513433788581),(620,107598198429891477224464425),(625,8781695141207319584934),(644,11437445230550093045801),(646,1032473428561973812063675949092),(649,886396201694690895436865437737),(650,8523427204029648134313),(660,1035932380517818536),(661,15975150614599996571668),(663,9150666049822886010953),(668,9150634525732254580777),(669,1044945626616668329),(670,9371981927318366920809),(671,9298194951023394496617),(672,1026913082138239072),(673,92367097372725),(674,1022569908321500267456127115302),(675,5131994380165136282459311975104548),(680,13429788193594314162220),(681,89767428043307229095829545),(683,139654687866964),(689,1135037413527748780),(691,990910679572848773),(692,117111478468741),(693,314470321470415540720478142508),(695,2231322579063310946033274303594518),(696,13503584177088541343790),(697,1080989263015518304),(699,8781695141205104771240),(706,1080995317645164718),(707,1144046262788145329),(708,628946386445504106124769886382),(711,93091014604860055328366597),(713,72846340893921841952358536),(715,886458763716739079472035536943),(717,9187518980837935972488),(720,2535581006341135292618279110483997),(726,2089306092919866334079714331009046),(728,272377942209133271887645114409),(732,5131749246880417983070683349295145),(761,1144046804959764569),(762,18278994567678179608431527191204118550),(763,255046175978743030759926603796),(765,15053101672080754704428),(766,13208945173718607781929),(769,819701865049923605),(770,900818887225442325),(771,1144013269855019029),(773,52782397054999),(774,1035883995092918293),(779,1035953269896061033),(780,7969930299079227113607),(786,586820152427797783963521949737),(798,1035953266741813344),(799,3481897),(800,1769950938648330244),(801,1787965337157812228),(802,9297915686063780323413),(803,124824616379946375282081811),(804,1823994134176776196),(805,1842008532686258180),(806,9924825742699498405954),(807,1032474637598514425730978979908),(808,3514653),(809,1035953272043544681),(810,3547445),(811,255046176163273525740431646761),(812,138546988941425),(813,118761685573767),(814,1080956828496298056),(815,1080990367828877417),(816,77077544220450713630974114),(817,2454443940286366640565195148410902),(818,1085495067035377828),(819,128452426897000134244352014),(820,972895730502123655),(821,9335169515514951745656),(822,765078077844845233383405953065),(823,14905446626656480772125),(825,1080989268317118505),(826,1134975281522974741),(827,100616857993366),(828,17114316911),(829,139104864895060),(830,3547421),(831,3383583),(832,38365811920806453636391324482660539411576364630033),(833,15827729787694709129230),(834,3547423),(835,231981141728482844655400983932343267865469223761395716),(836,16979525732),(837,247607956756593339174915981316),(839,93091014622876103441031209),(840,2454463749140420897138420352598072),(841,7261870192367526728186649626689543),(842,139654621692001),(843,9408920472909516357799),(844,118761685827731),(845,3547433),(846,8376890210369236453171560085528607),(847,8892402629996657107120),(848,1783483730447679532),(849,631422266597870847969235288240),(850,1819512527466643500),(851,1035937872303890513),(852,8560262142083443753095),(853,2454429081983027260147209089753119),(854,13208413752811003355174),(855,8783169755489636329807197258555433),(856,2454421654342791547861161648398358),(857,9298194966416557285481),(858,92362802389045),(860,36572293687334791498874900),(861,3449141),(864,1026930671908069381),(865,12617900199),(869,3547447),(870,1121528809709142152),(871,2089338279360887753965761592606728),(872,1134975282328608853),(874,108202661339699891323461673),(875,3350845),(877,138553432187084),(878,14647106643980540108804),(879,76171219038349435975893189),(880,3187015),(881,139104865665144),(882,139101979844796),(883,574469467639091002962051399812),(884,1085487370991116421),(885,507587455961990950705516560388),(889,419245490366227132103114929496340761387014),(892,3449161),(893,3481929),(894,3514697),(895,1026900988382969956),(896,900800198816596040),(897,127008023060663),(898,72846340893926240267346056),(899,1134987379439861884),(900,2048766032816022954160487756275732),(901,1143994578694602878),(903,12282355862),(904,108203214782563847118823462),(906,2535551290943898797158613677056029),(908,139102986543277),(911,3514711),(914,65289927088805083517845558),(915,13134563722822712729673),(916,1148549861811404974),(917,107602884474849399105036329),(918,6896781864114308599323804630949908),(919,963850593599782998),(920,1085471976418721946),(924,3514721),(925,819735405523927094),(927,17047478477),(928,80273342496864),(929,2150098843603716459575852614696964),(930,421999318811389578267941264858316764659748),(932,7707912408426216663415356075507772),(933,3121509),(934,113643491687322916473086008),(937,107598567396306944564469796),(939,326709292173819791842083305575548046475317),(940,3481959),(943,8486502191785355886792),(944,15827752322189144653844),(945,1052338497703708889209842769924),(947,17282012686477014779928353361143037972),(949,139104395952301),(950,107598382910852910686052425),(951,16980041891),(952,107598382910851808959569961),(953,15237560108916392214578),(954,1032473428561865710277509947433),(955,1117012568181407864),(956,887309742778802308),(959,113945612209534162084208678),(963,1116993323036344440),(964,1044962120432017577),(965,1135043454063018081),(966,1116962534630105175),(967,1148545463832207567),(968,3416445),(969,1148550411634647175),(970,954825249919787092),(971,15975416329177034686484),(972,614087780099689331463759888520),(974,3383679),(975,1022566885453503851782761398294),(978,1044962120633180246),(980,299612622593859342963650666518),(981,9408924974859943280809),(984,105011481419843),(985,574469467639091002962252726404),(996,36573991003988746660413476),(999,53332555767860),(1002,17114259603),(1019,127005875314838),(1032,631424382328659081766752018552),(1039,9371972920119112179817),(1042,255046175978743031858834210824),(1044,2109620692288900960889202582781972),(1046,13208364209366676987945),(1048,9408924972109419585698),(1052,1035953266741813289),(1054,1080989268317249641),(1059,1035937876733272169),(1061,140204444623079),(1094,132504641413286),(1095,9298185943824139755625),(1108,14429962423),(1109,389300641935232441916208542080267184160785),(1110,972895729294057607),(1116,16711753897),(1119,1144050653183541345),(1120,981901280825409620),(1121,2150190453584585897409895756611588),(1123,13208332683068297371689),(1125,1116972980930379896),(1155,52782262820885),(1170,107598235323379625314820132),(1188,12282331286),(1195,954873080286290009),(1197,103366958043227526810714191),(1199,117661972242521),(1200,103367511432038939215175702),(1202,3416421),(1203,3383639),(1205,3383607),(1206,12617996333166656643094),(1208,93694961032856553415680031),(1209,31133234447846165530722324),(1212,12147720312),(1213,108203214782563847118823494),(1214,136903760969800),(1215,136903761068104),(1216,119305065463880),(1218,227799103071384261606796066828),(1221,119303454752840),(1222,119303454769224),(1224,255046176938117856474140295190),(1225,36572293687334791633207316),(1226,140203907670206),(1227,140203907670199),(1228,136903694819497),(1230,3416405),(1231,12581116359116990382160),(1232,15200554017583746711632),(1233,11363739315200122454036),(1234,136354877857879),(1235,93091014622876103306788905),(1236,299610809426589945040801923092),(1239,954868135906754644),(1241,1116974629257904180),(1243,16979525716),(1249,109959216431156),(1250,132503903371433),(1251,7933005284632488460420),(1253,3088693),(1259,8560262140434176327816),(1260,2454463747326441660207795185958920),(1261,3416373),(1262,12580949705037439189012),(1265,119305065381960),(1271,3514709),(1272,1085495064887853192),(1276,3383655),(1285,85838345315539249942134796),(1286,14429905059),(1287,8892402627794479456421),(1291,9298113886230101631065),(1294,1121523314164293729),(1297,12544222869320035377220),(1299,11363464596172743024676),(1301,933434598162037657476048125972),(1304,93696104730989123407880230),(1305,1144052852273913953),(1306,732891939054749636707565772838),(1308,102762273731957281459183645),(1309,107598124629397786098835497),(1314,102762421323925919114084425),(1317,8412616117598292582454),(1322,812122821652252239999162458182),(1325,116560313360519),(1326,109958746873937),(1327,17114710199),(1328,732891031327367257607480066056),(1330,16712007895),(1331,16712081609),(1332,9187528003976283455560),(1333,841875393615923736397451247669),(1334,124523196739434889154707524),(1337,139654083879009),(1340,1134989577926180918),(1342,1085498367650930864),(1344,102763306745121808962527252),(1345,102763306749625409193877524),(1346,2150128559605231334346751075393563),(1351,1035946675980918952),(1356,9371765743541136334889),(1357,1121496371095347241),(1358,8412535051706494820393),(1360,389300641935207681905832873525591345864708),(1361,128150748948012475185659933),(1363,3481957),(1364,136905372786904),(1366,17114259622),(1367,841827035254919523731119710245),(1368,2089338279360887753966861708214294),(1370,140200484675759),(1372,812120101089506725772176728081),(1374,1080963973643952151),(1375,77077913186860683681349766),(1377,13208332683068834390054),(1378,17114259606),(1382,102763306749625409194074141),(1384,1116992766971650089),(1385,7969930299079092404295),(1387,1135007169977704471),(1389,9298185943824139460677),(1390,77078171589914098054824056),(1391,1148536666665377993),(1394,107599010140684363347304516),(1396,1080983771162443888),(1397,307042983687519092713074475052),(1398,1040453574210543817),(1401,140203907670238),(1403,17114579127),(1404,108203214755541697383784486),(1407,138554572218465),(1409,108203214755541699464142895),(1410,139650191532151),(1412,9408924972660920287408),(1413,13134568226422474448964),(1418,89464347826474012186419205),(1420,1085498367583903945),(1422,1135043453593198689),(1425,1144052852139696225),(1427,9408924972660920205478),(1429,3088743),(1434,1148550411634647238),(1437,139654889152609),(1439,438261907473437279668800921608),(1442,136353804632183),(1443,12987449133546267705432),(1444,122610379309262),(1445,2941239),(1446,108505446021268330798006310),(1450,108202698242201285109932073),(1451,139646366326880),(1452,574473094970082794893887996036),(1453,8560329690579020873862),(1454,8560262142083443769477),(1455,574473094970082798742581878982),(1456,1148549861811667150),(1457,8191327264457543311495),(1458,140203907334319),(1462,69521204589664904475230342),(1465,1148538315999994054),(1466,1148550411634417862),(1467,1076488417469587590),(1468,1080956277935054888),(1470,63140865368410444705342629295335899156),(1474,8892375604549595537584),(1476,7261394823392441142168785078640663),(1479,117109263441960),(1481,131404995559591),(1486,1144006672718241832),(1487,131949784932448),(1488,1116985074954018856),(1489,9408915934118469902432),(1490,17114316895),(1492,136900472963112),(1493,2393557093766823631470800968851478),(1494,103366958029716727928528918),(1499,1035925232349929606),(1500,102762421346446116274118676),(1501,13134590746619634556964),(1502,131949919150176),(1503,3088695),(1504,138546988916832),(1506,1148550411030347951),(1507,1117024657372807265),(1508,93090424327065744601137181),(1510,118761685434463),(1511,107598235323386772274618404),(1512,1080973868241920017),(1515,792726454290939941),(1518,2924853),(1519,118761685901462),(1520,1148544913069760719),(1522,122060287959175),(1523,9187518998432269648040),(1525,17114734767),(1527,140200484135007),(1530,119311306784854),(1532,113643491687314119574593577),(1533,1148550411030487230),(1536,118209647952019),(1537,13872496534515737878569),(1539,140201759989950),(1540,7969930299079227113605),(1541,136905372663977),(1542,113945095673670252974342152),(1546,136903760986196),(1547,1121528263174127700),(1548,13909115278344526905380),(1549,262463237744553761983627837444),(1550,8412679160296561352741),(1551,1135017065582436433),(1553,119860593524832),(1559,93091014604860055328464916),(1562,1044962121572753543),(1566,120960574890117),(1570,130857454854279),(1572,14429905062),(1578,102763306808175503287689289),(1581,118210252169382),(1588,812120101089506725772310945809),(1590,108203214755541699262930991),(1593,16979361888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x741e58323183d 0x106c24c849b094e 0x2bcc57f43238902 0x107418787a9126e) (w 0x1e0c39c832304f2 0x22942ea82790bd6 0x334074845301e6 0x21ac0e9890d0706)) (q (w 0x121c21b80a50812 0x173447d87eb08da 0x172c56d4323923a 0x17ac3c186fd0962) (w 0x239c53c85d504f2 0x1854191844501ea 0x102443581d3121a 0x121c21b87c3014a))) (q (q (w 0x29648e85cd11f6 0xc8e243891d1646 0x16ec486863711fd 0x8cc35a85f68707) (w 0x16cc52244098176 0xd362f1834c88ab 0x6561b9857b0329 0x21ea231c3d318d1)) (q (w 0x28e1a688870146 0x222444285c30081 0xd3444386350c72 0x106051887910f6) (w 0x28e117851b1611 0x2d821a6c3990805 0x18d447f439986fa 0x13f62e3832309a3)))) (q (q (q (w 0x13f627e85c11215 0x59c365869b0e89 0x166605d816e82cf 0x5ba346c7db052a) (w 0x1b6605d86d38542 0xa0e1c582830255 0x1bb62ba85110aed 0x4ca378c1930081)) (q (w 0x170c48046f58efe 0x1dfe2e380408e8b 0x241435789c510b5 0x1ea44ca89028f53) (w 0x3bc309855d025a 0x4cc3c2877b13f2 0x2404020882b04ee 0x1ea64af85c70b86))) (q (q (w 0x150c07785471205 0xb3408b8995183a 0x24042e380411056 0xf8448141178b86) (w 0x22543d484e709d6 0x24042e2895f022e 0x18bc487882b0b86 0x1a7c5a4411791fe)) (q (w 0x15d40ea8af30c22 0x184605d8bb88a8f 0x59444687db11ae 0x9dc2ea82b50dea) (w 0x1a7e099877d133a 0x216c34f868d1389 0x19544b289f90406 0x4cc3c2877d0ef6))))) (q (q (q (q (w 0x11842e3804104ee 0x240c27588eb12be 0x18bc48781170a8e 0x17143a2882b11fe) (w 0x151e5a48af68407 0x45c10188950986 0x45e47f862f121e 0x45c484863911fd)) (q (w 0x45c268890c822f 0xabe15780408407 0x130e031863511f5 0x2b72268c06311ad) (w 0x39c08d468d8936 0x1a7e31b89088237 0x29ca3a2c62b129d 0x1ea634f80e9158a))) (q (q (w 0x1eb64a78a6711d1 0x1ed64048a670ff1 0x1fe226ac2cd09a9 0x170430247cb8912) (w 0x11ac4ce83f90fc7 0x109c1f1802903a6 0x26044f1844d12fa 0x1f8c4be47e58bc6)) (q (w 0x2044b047e3889a 0x259c31587ad0f96 0x109c3f183f90e1a 0x74c235844d07c6) (w 0x178c4c089e30052 0x18ac0e9408192fa 0x1f9438d47cb8052 0x1ed424480d9081e)))) (q (q (q (w 0x25f41f18981084e 0x1ed62f189e30bc2 0x17743d6884b11b9 0x1ed444880810bb2) (w 0x178c22689e311c6 0x239c31588d88103 0x14c426a85bb0f5a 0x176647180810bde)) (q (w 0x102412786c103a1 0x5043eb86050542 0x270c47388d50466 0x22442dd85c10b7e) (w 0x148c42b88db0bb2 0x2aa42f788dd0a62 0x148e04085e311c6 0xf1410481c30b09))) (q (q (w 0x1d5c15a86210c46 0x135402088a10d6a 0x170453484e70a3a 0x16fc2de85ef1172) (w 0x148c53380810b76 0x253431589188103 0x1eb42918a670b76 0x74c47d40818102)) (q (w 0x12641cc4523921a 0x30bc33685f68733 0x11ac1fc45d98466 0x17de2de88ee87f3) (w 0x167a302c20b0319 0x199a1a2c5a7068a 0x7f42b681710b2e 0x2bfc4a542bd857a)))))) (q (q (q (q (q (w 0x186411d456d8102 0x165e22283c10652 0x4dc13281f70585 0x7de11982770baa) (w 0xd6457481ef0825 0x186624c84208587 0x8a432a8bd70721 0x1e140b881730cba)) (q (w 0x17ac37a87570fce 0x170c167810d031a 0x231449d82b50032 0x10dc13b85d504ae) (w 0xcac34a85c511ee 0x242447183291266 0x2044a5856d00c6 0x249c08686908cbb))) (q (q (w 0x18842b285c31266 0x175418783290cba 0x171447b843704ee 0x15b403189090d2a) (w 0x108c47180811296 0x18c48488e3088a 0x19542cc465d8ada 0x184c3c282950fce)) (q (w 0x10dc1cd839d0bd6 0x275c47b836109ce 0x9dc2ea85c50606 0x24242228b730586) (w 0x2d82161c07300c6 0xb0c19483250836 0x197407380e30476 0x15b403189090d2a)))) (q (q (q (w 0x246447180811296 0xc96193835e8587 0x242403186351299 0x5a400c8292864f) (w 0x16662e580408adb 0x24644a585c715fd 0xb0e04082c30082 0x188425f8b930845)) (q (w 0x3a42228695059a 0x252c57f80631212 0xb0c45088e30102 0x297c34a465d9232) (w 0x111448c8bdf0b0a 0xc9c07487f706f2 0x20432e89191296 0xb0e16188a111c6))) (q (q (w 0xc9e28c832916b9 0x9aa1bcc22d08e5 0x1e92025c04d0096 0x157c2c4404d8a32) (w 0xb1c04e82cb039a 0x18d4473458586e6 0x23a232ec2b10b13 0x197416e82cd0c5e)) (q (w 0x2714294465d845a 0xa431a80e08ccf 0x19da070c0e911ae 0x20407088230cba) (w 0x239a070c8d90586 0x23a232ec5c50c56 0x2364161865d132e 0x12fa32ec0e111aa))))) (q (q (q (q (w 0x19b6074821f0cb6 0x13442c446778882 0x236431788e90cee 0x386070865d11aa) (w 0x12521e0c3c10315 0x3d43d944d182ae 0x90c03b81ad02a2 0x1f62121c22f0a66)) (q (w 0x23b22c4c46b08de 0x172c2a080010b9a 0x23b431e80008cbb 0x14cc2e681f50b96) (w 0x14cc29d41f58cba 0x19a41e087248a77 0x25240c984d10a76 0x23fc4c682710e1e))) (q (q (w 0x64e417825703ea 0x3a4121865d11fd 0x384161862f0326 0x7545db41938082) (w 0x2afa0fac2dd138a 0xe3455681f506da 0x7d6417891f059a 0x7d451986350149)) (q (w 0x29602082c30326 0xf7423985190b09 0x171c0524193859a 0x18c08b40a58082) (w 0x64c1db841f022f 0x38416381cd013a 0x157430985c50586 0x1dbc0d782c3013a)))) (q (q (q (w 0x18c47f40e18596 0x9bc07481168327 0x89c16e40e181c2 0x89e31b891e83eb) (w 0xd5c2c386610b35 0x1e2426e83430786 0x26640c0851f06b2 0x15420c85ee8487)) (q (w 0x90c28f87890fee 0x225c31b88a480ab 0x1562dd80551142 0x18dc121c5bb1149) (w 0x1fd2163c8a1112e 0x2a9c55142cb8912 0xf221a1c1410ee2 0x20221abc14113b6))) (q (q (w 0x13543a243598912 0x18c4a683ed182e 0xb0c38a87e686db 0xdb447b842907c6) (w 0x24644938063129a 0xb1c2e0804110ce 0x2f3a1b6c5bd00aa 0x2a9c235843508aa)) (q (w 0xf0635f89ef0d7a 0xdb42dd87a91299 0x108a1b6c2c71232 0x111c1638271143a) (w 0x2552163c2c701d2 0x18dc29143c98c6e 0x1c242d987668833 0x14ee2df852288ab))))))) (q (q (q (q (q (q (w 0xdb431b8063058e 0xb1e1b682c70706 0xbc41a1c3430fb9 0x244442e85490a02) (w 0x23644bf81b08707 0x6c62e080410706 0x6c41c1c5bb1239 0x14062df88ec8363)) (q (w 0x16f402a836d0362 0xf8c38a4055858e 0x111c3ee88ff0363 0x109c48e85bf11da) (w 0x162c55480810b76 0xb1e2de891100aa 0x2174554822f072d 0x225c02a8517058e))) (q (q (w 0xdb62e08040858f 0x1d8451d42c7858e 0x2a8c1288aa70d7e 0x11d40a082a10176) (w 0x124431582c684a3 0x6421cbc055098e 0xe5c1214191941e 0x6040ed85ee8487)) (q (w 0x15428b82430b7a 0x243c0d8886c872f 0x204315892d0fda 0x16f42f78427085e) (w 0x90c2e080410b16 0x145c163884b072e 0x16ec2df852300aa 0x90e28b8a648363)))) (q (q (q (w 0x115202ac1b100aa 0x6c617885070282 0x3f438581030159 0x4e436680f700e2) (w 0x1fb430382a1049e 0x1c5c32a867d0082 0x60c31b8a45129e 0xf8c2de81db125a)) (q (w 0x8cc213802903a6 0x23a4020891f0992 0x243c2e08055089a 0x30bc24b40f7891a) (w 0xfe207ec0550466 0xa40e983e30852 0x1afc4f7891f0207 0x2a64020890f01fa))) (q (q (w 0x95c07b886d0b82 0x59c35040fd80aa 0xf041608717053e 0x8cc2838141148a) (w 0x23a418b8385092e 0x74c2f08947074a 0x21b454c83e30052 0x104119825701ee)) (q (w 0x10a407e80550b82 0xb0a07bc90f0992 0xcf40e98aa90c6e 0x243c01480f7089a) (w 0xf2448f40f7923e 0x90c07b40fd8b76 0x3de2ab80fd129e 0x5046178bdd0571))))) (q (q (q (q (w 0x2ec55e82b281fb 0xd6447b846b0fce 0x10442584270c6e 0x95c2e085bf091a) (w 0x3da0edc0550bc2 0x23ac0ed82438c56 0x299447685bb11f6 0x106215cc5bf0a3e)) (q (w 0xb1e15c83ed0b76 0x148c0ed884b1211 0xb1c15c83ed0b76 0xfb42dd85230486) (w 0xc3402a41db8572 0x18a415c80810856 0xfb42dd852301ee 0xb1e0ed88ff0572))) (q (q (w 0x152423a8351054d 0x26043ee891909fe 0x12340208911084e 0xb1c42585c10b7a) (w 0x148c0ed88ff07c6 0xae41f685e30b76 0x1020edc51f14ca 0xbc42a485c10686)) (q (w 0x244442e88d91232 0x16f402a825717ce 0x76c2f784e71552 0x1841c2821a854f) (w 0xb043a18a61146a 0x1d4434d8655053e 0x3f43a980b5017a 0x8cc12b83a50a92)))) (q (q (q (w 0x186283814105e2 0x3da07ec447054d 0x3de02a884b061a 0x1ee210dc6b500c1) (w 0x11d432786f707aa 0x152417885070fba 0x76c07b891910ba 0x260421380fd11fe)) (q (w 0x236207bc3890bc6 0x170428e80410436 0x2aa448889190bde 0x245442e80f70b7a) (w 0xe0c28081db00aa 0x59c06d86f281ef 0x95c1d286cb0caa 0x10206dc1410466))) (q (q (w 0x143437b40fd8b9a 0x9443f3421b8962 0x219c49388f705e2 0x10435a86370102) (w 0x15407b85bf0b82 0xa9e55485bd03b6 0x1b4447d42b9888e 0x10d433a81b08583)) (q (w 0x23ea163c92b11ce 0x1ad4163830d8b7e 0xae443584870082 0x178c2dd8be70b7a) (w 0x3dc0ed805504ae 0xae42dd853a8573 0x90e4258242858f 0x16f448080611212)))))) (q (q (q (q (q (w 0x23ac2e080410d6a 0x76c02a885b120a 0x15622582b901ee 0x1efa030c24301ed) (w 0xfd438986fb0962 0x11ac1f1867305e2 0x76c60b8867124e 0x154226842701ee)) (q (w 0xb1c07b863700c2 0x17841bf40558b7a 0x15431b808080c3 0xb1c15382c701ee) (w 0x215c178885880ab 0x5c00983e481ef 0x90e2bf82e483b7 0x1efa153c30f09c9))) (q (q (w 0xea40f542b997a2 0x1074085875e858f 0x10a423583f48217 0x2a040e942e587c6) (w 0xc1420543178052 0xa844ee83fe8687 0x21443e682330176 0x217421a846b09aa)) (q (w 0x16ec43584a50bda 0x216417885c10082 0x2042de885f0b7e 0xa321a8ca650b16) (w 0x2a9c242848305de 0x1c34389845113f2 0x3dc42e82e508d6 0x216442f84a909da)))) (q (q (q (w 0x16ec2df85bd10d6 0x154430885310b6 0x18542c58081067a 0x2ea442e8b9d06a2) (w 0xbbe2b5861a85cb 0xb9642e82e516f1 0x20a21a8c4e915c9 0x2ea21acc2f9028e)) (q (w 0x18d40ee42e585ca 0xb9443480010052 0xdfe1728ba083bb 0x218430b830f0d21) (w 0x187c5798565083a 0x217c1728869094a 0x1a4c23843838b86 0x3dc4188861075e))) (q (q (w 0xffc25385b3096a 0x27e439c81471472 0x1e0c51586cb133a 0x12943c2877d0ef6) (w 0x10dc2ea881310c6 0x8cc23682e510d2 0x3de1c388590176 0x17ac27383e10c2d)) (q (w 0x120424c809b01ee 0xfa42e1885f0706 0x171c020863910ce 0x77442d837f10d6) (w 0x12945c78859086e 0x21a42ea886d1026 0x170c30b409b85ca 0x191207bc86b07c2))))) (q (q (q (q (w 0x216c23d80010c6a 0x7761f682e510d2 0x171c42f86110081 0x11b431a886b0b86) (w 0x1df44ce82e510d2 0xdfc222885686ff 0x18d407b41dd83ba 0x219c0ee85eb09ce)) (q (w 0x175440984a50c72 0x3de21382e510d2 0x26c07b8b8f10b1 0x14a204dc7cd10da) (w 0x219c435899501de 0x21a440986390c6a 0x26c42882cd05ca 0x138a04dc85d10da))) (q (q (w 0x33409740f78a32 0x26e317809a83bb 0x2172172c2e510d1 0x25b204dc2e50136) (w 0x55c02042e5819a 0x52e0a5804082af 0x102154c2a90081 0x32402042ad855a)) (q (w 0x95612a80408193 0x102065c23f0195 0x31402040c18182 0x5460a88040818b) (w 0x1020a9c1530081 0x56c020415982b2 0x57611f815c82b7 0x58a0b0c23f02c1)))) (q (q (q (w 0x94c0204163847e 0xdfe4bc804084a7 0x1021c1c23f1539 0x8fc0e1402d805a) (w 0xe1660080408387 0xbf21c4c23f14b5 0x8fc20842fd847e 0xebe3cc8040872f)) (q (w 0x10211fc23f0761 0x125402043238646 0xf0627e80408763 0x23c2020c4d10081) (w 0x254a1e4c8f900aa 0x8cc5e443d588ee 0xadc15d86a487c3 0x14324867101be))) (q (q (w 0x5b45a6882c800b 0xb6c10a40df8bbe 0x30242cb4215859e 0xe7430943e58652) (w 0x25430943f58736 0x19221fcc84512a2 0x2df20cdc7430336 0x2b7a208cb0b0e96)) (q (w 0xc845aa4419887e 0x9842da8b54887f 0x1e143bd86cb13f2 0x11361958b588897) (w 0xeb40f8827f091d 0x16c40b480b70a12 0x15942be877f11de 0x18842e188f10fb2)))))))) (q (q (q (q (q (q (q (w 0x23dc41388fb132a 0x23b44608635070e 0x71c4d784990936 0x7c647e8279104e) (w 0x167a22ac4990c3d 0x15bc0b28565072e 0x36418a84891322 0x13b42548427182a)) (q (w 0x16f4605850111de 0x204117853106da 0xe5e1e488f90b16 0x11de60584051829) (w 0x10bc44983970ff5 0x2a9c0a1439791f2 0xa8434786bd03a2 0x16ec35a88fb0fb2))) (q (q (w 0x12a42c5808106da 0x17dc0c7805511e2 0x9920a1c47710b2 0x74a0e8c23304ee) (w 0x1a4c00241d38052 0x16dc1f3826504c2 0x5b42ef844a88ef 0x11ee31a81d28897)) (q (w 0x217448885151225 0x143c202833d08f6 0x121600084f70a06 0x1214243c635112d) (w 0x1e344a9448583a6 0x124649a8997091b 0x26742cc8acd0fd1 0xdbc228871b1252)))) (q (q (q (w 0x10ac0e9846b07c6 0x12542488bc6892b 0x228c48d848903a6 0x10d448d4485890a) (w 0x26745dc86888923 0x11b425389510e6a 0x1fa41e980bb0c56 0x254c48d848b0f82)) (q (w 0x12460748491158a 0x1cb224ac5070a19 0x242a24bc9db133a 0x121624288a30922) (w 0x1d0c171811f1461 0x4640ec8023020e 0x1afc32880bb023a 0x8e1f385a907c2))) (q (q (w 0x47e0b580d504c9 0x16bc307802307fd 0x2ec24b86c50972 0x1afc4f7823308ea) (w 0x8e1f086550f36 0x154415286d70ec9 0x9ce1398ac483b3 0x4b40b48ab505b9)) (q (w 0x13cc25485a0854b 0x1246553828685c7 0x12962f785310d3d 0x12f448481390d99) (w 0x2ee43898aa706a2 0x240c25482f109da 0x242a1a8c46b00aa 0x3fc1a844b18b7a))))) (q (q (q (q (w 0x278c1e087db0176 0x242c48088ff182a 0x242c47f84b1094a 0x48e091890c86a3) (w 0x13641b6435186a2 0xbc455c86f712ca 0x240427d83d3086a 0x240c2c585bd0102)) (q (w 0x1edc475869f00aa 0xd4442d88ff0b7e 0x167a091c1231216 0xbea0efc62103be) (w 0x8cc61783cf004e 0xd464ce8bb8804f 0x1bd21e0c2030245 0x9dc2ea81fb03fe))) (q (q (w 0x7fe31a8b9e83f7 0xc92252cb9f1239 0x1aa2192c01307b6 0x2472192c32507ba) (w 0x2712258cb3b16ae 0x71425044b58032 0x18dc11e41c58af6 0xec60ad83b0847b)) (q (w 0x10e5188043026d 0x12f64ce8aaf0a19 0x132609989cb1345 0x13464728bad1215) (w 0x136646f87271245 0x1a92271c15104a9 0x66e12b83a50336 0xbc427684910e25)))) (q (q (q (w 0x30d404d44919772 0xb02279c4e70a0e 0x2ec1ff42c18b12 0xdf423e44fd8fce) (w 0x125c3be437386e6 0x404027842286fb 0x14065d1862089ff 0x246c1918627123e)) (q (w 0xabc37882d706da 0x314005803904aa 0xdb4313891a8a2b 0x14761b6891a8a2f) (w 0x145c28fc77f0645 0x14c637483608a53 0x14ee3a6850d0ef9 0x126429888d90872))) (q (q (w 0x18cc48c81c70836 0x2c2ea854104f2 0x55c0a8809b1222 0xb5c28041518272) (w 0x246c0a882550de2 0x1dfc191847506da 0x2c28a8529123e 0x3a444b87dd11da)) (q (w 0x26a0a8c0c50202 0x16640a84157835a 0xce4079842282a3 0x4b431085830b02) (w 0x1bc41918517123e 0xb403982af055a 0x24620a8c00b02a2 0x140448d41ad96ca)))))) (q (q (q (q (q (w 0xab409686f1088e 0x300a280c3230016 0x9bc28688970efa 0x15043ee80f508ea) (w 0x56c096809b1222 0x95402084e30272 0x31400583230a02 0x1dfc223891b084e)) (q (w 0x14063bf84b082b7 0x2634223891b02b6 0x3f41e088ed02a2 0x140c2cc86fe82a3) (w 0x1456313832282b7 0x44c22e86230961 0x145228bc2a905ae 0x12d45cf45158efe))) (q (q (w 0x26322a8c25502be 0x186413c84270a76 0x52c089809b0a82 0x225c2ea8551037a) (w 0x244428a891f04e6 0x145c12a81390b32 0x23b419f87dd08ea 0x3043bf8323070a)) (q (w 0x5441e080fd0e82 0xe741b041518a3a 0x39c21145158746 0x14ee39882088a2f) (w 0x1bc41918ba30429 0x112c3a64215855e 0x112e27b85d504f2 0x112c04d814b0345)))) (q (q (q (w 0x14ec15a801905b2 0x14446c8913042a 0xcc419a804f00ae 0x44428b830f0656) (w 0x247c1398619112e 0x1c008800f0a52 0x5441b6891b01ce 0x14607e88ed0782)) (q (w 0x9540a5812d0a01 0x30343a6421585ae 0x9e4033816d0663 0x23b410a844b8136) (w 0xb5c12a81390f72 0x29c19742158baa 0x29e19a80e700b2 0x26c13c80670661))) (q (q (w 0x29c198c1650306 0x1ee400882151226 0x175416b82550272 0x29e476836d1236) (w 0x12c210ac5030469 0x29c0e5889704e6 0xdb448d8007042a 0x26341e0815101fa)) (q (w 0x29e02880ff01f6 0x24643bf86330645 0x300c04d82dd045e 0xbc414389650efa) (w 0x72e12a813909ee 0x72c48881530895 0x13dc2ea82550272 0x276411081ac8397))))) (q (q (q (q (w 0x175413c806702da 0x2cc37541ad89ee 0x8646118c550172 0x126424d867d13de) (w 0x2f143a8874f0472 0x14dc14386f70eaa 0x6ac17884a90a1a 0x54c0bd81391222)) (q (w 0x247c0d6809b05a6 0xc8c0f684750c4e 0xa5415786f105b6 0xb8448984f70396) (w 0x1ffc48a803d0022 0x225c2ea87b90fba 0xdb448d80e704de 0x16410984e48167))) (q (q (w 0x61e00886f1030e 0xccc27282130131 0x95409c833100b2 0x8542ea87b9030e) (w 0x9bc44b80b3066a 0x263407d80ff014e 0x39c0288427088a 0x3f4476836d1236)) (q (w 0x18d4028c3c102a2 0x106156804080b3 0x147a04cca5d0571 0x1264088405980b2) (w 0x2ce31a8322814f 0xdb44a9862b06fd 0x2d520a8c05900a2 0x2d2c13441879696)))) (q (q (q (w 0x278c4e38422835b 0x232c073884511ca 0x38c07388ca8397 0x10d4178821a8427) (w 0x15f44a542158a0e 0x1bc410dc6210c6e 0xab409682af0646 0x26a110c36d108a)) (q (w 0x14211ac929042a 0x88602c81510442 0x4e41d884e30469 0x27140af426984aa) (w 0x44c2cc81bd0592 0x13cc49a4113870a 0x24a20afc50d09da 0x232c0af82738b32))) (q (q (w 0x126425387350226 0x4e41e984270902 0xc8c235826904aa 0x23e407d87c10efe) (w 0x8d20afc36d01fa 0x57c0e3814b02b2 0x1f0423582550272 0x21143bf832301f6)) (q (w 0x57e1b680fd11f2 0xdb44a5863706fd 0x8844f1815f046b 0xf04028805902a2) (w 0x14402c823482bf 0x232c30c8112846b 0x14c2089c36d0426 0x40447284990836))))))) (q (q (q (q (q (q (w 0xb401c8269038e 0x1f3c12a81130082 0x21143e080fd11f2 0x304465402d86da) (w 0xb61b6802d018a 0x72a01cc4570521 0x1cc2020c007001e 0x12444948159025a)) (q (w 0x1042118335126a 0x39c30c81110272 0x1f3c0af802d001e 0x14411080fd11f2) (w 0xdb44228235015e 0x10602c83c102a2 0x19c1a582f104e5 0xcd402b83af0136))) (q (q (w 0x10d41e98423061e 0x72c05780e7067a 0x1c3e080f90082 0x1f3c0af802d001e) (w 0x14411080fd11f2 0xf040a8836d046a 0xb407384ff00b2 0x544110815f046a)) (q (w 0xb61e0805100b2 0x42a0814b0969 0xb4059891911da 0x3f412a86330083) (w 0x1462cc877f0646 0xdb402cc23d1235 0x1a145504113805a 0x18415987210172)))) (q (q (q (w 0xb345a288a301b2 0xa9416e81c9056a 0x10a449f8405039a 0xf143bb40b98912) (w 0x188c310849d08ba 0x1fa405c82c90526 0x252c47c846b0f82 0x3f4191891b1016)) (q (w 0x1014170877f06da 0x44c12a8135005a 0x44e1de83de8173 0x4d630f85a3093a) (w 0xc8a028c0510171 0x22fc48d40b983fe 0x54603183228297 0x1dfc19184b10295))) (q (q (w 0x2112028c36d00a2 0x20f20acc82f0c6a 0x42cc84e707e6 0x14415682af005a) (w 0x139c2cc83f282bf 0x57c02c80031296 0xab416d81590de2 0xb402882af0646)) (q (w 0x15f453e86a282b3 0x57e2738281039a 0x1f044b383d31341 0x202c244806103ff) (w 0x23944518589005a 0x14415783231236 0x8861f6802d07b2 0x64012815f0de1))))) (q (q (q (q (w 0xb40ac82210002 0x185402882a9055a 0x434000402586da 0xb42cc802b00b2) (w 0xb0c1b682a9055a 0x142c02c402b867a 0x402c410d805a 0xac04d810d00b3)) (q (w 0xb41b6833d0586 0x169429285628057 0x1ccc25383cb0b46 0x1274405806112ce) (w 0x7342be8bc50902 0x10a42c486f1025a 0x101448d88451146 0xc8c15482ad005a))) (q (q (w 0xac1b683ed055e 0x645b286f0821b 0x7040904159855a 0x94015810d02b2) (w 0x2d92012c61500a2 0x14415686f1025a 0xac07e88268057 0x18dc47b402b804a)) (q (w 0x436157832311da 0x2e20acc16d0cc5 0x119c028802b055e 0xabc191810d0b7e) (w 0x9602880250056 0xabc191863516ad 0xc8c0a58051004a 0xdb40128051055e)))) (q (q (q (w 0x42cc863c804b 0x23b437881850a3a 0x94028802d105e 0xdb410d814a8057) (w 0x27415783230056 0x14409386f1055a 0xabc0594025804a 0x3f4015802500a2)) (q (w 0x13d402c802c804b 0x18cc4d9402b86da 0x544012836d0056 0xc8a015c09b005a) (w 0x246c2498ac5117e 0xb420280a50f0e 0x20401280c9018a 0x186030880a80a3))) (q (q (w 0x10a4081870d12ce 0x94057891b1146 0xb419e80510102 0x14427c800080a3) (w 0x296015809b005a 0x2ce4d984c311d9 0xb40158081014a 0xae19e80250192)) (q (w 0x20406480b30059 0x10b2052c33d004a 0x14400180410c4e 0x94c05281d30052) (w 0xb4161853313e2 0xcf426380250192 0x106015859900ee 0xb2028c4f10001)))))) (q (q (q (q (q (w 0x22e449440038006 0xb4028800309d2 0xe020802b0b32 0x104001879511d9) (w 0xe01680250192 0xb401280c90165 0x1a41b7402b86da 0x1ac0a989f08083)) (q (w 0x139c32f8653108e 0xb447287010002 0x131c01280c1018a 0x1461b6802b0006) (w 0xdb427b84ed04e5 0x4405406980a2 0x259c1b7848900d2 0x9405781030e1a))) (q (q (w 0xc01583d907c6 0xe028836d005a 0x14400180a11235 0xe016802b06da) (w 0x6ac0a981831241 0x1ac001822f13e2 0x1442cc883c80a3 0x140c287815b0136)) (q (w 0x9406080c5067a 0x18cc0e9405189ce 0x1a602882c3005a 0x74c00186351225) (w 0x60c44640a1805a 0x150459a84b0814b 0xa419680a508f6 0xa603480a1005a)))) (q (q (q (w 0x2362034c06b0135 0x1440e980290c6a 0x18d43a04029805a 0x304062802900a3) (w 0xa601681d3004a 0x254c3c980fb006d 0xb411e878d0586 0x1b419e84e70192)) (q (w 0x30406288cb065a 0xc0148935004a 0x14ba01bc0291236 0x228a035c8e50b32) (w 0x254c4cb806180c2 0x259c035891b0f96 0x239421583170e1a 0xa43f48935006e))) (q (q (w 0xb40018025015e 0x232c1c680608053 0x259c21580c1018a 0x2bc47283170e1a) (w 0x9401480010fd2 0x40e988bf005a 0x448d802d0052 0x16201bc02d0052)) (q (w 0x2d6202cc02d0052 0xb0c3c9851901f6 0x1b419e80c900b2 0x3144658037065a) (w 0x449a80250182 0xf54001802d0052 0xac01680290002 0x1a9c1fb400386da))))) (q (q (q (q (w 0x248417888030912 0x11d419e80550b7a 0x15448980030176 0x244a012c0550fc2) (w 0x15401280810c6e 0x15241d68896804b 0x135448880250006 0x25fc0ba85bd0136)) (q (w 0xa604086370102 0x27e42de8ac31001 0x12e44b9870d04b6 0x941f180bb1506) (w 0xc11980290856 0xde23587c70057 0x11444b980bb096d 0xc01b848901b2))) (q (q (w 0xde2358029004a 0x1f7c22884810261 0x2bdc16540598b7a 0x1c344b3836f0902) (w 0xdc02c80bb1506 0x941f1800308d6 0xaa01bc0290856 0x120457b889701b2)) (q (w 0x25cc386896706de 0xc05d84751506 0xa4215802507c6 0x9601b87dd006e) (w 0x1f74012862b0fd9 0x94314891e8053 0x10ac1f180408057 0x1c344b3891f1226)))) (q (q (q (w 0x1540158081062e 0xa400180bb004a 0xa342a6876c8057 0x16f4241892d09da) (w 0x27e4170808106de 0x24e44ad8713154e 0x259c01280550c56 0xc0148a390e1a)) (q (w 0x18dc015842907c6 0x18a404040258056 0x20431b88d88053 0x15241d6402b9172) (w 0x16f431b89111226 0x26c04080550006 0x18dc44b402b8056 0x2b140148226806f))) (q (q (w 0x94091808101d2 0x20401580370bc6 0x24b40a082148053 0x253c60585bd0136) (w 0x9409184470006 0xae23580290bc6 0x1f7c1c182a10045 0x2ae41788a4b1002)) (q (w 0x1cdc4b286f909b2 0x26c26a84a70e6a 0x10d400182e11816 0x139c2de83d308d6) (w 0x15408584810bde 0x178c0128123088e 0xd42011c029067a 0x129c3f387350176))))))))) (q (q (q (q (q (q (q (q (w 0x42c2408023124e 0xc1e9802b0b7a 0x94091844700aa 0xa421a833d0bc6) (w 0x1e9a011c63708d6 0x135417887af0812 0x16f460587bb0136 0x8c3de87bf0f8a)) (q (w 0x111c02a80030c6e 0xa42f180250246 0x244417189188047 0x15400189130fba) (w 0xae01185bd0052 0xbc401bc2510fb9 0xc44b89110d6a 0x2a3c04d85bd0052))) (q (q (w 0x8c02a802b1816 0x178c0128123088e 0xc35a80368047 0x48c2238c0b0136) (w 0xa417885e3004a 0x1546058a8f112e 0x178c0128123088e 0x8c31585bd1222)) (q (w 0x24643158022804b 0x8e0118629004a 0x9601185bb0cb1 0x13544528a9b0bb1) (w 0x15449b80030136 0x16ec22385bd1256 0x8c2f181d30246 0x2ee4240899e8053)))) (q (q (q (w 0x14d44738a170216 0x1f0c05d83d70052 0x15400187eb0582 0x24ac2f7891d07da) (w 0x111c01289550b7a 0x178c0e981230b76 0x27e435740258046 0x2a6c45287510e8e)) (q (w 0x26c547892b079e 0xcf460585bd15b6 0x250c0128081129a 0x48c22385bb126e) (w 0x154001802303a6 0x16ec18640238bc6 0xe5c47b40258046 0x66a014c5e30046))) (q (q (w 0xa6434d81670446 0x1d74069806500ce 0x1b5455886cf0cae 0x13b42ef8233062a) (w 0xeb42a7814102da 0x178c0a181228057 0xde011842f1126 0xa404d86b50055)) (q (w 0xf2447980250006 0x20421788930bc6 0x17dc01188f7006e 0x23b401286370046) (w 0x195c48840238046 0x2341e64025912e 0x8e2df80228053 0xae39d8a0d0e49))))) (q (q (q (q (w 0x113c45284871145 0x4407385c50846 0xae23480230056 0xde04d822f0345) (w 0x13244a681390282 0x239c495843b0c72 0xfaa020c0030c6a 0x4643b9864b0212)) (q (w 0x182402cc601019e 0xa1c25d86b905ea 0x68c3108139056a 0x25ec48c822f0aca) (w 0x2a9c32886330136 0x1af435f802513f2 0xa84254891f0d6e 0x1f7448886270da6))) (q (q (w 0x247448988d90ffe 0xb842ea86530082 0x106001823304ae 0x194434080590975) (w 0x1aec03c82b5154e 0x1cc435b86bd0d7e 0x4e40f1824f130a 0xe1c11782fd0346)) (q (w 0x8fc34680a70a6e 0x195c315809b12a6 0x11bc2ef84a909da 0x246c49489510542) (w 0x24d40e5880b0f82 0x271c020893f0fd2 0x196c2118481061e 0xb842e285c917ca)))) (q (q (q (w 0x11a420283ed0046 0x44001802b0466 0x404057811b007a 0xd04253404181ce) (w 0x1860d4809a80b3 0x247a032c48f1469 0x1692035c7ff057e 0x15d419b81d50776)) (q (w 0x308a040c511166a 0x286188851114fa 0x29634782a10fb9 0x1dac059c39b0b45) (w 0xfa400c8c230ac2 0x75402a891b0c42 0x2e62ba8455105e 0x2fe43c286550149))) (q (q (w 0x15448d82770baa 0x168c1cd834c814b 0x188400c80c18abe 0x23b4611811b0186) (w 0x246c213843917c2 0x20bc0ea845500aa 0x1e3c61140c58aea 0x1eac051851b073a)) (q (w 0x15d422a882f03aa 0x32624d8af28147 0xb3444b80a50059 0x20c446c80c5132a) (w 0x28448880c91846 0x28c22a891d0136 0x7542ba84050172 0x6fc001402d905e)))))) (q (q (q (q (q (w 0x15448d84330a06 0xb447f87ff056a 0x15da050c2cd112e 0x14642cf81e50cca) (w 0x7542ba80a111b2 0x15448d8019105e 0x1bb2050c2cd059e 0xb34050891102aa)) (q (w 0x28602a891b059e 0x1882051c0d90f3d 0x9aa050c5750142 0x12f43ba40a581da) (w 0xbc40d8877d07e2 0x150c21c874d0b72 0x308a05cc09b0a0a 0x10e40d840c593ae))) (q (q (w 0x10fa069c5430136 0x1b22076c4a9118e 0x12244b880d90d06 0x3f611681ea81f7) (w 0x35a081c51916b5 0x111438080d30176 0xe041bd80630e5e 0x108a069c6ff06ea)) (q (w 0x5dc0e880d7819a 0x344081801f02da 0x1c9412b85d50172 0x18c397823b01a6) (w 0xdd41c0837b05d2 0x7e0a4809b0dfe 0x346090851b04bd 0x34e38385c5104d)))) (q (q (q (w 0x2c1402680b90e01 0x283409080d11196 0x170c37f80030046 0x34c0e9872f0476) (w 0x232a026c7070c2a 0x48401189950032 0x13442681bb0476 0x2e62e28706809b)) (q (w 0x1daa068c5330135 0x170c00f84b508fa 0x8ec317870b01de 0xdd438383810172) (w 0x1dda00fc741009a 0x1c1c1c0801f0b76 0x7e026837b06ea 0x1e32026c0150099))) (q (q (w 0x18e411e40b98c5e 0x40e483800281a7 0x1a3a086c5d5026d 0x126c576411b84ea) (w 0x48e2ea81d08243 0xf1a093c2cf03e9 0x9d42ec41318bbe 0x10e2ea8042826f)) (q (w 0x8420a1c44507c9 0x175437a414984ea 0x54e05e835882a3 0x1aba0aac1d703b1) (w 0x9d4013415b84ea 0x57e2eb82bc804f 0x1206dc5e101b5 0x8a404d400585c2))))) (q (q (q (q (w 0x5de115809a82eb 0x26a0a6c14d0135 0x8bc04d4185844a 0x6a6293809a8337) (w 0x26a0ddc52d0135 0x148404d41c18a36 0x1de03b809a8397 0x26a038c0710135)) (q (w 0x5e404d406f80de 0x5ee0bd809a82f3 0x26a0bec17d0135 0x60404d41838306) (w 0x53e0a7809a8303 0x26a03ac0750135 0x67c04d41a18342 0x5fe0bf809a833f))) (q (q (w 0x26a0d2c1a50135 0x6ac04d41a38346 0x26e0d3809a8357 0x62a0c4c18f0311) (w 0x63c0ae418b831e 0x5860c7816082bb 0x6aa00fc01f0005 0x1dc1b2418f8336)) (q (w 0x3441b241a7888a 0x3e40ab41cd80ee 0x1e1432a8a2681f3 0x75e2b281f283a3) (w 0x7a0ecc2cd0ccd 0x11240e6401f80a2 0x73615f810c80a3 0x7e00f80231195)))) (q (q (q (w 0x24ac2f58b2b0d59 0x53c04d41f58ba2 0x73c00f417782ee 0x5fc00f421180e2) (w 0x1c2248342842b 0x8860c08aac8437 0xa112c1c30315 0x31c476422784ee)) (q (w 0x8a607480710202 0x8a4115c0690081 0x5fc0524229843e 0x3a40e68896814b) (w 0x159426d41cd819a 0x146419485cf0c36 0x16540d78612845f 0x8d64178b190af2))) (q (q (w 0x1e8411785f1123a 0x1b2c240849f057e 0x3a40e6841d112e 0x185419383db0846) (w 0x8be5de8329088a 0x4be117833f025d 0x8be19f84450845 0x246211dc5c30961)) (q (w 0x48a11ec6330142 0x1cac0b687510d96 0x2dcc062423f9226 0x159415a85f4818b) (w 0x9e40b684550c46 0x3a4489889709f2 0x12641878329019a 0x246a129cb730c32))))))) (q (q (q (q (q (q (w 0x104c61142558046 0x7be30c882f03de 0x27e4132840716a9 0x97e0b685dd12d6) (w 0x9612b85c90049 0x108c06685c9047d 0x246c012830f0682 0x131c011820f11fe)) (q (w 0x225a012c427067a 0x83c47f80250cda 0x109c19e84c70046 0xa842e2891c804b) (w 0x9a62e280be847f 0x9ce050826b9232 0x246c11f80251226 0x246a012c7dd0046))) (q (q (w 0x2472140c05504e6 0xd7a146c193047a 0xbfc1ee83250676 0x1de425f42919846) (w 0x16c0c58825112e 0x2d741b382eb0afa 0x2444417835f0dbe 0x1ecc56242939226)) (q (w 0x1cac3a880db112e 0x20bc175830506ba 0x244448984ef122a 0x2dc08640db8b92) (w 0x2bdc06682b5112e 0x11643a080ad0c46 0x102c201807308b6 0x30c19d829301b6)))) (q (q (q (w 0x2464148827b0282 0x247448988ff0c66 0x1ada06dc5c91222 0x12a4119811b04be) (w 0x1d54356425f89de 0x18840b283570aca 0x1ecc57b84bf08b2 0xa4406d800700da)) (q (w 0x9ec15084ef105e 0x244c16686331232 0x1b62e48911123a 0xb340368c070329) (w 0x18cc48c825f112e 0x23fc2e4891104f6 0x9446c82811226 0x1f7448e82a1084e))) (q (q (w 0x1b6011891b0326 0xe9c44b8b3f0b4d 0x16c20d8403158a 0xda40e380c3061e) (w 0xf741bc83250526 0xbfc48e86331232 0x10641298c230b8a 0x8c48d827b00da)) (q (w 0x24440a082811226 0x20bc01288d90b92 0x27e40764025884e 0x46c05b811f0d6e) (w 0x15a4015406d8466 0x1b444b80e9040e 0xcf421e87230dc2 0xfb421384ad0a72))))) (q (q (q (q (w 0x101413d85e309ce 0x2442015c9130ba2 0x94015806d8b92 0x9cc3ff87dd047e) (w 0xae61e829a804b 0x225c015847f0a8d 0x244411e891304be 0x25c48e85c90542)) (q (w 0x9ec01288ff0326 0x9600182550fba 0xae02a823d1235 0x50a04bc39b0c25) (w 0x28404a86e507ea 0x484611802b123a 0x257c21c88d904a6 0x109c41780551236))) (q (q (w 0xa0a015c02511da 0x18cc35e89190c7e 0x13e42e1891d0db2 0x244413c816d11b2) (w 0x15600180bb026e 0x247436289db0db1 0x7bc06685c30246 0x2ec09b891100aa)) (q (w 0x244c0b688d90006 0x36e09e889680ab 0x109c4af843900aa 0xac01288ed0fba) (w 0xae1788250804b 0x55a012c02504a9 0x60c26f405580ee 0x5fc25f40ed865a)))) (q (q (q (w 0x64c25240e581ca 0x28c20cac0231236 0x225c38882771696 0x167c15a82cd0aca) (w 0x5940f181e505ba 0x86c0d5815702c6 0x66c06889130c7a 0x1dc48881950142)) (q (w 0x257c10785d30b92 0x246c012800311fe 0x39c0f742078046 0x64167818d06f2) (w 0x284011891b059a 0x275c195818c83df 0x71c24c8c231152 0xb7407781e30386))) (q (q (w 0x12840d5815703de 0xc417807701a2 0x6320f7c19b0142 0x19e44bd42518cb6) (w 0x27e455382870682 0x289c48886b70d7a 0x68c0d581390352 0xb7407781c304a2)) (q (w 0x13dc2e8819b105e 0x9dc3ee823f1226 0x10e44768229112e 0x81c01281ef11b2) (w 0x246c00180a1084e 0x1043a0423f8046 0xb3c12881a3029a 0x66c234823f0032)))))) (q (q (q (q (q (w 0x236421c88ed0452 0x94011891b03de 0x8a60508427040e 0xcfc11fcb6d0845) (w 0x7bc114807100d2 0x81c01284270142 0x10e413488ec8453 0x246c012807711b2)) (q (w 0x94e11489190046 0x23640e583290189 0x2f8413588ed0872 0x8c48d8025084e) (w 0x3161298229040e 0x95601180bf1235 0x1dcc35c828503ed 0xfbc066854b0c8e))) (q (q (w 0x2a9c41481011776 0x12a400d803512d6 0x24440b186b70d7a 0x6ec13b823302de) (w 0x68c0d588970272 0x614106829518b6 0x6439486210412 0x17443ff8915116a)) (q (w 0xc3ee80bb09e2 0x23b421c88d915be 0x31448980231236 0x81c114891904a6) (w 0x25ea0ddc427004a 0x1af44fc8aa7048e 0x225c18789a30d6e 0x7ac16683610272)))) (q (q (q (w 0xe841d4839b1222 0xac42e185610e52 0x6ec0dc81750e32 0x2b7c12a83991846) (w 0x23b405d843911b2 0xc01287dd084e 0x13c42e88253040e 0x8a448c80c51226)) (q (w 0x246413480231236 0x96011891b0452 0x169c2d185fd01a1 0x8c5de891a818b) (w 0x12c20ddc025123e 0x8c48d833d01c2 0x7de0dd858b004a 0x10600388ad0081))) (q (q (w 0x127c20180310615 0x10406181010e7e 0x10e447683ab17be 0x109c07481f711b2) (w 0xc6011891b004a 0x23b401285c50961 0x2364011891b0872 0x81e003822a83ef)) (q (w 0x8ba114c23b1221 0x8ae0fb832b000e 0x9448f812f0ffd 0x7dc011891b0006) (w 0x5240cd8156825f 0x244431e87ff057e 0xc1418382e711da 0x109c004807306ca))))) (q (q (q (q (w 0x246c0018025123e 0xc444b81bb0046 0x4bc489822b03ee 0x52434c87408293) (w 0x1d8a0a4c4270456 0x14244c986c7162a 0x5042a987ff057e 0x344292816d1222)) (q (w 0x6ec012891f09ce 0xc018889704ee 0x244c0fb80231236 0x61c284422b825e) (w 0x9845a584aa830f 0x61c0cd81ab02ca 0x8cc13b84eb0952 0x247c2e782290006))) (q (q (w 0xc444b81bb004a 0x4bc48980231236 0x6ee1158149061e 0x13e40c384a90451) (w 0x225c01281bb00ee 0x8c48d80030062 0xc3c097891303ee 0x1ffa097c22b0292)) (q (w 0xc444b812f057e 0x58a018c025123e 0x86c0d5806102ea 0x12c2030c5c90006) (w 0x8c48d80310326 0x14942c94025804a 0x6b438840318602 0x5260c08210825f)))) (q (q (q (w 0x73c137820b0315 0x5fc0c740eb81d6 0x10140c98bc0835b 0x6aa0ddc0231236) (w 0xa320e7c1810382 0x246c0dd891f080a 0x1ab403641f78046 0x8c48d800111da)) (q (w 0x3345d2840c8417 0x8a618a8211958a 0x262c03b821b0dcd 0x394061822911b2) (w 0x4cc2f5889704f6 0x27e4476871f0ef6 0x18f435680010eb6 0x174c012882f1222))) (q (q (w 0x247c011891b080a 0x172448980030376 0x1c5c2f3852a8453 0x82e33c820a8457) (w 0x1eca117c16504d9 0x65408080d10436 0x30c41780770892 0x2b1448f40c381ca)) (q (w 0x9c03640e58376 0x23b406680e5112e 0x195434d84f90002 0x27e43be89650f0a) (w 0xc13d83b50ef6 0x246c0fb8913004a 0x64c05f40278046 0x1b6011891b080a)))))))) (q (q (q (q (q (q (w 0x1dec4fc84f90415 0x225c0dd891f059a 0x1e14365802704ce 0x244c13d8025076a) (w 0x246c2e9800303ee 0x225c166822f0046 0x1e14365802704ce 0x174c012827b076a)) (q (w 0x6ec48f80231236 0x9e0fb89130006 0x2fe0dd8aad123d 0x1dc0ca80d100c1) (w 0x9745f7840c80c3 0x247c2e98263056a 0x1b2c11982270376 0x4cc3bd89670f0a))) (q (q (w 0xc01280231236 0x3960fb8913062a 0x225c03088d90c16 0x101400088ed017e) (w 0x9c0fb80231236 0x1dc0c7406182ca 0x13dc27888d91232 0x246c0b2806109ce)) (q (w 0x9c0fb89130046 0xa8405d822a80c3 0xf8c3ee8139159a 0x17240cd88ed02ae) (w 0x139c278863d1232 0x246c0c9891d004a 0x244c00184050046 0x2fe013807703ee)))) (q (q (q (w 0x4cc15081391831 0x1f740ab82270466 0x30c0cd80d1112e 0x2fc00088ed032a) (w 0x247401288d900ee 0x8c48d84050326 0x7dc00181bb123e 0x2be412440bf804e)) (q (w 0x1e143bd865513f2 0x78c0eb40c38bd6 0x225c16686670452 0x55c09c80c304ee) (w 0xc5403085d3004a 0x2fc27b800111da 0x1f7415081f71226 0x6ec48f8027105e))) (q (q (w 0x246c0c9891d0006 0x842000c4050046 0x1dec0998897059a 0x2b0c3ad89f90e3e) (w 0x18401281a91222 0x244c05f84f7062a 0x6ec48f802703ee 0x186011891b0006)) (q (w 0x1f5444b80d901c9 0x40348071003e 0x6ec48f87ff00c2 0x244c05f84f7004e) (w 0x66c011891b03ee 0x6013806d1232 0x9e2a781450975 0x246448f802d1225))))) (q (q (q (q (w 0x16740ef8096805b 0x15d424c8c230ab6 0x186121882f15e6 0x64c03085c30ae5) (w 0x186273823d123a 0x1b61a9835b0839 0x2fe1b4841506c5 0x1564262806d0b4d)) (q (w 0x1b624c81c7029e 0x7140cd812b1846 0x13e431e84e7105e 0x13dc46c84f11232) (w 0x23fa061c0611226 0x30c25840d98002 0x26345af40e58aaa 0xca425885c5067a))) (q (q (w 0x80c072863d00c2 0x139c2d383a30002 0x18411d40018336 0x1414072c9131222) (w 0xca40d3418f89f2 0x64c2aa863d032b 0x66c2d380010962 0x362000c4e7031e)) (q (w 0x600080c38186 0x6540d3c5c30c79 0x139c06184b10326 0x116411a418f831e) (w 0xf74611819315da 0x12c40d384b107b6 0x30c000818f06b6 0x13dc28180e48003)))) (q (q (q (w 0x247a000c00111b2 0x13c4316891300c2 0x4ca000c0011232 0x225c066810d177e) (w 0x188c57b8425056a 0x30ba030c193004a 0x59427081cb0206 0xca42e189110246)) (q (w 0x77411982770326 0x4cc3c286cb0caa 0x30e0c9877f004a 0x23b40618703112d) (w 0x24740c980010b8a 0x6c2061c9190c66 0x884476827b0206 0x2444012877f0b8a))) (q (q (w 0x8741fd40e58b86 0x244401282f10206 0x6562e288ec831f 0x170c4178095031e) (w 0x4cc3be899d12ca 0xc0728897004a 0x247c00080c311b2 0x2464319891d0c5a)) (q (w 0x187c1e180608187 0x247c0c980030936 0x2464319891d0c5a 0x5d416340618002) (w 0x82400c87190ac2 0x40c09884c90272 0x17142e188ed1222 0x44898003004a)))))) (w 0x30c1cc80611846 0x247c319891d0326 0x30c9190c5a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121032800),(1,52),(2,2150148362716445149295238034014212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,140200551743609),(14,1135026966690889852),(15,9798992004),(17,249),(18,786521),(19,107599010100150317097590829),(20,160631556181250641396801947504194756010001),(21,309515538334565624204746891293),(22,968343196634234976),(24,8892362086603686486152),(25,13221855373),(27,1085458780668362792),(28,631422266524088385719921795234),(31,130869245478019521155612691),(32,972895731307700359),(33,93696215411453565665189895),(35,1148543264204030006),(36,130868802688602808906743815),(37,104465886683271),(38,89619191332988),(40,8892290020762841546792),(42,1044945626281050152),(44,871539107576435629294948507717),(48,1080967272782889015),(49,2072663),(50,27039163089288626107046631369584296689944263729190),(52,9195020328),(53,139644419694647),(54,42374031000832070813612695124840824872),(55,110510113611816),(56,9195003944),(58,110510113595432),(59,13490004008),(63,1207024624592855044),(64,77077913371533560258298018),(68,1148538315932745878),(72,9297839136966555172918),(73,108202919607636518030991401),(74,1148557008704086178),(75,1139540462124245180),(76,131954817900625),(77,8560081975006121230376),(78,105015642783906),(80,140203907670112),(81,1022566885453503851782761398303),(82,968378385771323432),(83,1148540514955649170),(84,1010191111469124477347149619227),(89,8892402629996522873008),(91,93997782959210404992327709),(92,136347965464663),(95,70125925753893649177411720),(96,596759037991773182212183531668),(97,131956898472032),(98,7261699396540531673183690857160759),(100,1148550411634532559),(101,954845044417790005),(104,132506789158952),(105,136347025940567),(107,118761685827607),(108,1753184),(109,140202161733686),(110,1148550411634647206),(111,272377942209160294035299385385),(112,1139511319159767112),(117,8486470648441458442281),(118,8781695141206379520040),(119,1148557009375174818),(123,8892402627247341117606),(124,1044931881580273704),(125,240186664045588888474223894542),(126,8892393596405767504012),(129,6443147285),(133,9408875427566454497480),(134,11437526295343385714710),(137,122609573920968),(139,16980295801),(141,11363649245956488470569),(143,767558489734897463723628421127),(144,9408879927867479810249),(145,11437526291494960676886),(147,140203907317935),(149,1085493418036633776),(150,140200551743650),(151,19608344260406572546813518523194982422),(153,13872496536165005320245),(154,77077913403062605940588720),(155,31133566480215799031472148),(158,17114521783),(161,8855477605105967636676),(164,8523364136588206456872),(165,139654620749944),(166,95118829854760),(167,125905692565544),(168,299612924825278217823925477414),(169,257522057164249041770960535557),(170,37480832969660160274808860),(171,1044931881580167208),(172,2454443940286366640565195148435478),(173,1072164276793168497290850508841),(174,774709854475821097),(175,70622499146272974635121726990330511407),(176,1026911433608568873),(177,1026915284114505781),(179,8782575543664582236356120462827556),(180,102266259734690),(183,11363739317949035880468),(186,11879686184),(187,72846340952451042572828712),(188,100617059360808),(189,96218475716648),(190,127005338427432),(191,100616522227752),(192,127005875298344),(193,127004801294376),(194,11879702568),(195,257522661627091298389806456873),(196,819750800901324841),(197,1035923583015108649),(198,1035927981531652230),(200,76171219038349435975631013),(201,16980295776),(202,16979329108),(205,16174686248),(206,1148518521837502626),(207,128104313167912),(208,128104178720808),(209,792724804889280552),(210,1044931881714614312),(212,132506789388328),(213,1044931881714384936),(214,8892375579255995686952),(215,139100905914530),(216,250090487439953623464771133460),(217,1148518521837469846),(218,1085495618804056136),(219,130869429986006400537894943),(223,299612924825390811113144623135),(224,132506789404712),(225,138551150108725),(227,140202632118434),(229,128108608430120),(230,767587809691228790695454482463),(231,8892371075659052679208),(232,13909115278344661147684),(233,8322211925),(234,1148550411634221218),(236,1148550411567202487),(237,131956026753228),(247,77077913303971868393078824),(248,4361243003350225510317978775117865),(249,1148548759145513122),(250,41875306563660186384896360287744491558),(252,10551960974367977103386),(253,36574101688949639504896047),(254,93696104703966975552249871),(255,849301824778242454126999568457),(256,631425591254555267487008948396),(257,14362288214),(258,1085497268139057319),(259,972895731307307048),(263,136352864346199),(265,1117010915222388856),(266,824250550828695592),(268,386578382959305066761281567924922548912145),(269,70126184003809830262341765),(271,8486470664937690030214),(273,33853833920188962826453008),(274,76170812989267692187197481),(275,8120639543),(280,1116958684795871317),(283,567608270036801927830922425464164473708550),(284,59489605733910268203474826212166672452),(287,8486475169636828758150),(296,8486475169635620995239),(303,2089338279965867190623188763975721),(307,767558491468895913001538101270),(318,1116958684124471319),(323,13134550211474074664996),(324,139654956302436),(325,1032478867289171909012273487901),(335,93091900048575593386975273),(337,59490173641381890570256842944502349860),(339,130857387212871),(341,874014987433613924766583267357),(345,292182262422707962826025254932),(352,138552692973661),(353,16107044936),(354,1116958684795887703),(360,136355549012088),(362,139650796011693),(367,30225949719762040749342724),(370,12618253041644019048499),(371,108312969494662),(375,4259615216634865371870020713575019373090258988),(379,314467903544966805623409025044),(381,886454532439467932373360123908),(397,124824800887933254664364063),(398,108202698242201285713911815),(399,1143983580289343509),(400,12027664488512367419398),(401,16912449588),(407,14899929286),(412,1035941177416278150),(415,118207634505824),(418,628946386445513125418316988590),(424,126034243374027727887212564),(440,15053020595190753755202),(441,14832795855),(444,1085495067304075437),(446,933434598162037659675272847380),(452,116558232870965),(453,1085493418036633764),(455,108203030288100962167349295),(456,51177732271744540592822693277680771078),(460,1148549861811642583),(466,1491011),(470,3984960646211910934569),(474,13872496535615249514537),(475,122610379292876),(476,113945612425733335698677830),(479,70126220901794977823129734),(480,1753174),(486,19608344260406572436133050232445648910),(496,93090424327065744735379485),(500,140203907539151),(508,77078171648469690242531448),(510,900766659550552085),(518,12617996333166656798742),(520,20771378191899166632398626289141383188),(524,1148536116775346377),(527,122060220735671),(534,9371981942711529709673),(545,1026875696326549525),(550,4706083593995028985776417889378436),(553,1135025313731870844),(554,140203706245335),(561,812120101421584147896101838865),(562,139104864895076),(564,118211795378312),(568,32039670540121858879045636),(569,8892375591354986004653),(571,17979519752925893938920176139958621337340605258167018982785028),(578,74957828417530803249389599),(582,1144050652847808599),(584,255046177048816334215395442708),(586,1032472521535549691716440498212),(587,1032469801304868081667202785300),(591,139652943814862),(592,9408924972659309617328),(593,1906764406487333341657515841339414),(597,13208413748962578186278),(599,16783369646371238462501565343279161364),(600,17047715961),(601,12544200349672429223955),(612,36573843362456871457030164),(616,6937198167393267421107041015103510),(617,8855513643798457016494),(619,9372031484513433788581),(638,841871766395720516742760923189),(644,11437445230550093045801),(646,1032473428561973812063675949092),(649,886396201694690895436865437737),(650,8744729581171271843976),(657,138552828133500),(664,596752993362621062023832731781),(668,9150634525732254580777),(670,9371981927318366920809),(671,9298194951023394496617),(674,1022569908321500267456127115302),(691,990910679572848773),(692,117111478468741),(694,77075957759925228714279033),(696,13503584177088541343790),(711,93091014604860055328366597),(726,2089306092919866334079714331009046),(732,5131749246880417983070683349295145),(761,1144046804959764569),(765,15053101672080754704428),(769,819701865049923605),(770,1035932929870848134),(774,1035883995092918293),(780,1148538315999994006),(786,586820152427797783963521949737),(799,3481897),(800,1769950938648330244),(801,1787965337157812228),(804,1823994134176776196),(805,1842008532686258180),(806,9924825742699498405954),(807,1032474637598514425730978979908),(808,3514653),(809,1035953272043544681),(810,3547445),(811,255046176163273525740431646761),(813,118761685573767),(821,9335169515514951745656),(823,14905446626656480772125),(829,139104864895060),(830,3547421),(831,3383583),(834,3547423),(835,231981141728482844655400983932343267865469223761395716),(836,16979525732),(837,247607956756593339174915981316),(838,9408956492909435781240),(841,7261870192367526728186649626689543),(843,9408920472909516357799),(845,3547433),(846,8376890210369236453171560085528607),(848,1783483730447679532),(850,1819512527466643500),(853,2454429081983027260147209089753119),(856,2454421654342791547861161648398358),(857,9298194966416557285481),(865,12617900199),(869,3547447),(876,93091900341327161687711773),(877,138553432187084),(878,14647106643980540108804),(881,139104865665144),(882,139101979844796),(884,1085487370991116421),(893,3481929),(894,3514697),(897,127008023060663),(898,72846340893926240267346056),(904,108203214782563847118823462),(908,139102986543277),(916,1148549861811404974),(920,1085471976418721946),(924,3514721),(929,2150098843603716459575852614696964),(932,7707912408426216663415356075507772),(940,3481959),(949,139104395952301),(955,1117012568181407864),(959,2072628),(963,1116993323036344440),(965,1135043454063018081),(967,1148545463832207567),(968,3416445),(969,1148550411634647175),(971,15975416329177034686484),(974,3383679),(975,1022566885453503851782761398294),(984,105011481419843),(996,36573991003988746660413476),(1002,17114259603),(1032,631424382328659081766752018552),(1039,9371972920119112179817),(1048,9408924972109419585698),(1052,1035953266741813289),(1054,1080989268317249641),(1095,9298185943824139755625),(1108,14429962423),(1109,389300641935232441916208542080267184160785),(1121,2150190453584585897409895756611588),(1125,1116972980930379896),(1170,107598235323379625314820132),(1188,12282331286),(1195,954873080286290009),(1202,3416421),(1203,3383639),(1205,3383607),(1208,93694961032856553415680031),(1213,108203214782563847118823494),(1218,227799103071384261606796066828),(1225,36572293687334791633207316),(1226,140203907670206),(1227,140203907670199),(1230,3416405),(1234,136354877857879),(1235,93091014622876103306788905),(1236,299610809426589945040801923092),(1243,16979525716),(1251,7933005284632488460420),(1253,3088693),(1259,8560262140434176327816),(1261,3416373),(1271,3514709),(1276,3383655),(1285,85838345315539249942134796),(1297,12544222869320035377220),(1299,11363464596172743024676),(1301,933434598162037657476048125972),(1306,732891939054749636707565772838),(1308,102762273731957281459183645),(1322,812122821652252239999162458182),(1327,17114710199),(1328,732891031327367257607480066056),(1333,841875393615923736397451247669),(1334,124523196739434889154707524),(1342,1085498367650930864),(1346,2150128559605231334346751075393563),(1363,3481957),(1378,17114259606),(1384,1116992766971650089),(1385,7969930299079092404295),(1387,1135007169977704471),(1389,9298185943824139460677),(1391,1148536666665377993),(1397,307042983687519092713074475052),(1401,140203907670238),(1403,17114579127),(1407,138554572218465),(1409,108203214755541699464142895),(1410,139650191532151),(1412,9408924972660920287408),(1418,89464347826474012186419205),(1422,1135043453593198689),(1427,9408924972660920205478),(1442,136353804632183),(1443,12987449133546267705432),(1444,122610379309262),(1450,108202698242201285109932073),(1456,1148549861811667150),(1457,8191327264457543311495),(1465,1148538315999994054),(1466,1148550411634417862),(1467,1076488417469587590),(1474,8892375604549595537584),(1476,7261394823392441142168785078640663),(1493,2393557093766823631470800968851478),(1500,102762421346446116274118676),(1510,118761685434463),(1519,118761685901462),(1520,1148544913069760719),(1522,122060287959175),(1525,17114734767),(1530,119311306784854),(1532,113643491687314119574593577),(1533,1148550411030487230),(1537,13872496534515737878569),(1549,262463237744553761983627837444),(1551,1135017065582436433),(1559,93091014604860055328464916),(1566,120960574890117),(1570,130857454854279),(1572,14429905062),(1581,118210252169382),(1590,108203214755541699262930991),(1593,16979361888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x92c3ee80bb0329 0x1e1432a8061052a 0x9413b82330266 0x2464319891d0006) (w 0x1a5c62d40618002 0x18444b82cd14be 0x247c319891d0326 0x18606189190c5a)) (q (w 0xbc47684410201 0x9ec0b081b1006a 0x135a061c4ad004a 0x9c40c080e5833e) (w 0x30c0cd82dd013a 0x64c0748003105e 0x1092061c58b01c2 0xdcc1db81318672))) (q (q (w 0x9c40bf8181043e 0x1dac2ae80fd0752 0x3a40cd82dd013a 0x27413d81b0813b) (w 0xcf400180250186 0x23b4081858b01c2 0x31cc41781930b8a 0x66402e82228187)) (q (w 0xe440588743146a 0x30bc0b3829d052e 0x163c34d811b0282 0x2f3202ec2330caa) (w 0x45447681f90882 0x132451383910176 0x1a141138915116a 0x1e1436581cd0caa)))) (q (q (q (w 0xa2a08ac0250266 0x57c33786a10bf2 0x5140d281c11226 0x190c32481150272) (w 0x10c0868165019e 0x66c3ff806b02a2 0x24443ee858f00ba 0x1b2c32a89f90b86)) (q (w 0x1e143be877b0f02 0x225c11382330266 0x22d430a85cf0186 0x162c0008025122a) (w 0x10e001819300c2 0x33c1f3803f0fb9 0x1b2c4fc86930c82 0x4cc0a987850ef6))) (q (q (w 0x76444b82270466 0x1ffc48888ed0952 0x2842e185c50f46 0x10c48f802d0c76) (w 0x162c0008025116a 0xc0c985ff00c2 0x19541f08194805b 0x9411381330f0a)) (q (w 0xfe3ee82950006 0x225c021c0e91291 0xb40c982b1007e 0x59401b402d8002) (w 0xcfc132826700e2 0xde0018233019a 0xfe0f78207047d 0x11042e489110236))))) (q (q (q (q (w 0x1ae00182950142 0x30e284811f0009 0xdc035810311d9 0x19540b782490272) (w 0x8cc09987850d96 0x244c2e88025044e 0x36c00182950142 0x4fc58a84c8806f)) (q (w 0x5b4284829f000a 0x1a6c36582770466 0x35409987850caa 0x11043ff803f019e) (w 0x3343ee86d911da 0x10140508913122a 0x9409987850caa 0xad40cd82dc807f))) (q (q (w 0x1b2c01f810d04ce 0x9409982770f0a 0xc05089130ba2 0x940ec8896804b) (w 0x364050891d006e 0x184000802d0962 0x964e5811a8003 0xb613d837d0769)) (q (w 0xde00580110099 0xfe19c80e30111 0x13605d846d1351 0x17ac2d585a9095d) (w 0x141405d846d1456 0x18621b814104f6 0xed43e881550049 0x62c3f082710f92)))) (q (q (q (w 0x15b44ca827f0156 0x50407e801902d2 0x7c01b816104f6 0x8e457540258fbe) (w 0x27e437e8a23028a 0x1e0c4ce850d0c9e 0xbc4254877d0ef6 0x4cc0ec87d080d7)) (q (w 0x1f843eb85d100d6 0x169c2ba84e701a2 0x1f4c012819b0b46 0x1dfc1c38beb0fbe) (w 0x184c1d4839b08c2 0xcba012c4370ab6 0x2ddc035c2dd0c3a 0x66c2d185a701a2))) (q (q (w 0x90406181588143 0x28ac44c86cb027e 0xb41da829d0f0a 0x248c40089210ba2) (w 0x10dc01280bb00c2 0x159413d8461013e 0x62c13888390c42 0x15b40558019132a)) (q (w 0xea43bf816101fa 0xdc5f5855b0c26 0x7c44494025803e 0x2ac0c58271004a) (w 0x3f400c856d132a 0xe6c1d480a102c2 0x17142ad877f0c26 0xdc077801f0b86)))))) (q (q (q (q (q (w 0x21407e402597d6 0xd54044408582c2 0x3442d380e30c32 0x8b42ae803f010a) (w 0x126457981c70efe 0x7c0778025002e 0x9601b85c307d2 0x71c0cd814d02ad)) (q (w 0x139c41c8075007f 0x4344b5877b0266 0x2160668623056a 0x2ae18180730a61) (w 0x126420d8417001a 0x1cc2042c3e9010a 0xad431180ef014e 0x17ac3c286cb04c6))) (q (q (w 0x2401b80850ca6 0x33413b82330baa 0x171405589568013 0xfa424c841b001a) (w 0x8b40624085884e 0x23c447786e9038e 0x342e2855b12ae 0x23ba053c43707d2)) (q (w 0xc3c2e288f112f6 0x1b1c3ac80a716e6 0x187c15a8565021a 0x10dc21385d50c46) (w 0x33400485e5010a 0x18c1018635006e 0x34403a80be8013 0x184c1cd80a0810b)))) (q (q (q (w 0x26a050c55b01de 0x3440e3819b029a 0x1114098407580ea 0x1f62053c3e90842) (w 0x10dc47988ef00ba 0x1d744fc877b0266 0x1f82055c2770baa 0x24c478892100c2)) (q (w 0xe431085650156 0x14c41b48839061e 0x11143748303010a 0x342ad85c500e6) (w 0x6c201cc3e90932 0x23c446e89210c1a 0x4ec067800480e7 0x24c0ac8197008a))) (q (q (w 0x16742d38565042e 0x5b43bd89f90d36 0x17ac3c286cb0a12 0x25a002c5d504ee) (w 0x248c400800501de 0x178c29c807305f6 0x1e1434d855b0b8a 0x9dc2f5877b13f2)) (q (w 0x255c05085d50ca6 0x126400685c50072 0x170c1f48009014e 0x80c012801b006e) (w 0x18bc31c863500c6 0x1f42002c3a50002 0x1714050889300c2 0x115419c806a8013))))) (q (q (q (q (w 0x1d403088928073 0x8b401c84790fa2 0x3424c81c70ed6 0x2fac077818d0012) (w 0x170c1f480051132 0x18c1018025006e 0x431786390c6a 0x3a419c8088800b)) (q (w 0x762004c499083e 0x18d401b800501de 0x184a002c77f0002 0x156c07781d50166) (w 0x15d422a800d0073 0x18e43178025000a 0xdc031820307d2 0x4a002c0010c6a))) (q (q (w 0xfa42ba84550072 0x1df428683fc804b 0x224201cc1330992 0xe444d86030922) (w 0x11c22184c88073 0xee409940398072 0x224c47888ef0baa 0x1ac30e830f0072)) (q (w 0x139c06889570e62 0x168c2d381d90aca 0x3f4116813902c2 0x11841cd83a90ada) (w 0x156c3bf86130222 0x2fac2e183770b8a 0x4e40d1404581de 0x1954034839100d7)))) (q (q (q (w 0x5443c2816502e2 0x175413b84eb0bd6 0x23c447988ef0fb2 0x2ee2039c03d1126) (w 0x271c4bd88dd0c1a 0x98c0668089061e 0x1dec365899d13f2 0x175409987850efa)) (q (w 0x194a03ac2770466 0x1d62138075088a 0x194c01c805700d5 0x39c03484450112) (w 0xad457b802500e6 0x1dfc5f28427045a 0x1dac23c84610c46 0x54201cc499038e))) (q (q (w 0x9ec490804702da 0x1d43e840479072 0x8cc06f407380c2 0x11c039889311e2) (w 0x118423c803904f6 0x1ec43bf876b084e 0x71c5f28565056a 0x126422a862315ee)) (q (w 0x3c1f480450026 0x170c0028025000e 0x18d401b80630406 0x27e40ad40058002) (w 0xf32012c7850ef6 0x7ec581817118da 0xa5c32186a103fa 0x267424b89f90966))))))) (q (q (q (q (q (q (w 0x1df43bd81450d96 0x4cc26481530f0a 0x12a42e8823304ee 0x115400940398176) (w 0x1892022c5751062 0x24dc49585a304f6 0x11409583dd01a2 0x11540098a7d006e)) (q (w 0x18e16680a4808f 0x12cc14e82f30d15 0x1df44ce849707fe 0xe409982770992) (w 0x24dc29f83230176 0x10dc01e8943119a 0x229447387eb0582 0x1ce1f6852300c6))) (q (q (w 0x15d40e0818309b9 0x184191407380e6 0x1d0c23b40759256 0x28e425988a50b66) (w 0x26744fc813f03b2 0xa5414e82970d96 0x1e143be877b1456 0x2ec13d8bf9005a)) (q (w 0x1e4c49b85d10006 0x239c039850f00ea 0x74c21b8943119a 0x1ce3f583ed0582) (w 0x1bbc267836b0641 0x19042d988c305be 0x4fc51c83ff0966 0x1dec515899d13f2)))) (q (q (q (w 0xed414e82970efa 0x10dc05d827b005a 0x24dc19184f90ba2 0x233403a84ad0f26) (w 0xcf40e9803d1286 0x4c0298088805b 0x24ac09c812b0136 0x250c46680390992)) (q (w 0x148c00389c7007a 0x1bc007803707da 0xe605d80d10942 0x2240e3805302ed) (w 0x1acc09580130932 0x11449b83230072 0x1bc03184a1114a 0x271c016819b01a2))) (q (q (w 0x148c16087eb00e6 0x18d401b83ed086e 0x1c0078001000a 0xf0436e8768805b) (w 0x7ec1d980470ae2 0x7d409184ab0aca 0x27e42c781ab02ca 0x1e143bd86cb0caa)) (q (w 0x233411982770266 0x66c06884a100de 0x6b201cc92b09d6 0x80a01ec06f01a2) (w 0x1162138431040e 0xf445280390fd5 0x3442ba80ec8073 0x24dc01c8322807b))))) (q (q (q (q (w 0x94201cc5c9007a 0x6aa01ec17b0882 0x131c031803d00d2 0x59424480a2807b) (w 0x1dec03481ab101a 0x6aa023c2770266 0x2294166817f0096 0x23ec01e83c1008e)) (q (w 0x239c0cd832309ee 0x18e447d80450072 0x81a01ec6350c5e 0x58a023c8fb0882) (w 0x5fc02581a303c6 0x1aac45282cd03b2 0xf0419183150912 0x131c0cd8007008e))) (q (q (w 0x23ec01c88e709ee 0x11401e81a9101a 0x18d4317863911f6 0x794027809a8073) (w 0x60c100859f164e 0x24dc2ba87930382 0xe631a819b0072 0x1ac201ec5751889)) (q (w 0xad416688a515ae 0xf042448621008b 0x10ec3c9892b0aea 0xf601e851911ce) (w 0xcd427284410cb5 0x23ec4068575007a 0x300c0128322807b 0x172449540479286)))) (q (q (q (w 0xed2027c8fb0097 0x271c01288e70876 0x39c0208423114a 0xdc001827b0882) (w 0x23ec003800f1286 0x22940488ac480c7 0x18c1e08431008e 0xe401e8937009e)) (q (w 0x18d40078007005a 0x269a016c001000a 0x1e1432a8ac505ca 0x9ec1da877b12ce) (w 0x22940ec82950096 0x1dec26384890d3a 0x2034218827b076a 0x2bcc24080448073))) (q (q (w 0x15d42e4892b0c42 0x23ec0018039126e 0x18d400283c10862 0x115400e40398002) (w 0xf601b85751062 0xed4012813d1149 0xf449b800304f6 0x239c2e484191256)) (q (w 0x99a012c8fb1286 0x229411f86cb019a 0x2fe410f84410f0a 0x174419e800304f6) (w 0x1744954045926e 0x4cc3c285c90fd6 0x17544a188cd0006 0x1144cb88a504f2)))))) (q (q (q (q (q (w 0x9647d80250a1e 0xadc15d869b00c9 0xe1c5aa81870eba 0x1864211801d061e) (w 0x1161d6816d0952 0x33409180b70fd5 0x203420c816d008a 0x7641128c5a808b)) (q (w 0x24dc02288a5059a 0x172420c892b007a 0x17942f4800311ce 0xe401284270876) (w 0x1431a863911f6 0x17ea012c02d0002 0x125432584c1072a 0x2f405a816b12ca))) (q (q (w 0x300c0d881510efa 0x2b6c44788e70282 0x62406e80f71256 0xad400c82cf0392) (w 0x9ec4668575132a 0x148c09e88a50006 0x16cc535403987da 0xad43108565099a)) (q (w 0x1dec0a8899d13f2 0x13e41da816d0efa 0x22942ea8039126e 0x10dc001827b027a) (w 0x18e401283ed0a46 0xb400080050c6a 0xe62e486b2804b 0x4d2022c1c3024d)))) (q (q (q (w 0x167c06881a108d2 0x11e0cd82dd0c3a 0x12e22084530841 0x23404589db0721) (w 0xf044b880fb0d8a 0x53400f80470096 0x250c466813903ca 0x6415a87eb101a)) (q (w 0xb3445282770f86 0xe2023c19b05ba 0x203421881bf15e6 0x704302404f914a) (w 0x12c038803f0346 0xdc0cd804f0406 0x12e16682b50c6a 0x157c0f5839f0b45))) (q (q (w 0x168c0688112809f 0x154447405d8b3e 0x1dc089406389ce 0x80a032c1570b4a) (w 0x3fc07981bf047e 0x181447381a30876 0x18c03281c101a2 0x1874027805d0ab2)) (q (w 0x6445280470096 0xb416e82b5059a 0x940cd880d0006 0x11e00280010c6a) (w 0x80c2208453047d 0x1e0c37e834f062a 0x307c3ea88a50266 0x24dc02d8071003e))))) (q (q (q (q (w 0x12e31a88e70876 0xc54175854514d9 0xf04063803b0912 0x1f5410f801f183e) (w 0x12c0d18165031a 0x34449b88e70876 0x11440684e70382 0x12a01dc6350336)) (q (w 0x167c03b85750072 0x7a40f3803b02ae 0x7a027c19b0c6a 0x3e403880f3015a) (w 0x3d40d9405b82ae 0x68c063818d0806 0x21c01983a90106 0x704068803b0096))) (q (q (w 0x5a4147805b09ce 0xdc0cd8045009e 0x74409940338c6a 0x67421d88a504ee) (w 0x139c068819f11ce 0x100a01dc139006e 0x15ec07a80f11692 0x2bdc0f981b305ce)) (q (w 0x13e3ea8997043e 0x13c025818d0355 0x265401c82950076 0x6401b819b008a) (w 0x94001803303c6 0x18d40028047005a 0x1b6c01f40398002 0x1dc0b185670e0a)))) (q (q (q (w 0xec01c85c90892 0x11c14a803303c6 0xc01b8025005a 0xce00280010c6a) (w 0x1acc03b84450061 0x1df425385eb183e 0x174413b84970556 0x22a449b801d114a)) (q (w 0x120424c849b052a 0x640e382dd132a 0x66c3f580bb086e 0x240c64039806e) (w 0xf423981ab003a 0x66c06880770942 0x68c09c84c88013 0xee1668605114a))) (q (q (w 0x2b6c31184810099 0x78c0ab8c1f0352 0x2ec21b803b05ba 0x114004853f0fd6) (w 0x2ee4495403b8336 0x1df40d2899d0352 0x63426481330272 0x1c400f87d5114a)) (q (w 0x2ec21b853f0076 0x11400488e70fd6 0x32400e40098336 0x15d40e08a7d08aa) (w 0x148c16080390012 0x66c001803311f6 0x18d4002802d004a 0xb5416e40058002)))))))) (q (q (q (q (q (q (q (w 0x4e402a40098562 0x9dc0a88993103e 0x6940388162803b 0x7600e81650356) (w 0x1df407b881f0bd5 0x6bc24b857902fa 0x7415a82dd052a 0x17cc18f846d0b86)) (q (w 0x9dc58281c10fda 0x66c0048003114e 0x962e288fc803b 0x740e780690291) (w 0x27200ec19b004a 0x5e40d7894901ca 0x3a419e827101d2 0x2ee4144402d81c2))) (q (q (w 0x23a4099877d133a 0xd12019c5f30a7a 0x13242168555040a 0x1dc0d581570272) (w 0xc7c236803301a2 0x1fb40cd80030be6 0x7401688a7004a 0x50449285b8803b)) (q (w 0x940308288805b 0x18e4001801d0fda 0x18bc08b8635006e 0x1600284b10002) (w 0x108426980ff0355 0xb406681750112 0x5943658965021a 0x4cc0a887850efa)))) (q (q (q (w 0xad445085d504ee 0x188c57b81c70b02 0xc1cc849908aa 0x7619e883d124e) (w 0xc38c846109f9 0x26402687e6804b 0x9400c86230902 0xcf4099877d133a)) (q (w 0x6617880030876 0x76c00c813d1141 0xcf4493883d003a 0x18d401b85c30876) (w 0x253c57f81170586 0x431c80050c5e 0x187c1e1832e8033 0x2bfc08b80190936))) (q (q (w 0x18e43178005129e 0x171447b40198002 0x18e40028aff0032 0x5c00f40018002) (w 0x1fa002c00d0026 0x47408480210c9a 0x4400f400d8232 0xf82005c0150016)) (q (w 0x1c400f40118542 0x7940ab401380d2 0x53410a401583c2 0x5e0d9815704e2) (w 0x1284095806d0009 0x5a00cc0d10336 0x5e03b87d501d2 0x2dcc09089d703b5))))) (q (q (q (q (w 0xca40e58077088a 0x11543c78004803b 0x70400fca7d0aea 0x71a010c19b0aea) (w 0x1dc38240258016 0x6a45c2402d81a2 0x254411889b68067 0x11bc3f440379236)) (q (w 0xde011891b006e 0x4b201cc49b17f5 0x2c0b4403b8016 0xfe00581ae807b) (w 0x252023c00b03a9 0x2c040404b8016 0x5e0058016809b 0x3ba00cc00b0031))) (q (q (w 0x1214405400b8016 0x129c240832e809f 0x1bec39a8a55061e 0x24a45dc8713133a) (w 0x26dc05d84350b86 0x23941e887e9006e 0x119202ac91b1296 0x15458e405b8362)) (q (w 0x2d8202ac91b1296 0x834035405d95be 0xfc310824f030a 0x1c64309803b052a) (w 0xc0c28a83610736 0x1dc22282130836 0xd40b1403f8d1a 0x6e40c2820d0346)))) (q (q (q (w 0xa8a01ac6210e52 0x1adc35e89f9154e 0x22aa030c4a909d2 0x1d1c34289f91712) (w 0x19ba031c5df0ea2 0x96c06a86490052 0x132c3ae86851156 0xa1c2c8858d05f2)) (q (w 0x93c12680630976 0x12a427480bb00c2 0x27c56985df0466 0xe6c09c814d0196) (w 0x72438c86e50346 0xec30282d705b2 0x1f041c48035056a 0x1fa4464893f0202))) (q (q (w 0x24d41f680771296 0xa645183871252 0x41c03d831d1835 0x46408e8219020a) (w 0x1944309838f052a 0x1afc3e0839b13f2 0xc0c28a83610d6e 0x84c20d803f0036)) (q (w 0x4f445182330052 0x12a402e84810d1a 0x24d42e1892909d2 0x2ec3188953003a) (w 0xdc03b880b136e 0x252c3f488c9127e 0x7602a84451236 0x4f4451813708c9)))))) (q (q (q (q (q (w 0x252c49a863112a6 0x246c00e867b0176 0x9d4617401d8fd2 0xe6c1fc40298466) (w 0x1ddc3728143073a 0x254c090804b16e6 0x17fc00e832905a2 0x252c58e8055088a)) (q (w 0x26dc3c5401d9236 0x16bc17740359236 0x424083839300f6 0x46408e83ff1472) (w 0x1ccc33e899d0f3a 0xf4c253873d0e6a 0xfe24584350176 0x246c12284910d11))) (q (q (w 0x1a1a025c7e90176 0x2ee40b980cf05e6 0x984131824d07fe 0x1cd43658655133a) (w 0xa7414b804b0e7a 0x1f041e9803f094e 0xdc405848b057e 0x177c11988c9127e)) (q (w 0x246c21a87e90176 0x11c201fc91b0f16 0x16cc34984cf0626 0xffc51c82f305da) (w 0x1b143aa86bf13de 0x177c119849707c2 0x2542025c4350176 0x13ec02586890542)))) (q (q (q (w 0xfc01a404b82da 0xd649a88a311ca 0x1ce44bd8059050d 0x1af435f89f9154e) (w 0x4ba01fc4ed0d6e 0x23c05440558bbe 0x1d443428129024a 0x192432586a5004e)) (q (w 0x8cc02a817302e2 0x22c02440558952 0xd1c35283410c92 0x1ce41438027094e) (w 0x1d743aa875b12ca 0x15415d82590e22 0xfc1278a270162 0xf42d1827f0aca))) (q (q (w 0x5341e9839b074e 0x68c3e084030272 0x6c06383870612 0x13b4240868d0026) (w 0x33407182130952 0x8fc494818d0216 0x66c10385c9008a 0x2394464893f006e)) (q (w 0x228c49a85df0466 0x2544150840517ea 0x254c405801d0b8a 0x6e3f4891b006a) (w 0x2dc18780d704cd 0x2b442e489290cae 0x17144a882a10036 0x23943f4840517ea))))) (q (q (q (q (w 0x6e45189350bbe 0xd24346830f065d 0x1c4c07e86fb0752 0x13b43b5855d0272) (w 0xf4c2488bb905e2 0xb743e089290076 0x66c21a800b0b86 0x55c034818c804f)) (q (w 0x2d1c019403d834a 0x1afc240868d0e72 0x4e40a7824f004a 0x8cc01b81a9007a) (w 0x122012c19b1146 0x5c406a831900be 0x2a14006864b011a 0x8e4084810506e2))) (q (q (w 0x27e437d854d0232 0x1c3438984110cfa 0x13b40a381450e2e 0x12442548bb905e2) (w 0x11415080251252 0xdc405802712a2 0x24d42ef88c9127e 0x1fa405d801d1146)) (q (w 0x4dc025400d886a 0x23e405d800d15a2 0x24d401a89530036 0x23943f4893f006e) (w 0x1cd2006c8a31236 0x170c253892906a2 0xf4c4db80bb086a 0xdc40587c10916)))) (q (q (q (w 0x844a9891b0fd2 0x844a9878b003a 0x16a00dc91b003a 0x1fa44db80bb086a) (w 0x1e43a1402191ca 0x1f040338a6100f6 0x282c08c8105020e 0x1af431f88c9127e)) (q (w 0xa8408d86bf0ca2 0x2654060803a804b 0x202c0028025015e 0x15d40238be108aa) (w 0x1724494862b12a6 0x1fa401b840517ea 0x164a8891b003a 0x14442ba8047003d))) (q (q (w 0xac315892912a6 0x844a8800511f2 0x228c006801b15a2 0x246c472801d0fd2) (w 0x3602788f8800b 0x52a00dc66b0ed5 0x2f7c00d8951027a 0x252400e840517ea)) (q (w 0x1412b800d01d2 0x7b40c6400591ca 0x40432483890d4a 0x33406a80cf020e) (w 0x19fc32888ab0232 0x1afc03d807d00f2 0x8cc12789850d6e 0x58c0038604801b))))))) (q (q (q (q (q (q (w 0x3414a85c305ba 0x241f680bb0f82 0xafc3158951136e 0x24fc46480371146) (w 0x66c0ab81390356 0x122c3f4801d01a2 0x111403b880b12a6 0x135c4a44009800a)) (q (w 0x66c0ab800901d2 0x1403b801d01a2 0x2c36182508013 0x1c408844c8017) (w 0x5c0058045031a 0x1dc0d580090032 0x111400e80d10336 0xafc4054007800a))) (q (q (w 0x172449480b70a12 0x1192004c8a30fd2 0x2447c80bb05ee 0x228c49a89530fd2) (w 0x246c3c5891b000e 0x3ac465400992a6 0x3a422280410ad2 0x360dc80428017)) (q (w 0x1dac5b18373093d 0x111400689490316 0x2c00e8c4901d2 0x1448d80070012) (w 0x2648d89530f16 0x8dc15b87550a25 0x15342a78509023e 0xeb405b84ef0542)))) (q (q (q (w 0x1714494880b12a2 0xcf43f483ed0b92 0x2e2ef8233000a 0xe2c018802f02b9) (w 0xe430c877706f2 0x142413382b5019a 0x254400886b712d6 0x4dc49485250b86)) (q (w 0x177c00588f90176 0x2409e88a315a2 0x111400e87e9000e 0x1e49a891b000a) (w 0x55c0d58183077d 0x2628c819b00ee 0x1adc4b580d704c5 0x170c05d89290052))) (q (q (w 0x18ac4a885c511f2 0x2b4411985db057e 0x202c22287e91146 0x2448d832912a6) (w 0x1c0c00e8005000e 0xca45ba8005000e 0x8c002801d000e 0x143718950800b)) (q (w 0x242c069894a800f 0x12344854009800a 0x6440ab400b800a 0x66c0e08575009a) (w 0x24d40ff84d0801b 0x242c10788e5001a 0x7042ba8748801b 0x134420789350b5e))))) (q (q (q (q (w 0x1cd4399879112ce 0x1f045a283d3094e 0x2c00680130faa 0x23940cd85ff08de) (w 0x242c4058489041e 0x167a006c7e9000a 0x66c2ba8201002a 0x144200845e8023)) (q (w 0x14c02b810f0202 0xb3430e818d001e 0x540f1859f05ba 0x4410d8163037a) (w 0x11242e4802d0eee 0x1dc0ab81ab000a 0x114068819b0942 0x1c5c3cb82b2801f))) (q (q (w 0xf8c2148a390176 0x1fa4237800f11f2 0x4e440584890016 0x3403b80d102ae) (w 0x1448580090336 0x23e2006c0070bfe 0xa9a007c9290b92 0x259c3cf840d02ca)) (q (w 0x15d449489a70d6e 0x8cc2d68935009a 0x4647280051216 0x1c7437d84630f81) (w 0x239418a84fb09a2 0x4e002890b041e 0x228a008c2750021 0x4c49a8011132e)))) (q (q (q (w 0x202c24480b912a6 0x46002890b041e 0x4e00282c51215 0x128c08d83e3001d) (w 0x242c34e816d0d6e 0x3e13a8233000a 0x2d2461e87871589 0x23e431086230af6)) (q (w 0x2eac00ac2cd000a 0x2e44a987e908de 0x228c002890b134a 0x4c4058935001e) (w 0x6dc39e400f8022 0x11bc4ca84a7056a 0x228c56883cb0fd2 0x6d402389971612))) (q (q (w 0x2e44a9880b001e 0xcf4002890b0026 0x9d412f400f8022 0x4c00a88a28027) (w 0x24a4002890b126a 0xc6a009c8f90b92 0x46c16e86b7056a 0x167c4518ad103d2)) (q (w 0x15d402389970402 0x202c0058013036a 0x10a447c85c91252 0x24008833d001e) (w 0x242c00385ff001a 0x9f44854009800a 0x2b140054005800a 0x2406680051146)))))) (w 0x1c15087e8800b 0x4011891b000a 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h64 h76 h80 h92 h96 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3973 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1145 21),Z2161,(R u64 Z3160 64)⟩,⟨⟨(R Z272 u5 5),Z4044,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1449 21),Z2382,Z3463⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4125,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1750,Z2660,Z3663⟩,⟨Z971,(R u101 Z1898 101),Z2850,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3993,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1201,(R (R Z2219 u105 105) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1519,Z2437,Z3521⟩,⟨⟨Z737,Z4141,Z737,Z737⟩,Z1787,Z2683,Z3724⟩,⟨Z1031,(R u101 Z1936 101),Z2908,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4010,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1293,(R u76 Z2253 76),Z3319⟩,⟨⟨(R u76 Z488 76),Z4092,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1573,(R Z2567 u58 58),Z3570⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,Z1820,(R u37 (R u21 Z2720 21) 37),Z3769⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),(R u122 (R u121 Z2976 121) 122),(R Z3915 u72 72)⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,Z1363,Z2329,Z3385⟩,⟨⟨(R u76 Z541 76),Z4109,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3620⟩,⟨Z933,Z1866,Z2799,Z3813⟩,⟨(R u85 Z1106 85),(R (R Z2061 u72 72) u112 112),(R u57 Z3015 57),(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3977 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),Z2188,(R u64 Z3172 64)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4048,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1467 21),Z2389,Z3491⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,Z1756,Z2664,Z3696⟩,⟨Z983,(R u37 Z1906 37),Z2858,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1219 96),Z2224,(R u64 Z3266 64)⟩,⟨⟨Z429,Z4079,Z429,Z429⟩,(R u96 Z1527 96),(R u57 Z2490 57),Z3534⟩,⟨⟨(R Z749 u16 16),Z4145,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1799,Z2687,Z3746⟩,⟨(R Z1039 u92 92),(R u101 Z1940 101),(R u57 Z2921 57),(R Z3898 u72 72)⟩⟩,⟨⟨⟨Z113,Z4014,Z113,Z113⟩,(R Z1310 u58 58),(R u76 Z2264 76),Z3325⟩,⟨⟨(R u76 Z501 76),Z4097,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1583 96),Z2610,Z3578⟩,⟨⟨Z906,Z4161,Z906,Z906⟩,Z1839,Z2764,Z3776⟩,⟨Z1076,(R u101 Z2000 101),(R u122 (R u121 Z2980 121) 122),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4031,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1367,Z2340,Z3410⟩,⟨⟨(R u76 Z548 76),Z4113,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3639⟩,⟨Z943,Z1870,Z2813,Z3821⟩,⟨(R u85 Z1111 85),(R u57 Z2083 57),(R u64 Z3071 64),(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),Z2194,(R u122 Z3201 122)⟩,⟨⟨Z317,Z4053,Z317,Z317⟩,(R u85 Z1487 85),Z2399,Z3501⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z4133 u112 112),(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,Z1770,Z2674,Z3710⟩,⟨Z990,(R u37 Z1911 37),(R u64 Z2874 64),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1231 u72 72),Z2229,(R u64 Z3272 64)⟩,⟨⟨Z465,Z4083,Z465,Z465⟩,(R u96 Z1541 96),Z2548,Z3545⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4149,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1809,Z2691,Z3757⟩,⟨(R u21 Z1046 21),(R u37 Z1969 37),(R u57 Z2925 57),(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1314 u58 58),(R u37 Z2284 37),Z3337⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,Z1592,Z2619,Z3591⟩,⟨⟨Z923,Z4165,Z923,Z923⟩,Z1844,Z2777,Z3783⟩,⟨(R u21 Z1081 21),Z2028,(R u57 Z3001 57),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4036,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2346,Z3427⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4117,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1726,Z2652,Z3645⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),Z2830,Z3830⟩,⟨(R u21 Z1131 21),Z2124,(R u57 Z3106 57),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1188,Z2205,Z3231⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4057,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,Z1507,Z2420,Z3512⟩,⟨⟨(R Z694 u16 16),(R Z4137 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1775,Z2679,Z3716⟩,⟨Z1013,(R u101 Z1932 101),Z2895,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1248 57),Z2237,(R u64 Z3281 64)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,Z1566,(R Z2562 u58 58),Z3564⟩,⟨⟨Z883,Z4153,Z883,Z883⟩,Z1814,Z2697,Z3762⟩,⟨(R u85 Z1060 85),(R u37 Z1973 37),(R (R u57 Z2929 57) u58 58),(R (R Z3909 u72 72) u112 112)⟩⟩,⟨⟨⟨Z139,Z4023,Z139,Z139⟩,Z1346,(R u101 Z2304 101),Z3349⟩,⟨⟨Z531,(R Z4105 u112 112),Z531,Z531⟩,(R u96 (R u80 Z1640 80) 96),Z2639,Z3609⟩,⟨Z927,Z1854,Z2792,Z3789⟩,⟨(R u21 Z1086 21),Z2034,(R u57 Z3011 57),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z258,Z4040,Z258,Z258⟩,Z1403,Z2361,Z3454⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4121,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1732,Z2656,Z3654⟩,⟨Z967,(R u101 Z1892 101),Z2839,Z3854⟩,⟨(R u21 Z1141 21),(R Z2140 u58 58),(R u57 Z3118 57),(R Z3969 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3974 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1154,(R Z2165 u105 105),(R u64 Z3161 64)⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4045,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,(R u21 Z1456 21),Z2383,Z3465⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1751,Z2661,Z3665⟩,⟨Z972,(R u101 Z1901 101),Z2852,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3994,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1206 u32 32),(R (R Z2220 u105 105) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4062,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1520,(R u64 Z2438 64),Z3522⟩,⟨⟨(R Z745 u16 16),Z4142,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1788,Z2684,Z3725⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R Z2909 u128 128),Z3888⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1296,Z2257,Z3321⟩,⟨⟨(R u76 Z489 76),Z4094,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1575 u32 32),Z2586,Z3572⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,Z1822,(R u101 (R u85 Z2736 85) 101),Z3773⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R u122 (R u121 Z2977 121) 122),(R Z3916 u72 72)⟩⟩,⟨⟨⟨Z153,Z4028,Z153,Z153⟩,Z1364,Z2330,Z3399⟩,⟨⟨(R u76 Z542 76),Z4110,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3632⟩,⟨Z934,Z1867,Z2804,Z3816⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3052,(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),Z2191,(R u64 Z3174 64)⟩,⟨⟨Z305,Z4049,Z305,Z305⟩,Z1470,Z2392,Z3495⟩,⟨⟨(R Z640 u5 5),Z4130,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1761,Z2665,Z3706⟩,⟨Z985,(R u37 Z1907 37),Z2859,Z3870⟩⟩,⟨⟨⟨Z61,Z3998,Z61,Z61⟩,Z1221,Z2225,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1530 96),Z2511,Z3539⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,Z1800,Z2688,Z3749⟩,⟨(R Z1040 u92 92),(R u37 Z1959 37),(R u57 Z2922 57),(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4015,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1311 u58 58),(R u76 Z2265 76),Z3327⟩,⟨⟨(R Z510 u78 78),Z4098,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 Z1584 96),Z2615,Z3579⟩,⟨⟨Z920,Z4162,Z920,Z920⟩,Z1840,Z2766,Z3778⟩,⟨(R u21 Z1077 21),Z2011,(R u122 (R u121 Z2981 121) 122),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4032,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1388 u89 89) u92 92),Z2341,Z3412⟩,⟨⟨Z554,Z4114,Z554,Z554⟩,Z1712,Z2649,Z3641⟩,⟨Z944,(R u37 Z1873 37),Z2823,Z3823⟩,⟨Z1128,Z2086,(R Z3076 u58 58),(R Z3959 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),Z2195,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4054,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1496 u89 89) u125 125),Z2400,Z3506⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z4134 u112 112),(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,Z1771,Z2676,Z3712⟩,⟨Z992,(R u37 Z1912 37),Z2882,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1239 57),Z2231,(R u64 Z3275 64)⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,(R Z1551 u78 78),Z2551,Z3559⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4150,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1810,Z2692,Z3758⟩,⟨(R u21 Z1050 21),(R u37 Z1970 37),(R u57 Z2926 57),(R Z3905 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1331,(R u37 Z2287 37),Z3338⟩,⟨⟨Z528,Z4102,Z528,Z528⟩,Z1597,Z2626,Z3598⟩,⟨⟨Z924,Z4166,Z924,Z924⟩,Z1845,Z2778,Z3784⟩,⟨(R u21 Z1083 21),Z2029,(R u57 Z3002 57),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4037,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1393 u89 89) u123 123),Z2347,Z3441⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4118,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1727,Z2653,Z3651⟩,⟨Z956,(R u101 Z1889 101),Z2832,Z3833⟩,⟨(R u21 Z1132 21),Z2135,(R u57 Z3111 57),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3986,Z35,Z35⟩,Z1189,Z2214,Z3237⟩,⟨⟨Z372,Z4058,Z372,Z372⟩,Z1510,Z2425,Z3515⟩,⟨⟨(R Z695 u16 16),(R Z4138 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1782,Z2680,Z3718⟩,⟨Z1014,(R u101 Z1933 101),Z2901,Z3879⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,(R u57 Z1251 57),Z2240,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,Z1570,(R Z2563 u58 58),Z3566⟩,⟨⟨Z894,Z4154,Z894,Z894⟩,Z1817,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R u122 (R u121 Z2973 121) 122),(R Z3910 u72 72)⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,Z1349,(R u101 Z2311 101),Z3351⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,(R u96 (R u80 Z1646 80) 96),(R (R Z2641 u113 113) u123 123),Z3610⟩,⟨Z929,Z1855,Z2793,Z3791⟩,⟨Z1102,Z2043,(R u57 Z3012 57),(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z261,(R Z4041 u112 112),Z261,Z261⟩,Z1409,Z2372,Z3456⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4122,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1734,Z2657,Z3656⟩,⟨Z968,(R u101 Z1894 101),Z2840,Z3858⟩,⟨(R u21 Z1142 21),(R Z2141 u58 58),(R u57 Z3124 57),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3975 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),Z2170,Z3166⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4046,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,(R u21 Z1462 21),Z2387,Z3467⟩,⟨⟨Z619,Z4127,Z619,Z619⟩,Z1753,Z2662,Z3668⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),Z2855,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1213 96),(R (R Z2222 u105 105) u123 123),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1524 u32 32),(R u64 Z2443 64),Z3524⟩,⟨⟨(R Z747 u16 16),Z4143,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1796,Z2685,Z3733⟩,⟨(R Z1037 u92 92),(R u101 Z1938 101),(R Z2910 u128 128),Z3892⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1299,(R u76 Z2258 76),Z3322⟩,⟨⟨(R u76 Z499 76),Z4095,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1577 u32 32),(R Z2590 u113 113),Z3574⟩,⟨⟨Z901,Z4159,Z901,Z901⟩,Z1825,(R u101 (R u85 Z2742 85) 101),Z3774⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),(R u122 (R u121 Z2978 121) 122),(R Z3917 u72 72)⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,Z1365,Z2335,Z3401⟩,⟨⟨(R u76 Z546 76),Z4111,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123),Z3635⟩,⟨Z936,Z1868,Z2806,Z3817⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u64 Z3069 64),(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3979 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),Z2192,Z3178⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,(R u85 Z1475 85),Z2394,Z3498⟩,⟨⟨(R Z643 u5 5),Z4131,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1763,Z2666,Z3707⟩,⟨Z988,(R u37 Z1908 37),(R u64 Z2861 64),Z3871⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3999 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1223 96),Z2226,(R u64 Z3269 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4081,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u96 Z1537 96),Z2541,Z3540⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4147,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1801,Z2689,Z3752⟩,⟨(R Z1041 u92 92),(R u37 Z1960 37),(R u57 Z2923 57),(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1312 u58 58),(R u76 Z2269 76),Z3328⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u96 Z1586 96),Z2616,Z3585⟩,⟨⟨Z921,Z4163,Z921,Z921⟩,Z1842,Z2770,Z3780⟩,⟨(R u21 Z1078 21),Z2016,(R u122 (R u121 Z2982 121) 122),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4033,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2342,Z3415⟩,⟨⟨Z558,(R Z4115 u112 112),Z558,Z558⟩,Z1723,Z2650,Z3642⟩,⟨Z945,(R u37 Z1875 37),Z2824,Z3825⟩,⟨Z1129,Z2117,(R u122 Z3092 122),(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,Z2201,Z3211⟩,⟨⟨(R Z326 u5 5),Z4055,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1500,Z2401,Z3508⟩,⟨⟨Z677,(R Z4135 u112 112),Z677,Z677⟩,Z1773,Z2677,Z3713⟩,⟨Z1001,(R u37 Z1913 37),Z2888,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2234,(R u64 Z3276 64)⟩,⟨⟨Z469,(R Z4085 u112 112),Z469,Z469⟩,Z1553,Z2557,Z3560⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4151,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1811,Z2693,Z3759⟩,⟨(R u21 Z1057 21),(R u37 Z1971 37),(R u57 Z2927 57),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4021,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2290 37),Z3339⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,(R Z1605 u79 79),Z2627,Z3601⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,Z1849,Z2790,Z3786⟩,⟨(R u21 Z1084 21),Z2030,(R u57 Z3003 57),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z183,Z4038,Z183,Z183⟩,Z1396,Z2348,Z3445⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4119,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1728,Z2654,Z3652⟩,⟨Z957,(R u101 Z1890 101),Z2837,Z3835⟩,⟨(R u21 Z1133 21),(R Z2138 u58 58),(R u57 Z3112 57),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1194,(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨⟨(R Z377 u16 16),Z4059,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1517,(R (R Z2430 u79 79) u112 112),Z3517⟩,⟨⟨(R Z697 u16 16),(R Z4139 u112 112),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1784,Z2681,Z3721⟩,⟨Z1015,(R u101 Z1934 101),(R Z2906 u128 128),Z3880⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,Z1256,(R Z2245 u12 12),Z3317⟩,⟨⟨Z479,Z4089,Z479,Z479⟩,Z1571,(R Z2565 u58 58),Z3568⟩,⟨⟨Z896,Z4155,Z896,Z896⟩,Z1818,(R u37 (R u21 Z2716 21) 37),Z3764⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u122 (R u121 Z2974 121) 122),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z147,(R Z4025 u112 112),Z147,Z147⟩,Z1358,(R u101 Z2317 101),Z3372⟩,⟨⟨(R Z533 u12 12),Z4107,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z2642 u113 113) u123 123),Z3612⟩,⟨Z930,Z1857,Z2794,Z3792⟩,⟨(R u85 Z1103 85),Z2049,(R u57 Z3013 57),(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨Z262,Z4042,Z262,Z262⟩,(R (R Z1415 u12 12) u32 32),(R (R Z2377 u78 78) u112 112),Z3458⟩,⟨⟨(R u76 Z606 76),Z4123,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1735,Z2658,Z3658⟩,⟨Z969,(R u101 Z1895 101),Z2841,Z3859⟩,⟨(R u21 Z1143 21),(R Z2142 u58 58),Z3129,(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),Z2179,Z3168⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4047,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R u21 Z1464 21),Z2388,Z3488⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,Z1754,Z2663,Z3670⟩,⟨Z981,Z1905,Z2856,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3996,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1217 96),Z2223,(R u64 Z3265 64)⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1526 u32 32),(R Z2457 u16 16),Z3525⟩,⟨⟨(R Z748 u16 16),Z4144,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1798,Z2686,Z3742⟩,⟨Z1038,(R u101 Z1939 101),(R Z2911 u128 128),(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1305,(R u76 Z2259 76),Z3323⟩,⟨⟨(R u76 Z500 76),Z4096,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 Z1580 96),Z2594,Z3577⟩,⟨⟨Z903,Z4160,Z903,Z903⟩,Z1833,Z2753,Z3775⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R u122 (R u121 Z2979 121) 122),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨Z160,Z4030,Z160,Z160⟩,Z1366,Z2336,Z3408⟩,⟨⟨(R u76 Z547 76),Z4112,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3637⟩,⟨Z941,Z1869,Z2812,Z3820⟩,⟨(R u85 Z1110 85),(R u57 Z2074 57),(R u64 Z3070 64),(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1169 85),Z2193,(R Z3183 u58 58)⟩,⟨⟨Z309,Z4052,Z309,Z309⟩,(R u85 Z1481 85),Z2395,Z3500⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z4132,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,Z1765,Z2667,Z3708⟩,⟨Z989,(R u37 Z1910 37),Z2863,Z3872⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4000 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1226 96),Z2228,(R u64 Z3270 64)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,(R u96 Z1539 96),Z2547,Z3543⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4148,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1808,Z2690,Z3756⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R u57 Z2924 57),(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1313 u58 58),(R u37 Z2278 37),Z3331⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,(R u96 Z1588 96),Z2618,Z3589⟩,⟨⟨Z922,Z4164,Z922,Z922⟩,Z1843,Z2771,Z3782⟩,⟨(R u21 Z1080 21),Z2026,(R u57 Z3000 57),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z177,Z4034,Z177,Z177⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2345,Z3424⟩,⟨⟨(R Z564 u79 79),Z4116,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1724,Z2651,Z3644⟩,⟨Z946,(R u37 Z1879 37),Z2829,Z3829⟩,⟨(R u21 Z1130 21),Z2119,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2203,Z3227⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R Z4056 u112 112),(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,Z1506,Z2406,Z3509⟩,⟨⟨Z681,(R Z4136 u112 112),Z681,Z681⟩,Z1774,Z2678,Z3715⟩,⟨Z1011,(R u37 Z1915 37),Z2892,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1245 57),Z2235,(R u64 Z3278 64)⟩,⟨⟨Z476,(R Z4086 u112 112),Z476,Z476⟩,Z1565,Z2560,Z3563⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1813,Z2694,Z3760⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u57 Z2928 57),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,Z2299,Z3341⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,(R u96 (R u80 Z1635 80) 96),Z2630,Z3604⟩,⟨Z926,Z1853,Z2791,Z3787⟩,⟨(R u21 Z1085 21),Z2031,(R u57 Z3010 57),(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4039,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1398,Z2353,Z3446⟩,⟨⟨(R u76 Z600 76),Z4120,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1729,Z2655,Z3653⟩,⟨Z962,(R u101 Z1891 101),Z2838,Z3841⟩,⟨(R u21 Z1140 21),Z2139,(R u57 Z3117 57),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,(R Z2218 u105 105),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,Z1518,(R (R Z2432 u79 79) u112 112),Z3519⟩,⟨⟨Z736,(R Z4140 u112 112),Z736,Z736⟩,Z1785,Z2682,Z3722⟩,⟨Z1019,(R u101 Z1935 101),(R Z2907 u128 128),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4009,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1288,Z2251,Z3318⟩,⟨⟨(R Z480 u12 12),Z4090,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1572,(R Z2566 u58 58),Z3569⟩,⟨⟨Z897,Z4156,Z897,Z897⟩,Z1819,(R u37 (R u21 Z2719 21) 37),Z3765⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u122 (R u121 Z2975 121) 122),(R Z3914 u72 72)⟩⟩,⟨⟨⟨Z148,Z4026,Z148,Z148⟩,Z1362,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨⟨(R Z534 u12 12),Z4108,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),Z3613⟩,⟨Z932,Z1865,Z2795,Z3810⟩,⟨(R u85 Z1104 85),(R (R Z2059 u72 72) u112 112),(R u57 Z3014 57),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1447,(R (R Z2379 u78 78) u112 112),Z3460⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4124 u112 112),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1749,Z2659,Z3661⟩,⟨Z970,(R u101 Z1896 101),Z2849,Z3861⟩,⟨(R u21 Z1144 21),(R Z2143 u58 58),Z3158,(R (R Z3972 u79 79) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
