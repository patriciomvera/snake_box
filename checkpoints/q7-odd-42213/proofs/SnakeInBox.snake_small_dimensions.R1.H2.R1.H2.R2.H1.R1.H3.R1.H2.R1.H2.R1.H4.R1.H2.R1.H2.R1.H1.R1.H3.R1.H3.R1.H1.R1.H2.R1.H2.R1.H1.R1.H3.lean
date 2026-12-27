import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548129792016) (lf 57349) (lf 57349)) (lf 483373) (lf 9003002018649834406084) (lf 16980549861)) (node (node (lf 95118293082253) (lf 17046683683) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 139103322218709) (lf 3187075)) (node (node (lf 14429708439) (lf 126458065109076) (lf 14429708439) (lf 14429708439)) (lf 17114325167) (lf 9003074085041038983332) (lf 3211569)) (node (lf 1297054836638056464) (lf 7969930299079227113608) (lf 13503521126143666995246) (lf 3375457))) (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 135804653068487) (lf 17114833147)) (node (node (lf 1187857) (lf 442420) (lf 1187857) (lf 1187857)) (lf 1396149973036711958) (lf 69825364418591) (lf 3211535)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 1613893) (lf 62129454243941) (lf 3244349)) (node (lf 15100813469) (lf 1712327) (lf 7584194609) (lf 3457383))) (node (node (node (lf 1543577607) (lf 131951999451166) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 66526426865737) (lf 1139548161054703804)) (node (node (lf 10403111059) (lf 14362001462) (lf 10403111059) (lf 10403111059)) (lf 16845856923) (lf 6510338129) (lf 3490077)) (node (node (lf 51131384602653) (lf 16107044971) (lf 51131384602653) (lf 51131384602653)) (lf 125357748953220) (lf 66528037642281) (lf 3227975)) (node (lf 29139809902597) (lf 12396644407632368042000) (lf 958515) (lf 3539315))) (node (node (node (lf 22541129293829) (lf 14362001443) (lf 22541129293829) (lf 22541129293829)) (lf 26941189333009) (lf 8255168603) (lf 1148555359906676926)) (node (node (lf 10537312389) (lf 983107) (lf 10537312389) (lf 10537312389)) (lf 16980091053) (lf 1876069) (lf 3227943)) (node (lf 52231030431759) (lf 15503909063) (lf 62129722662957) (lf 3473749)) (node (lf 56628540153895) (lf 5839151123) (lf 2023603) (lf 3383707)))) (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 876603) (lf 9003002017000365523092) (lf 17114783959)) (node (node (lf 17043571204103) (lf 548904) (lf 17043571204103) (lf 17043571204103)) (lf 33538661834773) (lf 138553499295956) (lf 3260675)) (node (node (lf 10805764245) (lf 138552693194836) (lf 10805764245) (lf 10805764245)) (lf 1564861) (lf 56631493189671) (lf 3391797)) (node (lf 10805829789) (lf 8560262142083443753096) (lf 16175194343) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 10603487262) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 90673421238059478307602444) (lf 9076770979996205891734) (lf 8389615709)) (node (node (lf 82209907429036952849072140) (lf 14362001460) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228358203) (lf 123710025162911) (lf 3490067)) (node (node (lf 10404369013426366930962) (lf 139653010145376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 46734143692805) (lf 66528037642343) (lf 3244351)) (node (lf 1335331) (lf 1827015) (lf 132507192074417) (lf 3244397))) (node (node (node (lf 4764917767) (lf 327715) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 14564384981) (lf 1139544861982818492)) (node (node (lf 29139004465171) (lf 876598) (lf 29139004465171) (lf 29139004465171)) (lf 68723570860085) (lf 123710025212113) (lf 3178785)) (node (node (lf 121506572230805) (lf 16107110512) (lf 121506572230805) (lf 121506572230805)) (lf 47833655336967) (lf 128108608659657) (lf 3457353)) (node (lf 55528894275589) (lf 16174948553) (lf 811091) (lf 3449251))) (node (node (node (lf 9731907719) (lf 15301640227) (lf 9731907719) (lf 9731907719)) (lf 62125695639569) (lf 53332555817045) (lf 8523849841)) (node (node (lf 30238650327059) (lf 117661166649416) (lf 30238650327059) (lf 30238650327059)) (lf 1564735) (lf 107598678076773038304280644) (lf 3408169)) (node (lf 86441664369572614550765582) (lf 1646665) (lf 110016824868412175078228012) (lf 3408215)) (node (lf 88859811084653856798556166) (lf 14430134419) (lf 1859763) (lf 3211649)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 52232775721031) (lf 2056315)) (node (node (lf 1215997190170861574) (lf 15033172008) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 11363716799950764785700) (lf 1826911) (lf 3391749)) (node (node (lf 1777815) (lf 126458199326806) (lf 1777815) (lf 1777815)) (lf 12819243169) (lf 13208364209916567142438) (lf 3522869)) (node (lf 1319071) (lf 876635) (lf 16175194287) (lf 3342691))) (node (node (node (lf 13221568645) (lf 10603642910) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 53332287348821) (lf 8389500989)) (node (node (lf 7674638256168252850312) (lf 876596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228341787) (lf 17114587351) (lf 3277077)) (node (node (lf 86871888846994) (lf 15301804132) (lf 86871888846994) (lf 86871888846994)) (lf 97926090784102505085681668) (lf 66527500754985) (lf 3547567)) (node (lf 811043) (lf 1826959) (lf 1085498367919587536) (lf 3244399))) (node (node (node (lf 13355786375) (lf 442403) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 123709622493385) (lf 8523735103)) (node (node (lf 46731190509573) (lf 17046683702) (lf 46731190509573) (lf 46731190509573)) (lf 68723570810909) (lf 1013431976714764448) (lf 3178789)) (node (node (lf 8117414157133615890572) (lf 17046683768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12027736542807803314182) (lf 131957033582792) (lf 3244363)) (node (lf 94569074278532) (lf 132506252353737) (lf 2023669) (lf 3187075))) (node (node (node (lf 13490069641) (lf 876579) (lf 13490069641) (lf 13490069641)) (lf 11879686289) (lf 53332555767885) (lf 8523751521)) (node (node (lf 47830836371463) (lf 13422649416) (lf 47830836371463) (lf 47830836371463)) (lf 69823216672815) (lf 107598678076773038304034852) (lf 3162411)) (node (lf 8191210140627843104910) (lf 44535120453641) (lf 139104127590573) (lf 3359067)) (node (lf 22542605918217) (lf 102762974726248130400632900) (lf 8121131093) (lf 9664102416)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 12617996333166656897046) (lf 8523833435)) (node (node (lf 96217938911367) (lf 16107044904) (lf 96217938911367) (lf 96217938911367)) (lf 11363716799950764670996) (lf 53332690001951) (lf 3547567)) (node (node (lf 1777825) (lf 138552827412566) (lf 1777825) (lf 1777825)) (lf 565315) (lf 9076843046387410583718) (lf 3506487)) (node (lf 10805813393) (lf 6241755205) (lf 1974385) (lf 3506533))) (node (node (node (lf 13221666949) (lf 117658348077086) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 66526963769431) (lf 139105067049149)) (node (node (lf 1812127763) (lf 17046683700) (lf 1812127763) (lf 1812127763)) (lf 12819341499) (lf 1144037465621446814) (lf 3244315)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 117111478853765) (lf 66527500738633) (lf 3293509)) (node (lf 1859747) (lf 53331750395977) (lf 1085498367650955440) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 13422362659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226767) (lf 1008925627905638600) (lf 14093884496544365527102)) (node (node (lf 10182981046450943836164) (lf 15033172035) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12685107357) (lf 1859683) (lf 3309861)) (node (lf 34636696870935) (lf 13490512007) (lf 876643) (lf 3211601)) (node (lf 30239724216359) (lf 5839167571) (lf 2007219) (lf 3342715))) (node (node (node (lf 24740957921293) (lf 983075) (lf 24740957921293) (lf 24740957921293)) (lf 3691421747) (lf 68725718556749) (lf 8121098337)) (node (node (lf 10256777031044682629126) (lf 139651399532616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11732696719070832476190) (lf 9003074085041039229092) (lf 3309867)) (node (lf 18144022470673) (lf 99135754527527676485877768) (lf 1957999) (lf 3211615)) (node (lf 10920940888539839889416) (lf 102762974726246480931749908) (lf 8389566517) (lf 123154966773776))))) (node (node (node (node (node (lf 155653) (lf 139647641436176) (lf 155653) (lf 155653)) (lf 385059) (lf 8117540287063797563540) (lf 16980549845)) (node (node (lf 95118293049477) (lf 17046986878) (lf 95118293049477) (lf 95118293049477)) (lf 92484965266054652776169490) (lf 123709890928797) (lf 3195139)) (node (node (lf 14429642887) (lf 14227955796) (lf 14429642887) (lf 14429642887)) (lf 17114325151) (lf 1892455) (lf 3277107)) (node (lf 1297089471455674396) (lf 8560226109437932765320) (lf 13503584177088541573166) (lf 3408225))) (node (node (node (lf 2483200005) (lf 10469965852) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 9076798002144061571270) (lf 16980598971)) (node (node (lf 44531361898505) (lf 548916) (lf 44531361898505) (lf 44531361898505)) (lf 1396146124410372118) (lf 12913288357932669026334) (lf 3244303)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 46734412161093) (lf 66527500755045) (lf 3277117)) (node (lf 1319057) (lf 1827025) (lf 111225344864161882050265136) (lf 3539303))) (node (node (node (lf 4764803079) (lf 10604183582) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 66526963769417) (lf 1139548161054572732)) (node (node (lf 12013756563) (lf 15033172022) (lf 12013756563) (lf 12013756563)) (lf 9224227824150620029082) (lf 6510288929) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 983147) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125358554259588) (lf 62129453998121) (lf 3342663)) (node (lf 55528894308389) (lf 12396716465226405969936) (lf 1007715) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 14362632278) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 6376087579) (lf 1148553160883421374)) (node (node (lf 14295474325) (lf 16912449603) (lf 14295474325) (lf 14295474325)) (lf 16980091037) (lf 59930162520133) (lf 3309863)) (node (lf 86440483642843358226989070) (lf 14430036103) (lf 68726792429645) (lf 3490133)) (node (lf 56627600613383) (lf 6107586579) (lf 2056419) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 10469310492) (lf 286739) (lf 286739)) (lf 10994736881380318609442) (lf 9003002018649834291348) (lf 16577781975)) (node (node (lf 25840603766799) (lf 13422362664) (lf 25840603766799) (lf 25840603766799)) (lf 29140480991253) (lf 123160135106716) (lf 3293443)) (node (node (lf 1237141) (lf 139652204838996) (lf 1237141) (lf 1237141)) (lf 12819341473) (lf 13208364209916567371846) (lf 3424565)) (node (lf 10805829789) (lf 745549) (lf 132507192058031) (lf 3539297))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 9076798002144061472918) (lf 8389615677)) (node (node (lf 114910844559501) (lf 15033172020) (lf 114910844559501) (lf 114910844559501)) (lf 4094124083) (lf 17114603743) (lf 3522835)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 55530236715013) (lf 62129454243913) (lf 3277119)) (node (lf 303139) (lf 1958087) (lf 132507191877809) (lf 3342701))) (node (node (node (lf 4765048839) (lf 1335336) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 123709622509769) (lf 2089087)) (node (node (lf 46731190509587) (lf 16107044918) (lf 46731190509587) (lf 46731190509587)) (lf 68723570860061) (lf 123709890961617) (lf 3211553)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 56629748359175) (lf 132506789404873) (lf 3490121)) (node (lf 88255274378863047984037892) (lf 16175079633) (lf 811059) (lf 3473785))) (node (node (node (lf 13490004103) (lf 15302156388) (lf 13490004103) (lf 13490004103)) (lf 11216124826914795126800) (lf 53332555816989) (lf 8523849825)) (node (node (lf 47830836371475) (lf 123158724870216) (lf 47830836371475) (lf 47830836371475)) (lf 34638576148511) (lf 107598678076773038304280612) (lf 3424553)) (node (lf 7010483411371519295630) (lf 44535120453701) (lf 139104396091621) (lf 3473751)) (node (lf 88859811120685952352403462) (lf 1744981) (lf 9224480056518695862450) (lf 3342721)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 48934106488855) (lf 8523849851)) (node (node (lf 87420906365063) (lf 15301640232) (lf 87420906365063) (lf 87420906365063)) (lf 11363716799950764785684) (lf 53332690034775) (lf 3416479)) (node (node (lf 14563942549) (lf 14362173526) (lf 14563942549) (lf 14563942549)) (lf 1548465) (lf 9076870068535266394310) (lf 3359031)) (node (lf 15100813471) (lf 1486246157188956226) (lf 17114718439) (lf 3375461))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 48934106603593) (lf 8389369917)) (node (node (lf 7674638256168252833928) (lf 16107044916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254906427) (lf 14967038111) (lf 3211543)) (node (node (lf 102265185861787) (lf 138553766936676) (lf 102265185861787) (lf 102265185861787)) (lf 97926681079912863791333380) (lf 57731273269289) (lf 3178821)) (node (lf 1351843) (lf 1958031) (lf 1085498367919587504) (lf 3285391))) (node (node (node (lf 13355835527) (lf 1335350) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 15101272277) (lf 8523604031)) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (lf 68723570745373) (lf 1013431976714698912) (lf 3195173)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 12027736550504384708614) (lf 131957033566408) (lf 3260747)) (node (lf 125355869642914) (lf 123709085524113) (lf 2056437) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 1335403) (lf 900799099506311300) (lf 900799099506311300)) (lf 16174686381) (lf 68725987057749) (lf 8389599345)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 69823216672799) (lf 130307766132933) (lf 3195179)) (node (lf 8191210140627843072142) (lf 99135754527527676485877828) (lf 131957302001836) (lf 3391835)) (node (lf 26940786663433) (lf 102762089264516544363790356) (lf 8121131061) (lf 9664118800)))) (node (node (node (node (lf 89070240841860) (lf 125354795368476) (lf 89070240841860) (lf 89070240841860)) (lf 4094042157) (lf 12617969311018801217558) (lf 8523833403)) (node (node (lf 10671480967) (lf 983080) (lf 10671480967) (lf 10671480967)) (lf 30239992635415) (lf 69825498701855) (lf 3383707)) (node (node (lf 1777801) (lf 139652339056726) (lf 1777801) (lf 1777801)) (lf 581699) (lf 9076870068535266164902) (lf 3522871)) (node (lf 1319069) (lf 7315497029) (lf 7584211053) (lf 3539301))) (node (node (node (lf 13221798021) (lf 123155906297886) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 66526426882121) (lf 139104664527069)) (node (node (lf 3422740499) (lf 548918) (lf 3422740499) (lf 3422740499)) (lf 12685107355) (lf 1843297) (lf 3277083)) (node (node (lf 33537051025429) (lf 15436021862) (lf 33537051025429) (lf 33537051025429)) (lf 125907571875973) (lf 66527500738601) (lf 3342661)) (node (lf 1351717) (lf 62128917192777) (lf 1085497268139327664) (lf 3359091))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 6376104027) (lf 1148555360443678942)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 16980091067) (lf 6913040483) (lf 3326245)) (node (lf 52231030431771) (lf 127008023060679) (lf 1007723) (lf 3342673)) (node (lf 25841275035655) (lf 6107603027) (lf 2056439) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 1335416) (lf 42333143965709) (lf 42333143965709)) (lf 3959857203) (lf 51132995575837) (lf 1729451534465302640)) (node (node (lf 10671546515) (lf 117661971955796) (lf 10671546515) (lf 10671546515)) (lf 12819325087) (lf 8707908163813707907236) (lf 3326251)) (node (lf 53328528793629) (lf 99135754527527676485861384) (lf 69826572574823) (lf 3277151)) (node (lf 10920940892388331929608) (lf 102762974726248130400518164) (lf 7852564565) (lf 125353990062096))))) (node (node (node (node (node (lf 286725) (lf 86871887822876) (lf 286725) (lf 286725)) (lf 483375) (lf 9003002018649834406036) (lf 16443547861)) (node (node (lf 94567664820356) (lf 426024) (lf 94567664820356) (lf 94567664820356)) (lf 102266595197074) (lf 139103322218653) (lf 3227907)) (node (node (lf 118208171532423) (lf 131955623329876) (lf 118208171532423) (lf 118208171532423)) (lf 140200551866527) (lf 57731273252903) (lf 3309875)) (node (lf 1297089471455674384) (lf 8560262138234951729288) (lf 13503584176538450182190) (lf 3440993))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 4094009357) (lf 8191327264458147414166) (lf 17114816699)) (node (node (lf 26940249612297) (lf 13422362676) (lf 26940249612297) (lf 26940249612297)) (lf 1396149973036613654) (lf 15101321431) (lf 3522833)) (node (node (lf 50029859676187) (lf 15033368672) (lf 50029859676187) (lf 50029859676187)) (lf 55530505183301) (lf 57731273498697) (lf 3326269)) (node (lf 15100813457) (lf 1958097) (lf 132507192107217) (lf 3178861))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (lf 3154436111) (lf 123709622509781) (lf 1139548160517701820)) (node (node (lf 14161240211) (lf 15301640246) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 106389051217826615441096736) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 16912449643) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1630279) (lf 66527500509225) (lf 3375433)) (node (lf 55528088969221) (lf 12396716473473078755344) (lf 1007699) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 15033172003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941055115281) (lf 104576584825608357357961242) (lf 9408965512754617893054)) (node (node (lf 14295408773) (lf 17046683715) (lf 14295408773) (lf 14295408773)) (lf 139100905906333) (lf 55531981545509) (lf 3326247)) (node (lf 86441664369572614550798358) (lf 15503777927) (lf 68726792429613) (lf 3539285)) (node (lf 56628540203047) (lf 14430150867) (lf 2056403) (lf 3539327)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469408796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 1761367) (lf 8121032793)) (node (node (lf 25840603750407) (lf 14227767336) (lf 25840603750407) (lf 25840603750407)) (lf 33538661720085) (lf 138553499295900) (lf 3326211)) (node (node (lf 1319063) (lf 123159664394326) (lf 1319063) (lf 1319063)) (lf 1564849) (lf 13208364209916567371814) (lf 3473717)) (node (lf 123705863954589) (lf 876621) (lf 17114734831) (lf 3228003))) (node (node (node (lf 10000343173) (lf 10603528222) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 9076798001593970114710) (lf 68727731888189)) (node (node (lf 6493974569610265067656) (lf 15301640244) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094124059) (lf 15101321375) (lf 3178773)) (node (node (lf 102815008792731) (lf 15301697636) (lf 102815008792731) (lf 102815008792731)) (lf 55531042086981) (lf 62129454243881) (lf 3326271)) (node (lf 319523) (lf 1630351) (lf 132507057856721) (lf 3162479))) (node (node (node (lf 10134560903) (lf 426019) (lf 10134560903) (lf 10134560903)) (lf 7449468943) (lf 15101272279) (lf 8523833439)) (node (node (lf 46732801122323) (lf 983094) (lf 46732801122323) (lf 46732801122323)) (lf 33538661785629) (lf 1013431976714764496) (lf 3244321)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630687883271) (lf 132506789388489) (lf 3162443)) (node (lf 88255274414894044026257412) (lf 15101206673) (lf 679987) (lf 3506553))) (node (node (node (lf 9731907717) (lf 15435874339) (lf 9731907717) (lf 9731907717)) (lf 11879702673) (lf 68725718605909) (lf 8523817073)) (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705591) (lf 107598678058756990325784612) (lf 3457321)) (node (lf 8191075032088930599054) (lf 48933166964805) (lf 132507057823917) (lf 3490135)) (node (lf 95668720124038) (lf 51132995624981) (lf 8389599349) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 102266259734690) (lf 52232641372183) (lf 8389615707)) (node (node (lf 96217938927759) (lf 15435874344) (lf 96217938927759) (lf 96217938927759)) (lf 11363716796102272647188) (lf 53332690034719) (lf 3482023)) (node (node (lf 1220745) (lf 131955757547606) (lf 1220745) (lf 1220745)) (lf 1548449) (lf 9076870068535266394278) (lf 3408183)) (node (lf 10805829777) (lf 5436448837) (lf 140203773452463) (lf 3391845))) (node (node (node (lf 13221601413) (lf 109961766567966) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 66526426882133) (lf 68726792364093)) (node (node (lf 1543675923) (lf 983092) (lf 1543675923) (lf 1543675923)) (lf 3959840795) (lf 140202699579551) (lf 3277079)) (node (node (lf 102265051635858) (lf 139653278580836) (lf 102265051635858) (lf 102265051635858)) (lf 97926681115943859833552900) (lf 66528037642341) (lf 3227973)) (node (lf 1368227) (lf 1071978771065127054) (lf 8892402629997261095088) (lf 3342703))) (node (node (node (lf 11208417415) (lf 548899) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 14564368585) (lf 69827243532351)) (node (node (lf 46732801122309) (lf 14227767363) (lf 46732801122309) (lf 46732801122309)) (lf 11658900734477227884572) (lf 1013431976446263456) (lf 3227941)) (node (lf 52229017165847) (lf 14430052551) (lf 893035) (lf 3293515)) (node (lf 125355399856260) (lf 132506252353681) (lf 2007267) (lf 3277179))) (node (node (node (lf 1155085) (lf 16107044899) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 53332555767837) (lf 8389599329)) (node (node (lf 47832446984199) (lf 13422755912) (lf 47832446984199) (lf 47832446984199)) (lf 69823216607263) (lf 130307766132901) (lf 3244331)) (node (lf 8191210140077751713934) (lf 99135754491495030974873608) (lf 138554573168812) (lf 3277149)) (node (lf 26940786647049) (lf 102762974726248130400632852) (lf 8389566565) (lf 9664225296)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 12617996333166656798742) (lf 8255135803)) (node (node (lf 11745222791) (lf 16912449576) (lf 11745222791) (lf 11745222791)) (lf 34638307581975) (lf 69825364451415) (lf 3178761)) (node (node (lf 972865490509791368) (lf 125359358771296) (lf 972865490509791368) (lf 972865490509791368)) (lf 680003) (lf 9076870067985174806694) (lf 3359035)) (node (lf 15100813469) (lf 5167947789) (lf 62129856946225) (lf 3359079))) (node (node (node (lf 7231862348606289805445) (lf 125354929586206) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 53332287332425) (lf 139104127525053)) (node (node (lf 82814444134824463330082835) (lf 13422362678) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819325083) (lf 6510338141) (lf 3326235)) (node (node (lf 51131384569883) (lf 138553901154406) (lf 51131384569883) (lf 51131384569883)) (lf 125908377182341) (lf 57731139051561) (lf 3162439)) (node (lf 29140078370853) (lf 53331750363153) (lf 958563) (lf 3391859))) (node (node (node (lf 22541129293831) (lf 14227767331) (lf 22541129293831) (lf 22541129293831)) (lf 8781505959783715618958) (lf 8255152219) (lf 1148555360443678910)) (node (node (lf 14295408787) (lf 15435874371) (lf 14295408787) (lf 14295408787)) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3162407)) (node (lf 52228882882575) (lf 118210990497927) (lf 1941613) (lf 3375445)) (node (lf 56628003282983) (lf 5704933395) (lf 2023651) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 16912449571) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 68725718556701) (lf 1729451534465237088)) (node (node (lf 14429642899) (lf 123159530176596) (lf 14429642899) (lf 14429642899)) (lf 17114325179) (lf 9003056068993060733092) (lf 3522861)) (node (lf 53328528793617) (lf 114912455614661) (lf 62129856897071) (lf 3318163)) (node (lf 10920940892388331913224) (lf 121510599237829) (lf 7852564533) (lf 126453501706256))))) (node (node (node (node (node (lf 548869) (lf 10469269532) (lf 548869) (lf 548869)) (lf 483363) (lf 9002984002601856041108) (lf 17114783975)) (node (node (lf 94568470126724) (lf 442408) (lf 94568470126724) (lf 94568470126724)) (lf 33538661834789) (lf 139103053717661) (lf 3252619)) (node (node (lf 963857191810515078) (lf 14228062292) (lf 963857191810515078) (lf 963857191810515078)) (lf 140200551768223) (lf 61029808365639) (lf 3375413)) (node (lf 1297089471455658000) (lf 8560262142083443769480) (lf 140203907735783) (lf 3490145))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 9076798002144061571222) (lf 2072701)) (node (node (lf 82209907429028706310520840) (lf 14227767348) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11437260579116744491030) (lf 140202833862871) (lf 3358995)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55531042054213) (lf 57731273498665) (lf 3211583)) (node (lf 1843361) (lf 1712271) (lf 132507192107185) (lf 3195245))) (node (node (node (lf 2617434119) (lf 139648580960286) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 119311441764553) (lf 9335178535360133824700)) (node (node (lf 1220629) (lf 15435874358) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 123710025212121) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 17046683755) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 56630687899719) (lf 132506789404901) (lf 3408201)) (node (lf 55528894341157) (lf 15101206729) (lf 1007667) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 15033720928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62125695672361) (lf 1810525) (lf 8523849849)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 1135011022429847708) (lf 59930162274341) (lf 3375401)) (node (lf 86441664369572614550798350) (lf 127008023044231) (lf 110016824881924623630434348) (lf 3359063)) (node (lf 56628540137479) (lf 14295916691) (lf 1859795) (lf 3178881)))) (node (node (node (node (lf 1106053) (lf 10469425180) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 48934106587159) (lf 1693419988130267224)) (node (node (lf 1215997189231337478) (lf 14362001448) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 11363464594523139899412) (lf 138553297895580) (lf 3350935)) (node (node (lf 1237129) (lf 125358687682646) (lf 1237129) (lf 1237129)) (lf 1564833) (lf 13208337187768711561254) (lf 3506485)) (node (lf 10805829777) (lf 745539) (lf 140203907735727) (lf 3309923))) (node (node (node (lf 11074084997) (lf 10603626526) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 1777753) (lf 8389501021)) (node (node (lf 7674638256168252850316) (lf 15435874356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254890043) (lf 140202833862815) (lf 3227925)) (node (node (lf 102815008776339) (lf 131956697071716) (lf 102815008776339) (lf 102815008776339)) (lf 55531042021381) (lf 66527500755017) (lf 3350935)) (node (lf 417827) (lf 1958111) (lf 132507057856689) (lf 3211631))) (node (node (node (lf 11208302727) (lf 1335348) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 14564384969) (lf 8523833407)) (node (node (lf 29139004465157) (lf 16912449590) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810925) (lf 8302034753247350751392) (lf 3326241)) (node (node (lf 8117414157133615939732) (lf 16912449656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12027664485213765386246) (lf 128108541542600) (lf 3195211)) (node (lf 125905692565637) (lf 16174948497) (lf 13651140117477859147826) (lf 3539321))) (node (node (node (lf 13490004101) (lf 15436374118) (lf 13490004101) (lf 13490004101)) (lf 16174686383) (lf 51133398294557) (lf 8523817057)) (node (node (lf 30238650327047) (lf 126457259802696) (lf 30238650327047) (lf 30238650327047)) (lf 34638307647519) (lf 107598678076771388835266596) (lf 3522857)) (node (lf 8191210140627843104918) (lf 40136939708425) (lf 139104396091565) (lf 3539287)) (node (lf 26940786663461) (lf 51132995510293) (lf 8121131109) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 12617996333166656897094) (lf 8389615675)) (node (node (lf 10671497359) (lf 876584) (lf 10671497359) (lf 10671497359)) (lf 93091568025196665124454420) (lf 69825498701911) (lf 3514795)) (node (node (lf 1777813) (lf 14362280022) (lf 1777813) (lf 1777813)) (lf 104466222547104) (lf 8781695141208057757862) (lf 3473719)) (node (lf 15100813471) (lf 6241787981) (lf 17114718383) (lf 3457381))) (node (node (node (lf 11074183301) (lf 116558836432926) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 53332287348809) (lf 114852565098911132447113276)) (node (node (lf 3422724115) (lf 16912449588) (lf 3422724115) (lf 3422724115)) (lf 94905178124558541550665754) (lf 17114587295) (lf 3162395)) (node (node (lf 102265185853586) (lf 15435915366) (lf 102265185853586) (lf 102265185853586)) (lf 125908377215173) (lf 62129454227497) (lf 3260741)) (node (lf 1466531) (lf 1712209) (lf 1085498367919390896) (lf 3457393))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 15101272265) (lf 69826438225983)) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11658900734476825231388) (lf 1013430876934635680) (lf 3260709)) (node (lf 52231030448159) (lf 15503794375) (lf 909419) (lf 3342667)) (node (lf 1368103) (lf 1728595) (lf 2007251) (lf 3309947))) (node (node (node (lf 15944059559941) (lf 16107462768) (lf 15944059559941) (lf 15944059559941)) (lf 1080961229026328720) (lf 68725987057693) (lf 8389533793)) (node (node (lf 10256632915856606773254) (lf 138551887888456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11732696719070832541742) (lf 9003074085041039229124) (lf 3260715)) (node (lf 1318945) (lf 99135754527523827993837576) (lf 138554371768492) (lf 3342685)) (node (lf 10920940892388331929636) (lf 102762974708232082422267924) (lf 8389566549) (lf 116557896908816)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 12617996332616565440534) (lf 114248139091603012690067514)) (node (node (lf 11745353871) (lf 17046683688) (lf 11745353871) (lf 11745353871)) (lf 1396149973036711974) (lf 52232909938719) (lf 3211529)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 811075) (lf 1908841) (lf 3178813)) (node (lf 10805813393) (lf 7315628109) (lf 7584210993) (lf 3408231))) (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 66526963769429) (lf 1139548161054703836)) (node (node (lf 10403094675) (lf 14227767350) (lf 10403094675) (lf 10403094675)) (lf 12550824091) (lf 6510338137) (lf 3440925)) (node (node (lf 33537319477269) (lf 139653412798566) (lf 33537319477269) (lf 33537319477269)) (lf 116561655931012) (lf 66528037642313) (lf 3211591)) (node (lf 55528357437477) (lf 62127843385361) (lf 958547) (lf 3473779))) (node (node (node (lf 40134925950983) (lf 14228414548) (lf 40134925950983) (lf 40134925950983)) (lf 1450033) (lf 6376087635) (lf 1148555360443547838)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 12684992669) (lf 15504023779) (lf 3211559)) (node (lf 52231030431767) (lf 127007083520135) (lf 68727060930661) (lf 3391829)) (node (lf 30239321546759) (lf 6107619411) (lf 2023635) (lf 3359103))) (node (node (node (lf 95117487743109) (lf 16912769148) (lf 95117487743109) (lf 95117487743109)) (lf 3959873587) (lf 105181121531399715726917660) (lf 3162371)) (node (node (lf 10671546503) (lf 125358553464916) (lf 10671546503) (lf 10671546503)) (lf 12819226783) (lf 9003074083391570215076) (lf 3178801)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 69826438291503) (lf 3342687)) (node (lf 385069) (lf 121510330671253) (lf 7852433461) (lf 9664659472))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a30fc55b0c3d 0x23f24aac347086e 0x24324abc8fb0872 0x255e4ab843f086a) (w 0x10623c2c7c90f09 0x8c40a5495987b2 0xc0410a495b845e 0x1f743ca42fd85fa)) (q (w 0x19242e9864492bb 0x182425884228c8b 0x257e3f087668c93 0x172c15149618e8a) (w 0x1a5c3d087190a1e 0x10743b5876d0d2a 0x1a561a3853303c2 0x1f6a4b1c7e10e25))) (q (q (w 0x175428047db8fba 0x76414f44fb89f6 0x1bd40e5820b05e2 0x1a1434086870da2) (w 0x196a280c00d0cfe 0x4da4b2c5df0bca 0x259e0a681510576 0x100a4b4c5cd0831)) (q (w 0x1012201c40b0bae 0x102e301863f0bca 0x3cc4b5c2790541 0x180c310863e92db) (w 0xf6421983f492df 0x25ce304842692e3 0x1f843ef49758202 0x3ec07f801a8fbf)))) (q (q (q (w 0x25e6079841a92ef 0x109621285df0855 0x25ee252842b86aa 0x22b24bec339080d) (w 0x25fe45988b70ad6 0x2414484856b11fd 0x260e2ed863e9303 0xbee17d82ff0429)) (q (w 0x241a4c2c4db0a15 0x23d24c3c8f508aa 0x229a4c4c92508ae 0x190a4c5c8a508aa) (w 0x1f843ae498d8c42 0x1f2435f47678ece 0x64441d46bf8e16 0xc0c0b5470b834e))) (q (q (w 0x223422988908f93 0x105c3b383f6931f 0x26461ec85f1086a 0x1eee34d87bb0b9d) (w 0x264e0cb84af09a1 0x2656475845511f9 0x265422b845311cd 0x23ac227890c932b)) (q (w 0x113422b88e8932f 0xc0c32f4997932e 0x266e4b187069333 0x1724276499d853e) (w 0x26863ee875e933f 0x15ac27b47838f06 0x1e1e3c487869347 0x109a4d2c35b0851))))) (q (q (q (q (w 0x6443e449a78952 0x1e0e3c184c48f93 0x26a647c84571251 0x26ae41a84571075) (w 0x22fa4d6c6210c81 0x24724d7c8bd08aa 0x17c41fc49b18a46 0x3de35980f69367)) (q (w 0x1ace42f82fd1215 0xa7a4dac18902d9 0xf4426b49b78e26 0x204c22b88189373) (w 0x26f613c82949377 0xa3e14c85c1051d 0x1b0214cc56b0c89 0x180c48346978d2e))) (q (q (w 0x26fe30188a68d83 0xe4c37c877d0ea9 0xd7400d49c18416 0xfcc2df83fa9387) (w 0x82c34786fa87e7 0x1bee4ce89bc87f7 0x1f1a4cec0e30239 0x1bea4e2c7090fba)) (q (w 0xc0c0b946fb84f2 0x27262e584ec938f 0x10124bac4b512e9 0x273624389cb8c06) (w 0x1c224e7c1891059 0x21ec00d49d18fba 0x27562eb864293a7 0x275e3b187890e1d)))) (q (q (q (w 0x276e1fb89d9852a 0x277647a844f122d 0x277e3cb87b90ec1 0xfe24f0c4ed07ee) (w 0x1d8a4f1c2970b9a 0x17fc4ed49e58f12 0x27a60d388aa93cf 0x20ea4f5c1a71219)) (q (w 0x19120c4c19d0312 0x67408e49ed8aba 0x27c63f0879c93df 0x27d628789f38f26) (w 0x135237cc6f90415 0x13524fbc193095e 0x12bc4e349f98752 0x1a4c38a49c7832e))) (q (q (w 0x26f413c87090542 0x20ac00d49fb8be6 0x40408180fd13fb 0x218c4bb883893ff) (w 0x1c408e497793fe 0x1c243ee86e893ff 0x107c34c876e8e13 0xcdc27e4a018e36)) (q (w 0x28162e682929407 0x1a12503c6210cb5 0x3437a8a098f86 0x13f411985749417) (w 0x28243a84a0d89ee 0xa42504c393001a 0x1f0c3a84a0f84f2 0x284e24b84169423)))))) (q (q (q (q (q (w 0x28563af87dd0e8d 0x85250bc279053d 0x1a3216ec2dd05ca 0x172427442e58d1e) (w 0x1a4c3af879507e2 0x1a3e3c4876c8d1b 0x70c0fb46938e32 0xfd23b6c5370ebf)) (q (w 0x1e562ff847501a6 0x28660e1853d09d9 0x16c250dc3d9082d 0x15dc50ec5b9045a) (w 0x93c0f64a1f8b62 0x288e31282149443 0x1d2a512c6930545 0xc9c1f8474b8f12))) (q (q (w 0x1a1c342800c944f 0x1a1e34d89b68d0b 0xf641fa87671425 0xa542e683f4936f) (w 0x95412783169453 0x28ae1db85b8849f 0x22b2516c12d02dd 0x22f2517c8a5064e)) (q (w 0x1baa518c8c5064e 0x1a6437746eb8f0a 0x1c6e34c871a8ddf 0x82a34cc6990e21) (w 0xeec1b947119416 0x1bd637a820a8f0b 0xe4a505c5cb053d 0x1ee43db47518ea2)))) (q (q (q (w 0x28ce4ae86e88f6f 0xa123a4c7b90e91 0x1f40a840c38186 0x28d61718804850b) (w 0x19fe340867f0019 0x106a340c7b90dd9 0xc841f846ed944a 0x28e6310865c946f)) (q (w 0xa8a510c1b51441 0x14f40fc4a3b84f2 0x1c4c1514a3d8386 0x1f4435b469b8d36) (w 0x17fc23a89b68d6f 0x1e243cc84f0936f 0x26de06989b6947f 0x1c4c520c7e10dcd))) (q (q (w 0x290e24384048e27 0xa9e15386930835 0x7da522c99b0525 0xf942034a478dde) (w 0x292e2e584ea9493 0x3cc1534a4d852a 0x11f41fa42a785e6 0x48c09289c0949f)) (q (w 0x294e50a837a94a3 0xfd252ac4a50845 0x85252bc9590ece 0x197a16cc2d905be) (w 0x15fc4e04a59895e 0x296e2e4850e8aff 0x34c168847d13c5 0x29762ae864093c7))))) (q (q (q (q (w 0xfda3d0c7b90f41 0xda41ec8a2f0866 0x29861e584d494bf 0xf2c531c4a509a9) (w 0x1e76520879c94cb 0x484044808b0e21 0x5e40b281690246 0x22e1a2851c8113)) (q (w 0x278a3b1ca3f0ec5 0x1e5a4f1c7610e1a 0x296c20d47978f72 0x28fe4af87c48f73) (w 0x4b41614a41883a 0x29a6190838094cf 0x23ba535c42f09a9 0x7b2536c5450a62))) (q (q (w 0x1902537c25500aa 0xd1c4794a718ad6 0x199c47b4a73922a 0x29de33388d094eb) (w 0x14428c4a79919e 0x29f6334895094f7 0x29da53fc669129d 0x178c32e4a7785fa)) (q (w 0xdea540c6070a3a 0x182c28e4a83877e 0xb96172800c950b 0x50c0a3807914a1) (w 0x181c28a4a5182f2 0x2a263058518950f 0xdea545c4df0a8e 0x14ec4974a8d80c6)))) (q (q (q (w 0x19b44a94a8f8a82 0x232c07988409523 0x2a5626d850c9527 0x41a4b9c4a712e5) (w 0x143a54bc011001e 0x2a6e1a38a9989b6 0x197254ec34706ed 0x9a44a54a9f9446)) (q (w 0x9a44824aa19002 0x152c1c34aa38fee 0x10cc4ac4aa587a2 0x2aa6333887e954f) (w 0x22ca555c4810809 0x12442684aad8ce6 0xb8416d8214955f 0x2ace33388b69563))) (q (q (w 0x2ad62ff80d3149d 0x295a55bc4df0a25 0xc841bf4a5787b2 0x2aee01884069573) (w 0x1b1a55ec347082d 0x1d8c1f846c78e62 0x2abe2338aae8ec7 0x288a552c35f1549)) (q (w 0x2afe331865f0b1e 0x184415082e90cbd 0x284439a4ac18b8e 0x23ca508c3330726) (w 0x233a561c5450a82 0x13fa562c84501e6 0x2b2631f8ac78bc6 0x288c10a83050cbd))))))) (q (q (q (q (q (q (w 0x2a463398a909597 0x198633085db0cc5 0x198e41f80f3118d 0x2b3647b83271265) (w 0x25ea537c1b514dd 0x6d40f6497b8896 0x7460d981d083db 0x74a0eac1b303a9)) (q (w 0xafc06141d38366 0xafe2aa85688187 0x7aa2b3c5550acd 0x6b40f441eb835a) (w 0xa0e0d7828283d3 0xcca19ac3190669 0xc6c1a743338632 0xd4e18d8352869f))) (q (q (w 0x160a1a8c31b06a1 0xc6419845698aae 0x160e2ab85848663 0x13722c0c5570b01) (w 0x6ac0e544dd8ab2 0x7360d581cc8397 0x280a2c2c5f31379 0x149454d49bd8c0a)) (q (w 0x1bee2f986fa8a4b 0x2b22501c5fd1431 0x17dc5274a198c02 0x278e2fb89e2949f) (w 0x14022bfc5570afd 0x1a2c00645018356 0x1a0e341800c8d17 0xa2006c6890019)))) (q (q (q (w 0x1a9c05e40298d22 0x1a4635480bc8d13 0x82a05ec6ab0179 0x1bcc10546a78de2) (w 0x82e37b820a8d53 0xa0a114c6fd0451 0x1c1414146ab8e06 0xade38e82b68507)) (q (w 0xe4a378c74d0725 0x1d4c1c946f38e9e 0x1bf63aa83928def 0x11921c9c7570725) (w 0x1dcc23247038ee2 0x1c163c684dc88cb 0x137238ec79109b9 0x1ef42e744dd8f1e))) (q (q (w 0x1d3e3e085ce8e9b 0x187a2e7c7bf0b9d 0x1f6430f47538faa 0x187e3eb861e8eab) (w 0xada344c7e10d11 0x1f8438142b78fc2 0xa63ee80288e07 0x1d32232c7dd08c9)) (q (w 0x1e24362474d8fba 0x1a463c486908d8b 0x1a92361c7310d85 0x1cc405e46a58e62) (w 0x8a63988228817b 0x1cf236ec7d10db9 0x1f443d647318fa2 0x1a9e3e886a68e7b))))) (q (q (q (q (w 0x1b4a378c7d10de1 0x1f4c3d346d38fa6 0x1a0e3e986828eaf 0x1bca354c7d30d51) (w 0x1f0c35746f38fa6 0x1b563e186d48d5f 0x1cd2370c7c30dc1 0x1f0c3a047358f86)) (q (w 0x1c163e187048e83 0x1cda36bc7b30dad 0x1ecc00647378f66 0x82e3d9820a801b) (w 0x1ce237bc7b30ded 0x1df434547398efa 0x1bf63be86fc8d17 0x1b6a396c72f0e59))) (q (q (w 0x1cbc35e46db8e5e 0x1b9639786e48d7b 0x1b3a392c72f0e49 0x6dc06146cf8e5e) (w 0x1cbe0d4801a8187 0x6a3b8c8730035 0x6e400d477390ae 0x1c760d8871c8efb)) (q (w 0x1c1226ec1b109b9 0x212c00d47058362 0x1e36435801a8f13 0x6a3c7c85b0035) (w 0x21fc00d479190be 0x1eb6441801a8f4f 0x6a3d9c8770035 0x214c00d47bd90c6)))) (q (q (q (w 0x1f06437801a8f7f 0x6a3e1c8670035 0x202400d47d1909e 0x1f5621889b68fa7) (w 0x29323ebc85314ed 0x70c27847d98386 0x70c4e482908fbb 0x20260358aa48fc3)) (q (w 0x26de2a2853b11d9 0xf442a683370711 0x27444ae87e09393 0xcec1c447e18bfa) (w 0xa82526c54d07a2 0xbcc4b64a778e36 0x10d421d88e69537 0x17c42f788fe954b))) (q (q (w 0x8741cd89c09593 0x2b3e27584ed0aaa 0x2b464528347115d 0x23b2569c49f0df9) (w 0x2562476c5350a7e 0x14d449c4ad5886a 0xf2c2664ad78a46 0x17cc4564ad98956)) (q (w 0x14e447b4adb8bde 0x4843444add9266 0x29144b6468984fa 0xc842044a4584f2) (w 0x2b86399833095bf 0x28261ee83db1411 0xdea571c66b12a1 0x78c3884ae58776)))))) (q (q (q (q (q (w 0x188432f4ae783ba 0x9c4136821495d3 0x2e605c812684db 0x2a52575c5e50851) (w 0x6ac0fb4aed83c2 0x6543fd4aef835a 0x67c4074af1907a 0xa04150419f8fe6)) (q (w 0x2bd634087ca95e7 0x2bde2a085371261 0x20c257cc46713d9 0x143a57dc8d10606) (w 0xd641c04afd83c2 0x2c061aa864895ff 0xc5a581c1df0545 0x13ac4344b058606))) (q (q (w 0x1caa583c1ab0362 0x2c2615482f90416 0xd02585c0c70809 0x12cc2124b0d806a) (w 0xc7418c83f0961f 0xbf42b789ac9623 0x2c560c58b049627 0x155437887a50acd)) (q (w 0x9ac35386fe962f 0x2c6601284f08dff 0x159a58dc2ed053d 0x9fc58d4b1d843a) (w 0xcc4172873a9637 0x13aa58fc319004a 0x172c2874b218ab2 0x8fc11e82a49647)))) (q (q (q (w 0x2c9e11f829e964b 0x2ca60d681ab03f1 0x1a362b1832d0d19 0x143a0cac1951609) (w 0x8f454a4b2b8092 0x1e5c3e54b2d8482 0x17bc26d860f09d6 0x2cae0238b2a965f)) (q (w 0x2cc64a984b51089 0x2a22599c2e9053d 0x23e449f854b06b6 0xacc17c4a89929a) (w 0x2cde2c385b8966b 0x2c6259cc4db09d1 0xe7c2784b19838a 0xfec3d54b3b8732))) (q (q (w 0x198259ec555163a 0xd6c2894b3f8b0e 0x13aa5a0c5870a96 0x15942784b4389b2) (w 0x2c862aa8b20968b 0x13c25a3c03b0035 0x8c0fc4b498c6a 0xf9422389a49697)) (q (w 0x2d363a587cc934b 0x26625a3c1b3168d 0x26664a988451662 0x2d3e40182751299) (w 0xf3c2c483610769 0xc5a5a8c4b3012e 0xc0c0c58abf04e6 0x2d561f28b0096a7))))) (q (q (q (q (w 0xfc25abc3e50859 0xbf455f4b5987b6 0x2d763ce81fa96b7 0x86c27585c30c6d) (w 0x25742fa821d0432 0xbf454f4b5f8fb6 0x7e254fc27304de 0x136c0f084ed1466)) (q (w 0x144c12b82149467 0x15bc2f186230a32 0xe1a5b0c6450c86 0x19025b1c54b06b6) (w 0x178c28a4b658c46 0x2da638d87a296cf 0x143a343c6870dcd 0x149c26d81e116ba))) (q (q (w 0x9cc137821496bb 0x2db64ae84e896d7 0xe125b7c39509d1 0x95c0f64b718686) (w 0xdfa12bc5190a26 0xdfa5b9c3870062 0xb1452e4b758686 0x2dde1f4801a94bb)) (q (w 0x19725bcc58f0cb9 0x13a25bdc58f060e 0x2df62fa83250ac6 0xfc25bfcb1111a9) (w 0xa8a3ccc79913ca 0x152c2894b8183ce 0x18245a04b838b0e 0x2e1606081369683)))) (q (q (q (w 0x2bc058802b010d 0x2be1e384d4810f 0x19b444c4b87895a 0x2e2e33988989713) (w 0x100a5c6c491082d 0x15ac31f4b8f8902 0x2e265c4889e9723 0x2a7a5c9c9e507f1)) (q (w 0x227254fc6070b0e 0x4044d34b958cce 0x13c53d49a7889a 0x29ee33a889c809f) (w 0x2e5e44985351131 0x109a5ccc06b0035 0x3cc56a4b9b8752 0x222c2978894973b))) (q (q (w 0x2e8633a889a973f 0x2e8e33f87330665 0x22625d2ca5b12a9 0x3cc52b4ba78a7e) (w 0xc9c3b14ba981a6 0x289e2fd8a268ec7 0x10a25d5c4df09f1 0xedc2db4bad87ca)) (q (w 0xb8c243898c975f 0x5cc0c581349763 0x1d141bc4bb382ea 0x2ede2408644976b) (w 0x5925dcc3d10b75 0xc9c1f94bbb827a 0x14842754bbd887a 0xf4426a452189b6)))))))) (q (q (q (q (q (q (q (w 0x116c22f83f4977f 0x6b40d7829e88bf 0x239430988e29783 0x2f164b187c49787) (w 0x2f1e20080390809 0x2c425e4c1a709a1 0x1dca5e5c4730bee 0x275c1494bcd817e)) (q (w 0x10fc069879513af 0x163c3304bcf8be6 0x19e447288df0602 0x96c0b94bd18cde) (w 0x3945e6425b8cc2 0x237c2b78b5a979b 0x19bc33c864511ca 0x1d9434c8293058a))) (q (q (w 0xc6418e885707ee 0x10bc2684bd3887e 0x15144444bd5834e 0xc6c29f878497af) (w 0x115446947858632 0x10bc3e6874b0f0a 0x2f6e19b88d297b3 0x236c2f7853909d1)) (q (w 0xc7c18c855d0ad6 0x2f7e22088d297bb 0x234a5f0c3d509a5 0xc6c4bc4be387a2) (w 0xd5c2894979863a 0x2f9e303859317cb 0x13b25f4c09f02e5 0x161c32d4beb8a76)))) (q (q (q (w 0x237c46e8bed8c0e 0x2fbe31085410a62 0x25d61f2844912e9 0x4c25f8cbdd0c7d) (w 0x25ea5f9c19d0326 0xf1c2674bf58202 0x2fe62268bf7894a 0xc6c02d8bd706ed)) (q (w 0x2f5c3074bfb8632 0x2ffe4d087c717fb 0x30062f884411622 0x1634601c4ab0cc1) (w 0x301e09982bd180b 0x10d44bc87671621 0x30421347678be2 0x182426a8bf3018a))) (q (q (w 0x20cc3b388d7094e 0x120c6034c0993ee 0x119c4fb8c0911aa 0xf34535860e980f) (w 0x15ac46f82770a82 0x70c46d86010c82 0x238c18b84ad1112 0x1f1c2c2829305a2)) (q (w 0x26cc3b289a10d32 0xc6418e827901a6 0x228c0d385f108ce 0x84415d82c1057a) (w 0x20440988135041e 0x2c445ff88d28423 0xb062f8842f08ae 0x234c4d9c4a5015d))))) (q (q (q (q (w 0x69c21a844111ae 0x237a535c4670582 0x23943398c090796 0x2c443ae87bb0c26) (w 0x228c13c82c114d6 0xc74108848511c6 0x8462f88467063e 0x2e1c46b87671065)) (q (w 0x183c2a288d312f6 0x25ec4694a6b8be2 0x2ffe21a844111ae 0x2ffc0d38a6b1111) (w 0x30446a84670582 0x29ae06982928583 0xb064d087c70581 0xc741608bff07e1))) (q (q (w 0x23542f884670632 0x84646a82110182 0x2372160c19b0915 0x10a41ad88890a62) (w 0x2c125ffc44f0c12 0x4bc5e88b6b1562 0x1d9c20b88330922 0x234c1608bff11ae)) (q (w 0x238c47288df1802 0x19d4307866f0cf2 0x215c18d80c50182 0x1f1c3ae895f063a) (w 0x236421f8b111342 0x23542f884670422 0x1d9e5f78888825f 0xc7418d84170922)))) (q (q (q (w 0x39c2588ac097df 0x235c2278609023a 0x122a560c06f17de 0x30044698ac10292) (w 0x183c33788e311ca 0x9e416087bb0cea 0x1d9438d831f063a 0x26843e3875d12be)) (q (w 0x119c46c843f1622 0x1dcc45188d50be2 0x238a097c211025e 0x84646c81498cea) (w 0x4c2160c56b1359 0x183a560c19b0322 0x234c2a28bfb169a 0x1dcc560811d00de))) (q (q (w 0xc6c2a2837697df 0x182c2144bfb8632 0x2374605c35517ff 0x23941798a1703c2) (w 0xf9444488331602 0x303645187cf0e36 0x234c6068355161d 0x1d2c444805b17f6)) (q (w 0x70c5f54c0d8f9a 0x2fae2f9831f0632 0xcdc469806317f5 0x2fac46d8605080e) (w 0x303408e81a30fea 0x1f1c3e6895d0e96 0x30361f288891146 0x182c1ad84df04ad)))))) (q (q (q (q (q (w 0x234c46e88db181f 0x147c2a285310a76 0x30343074c119112 0x303606088a30be6) (w 0x238c609c66711c9 0x110c46c848112e6 0x1dcc46980c1181a 0x1814203833d066e)) (q (w 0x30609783e5179a 0x19bc4698b0111c9 0x238c24088d90886 0x1f1c148860f0c56) (w 0x1e4c4ae86990f76 0x236c0e18beb0f36 0xc741f28c110182 0x228c2f98279063e))) (q (q (w 0x30644488bb025e 0x239446f83cb180d 0x742603c6670ce6 0x13dc0378c0d8466) (w 0x181419b89c9137a 0x237c46e88db09be 0x147c2a085310a76 0x301c4714c159112)) (q (w 0x301e21c88d90902 0x16c2038bfb17b5 0x6445f7811d018a 0x236c41980e70c0a) (w 0x1d2c5f589790836 0x1f143e6895d12be 0x2f3418e831b0f8e 0x238a5edc8a30be6)))) (q (q (q (w 0x236427b86750ad6 0x305419b84df0c0a 0x237c46988dd11b6 0x15042a285310a76) (w 0x301c5ed860f0a3e 0x228c2f980c111ae 0x30644488bb025e 0x15e42c3850b11b9)) (q (w 0x2394603c3030cc2 0x105c50988330922 0x257c4f888df12f2 0x151430787c517b2) (w 0x115446c88d711a6 0x30421784530892 0x4bc45185f31112 0x22ec18f831d0636))) (q (q (w 0x20cc2488c068183 0x105c2a288e511be 0x234c509878512f2 0x112422a88d911ae) (w 0xc7c18e831b08a6 0x1d2c3e289f112be 0x134a097c42f0f9a 0x116420b8bd98922)) (q (w 0x1f144af831b11ae 0x1912603c31d085e 0x20445ee8c1585c6 0x1e1423a88e311be) (w 0x301c22688d91796 0xedc03187f50346 0xda42a2837306ee 0x1d2c4ae83190636))))) (q (q (q (q (w 0x4bc5bf88d50f9a 0x1e1621787c71342 0x2ba417185d10c85 0x20cc24886210606) (w 0x105c47188e51022 0x2f2c509847512f2 0x115c22788d911ae 0x23545bf878511a6)) (q (w 0x268418e831b025e 0x10bc3e2895f0f8e 0x2f6c444412f9112 0x1fd65f588888f0b) (w 0x10143028bdb91b6 0x25743c288d707ca 0x1e164518bcd0f8e 0x2f5430184a71785))) (q (q (w 0x235c46c83e5080a 0x2f343c2843b0886 0x234c19b8bda8f0b 0x228c13c874d0f0a) (w 0xc7c18e8bcd0806 0x1e1609787c712ba 0x204421f847516fd 0x23540d3819b11b2)) (q (w 0x23942c9851c9787 0x182c41982f306c2 0x10d420d4bd58202 0x237426f8bd511ae) (w 0xa8415181d703c2 0x2f5618e831b01ce 0x20cc069812b1021 0x10d44bc83f717de)))) (q (q (q (w 0x2bf2603c319063a 0x134260bc31f0636 0xb8c3214c19894e 0x204460ec6011837) (w 0x10fc5e5879511c6 0x184418e8c1911b2 0x2fbc0378bde9797 0x18042f583e90036)) (q (w 0x2f2c472861311c6 0x305c46e84df0c16 0x47460388d71822 0x1d3446d861117aa) (w 0x30c444827917d6 0xc7c18e88571146 0x257c4ae87cf0e36 0x235409787c513e2))) (q (q (w 0x22ec06087851786 0x4c2061c7c71342 0x236446b88d317ea 0x10fc21a844101c2) (w 0x31c05f83f70ee6 0x26843c288d50186 0x22ec18c831d0f8e 0x2fe446940c38182)) (q (w 0x30421f844111b2 0x1e14608860e8f0b 0x2b6447247858186 0x199c46f88d915b3) (w 0x180c47186730cea 0x2f3422483e5080a 0x18845f84bc38182 0x239446f88db0c02))))))) (q (q (q (q (q (q (w 0x19bc33c853911c6 0x113c46c88d30cea 0x1e1446a4bcb889a 0x272c47147859786) (w 0x10bc21f867511aa 0x2fc0628c110c1e 0x1e140d38ac111b2 0x135a05fc0c30182)) (q (w 0x234c46c81a7078e 0x183c217843b0872 0x135c1d184d08f0b 0x69c5e1c4531397) (w 0x4cc25b8bd0979b 0x26345d882bb1562 0x19bc47188e50c06 0x215c5e688d90cea))) (q (q (w 0x15145f188de97ab 0x69c26b88890a82 0x115c5eb88d297bf 0x17444c64bd797be) (w 0x12445e88bd31562 0xc6442b831b1322 0x238c33788e51146 0x2a7c18b4bd38cea)) (q (w 0x15bc29182fd11ba 0xb8c14c864511b6 0x2f4c06988110336 0x239446f88a304f2) (w 0x19d4337867911c6 0x2f5446a8bd711b2 0x30c05f88d70f0a 0x2fe06088bb10ae)))) (q (q (q (w 0x2fc060c5f31145 0x239416088de817f 0x101a061c66f0cf2 0x12b45f442c1866e) (w 0x2f4e25b86608f0b 0xbf451c4bd58b1a 0x2dd65b98b7497af 0xb8c5588b7b0265)) (q (w 0x188430480c30576 0x238c47288df0c02 0x215c33a866f0cf2 0x4ce17086408187) (w 0x2dee2b886010c42 0x1e6a53bca770edd 0x18443dd4bdf948e 0x4725f1c31f063a))) (q (q (w 0xae07081510056 0x1e6a5f4c3cd09a9 0x13bc14a8bef8d32 0x13be18f83190386) (w 0x2fc621383a90851 0x2fd618e831b0835 0xa4a0c7c18f13fd 0x2fc4704c078e0e)) (q (w 0x30462468404817f 0x305a60cc3610c91 0xd8c2124c1f8a66 0x4c4611c1051843) (w 0x1c62612c015090a 0x15ac27c4c278d8a 0x30ae02a84289853 0x545f980ff02e5))))) (q (q (q (q (w 0x2dfa616c09b057a 0x18141604c2f88ce 0x30c631181348583 0x290e30180e31485) (w 0x4c2619c3e50892 0x541ae84250966 0x30d61f281031486 0x236a61bc2d10525)) (q (w 0x30ee1718c398532 0x222440888a317d6 0x2574588846708ea 0x19e446f85f11342) (w 0x30ea61ec67511c6 0x11d444488110a76 0x237c2f88b1108ce 0x2c4633a88e30cf2))) (q (q (w 0x2f74214835d11a5 0x2f2c32186450bae 0xf241c44bcb8206 0x1ac007834317bb) (w 0x300406188d3089e 0x19e446f83eb08ce 0x9e45e788108187 0x300645182c505c6)) (q (w 0x1d843cb80c31796 0x1f1c307851f1622 0x237c4718621187a 0xc742f886790cea) (w 0x267409840c38c12 0x112421480511582 0x30c46a83e512ea 0x30e08180150c12)))) (q (q (q (w 0x30c4cec66f11c9 0x1e7c2988c168187 0x2394309874d1112 0x17b430488dd04f2) (w 0x238c2148c0b1146 0x23541ae8c3507ca 0x10bc221843f11a6 0x40c18f831d0186)) (q (w 0x27562f289d48187 0x22ec47080c3017d 0x2b0618e8c008187 0x174420b849116b5) (w 0x30f42b7898d0ed2 0x19e433788df11ca 0x10e418e88570636 0x2f2e5608b118c8a))) (q (q (w 0x124447287670c1d 0x257c3e384171426 0x119c5bf875d1342 0x10e418e831b1796) (w 0x235c0a485f107d6 0x169c18b414991c2 0x180c5588661135a 0x238c0c88bd10606)) (q (w 0x239433c867511be 0x257c20b8a130922 0xc7442b831b0f8a 0x1d9a509c8d50872) (w 0x19d447288e3096e 0x10e4509860f0cde 0x151430740c18182 0x180c5d881308ecf)))))) (q (q (q (q (q (w 0x19bc33a88e511c6 0x235c0a488d50182 0x238405f80150186 0x163433040c19176) (w 0x5264d08c2e8187 0x180c32182bb0269 0x30c406088d90902 0x2e4215dc0bf002a)) (q (w 0x30b409a4a138c02 0x12444af89791066 0xc6c1fb89910eba 0x10d400a8319063a) (w 0x34c45149798be2 0xaec46a881112f2 0x236445d88e1017e 0x2e3426842bb8182))) (q (q (w 0xc6c3e2812f12be 0x15044444979863a 0x14ec61c49918c1e 0x183c4c8888911be) (w 0x17c421a82e312f2 0x67424288bb11c2 0x25e606088d90576 0x6744bc8bc311a9)) (q (w 0x30446c82bb090a 0x25e62f286428577 0xa824c8c4a90261 0x13425c6c165184e) (w 0x113400a8bf3184a 0x2fc15d88d7094a 0x1d3215dc0c111b2 0x9e41494bc384f2)))) (q (q (q (w 0x38c24184049797 0x109421489910ba2 0x2d345fd499187ca 0x23525f9c5450c1e) (w 0x10ec22088d71322 0x1344448bf3085e 0x2fce00a805b00a2 0x184c2e787a1183d)) (q (w 0x239413c88dd1112 0x26444b988a306ce 0x235c46a810307ca 0xc74217843b0882) (w 0x173e2f68015063e 0xa4c07182d11021 0xfdc45188d504f2 0xc6418e811d018e))) (q (q (w 0x40c5fa88d692e7 0x30bc097499181ce 0x257c4c8897308a6 0x1f1c3e286991342) (w 0x17b42a2860f0f9e 0x2fcc2e78889034e 0x272446f45cf8bda 0x22245f588db0ce6)) (q (w 0xb44149870d0f2e 0x38c451881104f2 0x115c03585ed018e 0x13424b9c5cf11a6) (w 0x2fae24189918956 0x3fc33388e50262 0x69c00a8973023a 0x173c469845700d6))))) (q (q (q (q (w 0x119c1e38c088263 0x304c22b81a71322 0x4c446a85cf11a6 0x119c2418b7e8263) (w 0xaec09888e28b9f 0x2fc47080c111b2 0x52409740bf9176 0x23542f8842f0f8e)) (q (w 0x234c2178bfc8183 0x30446a85f108ae 0x135a060c8bb08a6 0x14ec307412f834e) (w 0x5262b58b648263 0x235c41980f3083d 0xc7418d8a65095a 0xaee1e584d50922))) (q (q (w 0x29324b9c1031841 0x31c08e499180de 0x2d9633988e2949b 0x2dfe2f884350c1d) (w 0x29c25f9c3e70581 0x2f6e5ed8a718c02 0x19b40e586d70ea5 0xe3c00385350a82)) (q (w 0x1c5ed88de800f 0xabc10f862b11c6 0xa4c308860f058a 0x1eec3cb87c70b0a) (w 0x1d743b089a10d32 0xc7406383f70eca 0x17cc13c831f0632 0x2f6a1c7c8d51146)))) (q (q (q (w 0xc741fb87610f2e 0x1b5e46a85f30632 0x1d4e0ce8485029d 0x1b5a5edc0d31022) (w 0x2f6c1fb875d17c6 0x9e405f8319063a 0xe3c46a88a30be6 0x275c1fb46d79176)) (q (w 0x2fd618c831d17b7 0x2fd406982e31021 0x22ec13c86d7058a 0x1b5e46a88a30be6) (w 0xaea5fdc3cb09ad 0x2fec2e7875d12be 0x17cc0698811034e 0x1d7431587ba8577))) (q (q (w 0x238c15d83f717ea 0xc7c18c831d0dae 0x17cc45d82790182 0x2d9215dc8d51146) (w 0xe3c05f814f05c6 0x2fe15d88df1176 0x237c05f848516c9 0x1c30740bf8576)) (q (w 0x1a643dd87c70b0a 0x268416882c7059a 0xfdc5fa87650eba 0xc7c18c831d01a6) (w 0x2fa003c5f304f2 0x237c00388110342 0x228c45d88d50576 0x2fe3018bb0800f))))))))) (q (q (q (q (q (q (q (q (w 0x15ac46d84ef1111 0x16e215dc63f0aba 0x147c1e584cd075e 0x2f8c5b587c50c1e) (w 0x2aac06382bb0c46 0x180c2f9827910ae 0x9740eb82a68577 0x12b41d8830b1066)) (q (w 0x9bc2c884d7099a 0x190c46b8ab10796 0x180c15d85e507ca 0x215c18d866711c6) (w 0x30456c8279063a 0xa9e00388bb1146 0x12ac15dc1a709a9 0xe3e471866711ca))) (q (q (w 0x30415384810796 0xe9433042a7800e 0xbf409784ef8746 0x12044b7898d046e) (w 0x19b447188e50c06 0x215c15388df0ce6 0x2d92003c0070182 0x12041c742a78902)) (q (w 0x235c0d38a62871f 0xe3e1c788d5086a 0x173e22083c711a5 0x23541e582a711bd) (w 0x1dca153c38f0b9e 0x40c07e85d1178e 0x235c1f284250846 0xf1c1d088d30876)))) (q (q (q (w 0x69c267438f8746 0x2a6a1c7c2a7071e 0x239446b80f31402 0x12b425584a51066) (w 0xc7418d838f0922 0x22ec06080071146 0xa9c0d38bf6871f 0x235c22088d30182)) (q (w 0x1c1c788d5086a 0x182c1ad851a800f 0x1e00388e08183 0x1da2153c3e91815) (w 0x237420b852316da 0x1824303849111ae 0x17bc2c68a390cc2 0x15742b788db05fa))) (q (q (w 0xc6c31089ad14e2 0xc7c18c831d10ae 0x16e21c7c60311c2 0xcdc1bf44cf8792) (w 0x173e1aa83c90a9a 0x109403583a30701 0x13bc2db46d78206 0x2ac413783010ee7)) (q (w 0x20ce2c688570c7a 0x10e44698b5511ad 0x20cc1c7842f0886 0x19d446f88e511c6) (w 0x1c46c86790cde 0x4c4444483391c2 0x26843e38a7111b6 0x23542f8843f07e2))))) (q (q (q (q (w 0xc6418e84671066 0x2394310867911be 0x236433a88e30cde 0x238c56088e1000e) (w 0x1c46c88bb0cea 0x20ce41988d511c2 0x84647080070421 0x20cc588838f11a9)) (q (w 0x19e446f84390422 0x1c46c866f11ca 0x148c274438f91c2 0x236a469c31f0632) (w 0x15744ae88d30ad6 0x181c4b7876911ba 0x124432e88d5082e 0x2f44180858f179e))) (q (q (w 0xb141718ab11022 0x228c13c85f3071e 0x19bc46f88e50c42 0x215c18d84390cf2) (w 0x238400388d9063a 0xc6e10888331176 0xe3e470895d0fe9 0x23923fac0e70545)) (q (w 0x236442b866f17ae 0x182c4708211000e 0x2672469c31b11ae 0x23642b788d30b0e) (w 0x234e4708211000e 0x2384003867911b1 0x148c60b8888933b 0x267446f88d311ba)))) (q (q (q (w 0x238445d838f0f3e 0x18843048b78871f 0x222655882e105fa 0x215c337864511ca) (w 0x20cc470800711b2 0x215e18d88d70422 0x18fc0638be3180d 0x180c22483e5080a)) (q (w 0xb8c4088bcf11aa 0x236418e8645058a 0x235c1088833000e 0x22ec13c85ef0636) (w 0x236c451838f11c2 0x237c2b588568637 0x238400388d90cf2 0x13da003c31b0422))) (q (q (w 0x303427b42118bce 0x3745f9431b89fa 0x20463e3860e871f 0x20ce30086211721) (w 0x742408c95d1021 0x9bc55842318462 0x15ac53885b310af 0x22ee4b482a29147)) (q (w 0x1094213836716ed 0x3843c848d38c16 0x181c28948db81b6 0xe7c22d839291bb) (w 0x267630589a491bf 0x26962c386070a35 0x280617682f11381 0xb92560c03b03a1)))))) (q (q (q (q (q (w 0x4d256cc0cd01aa 0x14fc49c42bd857a 0x25a41504b118a5e 0xae615c821496cb) (w 0x19020b6c2bd02d9 0xaf62ea85e305c6 0x1b5407a8b030395 0x2db637c86f50d16)) (q (w 0x257c151804b0835 0x3d43e787c50e36 0x1c643478aa696ef 0x13b2553c96d01e6) (w 0x6c40d58b91864e 0x2f4633788809763 0x2192583c55d160d 0x12443304bd78cde))) (q (q (w 0xd6c54c886c97c7 0x21a25f9c1ad068a 0x14ec42c886d181e 0x147c42485450a62) (w 0x1c5c3d0850c97eb 0x2fee5e282a297ef 0x2ff60d781ad0c1e 0x30061f284470581)) (q (w 0x161c603c6071471 0x30362bc8be29813 0x303e33285e50859 0x6bc2fb83d90e99) (w 0x181c32f4c138362 0x307e3398874982f 0x201a610caf50c1d 0x31c071829705a2)))) (q (q (q (w 0x21342fc81ab035e 0x13ac2b18330852f 0x6c40d5800509da 0x21e2612c84d0bf2) (w 0x30944248c278a76 0xa5406c86b10e6e 0x2c00281af05a2 0x257442685f90356)) (q (w 0xb04434829113a2 0x6ac0d7885908aa 0x274414b884d0bf2 0x97c18b400590ba) (w 0x2f04577800b85d2 0x183c3e7871b0dde 0x21e4424843b0a8a 0x21440cd884d0bf2))) (q (q (w 0xa4416282d1100e 0xf5c4e881ab000a 0x6c442685f90e9a 0x16342674005835e) (w 0x1ac62a28848852f 0xa4234dc69b0dcd 0x6ac0d787378c56 0x2744002884d0bf2)) (q (w 0x30961e889f6800b 0x10ec440886510b2 0x183c3338675085e 0x472616c84d0bf2) (w 0x15b40e880e5005e 0x181419b89bd09ee 0x21b4434845509be 0x1514298853b10b2))))) (q (q (q (q (w 0x19cc43a8c2d0a3e 0x20a40c8884910f2 0x214415180f301ce 0x1c5442e81af035a) (w 0x2142002c0050f8e 0x115c6124c2d8546 0x199c33a888110ca 0xa8c0798829183e)) (q (w 0x30960d781ad10f2 0x1bda358c6b110b1 0xbe41f8872b0646 0xa4430986150c5a) (w 0x1f1c34c89a11826 0x2164358860f0f9e 0x2f0415180f3184a 0x6bc0d68879086a))) (q (q (w 0x215410382030356 0xf6442685f910e2 0x1cdc6094203800a 0x6bc101871513a2) (w 0x1442685f90356 0x119c51b400590a2 0x15ac26f863f09ee 0x21a443a886d0c02)) (q (w 0x147c29d85410a62 0x2f02101c84d0bfe 0x66c18b885105d2 0x97c16280d3100e) (w 0x1a645778291052a 0x80c5bf87cf0dde 0x10d4002887d0356 0x6bc3dd861112c6)))) (q (q (q (w 0xf6442685ff0362 0x1ac622b89b8840f 0x212239bc85910ea 0x34c4034207840e) (w 0x17fc233848507ea 0xb144f64855909a 0x26e611c857290e3 0x80a103c20710f1)) (q (w 0x19bc44088490c42 0x15042a287368407 0x80c43288551092 0x183c06988070336) (w 0x81c38387c5052a 0x1443e81ab035e 0x10d442685ff07b2 0x29c4434420390f2))) (q (q (w 0x21242a0853b10ea 0x6bc148860f058a 0x81e42685ff0356 0x1a643dd87c70c22) (w 0x80c3b2875d1342 0x6c40d78879086a 0x17fc1ec800510fa 0x277c5134203909a)) (q (w 0x215624286428e6f 0xa4406982c5100e 0x17fc0d581af052a 0x179420449df909a) (w 0x216419b8b8e93db 0x10bc21c843b10ca 0x1f2c2c2860f018e 0x6ac374868113a2))))))) (q (q (q (q (q (q (w 0x80c42e800510fa 0x28de42688790be6 0x134432784af1101 0x103c432874f0902) (w 0x1f1c307842f0872 0xb1414889d10d32 0x6ac0d78191062e 0x2174002887d0362)) (q (w 0x213443c85f30406 0x2122207c25f05d2 0x2f0451b840f15de 0x6b415180f31052) (w 0x12b4268440f835e 0x2ac251bc4530902 0x228c5388b8f8b1e 0x220443a86211147))) (q (q (w 0x304e0d4866f0cf2 0x28dc432840f0a3e 0xa8c07988290322 0x80c42e81af035a) (w 0x103e43c800510fa 0x212412f8c2715dd 0x1a6414882c5062e 0x21340d581af0dde)) (q (w 0x30244404c258322 0x148c337887510da 0x30943e7860f0a6a 0x219421c840f10d2) (w 0x1443e8191146e 0x21e42f9820310ba 0x20a45e082e9109a 0x6bc0d682a301e6)))) (q (q (q (w 0x12044bc8aaa881f 0x21b24bcc60308a6 0x15bc29182fd1812 0x21d460989ad10d2) (w 0x19bc33c851f1102 0x25e443284390c1e 0x161414880c7058a 0x1c544b189d10f8a)) (q (w 0x6ac0d481af081e 0x21f4101885d0c06 0x213443c85f3000a 0x80e0d389ca800b) (w 0x2142207c4811799 0x18643a64005800a 0x28de1a2838492f3 0x2fd45948af50261))) (q (q (w 0x47402d80511092 0x17cc00288610852 0x2ff2555c84d10f2 0x39c081885117ea) (w 0x17cc00288611556 0x1912555c84d10f2 0x1ac457ac1511372 0x11044328859090a)) (q (w 0x201c0cd8aab087e 0xa4406380d3058a 0x17cc0d581af052a 0x175c2e8884d10f2) (w 0x180c42e860110d2 0x17cc29c8bb09557 0x183a5d8c84d10f2 0x213443c8bf58be6))))) (q (q (q (q (w 0x21b45a08bd097fb 0x2ff429a852310ea 0x21e40028861087e 0x2ff60738c2c9683) (w 0x21840d781ad1816 0x2ae2612c5d7000a 0x21b429184ed17e6 0x6c40d583d1184a)) (q (w 0x21e42f9800510c2 0x2fcc52a4ab9909a 0x219455c88750a6a 0x1f1c5d888591682) (w 0x27444b189f10f2e 0x218455587070e1a 0x17542e88879000a 0x217430088690bae))) (q (q (w 0xb1457c4ab98c06 0xcec037838495f3 0xa9e07e82a69683 0x40c5f9c3af0849) (w 0x144c5a082a70e5e 0x218430584df06b6 0x6b45fe472f800a 0x19e443c4b41835e)) (q (w 0x30961d284d497fb 0x188425381a70cb6 0x219433688810c12 0x21e4002886117fa) (w 0x17942528426984f 0x103c42e89df0bb6 0x21d2616c00510c2 0x1cbc42c4c2f984e)))) (q (q (q (w 0x21e429d854510d2 0x22041878c088e5f 0x219402d866f023a 0x27443408c2d03f2) (w 0x6ac0d687150e2e 0x30b45eb430f90f2 0x16c59486e913a2 0xbcc4148191023a)) (q (w 0x2f041748c091102 0x269a187c879061e 0x21943dd882907ae 0x2204337864f05e6) (w 0x1bec38382e91812 0x1cbc18780c7052a 0x6c40d581af035a 0x30bc55c884d0be6))) (q (q (w 0x2184305887910a2 0x28e2187c849000a 0x15e432888810c12 0x1c1c17489f10a1a) (w 0x6bc0d682950df6 0x1443081b10356 0x193e43c884d0be6 0x1432397c58d1471)) (q (w 0x2ca437389f10ca2 0x20a40c8811d00b6 0x14c40d881ad05e6 0x1824397482990f2) (w 0x218417488291102 0x14c432780c7000a 0x2c1c2d9464f90f2 0x219412f85791826)))))) (q (q (q (q (q (w 0x1e846168aef0a1a 0x1c5c4e8895d0d02 0x14c43278a170e2a 0x2144187886d1092) (w 0x21e42f981b1035a 0x6b66178ab9109a 0x22043048b130e5d 0x1443081a90cde)) (q (w 0x2e143a941b190f2 0x277c0698623100e 0x6c4432840f10ba 0xa5414880c7058a) (w 0x4045a0871513a2 0x6bc55c8c2f035a 0x17cc00288610356 0x81a0d6c84d10f2))) (q (q (w 0x1e6c4ae86990f8e 0x304c31088691762 0x10bc43c866f1102 0x112442e844d10ca) (w 0x21840d6844f10b2 0xec19f41ad800a 0xc3e0cd8316840f 0x309c2268bfd10c9)) (q (w 0x302a327c00510c2 0x193c43a472f889e 0x29c458386408c9f 0x2aac21382c50bca) (w 0x1a644ae8b410522 0x6bc3e787c70e36 0x17cc00288610356 0x6b428f884d10f2)))) (q (q (q (w 0xb840d847538c9e 0x2174440860316b6 0x1d4c307843f0cde 0x213443c85f30352) (w 0x6c632781ad0a3e 0x21840d8860917a1 0x6c64328879000a 0x66c3a9cb6b062d)) (q (w 0x21a440386010292 0x2ec417480d3058a 0x25745e082950522 0x1f3c3e3871b0d32) (w 0x6ac0d481af0c1e 0x147c42688790be6 0x2174217864f035a 0x6c422788590892))) (q (q (w 0x6a6428800510c2 0x6a42268a650c9d 0x6a40d3800510c2 0x19bc25888808353) (w 0x6a443c800510c2 0x129443241ab90fa 0x218443e81a90356 0x181458641a9800a)) (q (w 0x6ae20281510806 0x69c0d6c44d14c9 0x21e433a8865035f 0x307c00288610352) (w 0x1372002c8790352 0xc7c38241a9863e 0xc7e18f871c8363 0xa9a1c7c455071d))))) (q (q (q (q (w 0x11444e442a7889e 0x193e22b880889bb 0x652382c5231531 0x17bc098419584ea) (w 0x52630081488263 0x173a38ec4571321 0x155446f45cf888e 0x1a260648688900f)) (q (w 0x2cba3eec5fd0fb9 0x17dc34648098a46 0x111e2238b548d1b 0x28ca3ecc5fd0fb1) (w 0x177428d48298a4e 0x149c57645178a2e 0x1a3623c868c8a37 0x21261c2803916e1))) (q (q (w 0x2136298853b1255 0x214623484710725 0x136c0e185fd09d9 0x21765368b9e90b3) (w 0x2046291881110b1 0x1f845138af90fb9 0x183c3e389a112ba 0x26e40a848618a72)) (q (w 0x2d4595871090cb 0xa54148823f0552 0x1a6450b82a303ee 0x78413c871b0dde) (w 0x86c1484711800a 0x1bbc34c871103ee 0x7da388c1e104f2 0x149c596824b0d0e)))) (q (q (q (w 0x1a2a343c51b03c2 0xa8c0128b2b016a 0x25744b1829509da 0x17f437486e713a2) (w 0x70c26d800704f2 0x21a600281e10a4e 0x1a64388801f0529 0x1d3a388c00704f2)) (q (w 0x1a2c198861507ba 0xdbc1cd859d163a 0x13b42758acf0042 0x7dc02187110f36) (w 0x1ce43d2886903f2 0x1c2fe86f90d4e 0x136c0f085270a1e 0x155c0e182790d0e))) (q (q (w 0x1d3a434c0050a36 0x1d3a1f1c61d07c6 0x1cd430b83311412 0x141cd8751162e) (w 0x19fc1ed8ae08663 0xcc430e83e30e9e 0xe6c2ce821d10d2 0x1e6c27684eb06de)) (q (w 0x155c00385fd0e22 0x7e402181f70a36 0x136c0f085270a1e 0xc7c3dd4331800a) (w 0x16760e4829487c7 0x10cc1938a5307e1 0x145d1473587b2 0x258c4af88ba8e9f)))))))) (q (q (q (q (q (q (q (w 0xfdc56c885090db 0x21d600285ff144e 0x17f414a8bef09d9 0xaa4155829e90f3) (w 0x8fc505850c8557 0xd1c285487d8482 0x252c333894c8a17 0x19bc49a48819522)) (q (w 0x188460b48df923a 0xb8c2428af49323 0x66c499891d134f 0x26e62cc86730cf2) (w 0x114424181a109ad 0x19d44a944d787a2 0x40c07e87ac9393 0x282e29d889e93bf))) (q (q (w 0xa82519c6791299 0x1de42514a53978a 0x106a555c6f31533 0x2da41514ab9868e) (w 0xe4c23683f0959f 0x3b414082a295c3 0x2bbe123858295db 0x1433f86ad01ad)) (q (w 0x2c5e10c81cc960f 0x4c4594c86d0f89 0x2b5451f8b7e965f 0x126c24c891a947f) (w 0x20e424b88469683 0x19e44a54b419682 0x2e7e33b894e96ab 0x23b4497853911e5)))) (q (q (q (w 0x2d5633a8b5491db 0x19d45d1c66f12a5 0x2f0633389289763 0x248a5e8c6731245) (w 0x199c4934bd78cda 0x1fbc0bf880497fb 0x5ec0be87ec9817 0x110c47447ed9816)) (q (w 0x3d45834c0b8872 0x129c2164c1381da 0xc0c52c4c178c12 0x307e4ae87d894b3) (w 0x53c12c82350571 0x5360b789b5029a 0x13602680510849 0x14617980f30549))) (q (q (w 0x270211ac74306a1 0x22212cc005093a 0x145284089800a 0x15fe002857e8573) (w 0x19fa4dac00515cd 0x14006467f800a 0x1a0e0028682801b 0xb92504c0051411)) (q (w 0x1434242e5800a 0x1a2e002868a8d0b 0xfea37cc0050df1 0x1437a43fb800a) (w 0x1a9e00286a68deb 0x82a354c0050d51 0x144e0420b800a 0x1bfe00286fe9383))))) (q (q (q (q (w 0x2cf2528c005163d 0x145844ae7800a 0x28060028a009613 0x2db256cc00515b1) (w 0x112448b4005800a 0x36c07089d2963f 0x2db619c8384967b 0x1be2371c6e303d1)) (q (w 0x23c0b34c278d16 0x243c0e1888e811f 0x13ac1cd8566985b 0x70c2fe84db10b2) (w 0x30c633f869c985f 0x143261ac2e50725 0x1c6c4f882a30b96 0x183a61cc7cf0f8a))) (q (q (w 0x15ac2dd4c3b978a 0x122c3224c3d87a2 0x30fe0e182948917 0x105a5c7cb8f1471) (w 0x8dc0a84c418876 0x31409a4c438472 0x9b403f80ac818b 0x8b418b40ad80da)) (q (w 0x2b6418f422d846e 0x3da11bc3470692 0x113c4ff40f78d06 0x27fe05a8b0684db) (w 0x23ea622c4930ea1 0x2a9655288e90882 0x100a623c3231869 0xce40728c4988aa)))) (q (q (q (w 0xb0e2f482c29897 0x28a2045c1d70115 0x1f3c3e386991342 0x31360f6851c9453) (w 0x313e27b820709f1 0x7f2628c5470a29 0x15c2894c538386 0x1d041a84c558a2a)) (q (w 0x291c3e74c578ea2 0x1c4c0fd4a478262 0x78450b4713942e 0x316e0f081fa98b3) (w 0xa44176822710d1 0x258c4e8827918b2 0x257427586e713e2 0x149c26d81c30dd2))) (q (q (w 0x2f7e5ef84ea98bb 0x123a62fcc5d03ed 0x133626684d50342 0x9e40fe87090521) (w 0x1972384c5fd0386 0xb9411a4c618c0e 0xc60188340846b 0x13da631c06318a5)) (q (w 0x1062632c4f91582 0x1540f64c6781da 0x180c1f28bc698d3 0xa341f94c6b8902) (w 0x1c1420a82a498db 0x87c11384ea98df 0x70c2fe8c5e98e3 0x1d0a62fc52703c2)))))) (q (q (q (q (q (w 0x21621a7c34f05ca 0x7040fe4c73864e 0x2e961a38ba498eb 0x1ee2618cc3100cd) (w 0x1a523dcc34d01ea 0x2c8c14f4c7781e6 0x31e638d89f11647 0x2b541fa80e71499)) (q (w 0x15c6154a4d87b2 0x257c4f88ba495ab 0x1d7c3ce8a949857 0x31ee0dd828e8f3b) (w 0xa4263ec99b0521 0x31f263fc1c30bfa 0xde2640c1c30bfa 0x9ec1484c83969a))) (q (q (w 0xc9c2368b58990b 0x71419784ec990f 0x78c1a687049913 0x1bd40ef868483c7) (w 0x22ee0f088ba9917 0x3052646c08502a1 0x18c1bc4c8f890a 0x324e07a86849923)) (q (w 0x143264ac1e70f71 0x7e264bc2430496 0x32660e184db0e22 0x13e24cfc327133d) (w 0x3543424c9b8c02 0x10c02581fa993b 0x1244ff4c9f86a2 0x10d41ec8a3f082e)))) (q (q (q (w 0x1c5bf87c512be 0x7c0e281fc9943 0xccc22d8b589947 0x1c0a5acc73b0726) (w 0x1aac3dd42b5856a 0x2a52104c55b0412 0x2c7440481ef0ad2 0x1aae59687ab0f6a)) (q (w 0x2b8639d833315c1 0x11fa596c45d0f75 0x281a37bc6f70eea 0x32962c387758c0e) (w 0x128a104c5590411 0x321c1a8477b8ef6 0xfc2653c7430726 0x155c61a4ca9865a))) (q (q (w 0x32ae0f0851b15da 0xa0e2e382b50505 0x12bc4e383b30cc1 0x7f411e81ea856b) (w 0x12c0fc49c783f2 0x26461818990995b 0x7aa657c1d70a31 0x2c5c0e681fb03fe)) (q (w 0x187c3dd4cb1938e 0x1b7c36c8cb08c3f 0x7e2658c6830d16 0x1b640f08c5b162e) (w 0x7ea659c68b046a 0xbe265ac1f9162e 0xdbc3a74cb78496 0x91c0fd4cb98042))))) (q (q (q (q (w 0xb5410587229977 0x2d4c16f8abe8417 0x7f411e89c08e47 0xf441bf4abf83f2) (w 0x152c41f4b538a96 0x1ac41e8819306fe 0x115c4e54cbd88ae 0x13844558a2f13d2)) (q (w 0xad618182b4997f 0xfdc1fa8467197d 0xf645bf87c71342 0x16ea65fc5f1086a) (w 0x32d2660c56b0a9a 0x1b6422e87bb0536 0x9c0fc4cc3863e 0x32e41a381e10e9e))) (q (q (w 0x331e1948c34998b 0x330a664c457031d 0xca466382e50d16 0x3b46628cb907b2) (w 0x22ca661c3990092 0x22ac4528cbd0cda 0x2e740768cc51986 0x1f3c37785f11142)) (q (w 0xd141cc832108ce 0x1f144af84170092 0x28fc1ec843516fe 0x20bc22b8992997b) (w 0x330c45588a51172 0x17c465e88a1173a 0x119c3e786ef000e 0x2dfc3e2895f082e)))) (q (q (q (w 0x264e51f83d9086a 0x22ac45c82b5105d 0xfd44c983f6997b 0x2dfc2f887c71342) (w 0x22c465f83d9086a 0x32fe0ee89c09327 0x28e2661c2af0f75 0x20bc1818b150b4e)) (q (w 0x190c2e888a1173a 0x22cc3108c1505c6 0x19e445b88b9101a 0x1f144af84670cde) (w 0x332e23a847316fe 0x264a60ec6211839 0x1f1c4d083f51996 0x10d41ec85f116fe))) (q (q (w 0x19b414c89229327 0x11bc23d8c349997 0x7c5a54ccd81a2 0x7c01181fc9697) (w 0x156c2ac87ba999f 0x156e2a589a48ab3 0x186432c866d0b01 0x334e191839299a3)) (q (w 0x334266ac2610de9 0x32d466381d9053a 0x1bbc1938323068e 0xb943da87df0f9e) (w 0x105c024868b0db2 0x10d45bf87c512be 0x251266bca3f07b2 0x86c1474cd98cce))))))) (q (q (q (q (q (q (w 0xbb46684cdb837a 0x33142808cc7040a 0x70c0de87b50e9e 0x9e4076858505ca) (w 0x1f3c34c86ef0e36 0x257c20b80490fbe 0xfdc1cc8a3f0f8a 0xf6421a85f107ea)) (q (w 0x33465bf87c71342 0x13c43f0822705a9 0x18643dd4cdd92ba 0xc9c1918cc7046e) (w 0x32c266fc0cd07b2 0x1602658c025064e 0x186c14f865903c2 0x338610282ed04fe))) (q (q (w 0x28bc671c457170d 0x22845ce882f09c2 0x1f144af88ab13d2 0x15345684ce596fe) (w 0x339e27f84fb09be 0x115c1e8854d06fd 0x105c1b78cd686ff 0x10d45bf87c512be)) (q (w 0x16c6594cd787b2 0x335c4528457149a 0x17c41f7802519ca 0x26843e786ef000e) (w 0x257c20b80490f8e 0xf6421a8b7f0f8a 0x228451f80b51162 0x29364c988ab13d2)))) (q (q (q (w 0x1240038ccd13fd 0x2dfc3e2895f082e 0x2d445883d9086a 0x5c3e849ff947e) (w 0x310c0a782fb0256 0x97c64782e3062e 0x740688ccf101a 0x29341f8846713fe)) (q (w 0x31c4508b9d105e 0x17c44c988ab13d2 0x1f3c377843507b2 0x1f144af87c71342) (w 0x89c2b3401d96fe 0x1f460e187d9051e 0x16144ffc1c119a1 0x19641208cba949b))) (q (q (w 0x1eec13d86f505ea 0x271c18f845d037a 0x1d3c65c8347198e 0x1a64377866d0fa2) (w 0xe643ef895d0f9e 0x26842f883f507ee 0xb943d586850f8e 0x105c02486830dbe)) (q (w 0x10d45bf87c512be 0x1c07b8a3f07b2 0x1f144af84170092 0x28fc1ec843516fe) (w 0x231414c88ca85eb 0x333e162866d1977 0x9f414a82930386 0x189c3e7869905ea))))) (q (q (q (q (w 0x10d42f883f508ce 0x23243e389a107b2 0x333c1474cd196fe 0x1a6466881c1065e) (w 0xfd423383f70f9e 0x26841ec84350be2 0x27fa667cb7f0f8e 0x333c13c85850ab2)) (q (w 0x1f1400383d90be2 0x27fe5bf87cf0d32 0x69c08e84571461 0x20243368b1c9463) (w 0x28c402d89c703fa 0x1f3c3778435065a 0x333e27087ab16fe 0xfc43ee8af90fc1))) (q (q (w 0x17c40e18ccf15f3 0x25744d0843507b2 0x333e3138b7f0f8e 0x3346409837f1041) (w 0x334417184851975 0x337c668c66d118a 0x34c1a285f10642 0x3396171880e99af)) (q (w 0xfc4233866d1976 0x17c41458cd71977 0x333c06987c71342 0x35434186df1192) (w 0x1240638ad9019a 0x2dfc3e2895f082e 0x28fc07383d9086a 0xdbc1a389c699af)))) (q (q (q (w 0x1bbc1908cd119d3 0x333c06983450f9e 0x33406a86830dbe 0x105c02480c715b2) (w 0x10d45bf87c512be 0x32ec51f80e707b2 0x39c2f88ccf19ae 0x34c06387c71342)) (q (w 0x35434186df15b2 0x1f144af84170092 0x28fc1ec843516fe 0x32ee00389ff019a) (w 0x7f4667c0a91861 0x896003821b044a 0x2182668c0070469 0x70c1988cd1064e))) (q (q (w 0xa4266bc2790be2 0x1bd404881bd044a 0x8d462c82f105da 0x1cec66f8333072a) (w 0x35434286a315b2 0x9e42ac8007019a 0x19b46704ceb87b2 0x9e40de850099c3)) (q (w 0xbec13a831699db 0x21ac41e85730ff6 0x18c30886430c02 0x78418f8cd10f76) (w 0x85c10d81fd03ee 0xa4416282d50c8a 0xfc42338ce119da 0x60c2ac8cd719d6)))))) (q (q (w 0x1c8465d8b9d04f2 0x2b6434287b50d9a 0x27fc06980d5019a 0x1c6c00385f1034e) (w 0x1f3c35286990dde 0x1f7c4f887c71342 0x1f144af84170092 0x28fc1ec843516fe)) (q (w 0xbd23fdc01d0c4e 0x70c197829504fa 0xf641fb87cf0d32 0x10d45bf87c71342) (w 0x9ff8be2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,67),(5,103364830945329),(6,1805979735667294212),(14,42039411532330553363296994818076868649),(20,126033025614159698469126149),(21,66498889919009148548333701),(24,125357748953225),(38,999917878961578119),(39,9076843046387410083975),(40,11437553330685045162015),(67,62870636648581770155008142),(68,389300641935207681905832873525591345864708),(69,9076870067985173766183),(71,47525377332655195840425673609642639366),(86,56221433915200870424887429),(87,1013431976446206112),(92,10404368998033204142103),(94,130869245464505973024653331),(95,140204712829085),(96,8781695141207319584934),(97,140203907596478),(98,116010960257179),(123,19949268407121976427069444),(151,123709823844560),(152,1693419987123503145),(153,1139548161054703789),(164,1139543212245352635),(166,4503239674595355770091976782954644),(182,549703109554269702298086293646),(196,88521222914078),(199,7969898750788869718161),(202,1148550408748392593),(207,88514310144016),(212,222108194734179),(213,4462664967283387205360403575185556),(214,132506252402848),(215,16175079639),(216,218259904036963),(229,10773348923201055662084),(230,10773348927599370608644),(232,11544076420),(233,15302230181),(234,15302172804),(241,108203325431501441642864647),(244,10847144907794660253702),(245,10847144912193109417990),(246,11678310534),(257,15101296856),(259,116561655931045),(260,1022659369311812125328492888082),(261,37480611392548597035008028),(264,9003074085041039106244),(274,221518342828355277054510710555201892733420410266238980),(276,130870204740245898366582796),(278,130304879992992),(280,11074117764),(282,30830265051111516765470724),(283,2028486098790218399601680219283477),(295,103365838430368),(299,9076843046387410583686),(300,2576128491667288936085707345477676),(301,77077212210581484134981782),(310,7933005263191206428817),(321,68629589608636693250689688603432738834),(322,66497856775238581375606917),(327,1387141674136010772),(331,1148550411701526704),(332,1139543212245614780),(339,127008023060627),(341,1396149423549374502),(346,140202833338518),(347,124826092160020613624643610),(348,386578382959300115001124426403822952415249),(349,123709958062288),(350,139104060465309),(351,13429788191944442740780),(352,8449581680390569533588),(353,9224394458436411547802),(364,103915527094429),(366,1139514621251829917),(370,1842008532686258180),(378,95044010452833327367440366225324671171681441873543172),(381,105014904504479),(382,140200551743650),(391,104466222547101),(397,9003056068993060733060),(399,224307217989731),(408,59488956659663841706005026728650768388),(409,11953940561512800755716),(410,11953940565911115702276),(423,25994561772653000066646020),(424,1468229558448218118),(425,1468229559387742214),(447,8892362091551220351172),(455,125908377215123),(457,1837526928123854914),(497,1022661787384852826866206785586),(505,12544200349672429617172),(509,1842030525603495980),(513,990910679573102740),(517,9335115471769868869780),(519,16980386005),(530,999917878962077846),(533,999917878962102422),(547,140202162692297),(559,102762974739760578751537172),(562,126035018123768025208995866),(581,9335115473968623485084),(614,9298172445126060310736),(615,1085498367650898096),(619,1085491219550249117),(622,8892362091552025682056),(631,17114472638),(637,1062977070777794724),(640,28318010464902690997973752619012672195767316824068),(645,108202919607636519910301769),(651,1071984270166769830),(653,13208364209366676987945),(656,107598678099293235598630948),(658,13208332683068834390054),(684,1860050424959746098),(685,9408924972109151125670),(691,13429788193594314162220),(692,1648386740367253550),(703,314470321470415540720478142508),(704,1648379043718676526),(705,1648386740300070958),(706,11363739315200122454036),(718,93091568209844249846513669),(743,1085493418707820745),(783,68629589687874528093920224303112470578),(802,139104060407996),(804,1148536666665402566),(807,1085494518890438791),(816,140203706269886),(817,1035914782559625239),(831,1751936540138848260),(832,3481897),(833,1769950938648330244),(834,1787965337157812228),(835,886396201694677381888801579044),(836,124824616379946375282081811),(837,1823994134176776196),(838,126035128849273411341033549),(839,3514711),(840,129660319644891343849947155),(841,2810167),(842,255044061096568090691153240086),(843,3514653),(844,3547445),(845,1337599329254555670),(850,3547409),(851,1751958533056086060),(852,1769972931565568044),(853,37272283756851479812272841955930672863664870400041),(855,3252501),(856,1085491220020011168),(857,954868135906754644),(859,3186971),(862,3350811),(863,2531613),(864,139104663568468),(865,3547421),(866,3514655),(867,3547423),(871,3350817),(873,3219749),(874,3252517),(875,7969961824276618707079),(877,3350821),(878,3186983),(880,3252519),(881,14905428604010761609222),(882,3350823),(885,2892073),(886,217903744076384856869003640854),(887,3547433),(888,1751958535203815490),(889,1769972933713297474),(890,1783483730447679532),(891,307041169819187842248815951900),(892,1819512527466643500),(893,36572293687334791633207316),(894,1824016129241743426),(895,33853833920188962826453008),(897,124826092304153396034289690),(898,13208413748962578186278),(900,257522055762161382530610438152),(901,10805313566),(904,4828598639107266825844091419660092787478790153),(905,257510268550943689210557939720),(909,3547447),(910,1085493419378811013),(913,631423777865780787002555490461),(914,3350845),(918,3350847),(919,1040449725517078678),(920,3187015),(922,2353017036080536666313911580565512),(923,107900356057288093106585673),(924,3318085),(926,3187055),(928,3252551),(932,3481929),(933,3514697),(934,15385134060406556999730),(935,247610980104290664207699984388),(936,1783483732595408962),(937,8892186430823780860064),(938,15053110685878018850874),(939,3219821),(943,89464348029142593159110694),(945,19275996696640531480412628307396861988),(947,13872496542762075234345),(950,89464680070535919931039782),(952,80273342496875),(953,9408924975959790567600),(954,1148557009174192350),(957,14757962765303624187934),(958,124804368744580),(961,103064505213886385210654752),(962,8301890613316504772758),(963,3514721),(964,80273342496808),(966,1026900988382969956),(967,900800198816596040),(968,954843394345042004),(970,102762273731957281459183645),(971,3481957),(972,107900909459610304393134148),(974,272378244514577812723161440294),(976,3481959),(979,1134987379439861884),(982,1143994578694602878),(985,1080944183911415920),(987,3481969),(988,7261949420530040947505289327067143),(989,15237560107816880586802),(990,963850593599782998),(991,80273342496822),(992,1035908187637710950),(993,1008886589873487968),(996,1148505326489878670),(1000,495510283129988032467235239601061212004372),(1001,702641815212294172),(1002,38386973832974677473402909),(1003,860282095217352758),(1004,881506399244266231986032812052),(1005,3416445),(1006,107598382910851808959569961),(1007,3383679),(1008,126034354072493372836585513),(1014,711654512695975969),(1018,1396198901304148006),(1021,42041399223332129928313383348517642281),(1027,1837528577726980162),(1028,4464598511229095051300),(1032,299616552156315041901262053417),(1044,287233222680611878381157646344),(1049,1148557009375502556),(1060,574473094970082794893888102536),(1062,1035953266741813289),(1064,15053020599040051159106),(1066,9335178535359395365021),(1067,1139543209560907938),(1068,107598235332395619655786537),(1070,126457259958377),(1072,344385862250435576388546536145825592418345),(1074,594282856124500891624589729940),(1076,886396201694690895436865437737),(1078,124825059259460919339827222),(1080,139102985756733),(1082,3791270980257251470388837298114027046350266374),(1084,257522057164172478927826354196),(1086,886458763716739078921877053478),(1088,139654890127481),(1092,9408979020803177160866),(1105,77078356178966320485540002),(1117,6937351638406536460087555696959510),(1129,69823657410009289765077124),(1133,954849442665644116),(1134,9408911461862038323398),(1135,1144039664711049316),(1142,1080989268317249641),(1194,103366958043230825345597513),(1195,1008923978503233625),(1196,12617996333166656921622),(1197,6383316631413488566420),(1198,3416421),(1199,3383639),(1200,2810185),(1201,3383607),(1202,140203706269907),(1203,66496823748563254385983628),(1204,12617996333166656643094),(1205,1396149973036736534),(1206,11437373172956055117855),(1207,1148557009039884501),(1208,102762974726247580644745236),(1209,122060287959175),(1210,140202162692255),(1211,83021986971678),(1212,126035202690291252641546290),(1213,123709488177302),(1214,73752444949314405024301189),(1215,1067421288924741684),(1216,8744711522236567945300),(1217,1139546511787262172),(1218,13208364209916567396422),(1219,119305065365576),(1220,119305065463880),(1221,119302649348148),(1222,1148557009576755388),(1223,119303454752808),(1224,1148557008704356511),(1225,299612925046751752641841537044),(1226,119303454752840),(1227,119303454769224),(1228,76171551115762207072157726),(1229,2548021),(1230,1040449725718405270),(1231,881448370657337257603008897060),(1232,3416405),(1233,76473561187228334476247236),(1234,9408924972660920205478),(1235,76473413554725096722243732),(1236,1144033610820223048),(1237,977367987001032734),(1238,1148557009576886460),(1239,119302649348150),(1240,8412724170455587283040),(1241,1013428677844213920),(1242,2150190453584585897409895756611588),(1243,1026930674324283433),(1244,8412422444125034258532),(1245,977366887489404956),(1246,8560320698775009566884),(1247,139104663273524),(1248,32039854976030800305569836),(1249,7933005284632488460420),(1250,3088693),(1251,6004321182859828938078344638955526),(1252,1144052852273913953),(1253,123709823844512),(1254,9335025395928627650708),(1255,88521222455326),(1256,3416373),(1257,80273342496888),(1258,139102986592444),(1259,12581201908815595192340),(1260,12581201904967103053844),(1261,2352977417163207235219136799080468),(1262,119305065381960),(1263,1144032512986611838),(1264,19275915559573569796066474858350149652),(1265,128150748948012475185659933),(1266,3514709),(1267,217903139613466041255649902612),(1268,10805313588),(1269,117658549485654),(1270,9261364524271848161428),(1271,8302007697010540576904),(1272,3383655),(1273,2941285),(1274,13171443699621292458022),(1275,1148541614534819999),(1276,1013428677374435488),(1277,36572293687334791498874900),(1278,711649014467035166),(1279,11602052057230630782175581106483934261770386219028),(1280,314468809833462620625018740780),(1281,107598124629397786098835497),(1282,11363716812595618291732),(1283,1148557009711120606),(1284,32039670540120758696329220),(1285,1143983582705688677),(1286,76171329727821077555200196),(1287,11363716799950899028004),(1288,262473514794747230434431090692),(1289,1139548160853319900),(1290,2793801),(1291,1396149973036736550),(1292,9335115476717939490980),(1293,12617996333166656921670),(1294,1085498367650955437),(1295,9298244511517265133776),(1296,11879637126),(1297,1148555905367113890),(1298,1544764912113598486),(1299,102762421323925919114084425),(1300,933441851864542824582573490196),(1301,1085498367650693201),(1302,67102393593621030745907350),(1303,1026930671908069428),(1304,564568665526176557875289694262),(1305,1144046255204147297),(1306,1139514620177006620),(1307,8560262138234817019975),(1308,1148557009711120574),(1309,1396146124611698710),(1310,89464237222577360865640456),(1311,4464580491881843695638),(1312,13909268418326325411862),(1313,1139529467276443805),(1314,287228385538451353318900097044),(1315,299612925305010652931699294244),(1316,9002984003701568995476),(1317,107598678076773038303895588),(1318,28135322780654267840272144803920242700582736175124),(1319,102763306749625409193877524),(1320,25390246441303524251942918),(1321,1697891148070535190),(1322,9076811512942943682758),(1323,287230502265566441726428758036),(1324,1148555360443572383),(1325,13208337187767704928294),(1326,1139548161053663293),(1327,841868139765813105796703485972),(1328,1085491220154351776),(1329,1013428677844271264),(1330,1085491219751690400),(1331,75564874335441879278280861),(1332,7969930299079226622021),(1333,93091568137790504300855325),(1334,1035937873579024425),(1335,12819161239),(1336,1139548160853319868),(1337,8855401035659521876039),(1338,1135017065783959624),(1339,1544768760739938326),(1340,139654889152566),(1341,138546586066984),(1342,139646366318705),(1343,138546988908657),(1344,9408911461310067622054),(1345,812122821762932697843544236040),(1346,8781690634858913120422),(1347,9408911461862038323366),(1348,628941852198629024707126280264),(1349,8892371100950437871782),(1350,812120101089506725772176728081),(1351,1080989263015518249),(1352,139654889152625),(1353,1080950779504418839),(1354,13208364209916567396390),(1355,117658348609669),(1356,14462814860124271362078),(1357,11437553330685045284895),(1358,812120101642945084477399400456),(1359,1148550411634221218),(1360,9298239956233342033961),(1361,8855391997672062066729),(1362,963886881912594521),(1363,232759024658503399257558917151),(1364,138549404885113),(1365,311992929976338370547667189790),(1366,131949784932404),(1367,1013428674152357981),(1368,139100905914530),(1369,138546988916788),(1370,102763306749625409194074141),(1371,9076870068535266418886),(1372,103366958002694580072947734),(1373,73752444949314401467441285),(1374,103366958029716727928602697),(1375,402911936814928741834822407311412628324360),(1376,13221855397),(1377,1080973869852729385),(1378,1134993975838171159),(1379,9261364533069014925476),(1380,125358553636981),(1381,77078097798411661318832287),(1382,9298185943824139460677),(1383,1616822506151526422),(1384,1035937871297044532),(1385,122407650373614628820762655),(1386,9076770979996205637767),(1387,1080990362527146085),(1388,15089819494550180372486),(1389,15301812341),(1390,9298185943824139755625),(1391,9003002017000365129797),(1392,37272083048782234036719169912654464485657114329092),(1393,139646366318689),(1394,812122821762973238486863740936),(1395,307042983687456031321362907180),(1396,1148557009710989502),(1397,9261373529272213880982),(1398,1396163716931960851),(1399,1648386740300070951),(1400,1026909232437641232),(1401,1396149973036482579),(1402,626470203840285489743847989396),(1403,125351909728297),(1404,38094356418408053957462773665579789966089516392489),(1405,105011816611870),(1406,108202698242201285109932073),(1407,7969930299079092404359),(1408,1148536666665402569),(1409,11437229051169969717255),(1410,1148521270884958367),(1411,19949194611137382822494212),(1412,38085074311364760144543774),(1413,9003002018649834405909),(1414,125357748953229),(1415,972895730300870806),(1416,1080990362527146057),(1417,77078356151944719969517730),(1418,1148521270884950173),(1419,10773348927599706152964),(1420,881448370804924729784841445381),(1421,1396185707433091110),(1422,13429788193594314162225),(1423,119311306784854),(1424,13134604256868827963428),(1425,886458763716739087169086742566),(1426,1396146124343336982),(1427,11437229051170506792998),(1428,113944726882929256767471638),(1429,13208337187768711176199),(1430,124825870961239459784966194),(1431,2454421654342791547857312418152470),(1432,9298163434072474353694),(1433,1396220891536703526),(1434,11732696752056516853790),(1435,9408924972660920287408),(1436,107598678076773038438522948),(1437,107598678058756989990314020),(1438,86321663099000),(1439,1148550411634589886),(1440,1144031963700273247),(1441,107602773289988398068310052),(1442,881451091183166767881649496100),(1443,108312969494662),(1444,7220847338972502162500218111107108),(1445,10920940888539839766533),(1446,3088713),(1447,1144011620587798544),(1448,1085494518219006097),(1449,72846304040972138493558980),(1450,138554572218465),(1451,9076798001594171441302),(1452,4549814823795215719099587043558220884894826500),(1453,9408947495606255190178),(1454,31133566412661804285370376),(1455,126035128849273411609174061),(1456,42041825443648048303734247538453610658),(1457,72846304000439192561197192),(1458,846844682090604492249562013718),(1459,9261373541367982907558),(1460,2941239),(1461,132503634845858),(1462,70125667490465569496432773),(1463,881448370804924729788667142221),(1464,574473094970082794893887996036),(1465,8560262142083443769477),(1466,70126110225840185393356998),(1467,113944505517494023846510599),(1468,9408965512754818957487),(1469,140204712960173),(1470,107599010100150317097787465),(1471,1693419987324821589),(1472,11437445226701466550279),(1473,77078097884011393944461510),(1474,102265185853591),(1475,1013428676904353951),(1476,139654083846184),(1477,131949784932392),(1478,232751467765222564116929134614),(1479,77078356160951919157158050),(1480,881448370657337264749968695332),(1481,129661574212671980068962324),(1482,138546988916776),(1483,1080989263015518248),(1484,905312595342336132),(1485,9076770979996205899926),(1486,103367622112502831582208031),(1487,138546519089249),(1488,8389402664),(1489,1144052852139696225),(1490,7261949420530040988041536411869222),(1491,1080930438069428264),(1492,19275712713191590220782850872883535901),(1493,9003074085041173471396),(1494,9076770979996407218326),(1495,1085498367919128657),(1496,139654889152609),(1497,67102393589116880758653070),(1498,124523196739434889154707464),(1499,1139540463198052540),(1500,8892393620598513279152),(1501,5801001907481576369783034735730710),(1502,102762421346446116274118676),(1503,8892344075504450085024),(1504,1144037459044016224),(1505,126035018222850514941829173),(1506,3088695),(1507,9003002018649834406021),(1508,123709958095064),(1509,11363716799950899027988),(1510,15101296853),(1511,299610809094503501972048855069),(1512,1080987064260829280),(1513,140203706007711),(1514,140203907334303),(1515,1080987064395047008),(1516,1013430876397371487),(1517,2352977417163207235222985291218964),(1518,8892375597402300121224),(1519,2353026940507877404979661744947236),(1520,8892344075504718184593),(1521,140203706007647),(1522,9076870068535266394313),(1523,1148545463832297673),(1524,1013431976445870225),(1525,9408852906269580984477),(1526,1148555360108077278),(1527,2924853),(1528,1108004270019068054),(1529,1076479072627376278),(1530,1693419987324829749),(1531,11474370266987869519910),(1532,1013430876867469472),(1533,1697887299444195350),(1534,1135030259923492960),(1535,8523368657784919343254),(1536,1031442526463664276),(1537,140203706294462),(1538,140203907621054),(1539,1148557009174192318),(1540,1148557009375518910),(1541,963880279541031001),(1542,140200484135007),(1543,631423777755100336306609701014),(1544,623995532539942390582289334420),(1545,215421516141055859897210675204),(1546,139104060407965),(1547,9408852905719624155286),(1548,1148544913069760722),(1549,1139548161054572701),(1550,1148557008570122397),(1551,1032535084037082625523725967380),(1552,1337635617567998040),(1553,999917878961758343),(1554,1076484020899610784),(1555,262463237744553761983627837444),(1556,76473561187228334476247204),(1557,1022569908321500267456127115302),(1558,1026938368556441637),(1559,60487094653075555714904357878188310569),(1560,21763099804354644795244548),(1561,139102651064477),(1562,32039854976030797620887556),(1563,93091900318791571029073940),(1564,113945317250806005604073494),(1565,1400686012351184984),(1566,76473450466229846036521136),(1567,93091568209844249846685716),(1568,103367622112502831381028934),(1569,8744747577974843482260),(1570,119687567288493311217205314),(1571,2150158272886515635618181416009732),(1572,990909029500354708),(1573,120960574890117),(1574,74357719596934552016502918),(1575,73753182904656193365115080),(1576,74357830308926942525276326),(1577,89464348029142593159110664),(1578,9076870068535266394247),(1579,262474119257657037749152661510),(1580,11437445230550093045801),(1581,89464348038150891925479432),(1582,735374771010397199157640470569),(1583,38387195256937462955900969),(1584,1148555359906750654),(1585,732891939054826197901231071249),(1586,9003074085041039229100),(1587,103366625961301253300871187),(1588,11678310551),(1589,9335065929974877429893),(1590,841827035254919523731119710245),(1591,59489240657964740403864085509127462950),(1592,107598678058756990325727277),(1593,881444743842984925567394422825),(1594,89464347812967061796225029),(1595,255044061096568090691153240095),(1596,1072180899449401205105204060198),(1597,1387199398966370324),(1598,11474397264393022095396),(1599,11363649245956354228265),(1600,11474329710398611537961),(1601,113945095817806883876028424),(1602,11363716799951167463460),(1603,841837009926021082789779775561),(1604,881448370657337264749968433157),(1605,17613609726801645310645872814238875652),(1606,544750443145489832144886956164),(1607,139104060448925),(1608,812120101089506725772310945809),(1609,119989097627488584571437060),(1610,886468435123296014099766763527),(1611,13208337187768711503919),(1612,4828598669015099560052797649971023293461110822),(1613,9335115478367811158180),(1614,119989023840511190087385094),(1615,807226369962101595873919500329),(1616,2454429081982990357641964999057412),(1617,89464348029139843910115333),(1618,1148557009375518942),(1619,37272083048782234036724125601931213729542600933382),(1620,841834289289484093616735010893),(1621,3992255357787822697985852849814041360613818372),(1622,89464347894028006462652423),(1623,9076843046387410583591),(1624,221502997038869363188993178239546867693645252847009798),(1625,27038940065496938839723485459910326853522205753348),(1626,6004316231099598000573751083728900),(1627,11732696745459447185438),(1628,247610980067397176060280905734),(1630,675609219781001246),(1631,2150190460838804996972862335426599),(1632,9335137994715271078064),(1633,124825870961233410457559090),(1634,27038940069584979865303311522569000223425096204294),(1635,2150158272886626334098674671566854),(1636,8301940144115641647249),(1637,626466879146707596921726247008),(1638,262471398990050404457284517894),(1639,3033010249321970167507165673436066461463396356),(1640,3763460089243790000132),(1641,123314344715806502852010050),(1642,119687567112827634096349201),(1644,138546988916843),(1645,11363433067126389547028),(1646,4650135511410809942930290646451962952886288412),(1647,309054892186277237209020881590771383074555415610171398),(1648,7748786734400132038424795334238249),(1649,123708548317343),(1650,139100904931356),(1651,4949504701725015985580203731116084),(1652,402943173672822258811090086770538495377414),(1653,93411162435994257180481230265525750304083299790525820217171767418945200627718),(1654,28318010464902690997973752619123339149410692022276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c65dc2c51995 0x1a640e082f504fa 0x17c41fa84670f9e 0x1f1c4d083d9086a) (w 0x24844ff891d16fe 0x32ec14742f58c4e 0x1a644ff891d05ea 0x119c49086270f9e)) (q (w 0xf6421a85f107ea 0x29345bf87c71342 0x2dfc3e78699000e 0x70c67642f59242) (w 0x33441b4845893ff 0x7dc02d81e1023a 0xa4416a821b03fa 0x230c13c8ce113fe))) (q (q (w 0x1a143da819b0e42 0x3540668ad91032 0x248417a80c701a6 0xfac313801d0ff6) (w 0x39c003840d0be2 0x1f3c34c86ef0e36 0x257c20b80490fbe 0xf6421a8b7f0f8a)) (q (w 0xbd6559801d947e 0xb523fdc667119d 0x18643a84cbb88de 0x1f3c34c8a4c8c33) (w 0x24c02c4a4d96fe 0x544095807d0f4e 0xfc44008467029e 0x784668836f00c6)))) (q (q (q (w 0x7f40fb805b03ae 0x20940d382d50436 0xb143338927108a 0x1c8467089ff0522) (w 0x35456c86850f6a 0x3b452680c701a6 0x33643fd8b9d04f2 0xd14024801d05ea)) (q (w 0x26844af87df082e 0x39c38d86ef0d32 0x28fc3e787c70f8a 0x10d41ec85f116fe) (w 0x1b844e3401d800e 0x1f60fc86f5197e 0x72049c9551421 0x91c2d1401d8cde))) (q (q (w 0x2372123c26303f6 0xbd62a3858709be 0x9ec37c82470cf9 0x117423687bb057e) (w 0xd1c663836b0352 0x70c0de8cb90e9e 0x1bbc3e283d90be2 0x2dfc3e587b70f9e)) (q (w 0x1fac3d5868b0732 0x4f40b346e185ca 0xb5412282430282 0x31c42d0876d0df2) (w 0x18cc3a787d90fa2 0xa3c67485cb04f6 0x1c8436f86e1052a 0x1a14341868b0f56))))) (q (q (q (q (w 0x1bbc00380f705ca 0x25743e786990d8e 0x26841fa83f70732 0x105c02485f10f8e) (w 0x10d45bf87c512be 0x2342121ca3f07b2 0x231430086430c42 0xb1431986e1919e)) (q (w 0x9f414a82930386 0x1c7c65d47df88ce 0x336c11e86a700fa 0x7e40fe827b0c66) (w 0x7040108295051e 0x1241cc80070486 0x1f144af84170fbe 0x1f1c4d083f507ee))) (q (q (w 0x1bbc34c83d9086a 0x17c451f8b7f0f9e 0xe6437b42439192 0xd1c37e81a88d4f) (w 0x18b43dd8a110fbf 0x187a3fdc3990d4e 0x264a30fc7df0dfa 0x1ac2121c01d0486)) (q (w 0x151c4d24801833a 0x7d42d149a5927a 0xe5c102837b0b06 0x19f423f8755073e) (w 0x8dc3dd862908ba 0x1ddc06983d9068e 0xa2c1f787eb0f6a 0xf6423c8ae083eb)))) (q (q (q (w 0x26e64dc881a8c53 0x29363108ce50c85 0x26e446888cf0c02 0x7d4570c6290cfa) (w 0x34c06384350be2 0x1d2c3e389a10f8a 0x2dfc3e587b70f9a 0x1c56c87eb01aa)) (q (w 0x98c37a4b9d88ce 0xe7c15f426784ce 0x2bbc0ff85a31977 0x19f413381f703d6) (w 0x11e42368750997f 0x9ec661829088db 0x271c1b8846d197e 0x1a141ec8347046e))) (q (q (w 0x2b643f587b50f56 0x33406a86830dbe 0x32fe1328cd486e3 0x2684069843515c1) (w 0x35456c87eb0f8e 0x1edc5ce837108ce 0x1f3c37786990f96 0x17c40038b7f0f8a)) (q (w 0x18044c64371818e 0xb1432288ce95c3 0x13c43f0855d0c6a 0xfbc46483710386) (w 0x1f1c4ae85f108ce 0x206a1b8c04916fe 0x20725cec91d090a 0x13fc0dc84df05ba)))))) (q (q (q (q (q (w 0x332e300856b14e2 0x13ee2b5854d09f5 0x19f415f82470de9 0x1d443dd86150c3a) (w 0xdbc1b582370646 0xafe14581bd07b2 0x230a668ca311239 0x257c20b834506fe)) (q (w 0x26841f883210f8a 0x10d42f883d90f8e 0x16c66888bd1196 0x26d4286824103f6) (w 0x18dc30b85c30dea 0x1f3c37780e70cfa 0x232434289f10fb6 0xfc43a782350736))) (q (q (w 0x1242f887c71342 0x257c20b8007147e 0xf6421a8b7f0f8a 0x1bd42be85a28483) (w 0x1214407437f84ce 0x233c3008a4d1186 0x90433989b9149b 0x6f414682bf11a2)) (q (w 0x1edc3e786ef018e 0x35406686850f96 0x12456c87eb0f56 0x105c1b883f1000e) (w 0x268451f87c512be 0x17c41ec8b7f0f8e 0x334606988c9086a 0x232412082c91369)))) (q (q (q (w 0x1c51f8049046a 0x2dfc3e2895f082e 0x335633e83d9086a 0x7dc66a82cf0451) (w 0x33a43a7839d0736 0x1f3c37786830dbe 0x1f144af84170092 0x26841f88007147e)) (q (w 0x17c41ec8b7f0f8e 0x30c2114c67d086a 0x335416481f9197e 0x33a446486850482) (w 0xfc400386830dbe 0x1242f887c71342 0x1f144af8417147e 0x1f3c37783d9086a))) (q (q (w 0x906114867d16fe 0x4a417b8187011d 0x90410081ff04ca 0x1ca407b86c70452) (w 0x1a1436686b90d46 0x1b7c674874f0716 0x1243e786ef0d06 0x28fc3e2895f082e)) (q (w 0x2dfc3e389a107e2 0x1c21a85f107b2 0x23c3398a4c811f 0x31c66888d1118a) (w 0x3540248ad90fd6 0x105c1b88007019a 0x2dfc51f87c512be 0x23e069843507b2))))) (q (q (q (q (w 0x7f402d8a311185 0x70c27087cf0dde 0xdc41f8808f0453 0x39c2f887c71342) (w 0x1f144af8417018e 0x28fc1ec843516fe 0x7e2120c01d0486 0x1bd465f823d1862)) (q (w 0x3212132c0070d0a 0x2d7c13286b98592 0x33406a867d0482 0x1fac3e786990dde) (w 0x2324003804915b2 0xfc404783270386 0x1f144af841706e2 0x268400e8243147e))) (q (q (w 0x17c41ec8b7f0f8e 0x8a41f84241886a 0xf645bf87c71342 0x28fc07384350be2) (w 0x271a114c243018e 0x168413485211862 0x70c19382410452 0x1b7c1b883f1011e)) (q (w 0x257c20b80490d06 0x1f1437789a112ba 0x2dfc51f87cf0f8e 0xf642f880d5019a) (w 0x90c00e8007086a 0xd1c1b78cb0811f 0x185c16586368453 0x23e04788a08483)))) (q (q (q (w 0x7da121cccf03f5 0xb2e00389b504ca 0x59a121c0070485 0x30c4125824d02f2) (w 0x8d44da81fb152a 0x1c34286f5024a 0xe4c37281ea86e3 0x6a459646e5868e)) (q (w 0xfdc0e18399198e 0x156421a858507ea 0xd1c2f883d904f2 0x285c0f8837a9463) (w 0xfdc1cc874e949b 0x70c0fa4a9587ea 0x1174157875483eb 0xaac3038cae965b))) (q (q (w 0x33742a98953127a 0x136411b84e110c2 0x7d41488b2d0f76 0xfbc236867d0b32) (w 0x1c6c3e38007086a 0x1f343a587cf0d32 0x15641a287cb0f6e 0xf645bf87c504f2)) (q (w 0xda439087eb0be2 0x1bd20fac0d3068e 0x1eec0ec821b055e 0x6a40fc81fd0522) (w 0xfc4513836f057e 0x10d41a38a3103ea 0x26843e786990dde 0x15643e587b70f8e))))))) (q (q (q (q (q (q (w 0xf645bf87c504f2 0x1eac34586850be2 0x7d600382e50fd6 0x17c42c281c31529) (w 0x134c25789aa857f 0x2b824d5c1a7023a 0x26ac43389271562 0x26a40d3811c9463)) (q (w 0xedc51849a99252 0x1c002837f0476 0x249c60e88189463 0x141c2d183b71356) (w 0x26a451882b30f76 0x9e42ac8c5b00b6 0x26ae62c81bd0386 0x115c4dd82e311ed))) (q (q (w 0x26ee0d3811d062e 0x13442578a351089 0x69c4dd83170236 0x64417183169463) (w 0x28d641d89271032 0xc5c4a982e3104d 0x97c51a81a71462 0x31641748cbb1356)) (q (w 0x18a433e89b9046a 0x1edc377871b08ce 0x1f1413c85590f96 0x1fac3d586850be2) (w 0xafc06980c705ca 0x1a643e389a103ea 0x10d40038b7f0f9e 0x18a60de81c307b2)))) (q (q (q (w 0x69c4dd811b1395 0x18f427f49ab946a 0x63c5504a318c02 0x26ac5188ac511ee) (w 0x69c4dd83170236 0x90c26c825f146a 0x81415980910f76 0x19f42cc89b906fe)) (q (w 0xb943f5855901ce 0x1a1436681830d46 0x120c7c2e9000e 0x170c30b850d0496) (w 0x78462c818f0c6e 0xe541cd839d046a 0x18a41f883210e9e 0x6ec0e181bd051a))) (q (q (w 0x1bbc38d80f301ce 0x1edc4f887db0d4a 0x1f1413c85590f96 0xafc06980c70be2) (w 0x1a643e389a103ea 0x3b407a8b7f0f9e 0x63e1ec8435000e 0xafe155826703ed)) (q (w 0xafc1bfc1e10469 0xb943f586850cfa 0x1eec16581a8857f 0xafc31582c9059e) (w 0x1c34582790ab2 0x211457a8804857f 0x254c57a88268c53 0x18ae18b86290606))))) (q (q (q (q (w 0x1a8e42284851009 0xc0c4a98485104d 0xc0c41d49ab8d46 0xc5c31589ab1252) (w 0x138c2d1825f0e16 0xb542cc82af0f76 0x18ae27082c50cfa 0xafc4d5c3310469)) (q (w 0x1c0fa818f0522 0x1bbc38d80f501da 0x9e44f887cf0d32 0x17c41ec8b7f0f8a) (w 0x3540e08584831f 0xe5c1598a4c83eb 0xfbc22e847f0eaa 0x7ea15fc0d30eee))) (q (q (w 0x140ec8a17047e 0xdbc19183930c3a 0xf640de82bf07e2 0xdbc0fe42bf84f2) (w 0x2cb416a83f10436 0xf6415f8291055e 0xfc215fc0d304f2 0xafc236861519a6)) (q (w 0x9e42ac82370f76 0x24215fc72107b2 0xaac13242498492 0x8fc37a445d8436) (w 0x1a640fa818e8c2b 0x339a0c7cb7f0f9e 0xd144d286010ad6 0x22bc3038a58934b)))) (q (q (q (w 0x146a4dcc8ab105e 0xb943da82350ad2 0xa7c15987ba9377 0xa7c15881449463) (w 0x29465f827f0556 0x8d465981e11862 0x1a141f7874f073a 0x39c65e42b1800e)) (q (w 0x257c20b818f01e6 0x2dfc00e8a3f0f8a 0x23e21a83d9011e 0x187a0c7c2d7056d) (w 0x331c372827d040a 0x1c464832307b2 0x3b42ac8cc685af 0x1c1ec82d704f2))) (q (q (w 0x232a16bc3230092 0x1b9646288cf1996 0x187437a823b03b2 0x19e434287bb0c22) (w 0xfd405a82370516 0x6f416b839108d2 0xdbc0fd81fd0376 0x1c2f883210652)) (q (w 0x26843ca87cf0dde 0x10d420b80490f8e 0x1f144af8955147e 0x251216bc3d916fe) (w 0x251c40f892d183a 0x119c51acad910a2 0x17c416b83f107ee 0x1f1c4d08795000e)))))) (q (q (q (q (q (w 0x257c20b8a3f0092 0xf6421a8b7f0f8a 0x187c661829285af 0xf643ef8cc704fa) (w 0x156413c88c88c3f 0x2b6430f83f6949b 0xf64234847110a2 0x184411d86e4952b)) (q (w 0xa2c0be87bb04d6 0x271c07b81bb037a 0x2d434187010dbe 0x187465f426b800e) (w 0x9e407987bb0302 0x1314365867904d6 0xc8c66386830d0a 0x8dc190836f06d6))) (q (q (w 0xfd41f880b501aa 0x17c416b8a4d152a 0x1f3c34c86ef000e 0x26843ca87cd0f0e) (w 0x10d420b80490f8e 0x1f144af8955147e 0x9ae33a83d916fe 0xb5e3a78cb918e9)) (q (w 0x15643dd80930351 0x6f439282d5055e 0xa4c14a873b0e72 0x257c001827d0666) (w 0x8f4464807c8007 0x336c14a81f904f6 0x32e416b81c103ea 0x17c41f780030e9e)))) (q (q (q (w 0x1f3c34c86ef000e 0x1243e389a10f2a 0x2dfc3e2895f082e 0x9ac51f83d9086a) (w 0xfda001c47108d2 0x17c42338003146a 0x1f1c4d08795000e 0x1f144af84170092)) (q (w 0x28fc1ec843516fe 0x29c417188128007 0x2314465807d89f6 0xa2c3dd8611158a) (w 0x7ec0fe85090376 0x3dc0a9817d1862 0x1bbc3e280070be2 0x1f1c4d087950f9e))) (q (q (w 0x1241ec843516fe 0x24e33c80d5016a 0x2dac09684b702dd 0x20f416bc2e3062e) (w 0x24d4435892f1036 0x9dc1298bd28dcb 0x2a4c41082e3062e 0x1c063108b7b00fa)) (q (w 0x1c0447c84fb1299 0xe0a27dc0e70dca 0x252c499854d0792 0x2840dd84fb11ee) (w 0x60402d81f705d2 0x3cc62d81e118b2 0x1f3c377871b0126 0x1b3419083450f2a))))) (q (q (q (q (w 0x5dc33c82350d0a 0x3543a78395098a 0x1f144af84170092 0x28fc1fa80b504d6) (w 0x1f1c4d083f1000e 0x1e1c21a85f107b2 0x23c0018b7f0f9a 0x33945384093803a)) (q (w 0x234446286211196 0x1e5407b8153158a 0x10d45bf87c71342 0x1c0633c800707b2) (w 0x252c499854d052d 0x6ec27d895311ee 0xba405080a503f2 0x3cc0f08c590302))) (q (q (w 0x5dc049825f0e02 0xe5411a84c50cf2 0xc84342874f0d9a 0xfd41f880b501aa) (w 0x1c6c00385f10006 0x1f343c387cf0dde 0x1243e389a10f2a 0x2dfc3e2895f082e)) (q (w 0x9ac51f83d9086a 0x23c33a801d011e 0x22dc41988b28007 0x19e4049c8b9115a) (w 0x23c23984670006 0xe5426240a5803a 0x8a407b874f02f6 0x12401280b5000e)))) (q (q (q (w 0x22b44d288b28303 0x47401781d08453 0x22e407380c70452 0x331c30e86f5042e) (w 0xa6c0bb85590f76 0x32d426281d703b2 0xdac1918459063e 0xfac1b4895506de)) (q (w 0xc8425d801d081a 0x1a2c36c868505ca 0x6040248007016a 0x257c20b80251942) (w 0x1f1c4d083f10f8a 0x1f343c385f107b2 0x28fc5bf87cf0dde 0x23c0018993014a))) (q (q (w 0x5fc6184229886a 0x1d3c1ca8cb3098a 0x19d4114426b800e 0x32840c0826b0cf2) (w 0xfc420b80250092 0x1bbc4d0895f0f0e 0x1f1c3e287cd016a 0x17c45bf8a3f0f9e)) (q (w 0x264c047843507b2 0xb52001c0a50006 0x9f413d86850e42 0xa3c239832f044e) (w 0xfd41fb87d9052a 0x17c40e18795000e 0x89c33c8566814b 0x11c41f787dd0fc2)))))))) (q (q (q (q (q (q (q (w 0x2940038ad90f56 0x257c20b8a3f0092 0x1f3c34c89a10f8a 0x1f1c4ae83d9086a) (w 0x1aac4e3418196fe 0x163432e422783fa 0x2142e8801305fa 0x33940cd814b0c82)) (q (w 0x233c310880f1196 0xbdc0b3811f11a2 0x157410b820103fe 0xd440518809185e) (w 0x30c4050817d098a 0x1b1c37780f7044e 0x1ca43d587430386 0x12434186df0d0a))) (q (q (w 0xc0c6044085800e 0x21413c89aa8143 0x1f343c389f1003a 0x1c56c80c70f2a) (w 0x12405280d5019a 0x1f144af8417147e 0x25743e786ef0d32 0xfc41968a270386)) (q (w 0x1f1c4d0808f0302 0x10d42f883d916fe 0x19d404786790006 0x2e40c74085811e) (w 0x1c940f580f3053a 0x1e943d586b70dba 0x8f40248b1d15ce 0x170c26d8679043a)))) (q (q (q (w 0x322458c81f90b96 0x328400f80231946 0x17c4234847108ea 0x2144c98003011e) (w 0x25743e786ef147e 0x1f144af84170f8e 0x28e1ec843516fe 0xdc403c8c710289)) (q (w 0xa0c09287bb0c3a 0xe4c1e184db0d56 0x8240bd84c506a2 0x3434589f101ee) (w 0x124172875b0e86 0x28441740a5800e 0x22dc050c8af1166 0x328405280f31172))) (q (q (w 0x289c1f8832f065a 0x257c20b80a31342 0x1f1c4ae87cd0f0e 0x1f3c37786c70d86) (w 0x2dfc3e28993016a 0x740478003010a 0x28fc2f883d9086a 0x1f241d886608173)) (q (w 0x47c45c882f0606 0x92c14f85c70e06 0x146c0f089bb0af2 0x29407980b91956) (w 0x1bbc38d80e7003a 0x25743e786c30d8e 0x289c3e6878713e2 0xcbc650832d011e))))) (q (q (q (q (w 0x1f1c4d080a307e2 0x105c02480030be2 0x10d45bf87c512be 0x28fc05a800707b2) (w 0x23c33c80851326 0x232a001c08f0cea 0x187a00ec6211426 0x7446240858692)) (q (w 0xb1463d8a18811f 0x207a051c56b0532 0x331a052c921090a 0x2b6205cc3230692) (w 0x2e41c9841b01e2 0x49606683d90646 0x4920b3c457177d 0x12144004125893e))) (q (q (w 0x63e0c988048303 0x22f446181670302 0x8060218cac83d7 0xe4c56c80f10836) (w 0x7ac104c3d9093e 0x12440038327065a 0x2be2113c0d30386 0x232a114c95d1342)) (q (w 0x2c841ec8229044e 0x231a113c95d0386 0x311434281e3194a 0x10d41ec8229065a) (w 0x2c843e289f10922 0x2dfc3e3895d0386 0x17c411388cb0be2 0x1bbc3e38007086a)))) (q (q (q (w 0x2dfc3e2895f0f9e 0x7e2113c0cd01aa 0x80420d80470082 0x8a61e584d28403) (w 0x32a20f5c32303d5 0x231211ec3931676 0x744a6426b8146 0x24d200ec94b125e)) (q (w 0x7446780a3011e 0xfd41fb84670642 0x33944d6401d87b2 0x231446886010ad6) (w 0x7446588cf01a6 0x233c13588ca803b 0xfd41fb84670642 0x23146728298811f))) (q (q (w 0xaf4595881c8147 0x6ec27f84d909be 0x2e456c841b0402 0x18042b583931422) (w 0xf640518b9d014a 0x33406a80d3000e 0x119c1f881eb0642 0x232c06983d90146)) (q (w 0x128424e808f119e 0x12441ec801d092e 0x1ea200ec9f112be 0xcbc13e87d10d0a) (w 0xfd41fb82951676 0x89c467408f8386 0x70c100808f11a2 0x1f14377801d12be)))))) (q (q (q (q (q (w 0x1f1c4d0895d0006 0x1c5bf87cf0d32 0x28e2f883d9086a 0x2b64051849d0479) (w 0x70c5908201011e 0x10d41ec85f1003a 0x1a643778003000e 0x1f1c4ae89a10f9e)) (q (w 0x765bf87c512be 0x106a019c0330461 0x2844172808501e2 0xa3c14981c104fa) (w 0x23e1c9895f07b2 0x188446286010c85 0x23c16286e08147 0x23e1cc8467000e))) (q (q (w 0x9f413d89b50a19 0x231c0e081bd0b96 0x181c2bc828f0526 0x28c5748661058a) (w 0x12440038afb11a2 0x119c4f8808f119e 0xf641fa83f708be 0x1214051408f9192)) (q (w 0x230c4688ce5101e 0x19e404780d3119e 0x1f1400184350be2 0x1f1c4d087cf0d32) (w 0xa3a047c01d16fe 0x23a051c1bd059a 0xb92047c01d0cda 0xa54197880704fa)))) (q (q (q (w 0x70c1fa83f70fb2 0xb2a052c00707b2 0x1eec2b081eb84f6 0xe4c26d880908c2) (w 0x82407b841b046a 0x3545908327065a 0x25740528ad9019a 0x17c434c87c71342)) (q (w 0x257c0e18201000e 0x2dfc3e786ef0f8a 0x11fa113c3d9086a 0xfc459d845b188a) (w 0x2b643428777044e 0x29406980d5019a 0x23c0e18b210402 0x10d41ec85f1003a))) (q (q (w 0x1a643778003000e 0x1f1c4ae89a10f9e 0x765bf87c512be 0x30d4047c0ed0d21) (w 0x15640fa87cd027a 0xa4c22f8b770f8a 0xfd41fb839904f2 0x26841ec84350be2)) (q (w 0x2dfc3e786990f8e 0x8c6076841a844f 0x31145088685010a 0xe6411386a7092e) (w 0x26841fa83f708be 0x1a640fa895f0f8e 0x17c43e285590f9e 0x10d45bf827916ee))))) (q (q (q (q (w 0xdfc151408587b2 0x3cc092841b044f 0x8f6066827907b2 0x3164288824b0ad1) (w 0x1eec11b81a903c2 0x27c41c5846116b2 0x1ed41ec82790ab2 0xa0e3bf84a284d7)) (q (w 0x198449a860109f9 0xa743308952853b 0xbe415582910376 0x144417485790afa) (w 0x140c0f08c590aa2 0xda411b84d90352 0x9ac5ac87bb0b32 0x1244141838b08c2))) (q (q (w 0x1cac3458ad913e2 0x8f419080cd001a 0x257c1ec82790ab2 0xbb430d82b68353) (w 0x9e40de828d0a02 0x316432b8510853b 0x24411242ab83c2 0x1eec15782d503fe)) (q (w 0xa440ffc2ab063e 0xe4c1918395053a 0x6a4675849d024e 0x27c44af823d0306) (w 0x34c1ec82790ab2 0x19fc38f86c915b2 0x1a0c350800d0d76 0xdfa0d4c007019a)))) (q (q (q (w 0x3cc20d82a3057e 0x9e44af83d90506 0xa0e066868515b2 0xa840f0865507c5) (w 0xdcc0ff42b78546 0xa7414882b7082a 0xa0c2508183024e 0xfc422d847f072e)) (q (w 0x1a94377871b0352 0x1d2c4f887c71342 0x17c43e285590f9a 0x1b2456c877701a6) (w 0x3435d867f0e3e 0x21406686830d42 0x1f3c34c81f50006 0x10d45bf827916ee))) (q (q (w 0x49e003801d07b2 0x1b920d4c415044d 0x20f449a8af10606 0x25344c8893883ff) (w 0x39c0ff807d1526 0x7fe2c38c6080fb 0x252c562893d0606 0x29c2d1807d12a6)) (q (w 0x285c0dd81f103de 0xacc2c180910522 0x18443aa8205055e 0x1ed413c831f0f76) (w 0x92c33c856880fb 0x1f40f08c590a22 0xe6c1ce81a90836 0xfc41908323072a))))))) (q (q (q (q (q (q (w 0x125c2498c4510a2 0x1ed435081270932 0x33456c86830d0a 0x1244003808501a6) (w 0x2684352871b0006 0x1edc4f8895f0f8e 0x1f3c34c81f50f96 0x2ddc2f887c50ab2)) (q (w 0xf6421a8b7f04f2 0x894315407d803a 0x19fc36481830e3e 0x1c2c3144085800e) (w 0x29e181883b0d46 0x190c40e8485123d 0x188432f85d10c0e 0x2b1422b89f6824f))) (q (q (w 0x29c0938927159a 0x9a40fe805b1352 0x166404283b70782 0x76457780910cfa) (w 0x70c19884e107b2 0x1a8416289f104f2 0x1c193832d0d06 0x11743af408581ce)) (q (w 0x21420d40918386 0x257c24880070352 0x2443f587b50eb6 0xf6413c8559064e) (w 0x9e42ac895f047a 0x2b6406980c707b2 0x11fa042c007019a 0xe4a048cb3b08b6)))) (q (q (q (w 0xfc41968085093a 0xf6413c85590122 0x2b643bb80d30386 0x21446544085800e) (w 0x2b643428085188a 0x70c2c28291019a 0x7d42ac8b7700fa 0xf642f8801d04f2)) (q (w 0x1f140018007086a 0x1a9434c86ef0e36 0x1f1c4ae89a10f9e 0x765bf87cb0f6e) (w 0x9f417288c90725 0x15fc288407d800e 0x1de407581dd0946 0x1bcc4e082e50362))) (q (q (w 0x1eec20d83930ea2 0x6f4164862d0ff6 0x156414a8293010b 0x11cc55a89f100fa) (w 0xfdc22f83f508f2 0x1f1c3e2895f1342 0x1c5bf87cf0d32 0x1f62f883d9086a)) (q (w 0x7ec13182610789 0x17c3ac81db06f2 0x284437989c10692 0x1c13d88c90123) (w 0x242053c201037a 0x29c2ac82930592 0x1d2c03e8201037a 0xfd423c84730f9a))))) (q (q (q (q (w 0x257c4d083f708be 0x1bbc34c87c70f8a 0x10d40038b7f0f9e 0x2afa03ec5f107b2) (w 0xa3c13d82cf1192 0x1f40e08021052a 0xfd41fb845f08f2 0x1a6437780070be2)) (q (w 0x1f1c4d084350f9e 0x106a03ec3d916fe 0x8243a780f719d2 0xfbc31b85550736) (w 0x1a0c36f82890b8e 0x3541ec828b0402 0x11b2048c007019a 0x3541ec82010d0a))) (q (q (w 0x2324053c007019a 0x17c4145809107e2 0x257c3ed87cf0dde 0x1f1c4d084350f8a) (w 0x24603e83d916fe 0x2e411b84610f75 0x1c09280f70836 0x156406680d512be)) (q (w 0x15b427f412787b2 0x196c3eb85d10bba 0x26d428685790cc2 0x59a0c1c007046a) (w 0x161c62841a98336 0x231c0edc60709be 0x77600381d7136a 0x230c45e819f02cd)))) (q (q (q (w 0x5740ee8243197e 0x232c0c1841b02aa 0x18442e1861711a2 0x6f414686370ce6) (w 0x1c34284910376 0x554054415d918a 0x7dc033841b048a 0xb2c13289c706a2)) (q (w 0xa4416482cf0df2 0x1a7434584a302ba 0x1c34186df0cfe 0xe541cd839d0cea) (w 0x199c09383330716 0x2b6439d87430efe 0x1a9434c86ef000e 0x27c44af87db0f9e))) (q (q (w 0x1f1c4d08435156a 0x2442ac80cd01aa 0x17c41ec8b7f0f8a 0x19e03e83ef0642) (w 0x17442e98afb0cbd 0x13642ae88d109fe 0x127c23087bb0c6e 0x2a624883d90be2)) (q (w 0x284437981251531 0x257c2ac800701aa 0x6a445e412787b2 0x19cc465880f1186) (w 0x231405481270646 0x268455a87db0922 0x199c0dd83210f8e 0x1bbc4af8201051a)))))) (q (q (q (q (q (w 0xfbc03384350f9e 0xf645bf87c50122 0xc00e807d0be2 0xe4a033c01d0cea) (w 0xdda054c00715b2 0x58a093c34900be 0x4a4130823f030e 0x6c43dd86171382)) (q (w 0x12c1a6804503f6 0x257c078841b0086 0x1c1c986cf0d7a 0x199c25141298ab2) (w 0x11b437987790252 0x1b1c3778007086a 0x2dfc3e285590f9e 0x116c23985f107b2))) (q (q (w 0x29c0de80a908f2 0x19c1f8845b08f2 0x1f406680910ab2 0x1f3c37780030be2) (w 0x7455a87c512be 0x2dfc3e389a1086a 0x15940f5406787b2 0x8d426d88090f76)) (q (w 0x3dc51384610836 0x33410480a70152 0x2c8410080a501aa 0x17c403381c30d1a) (w 0xc003843507b2 0x26843e786990dde 0x1f144af87c712ba 0x212033c01d16fe)))) (q (q (q (w 0x117c149847308f2 0x257c1fa83f70b0a 0x1f1c4d08ab513e2 0x15643e7869903ea) (w 0x9e45bb85f10f8a 0x1f61ec843516fe 0x11b2042c1e10a21 0x1a142f887c50ab2)) (q (w 0x9e45bb807d019a 0x7d400383d9086a 0x2465bf87cf0d32 0x268438d867304d5) (w 0x1a640fa80cd0d16 0x1f456c86670f9e 0x1f1413c843516ee 0x2dfc3e385f107b2))) (q (q (w 0x1dfc33a84a2814b 0x2441f8823d014a 0x1c03e8ad90cce 0x744af871b0006) (w 0x1a640fa87c71342 0x17c43e285590f9e 0x10d45bf827916ee 0x285a03ec06707b2)) (q (w 0x1be40ec875f047e 0x33416482cf0d16 0x1f40e185850522 0x9e40fa855916ee) (w 0x1bbc34c801d00ce 0x2dfc3e787c50e36 0x1c21a83d90be2 0x22c2033c8a1003b))))) (q (q (q (q (w 0x3ac348407d803a 0x88c0fe40918242 0x32d4023841a814b 0x284436c834900be) (w 0xfd2000c0010dfa 0x1f1c4d08047897a 0xd3464f40a796fe 0x49c0788b170836)) (q (w 0x32c0688ccd0402 0x1bcc37b86d90e7e 0x2a61f783d90dfa 0x3ae24f80011869) (w 0x24207bc0cb1999 0x212048c0eb0502 0x19844578ad10af2 0x188452c83030c0e))) (q (q (w 0x1f7c32a87ba8253 0x3b4140841b0542 0x4a445c839305ca 0xca43538091105e) (w 0x45e48457114a 0x124400388ab1162 0x257c3e786ef0e36 0x117c3e687c513e2)) (q (w 0xfd41fb839908ce 0x26841ec84350be2 0x13da000cb7f0f8e 0x3b457940918a8e) (w 0x55601081f88253 0x57657682e5004e 0x22ca000c001116d 0x22b445c88af03b6)))) (q (q (q (w 0x9405c82348307 0x67e00f837a830f 0x203445280cb0171 0x190c5e482e308ae) (w 0x115c05741a99162 0x32c05c88a503bb 0x22c40d48485101a 0x11ec171880c8353)) (q (w 0xfc423380a90c86 0x27a430086210352 0x22ac45888ad1172 0x3cc20d800707b2) (w 0x257c3e6874b07b2 0x1bbc3e389a10f8a 0x17c421a8b7f0f9e 0x124400084a1093e))) (q (q (w 0x10c65a40a9916e 0x106a0f5c1df0353 0x1a0c07a81df0352 0x7841a841a98da6) (w 0x1ccc0f5815d0e62 0xe445ac83330db6 0x2ccc33041ef8716 0x21428785790b96)) (q (w 0x2942d1420583c2 0x2bbc37a818304ce 0x32d413f81d703b2 0x19fc18f86d10f76) (w 0xdac1b782e50d0a 0xe4423081ef0692 0x6a43bc87af0946 0x2964af800707b2))))))))) (q (q (q (q (q (q (q (w 0xba45748607115d 0x9424880a50252 0x7bc3bd40a59172 0xd3455c8aed001a) (w 0xf6420a80a503c2 0x296012895f000e 0x734110821f0289 0x614050826703ee)) (q (w 0x9fc14d8cb500c6 0x1184231874f0f76 0x1b4425183910716 0x19fc3658779063e) (w 0x304c0d482e50d0a 0x106c10280b501ea 0x124400383d9014a 0x941f789f112be))) (q (q (w 0x137c04840a19172 0x25fc45986010123 0x1bfa052c8ad115e 0x1b545928cbf0432) (w 0x8040f58c9f04fe 0x1cfc0c380b916ee 0x1bbc38d83d90352 0x943e2895f0f9e)) (q (w 0x19b419080a4828b 0x22e431089b8814b 0x19c001801d0152 0x91c17c41858c4e) (w 0x1dfc13f801f0e5a 0xa8c583839f072e 0x333455584a3054a 0x81457687b9082a)))) (q (q (q (w 0x22c4049818503c2 0x2841f8846708b6 0x10d42f883d91172 0x1bbc38d8491000e) (w 0x1f1c4d087cf0d86 0x1edc3e289f112be 0x40548b7f0f96 0xc00e862700ce)) (q (w 0x6161cb819e8143 0x2c1a0c3c27f0f75 0x49c07b86f7030a 0x194c0944185800e) (w 0x2f2422b88a5030a 0xfc423388ab1162 0x124421a85f107b2 0x1f1c4d087cf0e36))) (q (q (w 0x45bf87cd0e96 0x1274313801d00ce 0x32fa0c2c0030142 0x1a1461881f31636) (w 0x2940c2419f800e 0x2960508627003a 0x19b40c2c1671165 0x27a41c98323114a)) (q (w 0x1c0ae88ab1162 0x127400e86ef0922 0x1f3c38d80030142 0x27c405281e10f72) (w 0x19c5bf87c512be 0x22c407b40a1886a 0x2841f88b4b160e 0x2940f08aed0f72))))) (q (q (q (q (w 0x10d42f883d90002 0x1c6c003801d0006 0x1f1c4d087cf0dde 0x2dfc3e289f112be) (w 0x28c2050c62700ce 0x264445740a584fe 0x1eea0e6c82f1172 0x740e641eb966a)) (q (w 0x28424b84990922 0x92c14f41f38006 0x21428785690b96 0x924121420983c2) (w 0x82420a82b1054a 0xe74618817f0cf2 0x1b0c1c983950646 0x124c24b84990d4a))) (q (q (w 0x1ed458380030142 0xf640d486a102ba 0x1ee433f86d1196a 0x10d43e2895f13e2) (w 0x74003871b15da 0x1f3c377802503c2 0x212104c06716fe 0x8241c68557198a)) (q (w 0x7cc0f08aed0f72 0x1bbc38d8007086a 0x1f144f8895f0f9e 0x35a0f9c06716fe) (w 0xfc2104caed1696 0x17c41ec81f3097a 0x2dfc3e389a1086a 0xf6402380030142)))) (q (q (q (w 0x1f1c4d084350be2 0x11e00180a116fe 0x4a2050c27f1985 0xb940ec80b703d6) (w 0x2de396802502ba 0x740f5c675116d 0xd4420d41f3808e 0x4ec09f81628433)) (q (w 0x21dc0ed886e82c7 0x87e0da886b1106 0x2cfa110cbe10fe1 0x22bc45982238606) (w 0x74339882f1172 0x22dc33380030922 0x2a2112c047003a 0xc0f982250ce6))) (q (q (w 0x60a113c01d00ce 0x89c0a28aed03ae 0x128424f841b1162 0x10d41ec822501e6) (w 0x1c6c003801d0006 0x2dfc3e2895f0f9e 0x11e445b414580ce 0x2acc22d80071556)) (q (w 0x7cc023801d0006 0x1f1c4d0814507e2 0x10d42f883d916fe 0x75c3398182844b) (w 0x61e30b81868307 0x11b435781830411 0x89425080a908fa 0x1c6c0f98007003a)))))) (q (q (q (q (q (w 0x5141f887cf0dde 0x19c5bf87c71342 0xc21a85f107b2 0x812054c01d1162) (w 0x7bc25141458922 0x1de40f98145068e 0xfc400186670352 0x1bbc5a58b0708fa)) (q (w 0x27c43dc801d000e 0x78457687c512be 0x19c3e7871b0152 0xf645bf87c71342) (w 0x90a0a2c4350be2 0xe740ab81610562 0xa9455c841b072a 0xc1ec80f301d6))) (q (q (w 0x2d2c58386a50d86 0x1ee400e80070dde 0x10d43e2895f13e2 0x1f3c38d81e115da) (w 0x51445c415796fe 0x11f433383f102ae 0x2bb43dc8b4b160e 0x17c41ec806703c2)) (q (w 0x2a4003801d086a 0x26843e786ef0e36 0x1f144f8895f0f8e 0x22dc00e88b116fe) (w 0x4a2023c047003a 0x2a6140808f02b6 0x22c400180071555 0x2a40754145803a)))) (q (q (q (w 0x115c4528329028a 0x22ac45889e909a2 0xfdc22f846708f2 0x1bbc4d0895f07ea) (w 0x1f1c3e287cd0e36 0x19d40338b7f0f9e 0x7421a85f107b2 0x11c0018491000e)) (q (w 0x19c05380008153 0x10d42f883d90152 0x29e023801d0006 0x403340a98cce) (w 0x11c05384970152 0x327a000c01d0006 0x3c40b1841b047e 0x1d04342808d03c6))) (q (q (w 0x11e3a88aab1382 0x23651789e90309 0x2dfc3e389a107e2 0xf6433a86731156) (w 0x124400e84350be2 0x29e00084e10006 0xfd44d087c716fd 0x3ae4f482208153)) (q (w 0xedc269819b1019 0x106c62b80eb151a 0x10d41ec8009016a 0xc22d8491000e) (w 0x1d2c3e2895f08f2 0x136c33988cb0f9a 0x25741f7862f09d2 0x11f44558b7f0f8e))))) (q (q (q (q (w 0x4053846708e6 0x1ab205ac5f1003a 0x2d4078c0d70de2 0x1c2f8862f1632) (w 0x257423c800308b6 0x29c23e8b7f0f8e 0x23205ac01d0002 0x1244046c8ab0ce6)) (q (w 0x2d41fb81458006 0x2dfc3e389a107b2 0x7427080a708e6 0x22c400085f1086a) (w 0xaa431b40a7803a 0x1cb405b82f909c6 0x329c24f8461093a 0x4a40ec81e118ae))) (q (q (w 0x1f14003800915da 0x1f6c3e786ef0e36 0xfc451383f50d1a 0x29c09887c71342) (w 0x10d42f883d90002 0x18540fd40b58006 0x10c13f82a5037e 0x1abc5bb81df0402)) (q (w 0x106c05a80d7160e 0xfd41f8832f1826 0x1c00e85f107b2 0x26843e786ef0e36) (w 0x4c43e2895f0f8e 0x2d60008435014e 0x28044e082eb1555 0x2dc0df8b44816f)))) (q (q (q (w 0x7640f08c57064e 0x3b457681290836 0x1c2f883d90012 0x1a344ae87cf0e36) (w 0x4c43e2895f0f8e 0x11cc0008435014e 0x51206bc00308b6 0x2d400e84e108e6)) (q (w 0x18bc27841458002 0x1f1c0a280b512ba 0x17c421a80010262 0x55c01180f082af) (w 0x116c06b814507ee 0xc2f883d9016a 0x1a344d08007003a 0x421a81310f8e))) (q (q (w 0x1bd40ec8a46816b 0x15940c380d784ca 0x1f3c37787c509c6 0x3c600386850262) (w 0x4c43e786ef01ad 0x18da06bc0070d0a 0x13ac06b85c305a6 0x1bbc10080f10482)) (q (w 0x1f1c3ed895d0f9e 0x35e09887c512be 0x1384248801d0119 0x1a14001868d188a) (w 0x293c06580d1000e 0x4c43e389a107e2 0x17c421a80b508fa 0x2c22046c00107b2))))))) (q (q (q (q (q (q (w 0x19d45928047093e 0x171c021863703f6 0x2ddc0ef841b054a 0x61c333808d01ea) (w 0x35c0df84e509ce 0x289c1f880cb01a2 0xf6405a847d149e 0x1c6c00380030be2)) (q (w 0x26843e786c70dde 0x257c3e3868d0fb6 0x29c09887c513e2 0x744588001086a) (w 0x3b46558218808f 0x8fc37c408d8012 0x9fc15281bf193e 0x77c10081e30836))) (q (q (w 0x23434280f516ee 0x124c62286fd0e82 0x257c3e786ef0e36 0x23609887c513e2) (w 0x1274053c1cd116d 0x106c0f08c57093e 0xf6400480ed15da 0x262488007086a)) (q (w 0x7840528cb718dd 0x29c4f884db0a36 0x12442f883d9014f 0x4c43e7871b0f8a) (w 0x127c3a840b5886a 0xcb40038729016a 0x127c39380b48197 0x327c11f80b70d52)))) (q (q (q (w 0x106c13f82a5037e 0x2ddc0ef820103c6 0x32c3a0868501ea 0x23400489f10dde) (w 0xfc41968007065e 0x17c43e389a1144e 0x1c6c3e2895f07b2 0x421a81310f9e)) (q (w 0xc00e804700ce 0x6fc1788258811b 0x77c100827f054a 0x1d4434280f516ee) (w 0xcb4004808d093a 0x257c51383f1065e 0x1f1438d86ef1342 0x19c09887cf0f8e))) (q (q (w 0xc21a85f107b2 0x11c0008007003a 0x214439680a68013 0x17c41ec8499092e) (w 0x11c2488007003a 0x1c6c3e280030012 0x10d403381310f9e 0x3dc1fb40678002)) (q (w 0x20341718af4811b 0x297c07580c701ee 0x22945178127151a 0x2f242698457076e) (w 0x1c2f881a7116e 0x268427080030922 0x4c43e6874b0f8e 0x19c4558001086a))))) (q (q (q (q (w 0x74023800908ce 0x178c32d400180fa 0x2613c8b768007 0x226200ec00114f5) (w 0x289c339888b02ce 0x227444887c71342 0x421a83d916fe 0x7600e870b0922)) (q (w 0x221a023c00915b1 0xfd41c98ad90012 0x2dfc3e389a10d1a 0x17c41ec889d110a) (w 0x127c0038001086a 0x63c40c401d803a 0x16a427b40678312 0x163c16c8b050b4e))) (q (q (w 0x1c8c33085d10bba 0x59c445407d8606 0x20b424c81251122 0x212c003849100fa) (w 0x34c405819b0642 0xfc44428b8b00fb 0x1f144d0895f07ea 0x22744498b7f0f8e)) (q (w 0x10d42f883d9113e 0x22da00ec01d0002 0x19cc3d340a78ce6 0x2d600c8013002e) (w 0x2de3e7871b12d9 0x6400980170f7d 0xe4c56c88848197 0x22544c2832d069a)))) (q (q (q (w 0x27c4303857907e2 0x1f1457486611342 0x20b45bf83030f8e 0x421a85f107b2) (w 0x124c24c80070922 0x17c41ec80a9003a 0x77444540a9886a 0x69c3e389a1144e)) (q (w 0x10d41ec889116fe 0x2a624880a90002 0x1f4068c6791131 0x257c1fa83f1110a) (w 0x2dfc3e387c51342 0x10d42f883d91126 0x263203ec0a90002 0x34c40582e3090a))) (q (q (w 0x1f1c4d083f5110a 0x224c4488b7f0c02 0x421a85f107b2 0x227c00e80a900fa) (w 0x136c275401d8002 0x26c0b6817280fb 0xf64023409b81fe 0x14240f44047886a)) (q (w 0x35e1a4841a8153 0xc1433083b302e5 0xc1c12d40eb842a 0x3de2bc866081e3) (w 0x35a075c0f101d5 0x273c40540d781ea 0x49e25e801c824b 0x22120a2c55f09e1)))))) (q (q (q (q (q (w 0x3843e141578002 0x4448415b81b6 0x1dfc56c83f682c3 0x116c55584a30732) (w 0x10d400485f102c7 0x5b63e389a107b2 0x49e00081271121 0x58a0c1c001110d)) (q (w 0x26841bd83730086 0x58e3e6874b0f8e 0x58c1f786330525 0x1b8a0b1c7cf0d32) (w 0x2b4c1518ab905de 0x222c0b180f312da 0x13442698457076e 0x2425d84670002))) (q (q (w 0x1f3c38d827907b2 0x10d430787c512be 0x1c0d384790be2 0x124400e81570306) (w 0x2a43dd4163824e 0x11c34187550dbe 0xe641fb80d5019a 0xa8c20d82ef05d6)) (q (w 0x5b4079896d0dee 0x7422d800102c6 0xf6400481270976 0x1f3c38d800704f2) (w 0x1f144af87c71342 0x17c421a81830c1e 0x13940e5404782ae 0x19fc3aa86d10f76)))) (q (q (q (w 0x4f4166808f05ca 0xa4c1fb8027058e 0x11c069847d0b0a 0x1f143e686991342) (w 0x9e400387cf0f8e 0x55c0c1860f0012 0x421a85f107b2 0x196a00ec01d08b6)) (q (w 0x23e1d480478756 0x2a657483af1471 0x22143ca82d71015 0x19d433c889d1132) (w 0xc0c425843507b2 0x3cc4d0882d0322 0x2dfc51f87c701ce 0x49e00e81830002))) (q (q (w 0x232095c12b0299 0x10d42f883d90172 0x49c0b0408d88de 0x3cc15a882c8173) (w 0x40c18a3f01ce 0x227a00ec0b9003a 0x4aa00ec01d0002 0x7c1bb40b981f6)) (q (w 0x2e2093c32907ee 0x311a05cc193090a 0x2684093412b8652 0x49e3e6874b0f8e) (w 0x232a09ec31f12f1 0xb9409e414d8cda 0x4f619483270256 0x12140158c431919))))) (q (q (q (w 0x64422b8cc9191e 0xe5c1c9416185c6 0x4ac093837305ca 0x1d3a093c7cd0e96) (w 0xa541cc802709ca 0x1ac4448402787ee 0x34c44581251132 0x42338127004e)) (q (w 0x268434c80070012 0x1274337866d1536 0x1f1c1ec864d0e9a 0x194c15084150252) (w 0x1f3c38d8279003a 0x17c421a81830c1e 0x584448402782ae 0x222c405882d113a))) (q (w 0xfd409580c701a6 0xa84073802707e2 0x424e86530252 0x1c1ec800904f2) (w 0x1c6c54d87c71342 0x17c421a860f0f9e 0x19bc333818302ae 0x27803a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,1148553160883462366),(2,28317776298909169624835092882556359134184931999748),(3,67),(4,113944505517494023846535175),(5,103364830945329),(6,1805979735667294212),(14,4649124500410815144021),(19,4464589504579193462869),(20,126033025614159698469126149),(21,66498889919009148548333701),(24,125357748953225),(25,1351821),(35,1148555360443547847),(38,999917878961578119),(39,9076843046387410083975),(40,11437553330685045162015),(51,88517128732700),(62,107598678076773038438522916),(66,108202919607636518030991401),(67,62870636648581770155008142),(68,389300641935207681905832873525591345864708),(69,9076870067985173766183),(70,3791291398029953091947922503852494398293164038),(71,140204511772871),(72,9003096605238333579460),(73,8117134914162489327668),(77,8191075032089064784007),(80,124825870961233410457559095),(81,11363433064927097757716),(82,1022632168480830263775751233574),(83,138546586198068),(84,140204713099454),(86,56221433915200870424887429),(87,1013431976446206112),(90,138549404835953),(91,13909236878833135034399),(92,626465670146839781278420730003),(94,130869245464505973024653331),(95,140204712829085),(96,8781695141207319584934),(97,140203907596478),(98,116010960257179),(101,1335350),(104,131949516300328),(107,103366404595866019775832071),(117,77077212129509544016732310),(120,9408839372927153725590),(123,140202632265839),(148,1396163717401862163),(149,262470492295717240676047536134),(151,123709823844560),(152,1693419987123503145),(153,1139548161054703789),(158,38091802678165396591528874817921968071301222514694),(162,881451091183207301929778053156),(164,1139543212245352635),(166,131949919150134),(170,89464347885020807342358533),(171,544992735355641908),(173,1008892638194090080),(174,556753465871342752221904209435695251767302),(179,1085491220154228896),(192,1139543211977023645),(193,544992735355641910),(202,1148550408748392593),(207,421971238626510478211339006128324262019076),(213,4462664967283387205360403575185556),(214,132506252402848),(215,16175079639),(216,218259904036963),(232,11544076420),(233,15302230181),(234,15302172804),(237,1148550411634647206),(241,108203325431501441642864647),(245,138546586066996),(246,11678310534),(250,93091752605228492617228293),(255,1148555360108077246),(256,6937316976387446558908281954533383),(257,15101296856),(259,116561655931045),(261,37480611392548597035008028),(264,9003074085041039106244),(271,734156016010969188),(273,1148550411634589855),(276,1085491220154384544),(278,130304879992992),(280,103366404595866019574505491),(295,103365838430368),(299,9076843046387410583686),(307,14610330271413866733609),(310,7933005263191206428817),(322,66497856775238581375606917),(327,1387141674136010772),(331,1148550411701526704),(332,1139543212245614780),(339,127008023060627),(341,59489240672820323180530519413730222121),(346,140202833338518),(347,4605659275829549640216967652776869103631933462),(348,386578382959300115001124426403822952415249),(349,123709958062288),(350,139104060465309),(352,8449581680390569533588),(353,9224394458436411547802),(364,103915527094429),(366,1139514621251829917),(370,1842008532686258180),(378,1148550411634647238),(381,105014904504479),(382,140200551743650),(391,104466222547101),(397,9003056068993060733060),(399,224307217989731),(408,59488956659663841706005026728650768388),(410,11953940565911115702276),(423,25994561772653000066646020),(425,1468229559387742214),(455,125908377215123),(457,1837526928123854914),(505,12544200349672429617172),(509,1842030525603495980),(513,990910679573102740),(517,9335115471769868869780),(519,16980386005),(530,999917878962077846),(533,999917878962102422),(547,140202162692297),(562,126035018123768025208995866),(581,9335115473968623485084),(614,9298172445126060310736),(615,1085498367650898096),(619,1085491219550249117),(622,8892362091552025682056),(631,17114472638),(645,108202919607636519910301769),(651,1071984270166769830),(653,13208364209366676987945),(656,107598678099293235598630948),(658,13208332683068834390054),(685,9408924972109151125670),(691,13429788193594314162220),(692,1648386740367253550),(704,1648379043718676526),(706,11363739315200122454036),(718,93091568209844249846513669),(743,1085493418707820745),(780,14610393331157720203330),(802,139104060407996),(804,1148536666665402566),(807,1085494518890438791),(816,140203706269886),(817,1035914782559625239),(831,1751936540138848260),(832,3481897),(833,1769950938648330244),(834,1787965337157812228),(835,886396201694677381888801579044),(836,124824616379946375282081811),(837,1823994134176776196),(839,3514711),(841,2810167),(842,255044061096568090691153240086),(843,3514653),(844,3547445),(845,1337599329254555670),(852,1769972931565568044),(856,1085491220020011168),(857,954868135906754644),(860,11363757363134139375652),(863,2531613),(864,139104663568468),(866,3514655),(875,7969961824276618707079),(885,2892073),(886,217903744076384856869003640854),(887,3547433),(890,1783483730447679532),(892,1819512527466643500),(893,36572293687334791633207316),(895,33853833920188962826453008),(898,13208413748962578186278),(900,257522055762161382530610438152),(901,10805313566),(904,4828598639107266825844091419660092787478790153),(905,257510268550943689210557939720),(909,3547447),(910,1085493419378811013),(913,631423777865780787002555490461),(919,1040449725517078678),(922,2353017036080536666313911580565512),(923,107900356057288093106585673),(926,3187055),(932,3481929),(933,3514697),(936,1783483732595408962),(937,8892186430823780860064),(939,3219821),(943,89464348029142593159110694),(945,19275996696640531480412628307396861988),(947,13872496542762075234345),(950,89464680070535919931039782),(952,80273342496875),(953,9408924975959790567600),(954,1148557009174192350),(958,124804368744580),(961,103064505213886385210654752),(962,8301890613316504772758),(963,3514721),(964,80273342496808),(966,1026900988382969956),(967,900800198816596040),(968,954843394345042004),(970,102762273731957281459183645),(971,3481957),(972,107900909459610304393134148),(974,272378244514577812723161440294),(976,3481959),(979,1134987379439861884),(982,1143994578694602878),(985,1080944183911415920),(989,15237560107816880586802),(990,963850593599782998),(991,80273342496822),(992,1035908187637710950),(993,1008886589873487968),(1001,702641815212294172),(1002,38386973832974677473402909),(1004,881506399244266231986032812052),(1006,107598382910851808959569961),(1008,126034354072493372836585513),(1014,711654512695975969),(1018,1396198901304148006),(1024,1085491220020011165),(1028,4464598511229095051300),(1032,299616552156315041901262053417),(1044,287233222680611878381157646344),(1049,1148557009375502556),(1060,574473094970082794893888102536),(1062,1035953266741813289),(1064,15053020599040051159106),(1066,9335178535359395365021),(1067,1139543209560907938),(1068,107598235332395619655786537),(1070,126457259958377),(1072,344385862250435576388546536145825592418345),(1074,594282856124500891624589729940),(1076,886396201694690895436865437737),(1078,124825059259460919339827222),(1080,139102985756733),(1082,3791270980257251470388837298114027046350266374),(1084,257522057164172478927826354196),(1086,886458763716739078921877053478),(1088,139654890127481),(1092,9408979020803177160866),(1105,77078356178966320485540002),(1117,6937351638406536460087555696959510),(1129,69823657410009289765077124),(1133,954849442665644116),(1134,9408911461862038323398),(1135,1144039664711049316),(1142,1080989268317249641),(1195,1008923978503233625),(1196,12617996333166656921622),(1197,6383316631413488566420),(1198,3416421),(1199,3383639),(1200,2810185),(1201,3383607),(1202,140203706269907),(1203,66496823748563254385983628),(1204,12617996333166656643094),(1205,1396149973036736534),(1206,11437373172956055117855),(1207,1148557009039884501),(1208,102762974726247580644745236),(1209,122060287959175),(1210,140202162692255),(1211,83021986971678),(1213,123709488177302),(1214,73752444949314405024301189),(1215,1067421288924741684),(1216,8744711522236567945300),(1217,1139546511787262172),(1219,119305065365576),(1220,119305065463880),(1221,119302649348148),(1222,1148557009576755388),(1223,119303454752808),(1226,119303454752840),(1227,119303454769224),(1228,76171551115762207072157726),(1229,2548021),(1230,1040449725718405270),(1231,881448370657337257603008897060),(1232,3416405),(1233,76473561187228334476247236),(1235,76473413554725096722243732),(1238,1148557009576886460),(1239,119302649348150),(1240,8412724170455587283040),(1241,1013428677844213920),(1243,1026930674324283433),(1246,8560320698775009566884),(1247,139104663273524),(1248,32039854976030800305569836),(1249,7933005284632488460420),(1250,3088693),(1252,1144052852273913953),(1253,123709823844512),(1254,9335025395928627650708),(1256,3416373),(1257,80273342496888),(1258,139102986592444),(1259,12581201908815595192340),(1260,12581201904967103053844),(1261,2352977417163207235219136799080468),(1262,119305065381960),(1263,1144032512986611838),(1264,19275915559573569796066474858350149652),(1265,128150748948012475185659933),(1266,3514709),(1267,217903139613466041255649902612),(1268,10805313588),(1269,117658549485654),(1270,9261364524271848161428),(1271,8302007697010540576904),(1272,3383655),(1273,2941285),(1274,13171443699621292458022),(1275,1148541614534819999),(1276,1013428677374435488),(1277,36572293687334791498874900),(1278,711649014467035166),(1279,3456788386828252150479121295447848218536230916),(1281,107598124629397786098835497),(1282,11363716812595618291732),(1283,1148557009711120606),(1284,32039670540120758696329220),(1285,1143983582705688677),(1286,76171329727821077555200196),(1287,11363716799950899028004),(1289,1139548160853319900),(1290,2793801),(1291,1396149973036736550),(1293,12617996333166656921670),(1294,1085498367650955437),(1295,9298244511517265133776),(1296,11879637126),(1297,1148555905367113890),(1298,1544764912113598486),(1299,102762421323925919114084425),(1300,933441851864542824582573490196),(1301,1085498367650693201),(1302,67102393593621030745907350),(1305,1144046255204147297),(1307,8560262138234817019975),(1309,1396146124611698710),(1310,89464237222577360865640456),(1311,4464580491881843695638),(1312,13909268418326325411862),(1313,1139529467276443805),(1314,287228385538451353318900097044),(1316,9002984003701568995476),(1317,107598678076773038303895588),(1320,25390246441303524251942918),(1321,1697891148070535190),(1322,9076811512942943682758),(1323,287230502265566441726428758036),(1324,1148555360443572383),(1325,13208337187767704928294),(1326,1139548161053663293),(1328,1085491220154351776),(1329,1013428677844271264),(1330,1085491219751690400),(1331,75564874335441879278280861),(1332,7969930299079226622021),(1333,93091568137790504300855325),(1334,1035937873579024425),(1335,12819161239),(1336,1139548160853319868),(1337,8855401035659521876039),(1338,1135017065783959624),(1339,1544768760739938326),(1340,139654889152566),(1342,139646366318705),(1343,138546988908657),(1344,9408911461310067622054),(1345,812122821762932697843544236040),(1346,8781690634858913120422),(1347,9408911461862038323366),(1348,628941852198629024707126280264),(1349,8892371100950437871782),(1350,812120101089506725772176728081),(1351,1080989263015518249),(1352,139654889152625),(1353,1080950779504418839),(1355,117658348609669),(1357,11437553330685045284895),(1358,812120101642945084477399400456),(1359,1148550411634221218),(1361,8855391997672062066729),(1362,963886881912594521),(1363,232759024658503399257558917151),(1364,138549404885113),(1366,131949784932404),(1367,1013428674152357981),(1368,139100905914530),(1369,138546988916788),(1370,102763306749625409194074141),(1371,9076870068535266418886),(1373,73752444949314401467441285),(1374,103366958029716727928602697),(1376,13221855397),(1377,1080973869852729385),(1378,1134993975838171159),(1379,9261364533069014925476),(1380,125358553636981),(1381,77078097798411661318832287),(1382,9298185943824139460677),(1383,1616822506151526422),(1386,9076770979996205637767),(1387,1080990362527146085),(1388,15089819494550180372486),(1389,15301812341),(1390,9298185943824139755625),(1391,9003002017000365129797),(1393,139646366318689),(1394,812122821762973238486863740936),(1396,1148557009710989502),(1397,9261373529272213880982),(1398,1396163716931960851),(1402,626470203840285489743847989396),(1403,125351909728297),(1405,105011816611870),(1406,108202698242201285109932073),(1407,7969930299079092404359),(1408,1148536666665402569),(1409,11437229051169969717255),(1410,1148521270884958367),(1413,9003002018649834405909),(1414,125357748953229),(1415,972895730300870806),(1416,1080990362527146057),(1417,77078356151944719969517730),(1418,1148521270884950173),(1422,13429788193594314162225),(1423,119311306784854),(1424,13134604256868827963428),(1425,886458763716739087169086742566),(1427,11437229051170506792998),(1428,113944726882929256767471638),(1429,13208337187768711176199),(1431,2454421654342791547857312418152470),(1432,9298163434072474353694),(1435,9408924972660920287408),(1436,107598678076773038438522948),(1438,86321663099000),(1439,1148550411634589886),(1440,1144031963700273247),(1441,107602773289988398068310052),(1443,108312969494662),(1444,7220847338972502162500218111107108),(1445,10920940888539839766533),(1446,3088713),(1447,1144011620587798544),(1448,1085494518219006097),(1449,72846304040972138493558980),(1450,138554572218465),(1451,9076798001594171441302),(1453,9408947495606255190178),(1454,31133566412661804285370376),(1456,42041825443648048303734247538453610658),(1457,72846304000439192561197192),(1458,846844682090604492249562013718),(1459,9261373541367982907558),(1460,2941239),(1461,132503634845858),(1462,70125667490465569496432773),(1463,881448370804924729788667142221),(1464,574473094970082794893887996036),(1465,8560262142083443769477),(1466,70126110225840185393356998),(1468,9408965512754818957487),(1469,140204712960173),(1470,107599010100150317097787465),(1472,11437445226701466550279),(1473,77078097884011393944461510),(1474,102265185853591),(1475,1013428676904353951),(1476,139654083846184),(1478,232751467765222564116929134614),(1479,77078356160951919157158050),(1480,881448370657337264749968695332),(1481,129661574212671980068962324),(1482,138546988916776),(1483,1080989263015518248),(1484,905312595342336132),(1485,9076770979996205899926),(1487,138546519089249),(1488,8389402664),(1489,1144052852139696225),(1490,7261949420530040988041536411869222),(1491,1080930438069428264),(1492,19275712713191590220782850872883535901),(1493,9003074085041173471396),(1494,9076770979996407218326),(1495,1085498367919128657),(1496,139654889152609),(1497,67102393589116880758653070),(1498,124523196739434889154707464),(1499,1139540463198052540),(1500,8892393620598513279152),(1501,5801001907481576369783034735730710),(1502,102762421346446116274118676),(1504,1144037459044016224),(1505,126035018222850514941829173),(1506,3088695),(1507,9003002018649834406021),(1508,123709958095064),(1509,11363716799950899027988),(1510,15101296853),(1511,299610809094503501972048855069),(1512,1080987064260829280),(1514,140203907334303),(1515,1080987064395047008),(1516,1013430876397371487),(1517,2352977417163207235222985291218964),(1518,8892375597402300121224),(1519,2353026940507877404979661744947236),(1521,140203706007647),(1522,9076870068535266394313),(1523,1148545463832297673),(1524,1013431976445870225),(1525,9408852906269580984477),(1526,1148555360108077278),(1527,2924853),(1528,1108004270019068054),(1529,1076479072627376278),(1530,1693419987324829749),(1531,11474370266987869519910),(1532,1013430876867469472),(1533,1697887299444195350),(1534,1135030259923492960),(1535,8523368657784919343254),(1536,1031442526463664276),(1537,140203706294462),(1538,140203907621054),(1539,1148557009174192318),(1540,1148557009375518910),(1541,963880279541031001),(1542,140200484135007),(1543,631423777755100336306609701014),(1544,623995532539942390582289334420),(1546,139104060407965),(1547,9408852905719624155286),(1548,1148544913069760722),(1549,1139548161054572701),(1551,1032535084037082625523725967380),(1552,1337635617567998040),(1553,999917878961758343),(1554,1076484020899610784),(1555,262463237744553761983627837444),(1556,76473561187228334476247204),(1557,1022569908321500267456127115302),(1558,1026938368556441637),(1559,60487094653075555714904357878188310569),(1561,139102651064477),(1562,32039854976030797620887556),(1563,93091900318791571029073940),(1564,113945317250806005604073494),(1565,1400686012351184984),(1566,76473450466229846036521136),(1567,93091568209844249846685716),(1568,103367622112502831381028934),(1572,990909029500354708),(1573,120960574890117),(1574,74357719596934552016502918),(1575,73753182904656193365115080),(1577,89464348029142593159110664),(1578,9076870068535266394247),(1580,11437445230550093045801),(1581,89464348038150891925479432),(1582,735374771010397199157640470569),(1583,38387195256937462955900969),(1585,732891939054826197901231071249),(1586,9003074085041039229100),(1587,103366625961301253300871187),(1588,11678310551),(1589,9335065929974877429893),(1590,841827035254919523731119710245),(1592,107598678058756990325727277),(1593,881444743842984925567394422825),(1595,255044061096568090691153240095),(1596,1072180899449401205105204060198),(1598,11474397264393022095396),(1599,11363649245956354228265),(1600,11474329710398611537961),(1601,113945095817806883876028424),(1603,841837009926021082789779775561),(1604,881448370657337264749968433157),(1605,17613609726801645310645872814238875652),(1607,139104060448925),(1608,812120101089506725772310945809),(1609,119989097627488584571437060),(1610,886468435123296014099766763527),(1611,13208337187768711503919),(1612,4828598669015099560052797649971023293461110822),(1613,9335115478367811158180),(1614,119989023840511190087385094),(1632,9335137994715271078064),(1646,4650135511410809942930290646451962952886288412),(1647,309054892186277237209020881590771383074555415610171398),(1649,123708548317343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c17d812d0ea5 0x202c1718c8f0ade 0x20b444e88991122 0xfdc06380671096) (w 0x41a3808d027a 0x1c1ec800904f2 0x1c6c54d87c71342 0x19bc33686670f9e)) (q (w 0x1f144af8a1b003a 0x3b421a85f10c1e 0x60c0ab8027147e 0x644358406788ce) (w 0x20b444c88911116 0x2a6c000846700ce 0x19bc33687cf0e36 0x10d42f8860f003a))) (q (q (w 0x222a033c18302ae 0x227444c88910302 0xfd40698cdf1016 0x9c50d806707e2) (w 0x257c333866d0cde 0x1c3e387c51342 0x60c13c860f0012 0x17c41ec801d02ae)) (q (w 0x444b8001086a 0x3ec07f89d28003 0x7625682288013 0x13b2013c5910b6d) (w 0x1dd2033c5fb0f32 0xd2461a408d8b26 0x4962ff8bda81ff 0x1e0a093c3051459)))) (q (q (q (w 0x208c3ff8795077a 0x4f60bb819b0346 0x65c0abc4ef09a9 0x25620b0c303095e) (w 0x2624612416394ee 0x26245c3416d924a 0xd34376417791ea 0x19c44a4418383ce)) (q (w 0x24940c98176830b 0x5060a08bba82ef 0x209a0c3c2e5063d 0x27c4198418981a6) (w 0x21e4383832f031f 0x70c26d8c5d052a 0x27fa0d4c2790bfe 0x289420c41bf8382))) (q (q (w 0xcc45b4819e8397 0x70c62f8c5d03f2 0x60a0cfc1e104f2 0xaac20b418381ea) (w 0x7364b1895f13e2 0x17fc0e1832713b5 0x106455783f483bb 0x1c1c387895f13ca)) (q (w 0xb8c42a41e987b2 0x1c6c05081be83df 0x7040c387650eba 0x1d9434c8293052a) (w 0xd2437640a184f2 0xbc41fd418783be 0xadc14980a3055a 0x1c6c34c80bd0542))))) (q (q (q (q (w 0xfd452b87650eba 0x2f613c85ff07b2 0x144c0eb83450dd9 0x1c7c66e41f38a2a) (w 0x256433f82ed0ed2 0x17fc1ec818702c6 0x33406a80d304f2 0x2a0a102c3270386)) (q (w 0xef4546420980c6 0x1e4c377818e8433 0x136c0e184eb0f36 0x2dec17e418f84f2) (w 0x896171898c8443 0x157423387370fb9 0x89e19389ad131a 0x17fc06989d90f29))) (q (q (w 0x7742e589e0846b 0x7762ff81c3064e 0x58a11bc3190255 0x1f6211ec4a105e6) (w 0x191434c895d0aba 0x1064233876f0ed2 0x9062ff83d914ae 0x90e14788710fb1)) (q (w 0x145a122c5ff1785 0xd0c1c142478b12 0x9660df82948493 0x7ca12dc56f05f9) (w 0x188c26c86410b4e 0xa445b586f918e2 0x1a644ae83170d16 0xbc40ef80d5019a)))) (q (q (q (w 0x1dbc3b482e905da 0x25640b181cb0482 0x9e42ff83d9092e 0x2c4c60442418386) (w 0x98e2c485b884c3 0x21ec31183c916d6 0x144c09682c284cb 0xc5c1ab858916d6)) (q (w 0x994320856f05f6 0x254412080f31086 0x208c171819b04c2 0x9e443d83d9046a) (w 0x226c45a81c3119a 0x12445d4412d8002 0x1354421882308ce 0x6040d386b107a2))) (q (q (w 0x4b4492898902ee 0x17fc466800711ea 0x286a096c001116a 0x144a135c37712c2) (w 0x214403384d90b12 0x2b6402d826b068a 0x116407380f5023a 0xfac25d84970482)) (q (w 0xda40e1840d119a 0x25440cd80c7064e 0x34c41182e304c2 0x22d41ec889b03ba) (w 0x8a2120c00110f6 0x24942428b610752 0x208c171819b0482 0xf6409681dd01a6)))))) (q (q (q (q (q (w 0x22d444d887b000e 0x16240f9412d8002 0x16242d8424187b2 0x9ee31d83c904d7) (w 0xc5c13fca6716d5 0x30542b782fb0503 0x904079884304f6 0x8d441182e30336)) (q (w 0x22d413c887b07b2 0x17642ea85d3119a 0x59c1d4825684f7 0x9ec49281a70c9e) (w 0x285443a427b8baa 0x13c12b834506ee 0x39c07a811d00b6 0xfac25d824108b2))) (q (q (w 0xc9c4668279081a 0x34c411819b018e 0xf6444d88f503ba 0x2f62027c001116a) (w 0x9060f984190b4a 0x904079801d1085 0x15743ee879312be 0x13c4928485191e)) (q (w 0xc9c06988230336 0x175413d88f503ba 0x9e400383d9025a 0x226c45a81c3119a) (w 0x2c743ee404f8002 0xee4377879703fa 0x21d439a87650ec2 0x2b6402d87ab10a2)))) (q (q (q (w 0x81407380f5023a 0xfac25d849708b2 0xc9c0e185ff081a 0x226c47a81dd018e) (w 0x210a096c3d90002 0xbec102c491154e 0x16b418b84d305d2 0x121464785af0ade)) (q (w 0x812120c2e310f6 0x30245f682e90606 0x249409689510c42 0x34c411819b0482) (w 0x13c2a588f503ba 0x1c31383d90b32 0x446688b51136 0x3c0358248809f))) (q (q (w 0xd5c2898257074a 0x21241af89d2840b 0x454070811701b6 0xabc0ec8c2681b7) (w 0x4a450b82910402 0x1bbc34c895f0f76 0x1e6c3c982e90e36 0xcbc2758217045a)) (q (w 0xaf4033855d0ae6 0x2bd4233820509b2 0x17fc1ec83eb01b6 0x70c27088cd04f2) (w 0xb8c000889b116a 0x39c0f940678336 0x1cd402d8593023a 0x2bd411384670baa))))) (q (q (q (q (w 0xeec33880c712a2 0x19c47a845903ba 0x8d441182e30336 0xf6420683eb0976) (w 0x138446682790bfe 0x252444d88b50386 0x7a414a40db8002 0x208c07980d30253)) (q (w 0x26240bb80671086 0x233413c85ff11ea 0x69c44d88b50386 0x400380db124a) (w 0x34c4d3882280cf 0x19c0ee81e9818e 0xf6406d8925034e 0x445a889b000e))) (q (q (w 0x12440b1406789c2 0x164c0548a0705d2 0x9e449d867112a2 0xc0c05440db8002) (w 0x3cc421867112a2 0x445a88cd01b6 0x4a206dc0011292 0x210c07981e90bfe)) (q (w 0x24944c48177034e 0x19c2a9836901b6 0x233413c893b009e 0x226c45a81c309c2) (w 0x994099404f8002 0x15ac27b84f91582 0x19e2a484df0c02 0x13c49888f5030a)))) (q (q (q (w 0x28206dc0011276 0x1f5452b804901da 0x126069879508ea 0x4a65bd82fd0151) (w 0x151c627413390f6 0x7a626f86010ad6 0x254406d8369030a 0x24c449d83eb0266)) (q (w 0x12206dc001009e 0x8f2024c5ff07b2 0x2e45d941f381e6 0x272c2568111022e) (w 0xbec10a831704a2 0x323c32185710c46 0x180443d82e3090a 0x6c412240b9834e))) (q (q (w 0x190c05186110dea 0xbb417884670d32 0x58c52b876f0ed2 0x9e42ff83d90832) (w 0x2f4050416381a6 0x61c06985ff12e2 0xc5a05ec3d904f2 0xbec10a817304a2)) (q (w 0x2f242b886230222 0x2f423386450c86 0x69c30081630922 0xfdc237812a817b) (w 0x3d407680a107ea 0x17fc43d83d9017a 0x210c05c882301a6 0x24c4466827903e6))))))) (q (q (q (q (q (q (w 0x194c4ac40a1916a 0x3b409540bd8542 0x35c1fa846f017a 0x1c3c4b1895f13ca) (w 0xb1409282930e0e 0x2e441180d30142 0x7cc42180a182ee 0x36c492813312a2)) (q (w 0x1c1ec804f1262 0x22d413c85ff1136 0x16e2027c001119a 0xf242c482fb04fe) (w 0x19c44a4854b0ade 0x210c49d887b11ea 0x8d441182e303e6 0x2f61ec81c304f2))) (q (q (w 0x2f41b486710259 0x8d441182e30c82 0x1744003862707b2 0x210c0c885e10bb6) (w 0x13c303895103e6 0x70c46682791276 0x35e000889b116a 0x77406981ef1045)) (q (w 0xf6406b892502ee 0x210c2ed85d11136 0x13c303895103e6 0x233445a82791276) (w 0x29c40c240d78002 0x125c024882305c6 0x25442ed889b000e 0x22d449d804f0c0e)))) (q (q (q (w 0x406b8931119a 0x12405089248093 0x1c1ec80d71262 0x7cc42185ff1136) (w 0x24ec027860712a2 0x446688b504f2 0x66c23a88228093 0x181c099404f827a)) (q (w 0x35e13c81f28143 0x2f42f085e90409 0x99417183eb0c82 0x24c40e182351046) (w 0x233413c889b00ce 0x2f649d88f507b2 0x70c05e85d104f5 0x23d449d80671262))) (q (q (w 0x12428f81851136 0x2f606b88cc80cf 0x19e03381771086 0x161c604825b0b65) (w 0x2bdc44d40db953e 0x254405080db1292 0x21ec024851f00ce 0x7a44a440679276)) (q (w 0x226c29e85431262 0x12403383eb06d2 0x20b2033c8b51276 0x2244092c457170e) (w 0x20f4671891c8257 0x4b429d812a825b 0xf242dd412b81ae 0x4b62b5814916d6))))) (q (q (q (q (w 0x20aa095c51f0256 0x1c2c095886719c6 0x15ac135412b81ae 0x230c29d83d1118a) (w 0x4ae28f812b110e 0x4f644581e9136d 0x19c09e866f0255 0x2472095c3eb0092)) (q (w 0x15ac0b1c8910a76 0x147c2dc85b307a2 0x1ac431e8bb883bb 0x7742c58ab110ce) (w 0x4ac18a83130cde 0x124033813d0a3e 0x1804614412b87d6 0x6e4425853b10d6))) (q (q (w 0x2e5a0eec51f0366 0x2e1c42041ef951e 0x232c49180d708ae 0x224406b812483e7) (w 0x4960f98541110e 0x230a0f9cac31115 0x4940d3870b01ae 0x19c09581f30cde)) (q (w 0x150441041258092 0x19bc48f412b9016 0x4b416d8b6b1772 0x21342a089390ad6) (w 0x23bc437851f112a 0x4960338049024a 0x36c100ca0b1269 0x147c09e81dd025a)))) (q (q (q (w 0x227c2a0894c827b 0x212c2a0821e840b 0x8143038129044f 0x4f609e81ef09c2) (w 0x14ec2d9856b1269 0x36c558889f0b16 0xb6c28f81dd16d6 0x9062ca8c06847b)) (q (w 0x138411382211562 0x4f411e81ef040a 0x248c29a891c827b 0x9263038128844f) (w 0x24e209ec3eb0279 0x147c42685411146 0x24fc44a862110de 0x124092813d04a3))) (q (q (w 0x14ec456412580ce 0x4b4452413d910a 0x12428f81dd027a 0x221212dc12500ce) (w 0x96c132c8b30a82 0x96e09280670092 0x15ac5b5858b0b65 0x4f41328ab104d7)) (q (w 0x147c12d82db109e 0x22bc09280670092 0x14ec49a4125824a 0x36c47c889f025a) (w 0x7a4449413d8a3e 0x14fc29c885d1132 0xfac09283690a8a 0x24e2024c0670092)))))) (q (q (q (q (q (w 0x2502033c8950a82 0x14ec2a0892d025a 0x444b851f10e6 0x49602488f11286) (w 0x1504496826b1281 0xb6c55888970a76 0x147c49b8873024a 0x49602489430002)) (q (w 0x40928545112d 0x67a024c0491286 0x6a40c18b4b019a 0x233462e827903c2) (w 0x250c44d83d9116a 0x4b449881258bf6 0x2daa0cfc8f510f6 0x210c58284b7024e))) (q (q (w 0x49e43d80e701e6 0x1a043d08c890661 0x17ec38a871712ba 0x96e13c81c309b6) (w 0x5dc11a81271045 0xa8c07988430322 0x70c13c81e104b6 0x226c1ec88b5119a)) (q (w 0x23d443d812d1262 0x1972093c19f12a2 0x16bc2d489ad0ba2 0x3cc4218191160a) (w 0x188462c82a305d2 0x254413c825b03c2 0x226c09288b5119a 0x23d4093854d1262)))) (q (q (q (w 0x210c3388176824b 0x21a2093c8b5017a 0x1b9c2b089f1014a 0xc5c12f875f17be) (w 0xba407988430322 0x70c12d8c590546 0x9e42ff83d909b6 0x29646681e1116a)) (q (w 0x24376833b146d 0x3ac073810f0222 0x9e443d8191096e 0x5b20cfc8cd116a) (w 0x12643308925034e 0x5b607981cb0922 0x9dc05583ab0701 0x42c0888009007a))) (q (q (w 0x13d42798253021e 0x67c18b80eb0cc2 0x5b44218191096e 0x18045bd8221135a) (w 0x49c4a880a51262 0x22d4466827903c2 0x226c47a887b07b2 0x24c2004c1251292)) (q (w 0x14b42938949025a 0x2444d851f10f6 0x224a004c8f50092 0x222c4258899025a) (w 0x14a429180010a3e 0x12400480010a62 0x3cc0bb88428013 0x258c4f282a30f2a))))) (q (q (q (q (w 0x9e414987070e1e 0x34c1ec88cd03c2 0xb14024889b0bfe 0x2445a82e31046) (w 0x224c61e88908157 0x9e45e788991116 0xf6418988871016 0x147c00482e3058a)) (q (w 0x429185290a62 0xae2004c0490156 0x221203dc14700f6 0x2ac00085310012) (w 0xbb412c40098092 0x1c6c4118c5901a6 0x144449287a30172 0x17fc4a1857b0ce2))) (q (q (w 0x3b40c180bd1086 0x1c1c13c81e10dda 0x7343c98c731262 0x14cc1ec8347119a) (w 0x127408f84648157 0x13fc1c9871512b6 0xc841918a171046 0xbec06380d315b2)) (q (w 0xc5c4b883f105d2 0x2dac23385e30c22 0x15ac0a4829914e2 0x24c430080ab1292) (w 0x60c3ae879318e6 0x78413c81cd0322 0xf6405e88cd1086 0x17fc43d8943068e)))) (q (q (q (w 0x18c5ae40ab8a66 0x29c40ca89310ffe 0x12dc07540b98c42 0x2944988b7b017b) (w 0xc5c12f80b91292 0x3cc42181910606 0x78413c86ed01ce 0x21ec1a383d9119a)) (q (w 0x126402740a58a66 0x69c0c889251086 0x2944a8404f87b2 0x124003889b0156) (w 0x3c2052c8b50012 0x73420b89510922 0x3cc383884312be 0x9e4376829301ce))) (q (q (w 0xf6429988cd03c2 0x13c2ff80d3068e 0x2ac4411889b116a 0x12405282c505c6) (w 0x2027c87b0012 0x124004804f0a5e 0x1262a580da8013 0x2ac417082fd0481)) (q (w 0x2962a6812c809f 0x17042de8bf70545 0x2e61e88cc08157 0x23ac085c0a51239) (w 0x77443b41259246 0xbec3a941278a82 0x24d405288f8825b 0x16cc2c58ab082db)))))))) (q (q (q (q (q (q (q (w 0x67e0a48b6a8307 0x98a0eec357048d 0x15bc10a42358792 0x91e2a588f48483) (w 0x3162129c58917c9 0x149c03e425984b6 0x17fc0e1876280fb 0x9ae2a38baa84c7)) (q (w 0x10620d4c5270351 0x6f414842778d26 0x9fe070828484f7 0x67424289891395) (w 0x3d40c34283924a 0xa1607188da830f 0x772145c44518d5 0x149c42c41dd8a96))) (q (q (w 0xa6e2f98bca851b 0x2822129c54b04a5 0x17bc408429d863a 0xaae2fe859c8553) (w 0x31ca156c53118b5 0x17cc3b342af8a7a 0xace2fd8c888563 0x51215bc5fb190d)) (q (w 0x150c10441458bea 0xae62ff8a288413 0x26a056c0130159 0x79443e409b802a) (w 0xafe2fd89e0857b 0x1e72161c527185d 0xc0c39142cb8a4e 0x63e293818e85a7)))) (q (q (q (w 0x218216ac1c30661 0x68c05642d78bde 0xbde2fe8c5c815b 0x63a12dc52704b5) (w 0xc9c16b418f8bfa 0x64e0c98b8685af 0xbe62a185331271 0x190c32286230481)) (q (w 0x16442dc424185ba 0xba462c42dd8792 0xc1e4cd8c58860b 0xc664f8868105a9) (w 0x1e7c15184130109 0x143a18ec1e10e2a 0x1c543cf82a50826 0xcb62a689a2863f))) (q (q (w 0x1d72198c06b070d 0x143a199c76518f2 0x1eac2b3434d96d2 0x774510823486a3) (w 0xf4c534435f8a96 0x1c63ff83f900e2 0x1c21b7c64f06bd 0xa0c41181410112)) (q (w 0x107c0de81c1068a 0x2684362868f052a 0x25b438a871913a2 0x9e417980f3148a) (w 0x250c1ec85ff119a 0x226c47a842f11c2 0x24940bb88430942 0x254400484330862))))) (q (q (q (q (w 0x12ac0574071916a 0x5de49288f50283 0x24942178071034e 0x1c600484330862) (w 0xa5649284310011 0x47212ac25503b5 0x9dc028437180da 0x2292028c4a101e6)) (q (w 0x134a13bc81301a6 0x2c8a0c6c18d095a 0x1dbc3b5871b0f42 0x24219828286ff) (w 0x1c445a80d31046 0x222a038c2950976 0x148c44a4283936e 0x247a14ac84d1126))) (q (q (w 0x22621c1c8910a62 0x248a1c5c5290a62 0x224a1c6c8910a82 0xa0e4db82830a72) (w 0xe4644f8531127d 0x7ce5618ba703e5 0xcfa093c1271095 0x1504465433f86fa)) (q (w 0x10d4004437d910e 0x8bc632400980e2 0x22ba038c4df04d6 0x247a1c9c8ad0a46) (w 0x148c43743979362 0x161c543439990d6 0xe760da81b91106 0xf062f185d50c85)))) (q (q (q (w 0xf0e479852911dd 0x70c4e8895d0485 0xf164e88c1e8487 0x37e06f83e71399) (w 0xc5a1f1c4871829 0xf9e171824104de 0x25c0b983a30161 0x12042428814812f)) (q (w 0xb1c16686f88163 0x181c25b8ae887ef 0xfe641888d115f6 0x2a21fdc5fd187d) (w 0xc9407f44598c0e 0x1207fc37b06f2 0x9e40e18005837a 0x1ab406c4325800e))) (q (q (w 0x319a06cc0070cfe 0x76450b445b87c2 0xecc02c42f185e2 0x1f0a02cc3650a3a) (w 0x7ea1b2c0dd01ca 0x2c0a22ec26900c6 0x12044e5445f81ea 0x31fa231c45308c3)) (q (w 0x24742ae81c31496 0x2b7a232ca130c7e 0x90c3f08469818e 0x31c201446d8c06) (w 0x188c2b7812c88df 0x1a2a096c6430c8a 0xfde1fb80c9019e 0x240c1fb80b10039)))))) (q (q (q (q (q (w 0x2c6300826a803b 0xfea238c27918fd 0x2e3438a813b13a2 0x11ee079827912da) (w 0x53a23fcc8112d9 0x208c08f80e3090e 0xbcc079847b171a 0x124e16288cd04f2)) (q (w 0xcc61ab833106bd 0x4b4421449f8792 0x21ec30182c50926 0x2ac45b582dc8927) (w 0x91c24f42dd85b6 0x10bc338894911ea 0x11fa251c4370872 0x210c13c889b08f6))) (q (q (w 0x2a41748303119a 0x2fc09988231262 0x130c21c89510c0e 0x2f7a23fc4a3097e) (w 0x17f429384db0386 0x97c2ae856b1262 0x128e2c682970b62 0xc7425ec6870ad1)) (q (w 0x31fc38389d113e2 0x147c2a689310386 0x25442cc83c90946 0x128e46681e104f2) (w 0x24c416189f310d1 0xb1416682c7014a 0x21ec31388cd0946 0x254405f88230b32)))) (q (q (q (w 0x1f9c3ab873d1136 0x1664313867b0fd2 0xc74328831e8587 0x149c26d8c7f13a2) (w 0x29218fc1e104f2 0xb762a6887b05ba 0x15743ff8061031d 0x7e424986450346)) (q (w 0xbdc0f081c30a4e 0xfdc1fd4493858a 0x1c6c34c82f108be 0x208c16388690f46) (w 0xc7c10d8493090e 0x250c466827918be 0xb0c44d82dd1262 0x23d400384bf0986))) (q (q (w 0x11fc21c893b086e 0x124e2ef80a88587 0x1a0418e859f0ebd 0x9e4296870d13a2) (w 0x15740c7431d83c2 0xfec16280cf135a 0x233413c831d18fe 0x208c4a486031262)) (q (w 0x1ac57f431d817e 0xb0407289d30947 0xcdc27780a90bbe 0xc7425fc221071e) (w 0x252433889511136 0x21ec47a893b0586 0x11fc21b8439085e 0xc764ae807c8587))))) (q (q (q (q (w 0xcdc2a682110581 0x22d2108c6030ad6 0xaaa161c2c30872 0x34444d447f819e) (w 0x12fe43d84be81a3 0x5ec4b6847b18f9 0xc0c13c84911086 0x2a44668a0705d2)) (q (w 0x2fc41186070b26 0x1f2261c1c30bfa 0x1b9c3c9876d0b42 0x23340f080f310da) (w 0x252416188430932 0x130c49d81c30bfa 0x166c5ef44d39262 0x136c0e185fd0596))) (q (q (w 0x146c4f985208597 0x784165859f0b42 0x130c57b893b119a 0x12fc49885fd0386) (w 0x2942271c0d11292 0xa4413ec28f04fa 0x15741cd89ad058a 0xaa40e1880903c6)) (q (w 0x27c43e786990012 0x17cc298860f0f8a 0x232c54988ba83c7 0xe6e42082a98932) (w 0x78415180e70179 0xe6c0c888cb04f2 0x257c0f1892f16f6 0x183c3e787c50e36)))) (q (q (q (w 0x17cc1b486030a62 0x294c09841e390ee 0x232c549892f04f2 0x2a417482210606) (w 0x21dc0f189390c0e 0xb0c06884e30cf2 0x2524338895081a3 0x78c3378a3283c7)) (q (w 0x119c249840083c7 0x1e041b984c50642 0x180c3b5895f0e92 0x1e7c2d0831c8737) (w 0x23340f085250596 0x150c49885fd0386 0x233218ec93b1292 0x5ec1cd841d01e6))) (q (q (w 0x25241dd88430932 0x24ec1a380bf1046 0x39c56780848737 0x12dc33080eb0af2) (w 0x644466827903c2 0xc741108b7b0736 0x21ec161893b068e 0x23d44a4889b0a86)) (q (w 0x24c218ec1e301a2 0xc7430381330986 0x232a099c1e31136 0xc76497852503c2) (w 0xe6e0428c0d1855 0xc7411088cb03c2 0x1f144f88877068e 0x25b4420431d8562))))))) (q (q (q (q (q (q (w 0x2a417483031196 0x1c6c18e89390c0e 0x22640f982b10f9e 0x344099867911e6) (w 0x21b2068c1e30586 0x12f428d413383c2 0x1e8425f89310386 0xa8c34a871711ea)) (q (w 0x9e4079889b03c2 0x126449d864b0b32 0x33c16a431d9086 0x274434087a107f6) (w 0xeee13c87150e2e 0x21e4386868102b9 0x2bb434180cf0556 0x149c26d83bb08be))) (q (q (w 0xaae0f082790386 0xc74249c30317a9 0x19ec3f3873d119a 0x3442cc82c30c4e) (w 0x13c130431d8c96 0x344301831d009f 0xe8c2db426190f6 0x10742828bf4863b)) (q (w 0x27444af886d0f8e 0x2ca430744bd8e0e 0x130e29884bf83c2 0x225c4498b6f1381) (w 0x794262850907be 0x1e1c20e841903c2 0x1f344ae895f10da 0x157430787c70f8a)))) (q (q (q (w 0x29c44d68467052a 0xb1416682c7131a 0x138e00385f30c42 0x222c0e382111125) (w 0x1a2c1a388970df2 0x10740f081e505d6 0x27c4436896d192a 0x1f3c3e2871b12be)) (q (w 0x3cc00385f30c1e 0x21741088294838f 0x31c06480cf038e 0x12f4271829b0522) (w 0x180c24c817b01e6 0x20f20e3c2790be6 0xb341638a7110d2 0x2f8c61541e5858a))) (q (q (w 0x84455888350b1e 0xa6c41e80c714e2 0x316417481e518fe 0x1f1438d869913e2) (w 0x14c40f0860f0f9e 0x17cc31081c7105a 0xfec49541c784f2 0x24dc16283f714e2)) (q (w 0xa44067800483cb 0xbac0f28c7f0536 0x25b422f845b03b2 0x1c6c34c895f10da) (w 0x94430787cf0f8a 0x198c41f8499112a 0x188432581c7126e 0x1600382790be6))))) (q (q (q (q (w 0x126407984c31015 0x17cc002881d100a 0x49c25f4005817e 0x20ac24c80f31096) (w 0x124c2f9800510de 0x18f45d784c4800b 0xc8459c412788ce 0x25bc20088c50aba)) (q (w 0x25743c381271066 0x180c30787c70f9a 0x79631e8772838f 0x163c5c785df038d) (w 0xb6c55882fd16d6 0x70c40441c785c2 0x26b4462855d0423 0x221c29881c714e2))) (q (q (w 0x20c4407849902f6 0x17cc31086030196 0x124c00288c7017e 0x6e41d4851c800b) (w 0x71e5f6804f036a 0x94630385870c42 0x143038587038d 0xb0c301862104c2)) (q (w 0x2c2c522400581a2 0x1a3c20c85bf07ae 0x71e079896d0e32 0x23d4130c2dd1261) (w 0xeec41142958776 0xf5c16e8a431262 0x316434a805111ea 0x3cc179889b03c2)))) (q (q (q (w 0x125c06882c31086 0x146002893b12a2 0x9e434a82950545 0x5ca14ac89b03c2) (w 0x164404f85b70746 0x4d40b544bd8c7a 0x101406e801b0132 0xec40b54099978e)) (q (w 0x12f404c80c502de 0x2dac0c8829501ce 0xb6c558882305f6 0x21ec30182e305c2) (w 0x24c20b7c951092e 0x21ec12f819f18be 0x23d42998ba4897f 0x1e84347893105ba))) (q (q (w 0x316438b87190776 0x208c25f831705d2 0x7840c8812d090e 0x180c028816f1136) (w 0x125c43d80d10586 0x14649d800512a2 0x2741ac83c90769 0x2f1c00d83410b22)) (q (w 0x190c14c85e50802 0x180c24380df0482 0x144466409d90f6 0x1c643c3812680a3) (w 0x180c179896d038e 0x5ec46682c5092e 0xb8c41189511086 0x2ac42c582db16d6)))))) (q (q (q (q (q (w 0x4d40b840df90f6 0x27c2db80fb0746 0x133a04fc63d097a 0x1c207dc58b0a96) (w 0x3fa038c56b0a8e 0x864262832b08d6 0x3fe29e8063077a 0x39c04c80c502d5)) (q (w 0x31612e81d70546 0x3fe3ff817f01fd 0x1e1c22d80c5012a 0x1c3c4b1895f0e92) (w 0x24c463f87070e1a 0x27c07d88f500e2 0x226c0c888cd04f2 0x2dac2c580df05f6))) (q (q (w 0xb8416d8ab11046 0x238430182c505c6 0x254424b887b1286 0x1aa406780a2812b) (w 0x9342c087af0d06 0x106402285c50cb2 0x1a3c3f28169083a 0x48409189d10d8a)) (q (w 0x2e3438a87190e36 0x9e417980f312da 0x5ec44d88cd008b 0x210c04e809f9046) (w 0x166425d840d0972 0x254424b894311c2 0x4b204ec0950a06 0x28e30184870316)))) (q (q (q (w 0xe8c1d0809b1899 0x19042db85db0bc6 0xc5c17d82ff0ade 0x1312062c5890322) (w 0x18c06fc1fd0dd6 0x127c47a853d077a 0x5fc32081c30b5e 0x67c3ff86231262)) (q (w 0x31412f827516d6 0x226c0c8812d08ce 0x25404e80a31046 0x21ec4a8849700a2) (w 0x1406882c30c06 0x25605b8bf480a3 0x49a04ec0f30265 0xf5c58540b78b22))) (q (q (w 0x4864b484190526 0x183c3e2809d11a1 0xb0c49f889f0722 0x211c2068b410be6) (w 0x2dc23741238cde 0x1a643c3828f0642 0x1f1c3e681c30fc2 0x1c430788df0f9e)) (q (w 0x2dac0bd889f047a 0xb8c16d8ab1104e 0xb0c25d8603058a 0x10345a088830be6) (w 0x49e091866f108e 0x119c26285891455 0x4f62a2813c8267 0x13ac1b585c91881))))) (q (q (q (q (w 0x23e446f81c30fba 0x16dc2a585470aba 0x16242f984bb0266 0x119c26283b70cde) (w 0x75c0ee41338586 0xef446f88f90ebe 0x4cc12f8b4f033e 0xb0c25d8467098a)) (q (w 0x4ce33788830b32 0x237c20280c70485 0x180c32182990bca 0x4cc0bd882682d3) (w 0x1e1c0b4816b890e 0x1f34377895d12be 0x183c3e787c70f8a 0x48c093889f027a))) (q (q (w 0x12ec2068b41108e 0x19bc44185f30586 0x49e63f88de8247 0x23442f282791426) (w 0x48407381910132 0x227c2f984bb0c06 0xb8c16d82c50586 0x2ac409182e105f6)) (q (w 0x1f3c34c866f1106 0x16da04cc7c512be 0x5fc2c88803079e 0xb0c04c863d016e) (w 0x2dac17188271562 0x1e1c337888305b6 0xd1c64840998f9a 0xf3c1e4880311f2)))) (q (q (q (w 0x2de31e85910b6e 0x31c49a856b0815 0x234413c829b18fe 0x1d2c04c84c1016e) (w 0x183c3e787cd0d32 0x227c2f9893f0722 0xb6c5b582c50586 0x26633788831562)) (q (w 0xa4405bc27911a1 0x237c3e781c30d32 0x26411e80710c1e 0x17cc25d8603058a) (w 0x266161866f113e 0x5b418b825f0ebd 0x78462c8c2b05d2 0x1bbc441819111a2))) (q (q (w 0x183c3e787c50e36 0x227c2f9893f0722 0x5fc5a780c48243 0x5a44af87870266) (w 0x1f143e686ef12ba 0x4f430787cf0f8e 0x166425d86030242 0x209c161889f0be6)) (q (w 0x220c09180990146 0x67c49a41218cde 0xba420a83170e0a 0x9e40f08c590546) (w 0x1c6c4f8819111a2 0xe4430787cf0f8a 0x227c44185f3127e 0x237c63188f88267))))))))) (q (q (q (q (q (q (q (q (w 0x97c5a7819f06be 0x1bbc0c880c50136 0x4cc09e860f0f9e 0x26405181210922) (w 0x19bc4418123113e 0x12ec30180510be6 0x1406885990586 0x12640798294800b)) (q (w 0x233449d84931086 0x21ec1618603009e 0x2332028c0bf1046 0x2404cc98718ee) (w 0x26449d40d19136 0x210c26984990142 0x14400282c30012 0x39c07840519136))) (q (q (w 0x261c46684b70d2a 0x1416180090322 0x2ac449d80511136 0x444078409990f6) (w 0x2ac404c84910322 0x266028887b000a 0x644116811101d5 0x180c04c89ad096e)) (q (w 0x144181887b000a 0x146028830308b2 0x20cc2a784ef0b71 0xbf45b5858f03ca) (w 0x115417082db1562 0xbf408c83168133 0x222a050c9ad0ade 0x3cc20e809d068e)))) (q (q (q (w 0xef447740f192be 0xef441a41198ffa 0xef44d741218fde 0x46409080f10fe6) (w 0x1fb43308491098a 0xbf405082750b4e 0x26344d684670ade 0x2fc30180090132)) (q (w 0x183c3e687870f8a 0x2662f9845510ba 0x210449c82a91131 0x126407840a192be) (w 0x264437882b0196 0x1f3c3e2871b0142 0x17cc22a885d0c1e 0x25422a88ec8133))) (q (q (w 0x92405482e91196 0x181c12888771082 0x30aa04cc6030132 0x27c41cd40a183c2) (w 0x232c30781e10f8a 0x22641c588f314e6 0x1034249893908aa 0xc0c22c83030be6)) (q (w 0xb0c02886790132 0x29045fa4051800a 0x5743da409981e6 0x92c26083730ad2) (w 0x21462c8c951856 0x23e4468834703c2 0x23942cc82c308aa 0x1bbc3a589f112be))))) (q (q (q (q (w 0x1f3c3e287cd0e36 0x24fc44f83910c1e 0x17cc0f180050586 0x31fa078c0510cde) (w 0xb1403888df016e 0x19bc44f84bb0c06 0x10345a0816a816f 0x466337889f108e)) (q (w 0x17941e284690fb9 0xa64321855d11be 0x1e1c05b81190c8a 0x1bbc34c895d12be) (w 0x1f3c3e387c50f9a 0x115447c85450562 0x227c16184bb0c06 0x3c40f180050cde))) (q (q (w 0x1c409340b780a2 0x314c46f4119858a 0x97c5a7819f00c6 0x1a6408c80a3018a) (w 0xac413c87cf0dde 0x115447c83f90a8a 0x54c44185990c06 0x19bc07880b7113e)) (q (w 0x78c00282c30976 0x125c06840b780a2 0xb8c04f40d19086 0x125c4a188e10b32) (w 0x125c0bd8044813f 0x10245868150808b 0x121c071819b0532 0x10641eb80451046)))) (q (q (q (w 0x3cc4b687190d1e 0x23842cc860305e6 0x115446684971286 0x226c42180d1013e) (w 0x25c3ff404592a2 0x179420483210432 0x1d1463f89311426 0x14cc0f08c2b0e0e)) (q (w 0x3fa04fc2790c06 0x1d243c3845b012e 0x1c1c386870f12be 0x24ec038893118fe) (w 0x46c08b84bd013e 0x208c17d8b6b0222 0xb8c17082db1562 0x250c4708603058a))) (q (q (w 0x261c0c88951092e 0x233413c889b0012 0x2e9204bc87b008a 0x31641bf87170f42) (w 0x12fc0f0831705d2 0x27e24b83470a66 0x18c0e1853d01bd 0x1ffc498817f077a)) (q (w 0x31412f8275033e 0x208c233809f1276 0x233404b80a3025a 0x240c889871136) (w 0x254424b887b0c06 0x1440f180b7008a 0x2212002c0050586 0x944457882f18ee)))))) (q (q (q (q (q (w 0x20ba022c0091316 0x228402280518932 0x4c444240458c06 0xc84274895d0f8e) (w 0x2b6c1c984db0aba 0x20cc049896f0802 0x163c5c781e50bbe 0x22bc5b5821505fa)) (q (w 0x189c17082db109e 0x1f12049c60304a2 0x25fc4428131013a 0x24c4d68627105e) (w 0x180c12888af0c06 0x22cc02288a100a2 0x19e433780050586 0x11633780051172))) (q (q (w 0x1f1438d895f16c9 0x14ec028c60f0f9e 0x30e430740938bde 0x124c45940978156) (w 0x19e433780051172 0x1600288b5008a 0x11617082fd171d 0x1bbc34c8b4b07f5)) (q (w 0x70c0c7807d0f36 0x78413c85fd0a4e 0x1bfc030868480fb 0xbc410e82ed0dea) (w 0x285c0fc8aed08be 0x317c29383bb00fa 0x1c13c81e105ee 0x297463f40618386)))) (q (q (q (w 0x306a04fc27900fa 0xb2a051c603090e 0x2ae0f0807d0b42 0x1bb415185c90699) (w 0x2474108891e816f 0x114c45589251122 0x316217896f0aba 0x247c40c82ab1185)) (q (w 0x22ac46c8891123a 0x2fc06280d18902 0x1fa43f5860304a2 0x3142298928818b) (w 0x247c03e88c2818b 0x118c4558891123a 0x25bc4c6855d062a 0x94405f80d10c06))) (q (q (w 0x3463f587e90c06 0x34449481a708c1 0x16340f240c5818a 0x20cc4d683090626) (w 0x118a068c56b0c06 0x3444948bb7062a 0x189c33e80c50ad6 0x1192062c599000a)) (q (w 0x1a64301846d0bca 0x3463e3895d0f9e 0x157420483210fb9 0xb1432186450bca) (w 0x257412180c701a2 0x247a068c6030f8e 0xc4c558831f01f6 0x37e0028867058a))))) (q (q (q (q (w 0x157403e8253123d 0x190c1e086450bb6 0x10ec47588c301be 0x1430180d10c1e) (w 0x9e446140d18be6 0x117c1fb40df8522 0x3c613c82f10b0a 0x1c6c34c80df1186)) (q (w 0x2364217860f0f9e 0x24942f981631242 0x2244455891d0386 0x3fe21d88ea81f7) (w 0x1c6c34c80f101bd 0x37e2f9892111b2 0x23ac1e4854b0661 0x37c3e7860f0876))) (q (q (w 0x16644618061123e 0x22440e185f31242 0x344243881901f6 0x2494448891d02c6) (w 0x103c06280051156 0x3c609f847a81a3 0x183a07dc13b07f5 0x10ec1a380631906)) (q (w 0xf241e788eb0ff2 0xe0c2c885b7076e 0x1c41898ab1123e 0x2244433856b0c06) (w 0x247a08cc8ab0be6 0x1c2c1358317060a 0x230c06f8a9b0376 0x151430787cf0e36)))) (q (q (q (w 0x464092819f0876 0x219c27085990c06 0x15ac1f188191122 0x37e45589250be6) (w 0x9a08cc3af0b6d 0x9e16d8ab116d6 0x314068840f01bd 0x78429240c5800a)) (q (w 0x1284179805081a3 0xcac276405181e6 0x300a06fc53d038a 0x3c463f41218602) (w 0x3cc38a89fb13a2 0xc0c248883b12da 0x164c0548a0705d2 0x9e4055891f0c0e))) (q (q (w 0x19b449488c30386 0x2fc40c88ab124a 0x19b4494891d044e 0x1449280c51246) (w 0x142a078c0051122 0x2f2091cabd0b92 0x39c079883b0e16 0x2fd43e7871b0546)) (q (w 0x22ac0f0886704f2 0x2a4303891f071a 0xd9205ec8c31122 0x23ac19b82c10946) (w 0x177c05e842f0876 0x219c11080a909de 0x19b4078892916f6 0x31400289251246))))))) (q (q (q (q (q (q (w 0x2f6229812e800b 0x482002c40f0009 0x2c441e140c58b2e 0x4860628ab081e3) (w 0xbe4479852d11dd 0x222c2958894824b 0x22fa092c1251132 0xac43e78699013e)) (q (w 0x2404453888d0c42 0x49e002800904a2 0x20da096c0d1117d 0xba418188bf12da) (w 0x27c409689011812 0xac43e787c50e36 0x244468127137e 0x242c4828127800a))) (q (q (w 0x24002866f0cf2 0x239c47e8907086e 0x4b6004800511fe 0x1614148845f0039) (w 0x23540e182f104f2 0x20dc45381970012 0x1a6438d888d00a2 0x2b24096860f0f9e)) (q (w 0x2a94093890b0a72 0x239c47f840d120e 0x2445f80050012 0x12ac046401d800a) (w 0x140688901011b 0x19b448588bf0012 0x1f144f8801d120a 0x2a94096888d0c1e)))) (q (q (q (w 0x23fc4738539081a 0x1400489071592 0x3460638af4803b 0x7843e284911855) (w 0x163c45f82b10cc2 0x29c44808ab1114e 0x2414310822104a2 0x19bc33c85451216)) (q (w 0x10dc00e860110be 0x241c004800511ce 0x2400288fd111a 0x217c09089ac824f) (w 0x732090c56b0c02 0xac43e289f114b6 0x229c0f083470a8a 0x2234473840d154a))) (q (q (w 0x7409381211216 0x240445f80050012 0x14483801d03d2 0x12bc07541218012) (w 0x217c07380f3106e 0x25c606869481d7 0x15140f081a701d6 0x23448088bf111a)) (q (w 0x19b44858b7b0442 0x239c42f8121120a 0x241c5528127003a 0x76002840d0012) (w 0x3ae37781e11931 0x1f3c3e289f1114e 0x14ec56489030262 0x124480888d11fe))))) (q (q (q (q (w 0x14004885f003a 0x19e44858905117e 0x1447e84390cde 0x14dc05541218012) (w 0x2409089068157 0x17745c74121800a 0x8842a680a518ca 0x242c482898116f6)) (q (w 0x217c313866f0cf2 0x49e30084e111fa 0x49c0048005120d 0x14004801d0242) (w 0x205415588a68243 0x23fc44688d50302 0x217c00e80491202 0x1fac3f480050012))) (q (q (w 0x189c2cc864b0cfa 0x1445f81210976 0xdbc48040498012 0x240c0c0881500c2) (w 0x242c2cc8121003a 0x2444688ff0092 0x1400488a7000a 0x1260028009117e)) (q (w 0x18605288570171 0x24002885f0092 0x502024c121003a 0xda44ca80b9834e) (w 0x74336890b0976 0x2402489050242 0x140048907000a 0x76183809e800b)))) (q (q (q (w 0x3aa024c43901fd 0x8d204fc1c31642 0x2f1462c40ff8a96 0xc0c0c883168243) (w 0xcdc22a8400824f 0x25e0f08096825b 0x25a097c4550581 0x9f43f040978af6)) (q (w 0x3122099c1c318fe 0x3b4649413d866e 0x1a0c1f0823082bb 0xde401080650d3e) (w 0x1c1a38c9506e6 0x24fc29788f880cb 0x249421b88f482d3 0xfec1fb8c7e82d7))) (q (q (w 0x544265848882db 0x173415f416f8166 0x70c29e832710f2 0xf94222842282e3) (w 0x63e2c48ab682ff 0x6a0cbc5d70845 0x28141fa41c596e6 0x7360ec8c8a838f)) (q (w 0x7b20eec4b3084d 0x79628a851300ae 0x7f62ed85e114cd 0x210c21980d71169) (w 0x275c55a40d7919a 0x276a108c5f701a6 0x13c210ac1c10652 0x1774506421d8a6e)))))) (q (q (q (q (q (w 0x6e42f542278ba2 0xb8432241b7836e 0x14431422d8ade 0x8d61aa84228463) (w 0x8d211ec3ab0b6d 0x1ea11ac4a50896 0x1ee1628ab10476 0x26ca11dc5f11841)) (q (w 0x14ec48742418896 0x1472121c88f122e 0x92630584230bce 0x23ca125cbc5142d) (w 0x93622088f90cda 0x25a128c609140d 0x9341584097849a 0x252422e87fe84bb))) (q (q (w 0x2fd212fc12504ba 0x1f1412f88f5049a 0xa8c38b89630d02 0x93613c812503c2) (w 0x24fc12e82f314a5 0x93449d88ef107e 0x2e2444d424d84f2 0x534468424d849a)) (q (w 0x22ba0a6c24d119a 0x221445a88b3012e 0x4940a688a11172 0x109408080e714ca) (w 0x11340d384d50742 0x4961d28250812f 0x9e4551869b0559 0x22fc532806303c2)))) (q (q (q (w 0x22343fb88a71202 0x49404b890711ce 0x13541d0842501ce 0x496252844d034e) (w 0xa6c5fa844104ed 0x1c544b189d10f8a 0x1ea0a6c2790546 0x34c0bc82930d7e)) (q (w 0x250c41187ff1086 0x17fc1628279029a 0x9a411d81fa80f7 0x1fcc465844100c6) (w 0x53646688bd110e 0x17c42208c3b0549 0x22d4452882f05e6 0x1c0a6807b1172))) (q (q (w 0xbcc031871280f7 0x229c45f88371546 0x242c473888d0fee 0x31a428f824f00f6) (w 0x40c124825703ae 0xe942f380e70202 0x23426a8423084a 0x182c53284a506c2)) (q (w 0x69c2338485024a 0x11340d389cb089a 0x496226820280f7 0xe941288249012d) (w 0xf3403d81b50742 0x4941f5844d0992 0x25e22681a714c6 0x217c2528be900f5))))) (q (q (q (q (w 0x25c22681a70902 0x1ee22681a71396 0x65a04bc5d11305 0x90403d41258ba2) (w 0x17cc453407b834e 0x176c575414d8be2 0x80e335894e832f 0xd8446e423b800a)) (q (w 0x15c0ed424d8b26 0xb3c13d405785ea 0xf7c24e8abc849f 0x6d40dc851884bb) (w 0x97e431860b06b6 0xa9c2278ad50389 0x22a20e2c35b0c16 0x1ec43f4277800a))) (q (q (w 0x9ee337866710ce 0xa7c02180bb069d 0xaf464b82ad054a 0x2ee377871b03c2) (w 0x9f60dc81b51509 0x2c2149c5f3109d 0x180c0db40b18ad6 0x113426a41b787ca)) (q (w 0x6de31081b6852b 0x6da154c48302a1 0x26f442d42ab8c12 0x6e40d9851f0a5e) (w 0xb063108a70857b 0x6cc300856b09fd 0xecc60742c38372 0xb2e0b98609075a)))) (q (q (q (w 0x144216dc0cd1939 0x220a0f3c1e70696 0x64425982cb0cde 0x4c3de897705d2) (w 0xb2e41580170032 0x12a40b983ad0849 0xb2c43d42dd889a 0x64417482dd10ce)) (q (w 0x5c00c87bd1056 0x212a165c01312ee 0xb2e16582dd98b2 0x21ec170c5310c1d) (w 0xb2c4b187c50f12 0x4c00b80190bfe 0x140c15e83988597 0x6cc2a689bc857b))) (q (q (w 0xeb40b942f98372 0x2c3c1f281dd0842 0x6443c48c5905d2 0x5c00c80130892) (w 0xbfe04f884a83bb 0x183c3e7871b03b9 0x6400989d3057a 0x1e444e985f3002e)) (q (w 0x643de89770596 0x77641580170026 0x219a165cc370fa5 0xbfc3e743078cea) (w 0x1f144f887c712ba 0xb2a17fc2bd0c1e 0x4c00c80c7050a 0x2c1564285802e)))))))) (q (q (q (q (q (w 0x4743c4805b18b2 0xb9c33a886708a6 0x5c0098019041a 0x1bbc38d81910426) (w 0x183c3e78699050a 0x9e41f5887f057a 0xc8454e878e8017 0x474201813d00b6)) (q (w 0x4c00c84530906 0xa140058307002e 0x1a643a582ff10d6 0x21fc30787cf0f9a) (w 0x64413c8005057a 0x2e43d83eb1056 0x2c09ec5f310f5 0x183c0f08bfa8017))) (q (q (w 0x644e98789057a 0x39c109c0170026 0x77413c813d0016 0x4298884a8017) (w 0x2c42f887b027b 0x3cc109400b83ba 0x4c3c8827910c6 0x7762f980170032)) (q (w 0x84e30481b70169 0x1124142c1a714c9 0x6410987b3060e 0x6dc43f80170026) (w 0x4c3c881dd0c12 0x220a0dbc0170032 0x7740db821384f6 0x6400989d30016)))) (q (q (q (w 0x2a405a41b7802e 0xba417987ad0c12 0x6dc09e87bd0016 0x5c00c801313a6) (w 0x1f3c38d82dd10ee 0x17cc43b85290c1e 0x5c00c801313a6 0x30e25880c283bb)) (q (w 0x316417482f30f5a 0x1e2417087cf0e36 0x1ef42f9800b03ba 0x4c4e981b7027a) (w 0x30a005c0170032 0x19e443340c385d2 0x84a09ec0b500f6 0x219c21f87910556))) (q (q (w 0x6400287bd00f6 0x2aa40dbc0170026 0x1e441d0817e83bb 0x5c00980190882) (w 0x5fc120885a82ff 0x10bc0d384a709aa 0x7743d683070c12 0x21fc00b80130032)) (q (w 0x199c441417f836e 0x219c42d81a70282 0x5fc43184390876 0x2c21781b710fe) (w 0x2e42780cb10f6 0x1f02065c4a70529 0x1124211417f8016 0x4c00c817e836f))))) (q (q (q (w 0xc64386417f802e 0x100a0eec2790e0e 0x1405a42138906 0x5c00c801313a6) (w 0x9ee22684d0816b 0x2d43de813d13a5 0x2d600b80190026 0x114c109413d8036)) (q (w 0xa56002894e8427 0x101a155c5431291 0xb4410842bd81ca 0x25744cf83f08423) (w 0x63a165c5fb1342 0x78451d418f86c2 0x7841a380b685bb 0x23e42a2889e85cf))) (q (q (w 0xc1e2e781e285ff 0x24a2189c9df12f5 0x300401b8313060e 0xe8426a43079216) (w 0xc4e2528425034e 0x1f1c5fa84431252 0xbfc468858513a2 0xdc22489df1172)) (w 0x25440dd890b018e 0x18cc30711f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1148553160883462366),(2,2072663),(3,67),(4,16979255381),(5,1335399),(6,1805979735667294212),(14,5132068673491790788065318878486569),(19,9335137998563561676962),(20,126033025614159698469126149),(21,66498889919009148548333701),(24,125357748953225),(25,1351821),(34,9408979023553701060770),(35,1148555360443547847),(36,1008916275814670423),(38,999917878961578119),(39,9408979022454189777058),(40,314473344264642980203125465119),(43,1148550411634647175),(44,74357461319966533375557767),(48,9335137994716411928738),(50,3992298951315386838975489700960858756692115472),(51,1080990362527146086),(56,9335151512112766689469),(61,16980386007),(62,3984960646211910934569),(66,108202919607636518030991401),(67,62870636648581770155008142),(68,389300641935207681905832873525591345864708),(69,9076870067985173766183),(70,140204712976609),(71,140204511772871),(72,9003096605238333579460),(73,2454421654342791547861161648398358),(74,299612924825390811113144623135),(75,139104798736604),(76,2454429081983027260147209089753119),(77,999887088878059655),(78,1022569605757963434224976732191),(79,71951727255945049576276603850111492137),(80,8376892688969730191000593328693289),(81,139104999874717),(82,9335137994714801209506),(83,138546586198068),(84,140204713099454),(85,4169428086949006450729),(86,837764648178663557),(87,1013431976446206112),(88,1139543212379906212),(90,1335409),(91,2109625641027444592700024500305942),(92,140202833805513),(93,324041769438183791398419065405112595401583530642579460),(94,123709823819984),(95,140204712829085),(96,8781695141207319584934),(97,140203907539007),(98,17114603695),(101,1148541614467711136),(104,626470203840285489743847989269),(107,5829743150421431197769),(108,3099179116718851145732),(109,9408979020804318355618),(111,107598678045244540498288645),(117,71951726661730808404745035325595099177),(120,1080990367828877417),(123,140202632265839),(125,762601591827481013987880181787),(127,132506654941360),(133,626470505924080872418678964320),(140,1085497267535347888),(144,13909308936427172962345),(145,7261949422343466637973225424478281),(146,1103503968993730758),(147,140200350449823),(148,1148557009711046818),(149,1080949680596918300),(150,9003042553245503996105),(151,1031441426750709908),(152,1693419987123503145),(153,567642165411583764375971453972632524103686),(158,80273342496881),(160,1148541614534762656),(162,107599010140684363212816420),(164,1139543212245352635),(166,14228070517),(170,89464347885020807342358533),(171,9408852909568317440160),(173,1008892638194090080),(174,14647106643980540108804),(176,140202833805471),(177,1026943868463816800),(179,1085491220154228896),(180,9371981927318366920809),(181,1008916275747561559),(182,51177428023221085351112044226535464966),(183,343040685466027991641699281211697637982344),(184,250093509865237177021342490644),(187,9408812343080367423560),(191,1884323),(192,1139543211977023645),(193,626470506366942365417469247650),(194,131949919141985),(195,217903744076398367667885776903),(196,9371648620261259255829),(198,1013430876397363357),(199,9076883579334148530391),(201,123709555286175),(202,1148550408748392593),(203,1130522268155822230),(207,9335137994713928704162),(212,314467903544966805623409025044),(213,4462664967283387205360403575185556),(214,132506252402848),(215,16175079639),(216,218259904036963),(219,9076798001594171539654),(223,421971238626495623837783361260723659489286),(226,574474001627545014367587459234),(227,6896781871368011104488712401494036),(229,232759326963785807757710770198),(230,2150098843603716459575852614696964),(232,11544076420),(233,15302230181),(234,15302172804),(237,1148550411634647206),(238,93393320049403090404974596),(241,17047617633),(242,9076870068535266394286),(243,108202919607636518232317959),(244,9335137995816192082120),(245,138546586066996),(246,11678310534),(247,131956697145449),(249,131954818097257),(250,93091752605228492617228293),(254,9113547359708362563741),(255,1148555360108077246),(256,1144039658134380649),(257,138546988908641),(258,1144046255204147305),(259,116561655931045),(260,99136086568917154631327761),(261,37480611392548597035008028),(264,37782178872765186451062813),(265,1013427027301343380),(266,19275591001400993855382609395498254341),(268,812120101421584147895967621137),(270,881448370989410184922258546724),(271,734156016010969188),(272,1148557008569884834),(273,1148550411634589855),(274,1148557009576755357),(275,9298271534214540992708),(276,1085491220154384544),(278,139104395952301),(280,16980295843),(282,1108009217821393097),(283,32039855016567045980569606),(285,69827042222167),(286,1085497266528641200),(288,123709488177312),(289,125358687723606),(290,126035018141778574823579701),(291,1085495618804056136),(292,71939609662750368669941926),(293,1697891148070559782),(294,1148545463832297687),(295,93091900318791571029205033),(296,1148557009174118615),(297,1108018014988288201),(298,9408924972111030116527),(299,9076843046387410583686),(300,257522661737839316826474324009),(301,93997782959226897801060393),(302,103367843513966311968006217),(303,1044962120633180246),(304,1139543210365747300),(305,17946687563786840534433245854643429417),(306,131949516365876),(307,14610330271413866733609),(309,9003096605238333579428),(310,7933005263191206428817),(315,16980295732),(317,1013431976714756256),(318,1071983719337214115),(319,8117414157133615865989),(320,5071199145442766368475719641850013),(321,125357748330601),(322,132506252411095),(325,1139534415213011077),(326,13134545706772720951337),(327,1387141674136010772),(329,10939736181),(330,8322482263),(331,1148550411701526704),(332,1139543212245614780),(333,11363739317949035880468),(334,3911092595229584310276),(339,127008023060627),(340,68009936513062992759390348),(341,1080929888313614377),(342,89464975227449398050234376),(343,107598198429891477224464425),(344,13872496527367905648681),(345,107598235323386772274356229),(346,140202833338518),(347,102763306808175503287689289),(348,113944653095951862283403284),(349,123709958062288),(350,9002984002601856041093),(351,2109620692289638961272484285153300),(352,1148557009375502524),(353,1139543212245418147),(357,8458022326779689468425633375223844),(361,77078097884006441846825117),(362,7261835529744121302002566739337220),(363,5131749241742003634362592908451881),(364,103915527094429),(365,14647097636781151133702),(366,11437445226701668032534),(368,13872496542763081990185),(370,1842008532686258180),(371,2109625641027444606210823382442006),(376,11437553313092724973609),(378,1148550411634647238),(379,89767428043307229095829545),(380,1085493418573504675),(381,105014904504479),(382,140200551743650),(383,1144024264971591785),(386,11437841569857290018857),(387,76775239122699143445725268),(391,104466222547101),(393,123709555400854),(396,76775239122679351162683476),(397,9003056068993060733060),(398,1085498367919513776),(402,421967749017621098016838501415330152333316),(406,76473561187226685007274180),(409,103064763508823717417771046),(410,11953940565911115702276),(415,954878033323925636),(424,15053101672080754704428),(425,1468229559387742214),(434,1008923424519667808),(439,132506655137993),(440,7969714098256210960517),(446,131949516365878),(447,103669226418631032005124134),(453,131949516365927),(454,1080987063992262752),(455,125908377215123),(456,1144040757646008425),(459,8486529217774857560160),(462,1085495069048594558),(477,93997782959210404992327709),(480,139103456428220),(499,626471413245720451389116907677),(505,12544200349672429617172),(507,262463237855265752723526688774),(509,11363649242107862130708),(513,990910679573102740),(530,999917878962077846),(533,999917878962102422),(547,140202162692297),(557,12617996333166656675859),(559,11437373169107428777991),(561,139103322153120),(568,11363649245956488470569),(575,11363649242107862032389),(581,9335115473968623485084),(585,17114734751),(614,9298172445126060310736),(619,1085491219550249117),(622,8892362091552025682056),(631,17114472638),(651,1071984270166769830),(653,13208364209366676987945),(685,9408924972109151125670),(692,1648386740367253550),(704,1648379043718676526),(706,11363739315200122454036),(743,1085493418707820745),(780,14610393331157720203330),(802,139104060407996),(804,1148536666665402566),(807,1085494518890438791),(816,140203706269886),(831,1751936540138848260),(832,3481897),(834,1787965337157812228),(836,124824616379946375282081811),(837,1823994134176776196),(839,3514711),(843,3514653),(844,3547445),(857,954868135906754644),(860,11363757363134139375652),(864,139104663568468),(866,3514655),(875,7969961824276618707079),(887,3547433),(890,1783483730447679532),(892,1819512527466643500),(893,36572293687334791633207316),(895,33853833920188962826453008),(898,13208413748962578186278),(900,257522055762161382530610438152),(901,10805313566),(904,4828598639107266825844091419660092787478790153),(909,3547447),(910,1085493419378811013),(919,1040449725517078678),(926,3187055),(932,3481929),(933,3514697),(936,1783483732595408962),(937,8892186430823780860064),(943,89464348029142593159110694),(952,80273342496875),(953,9408924975959790567600),(958,124804368744580),(962,8301890613316504772758),(963,3514721),(966,1026900988382969956),(967,900800198816596040),(968,954843394345042004),(970,102762273731957281459183645),(971,3481957),(976,3481959),(979,1134987379439861884),(982,1143994578694602878),(985,1080944183911415920),(989,15237560107816880586802),(990,963850593599782998),(991,80273342496822),(992,1035908187637710950),(993,1008886589873487968),(1001,702641815212294172),(1006,107598382910851808959569961),(1008,126034354072493372836585513),(1018,1396198901304148006),(1024,1085491220020011165),(1044,287233222680611878381157646344),(1049,1148557009375502556),(1064,15053020599040051159106),(1070,126457259958377),(1074,594282856124500891624589729940),(1076,886396201694690895436865437737),(1078,124825059259460919339827222),(1084,257522057164172478927826354196),(1088,139654890127481),(1092,9408979020803177160866),(1129,69823657410009289765077124),(1135,1144039664711049316),(1195,1008923978503233625),(1198,3416421),(1199,3383639),(1201,3383607),(1202,140203706269907),(1203,66496823748563254385983628),(1204,12617996333166656643094),(1205,1396149973036736534),(1206,11437373172956055117855),(1207,1148557009039884501),(1209,122060287959175),(1210,140202162692255),(1213,123709488177302),(1214,73752444949314405024301189),(1220,119305065463880),(1222,1148557009576755388),(1223,119303454752808),(1227,119303454769224),(1228,76171551115762207072157726),(1229,2548021),(1230,1040449725718405270),(1232,3416405),(1249,7933005284632488460420),(1250,3088693),(1252,1144052852273913953),(1253,123709823844512),(1256,3416373),(1257,80273342496888),(1258,139102986592444),(1262,119305065381960),(1263,1144032512986611838),(1265,128150748948012475185659933),(1266,3514709),(1267,217903139613466041255649902612),(1268,10805313588),(1269,117658549485654),(1270,9261364524271848161428),(1271,8302007697010540576904),(1272,3383655),(1274,13171443699621292458022),(1275,1148541614534819999),(1276,1013428677374435488),(1278,711649014467035166),(1281,107598124629397786098835497),(1283,1148557009711120606),(1286,76171329727821077555200196),(1287,11363716799950899028004),(1289,1139548160853319900),(1291,1396149973036736550),(1294,1085498367650955437),(1295,9298244511517265133776),(1296,11879637126),(1297,1148555905367113890),(1299,102762421323925919114084425),(1302,67102393593621030745907350),(1309,1396146124611698710),(1310,89464237222577360865640456),(1313,1139529467276443805),(1314,287228385538451353318900097044),(1316,9002984003701568995476),(1322,9076811512942943682758),(1323,287230502265566441726428758036),(1324,1148555360443572383),(1328,1085491220154351776),(1330,1085491219751690400),(1333,93091568137790504300855325),(1334,1035937873579024425),(1335,12819161239),(1336,1139548160853319868),(1337,8855401035659521876039),(1338,1135017065783959624),(1340,139654889152566),(1342,139646366318705),(1343,138546988908657),(1344,9408911461310067622054),(1348,628941852198629024707126280264),(1349,8892371100950437871782),(1350,812120101089506725772176728081),(1352,139654889152625),(1353,1080950779504418839),(1355,117658348609669),(1359,1148550411634221218),(1362,963886881912594521),(1363,232759024658503399257558917151),(1366,131949784932404),(1368,139100905914530),(1369,138546988916788),(1373,73752444949314401467441285),(1374,103366958029716727928602697),(1377,1080973869852729385),(1378,1134993975838171159),(1379,9261364533069014925476),(1380,125358553636981),(1381,77078097798411661318832287),(1382,9298185943824139460677),(1386,9076770979996205637767),(1387,1080990362527146085),(1388,15089819494550180372486),(1389,15301812341),(1390,9298185943824139755625),(1393,139646366318689),(1394,812122821762973238486863740936),(1402,626470203840285489743847989396),(1403,125351909728297),(1406,108202698242201285109932073),(1407,7969930299079092404359),(1408,1148536666665402569),(1410,1148521270884958367),(1415,972895730300870806),(1417,77078356151944719969517730),(1418,1148521270884950173),(1423,119311306784854),(1427,11437229051170506792998),(1429,13208337187768711176199),(1431,2454421654342791547857312418152470),(1432,9298163434072474353694),(1435,9408924972660920287408),(1436,107598678076773038438522948),(1438,86321663099000),(1439,1148550411634589886),(1441,107602773289988398068310052),(1443,108312969494662),(1444,7220847338972502162500218111107108),(1445,10920940888539839766533),(1446,3088713),(1448,1085494518219006097),(1449,72846304040972138493558980),(1450,138554572218465),(1451,9076798001594171441302),(1453,9408947495606255190178),(1457,72846304000439192561197192),(1459,9261373541367982907558),(1460,2941239),(1461,132503634845858),(1462,70125667490465569496432773),(1464,574473094970082794893887996036),(1465,8560262142083443769477),(1466,70126110225840185393356998),(1468,9408965512754818957487),(1470,107599010100150317097787465),(1472,11437445226701466550279),(1473,77078097884011393944461510),(1474,102265185853591),(1478,232751467765222564116929134614),(1480,881448370657337264749968695332),(1481,129661574212671980068962324),(1482,138546988916776),(1484,905312595342336132),(1485,9076770979996205899926),(1487,138546519089249),(1488,8389402664),(1489,1144052852139696225),(1494,9076770979996407218326),(1496,139654889152609),(1498,124523196739434889154707464),(1499,1139540463198052540),(1502,102762421346446116274118676),(1504,1144037459044016224),(1507,9003002018649834406021),(1508,123709958095064),(1509,11363716799950899027988),(1510,15101296853),(1512,1080987064260829280),(1515,1080987064395047008),(1518,8892375597402300121224),(1523,1148545463832297673),(1525,9408852906269580984477),(1526,1148555360108077278),(1527,2924853),(1528,1108004270019068054),(1529,1076479072627376278),(1530,1693419987324829749),(1532,1013430876867469472),(1534,1135030259923492960),(1535,8523368657784919343254),(1537,140203706294462),(1538,140203907621054),(1540,1148557009375518910),(1541,963880279541031001),(1544,623995532539942390582289334420),(1546,139104060407965),(1547,9408852905719624155286),(1548,1148544913069760722),(1553,999917878961758343),(1558,1026938368556441637),(1561,139102651064477),(1573,120960574890117),(1574,74357719596934552016502918),(1578,9076870068535266394247),(1580,11437445230550093045801),(1583,38387195256937462955900969),(1588,11678310551),(1590,841827035254919523731119710245),(1599,11363649245956354228265),(1607,139104060448925),(1613,9335115478367811158180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c01d89df0625 0x181418c83e50892 0x2a2c49f43139216 0x75c0f08345129a) (w 0x1d2c0fc837715ca 0xac43e787cd0dde 0x234444f88b90a8a 0xc7e221811d00b6)) (q (w 0x15145468b4d17e9 0x200c1de889f1172 0xc840dd831f0346 0x1124203803b13be) (w 0x23e4221860507ca 0x254448583070632 0x2fca183c3131252 0x180c4e443138756))) (q (q (w 0xec01b8319880e 0xc7e1f2844913be 0xcc6305836114a9 0xf9418f8929088a) (w 0x8cc2da8880863f 0xe841d5854f0456 0x1744092823503a6 0xdc1458407094a)) (q (w 0xf9422289df0076 0x112420341d3863e 0xf9433a89530c06 0xdc01d81d31252) (w 0xc1c0ea41d393be 0x101c2e88bf08457 0xec1f284490517 0xc1c0e9822b006e)))) (q (q (q (w 0x21e201dc90b12a2 0xb240e641d389b6 0x23e419b80908457 0x18141c88545040a) (w 0x22e2102c89f0402 0xc1e0dd80c7051e 0x1c7426e806b0f59 0x144e4431f871e)) (q (w 0x254401d891b1252 0x10ec18f88f8869b 0x17b4339860f129a 0x209a18fc00512a6) (w 0x1a6450782d10552 0x814468831f0f9e 0x7540e88233045e 0x144a985ed0376))) (q (q (w 0x2202019c033034e 0x47454b84ad14c2 0x246c0028033005e 0xc7a017c1a708a6) (w 0xb441028307138a 0x7540e888270466 0x22e4017803701c6 0x246c0028953069a)) (q (w 0xbe48589510076 0x16c0f887f50239 0xde1ca83348067 0x2d4a01dc1c303a5) (w 0x10fc4a841d186b6 0x75619c82bc83a7 0x8160e985cf1215 0x246c117c43912a1))))) (q (q (q (q (w 0x7844fa4205840a 0x8ce29384db051a 0x1cbc4ef810f16d9 0x43e1f2835b0a96) (w 0xa2a154c3390631 0x1c42145c9df07ca 0x20a43cd879313e2 0xaa41458321051a)) (q (w 0xf944a389510402 0x24fc26d81c30bfa 0x242c117891b021e 0x81449a842f03a6) (w 0x77434081548403 0x31c1fd803b0e1a 0x24fc0f082010a4e 0x74c485842f021e))) (q (q (w 0x24d40e1822f1236 0x227c4688279040a 0xcac0ee410f9172 0x55613c8c7f0466) (w 0x43c47c844312a1 0x74e0718212821f 0x472100c0fd0851 0xc28e420581c2)) (q (w 0x84e2e68a268007 0xc5a117c34b06ed 0x12d4169423385b2 0xaa633a88aa8517) (w 0x67e1378ab1033d 0x22da0c7c60b031d 0x19bc33a88b904a2 0x6de1f281b6857b)))) (q (q (q (w 0x22aa183c07b04ed 0xe8c1d28307057a 0x22cc05382bd84ee 0xc1e55688b6814f) (w 0x29a18cc60b036d 0xaf445b82a90796 0xaa64b28648814f 0x22d215ec3a50742)) (q (w 0x2cac5c040a7814e 0x4a63048128863f 0x942195c06f1731 0x63a128c58d0962) (w 0x10c1a9418f8a8e 0x7aa021c37306f6 0x29c26a41eb84ee 0x7ae20681ea814f))) (q (q (w 0xcd633782511171 0x2ffa1a6c60916b5 0x27a4053434f86ce 0xd7e0728aba86a7) (w 0x10121b5c0e313dd 0x172443c4373963e 0x2d4058887686f7 0xe4e43f83838366)) (q (w 0x1eca1cac66713a5 0x2d443b413d827a 0xe6e1ec82108733 0x7cc44d82ab11e9) (w 0x241c004891683e7 0x374072801a8557 0x24410380b08767 0xd8413e40918ad6)))))) (q (q (q (q (q (w 0x21dc005886f0b0e 0x152c1ce4207816a 0x109a13ec0b510ee 0x112415080e70962) (w 0x1f3c3de871b07ca 0x9e428f860f012a 0x21bc4278607073a 0x192c359800b0526)) (q (w 0x5c009801905d2 0xc0c41580b510ee 0x5fa149c2fd10a6 0x218c000851f073a) (w 0x21dc3258293040e 0x219a149c2fd016a 0x10ec21c878f0172 0xa4c217820710c6))) (q (q (w 0xbf400c8013002e 0x15ac2a68c9a8173 0x2d443b81b90366 0x14e4297821e8367) (w 0xb0c1cc40b5816a 0x81e17c83988373 0x5aa033c38b00cd 0x83c056416b8092)) (q (w 0x87e0cc827e815b 0x4b20c9c4570325 0x69c065412d8c0a 0x8061f482008197) (w 0xaf20e8c44b03a1 0x114c1b5427f8962 0x1c630080708527 0x93a15ec5fb1721)))) (q (q (q (w 0x12c4154424f8bf2 0xb0e13c82d48553 0x7120bbc98902ed 0xc9c16541c5836a) (w 0xee293803a8597 0xb5a16ac53305cd 0x149c04f42d78882 0x3ae29380ea813f)) (q (w 0x4ca10ac0d50429 0x15044a5413393a2 0xd5c03342e7913a 0x181c44042f98002) (w 0x137c28f801504ae 0x4004806703de 0x1ac1e3838684af 0x147c17c8257027a))) (q (q (w 0x220212bc00108ae 0x283411385d314b2 0x38419d811d020e 0x95c008800f00de) (w 0xdf413c82110256 0x19c13284df05ce 0xf64004840d03de 0x115c000851f086a)) (q (w 0x69c0b34011834e 0x41e1b7801080cf 0x41c44e85311279 0xe42095c0090002) (w 0x433380670956 0x4609581070022 0x41e499853b1139 0x2872095ca9f166d))))) (q (q (q (q (w 0x217428f85870796 0x2d605a885a83df 0x198414182551445 0x192c05a858717da) (w 0x40f784ab10ba 0x4400081f30022 0x23dc2a2889c816b 0x24008866703e7)) (q (w 0x4400082ff0002 0xa3448f40b5816a 0x2c9c0fb4211923a 0x3f408187c283ef) (w 0x15ac5638a70844f 0x110430742558c02 0x7c43c42578be2 0x283c0fc81dd0042))) (q (q (w 0x136c13c81e105ee 0x96449c401f8386 0x86465892f1132 0xdda132c0051139) (w 0x246201bc379006e 0x114c2268909016a 0xb9e2e48b928507 0xb0a102c06f0409)) (q (w 0x172415e42f98f42 0x279c2e582be85ff 0xd5e05a894e857f 0xd5c4938ba3129d) (w 0xdae5aa892686af 0x14c449e84df17cd 0xd5c44e810703e6 0x41e4a780010a3e)))) (q (q (q (w 0x16120eec32f03b9 0x7ce2f98a0f07ee 0x16dc2dc84f30aed 0xf6c1ee823686af) (w 0x289a1bec3f307ea 0x2df423c838b8b92 0xe7625580a68723 0x37a1a9c3531155)) (q (w 0x181413540df8b92 0xc1e13b830684d7 0x22aa1b8c0e106e1 0x22ca0f5c8b503d6) (w 0x19d433c88b7066a 0x7ac45488ab116a 0x7ac229839c83d7 0x129c22680a6866b))) (q (q (w 0xcd445380b51152 0x9da053c1eb116a 0x22a20d6c1eb035a 0x114c22688a7016a) (w 0x22e213bc1eb116a 0x27a405381ad1566 0x29e0f584bb116a 0xd4a0d6c8b5060e)) (q (w 0x6b425384bb04ee 0x4720d6c1eb1172 0x19b40d641eb8202 0x29e45a80a71166) (w 0x7da0d6c67513d5 0x7660ec871b0dde 0x24540fbc4ab14c1 0x246433386731236))))))) (q (q (q (q (q (q (w 0x243413bcbcd0902 0xc1e2178c0b154a 0x243a19ac0270c81 0xcd42ae856b00fa) (w 0x230444789110792 0x188430180a7009e 0x19e448d8919122a 0x9dc486866f0cea)) (q (w 0xd4e183842f10c6 0x24421cec4ab02cd 0x243c5ba82590a96 0x230405382f300c2) (w 0x246c33383a91232 0x59c1e8888f073a 0x20e447d860d10c6 0xc1c1a989570326))) (q (q (w 0x50448d4167885e 0x255c0b389150cda 0x59e217830706a6 0x64e24084511395) (w 0xc1e48684570281 0x88414f8213121d 0xdf2109c86305d2 0x15e40f380a701a6)) (q (w 0x205c25582130cc2 0x7844898467090a 0xa6a0f3c8c1111e 0x263440b82c501a6) (w 0x243c3008213844a 0x27c40f380a70156 0x1f1438d86991342 0x17c412b87cf0f8e)))) (q (q (q (w 0x23a429f888f1182 0x19b448d8167060e 0x19e448686731232 0x114c13b4307922a) (w 0x2434183827791f6 0x2442183c9150cf2 0x246c183808d811a 0x19cc336890d1232)) (q (w 0x243a183c9150cf2 0x27c415781e71066 0x1f1438d89a112ba 0x23ec17087cf0f8e) (w 0x118c44780a7029a 0x15a20a6c08d11d2 0xacc382851b0176 0x1f1c3e2895d13e2))) (q (q (w 0x223c0f082e10f9e 0x243c56484db11ae 0xda40c9806111f6 0x192c2cc8863029a) (w 0x223a05dc08d1182 0x1cf404680bb0a62 0x16640b3867d0fce 0x189c25d864b060e)) (q (w 0xc1c2558228811b 0x12ac22984d48177 0x34c168829a829b 0x1f1c16589968327) (w 0x12ec25584d50262 0x183a0f3c88f08ce 0xf2c0f342298572 0x79c0a688fa83cf))))) (q (q (q (q (w 0x2ec12183cb185a 0x29c0b38307121e 0x1bd40fa86848177 0xbac17780e901de) (w 0xa8c12784931072 0x1f3c38d869918b2 0x235c48982e103c2 0x79e05382790bda)) (q (w 0x244417a83a9167d 0x151c0f241e783ce 0x7d6303858709be 0x7d4488812105c1) (w 0x17b40f382e90602 0x9dc460888f014e 0xc1c04689190176 0x152c474408d82ce))) (q (q (w 0x1f1c48882cb01b6 0x90c616813104b2 0x180c23388fb111e 0x243c2b786410c8a) (w 0xbf455888c1014e 0x218c17483010442 0x92c5fa40bb8c42 0x2ac42c787728243)) (q (w 0x243c2b5819f14e2 0x1f144ae89f1013e 0x17cc5fa87cf0f8e 0x14c43108863014e) (w 0x23040f3cc091222 0x19d448c80bb111e 0xc1c0b3808d121a 0x34c23188fa811b)))) (q (q (q (w 0x18453640bb902e 0x183c121888f00e2 0x2ec14d89d10f8e 0x17cc43182c505c6) (w 0x78409040719182 0x24417485451222 0x1845db831711d2 0x218c300856b033e)) (q (w 0x28a030c0711182 0x23a2038c60313da 0x1c447d83271002 0x323c2ae87dd0642) (w 0xfec06380bb090a 0x1f3c3e3869912ba 0x18448782430262 0x29c4608279111e))) (q (q (w 0x19bc333890d1232 0x59c183808d1236 0x1012038c1a700c3 0xa6c30780c7085e) (w 0x1e6c4ae86990f8e 0x10240898400811b 0x23040468b390642 0xb1402285230bbe)) (q (w 0x13c4c6855d1222 0x184431860312de 0x20cc56d890f014e 0x1c4486866f1236) (w 0x24610980a6811b 0x28e48980eb111d 0xbf40518c091221 0x174402286450ade)))))) (q (q (q (q (q (w 0x1f1434c89f10122 0x29c4318bf50f9e 0x23ec4198adb121e 0x36c488404592ae) (w 0x2304022851f0a46 0x218c419890f011a 0x1c4486866f1236 0x2fb431d831c808b)) (q (w 0x18840278587153e 0x27c404f888e809f 0x1f3c3e387c512ba 0x17c44ab80a717ea) (w 0x13c488852311f6 0x2434337891b008a 0x223a046c86300e2 0x234487822103ce))) (q (q (w 0x19bc48d886312ae 0x29a046c071121a 0x15ac487888f00fa 0x188427783350aba) (w 0x19bc48d804f1222 0x180c4318071121a 0x2c4a022c045011a 0x23430180450616)) (q (w 0x19bc48d806110c6 0x1164608071121a 0x11448a867913d5 0x152c095404580c2) (w 0x6b448c404f87a2 0xd3a030c061008a 0x41c48440718206 0x77401d408d9232)))) (q (q (q (w 0xa02048c27907f6 0x252204fc5d90ba6 0x1ac09e40a396aa 0xaa205dc205023a) (w 0x44e1aa80db8626 0x164c4828ad70041 0xaa41f2892f05d2 0xe6458081290152)) (q (w 0x1448a8609089e 0x1448a81e306aa 0x8647989490146 0x2202051c6671295) (w 0x4448a807b0282 0x464918457034e 0x28a095c1411245 0x69c22b89cb0902))) (q (q (w 0x44482812b129a 0x8449181a708ae 0x4605388f31292 0x862a5835b16e5) (w 0x28e48d80b51215 0x16ea095c54b04bd 0x5062a3856b033e 0x6a022c0050089)) (q (w 0x14486402d805a 0x164c1b082a882cf 0x10f41c582bc835b 0x2794386879708e6) (w 0x172415f41dd8e1e 0x4dc0a5417182e2 0x1c3c1738a02826f 0x34c4f1828f0f2e))))) (q (q (q (q (w 0x52e23e81c305a2 0xc9c29e81c302e1 0x16241b0851682e3 0x9e40e1887883cf) (w 0xdc4034801a840b 0x2fbc0a24069823a 0x10720a2c1c307f6 0x4f207ac0f50692)) (q (w 0xb6c13342138206 0x73451e875f00be 0x1bbc34c824f0d72 0x87406680d50f36) (w 0x17dc003855f028a 0x14f40e1832704f2 0x8762c98c02828b 0xe2c983a10005))) (q (q (w 0x5b2110c21311a5 0x1c6c34c81d908be 0x5b60e18279000e 0x8ae00382cf0455) (w 0x3f446942438522 0xb2c3a342218442 0x404587424b8432 0x33406a822a84bf)) (q (w 0x99e1e38b728457 0x9de2c984b1140d 0x279a140c3451501 0x90c151428f86f6) (w 0x17e413c871b0d32 0x174c02381248487 0xa461e78026808f 0x72619781c910f1)))) (q (q (q (w 0x12c432483ab140d 0x223c1f282a98c12 0x94444c42b3800a 0x226c5d0889d0cf2) (w 0x223c33a82648573 0x99644f889b0572 0x224215ccb6b1629 0xaf644f82650196)) (q (w 0x223215fc4ab09a9 0xaf444780b5029a 0x227c13288911136 0xaf6339889c829b) (w 0x223c0a684cb04fd 0x226c1328891016a 0x223c253827b113e 0x994448889b016a))) (q (q (w 0x9944c7414d913e 0xaf2173c14d04f7 0x53444682e70566 0x22440d3889f1136) (w 0xfac13d414d84ca 0x9ec0d381f684f7 0x226444f82651122 0x6bc44741f7829a)) (q (w 0x226c0fb888d016a 0x53444c82651122 0x7de1aa825e829b 0x532060c54b0181) (w 0x199c0a642658cde 0xace1aa86d684f7 0x2e5215ec5f91795 0x223c44d814d00f6)))))))) (q (q (q (q (q (q (q (w 0x226c13d889d000a 0x5341328890829b 0x9fc065414d9136 0x254406b88f48197) (w 0x9e453540d7922e 0xbac17786f884cb 0x3434586b501f2 0x7ec0458378801b)) (q (w 0x3e617681be8117 0x17dc06982d11489 0x2be25380ae837f 0x19920fdc60916ad) (w 0x10942c9824914de 0xd6c30584230bca 0x174408484048493 0x112c4bd8bf9046a))) (q (q (w 0x3f44bd410987ca 0xe04026802c846b 0xce4109402d87fe 0x1294092802d080e) (w 0xe641e3835512f6 0x8d408483e50896 0xce408187c0809b 0x424437802d080e)) (q (w 0x25ec02683d1046a 0xd5425281250662 0x6a109c3e50896 0x4941f2802d12fa) (w 0x84c4b9800b06aa 0x8d4084844b094a 0x2bf2005c04d07a2 0x1c6c4f8829f0b96)))) (q (q (q (w 0x249a016c7cf0f8a 0x13643388eb0216 0x1092004c009020d 0x7840164107821a) (w 0xba407b8084805b 0xb63e2802d13e2 0xb2a07bc23b12a1 0xb7c09b41098a7a)) (q (w 0x26840e3410b841e 0x285a086c5ff13a2 0x3bc151412582b2 0x494151413783be) (w 0x123c4e5412584f2 0x25745a482ca82b3 0x4720e3c3270bea 0x83e035844f0206))) (q (q (w 0x2f72109c061122d 0x9416142358a9a 0x9613c83fb051a 0xf2097c0e3025d) (w 0xf60e784ff0472 0x13fc017888114fd 0x179c01e83eb0aea 0x1448b403d8c0a)) (q (w 0xf411cc045039f 0xf9404783690022 0xecc00d85df0bca 0xe242a6838106b2) (w 0xcdc1c7832b08aa 0x14246403d840e 0x9ee15e88cc811f 0x2524334865b12a1))))) (q (q (q (q (w 0xf244a783a50746 0x9fe01e85e50bbe 0xa7e1b5867517a1 0x9fc01e83c9078e) (w 0xf41f28238807b 0x8e65e88926807b 0x1ac19b83c715fd 0xf40ea838f027a)) (q (w 0xaca13fc60508aa 0x1414f42bd88aa 0x4f413f82bd00c2 0x181422a81d5071e) (w 0x245a14fc337007a 0x9fc15e829f011e 0x11540ea838f027a 0xf4097812d0c0a))) (q (q (w 0x2e641c4408f866e 0xf40ea854d0792 0xcdc1c784550c0a 0x249a01ec08f040e) (w 0xa52047cbb11782 0xfc1be412d8cee 0x17fc16d837c807f 0x268463682ca825f)) (q (w 0x2fd44e2858483ab 0x9fe031814c840f 0x73a14ac07b0089 0x25b214fc29500f6) (w 0x44421642bd85d6 0x71c3f042e78846 0x22fc05a88c0838f 0x12c1bb43079186)))) (q (q (q (w 0xc2e33388268097 0xacc1c3854d0685 0xace1a182b2865f 0x274a198cb6915f9) (w 0x92a19bc0fd0206 0x92e29e843d064e 0x1e343c8853b0001 0xd2633380a28687)) (q (w 0x241206bc0b501ad 0x103406b434f8ce6 0x9f613e817e81af 0x1f0a1a9c2f5011d) (w 0x4940a143598cea 0x70c12541258d2e 0x2b41d380b28287 0x1b603681a304e2))) (q (q (w 0x1e4c06a89f10585 0x2b615781a905ee 0x2ce46181551239 0x16da0d1c5c915f9) (w 0x258c09242718ada 0x247a092c7070e1e 0x189c1a2834706a6 0x247a157c1c3123a)) (q (w 0x3e44948b3f005a 0xdc0f8812105d2 0x1244076867f0e66 0x70c15784170836) (w 0x151449080070382 0x1f343a587c512be 0xac43e7871b08be 0x572161c2790876)))))) (q (q (q (q (q (w 0x1c0f082d51696 0x2a7c1d085b882bb 0xbd62a382f50b0e 0x2c5417480951075) (w 0x23c4338a9f062e 0x20640cd815d123e 0x1ae40f982c50dea 0x1c2c281d9141e)) (q (w 0x151431385f31242 0x93c38d845f0dde 0x10ec15887cf0d32 0xbd4494415d84f2) (w 0x247c0f8812101f2 0xabc3998afd006e 0x24742e483e10cfe 0x5740e081c30586))) (q (q (w 0x1c6c4f8874b08be 0xac43e787c50f9a 0x2484003843b0002 0xde2a2827910ce) (w 0x12c412685e317d9 0x10b4634851c81f3 0x2fb44b283010bc6 0x161c2588361167e)) (q (w 0x254053415d8c0e 0xba4492843b0a72 0x57448683031076 0x70c5a141f19186) (w 0x25740a6816303ca 0x1574053896b0e2a 0x7c4475854b0b66 0x2a7c303858709c2)))) (q (q (q (w 0x59c49385ed10ce 0x3cc180892505d2 0x57448683031076 0x7d448e41639186) (w 0x2cda0b1c30102c6 0x58c4338a9f09de 0x796079886c82c7 0x5344618037014d)) (q (w 0x152c4758167124e 0x24940ae890d02c6 0x219c2c88ab082bb 0xfb40ea87e082c7) (w 0xb5c19381710f8e 0x53429d844104ae 0x7c62f3825283ab 0x32a0fac2fd062d))) (q (q (w 0x7543c740cb889a 0x936300832c83ab 0x6c09e812b02fd 0x16941354253881a) (w 0x2a2c28a89f9067e 0x5fc22681a70c16 0x6d45a3877d027a 0x151c0bf42578036)) (q (w 0xd0400d813d04ae 0xc441ab425384a6 0x12ac602858d09aa 0x6c10680bd07fa) (w 0x4f41e5829f027a 0x2f41ca87ac817b 0x21ea05ec29f0f4e 0x1ef405e8791016a))))) (q (q (q (q (w 0xd0205ec01b04a6 0x6c09e817f0256 0x1433a87a6841b 0x83405e87c313a6) (w 0x8341c9817e841b 0x2f43e186750036 0x31c10340bd93a6 0x110c22487bf1492)) (q (w 0x70c4e9878f0462 0x147c0bf80a70a96 0x2f40dc878d027a 0x534301829f0f86) (w 0x5fc0f38230841b 0x217a0dac1b5027a 0x6d63d381b5041a 0x5fc4e9812b03a9))) (q (q (w 0x2f40dc878d014e 0x1e9c0da8009027a 0x4aa0dac01b0257 0x19bc11d412b8032) (w 0x75622781f68373 0x4b20f3c4b31845 0x6cc052412d8cf2 0x5061c18140814b)) (q (w 0x9220d9c60704ed 0x112c05741f78962 0x8361808b78815f 0xa118c5ff04c9) (w 0xe6411040038746 0x8d619d82348443 0x11a050c5330141 0x3540e440478ba2)))) (q (q (q (w 0x6fe0df80088393 0x7a10ac5ff0429 0x664034401f8a4e 0x27e0c5809e80d3) (w 0xc920a5c5f90295 0x1c00641998382 0x8ee33a81b4801b 0x283a04fc2fb013d)) (q (w 0x2e0a124c7cf0d32 0x69c1ac42538c0e 0x11245324257836a 0xd6409e87bd04cb) (w 0x1e3a12bc257036a 0x14ec2a2878d007a 0x151c0bf801a84d7 0x2f409e86050636))) (q (q (w 0x5b43df42778efa 0x1dc421d860f0f9e 0x95c0a6826b0bda 0x74c3e982770f1a) (w 0xb72135c1b5017a 0x13c4fe87c101e6 0x199c3d6827d13ee 0x9ac3c783c70f7e)) (q (w 0x95c09e81b508a6 0x6d41ac8963029a 0x1f4c1688a0e809f 0x19d43e181d30f7e) (w 0x1e340e1804f0e0e 0x17b405e814d04ee 0x5fa027c0a7036a 0x2d43de801b031e))))))) (q (q (q (q (q (q (w 0x4f43c6823b0f86 0x1f1a11dc04f0f22 0x110419382b1038e 0x6d40bf81d10f1e) (w 0x14ec3c880bd027a 0xd0c3de80a70386 0x6c027823b09c2 0x106020800c8037)) (q (w 0x6e0da801b06b1 0x532027c2f312d5 0x313200dc9d30036 0x2f65f685870bc6) (w 0x1ba402f804b03f1 0x2774215404b8e8e 0x6c202fc40d11ea 0xf5c1a087bb09c2))) (q (q (w 0x5440d586f5006a 0xa4a09ec2c50592 0x1d4073802900b6 0x5444b48289050e) (w 0x257c22982c5027a 0x74c19080e30906 0x39c02788c28053 0xb14238814c809f)) (q (w 0xd6c30585130782 0x2ac432240758a96 0x219c03a858b0b4a 0x113c1e4802080eb) (w 0x7c4397402197ae 0x182c5eb8021044e 0xcac1e4832e8043 0x219c1008bad0f86)))) (q (q (q (w 0x53209ec227089e 0x24743338927003a 0x65c010891f003b 0xbcc2e8844f044e) (w 0x206209ec13d1186 0x13416282e30462 0x1c544e8808f0cce 0x192c179814d18b2)) (q (w 0x1384010891f06d2 0x136461803d11fa 0x546339815d1245 0x7843cd871b1475) (w 0x11c20bfc91f0422 0x3cc3188a3b1336 0x20ec461807d03c2 0x247c33989230926))) (q (q (w 0xf448e814d02a2 0x111c0b38927121a 0x20c08541b1814e 0x249c05480b90107) (w 0x182407e82270ce6 0x6c44ab89230336 0x249c17480a88217 0x1b9c4b1867318b2)) (q (w 0x1fe448f8269055a 0x9b40a6805b054e 0x248c304811d0176 0x6d4080810a836b) (w 0x255c05388c30336 0x36a085c42f0362 0x42c0ad835d0206 0x36e0d88957085e))))) (q (q (q (q (w 0x56c01a810712cd 0x12244b983810f86 0x12c41e482010656 0x219c1aa825f04a2) (w 0x6c44ab842f0c12 0xcf448e403581b6 0x1e8402387051492 0x5340f082a50e2e)) (q (w 0x247c461866105d2 0x30641a280e7044e 0x12c43248bf10b1a 0x2434071860907ca) (w 0x30cc11c404791fa 0x110447e8049121a 0x23ac220804711d6 0x249401a8049085e))) (q (q (w 0xa8c2098afc806b 0x11e0f0896313e2 0x2fc2024c8670251 0x12460880e5044e) (w 0x10bc0b5890d07ca 0x243206dc605006a 0x2ca083c60902d6 0x2ce1b4810701b6)) (q (w 0xd9430280491821 0x2eb4073810302fe 0xf94059834506da 0xd4083816b121a) (w 0x230c21783690a06 0xb4415489268093 0x6b448f40b387ca 0x5ac48680b30092)))) (q (q (q (w 0xd440c842f06d2 0x59c0a889268093 0x36e49281ad0167 0x9e423880470e0d) (w 0x230c023c52709b6 0x247c486803d123a 0x10bc02488eb01b6 0xd440c892705a2)) (q (w 0x124475844702ce 0x7dc4754049814e 0x10bc49289570882 0x64a06dc04911fa) (w 0x28ec493871513a2 0x219c08980e70252 0x29c0698091123a 0x230c48f81e111d6))) (q (q (w 0x206421789570882 0x36c02488fd006a 0x126193814a806b 0xd60a680351249) (w 0x292206dcb9b1759 0x2f5c4924107867a 0x23a085c0351252 0x12440b241138c06)) (q (w 0xd8409d813f05ce 0x1b1423883fb0c16 0xcf438c891d0422 0x9e40738227009e) (w 0x1e4c383832107ca 0x29c4108413b85e6 0x4742ed860b062a 0x4fe0a680a717e2)))))) (q (q (q (q (q (w 0x4ee080813b1075 0x1cc2b5829114e1 0x176c305835f0422 0x1e4c09d8bf1027e) (w 0x101c190810b10ce 0x290c40c83650226 0x29c4618929011e 0xf942178035029a)) (q (w 0x2494475844111fa 0x20ec1a2825e80e7 0x316432882f3010a 0x29c01a8929085e) (w 0x13c41d40859186 0xd845f8825f0227 0x27c4042891f0c16 0x24a4217807312c6))) (q (q (w 0x23f41f280a7006a 0x24940a685450882 0x79c41d407391d6 0xc72042c42f00e6) (w 0x67c4b9813b875e 0x9448e808f0ad6 0x27444ae86810f42 0x53462c87150e2e)) (q (w 0x1c448f808505e6 0x110447e83e500e6 0x24a4217886711d6 0x29c461810b006a) (w 0x75441d4073924a 0xd4494803d027a 0x3c49280a70216 0x242042c07306ba)))) (q (q (q (w 0x1c2c0a6820f018e 0xd4494891d027a 0x230c0858925014e 0x23f4039835d001e) (w 0x12cc41d413d810a 0xd4494804d027f 0x10940858925014e 0x10bc081807306ba)) (q (w 0x4f42a5891e8297 0xd74042814b16e2 0x42c217800f00d6 0xf245b9406b80e6) (w 0xa9c1ad854b0036 0x1ac039810b085e 0x20ec38581ea810b 0x52e12c814c827b))) (q (q (w 0x24741cb813d05e6 0xce419d803911fa 0x24a4217806f070a 0x230c49280a7006a) (w 0xe6042891f00e6 0x24a4179804d0039 0x29c461810b006a 0x21448f8073124a)) (q (w 0x8042e88227032e 0x10bc03580390f86 0xe41138425027e 0x6a447e401d885e) (w 0xbe201cc0c706ca 0x316437d87171696 0x16c01c813d05e6 0x24740e182f703f2))))) (q (q (q (q (w 0x147c0a6854d03c2 0x42c01a8929085e 0x1cc49280a71186 0x136042891f00d6) (w 0x53409fc33118b1 0x56e053852309b6 0xcec19f81630b61 0x23c12680a50ad6)) (q (w 0x534298813f09b2 0xd40ad891d007a 0x249405388c30216 0xd14042891f00e6) (w 0x16ca00ec04d003a 0x2942b5819f02c6 0x1340858867011e 0x1364928073006a))) (q (q (w 0xe40fc805b0279 0x13448e81c305ee 0xbcc0a6853103c2 0x1ac042891f003a) (w 0xd4494842f1186 0x23a00ec925014e 0xd4492801d02ce 0xd61f280da803b)) (q (w 0x2494206816717f9 0x24a420680b28073 0x1b201cc9250072 0xdc5e8404d80fe) (w 0x9448e803d11d6 0x14c400088fd1186 0x25743e786990dde 0xb843e289f10f8e)))) (q (q (q (w 0xe448f801d014e 0x10340b389270bda 0x59a000c14d124a 0x54449380378366) (w 0x6000890c8073 0x247401c8141011d 0x534298853b123e 0x15140a640398792)) (q (w 0xe61c6803911d6 0x249c33680371251 0x53201bc9230ce6 0x4a448e88c30156) (w 0x247c0b380a710ce 0x249c3368929006e 0x8f201bc9230ce6 0x108c5b5806b8742))) (q (q (w 0x19042ed85e50c46 0x75c090406d90ce 0x1fe08c842c80e7 0x44a042c56b0915) (w 0x11240368bf10966 0x18042b580a702ce 0x1b653885e50bb6 0x66c3a983050299)) (q (w 0x1b40f48085123e 0x29c4338149014a 0x1b63e7871b1186 0x119c165802111d5) (w 0x59c61988fd003a 0x152c03a8b748043 0xc9c475899706b6 0x84322855d09e2))))))))) (q (q (q (q (q (q (q (q (w 0x53401281c3123e 0x59c0028c3311fa 0x1f3c34c86ef0be6 0x1f144f887c712ba) (w 0x230c5fa806d123a 0xdc053801d0072 0x7e402e86fe8043 0x7cc06481cd0ebe)) (q (w 0xfec0ec82cd058e 0x11fc37784710386 0x534012c2790d32 0x1b448e80211032) (w 0x23644618bf50f9e 0x166401c801d1242 0x24a2010c0a7006e 0x59c01b802104a2))) (q (q (w 0xcd41d181b68043 0x101431e863900d6 0x23f41f286030892 0x1a6414d8231018e) (w 0x59c00e8bf50f9e 0xb8c40c82c5014e 0x230c4338ab104de 0x20ec027842480bb)) (q (w 0x1ac013825f0746 0x23f422484050c7a 0x1a6414d8231018e 0x230c5fa87cf0e36) (w 0x24a402e85d10bbe 0x2ac440c826f1112 0x29c01082c505c6 0xe400e886702ce)))) (q (q (q (w 0xb740a64021806e 0x13e304828a804f 0x340e08b4b040d 0x9e40f08c59049e) (w 0x1f3c34c86ef0e36 0x53407480ef17ea 0x2484027805d9076 0x57448f801d10ce)) (q (w 0x25d402e406d881a 0x1b440c819311fa 0x10340ae891f1242 0x745fa87cf0d32) (w 0x2fd43e7871b004e 0x29c0ae891f003a 0x23c00089271186 0x601b80390042))) (q (q (w 0x7600980170255 0x17bc06984750451 0x8621f81c30a76 0x182013c69908e1) (w 0x3aa01bc00504a2 0xe63e787c513e2 0xd8c4b281030859 0x234304858d0962)) (q (w 0x433a803707d6 0x4d4029817480bb 0x13c082862503f6 0x21144cc8b310606) (w 0x14e3048015003a 0x31542f183a317d9 0x2a7c3038587166e 0x2b14049406d803a))))) (q (q (q (q (w 0x2cba03ac2e9119e 0x2a044678ac503ae 0x126403a8b3f0752 0x15c49985870426) (w 0x1b42a588f70886 0x112456a409382a6 0x12c45f640ab87ca 0xd9c055851d0bc6)) (q (w 0x24e30385870126 0x29c09382c508e1 0x4c43e786990157 0x110c0498845119e) (w 0x24cc036854b11ee 0x242400e8057153e 0x4c401c80a680af 0x233c036c5ef128a))) (q (q (w 0xb424880a08127 0x29c5fa87c50167 0xf447b8347119e 0x84c21c80931266) (w 0x19d4484866f00a6 0x233a029c14d0a62 0x110c29880a70132 0x26610983470932)) (q (w 0xf94224810317e1 0xf447b80990c12 0x15c49e89091266 0x23dc22182e08133) (w 0x10a446789c30072 0x7405384490206 0x17bc0078015128a 0x3e484860907ca)))) (q (q (q (w 0x3c10984390125 0x15c49e80530132 0xdc33a805d029a 0xd1c059400f8002) (w 0xf449940158f8a 0x233c00a806d11ee 0x17cc21c853105c2 0x7454f80fe802b)) (q (w 0x126403a831680a7 0x209442282c50336 0x9e40b680ab18fe 0x1a640538439128a) (w 0xac449987cf119e 0x14c47b82f50a8a 0x29c00a893d153e 0x84c21c8909003a))) (q (q (w 0x560008675006e 0x2424029c44711ed 0x1c6c07382dc80af 0x11243e788cf006a) (w 0x182449e80a70562 0xf942248c1880bb 0x15e484805700ba 0x5402b844300a5)) (q (w 0x401b86751212 0x2342588b3e802b 0xe7c1a8405387d6 0x257408482e509e2) (w 0x1f1c06a80cd03be 0x70c09881710242 0x24cc5668add11ee 0x85c0f681db0182)))))) (q (q (q (q (q (w 0x14c17480b90602 0x29c2f888e30b0e 0x14e1f5808d119e 0x14c40f080c30241) (w 0x29c4678053127a 0x541f5808d087e 0x401b86750cf2 0x9245fa400f801e)) (q (w 0x3c0a640158be6 0xde05281e8801f 0x952029c56b0306 0xfcc16289350642) (w 0x1f1c4d0810d177a 0x23e41038bf50376 0x1f3a02bc10f02d2 0x9629d8131004a))) (q (q (w 0xc5453885db0069 0xc8411740358892 0x6f40198a49001a 0x5406380c90046) (w 0xd418b82c50536 0x1d2c17482dd01ce 0x1f34090871b0d32 0x23e417081e10f9e)) (q (w 0x2c401e893f02d2 0x209c0128935033e 0x242c30184491866 0x17cc4a388e5005e) (w 0x8e05388d104f2 0xb141718231104d 0xba41878188805f 0x24fc2338c5900ae)))) (q (q (q (w 0x67c01b80a50532 0x1a64017871b07d6 0xbfc16b4033814e 0x179c39740358386) (w 0x25ac0eb80e71512 0x2fd43e7871b0242 0x30201bc8f9127e 0xba418b8a210b56)) (q (w 0xd6c107803716ea 0xd447c844f0a96 0x209c49f80c70336 0x237c010803907f6) (w 0x1a644ae802f0066 0x251c5fa87cf0f8e 0x29c46882790be6 0x140a6802307d6))) (q (q (w 0x3c087808f008a 0x19bc33c8675003a 0x67c02940218002 0x14c429d893f126a) (w 0x8c1f580210a3e 0x1140a68005021e 0x19d400e800f011e 0x16000866f0cf2)) (q (w 0x3e0cf854700a5 0x1fa010c3a30859 0x52c465402380d6 0x24e407882e9125e) (w 0x29c0d980a90252 0x441b48675003a 0x25345aa80450c12 0x433c866f000a))))) (q (q (q (q (w 0xf9422482a8803b 0x2d54022801d120a 0x19bc33c8005129a 0x1614a80018002) (w 0x23da00ec3cb0999 0x4600280110ce6 0x18404680b5069d 0x32c017c0050002)) (q (w 0xce00080051102 0xedc032827f06f1 0xd1c0d3845309aa 0x12bc562841c806b) (w 0x27c43a580350922 0x2fd43e287cd12be 0x10ec49e88cf068e 0x1444080cb00c2))) (q (q (w 0x2a4c20e40378002 0x1d2c01a8491095e 0x1f143e6895f13e2 0x24e44658a7317ea) (w 0x18421d80370ce6 0x1444080010196 0x29c07880330022 0x140658880806b)) (q (w 0x12bc56240378002 0x233c1a382dd005a 0xe63e7871b127a 0xb7401684af1525) (w 0x19cc49c88cb14e6 0xac43e7871b0072 0x220401b80610876 0xd40788011000a)))) (q (q (q (w 0x25aa016c0a70002 0x233c1748303158a 0x14440821d000a 0xac43e7871b0002) (w 0x1ca01ac0610876 0x135410e800305d2 0x232c22981a70956 0x18421d80350ce6)) (q (w 0x181c0198011006e 0x40028881005a 0xe053814d1586 0xc1c05a8095106d) (w 0x425d8061154a 0x16e4138854e8023 0x8ca016c3cb0b1a 0x301400140338342))) (q (q (w 0x9cc01640358002 0xc00080350172 0x147402a8c16805b 0x161c4b28607017a) (w 0xd842538bed0bc6 0xc0c18081ef0022 0x401a82e90172 0x460538003005a)) (q (w 0x12ac016c4530575 0x4401bc3cb006b 0x6a008c0030002 0x4e00c8013002e) (w 0x422683490505 0x199c0464017800a 0x6600280010146 0x440028a7511f1))))))) (q (q (q (q (q (q (w 0x69c00b8a648073 0x4400c80030002 0x21141798c58802f 0x1164a9893d119e) (w 0xb2029c2d10461 0x1453c40558796 0xc02a800080af 0x1944091405d802e)) (q (w 0x1964a9893d18b2 0x24fc1a381a31579 0x257c4f880650cce 0x2fd43e787c50e36) (w 0xe400880050876 0x1294030406590ba 0x15c000814d00ca 0x29c02e84910022))) (q (q (w 0xa0c532801880bb 0x1400081a70006 0x14446740658022 0x5342a284ad108a) (w 0x15413280610876 0xc002895300ca 0x440d385f30072 0xa441340518002)) (q (w 0x7342e2801503e6 0x93c20c82ef0332 0x79415e80f508b6 0x17cc13c80f3012a) (w 0x1c6c3e38545128e 0x1f144af87cf0d32 0x534468843b0562 0x124403084ad108e)))) (q (q (q (w 0x199c00b805504ca 0x400381a700a2 0x140c01c80110006 0xb2001c0a700ba) (w 0xe740174011878e 0x560008003015e 0x400bc3c70069 0x6200ac0150006)) (q (w 0x5400180010482 0x24f41dd89328033 0x92014c825008a 0x24d449f82d1008e) (w 0xa4333830b128e 0x12b41d78a1f0a96 0x4426b803d00c2 0x15c0a680190016))) (q (q (w 0x220454883d1000e 0xc0028001002a 0x60538001034e 0x1d42001c3990251) (w 0xa02002c495025e 0x9e4127400b83ae 0x56040816e8023 0xb2a00cc605020d)) (q (w 0x1c400d40258386 0x252200dc3e501ba 0x14f42a18931031e 0x9e013879a8053) (w 0x8b40c582fb07cd 0x1ac216402d8026 0xb8c04f802c805f 0xd32016c013045a))))) (q (q (q (q (w 0xd6009822d0962 0xe634087490115 0x116300822503c5 0x24c4338812912a1) (w 0x24ec46682790076 0x1004063801b0642 0xf9458f8373178e 0x119c20689070d82)) (q (w 0xee0098949129e 0x208c4a784670089 0x24940a6803b08ea 0x15840208828808b) (w 0x72416e80cd07de 0x24412c807d04b6 0x103426d88cd04f2 0x1060e185ff1286))) (q (q (w 0x233413c80d1051d 0x103421789dd064e 0x66c4a782e308ce 0x2bdc0e184751046) (w 0x53401d80451262 0x882028c9251292 0x119c080802b0966 0x11d4411819b05c6)) (q (w 0x10f406881708057 0x208c0cd82e308ce 0x15e492893108ea 0x17607082b31679) (w 0x2ec32386231709 0xb8c02e814f10ca 0x2bd202ec2a70336 0x1742eb8071167a)))) (q (q (q (w 0x144015805711ea 0x24c457b80411276 0x208c171819b008a 0x53401d83eb08ea) (w 0x253c49284671292 0x2f1c19b8bf08057 0x208c23a8907163e 0x284c17180970bca)) (q (w 0x103430082990ad6 0x814466403b88ce 0xc8449d84db0a4e 0x2f1c20080c70036) (w 0x1b041f28b1f06e6 0x6e233840d120e 0x25740258ad910a1 0x14f4193817109e2))) (q (q (w 0x1c206842f13ba 0x1e0e185fd1286 0x2e3410f817d0ffd 0x47c5f880e7066e) (w 0x27540388b3d029e 0x1f449d860b000e 0x2334179849b04f2 0xb42ae89511086)) (q (w 0xb8c60a819b006a 0x24c400d84751046 0x253c015814d0076 0x19dc003c92508ce) (w 0x18d4013401b924a 0x2672013c07d051a 0x2b8a015cc4b066e 0xac0d582d9041a)))))) (q (q (q (q (q (w 0x6c4a480271276 0x181419089311136 0x100c46685d10ba6 0x2c7c071819b06e6) (w 0x11dc483882307ca 0x1034492800708e6 0x1342003c01308ce 0x69c2268467094a)) (q (w 0x32c53e4007800e 0x252400dc07b129e 0x108a015c1af004f 0x176c2f2806b0276) (w 0xb8c2b5819f14e2 0x4c17e402d8026 0xee00982d8806b 0x2d6a020c0131595))) (q (q (w 0x4c5b540458026 0x15e0098a9e80a3 0xcaa02ec01305a5 0x4c0cf40618026) (w 0x1b600983b280cb 0xae2034c01300d1 0x4c0fa40738026 0x1ee00982f480eb)) (q (w 0xca027c013009d 0x4c44440338026 0x3e009800e80ff 0xaa2009c1851249) (w 0x20620683e5163e 0x5c4045c0031261 0x20448380d3087a 0x208c44d801312a2)))) (q (q (q (w 0x62040c92511ea 0x2045cf401981ca 0x78a040c9251292 0x22a046c907088e) (w 0x254406988cd0122 0x2344a4893b0ce2 0x208c49280811136 0x23613c83fa8117)) (q (w 0x22c00981f712a1 0x25245cf8081089e 0x12c402f4013924a 0x4e013801280bf) (w 0x5cc498830914e1 0xd141d685db02aa 0x24ec47a8425084e 0x4042068b1f07ca))) (q (q (w 0x29c401840278322 0x176c1628a49023a 0x109c013809b00da 0x4c08081910966) (w 0x9e2068b1f07ca 0x1ac189831d0849 0x64032856b066e 0xbcc62c83bb1262)) (q (w 0x1b0444d80271086 0x24ec46680131046 0x80c2068907163e 0xc7c14e4019924a) (w 0x1e5419483230b92 0x1e7c38789e507e6 0x9e408682310e2a 0x253a013c43d01a6))))) (q (q (q (q (w 0x9c162808505a2 0x226c05685331262 0x250c003801907d6 0x249447a80131046) (w 0x9ea00cc93b119a 0x181460880c7024a 0x103458f83e5000e 0x4c128894f05a2)) (q (w 0x24944ba884302f6 0x39c5d640319046 0x5541dd834505ba 0x226c0f080311262) (w 0x2c7c128894f05a2 0x23d40098823081a 0x254430488cd1276 0xb044a740318032))) (q (q (w 0x24c401382c505a2 0x34c44d80910a66 0x644a88031120e 0x208c4a180071276) (w 0x233449288f50026 0x274407d87e08033 0xbcc5c682a10e2a 0x1244421832102f6)) (q (w 0xc6412f80e71492 0x24c41b08bf100da 0x63c03889510052 0x1b041f28b1f04a2) (w 0x4c411840d120e 0x9e305827911ea 0x10f400781711261 0x208c01383eb01a6)))) (q (q (q (w 0x732013c8f50026 0x2542014c07900ee 0xf9458f866b1832 0x253c4928031881a) (w 0x25442a380f880db 0x241c024866b1262 0x226c013894f00da 0x4c41188cd0032)) (q (w 0x4c0d7892511ea 0xbcc0ea88428033 0xf449883bb18b2 0x9e46680191046) (w 0x241c06981a904c1 0x640098823004e 0x226c466893b12a2 0x9e4a889250406))) (q (q (w 0x4cc175879f10d1 0x158c2b28c59026e 0x1f41dd852705a2 0x9444988843129e) (w 0x208c1f5803d12ea 0x9e400c83690026 0x1b603f80a48093 0x1c1c4b180c318b1)) (q (w 0x24c4036894f00a6 0x12448380d30122 0x208c44d8027119a 0x9e49d80190026) (w 0x113c1e4806116c5 0x4c00c8027054e 0x179c1e481c4804f 0x4a024c2530ab6)))))))) (q (q (q (q (q (q (w 0x64013844f050a 0x660f189248027 0x250c063803f1679 0x24c41748258804f) (w 0x24ec4a780030152 0xfe33b80038c12 0x18600980bf173d 0x2334030803f120d)) (q (w 0x252429589251136 0xfe00c88f51276 0x12cc2ed85e5005d 0xb8c032856b14e2) (w 0x1ac0108022805f 0x29c408885db0bca 0x253c17180650ad6 0x2334056866b1262))) (q (q (w 0x23d449d8449120e 0x80a010c14d0026 0xb44a740239866 0x241c05689310cd6) (w 0x4c01088cd0046 0x860a688f51276 0x12c402282df0029 0x944304819b04ea)) (q (w 0x8e08d81170892 0x1314191834b0009 0x1d243c3821906f2 0x1c5438b87191342) (w 0x5f41de80630a66 0x440e0800c800b 0x1e2c377869903f2 0x4dc0af80e9098a)))) (q (q (q (w 0x5f40028c5905ba 0x7842998063077a 0x8c3ff400584f2 0x10bc2248907000a) (w 0x250c4708007081a 0x253c466804f1086 0x112006c01304a2 0x12c407e83370106)) (q (w 0x66c07183e517e2 0x1a2030c04f0c12 0x25ca032cbf107d2 0x112034cb3d0962) (w 0x19419b804d0962 0x10f400287ff00d2 0x253c0068061120e 0x13c42188cd04a2))) (q (q (w 0x53401089510c12 0x250c4708007081a 0xfc47a893b0026 0xc4834005924a) (w 0x14b4009894f1866 0x233433b89491276 0x249400c889b1292 0x86c176820a8007)) (q (w 0x149c12c801f047e 0xb42ff893118be 0x250c4a78c33120e 0x226c00988cd0272) (w 0x254449280030cd6 0x36002844f1276 0x14006836900bd 0x96c11a8930803f))))) (q (q (q (q (w 0x39c19b82dd00de 0x342238907003e 0x113c49d889b119a 0xe0158003000a) (w 0xa002c19d0481 0x249400c8b9f0366 0x92c3ff400d9292 0xbc4988b510386)) (q (w 0x4040018013000e 0x80c0098c33120e 0x23d4009804f12a2 0x66006889b124a) (w 0x16041dc86190cb1 0xbc43a187b10086 0x1d1c3f182db15b2 0x940b8804b0e2a))) (q (q (w 0x126c0e1853d064e 0x254421e893105e6 0x944483800f119a 0x2384003840d1866) (w 0x166400185031286 0xc4001401f8026 0x64421801f129e 0x23d4492889b001a)) (q (w 0x16c19b811c8043 0x8c03a8a3d009a 0x31c3ff82c50456 0x50c0ee8a0f0dd2) (w 0x24c40e1802502e2 0x15c07c851f0a8e 0x241c466866b12a2 0xc4a180070042)))) (q (q (q (w 0x253c2fc80130336 0x3400c8843003e 0x1e47a89251136 0x1c21e8031120d) (w 0x23d4001801f129e 0x210c006889b124a 0x252400d80078032 0x4a003c007035e)) (q (w 0x16003800d000a 0x30cc00783c916e9 0x253c2a5835b089e 0x1400989510cd6) (w 0x3649280070006 0x3e2a5835b0091 0x34327826713a5 0xd6c002854b001e))) (q (q (w 0xc003844f054e 0x161e5818c8007 0x1e00181cf129d 0x2da006c003039d) (w 0x2522007c27903c2 0x4e0018917025a 0x6600180f7122d 0x6e498803d120d)) (q (w 0x124424b822312a1 0x21b4005841c803f 0x24c463f870712be 0x254403d85870606) (w 0xb5449d801f0372 0x5ac47a88cd04f2 0x2e25d8003122e 0x10740eb82e90501)))))) (q (q (w 0x258c4af886d12da 0x161c4988c7f0e0e 0x9e416a893b00f6 0x3dc47a8003122e) (w 0x233400588430932 0x12ec001891702d6 0x14cc00788cc8017 0x245c0b588f5068e)) (w 0x7c4bb0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,14429388853),(2,1085491220019667101),(3,8322482229),(4,8322211925),(5,596747549654189483803166449686),(6,16979525685),(7,60450718663233240517910550),(8,11363757329598632009769),(9,131949449191477),(10,343040685466027991642178910073360972128392),(11,140202833780937),(12,139646030585909),(13,110508972474452),(14,9298244504369768366292),(19,6896408023450818075239151028576329),(20,17613609726801645126155907480527446029),(25,1013414381575585949),(26,17114325164),(27,140203907621077),(28,4739243232086026291824411923596831229741441032),(29,12685000861),(30,15369674953),(32,9408947485157673500831),(35,255046176753645897292802596905),(40,16174760113),(41,11363757346091440709661),(42,132506252460245),(43,140203907670193),(44,74357461319966533375557767),(46,9408947495606255083677),(51,132506252460233),(57,9408924948468644176029),(61,140203907670245),(67,62870636648581770155008142),(68,389300641935207681905832873525591345864708),(70,11363649243207575085076),(78,1022569605757963434224976732191),(80,1022569605868670920266206339113),(83,52),(98,17114603695),(107,9371959409322377273429),(108,3099179116718851145732),(111,107598678045236294161080325),(122,103366625961301252696891399),(162,2535581006945598143872200264294441),(166,40),(171,9408852909568317440160),(172,9298172441827256565916),(176,140202833805471),(181,123158724812887),(184,30528623955072463600427028),(187,1148505873963548744),(192,1139543211977023645),(195,217903744076398367667885776903),(202,1148550408748392593),(220,8523620439),(223,26297272802364132197392413),(229,232759326963785807757710770198),(254,9113547359708362563741),(255,1148555360108077246),(260,99136086568917154631327761),(266,217903139613488559253786796037),(270,140203236532414),(277,2535563669436711720926666868187157),(283,32039855016567045980569606),(289,71947000835518941093781409164471451652),(290,126035018141778574823579701),(291,1085495618804056136),(302,103367843513966311968006217),(305,17946687563786840534433245854643429417),(312,8892402626147359522989),(317,11363757365333229740052),(331,1148550411701526704),(335,2072801),(341,139102583947384),(346,140202833338518),(347,102763306808175503287689289),(351,1148541614534820000),(362,255042247670882120309248696342),(365,14647097636781151133702),(366,11437445226701668032534),(409,103064763508823717417771046),(439,132506655137993),(447,103669226418631032005124134),(456,7221379655909477970148592739524681),(461,37782178881774034973245469),(557,12617996333166656675859),(568,11363649245956488470569),(585,17114734751),(619,1085491219550249117),(836,124824616379946375282081811),(839,3514711),(843,3514653),(866,3514655),(900,257522055762161382530610438152),(909,3547447),(932,3481929),(936,1783483732595408962),(962,8301890613316504772758),(1076,886396201694690895436865437737),(1198,3416421),(1201,3383607),(1202,140203706269907),(1206,11437373172956055117855),(1256,3416373),(1302,67102393593621030745907350),(1314,287228385538451353318900097044),(1323,287230502265566441726428758036),(1343,138546988908657),(1363,232759024658503399257558917151),(1410,1148521270884958367),(1438,86321663099000),(1459,9261373541367982907558),(1460,2941239),(1498,124523196739434889154707464),(1508,123709958095064),(1510,15101296853),(1525,9408852906269580984477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x254400fc4931085 0xc48b84970932 0x11c41ec801a8043 0x2740f087070396) (w 0x6e13c8003122e 0x8e0dc849312a1 0xa5a012c003122e 0xae49d824700ae)) (q (w 0x210c1b488cd0036 0x840dc8951004a 0x6e0058003122e 0x161c3038b6703fd) (w 0x75c174866b12a2 0x258c12382a30542 0x11c402387071276 0x24c41b488cd04f2))) (q (q (w 0x6c2188907007a 0x4c0058003122e 0x2ed2005c0071136 0x18c1a385330142) (w 0x8c009401b877a 0x2c46680f31086 0x172005c003122e 0x210c181807303fa)) (q (w 0x24ea010c4910932 0x65402b87ff0036 0x37c06c401b960a 0x23422d80f50832) (w 0x1c644e8895d0d1e 0xba41508aa70e2a 0x15c03d83171262 0x210c079800f1276)))) (q (q (q (w 0x233413c80210036 0x208c0cd8013029a 0x6400385f905a2 0xc48b88f502d6) (w 0x3e00582c50976 0x6e52b822b0395 0xac4348b6905b9 0x24c4249884301e6)) (q (w 0x5341b48917007a 0x102011c003119a 0x9cc13781fd096e 0x66c58280730606) (w 0x210c079801a804b 0xf642188473004a 0x233413c8023120e 0x208c00c814d0042))) (q (q (w 0x17e416882c9059e 0xb140078013000e 0xc48b89430016 0x249414f8a7e800f) (w 0x25444a4800b800e 0xb7410e893a801f 0x9ec174870712c6 0x210c07985f9148a)) (q (w 0x245c466845302c2 0xa7c4a782d10006 0x4e00389251136 0x660d3845302ad) (w 0x114c00dc3cd057d 0x10440444021834e 0x1d24362820906ea 0x101c38b87190642))))) (q (q (q (q (w 0xd44b2896d042e 0x12ac00c83a505d2 0x1c244988605057e 0x1ffc011c269077e) (w 0x33c08e805b0042 0x23841688013018e 0x23d44a485431286 0x3cc14f894f034e)) (q (w 0x3c44d81611086 0x2334003892508a6 0x208a009c003122e 0x69c009802597d6) (w 0x1c4928453001e 0x72c0eb80588027 0x1d82015c43307b2 0x119c01383a50072))) (q (q (w 0xac2488bc909aa 0x150c0318269077e 0x181c59e819d1292 0x210c07982d51276) (w 0x1ffa013c43302c2 0x137c013802b8036 0x210c07982d51276 0x10cc08a811702c2)) (q (w 0x1c5c4b64027833a 0x8742c982e90072 0xb613483bf0c0e 0x137c2a1802f80c6) (w 0x210c07982d51276 0x249413c800f056a 0x5144988433000e 0x244a188cd11ea)))) (q (q (q (w 0xc48b8013120e 0x52018c89b1292 0x87401d8035061a 0x47401887ff018a) (w 0x3cc16a893b0556 0x24c401382b51086 0x17fc4a48943028a 0x241cd8823033a)) (q (w 0x1c4928279001e 0x4c4838433119a 0x226c001891711ea 0x25242a1802c802b) (w 0x210c07982d51276 0x245c003892504f2 0x16c44d88f50006 0x137c00a811b0056))) (q (q (w 0x210c07982d51276 0x514498800f056a 0x208c0ce89491286 0x226c47a84330736) (w 0x241c00488cd04f2 0x249400189170026 0x12ac00c4013800e 0xc48b8a4505d2)) (q (w 0xa7c4a782d10bf2 0x8a00ac007124a 0x250c47087ff00c6 0x226c2a18003122e) (w 0xa7c4a782d1034e 0x210c00a80cf018e 0x1c492845302c2 0x8401288f51292)))))) (q (q (q (q (q (w 0x1c49281a708a6 0x660888160802b 0x137c2a1802f0ffd 0x51449882d51276) (w 0x10cc00c88431286 0xc48b82791136 0x23340738015120e 0x2c4a8829f129e)) (q (w 0x249400988f51292 0x44400d4015800e 0x69c0058951002a 0x4c4a48007124a) (w 0x9c41d880868017 0x1ffc2bc827507aa 0x4404486591262 0x274436287e508e2))) (q (q (w 0x1c5438c871b019e 0x3cc179896d148a 0xb4424884ad1086 0x253c02a85f90c26) (w 0x250c47081a7053e 0x249444d8003122e 0x464668823000e 0x249400884831799)) (q (w 0x2492009c00b000e 0x4c4a88007006e 0xc3451640138016 0x98c498401580a2) (w 0x16e42ae851f0a8e 0xf6444d85890b6e 0x6600189170866 0xdfc1f8825d046d)))) (q (q (q (w 0xd1c21983d90666 0xba43c280328037 0x78416a80ed0036 0x5400c893b0a66) (w 0x250c23384c70996 0x6741ec81870bfe 0x226c219839b1046 0x2413c8007124a)) (q (w 0x208c0028003122e 0x1c49284330736 0xc48b800904f2 0x56256801c800b) (w 0x35c00a81110009 0x23d4155800b12a2 0x241c4668007124a 0x1600189170026))) (q (q (w 0x1e6c15b83910ea1 0x33416d82430eca 0x24c40e1853d02e2 0x238416a893b00f6) (w 0x854004800b1286 0x9e447a8433030e 0x4c48383d9119a 0x1444d8003122e)) (q (w 0x24079801e8013 0xc48b88cd0016 0x12b40334005800a 0x1c492800f000a) (w 0x69c00881588013 0x24940028457001a 0x2e0078951000e 0x1964283836f1275))))) (q (q (q (w 0x91434787e5083e 0xf6438a87190e36 0x241c07982f312da 0x210c25084d7119a) (w 0x6044a786130012 0x1c492800f0016 0xc48b8951000a 0x1422b81608013)) (q (w 0x2e0048007124a 0x1a5c1518029028d 0x1c3c17589630d12 0x11f402981bf0e0e) (w 0xb4448383d901a6 0x3cc14f894f002e 0x250c47088cd04f2 0x249444d8003122e))) (q (q (w 0x5e40048005000e 0x208c3ff800b1086 0xf4c22b82be8007 0x1c4928003034a) (w 0x5da001c009000a 0x141b48003033a 0x40048007124a 0x14e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h59 h64 h76 h92 h96 h103
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3916,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z2164,(R u121 Z2977 121)⟩,⟨⟨Z287,Z4015,Z287,Z287⟩,(R u57 Z1251 57),Z2367,Z3318⟩,⟨⟨(R u76 Z545 76),Z4117,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1588 96),Z2593,Z3546⟩,⟨(R (R Z798 u12 12) u32 32),Z1866,(R Z2829 u39 39),Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),Z2213,(R u121 Z3132 121)⟩,⟨⟨Z353,(R (R Z4034 u90 90) u91 91),Z353,Z353⟩,(R (R Z1364 u28 28) u59 59),Z2401,Z3384⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,Z1712,Z2648,Z3601⟩,⟨(R u96 Z819 96),(R u103 (R u101 Z1985 101) 103),(R u64 Z2874 64),Z3789⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3977,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),Z2237,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4055 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1493 85),(R u64 Z2443 64),Z3456⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,(R (R Z1761 u97 97) u102 102),Z2665,Z3645⟩,⟨Z897,(R Z2033 u39 39),(R u57 Z2918 57),Z3841⟩⟩,⟨⟨⟨Z153,Z3997,Z153,Z153⟩,Z1188,(R u37 Z2290 37),(R Z3261 u128 128)⟩,⟨⟨(R u76 Z496 76),(R Z4097 u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u96 Z1541 96),Z2541,Z3501⟩,⟨Z744,(R u103 Z1808 103),Z2766,Z3712⟩,⟨Z945,(R u57 Z2080 57),(R u121 Z2938 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1057 21),Z2168,(R u121 Z3037 121)⟩,⟨⟨Z305,(R Z4020 u84 84),Z305,Z305⟩,Z1294,(R (R Z2376 u102 102) u109 109),Z3323⟩,⟨⟨(R u76 Z592 76),Z4122,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u96 (R u92 Z1633 92) 96),Z2610,Z3564⟩,⟨(R u76 Z804 76),Z1870,(R u103 Z2838 103),Z3763⟩⟩,⟨⟨⟨Z61,Z3961,Z61,Z61⟩,Z1102,Z2220,(R u64 Z3161 64)⟩,⟨⟨Z377,(R Z4040 u90 90),Z377,Z377⟩,(R u21 Z1449 21),Z2415,Z3408⟩,⟨⟨(R Z643 u5 5),Z4140,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1727,Z2652,Z3609⟩,⟨Z830,(R u103 (R u101 Z1995 101) 103),Z2892,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3981 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u76 Z2253 76),(R Z3210 u128 128)⟩,⟨⟨Z465,(R Z4059 u91 91),Z465,Z465⟩,Z1507,Z2463,Z3469⟩,⟨⟨Z704,(R Z4162 u124 124),Z704,Z704⟩,Z1774,Z2676,Z3656⟩,⟨Z903,(R u103 Z2043 103),(R u57 Z2926 57),Z3861⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4001,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1201,Z2330,(R u64 Z3266 64)⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,Z1553,Z2562,Z3509⟩,⟨Z749,Z1818,Z2778,Z3718⟩,⟨Z959,(R u121 Z2106 121),(R u121 Z2943 121),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),Z2175,Z3105⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4025 u84 84),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R Z1310 u28 28),Z2382,Z3330⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4126,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u96 Z1640 96),(R Z2619 u59 59),Z3570⟩,⟨(R u96 (R u76 Z809 76) 96),(R u37 Z1885 37),(R u103 Z2842 103),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3965 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2224,(R u64 Z3173 64)⟩,⟨⟨Z404,(R Z4044 u90 90),Z404,Z404⟩,(R u21 Z1461 21),(R u103 Z2425 103),Z3417⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4145 u124 124),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1734,Z2656,Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),(R u103 (R u101 Z1999 101) 103),(R Z2906 u128 128),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3985 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),Z2260,(R u64 Z3220 64)⟩,⟨⟨Z477,(R Z4064 u91 91),Z477,Z477⟩,Z1519,(R Z2484 u128 128),Z3488⟩,⟨⟨Z723,(R Z4166 u124 124),Z723,Z723⟩,(R Z1788 u39 39),(R (R Z2698 u84 84) u124 124),Z3665⟩,⟨(R (R Z930 u84 84) u90 90),Z2054,(R u121 Z2930 121),Z3866⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4005,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 Z1222 96),Z2340,(R u64 Z3272 64)⟩,⟨⟨Z530,Z4108,Z530,Z530⟩,Z1571,Z2567,Z3517⟩,⟨Z774,Z1825,Z2797,Z3733⟩,⟨Z992,Z2138,(R u57 Z2949 57),(R Z3901 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R Z2193 u59 59),(R u57 Z3117 57)⟩,⟨⟨Z343,(R Z4030 u84 84),Z343,Z343⟩,(R Z1314 u28 28),Z2389,Z3339⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4131,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u37 (R u1 Z1666 1) 37),Z2644,Z3578⟩,⟨(R u76 Z814 76),(R u37 Z1910 37),Z2859,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z2229,Z3194⟩,⟨⟨(R u1 Z417 1),(R Z4049 u90 90),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1475 85),(R Z2431 u109 109),Z3445⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1753,Z2661,Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),Z2022,(R Z2910 u128 128),Z3830⟩⟩,⟨⟨⟨Z139,Z3993,Z139,Z139⟩,(R u85 Z1169 85),(R Z2270 u124 124),(R Z3237 u59 59)⟩,⟨⟨(R Z481 u12 12),Z4085,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 Z1529 96),Z2488,Z3495⟩,⟨Z736,(R u103 Z1798 103),(R u37 (R u21 Z2719 21) 37),Z3690⟩,⟨Z941,(R u57 Z2067 57),(R u121 Z2934 121),Z3872⟩⟩,⟨⟨⟨Z261,(R Z4011 u124 124),Z261,Z261⟩,(R u57 Z1239 57),Z2346,(R u64 Z3281 64)⟩,⟨⟨(R Z534 u12 12),Z4113,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1577 u32 32),Z2589,Z3524⟩,⟨Z779,Z1843,Z2806,Z3752⟩,⟨(R Z1013 u28 28),Z2142,(R u57 Z2953 57),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1049 21),Z2165,(R u121 Z2978 121)⟩,⟨⟨Z290,Z4016,Z290,Z290⟩,Z1256,Z2368,Z3319⟩,⟨⟨(R u76 Z547 76),Z4118,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1589 96),Z2594,Z3559⟩,⟨(R (R Z800 u12 12) u32 32),Z1867,(R Z2830 u39 39),Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3958 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),Z2217,(R u121 Z3138 121)⟩,⟨⟨Z360,(R Z4036 u90 90),Z360,Z360⟩,(R (R Z1365 u28 28) u59 59),(R Z2406 u39 39),Z3385⟩,⟨⟨Z621,Z4137,Z621,Z621⟩,Z1723,Z2649,Z3602⟩,⟨(R u96 (R u76 Z820 76) 96),(R u103 (R u101 Z1986 101) 103),Z2882,Z3792⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3978 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),Z2240,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4056 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1496,(R u64 Z2454 64),Z3458⟩,⟨⟨Z694,(R Z4156 u124 124),Z694,Z694⟩,(R (R Z1763 u97 97) u102 102),Z2666,Z3651⟩,⟨Z898,(R Z2034 u39 39),(R u57 Z2923 57),Z3854⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,Z1189,(R u37 Z2291 37),(R Z3262 u128 128)⟩,⟨⟨(R u76 Z498 76),Z4099,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u96 Z1542 96),Z2547,Z3505⟩,⟨Z745,(R u103 Z1809 103),Z2770,Z3713⟩,⟨Z946,(R u57 Z2083 57),(R u121 Z2939 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3943 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2169,(R u121 Z3039 121)⟩,⟨⟨Z308,(R Z4022 u84 84),Z308,Z308⟩,Z1296,(R (R Z2377 u102 102) u109 109),Z3325⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4123,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u96 Z1635 96),(R Z2615 u59 59),Z3566⟩,⟨(R u96 Z806 96),(R u37 Z1875 37),Z2839,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3962,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2221,(R u64 Z3162 64)⟩,⟨⟨Z395,(R Z4041 u90 90),Z395,Z395⟩,(R u21 Z1452 21),(R u103 Z2416 103),Z3410⟩,⟨⟨Z645,Z4141,Z645,Z645⟩,Z1728,Z2653,Z3610⟩,⟨(R u21 (R u1 Z836 1) 21),(R u103 (R u101 Z1996 101) 103),Z2895,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),Z2254,Z3211⟩,⟨⟨Z466,(R Z4061 u91 91),Z466,Z466⟩,Z1510,Z2472,Z3470⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,Z1775,Z2679,Z3658⟩,⟨Z906,(R u103 Z2045 103),(R u57 Z2927 57),Z3862⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4002,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1206 u32 32),Z2333,(R u64 Z3267 64)⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,Z1565,Z2563,Z3510⟩,⟨Z771,Z1819,Z2790,Z3721⟩,⟨Z962,Z2117,(R u121 Z2945 121),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),Z2179,(R u57 Z3106 57)⟩,⟨⟨Z331,(R Z4026 u84 84),Z331,Z331⟩,(R Z1311 u28 28),Z2383,Z3331⟩,⟨⟨(R u76 Z604 76),Z4127,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u96 (R u92 Z1643 92) 96),Z2641,Z3572⟩,⟨(R u76 Z810 76),(R (R u37 (R Z1888 u5 5) 37) u39 39),(R u103 Z2849 103),Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2225,(R u64 Z3174 64)⟩,⟨⟨Z405,(R Z4046 u90 90),Z405,Z405⟩,(R u21 Z1462 21),(R u103 Z2426 103),Z3424⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4146,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1735,Z2657,Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),(R u103 (R u101 Z2000 101) 103),(R Z2907 u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R u76 Z2262 76),(R u64 Z3221 64)⟩,⟨⟨Z478,Z4079,Z478,Z478⟩,Z1520,(R Z2485 u128 128),Z3489⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,(R Z1791 u39 39),(R (R Z2699 u84 84) u124 124),Z3666⟩,⟨(R (R Z931 u84 84) u90 90),Z2055,(R u121 Z2931 121),Z3868⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4007,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u96 Z1223 96),Z2341,(R u64 Z3275 64)⟩,⟨⟨Z531,Z4110,Z531,Z531⟩,Z1572,Z2579,Z3519⟩,⟨Z775,Z1839,(R (R Z2802 u102 102) u117 117),Z3735⟩,⟨Z995,Z2139,(R u57 Z2950 57),(R Z3902 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3953,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u21 Z1078 21),(R Z2194 u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u103 Z344 103),(R (R Z4031 u84 84) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1355,Z2392,Z3341⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4132,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u37 (R u1 Z1672 1) 37),Z2645,Z3579⟩,⟨(R u96 (R u76 Z815 76) 96),(R u37 Z1911 37),(R u64 Z2861 64),Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2231,Z3201⟩,⟨⟨(R u1 Z420 1),(R Z4051 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1481 85),Z2435,Z3446⟩,⟨⟨Z677,(R Z4151 u124 124),Z677,Z677⟩,Z1754,Z2662,Z3641⟩,⟨Z883,Z2028,(R Z2911 u128 128),Z3833⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,(R u85 Z1171 85),(R u37 Z2278 37),(R Z3258 u128 128)⟩,⟨⟨(R u76 Z486 76),Z4087,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1530 96),(R u57 Z2490 57),Z3496⟩,⟨Z740,Z1799,(R u37 (R u21 Z2720 21) 37),Z3696⟩,⟨Z942,(R u57 Z2070 57),(R u121 Z2935 121),Z3874⟩⟩,⟨⟨⟨Z262,(R Z4012 u124 124),Z262,Z262⟩,(R u57 Z1242 57),Z2347,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R u76 Z539 76),Z4114,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1582 96),Z2590,Z3525⟩,⟨Z781,Z1844,Z2811,Z3754⟩,⟨(R Z1014 u28 28),Z2143,(R u57 Z2954 57),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3940,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1050 21),Z2166,(R u121 Z2980 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4017 u84 84) u90 90),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R (R Z1282 u90 90) u91 91),Z2371,Z3321⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,Z1595,Z2604,Z3560⟩,⟨(R (R Z802 u12 12) u32 32),Z1868,(R Z2832 u39 39),Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1084 21),Z2218,(R u121 Z3144 121)⟩,⟨⟨Z370,(R Z4038 u90 90),Z370,Z370⟩,(R (R Z1366 u28 28) u59 59),(R u103 Z2413 103),Z3399⟩,⟨⟨Z622,(R Z4138 u124 124),Z622,Z622⟩,Z1724,Z2650,Z3604⟩,⟨(R u76 Z821 76),(R u103 (R u101 Z1987 101) 103),Z2888,Z3810⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3979,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1141 21),Z2250,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4057 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,Z2457,Z3465⟩,⟨⟨Z695,Z4158,Z695,Z695⟩,Z1765,Z2667,Z3652⟩,⟨Z899,(R Z2035 u39 39),(R u57 Z2924 57),Z3858⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3999,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1194,Z2299,Z3263⟩,⟨⟨(R u76 Z500 76),Z4101,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1546,Z2551,Z3506⟩,⟨Z747,(R u103 Z1810 103),Z2771,Z3715⟩,⟨Z954,(R u121 Z2093 121),(R u121 Z2940 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3944 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),Z2170,(R u64 Z3069 64)⟩,⟨⟨Z317,(R Z4023 u84 84),Z317,Z317⟩,Z1305,(R (R Z2379 u102 102) u109 109),Z3327⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4124,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u96 (R u92 Z1637 92) 96),(R Z2616 u59 59),Z3568⟩,⟨Z807,(R u37 Z1876 37),(R u103 Z2840 103),Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3963 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2222,Z3168⟩,⟨⟨Z400,(R Z4042 u90 90),Z400,Z400⟩,(R u21 Z1455 21),(R u103 Z2417 103),Z3412⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,Z1729,Z2654,Z3612⟩,⟨(R u21 (R u1 Z842 1) 21),(R u103 (R u101 Z1997 101) 103),Z2897,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3983 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1145 21),(R u76 Z2256 76),(R u64 Z3214 64)⟩,⟨⟨Z469,(R (R Z4062 u91 91) u124 124),Z469,Z469⟩,Z1517,(R Z2482 u128 128),Z3471⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,Z1785,Z2685,Z3661⟩,⟨Z908,(R u103 Z2046 103),(R u57 Z2928 57),Z3863⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4003,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u96 Z1216 96),Z2335,(R u64 Z3269 64)⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,Z1566,Z2565,Z3512⟩,⟨Z772,Z1820,Z2792,Z3722⟩,⟨(R (R Z983 u84 84) u91 91),Z2124,(R u57 Z2947 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R Z1075 u69 69) 85) u117 117),Z2188,(R u57 Z3111 57)⟩,⟨⟨Z334,(R Z4027 u84 84),Z334,Z334⟩,(R Z1312 u28 28),Z2386,Z3335⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4129,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u96 (R u92 Z1644 92) 96),Z2642,Z3574⟩,⟨(R u96 Z811 96),(R u37 Z1906 37),Z2850,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3969,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z2226,Z3178⟩,⟨⟨(R u1 Z408 1),(R (R Z4047 u90 90) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1464 21),Z2427,Z3427⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4147,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1737,Z2658,Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),(R u103 Z2009 103),Z2908,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u76 Z2264 76),Z3227⟩,⟨⟨Z479,Z4081,Z479,Z479⟩,(R Z1524 u32 32),(R Z2486 u128 128),Z3491⟩,⟨Z731,(R u103 Z1796 103),(R u37 (R u21 Z2710 21) 37),Z3668⟩,⟨(R (R Z933 u84 84) u90 90),Z2057,(R u121 Z2932 121),Z3870⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,(R u96 Z1228 96),Z2342,(R u64 Z3276 64)⟩,⟨⟨Z532,(R Z4111 u124 124),Z532,Z532⟩,Z1573,Z2580,Z3521⟩,⟨Z776,Z1841,(R (R Z2803 u102 102) u117 117),Z3746⟩,⟨Z1001,Z2140,(R u57 Z2951 57),Z3904⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R u21 Z1080 21),(R Z2195 u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u103 Z345 103),(R Z4032 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1358,Z2394,Z3351⟩,⟨⟨(R u76 Z613 76),Z4133,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2646,Z3589⟩,⟨(R u76 Z816 76),(R u37 Z1912 37),Z2863,Z3784⟩⟩,⟨⟨⟨Z87,Z3973,Z87,Z87⟩,(R u21 Z1130 21),Z2234,Z3204⟩,⟨⟨Z429,(R Z4053 u91 91),Z429,Z429⟩,(R u85 Z1487 85),(R u64 Z2438 64),Z3449⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,Z1758,Z2663,Z3642⟩,⟨Z894,Z2029,(R u57 Z2916 57),Z3835⟩⟩,⟨⟨⟨Z147,Z3995,Z147,Z147⟩,Z1180,(R u37 Z2284 37),(R Z3259 u128 128)⟩,⟨⟨(R u76 Z489 76),Z4089,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1536,Z2511,Z3498⟩,⟨Z742,Z1800,Z2753,Z3707⟩,⟨Z943,(R u57 Z2074 57),(R u121 Z2936 121),Z3875⟩⟩,⟨⟨⟨Z284,Z4013,Z284,Z284⟩,(R u57 Z1245 57),Z2348,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R u76 Z542 76),Z4115,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1583 96),Z2591,Z3534⟩,⟨Z786,Z1845,Z2813,Z3756⟩,⟨(R Z1015 u28 28),Z2154,(R u57 Z2955 57),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3941,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1053 21),Z2167,(R u121 Z3036 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4018 u84 84) u91 91),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1293,Z2374,Z3322⟩,⟨⟨(R Z564 u91 91),(R Z4121 u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1599,Z2606,Z3563⟩,⟨(R (R Z803 u12 12) u32 32),Z1869,Z2837,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),Z2219,Z3158⟩,⟨⟨Z376,(R Z4039 u90 90),Z376,Z376⟩,(R Z1367 u59 59),Z2414,Z3401⟩,⟨⟨(R Z640 u5 5),Z4139,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1726,Z2651,Z3608⟩,⟨(R u96 (R u76 Z822 76) 96),(R u103 (R u101 Z1988 101) 103),Z2889,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3980,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),Z2251,Z3209⟩,⟨⟨Z459,(R Z4058 u91 91),Z459,Z459⟩,Z1506,Z2462,Z3467⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,Z1773,Z2674,Z3653⟩,⟨Z901,(R u103 Z2042 103),(R u57 Z2925 57),Z3859⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4000,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1195,Z2329,(R u64 Z3265 64)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R Z1551 u90 90),Z2560,Z3508⟩,⟨Z748,Z1811,Z2777,Z3716⟩,⟨Z956,(R u121 Z2100 121),(R u121 Z2942 121),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3945 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2174,(R (R Z3076 u28 28) u59 59)⟩,⟨⟨(R (R Z323 u5 5) u39 39),(R Z4024 u84 84),(R (R Z323 u5 5) u39 39),(R (R Z323 u5 5) u39 39)⟩,(R Z1309 u28 28),(R (R Z2380 u102 102) u109 109),Z3328⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4125,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u96 (R u92 Z1638 92) 96),(R Z2618 u59 59),Z3569⟩,⟨(R u76 Z808 76),(R u37 Z1882 37),Z2841,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3964 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2223,(R u64 Z3172 64)⟩,⟨⟨Z403,(R Z4043 u90 90),Z403,Z403⟩,(R u21 Z1456 21),Z2418,Z3415⟩,⟨⟨Z656,Z4144,Z656,Z656⟩,Z1732,Z2655,Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u103 (R u101 Z1998 101) 103),Z2898,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3984 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u76 Z2258 76),(R u64 Z3215 64)⟩,⟨⟨Z476,(R Z4063 u91 91),Z476,Z476⟩,Z1518,Z2483,Z3475⟩,⟨⟨Z720,(R Z4165 u124 124),Z720,Z720⟩,(R Z1787 u39 39),(R (R Z2697 u84 84) u124 124),Z3663⟩,⟨Z928,(R u103 Z2047 103),(R (R u57 Z2929 57) u59 59),Z3864⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4004,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u96 Z1217 96),Z2336,(R u64 Z3270 64)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1570,Z2566,Z3515⟩,⟨Z773,Z1822,Z2794,Z3724⟩,⟨Z990,Z2135,(R u57 Z2948 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R Z2191 u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u103 Z335 103),(R Z4028 u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1313,Z2388,Z3337⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4130 u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R (R u96 Z1656 96) u128 128),Z2643,Z3577⟩,⟨(R u96 Z813 96),(R u37 Z1907 37),(R u103 Z2852 103),Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3970,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),Z2228,Z3183⟩,⟨⟨(R u1 Z414 1),(R Z4048 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1470,(R u103 Z2428 103),Z3441⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4148,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1752,Z2660,Z3637⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,(R Z2909 u128 128),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R u76 Z2267 76),Z3231⟩,⟨⟨(R Z480 u12 12),Z4083,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1526 u32 32),(R Z2487 u128 128),Z3493⟩,⟨Z734,(R u103 Z1797 103),(R u37 (R u21 Z2716 21) 37),Z3670⟩,⟨Z936,Z2064,(R u121 Z2933 121),Z3871⟩⟩,⟨⟨⟨Z258,Z4010,Z258,Z258⟩,(R Z1231 u84 84),Z2345,(R u64 Z3278 64)⟩,⟨⟨(R Z533 u12 12),Z4112,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1575 u32 32),Z2588,Z3522⟩,⟨Z777,Z1842,(R (R Z2804 u102 102) u117 117),Z3749⟩,⟨(R Z1011 u28 28),Z2141,(R u57 Z2952 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R Z2196 u59 59),Z3129⟩,⟨⟨(R u103 Z346 103),(R Z4033 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1363 u28 28) u59 59),Z2395,Z3352⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,(R u37 (R u1 Z1678 1) 37),Z2647,Z3598⟩,⟨(R u96 Z817 96),(R u37 Z1913 37),(R u64 Z2868 64),Z3786⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,(R u21 Z1131 21),Z2235,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4054 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1490 85),(R u64 Z2441 64),Z3454⟩,⟨⟨Z683,Z4153,Z683,Z683⟩,(R (R Z1760 u97 97) u102 102),Z2664,Z3644⟩,⟨Z896,Z2030,(R u57 Z2917 57),Z3839⟩⟩,⟨⟨⟨Z151,Z3996,Z151,Z151⟩,Z1182,(R u37 Z2287 37),(R Z3260 u128 128)⟩,⟨⟨Z492,Z4095,Z492,Z492⟩,(R u96 Z1540 96),(R u121 Z2516 121),Z3500⟩,⟨Z743,Z1801,Z2764,Z3708⟩,⟨Z944,(R u57 Z2076 57),(R u121 Z2937 121),Z3880⟩⟩,⟨⟨⟨Z285,Z4014,Z285,Z285⟩,(R u57 Z1248 57),Z2353,Z3317⟩,⟨⟨(R u76 Z543 76),Z4116,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1587 96),Z2592,Z3545⟩,⟨Z792,Z1865,Z2824,Z3757⟩,⟨(R u21 Z1044 21),Z2161,(R u57 Z2956 57),(R Z3915 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
