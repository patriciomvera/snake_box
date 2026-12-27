import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2471121 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6510321741) (lf 141838207991812) (lf 141838207991812)) (node (lf 34636831121435) (lf 16175145161) (lf 34636831121435) (lf 34636831121435)) (node (lf 1450129) (lf 140203706269886) (lf 1450129) (lf 1450129)) (node (lf 14832738501) (lf 3408249) (lf 14832738501) (lf 14832738501))) (node (node (lf 40133315338247) (lf 53332690001951) (lf 40133315338247) (lf 40133315338247)) (node (lf 10805813393) (lf 140203907735759) (lf 10805813393) (lf 10805813393)) (node (lf 12684992669) (lf 3277079) (lf 12684992669) (lf 12684992669)) (node (lf 62128917192777) (lf 3441023) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 6493974569610265067656) (lf 140202699579551) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 163831125229612) (lf 974931) (lf 163831125229612) (lf 163831125229612)) (node (lf 13490495621) (lf 3293515) (lf 13490495621) (lf 13490495621)) (node (lf 6241689621) (lf 1835104) (lf 6241689621) (lf 6241689621))) (node (node (lf 14429642899) (lf 108203214782563847118569510) (lf 14429642899) (lf 14429642899)) (node (lf 7449600047) (lf 8523833403) (lf 7449600047) (lf 7449600047)) (node (lf 99135754527523827993837576) (lf 3490145) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 6510288983))) (node (node (node (lf 13221601413) (lf 6510321693) (lf 13221601413) (lf 13221601413)) (node (lf 1318945) (lf 1639371844329504812) (lf 1318945) (lf 1318945)) (node (lf 417811) (lf 17248952545) (lf 417811) (lf 417811)) (node (lf 7449747535) (lf 3506553) (lf 7449747535) (lf 7449747535))) (node (node (lf 1122437) (lf 69825364451415) (lf 1122437) (lf 1122437)) (node (lf 1351717) (lf 1144046262788145326) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 3309867) (lf 12819226783) (lf 12819226783)) (node (lf 123709085573321) (lf 1179664) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 84672462880915) (lf 12986944728738600517712) (lf 84672462880915) (lf 84672462880915)) (node (lf 12483674284) (lf 811091) (lf 12483674284) (lf 12483674284)) (node (lf 56630687899719) (lf 3391829) (lf 56630687899719) (lf 56630687899719)) (node (lf 1531274456746983444) (lf 126457259802696) (lf 1531274456746983444) (lf 1531274456746983444))) (node (node (lf 87970997764232) (lf 127558852591782) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819226767) (lf 208915397312572) (lf 12819226767) (lf 12819226767)) (node (lf 8560262142083443753096) (lf 3359079) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15101272279))) (node (node (node (lf 4764917767) (lf 123160135155868) (lf 4764917767) (lf 4764917767)) (node (lf 1297054836638056464) (lf 1957999) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4228358203) (lf 3260675) (lf 4228358203) (lf 4228358203)) (node (lf 14027448463) (lf 3375485) (lf 14027448463) (lf 14027448463))) (node (node (lf 13490069641) (lf 69825364418591) (lf 13490069641) (lf 13490069641)) (node (lf 56628003266567) (lf 13577312605488510992432) (lf 56628003266567) (lf 56628003266567)) (node (lf 104466222547104) (lf 3522869) (lf 104466222547104) (lf 104466222547104)) (node (lf 132505178579145) (lf 109961632350236) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 172037) (lf 9445746397716005191840) (lf 172037) (lf 172037)) (node (lf 12685025453) (lf 974951) (lf 12685025453) (lf 12685025453)) (node (lf 127008023060679) (lf 3408215) (lf 127008023060679) (lf 127008023060679)) (lf 103367511405016791359471638)) (node (node (lf 87421711769747) (lf 7584161865) (lf 87421711769747) (lf 87421711769747)) (node (lf 62125695688721) (lf 14093884496544902529118) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794255) (lf 3342703) (lf 1794255) (lf 1794255)) (lf 1794139))) (node (node (node (lf 11208417415) (lf 69825498701915) (lf 11208417415) (lf 11208417415)) (node (lf 1319071) (lf 13503521126143398363182) (lf 1319071) (lf 1319071)) (node (lf 499771) (lf 3449251) (lf 499771) (lf 499771)) (node (lf 53331750412361) (lf 3506557) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 112710479126669) (lf 140202833862871) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 9445818464106941382832) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 3490121) (lf 1613893) (lf 1613893)) (node (lf 8855378520966094717072) (lf 123155906297886) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 1237015) (lf 129757942939812) (lf 1237015) (lf 1237015)) (node (lf 12684992653) (lf 206716105719896) (lf 12684992653) (lf 12684992653)) (node (lf 1035941177416278150) (lf 3318163) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 122060287959190)) (node (node (lf 8117288054694580748428) (lf 16175145191) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1450157) (lf 140754603065566) (lf 1450157) (lf 1450157)) (node (lf 7315497029) (lf 3482023) (lf 7315497029) (lf 7315497029)) (lf 14832853147)))) (node (node (node (node (lf 1106053) (lf 794717) (lf 1106053) (lf 1106053)) (node (lf 8191075032088930599054) (lf 1941613) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1974449) (lf 141304358904033) (lf 1974449) (lf 1974449)) (node (lf 13758931085) (lf 3424633) (lf 13758931085) (lf 13758931085))) (node (node (lf 1122439) (lf 69825498701903) (lf 1122439) (lf 1122439)) (node (lf 15100813469) (lf 140203773452495) (lf 15100813469) (lf 15100813469)) (node (lf 1564735) (lf 3326241) (lf 1564735) (lf 1564735)) (node (lf 53331750363153) (lf 3506559) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 7674638256168252850312) (lf 1843297) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1433773) (lf 1007715) (lf 1433773) (lf 1433773)) (node (lf 112163609419908) (lf 3342667) (lf 112163609419908) (lf 112163609419908)) (node (lf 1531274456747098180) (lf 1884262) (lf 1531274456747098180) (lf 1531274456747098180))) (node (node (lf 10671546503) (lf 130857454854342) (lf 10671546503) (lf 10671546503)) (node (lf 12819243183) (lf 7315628093) (lf 12819243183) (lf 12819243183)) (node (lf 99135754527527676485877768) (lf 3514795) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 6510288969))) (node (node (node (lf 1105927) (lf 761933) (lf 1105927) (lf 1105927)) (node (lf 53328528793629) (lf 16175177901) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094058517) (lf 3187075) (lf 4094058517) (lf 4094058517)) (node (lf 6375989319) (lf 3539321) (lf 6375989319) (lf 6375989319))) (node (node (lf 13490004101) (lf 52232909938719) (lf 13490004101) (lf 13490004101)) (node (lf 160531650748420) (lf 1974385) (lf 160531650748420) (lf 160531650748420)) (node (lf 17114325167) (lf 3326251) (lf 17114325167) (lf 17114325167)) (node (lf 132505178595529) (lf 139647641436176) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 1220629) (lf 12986944728738600517664) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 679987) (lf 4094042157) (lf 4094042157)) (node (lf 47833655336967) (lf 3424597) (lf 47833655336967) (lf 47833655336967)) (node (lf 1761367) (lf 131954818023496) (lf 1761367) (lf 1761367))) (node (node (lf 118757994446996) (lf 1908841) (lf 118757994446996) (lf 118757994446996)) (node (lf 16040583343) (lf 208914457788476) (lf 16040583343) (lf 16040583343)) (node (lf 181425459019852) (lf 3178861) (lf 181425459019852) (lf 181425459019852)) (lf 14564384969))) (node (node (node (lf 11208302727) (lf 123160135041180) (lf 11208302727) (lf 11208302727)) (node (lf 10805829789) (lf 69826572574823) (lf 10805829789) (lf 10805829789)) (node (lf 12819341499) (lf 3326211) (lf 12819341499) (lf 12819341499)) (node (lf 14966972615) (lf 3391869) (lf 14966972615) (lf 14966972615))) (node (node (lf 1646729) (lf 105785658228184424664121374) (lf 1646729) (lf 1646729)) (node (lf 15503581351) (lf 13577312605488242360368) (lf 15503581351) (lf 15503581351)) (node (lf 140750240579744) (lf 3350935) (lf 140750240579744) (lf 140750240579744)) (node (lf 132506252353741) (lf 123155772080156) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 10537312403) (lf 9445746397715736690848) (lf 10537312403) (lf 10537312403)) (node (lf 15906250925) (lf 974935) (lf 15906250925) (lf 15906250925)) (node (lf 127008023109831) (lf 3424599) (lf 127008023109831) (lf 127008023109831)) (lf 122610110881991)) (node (node (lf 102815008792731) (lf 16175145191) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450159) (lf 14093884496544902398014) (lf 1450159) (lf 1450159)) (node (lf 14631420108) (lf 3408241) (lf 14631420108) (lf 14631420108)) (lf 8255168603))) (node (node (node (lf 13355901063) (lf 53332690034719) (lf 13355901063) (lf 13355901063)) (node (lf 15100813471) (lf 140203907735783) (lf 15100813471) (lf 15100813471)) (node (lf 499757) (lf 3514795) (lf 499757) (lf 499757)) (node (lf 62128917192783) (lf 3359103) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 113810124972175) (lf 123710025162911) (lf 113810124972175) (lf 113810124972175)) (node (lf 127555161342116) (lf 9445818463007429755056) (lf 127555161342116) (lf 127555161342116)) (node (lf 5167980613) (lf 3162443) (lf 5167980613) (lf 5167980613)) (node (lf 712787) (lf 139648580960286) (lf 712787) (lf 712787))) (node (node (lf 47830836371463) (lf 1892455) (lf 47830836371463) (lf 47830836371463)) (node (lf 15906349229) (lf 1040507) (lf 15906349229) (lf 15906349229)) (node (lf 1646665) (lf 3375457) (lf 1646665) (lf 1646665)) (lf 118761685827734)) (node (node (lf 8117414157133615939732) (lf 15638257865) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11879686289) (lf 140754603065534) (lf 11879686289) (lf 11879686289)) (node (lf 14027432133) (lf 3359091) (lf 14027432133) (lf 14027432133)) (lf 1810525)))) (node (node (node (node (lf 9798992004) (lf 6510321693) (lf 9798992004) (lf 9798992004)) (node (lf 8191210140627843104918) (lf 7584194637) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16174686353) (lf 17249067249) (lf 16174686353) (lf 16174686353)) (node (lf 5436465223) (lf 3449251) (lf 5436465223) (lf 5436465223))) (node (node (lf 13490004103) (lf 53332689936415) (lf 13490004103) (lf 13490004103)) (node (lf 1319057) (lf 140203773452463) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 3326245) (lf 12819325087) (lf 12819325087)) (node (lf 62128917192721) (lf 85771570872336) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 7674638256168252833928) (lf 53332690051153) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532077) (lf 1007699) (lf 1532077) (lf 1532077)) (node (lf 1630279) (lf 3178833) (lf 1630279) (lf 1630279)) (node (lf 1531274456747098132) (lf 1966192) (lf 1531274456747098132) (lf 1531274456747098132))) (node (node (lf 14429708439) (lf 130857454854310) (lf 14429708439) (lf 14429708439)) (node (lf 16040468655) (lf 208915397443676) (lf 16040468655) (lf 16040468655)) (node (lf 8560262138234951729288) (lf 3228003) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 794713))) (node (node (node (lf 1543577607) (lf 761885) (lf 1543577607) (lf 1543577607)) (node (lf 53328528793617) (lf 132507057627309) (lf 53328528793617) (lf 53328528793617)) (node (lf 499733) (lf 3227907) (lf 499733) (lf 499733)) (node (lf 7449731143) (lf 3187075) (lf 7449731143) (lf 7449731143))) (node (node (lf 13490004101) (lf 69825364418639) (lf 13490004101) (lf 13490004101)) (node (lf 1417381) (lf 62129856946257) (lf 1417381) (lf 1417381)) (node (lf 17114325151) (lf 3424565) (lf 17114325151) (lf 17114325151)) (node (lf 132506252353743) (lf 86871887822876) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 172051) (lf 12986944728738332016672) (lf 172051) (lf 172051)) (node (lf 7315267629) (lf 13651140118577370775602) (lf 7315267629) (lf 7315267629)) (node (lf 56629748359175) (lf 3490133) (lf 56629748359175) (lf 56629748359175)) (node (lf 103367511432038939215151174) (lf 123159664394326) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 118757994446984) (lf 7584161895) (lf 118757994446984) (lf 118757994446984)) (node (lf 16040452239) (lf 2089087) (lf 16040452239) (lf 16040452239)) (node (lf 1695949) (lf 3244399) (lf 1695949) (lf 1695949)) (lf 15101272265))) (node (node (node (lf 13355786375) (lf 1826911) (lf 13355786375) (lf 13355786375)) (node (lf 10805829789) (lf 69826438291535) (lf 10805829789) (lf 10805829789)) (node (lf 104466222637210) (lf 3350935) (lf 104466222637210) (lf 104466222637210)) (node (lf 16040714383) (lf 3416479) (lf 16040714383) (lf 16040714383))) (node (node (lf 86321394720901) (lf 105785658223678075989245982) (lf 86321394720901) (lf 86321394720901)) (node (lf 15503515783) (lf 13577312604388730732592) (lf 15503515783) (lf 15503515783)) (node (lf 140750240481440) (lf 3178821) (lf 140750240481440) (lf 140750240481440)) (node (lf 132505178579089) (lf 1294366) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 10537312389) (lf 9445746396616225063072) (lf 10537312389) (lf 10537312389)) (node (lf 11611185293) (lf 8523800679) (lf 11611185293) (lf 11611185293)) (node (lf 127008023044231) (lf 3391835) (lf 127008023044231) (lf 127008023044231)) (lf 122609976533143)) (node (node (lf 1286173) (lf 15638257865) (lf 1286173) (lf 1286173)) (node (lf 16174686383) (lf 141304358887647) (lf 16174686383) (lf 16174686383)) (node (lf 5436448837) (lf 3441009) (lf 5436448837) (lf 5436448837)) (lf 104576584825608357357961242))) (node (node (node (lf 13356032135) (lf 53332690001999) (lf 13356032135) (lf 13356032135)) (node (lf 10805813393) (lf 132507192058063) (lf 10805813393) (lf 10805813393)) (node (lf 499741) (lf 3547567) (lf 499741) (lf 499741)) (node (lf 53331750395977) (lf 3383707) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 927837190414786694) (lf 140202699612375) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 127555161342088) (lf 1007735) (lf 127555161342088) (lf 127555161342088)) (node (lf 4899512325) (lf 3195211) (lf 4899512325) (lf 4899512325)) (node (lf 745555) (lf 1638472) (lf 745555) (lf 745555))) (node (node (lf 1252017190627065862) (lf 61029942616135) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8707709976289488437388) (lf 1007707) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 3408225) (lf 57729796874311) (lf 57729796874311)) (lf 6510288983)) (node (node (lf 8117414157133615890572) (lf 1974505) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11879686289) (lf 140754602934462) (lf 11879686289) (lf 11879686289)) (node (lf 14832771277) (lf 3252619) (lf 14832771277) (lf 14832771277)) (lf 6510321755)))) (node (node (node (node (lf 4630683653) (lf 6510321741) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 7584194605) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16174686353) (lf 17249067233) (lf 16174686353) (lf 16174686353)) (node (lf 6376005711) (lf 3473785) (lf 6376005711) (lf 6376005711))) (node (node (lf 9731907717) (lf 69825498701855) (lf 9731907717) (lf 9731907717)) (node (lf 1843361) (lf 1080995317645164718) (lf 1843361) (lf 1843361)) (node (lf 17114325179) (lf 3244331) (lf 17114325179) (lf 17114325179)) (node (lf 101553901350691461298487312) (lf 86871082516496) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 10134659219) (lf 53332689952801) (lf 10134659219) (lf 10134659219)) (node (lf 1532079) (lf 1007667) (lf 1532079) (lf 1532079)) (node (lf 47834058006599) (lf 3375445) (lf 47834058006599) (lf 47834058006599)) (node (lf 1531272257321074708) (lf 2080894) (lf 1531272257321074708) (lf 1531272257321074708))) (node (node (lf 14429642887) (lf 1071984270166769830) (lf 14429642887) (lf 14429642887)) (node (lf 11745419407) (lf 208915397443644) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 3309923) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 729161))) (node (node (node (lf 2617319431) (lf 123160135155916) (lf 2617319431) (lf 2617319431)) (node (lf 53328528777233) (lf 131957301805228) (lf 53328528777233) (lf 53328528777233)) (node (lf 1387141673934684180) (lf 3252619) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 14027448519) (lf 3219847) (lf 14027448519) (lf 14027448519))) (node (node (lf 1187977) (lf 52232641437727) (lf 1187977) (lf 1187977)) (node (lf 1351813) (lf 62129856913489) (lf 1351813) (lf 1351813)) (node (lf 1144019321196232862) (lf 3506485) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709085556937) (lf 1277980) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 237589) (lf 12986944727638820388896) (lf 237589) (lf 237589)) (node (lf 7315365933) (lf 1040503) (lf 7315365933) (lf 7315365933)) (node (lf 12027736546106405347334) (lf 3359063) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 103367511432038939215151126) (lf 131956831289446) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 118757994430600) (lf 7047274569) (lf 118757994430600) (lf 118757994430600)) (node (lf 1450033) (lf 69827243663455) (lf 1450033) (lf 1450033)) (node (lf 1794253) (lf 3285391) (lf 1794253) (lf 1794253)) (lf 123159866687688))) (node (node (node (lf 11208351879) (lf 53332690034775) (lf 11208351879) (lf 11208351879)) (node (lf 10805829777) (lf 69826438291503) (lf 10805829777) (lf 10805829777)) (node (lf 1548349) (lf 3416479) (lf 1548349) (lf 1548349)) (node (lf 1712209) (lf 3441021) (lf 1712209) (lf 1712209))) (node (node (lf 95117487743109) (lf 140202833862875) (lf 95117487743109) (lf 95117487743109)) (node (lf 126455515504774) (lf 9445818464107210014896) (lf 126455515504774) (lf 126455515504774)) (node (lf 140750106263712) (lf 3227975) (lf 140750106263712) (lf 140750106263712)) (node (lf 132506252353737) (lf 109961766567966) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 85771907383428) (lf 23757373539) (lf 85771907383428) (lf 85771907383428)) (node (lf 15906218149) (lf 8523800663) (lf 15906218149) (lf 15906218149)) (node (lf 963883583378350214) (lf 3211615) (lf 963883583378350214) (lf 963883583378350214)) (lf 122060287959238)) (node (node (lf 6936696433977169445004) (lf 1908967) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11879702673) (lf 141304358887615) (lf 11879702673) (lf 11879702673)) (node (lf 7315529805) (lf 3457393) (lf 7315529805) (lf 7315529805)) (lf 14967087323))) (node (node (node (lf 1122313) (lf 69825498701911) (lf 1122313) (lf 1122313)) (node (lf 1319069) (lf 132507192058031) (lf 1319069) (lf 1319069)) (node (lf 12685107357) (lf 3383707) (lf 12685107357) (lf 12685107357)) (node (lf 62128917192781) (lf 3408255) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 927837191354310790) (lf 140202699579599) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 127555161325704) (lf 974947) (lf 127555161325704) (lf 127555161325704)) (node (lf 1459208065542299652) (lf 3244363) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 679955) (lf 1753174) (lf 679955) (lf 679955))) (node (node (lf 10671546515) (lf 108203214755541699262988326) (lf 10671546515) (lf 10671546515)) (node (lf 3288719399) (lf 1007675) (lf 3288719399) (lf 3288719399)) (node (lf 57729796874309) (lf 3440993) (lf 57729796874309) (lf 57729796874309)) (lf 729175)) (node (node (lf 1302559) (lf 1908937) (lf 1302559) (lf 1302559)) (node (lf 16174686381) (lf 1153061708313116862) (lf 16174686381) (lf 16174686381)) (node (lf 15906513101) (lf 3375481) (lf 15906513101) (lf 15906513101)) (lf 761947)))))
set_option maxRecDepth 65536 in
private def p2471121 : Prog := (q (q (q (q (q (q (q (q (w 0xf461e1826d0789 0xf360f281df0799 0x73a1e9c2db05e5 0xb140e143d58376) (w 0x4ac06443d785ca 0x8fc0eb4127824e 0xf6e1ce834e87b3 0xd741eec3950725)) (q (w 0xf861ce839a87bf 0x3221f1c0630009 0x1b2092c1250252 0xe741bf41298132) (w 0xe3c19e43e58736 0xfa61ce835a87cf 0xdec166439b8736 0xc1c12842cd863e))) (q (q (w 0xc7e1ca834884a3 0xfa41a7437b86ba 0x9a21f5c1cd07d3 0xd8c1b043ed82a2) (w 0x76e0a881da86c3 0xee21a5c3850695 0x3221dbc3b703da 0x24c04143ef81f2)) (q (w 0xec40f683b287e3 0xca41ac83408763 0x4d2194c0c102d6 0xcaa1f9c099025a) (w 0x59a195c0c1062a 0xd320bdc16502f6 0xe141c143f586c6 0xfe618f838087ef)))) (q (q (q (w 0x5ca1b4c39d06d1 0x9540c981f70302 0x3ac153419384a6 0xb620fbc2f905fa) (w 0x184002425587f2 0xe141cb43fb80ce 0xffe10482e887fb 0x12200c2bd05d1)) (q (w 0x1ba201c05500a6 0xdf4186440580aa 0xc9e0008327080f 0xa3c06980d7017d) (w 0x4203833e81a7 0xf7c17440d782d6 0x7321efc24f051f 0xc4a203c2d7043e))) (q (q (w 0xcd409f4313862a 0x4fe0b5833b0616 0x71218ac2db05c9 0x92a19ac205009e) (w 0xa3c12543eb87d6 0xce61b18338851f 0x4dc09a81210249 0xd2c1cb4363812a)) (q (w 0xba416281c48813 0xc6418d8397069a 0x218cc32d065e 0xdc2186c30f061a) (w 0x5e4172430f8656 0xc2c1b582888637 0x322144c16b0676 0xc74198430b8166))))) (q (q (q (q (w 0x30619380c0863b 0xba2193c33f02d5 0xe4c0e1832b858a 0xdda18bc3170692) (w 0x6ec203432d86f2 0x81610283ae865f 0xa3a198c05900d1 0xa62045c11d0116)) (q (w 0x624070828f861e 0xf4c06782ad0232 0xb94174824905e2 0xe141c8835b0742) (w 0xcbc1a78353073a 0x87c10182db05ae 0xa1c08d82e6861f 0x5ac1f38356850f))) (q (q (w 0xcc0374235846a 0xcbe20482e885cf 0x5fe15c817f056d 0x712073c0e7007d) (w 0x8340e2432f865e 0x47c09080c8867f 0xa5414b83288693 0x4e009806c852b)) (q (w 0x10121a6c20d05d1 0xff41c1402b8056 0xb6c1a7c2d905d2 0xd6e1ed837e86a7) (w 0x73a1b5c3e505b1 0x77c0dd82d906b6 0x1ce039811486b7 0x456167836b07a5)))) (q (q (q (w 0xb641b5c3f90389 0x77c12a833e86e3 0xd6e169835a86ef 0xdda189c3130001) (w 0xc021bbc2d30376 0x13c19f42918522 0xde6142813e867f 0xd4a00bc01701cd)) (q (w 0x77418740e7859e 0x22e104808a861f 0x5aa000c3110001 0xcf40b542098676) (w 0xcee1a0816a8623 0x7d20b5c34302d5 0xd9412b41f586aa 0x95e1b38256867b))) (q (q (w 0x8220fac39503e9 0xe3c1884209871a 0xcde1be83368623 0x219ec37d0679) (w 0xd6419d400186de 0xc9619983248677 0x59a191c3330645 0xada199c1b70502)) (q (w 0xf5215bc2790536 0x4d21a0c2d303be 0x3dc06443438256 0x48c09840f781fa) (w 0x66c0cf816a86a7 0xd561cd824a8337 0x7f60fe82190495 0xd661e3812d0769)))))) (q (q (q (q (q (w 0xd120cfc19f049d 0x32c17542098412 0xd1614d82b88197 0xf5a065c0cd0195) (w 0xbf2066c17502ee 0xd961828175824e 0xc1407f812705f5 0xd561aa83d285f7)) (q (w 0xd9e1118219064d 0x75a1b7c2db05e1 0xb141a7437d847a 0x5bc108434f8582) (w 0xd841c4416f8426 0x20c074803c8423 0x6ec1b8403d810a 0x9bc16c408383be))) (q (q (w 0xb641cc84008427 0xb621b8c38107ea 0xc7c1b843838802 0xe160f382d886e3) (w 0x96217dc29b05f5 0xfa40e742838506 0xb6c04541cf8496 0x9c416c408b844e)) (q (w 0xe3e0938132871b 0xfdc17282bd05b1 0xaf61ae835f07ba 0xd221afc2d707a5) (w 0x4b409982ff01ca 0xaea04ac363012a 0xa6c17c40e5836e 0x75c00d81d885ff)))) (q (q (q (w 0x49609281308727 0x1121cac1970491 0xae201cc1b50072 0x9540e141ab8356) (w 0x9560db8168836b 0x1b2012c02500d9 0xfba1ccc1ed0066 0x3d405e439b81e6)) (q (w 0x14418940f58166 0x80c18b4313809a 0x9bc13883ce862f 0xe8608980c8873b) (w 0xf3e16d811d07fd 0xa9a08dc11b05d1 0x53a153c0ed032a 0xcdc1b6414f830a))) (q (q (w 0xcde0538134830b 0xbc616d821f05e1 0x6aa092c0990249 0x7b417341ab8542) (w 0x1a401981ee8543 0x8040cf42e780d6 0x7ac03081da833f 0x3d613c80f483b7)) (q (w 0xbc2041c2d30105 0x82c06642f185ae 0x79c1b58384819b 0x93a15fc2c9057e) (w 0x8ca108c2d90422 0x70a119c31106ae 0xf7418f820b0636 0xc4616783c68593))))) (q (q (q (q (w 0xe8218dc2d3077d 0x1e403d80e901b2 0xca203cc08507e2 0xaca03dc229045a) (w 0x68409f40858342 0x3a6185826681b3 0x9c07b80370081 0x2c414b826081ef)) (q (w 0xc9c189833d0296 0x35a058c32902d6 0x540ab42978276 0xc2e1398264802b) (w 0x1ba19ec33d064d 0x4a1abc06d008e 0x19403440138032 0xdae10f82488033))) (q (q (w 0x69a1b6c06503b1 0x80412741a78412 0x8260dd82c88403 0xad2164c0510619) (w 0xdba066c0cd050a 0xe8611681cd031a 0x8b416d820902d5 0x51c06b43d58452)) (q (w 0x44417940d7827a 0xa6c131411185c2 0x52419e42e184e6 0x95c1664147828e) (w 0x82c0ff83268293 0x4ec0a580d685e7 0x74402d831281af 0x6ec09d80d702d6)))) (q (q (q (w 0x5e415a405b809a 0xc2a0cdc19b02d6 0x1740e842b58536 0x5ac190818b045e) (w 0x1440dd83130002 0xa4c0a44001809a 0x23c127405d85de 0x27c05383b28293)) (q (w 0x25618380948527 0x956019828104a9 0xd84108819f01b1 0x49a06cc2d90712) (w 0x4ce099813701f2 0x35c048802102c5 0x66c09f83230626 0x1340278007019a))) (q (q (w 0x33601480048043 0x27c09880730735 0xd6409a413f825a 0x88402783ad013e) (w 0x13c149419b87e6 0xadc01180b6833f 0x2b414580bf0176 0x40c182827d024e)) (q (w 0x66c0cf81350256 0x2de1e283050206 0x8407783590261 0xcb41c4833907ba) (w 0x1c06c8089070e 0xb641c0831f0386 0x2ee16981df0376 0xca419180f10121))))))) (q (q (q (q (q (q (w 0x32c16f817902d6 0xf7401082e905d6 0xe1c19683890672 0xc7c0e1800701b2) (w 0x77c0dd82d90702 0x2ec08b804f05a6 0x70c00380d9048e 0x85c16c8381063e)) (q (w 0xb4c0dd8221043a 0xeca003c0b703be 0x4cc18383b9027e 0xedc04a83b08043) (w 0x7c019816303de 0x74402c806b00d2 0x5e4119818b030e 0x70c17482eb03e6))) (q (q (w 0xc7c1ee83db0672 0xb641c0837f0712 0x8408b82d30396 0x7e0dd81df042a) (w 0x16c1bc810d05d5 0xc7c1ee83db0386 0x6ec16c838106fe 0x8bc02881df05a6)) (q (w 0x67c027801f0456 0x1e02580b7000e 0x9f4056828b04b1 0x20c00383c6803f) (w 0x50c01480be800f 0x49c1cd81348043 0x7b4019833280b7 0x2560f682548123)))) (q (q (q (w 0x25e04980970749 0x25c1d6809d074d 0x47c090805a812f 0xf0202dc3070266) (w 0x16a05bc0070406 0x16c1d740a38146 0x2dc02dc3af013e 0x1e1e38007041a)) (q (w 0xd84125808905cd 0xb6404183890096 0x90c0ef82d30396 0x1c101835b00b2) (w 0x1e60388078800f 0xf0205bc2dd03e9 0x13c02d4007800e 0xddc02d40bb800e))) (q (q (w 0x1e1e380bb000e 0x16e0ff81470599 0x18e011806300d1 0xa5a02fc05f00f1) (w 0xa841de4079827a 0x340b040bb8782 0xdfc1ed814b03a2 0x16a006c3890672)) (q (w 0x16e16981bb05b6 0x2065c3990779 0xc7c1ed81c70416 0xb641c0837f001a) (w 0x8a40ef82d30376 0xb4c0dd81b5000e 0x12c05d400183be 0xb641c0831f038e))))) (q (q (q (q (w 0x41da83c10136 0x87c0ef82d30376 0x16a000c0070462 0xd8a006c0d70212) (w 0x33202dc3090206 0x18e031806900be 0xac413080df00f5 0x17412b811905c6)) (q (w 0x1e408482cd021e 0x15402980050016 0xf1414380ab00c6 0x340e8805900b6) (w 0xed404d8215027a 0xc7410f83c10462 0xda41ed83dd0716 0xcec1c3832d06fe))) (q (q (w 0x8a411682db0412 0xcfc1d783d5064a 0x1c16c8381063e 0x7ec0dd81df05a6) (w 0xf8a000c0010382 0x2ec1cc804700aa 0xed404d8001077a 0xebc10f83c10462)) (q (w 0xb641c0831f067e 0x6ec0ef82d3000e 0xb3405880ba8003 0x46c08581190096) (w 0xda400080e70106 0xe041bf83dd0412 0xb4c0dd82db05b2 0x26c116822903be)))) (q (q (q (w 0x87c1e08231076a 0xc341794001800e 0x71c0e1804d00a2 0xa4c06583c0808f) (w 0x1640ff8203001a 0x11c19f82db0412 0x441f0836f031a 0xb4c18f83db039a)) (q (w 0x302006c1bb03be 0x46c088804d00a2 0x38400680e7038a 0xf840e6836f0022) (w 0xdfc18f83dd07b6 0x45416c835b0702 0x77c16981bb05b6 0xa42000c001000e))) (q (q (w 0xa7c1324007842a 0x11e0508130801b 0x14604382a70601 0x9fc057814104b1) (w 0x16e08b835280b3 0x6dc04881930129 0x7141bd824880bb 0x1ee0d882ba80c7)) (q (w 0x20e04f8349026d 0xdba043c39b0179 0x7b402e4091859e 0x25611d836c80bb) (w 0x25204dc0a501ed 0x14c02f409583d2 0x53c0c2829880bf 0x2ae02783ae8143)))))) (q (q (q (q (q (w 0x3a2057c25d0399 0x31c14f80f5002a 0xf2c13683c8802b 0x2ee07180c88163) (w 0x2c2060c23705fd 0x29c02e40b1873a 0xf1413883bc80bb 0x35e0fc820e8197)) (q (w 0xe1206cc29d04c5 0x54c13140df859e 0x7415a40e38546 0x7a4129401d85c2) (w 0x13602682c881d3 0x922078c34f0389 0x8e407440f5844a 0xa141eb40e9860e))) (q (q (w 0x92207bc20b0276 0x29c12841098406 0xb1c165832e8217 0x802087c319021e) (w 0x54c06c4119833a 0x1140c8804081b3 0x17e049805e823f 0x1640b481af01a5)) (q (w 0xa3403d40598282 0x34e076803e80f7 0x322076c113025d 0xaec15c80db01d6) (w 0xd0c04140db8226 0xe4c0ac4083813e 0x65406940eb86fa 0xb8400e815681a7)))) (q (q (q (w 0x4860c783d8803b 0x4a2078c37101e1 0x9cc06c412980ca 0x88c0cc824881b3) (w 0x4be15482668257 0x41e05281070089 0x50a099c1d30601 0x2ea004c0090306)) (q (w 0x2da05dc11301a2 0xdba05bc1bd03fe 0x26a068c35f01c2 0xc2402e409b818a) (w 0x31605380e880bb 0x5205dc0bb01b5 0xb402c40158186 0xcc0f68166805b))) (q (q (w 0x2b4010801e81b7 0xef413783c2803f 0x7c06480150043 0x2ec08981ad0366) (w 0xc240818135026e 0x56065826b014e 0xf4406381a9025d 0x4c00d808701b6)) (q (w 0xd5c02b80050146 0x7b41508399005a 0x29c00a805d0066 0x4e000826b0396) (w 0xdba00ac3030181 0x624147401b815e 0x92414a80e1055a 0xfb200fc1150122))))) (q (q (q (q (w 0x12c198402d84ea 0x2461828344810f 0x7140de81bf00f1 0x7ac01240798392) (w 0x82c0d3402580ce 0x23412740a383fe 0x1c15940af834a 0xcb41c483610492)) (q (w 0xb5c1d04007870e 0x5b40b8820e8177 0xb440f382128183 0x9240bb82e4818f) (w 0x5c40fb40db840e 0xcd416283de81c3 0x93c1ae831f023a 0x8f407040e98406))) (q (q (w 0x44e10181c481c3 0x1ea012c0250009 0x474078407b81fe 0x7c04080b681e3) (w 0x454088824b01b6 0xdfc1f082db044e 0xc54067838906c2 0xb3c16c838107ba)) (q (w 0x39a00fc20303ca 0xbf202dc11500b6 0x7740894081846e 0x35c03b40b78376) (w 0x764033800480ef 0x19c03081d880cf 0xf6c1f0801a80cf 0xa2c1b2401b85aa)))) (q (q (q (w 0x80c00f80e6819f 0x8f4075401f83ca 0x48406240d782e2 0x35e0f480d681b7) (w 0x75a073c20d01e1 0x8f417c40eb82a2 0x44608e834c81e3 0x8e4062817d0215)) (q (w 0x456054810e8217 0x422090c11d075d 0x60403b41098342 0x1e203bc16f0012) (w 0x23c074404d809a 0x1de03b807c811f 0xefa03ec1a50291 0x4be1e080e98026))) (q (q (w 0x1209ac1db0009 0xf12002c0790016 0x6203cc3bd0342 0xb040e240198132) (w 0x46411a824a8133 0xed405783a88277 0x64401f40af8782 0x30c07e809b008a)) (q (w 0xae2013c027014a 0xa6c00e82fb031e 0x76139830505c2 0x36a01fc0ff01b9) (w 0x8fc075409b83d2 0x30e0f4810a814b 0x462068c2d701a1 0xc01340db83c6)))))))) (q (q (q (q (q (q (w 0x9e0f181088007 0x592051c2030145 0x14206ec1eb0066 0x14604980650482) (w 0x33a001c0370005 0x3201bc173047a 0x5ca006c2790166 0xa049c0e10186)) (q (w 0x6e40408175025a 0x314061806702e6 0xe11c809b03d2 0x4da033c09b0125) (w 0x35c0b94081814e 0x5ca049c0c30136 0x40c048817f035a 0x5614d801504f2))) (q (q (w 0x8e41b2807b006d 0xa0408181ab01ca 0x8e01180cc806f 0x35408f80170081) (w 0xbc07d80bf017a 0x1ee0f283c08083 0xe0a048c001077d 0xdcc1ba83dd07ee)) (q (w 0x45c02580768137 0x4e400483170392 0x3d203bc203063e 0x3e41c740c38332) (w 0xafc08682e8818b 0x58c007825f0586 0x86c193804d029a 0x68401380f70186)))) (q (q (q (w 0xc7c1e083c50406 0xdfc1b4838107ba 0xb641c483610672 0x13c073400f85a2) (w 0xd6402883b4804f 0xf0a027c3af05da 0x9c02783bd001e 0x3bc003400f8162)) (q (w 0x1ec00740078262 0x13e01383ae801f 0xc14081808304de 0x3c03d83c3077a) (w 0xa44042400f8126 0x1012028c13101de 0x840004085813e 0x92007c00f077e))) (q (q (w 0x960f5802b06ae 0x44a015c10d016d 0x80c18f83dd0656 0xcc04f80248127) (w 0x9403d804e804b 0x24400783c504da 0x961e183c504da 0xc1c0098067077d)) (q (w 0x4040234013804a 0x40401880be804b 0x2ac09081148063 0x80c0198083017e) (w 0x3c14080478782 0x1ec00983050206 0x19c01b80e880cf 0x3e0098305001e))))) (q (q (q (q (w 0x994134815501a5 0x32c0484013802e 0x3740a08134802f 0xb405a815104f6) (w 0x2940bd8172805b 0x9ec01981eb06fa 0x43404c403782a2 0xdcc04d838d063e)) (q (w 0xbd417b8051000e 0x31404140078342 0x3c1528349000e 0x7540364007813e) (w 0x4c405c83010266 0xaf403b828280a3 0x2b402080af06ba 0x80c03d8127025a))) (q (q (w 0x19e0078277013e 0x98c059834900a1 0x19c003809f04ca 0x32c01383af04ee) (w 0x1ec00783c5077a 0x3c01b83c10406 0xea404683ea800f 0x2f41348101028a)) (q (w 0x21c0e740518442 0x6ec0d2808d00c6 0x10409340638442 0xd2403183a9004a) (w 0x6ec03f80510166 0xd240394025813e 0x2f407c80f30192 0x3e403980c88083)))) (q (q (q (w 0x10405983490262 0x27c0128359076a 0xea2012c03305da 0xd74054807d0062) (w 0x4841d78093021e 0x80c13580250156 0xefc1e28091002e 0x1ec00783c10636)) (q (w 0x38c0b94007800e 0x5e14d830501e2 0x5fc00b80470039 0x40c13c829b060a) (w 0x1e03d800f000e 0xc1c00a80370005 0xe007800701d2 0xa22003c09d0071))) (q (q (w 0xf1a007c3150236 0xc4410840158006 0x84200bc0030406 0x5a00ec2cf0406) (w 0xef41e281a103ca 0xc60018310804b 0x134005840300d1 0x5ca01bc21b064e)) (q (w 0xeec09d803b03e2 0x10c01a83fb006e 0x2740828007008a 0x66412283ab005e) (w 0x72c00b81970346 0x36c1c0831f0006 0xc416c838906c2 0x68c0cc80a2800f)))))) (q (q (q (q (q (w 0x1c00bc24d0496 0xc416c838906c2 0x1e01282ab03ca 0xaac0e282c5001d) (w 0xb641c083dd063e 0x41a018c223059e 0x1a41d383fb006a 0xd603a80970032)) (q (w 0x17c03880c10079 0xa401183a707f6 0xc40258035005e 0x90c1b3804d0016) (w 0x36c0fe8381063e 0xb3c16c838906c2 0x9140cb8223042a 0x1d400e81a3012e))) (q (q (w 0x7940038025044e 0xd8401282ab002e 0x1c16782d90712 0x93a003c3bd03ca) (w 0x37c1c48361040a 0xf7416d800e8017 0x86411180df0702 0x36c155800b048a)) (q (w 0x5406f838906c2 0x5c0f28025000e 0x5406f838906c2 0xef401282ab03ca) (w 0x14c02a8004800f 0x1c402440058096 0xed400c80650046 0x40c02d400b844e)))) (q (q (q (w 0x14005824900f2 0x4ac1c0831f0112 0x5406f838906c2 0xef40f280070406) (w 0x962002c1e5009e 0xa2c056803f0012 0x89c1da8007824a 0xd24098812306aa)) (q (w 0x84081809f001a 0xb3c13581e50196 0x2600a80050406 0xbc02183610729) (w 0x2341e983a90746 0x9ac1da8013044e 0x32c06c8089059e 0x4c409180070042))) (q (q (w 0x84081800d0692 0x22413581e50196 0x2400280150406 0xbc04783a8800f) (w 0xd2c0e480bf02be 0x47408783970152 0x2ac1028103079e 0x7941de80cb075e)) (q (w 0x14003801504d6 0x1ac0298022800b 0x8c042400780da 0x1e003806107f6) (w 0x202004c27f00b1 0x40c184833701da 0xf140068003012a 0x2e1e183bf0782))))) (q (q (q (q (w 0xaac1df802d0195 0xeba005c3c30016 0x29c0f38027000e 0x2c01681e9077a) (w 0x2e1e083c3077e 0x2e00581cb025d 0x12003c09f000d 0xac174400d805a)) (q (w 0x4e1c88347001f 0x80c18f83dd001d 0xdac0ae83bc801f 0xb6c101800f06ba) (w 0x541878243079a 0x6000825b0016 0x2ec00882af0141 0xd041b582f101a2))) (q (q (w 0x3c1a8835d073e 0x90c1e682db0406 0xc3c0dd8091043e 0x96c005800102b6) (w 0x2c00683bf002a 0x2e1e1800184b6 0x80c0dd801b0025 0x78410f800b0122)) (q (w 0xefc097801505b6 0xed2003c0070017 0x7ac0198129003e 0x140058003078e) (w 0x22c1da40058016 0x1c09481e5075e 0x1401081eb0066 0x40058003078e)))) (q (w 0xd5c0048056800b 0x29c019805d00de 0x141e081e9000e 0xfdc06383bd0016) (w 0xb6c1d78111072e 0x141e081e9000e 0xc00083c70786 0x16))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2471121 : (runProg 5 (evenMask 217) (s2471121,get4 s2471121 0) p2471121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h27 h28 h64 h91 h114 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u26 := (R (R (R Z4034 u27 27) u90 90) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u42 := (R (R (R Z4054 u27 27) u91 91) u106 106)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u60 := (R (R (R Z4062 u27 27) u91 91) u124 124)
  have u62 := (R (R (R Z4063 u27 27) u91 91) u126 126)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1409 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have good : Claims4 f s2471121 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u42 Z2340 42),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z727,(R u84 Z2692 84),Z727,Z727⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z3263 u123 123) u125 125),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u101 Z1936 101),Z3859,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z148,Z2389,Z148,Z148⟩,⟨(R u96 Z817 96),Z2840,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1540 96),Z3427,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2028,Z3883,Z2028,Z2028⟩⟩,⟨⟨Z400,Z2427,Z400,Z400⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2921 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u114 Z1754 114),Z3668,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u42 Z2135 42),(R (R Z4056 u27 27) u91 91),(R u42 Z2135 42),(R u42 Z2135 42)⟩⟩,⟨⟨(R u76 Z542 76),Z2619,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u21 Z1144 21),(R u57 Z3118 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1842,Z3762,Z1842,Z1842⟩,(R u60 Z2229 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 Z2345 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z777,(R (R Z2776 u50 50) u53 53),Z777,Z777⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u96 Z3310 96),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u37 Z1961 37),Z3863,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z2394,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z883,(R Z2856 u117 117),Z883,Z883⟩,⟨(R u96 Z1587 96),Z3524,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2042,(R (R Z3902 u27 27) u91 91),Z2042,Z2042⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z2456 u64 64),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2926 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1773,Z3708,Z1773,Z1773⟩,⟨(R (R u42 Z2143 42) u58 58),Z4107,(R (R u42 Z2143 42) u58 58),(R (R u42 Z2143 42) u58 58)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R Z2644 u113 113) u123 123),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u85 Z1169 85),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1870,Z3784,Z1870,Z1870⟩,(R u76 Z2256 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2378 u106 106) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z798 u12 12) u32 32),Z2806,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,⟨(R u21 Z1449 21),Z3323,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1988 101),Z3873,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨(R u84 Z186 84),Z2401,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z955,(R Z2881 u64 64),Z955,Z955⟩,⟨(R u96 (R Z1653 u92 92) 96),Z3570,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2049,Z3949,Z2049,Z2049⟩⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z2484,(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,⟨(R u85 Z1104 85),(R u60 (R u57 Z3001 57) 60),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1799,Z3718,Z1799,Z1799⟩,Z2194⟩,⟨⟨Z645,(R u60 Z2664 60),Z645,Z645⟩,⟨Z1192,(R Z3232 u64 64),Z1192,Z1192⟩,⟨(R u101 Z1895 101),Z3825,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2276⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2385,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u76 Z809 76) 96),(R Z2829 u53 53),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z3333,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨Z2016,Z3878,Z2016,Z2016⟩⟩,⟨⟨Z288,Z2414,Z288,Z288⟩,⟨(R u84 Z1021 84),Z2910,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,Z3658,Z1712,Z1712⟩,⟨Z2060,Z3972,Z2060,Z2060⟩⟩,⟨⟨Z512,(R u114 (R Z2590 u113 113) 114),Z512,Z512⟩,⟨(R u85 Z1110 85),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R Z1814 u97 97),Z3756,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z719,(R u84 Z2680 84),Z719,Z719⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z3258 u123 123) u125 125),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u37 Z1911 37),Z3830,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u101 Z2311 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R u42 Z2341 42) 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,Z2753,Z772,Z772⟩,⟨(R u96 (R u84 Z1226 84) 96),Z3298,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u101 Z1938 101),Z3860,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z2390,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u96 Z819 96),Z2849,(R u96 Z819 96),(R u96 Z819 96)⟩,⟨Z1553,Z3475,Z1553,Z1553⟩,⟨Z2029,Z3885,Z2029,Z2029⟩⟩,⟨⟨Z404,Z2435,Z404,Z404⟩,⟨(R u85 Z1060 85),(R u57 Z2923 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1760 u97 97) u106 106),Z3670,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R (R u42 Z2138 42) u58 58),(R (R Z4058 u27 27) u91 91),(R (R u42 Z2138 42) u58 58),(R (R u42 Z2138 42) u58 58)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z2641 u113 113) u123 123),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u85 Z1157 85),(R u62 Z3178 62),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1843,Z3763,Z1843,Z1843⟩,(R u42 Z2234 42)⟩⟩,⟨⟨⟨Z88,(R u62 (R u42 Z2346 42) 62),Z88,Z88⟩,⟨Z781,(R u114 Z2792 114),Z781,Z781⟩,⟨(R u26 Z1294 26),Z3318,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u37 Z1969 37),Z3864,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u76 Z182 76),Z2395,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z906 u17 17) u20 20) u50 50),Z2859,(R (R (R Z906 u17 17) u20 20) u50 50),(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨(R u96 Z1588 96),Z3525,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2043,Z3917,Z2043,Z2043⟩⟩,⟨⟨Z459,(R Z2458 u64 64),Z459,Z459⟩,⟨(R u21 Z1078 21),(R u57 Z2928 57),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1774,Z3710,Z1774,Z1774⟩,⟨Z2170,Z4110,Z2170,Z2170⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z2647,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u85 Z1170 85),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3810,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R u76 Z2258 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2381 u106 106) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u76 Z804 76),Z2811,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨(R u85 Z1475 85),Z3327,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1995 101),Z3874,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z2406,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z969 84),(R Z2884 u64 64),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u96 (R Z1655 u92 92) 96),Z3613,(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩,⟨Z2051,Z3952,Z2051,Z2051⟩⟩,⟨⟨(R u76 Z486 76),Z2486,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u85 Z1106 85),(R u60 (R u57 Z3002 57) 60),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1808,Z3719,Z1808,Z1808⟩,Z2201⟩,⟨⟨Z647,(R u114 Z2674 114),Z647,Z647⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z3234 u64 64),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3827,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,(R u37 Z2290 37)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2386,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z810 76),Z2837,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z3337,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨Z2019,Z3880,Z2019,Z2019⟩⟩,⟨⟨Z335,Z2415,Z335,Z335⟩,⟨(R (R u84 Z1037 84) u92 92),Z2911,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u42 Z1723 42),Z3661,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 (R u42 Z2067 42) 57),Z3980,(R u57 (R u42 Z2067 42) 57),(R u57 (R u42 Z2067 42) 57)⟩⟩,⟨⟨Z530,Z2594,Z530,Z530⟩,⟨(R u85 Z1111 85),(R u62 (R u57 Z3106 57) 62),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1818,Z3758,Z1818,Z1818⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z720,(R u84 Z2683 84),Z720,Z720⟩,⟨(R u84 Z1220 84),(R (R Z3259 u123 123) u125 125),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u101 Z1932 101),Z3833,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2329⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u42 Z2342 42),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z773,(R u62 Z2767 62),Z773,Z773⟩,⟨(R u84 Z1227 84),(R u96 Z3299 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u37 Z1959 37),Z3861,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u76 Z176 76),Z2391,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u96 (R u76 Z820 76) 96),Z2850,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u96 Z1582 96),Z3496,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2031,Z3896,Z2031,Z2031⟩⟩,⟨⟨Z405,Z2437,Z405,Z405⟩,⟨(R u85 Z1062 85),(R u57 Z2924 57),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1765,Z3689,Z1765,Z1765⟩,⟨(R (R u42 Z2140 42) u58 58),(R (R Z4061 u27 27) u91 91),(R (R u42 Z2140 42) u58 58),(R (R u42 Z2140 42) u58 58)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z2642 u113 113) u123 123),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u85 Z1159 85),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1868,Z3769,Z1868,Z1868⟩,(R u60 (R u42 Z2235 42) 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 (R u42 Z2348 42) 62),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z786,Z2795,Z786,Z786⟩,⟨(R u28 (R u26 Z1300 26) 28),Z3321,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u37 Z1970 37),Z3866,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u84 Z183 84),Z2399,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u114 (R u84 Z922 84) 114),Z2862,(R u114 (R u84 Z922 84) 114),(R u114 (R u84 Z922 84) 114)⟩,⟨(R u96 Z1589 96),Z3566,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2045,Z3940,Z2045,Z2045⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R Z2460 u64 64),(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u21 Z1080 21),(R (R u57 Z2929 57) u58 58),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1775,Z3713,Z1775,Z1775⟩,⟨Z2191,Z4124,Z2191,Z2191⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R u60 Z2652 60),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u85 Z1171 85),Z3211,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u101 Z1889 101),Z3821,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u76 Z2267 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2382,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z806 96),Z2823,(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3328,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z2000 101),Z3875,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨Z284,Z2408,Z284,Z284⟩,⟨(R u84 Z972 84),(R Z2885 u64 64),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z3632,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2053,(R (R Z3965 u27 27) u91 91),Z2053,Z2053⟩⟩,⟨⟨(R u76 Z496 76),Z2487,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u85 Z1108 85),(R u57 Z3010 57),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1811,Z3735,Z1811,Z1811⟩,Z2214⟩,⟨⟨Z671,(R u114 Z2676 114),Z671,Z671⟩,⟨(R u84 Z1215 84),Z3245,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u37 Z1906 37),Z3828,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2299⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2387,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z814 76),Z2838,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨(R u62 (R u26 Z1519 26) 62),Z3339,(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨Z2022,Z3881,Z2022,Z2022⟩⟩,⟨⟨(R Z349 u69 69),Z2420,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u57 Z2919 57),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u42 Z1727 42),Z3663,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u57 (R u42 Z2070 42) 57),(R (R Z4053 u27 27) u91 91),(R u57 (R u42 Z2070 42) 57),(R u57 (R u42 Z2070 42) 57)⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z2600,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨Z1128,(R u62 (R u57 Z3111 57) 62),Z1128,Z1128⟩,⟨Z1824,Z3759,Z1824,Z1824⟩,(R u42 Z2224 42)⟩,⟨⟨Z723,(R u114 (R u84 Z2686 84) 114),Z723,Z723⟩,⟨(R u96 Z1222 96),(R (R Z3260 u123 123) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u101 Z1933 101),Z3854,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u42 Z2330 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u62 Z2343 62),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z775,(R u62 Z2768 62),Z775,Z775⟩,⟨(R u96 Z1228 96),(R u96 Z3300 96),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u37 Z1960 37),Z3862,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u76 Z178 76),Z2392,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u96 (R u76 Z822 76) 96),(R Z2855 u117 117),(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨(R u96 Z1583 96),Z3521,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2035,Z3897,Z2035,Z2035⟩⟩,⟨⟨(R u65 Z434 65),Z2444,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1066 85),(R u57 Z2925 57),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1770,Z3707,Z1770,Z1770⟩,⟨(R (R u42 Z2141 42) u58 58),(R (R Z4064 u27 27) u91 91),(R (R u42 Z2141 42) u58 58),(R (R u42 Z2141 42) u58 58)⟩⟩,⟨⟨(R u76 Z547 76),(R Z2643 u113 113),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u85 Z1167 85),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1869,Z3773,Z1869,Z1869⟩,(R u60 (R u42 Z2237 42) 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2376 u106 106) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z792,(R (R Z2803 u117 117) u126 126),Z792,Z792⟩,⟨(R (R u26 Z1313 26) u58 58),Z3322,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u101 Z1985 101),Z3868,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z2400,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u114 (R u84 Z925 84) 114),Z2865,(R u114 (R u84 Z925 84) 114),(R u114 (R u84 Z925 84) 114)⟩,⟨(R Z1605 u91 91),Z3569,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2048,(R (R Z3945 u27 27) u91 91),Z2048,Z2048⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z2461 u64 64),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u21 Z1085 21),(R u60 (R u57 Z3000 57) 60),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1788 u33 33),Z3716,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2193,Z4150,Z2193,Z2193⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R u60 Z2655 60),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1182,Z3225,Z1182,Z1182⟩,⟨(R u101 Z1891 101),Z3823,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2270 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2383,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z808 76),Z2824,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1500,Z3331,Z1500,Z1500⟩,⟨Z2011,Z3876,Z2011,Z2011⟩⟩,⟨⟨Z285,Z2411,Z285,Z285⟩,⟨(R (R Z988 u81 81) u91 91),Z2907,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z3645,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨Z2054,Z3969,Z2054,Z2054⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u85 Z1109 85),(R u57 Z3011 57),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1813 u97 97),Z3752,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z718,(R u114 (R u84 Z2677 84) 114),Z718,Z718⟩,⟨(R u96 Z1216 96),Z3246,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u37 Z1908 37),Z3829,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨Z141,Z2388,Z141,Z141⟩,⟨(R u96 (R u76 Z815 76) 96),Z2839,(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,⟨(R u96 Z1529 96),Z3341,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2025,Z3882,Z2025,Z2025⟩⟩,⟨⟨(R Z352 u69 69),Z2425,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R u84 Z1041 84) u92 92),(R u57 Z2920 57),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3665,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u57 (R u42 Z2074 42) 57),(R (R Z4055 u27 27) u91 91),(R u57 (R u42 Z2074 42) 57),(R u57 (R u42 Z2074 42) 57)⟩⟩,⟨⟨(R u76 Z539 76),Z2618,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u21 Z1130 21),(R u62 (R u57 Z3112 57) 62),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1830,Z3760,Z1830,Z1830⟩,(R u60 (R u42 Z2226 42) 60)⟩,⟨⟨Z724,(R u114 (R u84 Z2689 84) 114),Z724,Z724⟩,⟨(R u96 Z1223 96),(R Z3261 u125 125),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u101 Z1934 101),Z3858,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u62 (R u42 Z2335 42) 62)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471121 ok2471121)
