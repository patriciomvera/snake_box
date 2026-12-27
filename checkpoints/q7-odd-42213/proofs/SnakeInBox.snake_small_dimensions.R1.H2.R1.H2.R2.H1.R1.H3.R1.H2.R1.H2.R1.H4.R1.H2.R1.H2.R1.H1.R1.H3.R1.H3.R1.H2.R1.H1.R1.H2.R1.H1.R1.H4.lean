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
private def s2556423 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 516119) (lf 1843297) (lf 123155772080156)) (node (lf 87420906365063) (lf 918844288368394372) (lf 1080994218401956012) (lf 87420906365063)) (node (lf 120407060603027) (lf 14027448463) (lf 69826438225983) (lf 120407060603027)) (node (lf 127004935774343) (lf 53332287332425) (lf 3473749) (lf 127004935774343))) (node (node (lf 11074117765) (lf 12819325083) (lf 9445746397715736690848) (lf 13422362676)) (node (lf 1543675923) (lf 127008023109831) (lf 140203773255855) (lf 1543675923)) (node (lf 52229017165847) (lf 132506252353743) (lf 3162371) (lf 52229017165847)) (node (lf 1053944579064430754) (lf 14832853147) (lf 3473761) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 4228243487) (lf 127558852591782) (lf 123158724870216)) (node (lf 85771907383428) (lf 8560262142083443769480) (lf 9445818464106941382832) (lf 85771907383428)) (node (lf 53330676293661) (lf 5839167571) (lf 3522845) (lf 53330676293661)) (node (lf 7449600047) (lf 1826911) (lf 3457393) (lf 7449600047))) (node (node (lf 110512261177481) (lf 1153027620231151792) (lf 16175145129) (lf 110512261177481)) (node (lf 119307280507029) (lf 14027432077) (lf 8523800679) (lf 119307280507029)) (node (lf 106113677861009) (lf 103367511432038939215052822) (lf 3227975) (lf 106113677861009)) (node (lf 132503030849705) (lf 105785658228184424664121374) (lf 3416479) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 434217) (lf 106389051217826615441096736) (lf 10603888670)) (node (lf 96217938911367) (lf 56630687899719) (lf 62129856897071) (lf 96217938911367)) (node (lf 33537051025429) (lf 1712209) (lf 14093884494345342271550) (lf 33537051025429)) (node (lf 92919941079177) (lf 66526963769417) (lf 3408215) (lf 92919941079177))) (node (node (lf 7231862348606289805445) (lf 68723570860061) (lf 1892455) (lf 15435874356)) (node (lf 84672462880915) (lf 1646665) (lf 9372022478413690945710) (lf 84672462880915)) (node (lf 8191210140627843104918) (lf 132505178579145) (lf 3293443) (lf 8191210140627843104918)) (node (lf 7315365933) (lf 68725718605909) (lf 3228003) (lf 7315365933))) (node (node (lf 40134926082057) (lf 140200686117051) (lf 66527500755017) (lf 17046683732)) (node (lf 5838725143) (lf 1695949) (lf 974931) (lf 5838725143)) (node (lf 88521357631641) (lf 5839151123) (lf 3244331) (lf 88521357631641)) (node (lf 12819226791) (lf 53332690001999) (lf 3506547) (lf 12819226791))) (node (node (lf 86321394720901) (lf 1153027620096835744) (lf 909419) (lf 86321394720901)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 974951) (lf 7969714099905612644488)) (node (lf 1368227) (lf 122060287959238) (lf 3424585) (lf 1368227)) (node (lf 97318390276241) (lf 123710025162959) (lf 3359103) (lf 97318390276241)))) (node (node (node (lf 1335443) (lf 991273) (lf 12986944727638820388896) (lf 1335348)) (node (lf 1187857) (lf 47834057990151) (lf 69826438291503) (lf 1187857)) (node (lf 88521223397525) (lf 62128917192781) (lf 1153061708313116862) (lf 88521223397525)) (node (lf 1044931881915957412) (lf 119311441666201) (lf 3391835) (lf 1044931881915957412))) (node (node (lf 9597689991) (lf 68723570745373) (lf 108203214782563847118798918) (lf 983092)) (node (lf 46731190542357) (lf 99135754527527676485861384) (lf 13577312605488510992464) (lf 46731190542357)) (node (lf 1318945) (lf 132506252353737) (lf 3449251) (lf 1318945)) (node (lf 12684992677) (lf 68725987057693) (lf 3457383) (lf 12684992677))) (node (node (lf 110511187370119) (lf 140200551866527) (lf 66527500509225) (lf 983147)) (node (lf 87421443301511) (lf 1053962173398220994) (lf 1007667) (lf 87421443301511)) (node (lf 106113677910169) (lf 12544182333624451366932) (lf 3211569) (lf 106113677910169)) (node (lf 16040583343) (lf 53332689936415) (lf 3424633) (lf 16040583343))) (node (node (lf 112711552868493) (lf 1614019) (lf 1958123) (lf 112711552868493)) (node (lf 972865490711117960) (lf 6376005711) (lf 8389615707) (lf 972865490711117960)) (node (lf 11342749829) (lf 122060220711062) (lf 3195211) (lf 11342749829)) (node (lf 132504104607913) (lf 140202833862815) (lf 3506559) (lf 132504104607913)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 141302345474257) (lf 11275272232)) (node (lf 6493974569610265067656) (lf 127007486189767) (lf 132507192058031) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 141304358772929) (lf 8117288054694580748428)) (node (lf 10994736881380318609442) (lf 1794139) (lf 3318163) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 105565801365676) (lf 131407277777063) (lf 12885884992)) (node (lf 46732801122309) (lf 119310502109321) (lf 141303419347153) (lf 46732801122309)) (node (lf 53328528793617) (lf 8855446076609906966728) (lf 3178773) (lf 53328528793617)) (node (lf 15906218125) (lf 123709890863261) (lf 3309935) (lf 15906218125))) (node (node (lf 110511187370117) (lf 141300197744829) (lf 132506789404873) (lf 17046683768)) (node (lf 118208171532423) (lf 7315497029) (lf 8523817079) (lf 118208171532423)) (node (lf 106113677893785) (lf 103367511432038939215151174) (lf 3522871) (lf 106113677893785)) (node (lf 62126769446929) (lf 69825364418639) (lf 3187075) (lf 62126769446929))) (node (node (lf 918828891648401540) (lf 46734143692805) (lf 13429734148749316948012) (lf 918828891648401540)) (node (lf 87421711769747) (lf 100949364644900102929432590) (lf 1711436586065559612) (lf 87421711769747)) (node (lf 6912598055) (lf 66526426882133) (lf 3359055) (lf 6912598055)) (node (lf 417811) (lf 140202699579599) (lf 85772107743256) (lf 417811))))) (node (node (node (node (lf 1106053) (lf 4228276247) (lf 53332690051105) (lf 10469965852)) (node (lf 96216999387271) (lf 1630279) (lf 1957999) (lf 96216999387271)) (node (lf 102815008776339) (lf 14966972615) (lf 14093884496544902529118) (lf 102815008776339)) (node (lf 783718705347707014) (lf 66526963769429) (lf 3490133) (lf 783718705347707014))) (node (node (lf 13221601413) (lf 104466222637210) (lf 9445746396616225063072) (lf 688180)) (node (lf 1812111379) (lf 127008023044231) (lf 9372026984762366017742) (lf 1812111379)) (node (lf 52231030448159) (lf 123709085573265) (lf 3187075) (lf 52231030448159)) (node (lf 1417261) (lf 122060556427418) (lf 3490145) (lf 1417261))) (node (node (lf 1122313) (lf 8523341871) (lf 1908841) (lf 13422755912)) (node (lf 1237015) (lf 8560262142083443753096) (lf 9445818463007429755056) (lf 1237015)) (node (lf 53328528744465) (lf 6107603027) (lf 3211553) (lf 53328528744465)) (node (lf 11879702695) (lf 53332690034775) (lf 3482023) (lf 11879702695))) (node (node (lf 110512261243017) (lf 1153027620231151776) (lf 15638012073) (lf 110512261243017)) (node (lf 119307280507017) (lf 14832738501) (lf 8523800663) (lf 119307280507017)) (node (lf 123708011454617) (lf 103367511432038389123694614) (lf 3293511) (lf 123708011454617)) (node (lf 106114751783057) (lf 123710025195735) (lf 3441021) (lf 106114751783057)))) (node (node (node (lf 1204359) (lf 434201) (lf 12986944728738600517664) (lf 123155906297886)) (node (lf 113810124955783) (lf 47833655336967) (lf 69826572574799) (lf 113810124955783)) (node (lf 33537319477269) (lf 53331750412361) (lf 140754603065566) (lf 33537319477269)) (node (lf 97318121824393) (lf 66526963769369) (lf 3424599) (lf 97318121824393))) (node (node (lf 1105927) (lf 68723839311925) (lf 61029808365639) (lf 876596)) (node (lf 1220629) (lf 57729796874309) (lf 1974385) (lf 1220629)) (node (lf 8191210140627843104910) (lf 132506252353741) (lf 3326211) (lf 8191210140627843104910)) (node (lf 11879686309) (lf 53332555767885) (lf 3342691) (lf 11879686309))) (node (node (lf 84122371432583) (lf 106115691307167) (lf 66527500754985) (lf 14362280022)) (node (lf 5838659591) (lf 1794253) (lf 974899) (lf 5838659591)) (node (lf 88521357631633) (lf 51132995510293) (lf 3309867) (lf 88521357631633)) (node (lf 11745419407) (lf 69825498701911) (lf 3252619) (lf 11745419407))) (node (node (lf 95117487743109) (lf 565315) (lf 876643) (lf 95117487743109)) (node (lf 972865490711134356) (lf 15906480269) (lf 974935) (lf 972865490711134356)) (node (lf 1351717) (lf 999917878962077846) (lf 3457353) (lf 1351717)) (node (lf 106114751766673) (lf 140202833862871) (lf 3383707) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 991257) (lf 141302345490649) (lf 983075)) (node (lf 26940249612297) (lf 98530627489893313900199942) (lf 110620845065368920025317422) (lf 26940249612297)) (node (lf 86322065875085) (lf 62128917192777) (lf 140203706269886) (lf 86322065875085)) (node (lf 1044928033423917192) (lf 123709622395033) (lf 3440987) (lf 1044928033423917192))) (node (node (lf 10134560903) (lf 95507501207548606221221916) (lf 108203214782563847118798886) (lf 1015860)) (node (lf 46732801155093) (lf 110514274869385) (lf 13577312605488242360368) (lf 46732801155093)) (node (lf 18144022470673) (lf 123709085524113) (lf 3514795) (lf 18144022470673)) (node (lf 15906218149) (lf 68725718556749) (lf 3178861) (lf 15906218149))) (node (node (lf 84122371432581) (lf 140200551768223) (lf 16175145191) (lf 1925240)) (node (lf 118208171548823) (lf 1679437) (lf 811091) (lf 118208171548823)) (node (lf 123705863954585) (lf 12544200348022960848916) (lf 3424565) (lf 123705863954585)) (node (lf 16040452239) (lf 69825498701855) (lf 3449251) (lf 16040452239))) (node (node (lf 95118293049477) (lf 1630403) (lf 1941613) (lf 95118293049477)) (node (lf 32437673631771) (lf 6375989319) (lf 8389615675) (lf 32437673631771)) (node (lf 11611185285) (lf 1777753) (lf 3244363) (lf 11611185285)) (node (lf 132503030800529) (lf 140202699612375) (lf 3539327) (lf 132503030800529)))) (node (node (node (lf 10000343173) (lf 8254890043) (lf 123709890896033) (lf 12885426228)) (node (lf 7674638256168252850312) (lf 127008023060679) (lf 140203907735759) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 141303419248833) (lf 8117414157133615939732)) (node (lf 1433773) (lf 8255168603) (lf 3375457) (lf 1433773))) (node (node (lf 13355835527) (lf 103916332482716) (lf 130857454854342) (lf 983107)) (node (lf 83417800140907063963435012) (lf 8560262142083443769540) (lf 132507057660081) (lf 83417800140907063963435012)) (node (lf 53330676293663) (lf 8265082710607389065360) (lf 3227925) (lf 53330676293663)) (node (lf 8707709976289488437388) (lf 123160135155916) (lf 3342703) (lf 8707709976289488437388))) (node (node (lf 110512261111941) (lf 141300197744817) (lf 132506789404841) (lf 110512261111941)) (node (lf 963857191810515078) (lf 14027432133) (lf 8121147495) (lf 963857191810515078)) (node (lf 123705863938201) (lf 103366625961301253300994070) (lf 3178813) (lf 123705863938201)) (node (lf 91880723694654925561987088) (lf 52232641437727) (lf 3219847) (lf 91880723694654925561987088))) (node (node (lf 918828892453707908) (lf 11953832472922519257092) (lf 13429788191944845393964) (lf 918828892453707908)) (node (lf 102815008792731) (lf 14027448519) (lf 14020088513050138345532) (lf 102815008792731)) (node (lf 6912532487) (lf 53332287348809) (lf 3375445) (lf 6912532487)) (node (lf 33538661834773) (lf 122609976598687) (lf 10200973336) (lf 33538661834773))))) (node (node (node (node (lf 1204357) (lf 11437512784544167936022) (lf 53332689952801) (lf 10603626526)) (node (lf 96217938927759) (lf 47834058006599) (lf 69826572574823) (lf 96217938927759)) (node (lf 981886983818403986) (lf 13893165199) (lf 14093884496544902529086) (lf 981886983818403986)) (node (lf 1035923583015338118) (lf 66526426865737) (lf 3539285) (lf 1035923583015338118))) (node (node (lf 11074183301) (lf 1548349) (lf 13060772241828601151522) (lf 14362001460)) (node (lf 10134659219) (lf 7896134315035445444742) (lf 8855513644349823500462) (lf 10134659219)) (node (lf 7010483411371519295630) (lf 132505178595473) (lf 3227907) (lf 7010483411371519295630)) (node (lf 4094042157) (lf 1810525) (lf 3514795) (lf 4094042157))) (node (node (lf 40133852274697) (lf 8523341855) (lf 66528037642343) (lf 16107044948)) (node (lf 5838675991) (lf 647245) (lf 1007735) (lf 5838675991)) (node (lf 53330676293649) (lf 5704933395) (lf 3162411) (lf 53330676293649)) (node (lf 12819243183) (lf 69825498701915) (lf 3359091) (lf 12819243183))) (node (node (lf 24740957921293) (lf 9445602264933595480224) (lf 132506789159081) (lf 24740957921293)) (node (lf 119307280490633) (lf 13758931085) (lf 1040503) (lf 119307280490633)) (node (lf 811043) (lf 122610110881943) (lf 3375433) (lf 811043)) (node (lf 132504104607919) (lf 140202833862875) (lf 3506557) (lf 132504104607919)))) (node (node (node (lf 1335431) (lf 991285) (lf 12986944728738600452128) (lf 10604183582)) (node (lf 927837190414786694) (lf 56629748359175) (lf 69826572574767) (lf 927837190414786694)) (node (lf 85837127663781805736280084) (lf 62128917192783) (lf 140754603065534) (lf 85837127663781805736280084)) (node (lf 128104984289417) (lf 123709622509769) (lf 3473751) (lf 128104984289417))) (node (node (lf 4764917767) (lf 68723839311901) (lf 56631493189671) (lf 1925172)) (node (lf 46731190509587) (lf 99135754527527676485877828) (lf 62129856946257) (lf 46731190509587)) (node (lf 8191210140627843072142) (lf 123709085556881) (lf 3350935) (lf 8191210140627843072142)) (node (lf 12685025453) (lf 68725987057749) (lf 3359079) (lf 12685025453))) (node (node (lf 92918464454791) (lf 140200686117039) (lf 66528037642313) (lf 15033368672)) (node (lf 87421443301523) (lf 1794255) (lf 1007715) (lf 87421443301523)) (node (lf 106113677910173) (lf 12544200349672429731908) (lf 3326251) (lf 106113677910173)) (node (lf 16040452263) (lf 53332690001951) (lf 3375481) (lf 16040452263))) (node (node (lf 95118293082253) (lf 581699) (lf 1007723) (lf 95118293082253)) (node (lf 972861642219094152) (lf 1695823) (lf 1693419988264484952) (lf 972861642219094152)) (node (lf 95119098552453) (lf 122060287959190) (lf 3490121) (lf 95119098552453)) (node (lf 132504104607917) (lf 123710025162911) (lf 3408255) (lf 132504104607917)))) (node (node (node (lf 873787397950718084) (lf 8120606745) (lf 123709890961617) (lf 1335416)) (node (lf 114908697059469) (lf 98531217785703672605851654) (lf 140203907735783) (lf 114908697059469)) (node (lf 103914386186389) (lf 53331750363153) (lf 141304358904033) (lf 103914386186389)) (node (lf 1044931881915957384) (lf 123159866687688) (lf 3490139) (lf 1044931881915957384))) (node (node (lf 11208302727) (lf 106115557187741) (lf 108203214755541699262988326) (lf 17046683700)) (node (lf 46731190509573) (lf 128107132035271) (lf 13577312604388730732592) (lf 46731190509573)) (node (lf 53328528793629) (lf 132505178546321) (lf 3547567) (lf 53328528793629)) (node (lf 12684992653) (lf 68725718556701) (lf 3342701) (lf 12684992653))) (node (node (lf 92918464454789) (lf 1144019321196232862) (lf 15638257865) (lf 16107110512)) (node (lf 118207768879239) (lf 5436448837) (lf 679987) (lf 118207768879239)) (node (lf 106113677910161) (lf 12544200349672429617172) (lf 3506485) (lf 106113677910161)) (node (lf 8781505959783715618958) (lf 69825364451415) (lf 3473785) (lf 8781505959783715618958))) (node (node (lf 112710479093893) (lf 1613893) (lf 68727060930637) (lf 112710479093893)) (node (lf 50029859676187) (lf 7449731143) (lf 8523833403) (lf 50029859676187)) (node (lf 774711505958748292) (lf 53332287348821) (lf 3293515) (lf 774711505958748292)) (node (lf 132504104607889) (lf 122610245099679) (lf 9664102416) (lf 132504104607889)))) (node (node (node (lf 13221568645) (lf 12819341499) (lf 9445746397716005191840) (lf 548916)) (node (lf 7674638256168252833928) (lf 118210990497927) (lf 140203773452495) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 132505178595529) (lf 141304291786976) (lf 8117414157133615939724)) (node (lf 1532077) (lf 104576584825608357357961242) (lf 3408225) (lf 1532077))) (node (node (lf 11208417415) (lf 1564735) (lf 130857454854310) (lf 1597560)) (node (lf 86321931657363) (lf 7969930299079227113608) (lf 9445818464107210014896) (lf 86321931657363)) (node (lf 18143888220177) (lf 8855378520966094717072) (lf 3408153) (lf 18143888220177)) (node (lf 1433647) (lf 123160135155868) (lf 3375473) (lf 1433647))) (node (node (lf 92919001391241) (lf 141300197728433) (lf 128108608430249) (lf 92919001391241)) (node (lf 1253401) (lf 14832771277) (lf 8121147479) (lf 1253401)) (node (lf 106113677893777) (lf 103367511432038939215151126) (lf 3547567) (lf 106113677893777)) (node (lf 106114751783081) (lf 69825364418591) (lf 3375485) (lf 106114751783081))) (node (node (lf 1171471) (lf 13758963909) (lf 16175177933) (lf 1171471)) (node (lf 120407194837147) (lf 14966989007) (lf 1711436585126035516) (lf 120407194837147)) (node (lf 96218610196615) (lf 66526963769431) (lf 3391829) (lf 96218610196615)) (node (lf 4094074901) (lf 140202699579551) (lf 10201530392) (lf 4094074901))))) (node (node (node (node (lf 1335429) (lf 532533) (lf 12986944728738600517712) (lf 105563719991326)) (node (lf 113810124972175) (lf 56630151028807) (lf 62129856897103) (lf 113810124972175)) (node (lf 1286173) (lf 16040714383) (lf 14093884496544902398014) (lf 1286173)) (node (lf 1384489) (lf 66526426865689) (lf 3359063) (lf 1384489))) (node (node (lf 13221666949) (lf 68723570860085) (lf 129757942939812) (lf 15033172020)) (node (lf 10403094675) (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 10403094675)) (node (lf 8191075032088930599054) (lf 123709085556937) (lf 3252619) (lf 8191075032088930599054)) (node (lf 7315267629) (lf 68725987057755) (lf 3539297) (lf 7315267629))) (node (node (lf 40134926016521) (lf 106115691405471) (lf 62129454243913) (lf 983124)) (node (lf 5838659603) (lf 12175328519692063703106) (lf 974947) (lf 5838659603)) (node (lf 87045020344130017658339344) (lf 6107619411) (lf 3195179) (lf 87045020344130017658339344)) (node (lf 16040468655) (lf 53332690034719) (lf 3391859) (lf 16040468655))) (node (node (lf 42333143965709) (lf 1153027620231053472) (lf 893035) (lf 42333143965709)) (node (lf 720660063086346376) (lf 15906611405) (lf 7986798679) (lf 720660063086346376)) (node (lf 1351843) (lf 119311441649815) (lf 3408201) (lf 1351843)) (node (lf 106114751766697) (lf 123710025195679) (lf 3539325) (lf 106114751766697)))) (node (node (node (lf 1597575) (lf 991297) (lf 12986944728738332016672) (lf 426019)) (node (lf 927837191354310790) (lf 56630687948871) (lf 69826438291535) (lf 927837191354310790)) (node (lf 85837127663781805736230924) (lf 53331750395977) (lf 140754602934462) (lf 85837127663781805736230924)) (node (lf 792726454291169416) (lf 123709622509721) (lf 3490135) (lf 792726454291169416))) (node (node (lf 4765048839) (lf 68723570810909) (lf 61029808136231) (lf 16107044916)) (node (lf 46732801122323) (lf 99135754527527676485877768) (lf 62129722695761) (lf 46732801122323)) (node (lf 8191210140077751713934) (lf 132505178579089) (lf 3416479) (lf 8191210140077751713934)) (node (lf 15906250925) (lf 53332555767837) (lf 3408231) (lf 15906250925))) (node (node (lf 92919001325703) (lf 140200686117023) (lf 66528037642281) (lf 15436021862)) (node (lf 118207768879251) (lf 1794243) (lf 1007699) (lf 118207768879251)) (node (lf 88521357598865) (lf 12544200349672429731860) (lf 3178801) (lf 88521357598865)) (node (lf 12819226767) (lf 69825498701903) (lf 3408249) (lf 12819226767))) (node (node (lf 112710479126669) (lf 811075) (lf 1941739) (lf 112710479126669)) (node (lf 972865490711134344) (lf 5436465223) (lf 8523849851) (lf 972865490711134344)) (node (lf 11611218085) (lf 118761685827734) (lf 3162443) (lf 11611218085)) (node (lf 106114751733905) (lf 123710025097375) (lf 3441023) (lf 106114751733905)))) (node (node (node (lf 1089541) (lf 8120705049) (lf 141302345474265) (lf 11274715176)) (node (lf 114908697059465) (lf 118211393167559) (lf 132507192058063) (lf 114908697059465)) (node (lf 6936696433977169445004) (lf 62127843385361) (lf 141304358904001) (lf 6936696433977169445004)) (node (lf 1044931881915941000) (lf 123159866572952) (lf 3211615) (lf 1044931881915941000))) (node (node (lf 13355786375) (lf 106115557073053) (lf 108203214782563847118569510) (lf 123158187999296)) (node (lf 46732801187861) (lf 128106595147913) (lf 132507192107217) (lf 46732801187861)) (node (lf 53328528793625) (lf 132506252353681) (lf 3383707) (lf 53328528793625)) (node (lf 15906349229) (lf 123709890977949) (lf 3211631) (lf 15906349229))) (node (node (lf 92919001325701) (lf 1581121) (lf 15638257833) (lf 1015928)) (node (lf 118208171532435) (lf 7315529805) (lf 13651140118577370775602) (lf 118208171532435)) (node (lf 88521223381137) (lf 1761367) (lf 3522869) (lf 88521223381137)) (node (lf 1450033) (lf 69825364451359) (lf 3506553) (lf 1450033))) (node (node (lf 112711552966797) (lf 46734412161093) (lf 68727060930605) (lf 112711552966797)) (node (lf 10404224882845128286226) (lf 7449862223) (lf 1711436586065690716) (lf 10404224882845128286226)) (node (lf 1368103) (lf 48934106603593) (lf 3342667) (lf 1368103)) (node (lf 434227) (lf 140202699612319) (lf 9664659472) (lf 434227)))) (node (node (node (lf 10000375941) (lf 12685107355) (lf 9445746397716005126304) (lf 1597492)) (node (lf 1204243) (lf 127007083520135) (lf 140203773452463) (lf 1204243)) (node (lf 8117414157133615890572) (lf 114912858284177) (lf 141303352131776) (lf 8117414157133615890572)) (node (lf 1532079) (lf 14967087323) (lf 3440993) (lf 1532079))) (node (node (lf 13355901063) (lf 8523341883) (lf 1071984270166769830) (lf 13422461000)) (node (lf 86321931657349) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 86321931657349)) (node (lf 53328528777233) (lf 8855446076609906966672) (lf 3293467) (lf 53328528777233)) (node (lf 7449485359) (lf 123160135041180) (lf 3408241) (lf 7449485359))) (node (node (lf 110511187435657) (lf 869299194305052832) (lf 16175145161) (lf 110511187435657)) (node (lf 84628054144109948558278664) (lf 15906513101) (lf 991351) (lf 84628054144109948558278664)) (node (lf 123708011454621) (lf 103367511405016791359471638) (lf 3178821) (lf 123708011454621)) (node (lf 97318524493969) (lf 69825364353055) (lf 3391869) (lf 97318524493969))) (node (node (lf 43432789811215) (lf 13490495621) (lf 16175177901) (lf 43432789811215)) (node (lf 102814874558611) (lf 16040730831) (lf 2089087) (lf 102814874558611)) (node (lf 127005338443943) (lf 66526426882121) (lf 3424597) (lf 127005338443943)) (node (lf 11363464594523139899412) (lf 140202699514015) (lf 10469408796) (lf 11363464594523139899412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91432dc4ef0a0d 0xd041ae465d89ca 0x13dc267834c8cbf 0x92412681a08cc3) (w 0xd84264835a8493 0xd861fc836886b7 0x1972331c5eb0b0d 0x17842ef466587a6)) (q (w 0x13dc334c59d0ccf 0x62e0c5825e8cd7 0x1412336c1d30119 0xf9c168466f890a) (w 0xddc1a7467187de 0x34c1b646738682 0x19de2f585e88ceb 0xf7427c85070bba))) (q (q (w 0xd7a33cc4ef09c6 0xd0427583770192 0xfa414b836a8cf7 0x13dc33385be852f) (w 0x92c0d045bf8962 0x5440774247848e 0x19341c986428cfb 0x1732340c5fd0cff)) (q (w 0x15ea341c5e90bd6 0x15c2342c5870bd6 0x54430546878bb6 0x166a305c0ef02c6) (w 0x1a2e2f486898bd6 0x14de29b85c509ad 0x12ca2e2c5190839 0x182c31b468d888a)))) (q (q (q (w 0x58c0a986068c17 0x16320a9c0ef0c16 0x15f22c6c5b10b86 0x181e2ce85b18bc2) (w 0x11022c3c6890b0d 0x16942d1460b8536 0xdbe14d836e8b47 0xdb231bc5d30afd)) (q (w 0x133c281468987da 0x1a4610085068d1f 0x492349c29d06d5 0x79c0d046958292) (w 0x1a660a481268d2f 0x16f234dc3310845 0x16642ba45bd8bd6 0x1a760cc82c70a96))) (q (q (w 0x99a34fc0a70181 0x1532350c151049e 0x39a2a6c1990a5a 0x138c32c46a3817a) (w 0x19d61fe86748d4b 0x1a9e15f82db0581 0x18f630a863d0029 0x1aa632183910c95)) (q (w 0x186a355c5a50b05 0x64a356c62702c6 0x1742357c16702d2 0x16c42e746b18ba6) (w 0x1ad61f186928d67 0x16b21f6c3ed06d5 0x152c0cc45ad8bd6 0x16f62de85e88a97))))) (q (q (q (q (w 0x17a624285090d1a 0xc0c1cf82e305a1 0x13b2181c4210846 0x7c413346b78d66) (w 0x11940f881948d73 0x1af62e985e28d77 0x3ba35fc3b109f1 0x131427c46c180be)) (q (w 0x1b1623e84be8d87 0x16da363c0bf01e1 0x16de24982c70d0e 0x17bc2c5c5d30b15) (w 0x15a62e985688d0f 0x174e0b481870305 0x12040d781b3032d 0x19ae33584068d93))) (q (q (w 0x1b2e29785df09f1 0x1044366c66909f1 0x15602a81968d9f 0x14aa368c68b0a0d) (w 0x5a40c1452b8a5a 0x17c42d184068307 0x1b4e33283d30a5b 0xd622c7c5a50b1d)) (q (w 0x157c13d46d589d6 0xb1c2b7827b8a46 0x15be27784f68abf 0x1b5e1d780b7069d) (w 0x15fc29885e309ed 0xd0436a457f869e 0x1b661a0834e8dab 0x12f22b6c5a50ad9)))) (q (q (q (w 0x8dc12346db88e6 0x1b760a6826904ce 0x178a058c0b10bfd 0x133c1a746df8c6e) (w 0x178c2c186e189f2 0x154c2aa85310a66 0x149c29280008a63 0x149e07d81288a4b)) (q (w 0x1562299c2d909ed 0x5fc0d045538a6a 0x14d629a85568ab3 0xb1a2a4c5490331) (w 0x133c27c45578ae6 0x15f42ef834d0ae7 0x170c2e0452f8a5e 0xfdc07e83a28afb))) (q (q (w 0x15ae2e1856a8747 0x14f2058c0b30161 0x148400040b38b62 0x3e409445238a46) (w 0x413d85208a7b 0x1486112825e84f7 0x144a059c0b3069d 0x55412f458387ee)) (q (w 0x1706122867882ab 0xce22e1c2510a25 0x55c04c809b00de 0x19e602e809a8bbf) (w 0x8e2187c30f080d 0x72c0464239843e 0x1b9603180f08dc7 0x13e233cc1f30cf1)))))) (q (q (q (q (q (w 0xed433986df8dbe 0x12f2373c22f016e 0x23a374c4c105be 0x134c21841cb8396) (w 0xed433946eb86be 0x9a40f582488ddb 0x1b7c1a746ef84c6 0x1bc627783b50dbf)) (q (w 0xd3a379c4850a05 0x3d434e46f5876a 0xf8c1b440f381e6 0x197c342834e81eb) (w 0x8d411b81a08def 0x1bee1f8850e8df3 0xd7a059c0b301bd 0x1a7206fc4370b1a))) (q (q (w 0x3ba21bc48f0922 0x1a141af4491806a 0x139c14483770ce6 0xf7432e458d8682) (w 0x1bf61da84f88d0b 0x187c31686710c09 0xc841f484208ce3 0x1c0602c86c68dff)) (q (w 0x6e077801b01d5 0x13b427c86bd0ba1 0x173235ec4ef0ba3 0x1a0c27647038cc6) (w 0x13b4381835c8d07 0x88a381c3790682 0x1a1c32f470581f6 0x1364341865a8d0f)))) (q (q (q (w 0x1ace359834e8d07 0x1a1c342470789da 0x1a1e27580c907ba 0x1bd2384c0370881) (w 0x1c0a35bc3790d6e 0xc5c158470389ba 0x1ee175807a8e17 0x3ca295c52b0001)) (q (w 0x4cc086810f00ca 0x3ce02382b080cb 0xb02086c3410d6d 0xfac1b646b7853e) (w 0x1400180da8e1b 0x36e26e810c800b 0x37a086c4830a25 0x37e27184850512))) (q (q (w 0x1c3e19884590581 0x1c461bc83410de9 0x1c4e0cd819f0475 0x18c237bc3410ded) (w 0x1a9238ac2090422 0xa7c38746a589ba 0x1c5e23a855e8e1f 0x1c660d082510a1d)) (q (w 0x72a336c3070cd9 0xe437141cb8072 0x12a623884a88dc7 0x1292251c4710945) (w 0x9cc15344a588e2 0xa9613982a4854f 0xa5a140c2710501 0x5a40c24297871a))))) (q (q (q (q (w 0x11c623884a6830b 0x5d2240c46f0901 0x119c23d417582ce 0x11e6233847888f7) (w 0xa52149c26d0525 0x11a4249426d84da 0x10962358424852b 0xc0a249c4d90d79)) (q (w 0x11bc364427184e2 0x11be26d85e88607 0x37a253c4670e2d 0x11a421b40df888e) (w 0x62948000886f 0x662294c5450331 0x15c416341998a8e 0x151e2ba82c68a8b))) (q (q (w 0xbe2163c577058d 0x16441ce42f98af2 0x15d62ca839c8ae3 0x10921cec5930739) (w 0x16ac21245778b52 0x15e62e384d6884b 0xbe226bc5c909ad 0x17842b842f98bd6)) (q (w 0x15e62f085788ae3 0x15022bac5a50ae9 0x176429445418aba 0x6662ed81988a53) (w 0x14ea2a2c5db0a89 0x172c2b0453b8b96 0x15862e585768abb 0x158a29fc5990a7d)))) (q (q (q (w 0x166400045638b32 0x151e2cc85468003 0x52139c2730029 0x187c00a42cf859e) (w 0x4e00982d0802b 0xb42004c00905a1 0x594212400f801e 0x5960b2856085a3)) (q (w 0x129a00ac6110029 0x144387442584d6 0x3c009863c894f 0xb0a2b0c6530012) (w 0x15de22f833104fe 0x164619884650581 0x164e31082890c51 0x12f622d84950979))) (q (q (w 0x165631784850c51 0x166626e83790cbd 0x17fa2d2c3790d0d 0x1432115c22b045a) (w 0x934133422d892a 0x16ae18982b08b53 0x78e0f581e30341 0x17da2e3c0d70151)) (q (w 0x172630a865303c6 0x14222e5c3f30ac1 0x1582284c24507a6 0x2622ecc3fb07ea) (w 0x178604085db80da 0x1a4a2f4c3110821 0x156c11945eb81b2 0x13dc236821b0a52))))))) (q (q (q (q (q (q (w 0x11b427b421b89fa 0x156e27984f88467 0x119c11946158452 0x6960d284fc8467) (w 0x140a30fc4950981 0x10ea35ec46d08d2 0x12415746c98536 0x6960d381a48093)) (q (w 0x198227ac4f50a09 0xa5216ac2d505ae 0x92428742d78b76 0x92428645bb8a2e) (w 0xa52286c51703da 0x90c2a542958b72 0x1c3e18484088b73 0x1c5e1e783c50a8d))) (q (q (w 0xaee160801d0575 0x140a38dc1d10949 0xbfc238471d89de 0xbe01782928e3f) (w 0xa4e22d8495097d 0x1742390c3f306d1 0x101a264c4c9099e 0xb2c1de45d18626)) (q (w 0x168c2eb42cb877e 0xefe1068616877b 0x16fe24284ef0b7d 0x4a409381cf0119) (w 0xde41a087068e47 0xefe1df86188e0f 0x1aac27685e50d85 0x13b230cc5b10b9e)))) (q (q (q (w 0x125428646c3870a 0xe3c06986888a1b 0xd601a87088d13 0x7fa384c47d0985) (w 0x1c9e0b587258a6a 0xd72394c6690819 0x161c1ae472b899e 0x1b2c2f645878816)) (q (w 0xec4117865b09de 0x1cbe22684ec8e5b 0x198c33b869106b9 0x7f41a7469189d6) (w 0x1a442ee857b09f2 0xdd41a083ad09de 0x1cce06880ee8e63 0x3c22ccc0c90b31))) (q (q (w 0x1a8239ac0eb0066 0x1b404e47378a2e 0x1cee11284928e73 0x60c04281c30131) (w 0x60e271865a810b 0x102a39ec28906b5 0x138437946d18da2 0x16f62de84b08de7)) (q (w 0x98c28881c70df1 0x1cfe36e814d049e 0x1bae33185ad0dd5 0xe343a0c3310841) (w 0x14440e9812c8e87 0xf3409a85868a23 0x18723a2c0c90b0f 0xa6421d4747841a))))) (q (q (q (q (w 0x12542854299893a 0x1d2e0f886a08e93 0x39a3a6c15101d5 0x10c23a7c14f00ba) (w 0xfc1b647518906 0x1c6c287475386d2 0x91c12f471b8a16 0xa7c0c084408eab)) (q (w 0x1d660fb85788eaf 0xaf6193827d0579 0xa5e14b86b5001d 0xa5a2bbc0590aed) (w 0x14406a829d057a 0xa760dc8480852f 0xc418080970e45 0xb02018c12701d2))) (q (q (w 0xc5c259409780c6 0x1d1c31d41d983b2 0xc7618e84c0857b 0x3ba35ac3310585) (w 0x18c077474780a2 0x1a5a3aec3930eb7 0x7840ca469783ba 0x90c34e475f82fe)) (q (w 0xeb42974761847e 0x88611081048ec7 0x49a3b2c21d0341 0x8bc35f42218442) (w 0x4e420746bf89de 0xc1c252440f862a 0x1a3c1ae41d383a6 0x1a3e0a88262894b)))) (q (q (q (w 0x140a3b3c16304cd 0x1d523b4c4ef0796 0x116c0ca475582a2 0x834307476b83e2) (w 0xc7624d831c8c1f 0x184a24dc171032d 0x5c4213460f8c1e 0x1a6e1c9869a8c27)) (q (w 0xe52372c3930dc9 0x1db607580e700c6 0x108a1d5c3ab0bd1 0x15c07845e985fa) (w 0x1dc6067836e8edf 0x5923b9c39106dd 0x9bc168416584de 0xa76175829c84df))) (q (q (w 0x129a168c3910ee1 0xe4c2bb42eb8726 0x15de22d875e894f 0xa5a284c4e50a11) (w 0x137438342978722 0x1cc61e587308e0f 0x1292273c4e70dd5 0x138c3b444a589c6)) (q (w 0xb561d982d48dd7 0x8642a4843702c9 0x60c28181a90382 0x15c42f8823309ee) (w 0x16242c786670af2 0x7e406380a30cbe 0x183c1a084e5057a 0x70410c85488147)))))) (q (q (q (q (q (w 0x13dc0c185030352 0x163c33385f10466 0xa2c065835f0b12 0xaf429c853b0a46) (w 0x16e229dc60f09ca 0x13dc0c181a90432 0x163c33385f10466 0x15222b8c60f0b12)) (q (w 0x177435e84f70352 0x90c2bc85370bda 0x183c27282030432 0x2ec08485748a93) (w 0x15e411981fb058e 0x141c2f685f10cce 0xa14144826f0a92 0x4295857106b2))) (q (q (w 0xaf406580c50a4a 0x6307853b09ca 0x151c1ce810901ed 0x14a42d984790916) (w 0x140c0d482190486 0x14fc11984f70306 0x162c2b886670be2 0x432f85890b1e)) (q (w 0xd0427282bd0146 0x9dc13c83770d0e 0x9bc29b40018c1e 0xa2406382030a56) (w 0xd641ae81830516 0x139415e86630cee 0x41a740a38c1e 0x28c2ee857b09f2)))) (q (q (q (w 0x61a0837704f2 0x6a426b854d04dd 0xa2410182190486 0x60c35e84f709f2) (w 0x19dc2f2835906ba 0xd342bd86ab0cc6 0xd041bb84e50002 0x183c13d40018c1e)) (q (w 0x3de0e3871e8147 0x131c1c286b30d85 0xef4208410989a6 0xc06041a989da) (w 0x165c1f041c78016 0x14cc1a641fb8a8a 0x86633385b10766 0x183c29185390175))) (q (q (w 0x9be18a81a88177 0x192a13dc49f0a25 0x1a0a1cec4df09d6 0xefa1dec3dd048a) (w 0x17a420e43e18422 0xcac1dc841e88f3 0x122e12786fa883f 0x46c0e781b50ec9)) (q (w 0x131e09486990232 0xce019803706d5 0xefa07ac29b01e9 0x135e1c987150eb6) (w 0x10da032c60f00c9 0x183c29544378c1e 0x149630785248a47 0x1532295c60f0a95))))) (q (q (q (q (w 0x183c29445338c1e 0x66630781988a53 0x1a7210dc60f0435 0x183c3b045398c1e) (w 0x2f405f863c8a77 0x152622a86c88a7f 0x6ae0d981ab097d 0xb1a25fc3130965)) (q (w 0xc4c2af454b8a46 0x15c61bf83588a9b 0x15d60dc81b7023d 0x10fc2acc1690ab1) (w 0x35401980e88b1f 0x78c03580988067 0x5cc21340e980a6 0xf64142857082e7))) (q (q (w 0xa8c22041e389b2 0x28405d45718302 0x2ee13b854a8143 0x1c441a680b5015a) (w 0xa2c142834106fe 0x7401380f0815b 0x83432945978502 0xde01b82a48b67)) (q (w 0x9b22dcc4530879 0x155a136c5570aba 0x16cc316416582ca 0x13bc1e580008abb) (w 0x3bc05280f08b67 0x17a6277866e814b 0x14e2307c1430351 0x2fc073462d88ee)))) (q (q (q (w 0x19be063835c8ca7 0x124234ec715077d 0x34c0734491807a 0x13c41d484f68d67) (w 0x1b26069836a8d7b 0x101a37dc4890a71 0xec15347118796 0xf3c24785028077)) (q (w 0x1bce27786f2891f 0x109a10cc3410431 0x194a159c2b70566 0x116c0c242b780ae) (w 0xa0238fc197031e 0xe443ad401d803a 0x1d7e05c85248eb7 0xbc617b82f10965))) (q (q (w 0xb5616a84750969 0xf641ac82f50e39 0x12d60bb844085ef 0xb1a3b0c1d704c9) (w 0xf541ec84ef0432 0x9e4142854a858f 0x1d9624a843a8a97 0xa240b2476988a6)) (q (w 0x13c40564165850a 0x9dc145854a8ee3 0x4b418385128a97 0x1d061c98740860f) (w 0x16e203bc077023d 0x18a431785b9892a 0x157412447758c6a 0x6862ae81a08493)))))))) (q (q (q (q (q (q (q (w 0x91a138c55d04e1 0x157436e42478aba 0x1be62ae86f88dbb 0x2238cc55d0e31) (w 0x157437740098aba 0x3e2ae800e8ddf 0x16ea009c55d0025 0x157428645bb8aba)) (q (w 0xa5e2ae82968a1b 0x1a5a39fc55d0e7d 0x157426346978aba 0x1d562ae8754898f) (w 0x3a22c7c55d0b1d 0x15742ac40e98aba 0x157609f84108ab3 0x18060ac81630c01))) (q (q (w 0x1d923bbc0090029 0x1d2c317476588aa 0x834317474b8c0a 0x1dee23984bc8ef3) (w 0x1df603184650d69 0x9ac0d483ab0a99 0xeae27685d70b46 0x6940df810b0435)) (q (w 0x109416a84fd0962 0x42e00c826b0abe 0x6f427982d90c59 0x89437c84f909fa) (w 0x6fe10685fa834b 0x1dda10dc1d704d1 0x153600982d5801e 0x98c13481e70491)))) (q (q (q (w 0x6fe10981be8eef 0x1dfe1e6820d0e95 0x180635680b70c01 0x64425e804f0309) (w 0x9240b7847f032e 0x145c308878188c2 0x1e023c1c24d03e2 0x1e0612681f10a2e)) (q (w 0x59c0b484610321 0x1dfc30082670f02 0xf843bc851703e2 0x15c00a4167837e) (w 0x3ac0788735019a 0x181408582a9072a 0x83409880ab0c66 0xd3400c83ab080a))) (q (q (w 0x17542d886670afa 0xf241e184ed0b9e 0xd041ab8401079a 0x6fc1f0837909ba) (w 0x75c178410b82ce 0xaf430281fb0d42 0x17fa0b4c6270a32 0xf6c33d81a5015a)) (q (w 0x13e413b839b02d2 0x199c29786630afa 0x17342ea82250b62 0x13b43bb86210b9e) (w 0x184431385190dca 0xaf41bc84dd0c66 0x59c0858601041a 0x2b60df83e10156))))) (q (q (q (q (w 0x11840b7847f084d 0x59e10686348217 0x186a056c707015a 0x15c0cb4169841a) (w 0x2b40b441a58502 0x92434b8266815b 0x1d540b7819683f7 0xe6e0b8819285e3)) (q (w 0x4b21d5c2530341 0x22e068808b0442 0x1642056c20f0159 0xd7a110c39300c6) (w 0xe4c3be428b8516 0xf6e12985108787 0x2c42fc80b70bf5 0x94e129827a8163))) (q (q (w 0xa2a13dc3db0e31 0x84c2fd428b8196 0x8d411b81fa87b7 0x186a0fdc5190eee) (w 0x185c0fd8235841e 0x17fc0ad86110422 0xeb431383db076a 0x186a056c633015a)) (q (w 0x3ec0d0415b842e 0x85e0af81fa8423 0x2b60b3820d0159 0x168c20581310ed9) (w 0x13b438385d70156 0x10041bc84dd06ae 0x18ca0b3c7030186 0x59c1d68237841a)))) (q (q (q (w 0x144605681bf07c2 0x131a2fcc0c30e05 0x1dc4310460181f2 0x198c37284f906b2) (w 0x173c2e680ab0cce 0xd0427687070c32 0xed415e837909ba 0x18cc2ff8777044a)) (q (w 0x184431381fb0a32 0xf6c1f086ad0c36 0x52056c511015a 0x131c02b804f01f2) (w 0x2b20fdc61101ce 0x42a056c20d041e 0x2b431a44c784ea 0x29c09440ad841a))) (q (q (w 0x14dc215826c8a23 0xbd406382030a96 0xd64281826b005a 0x16c4331867706a2) (w 0x173c2e683b30752 0x1a0c27687070e06 0xde426e834109de 0x3440734203815a)) (q (w 0x334300426d809e 0x5960b285788857 0x5400b852303f2 0xaf406180cd06be) (w 0x13741bc828b04da 0x7ec2ff40178682 0xd441a680b5074a 0x5404f852504f2)))))) (q (q (q (q (q (w 0xa2c00b80e700ae 0xaf41bc84dd0682 0x198c2ab85b104da 0x173c2e682c70432) (w 0xde426e84ef09da 0xf641ea83c1057a 0x1b9431083dd0c0a 0xf6c35683e10c4e)) (q (w 0x91a00bc0ad0796 0x2d6347826903ce 0x31c0fc816506bd 0xe4c31082790a46) (w 0xac02780d102a6 0xd4405f80bd002a 0xb1c10c86630bfe 0x173c2e680db0b62))) (q (q (w 0x13bc00b84ed0156 0xf5431386050c66 0x13741a083cb07ba 0xaf41f080ad06f2) (w 0x1c2c14a401787b6 0xebc0b340c78a8e 0x186c35681590bfe 0xd5c2fc876c81b7)) (q (w 0x62c0c6843e82cb 0x1c7411e848304be 0x59e26e86330d06 0x7041d4834b018d) (w 0x80c38e84930432 0x173c15e84ef0d06 0x78c2eb856d0cee 0x198c1ac8289015a)))) (q (q (q (w 0x13741bc84ed0b9a 0x89431980170682 0xa0c2c985f502ce 0x39c1ac804300ba) (w 0x173406186630cee 0x13741a084ed0e06 0x1b94310861b06f2 0xf6c00b80db02ca)) (q (w 0x652056c0ad07c2 0x80c31940c788c2 0x5e00b80ad0156 0x157a056c2790175) (w 0x123428240bb84d6 0x596008842a81b7 0x59e1f383ef0a99 0x5e106820f002d))) (q (q (w 0x1d642e7418b8c56 0x11b426e837909da 0x5c0c5846b0682 0x62e14e8028802f) (w 0x74c095418d884e 0x334068863c83c7 0x7ee24c843c83f3 0x80e06483cd0cbd)) (q (w 0x178210cc3f70ac1 0x57412f404d809a 0xa2e1d685b284f3 0x18b2026c1e90099) (w 0x33400a429588ea 0xedc1dc8012853b 0x1c040528014858f 0xd4600b86308697))))) (q (q (q (q (w 0xee623e827d084d 0xb5210cc3ff0431 0x7ea163c3b7058e 0x144a0fdc1a10ab2) (w 0x109a0e9c12d03a6 0xb56231817104fe 0x62e0b8827f0316 0x61215bc149056d)) (q (w 0x65c0c981c38386 0x82e10585fc87b3 0x65a0c5c05b0315 0x18321f0c1ef08ae) (w 0x4c412f43e78192 0x12b42bf43ef844a 0xeb41a084ef0dd6 0x16c433b859d080e))) (q (q (w 0xeb41a0834f0af6 0xc64208442b8796 0x9c41e1446b8286 0x149a110c3310442) (w 0x81c31c446d84a2 0x140e343860c895b 0x148e1a78607080d 0x9a2292c6f90eed)) (q (w 0x1492293c1590df2 0x774133452582b2 0x14960ac8525049a 0x68229bc4630ead) (w 0x2b20efc1e903be 0x2240d040ad84d6 0x16602c865283d3 0x6522a5c30d080d)))) (q (q (q (w 0x185a2afc6af0d2e 0x157a227c62f089e 0x1922acc0630ab2 0xeaa032c10f00ce) (w 0x121c37d406784a2 0x3d61c680f4821f 0xee2128c3f306e1 0x146424543ab88be)) (q (w 0x122e26c871c8773 0x17a2051c26b0145 0xaf4050426b89c2 0x123e270848e8143) (w 0x1562110c3930441 0x1c074455988ba 0x22e005808a81d3 0xa5205ac1510169))) (q (q (w 0x11a4087429588ce 0x62778000821f 0x3a2026c14b0099 0xb3404540e982c2) (w 0x52e05e81648117 0x1a5207ec0fd0251 0xdc2c74165822a 0xde0cf84990aee)) (q (w 0x126631784450c51 0x68214ec0d10539 0x113425841c5838a 0xf541a3835c8aef) (w 0xd261a4866e868f 0x95216bc53305ad 0x19022bcc19b033a 0xf943a4458f86fe))))))) (q (q (q (q (q (q (w 0x56e10a815a8b27 0x88204bc45d012d 0xdf42c7421582c6 0x163e23182c28443) (w 0x18820eac4a103a9 0x552250c6290892 0xdec321415583de 0x14a42a7437b8c9a)) (q (w 0x153e1d083ba8a53 0x47c08b82dd082a 0x125c21d45b3813a 0xca425481aa892f) (w 0x13ea0d5c19b0592 0xddc28142c98db6 0xfc439f44a98cae 0x46c00f807887e3))) (q (q (w 0x3c1534079823a 0x83400a411d85f6 0x1274150843a89f7 0x18941a88622893b) (w 0x17d402f86208a07 0x1da402085b880bf 0x9ce13983688b73 0x11ee29985b508f5)) (q (w 0xa52265c4cb0e49 0x185427c853389e2 0x13cc29945b58762 0x57c37c82628a67) (w 0x17a61c784208bc3 0x49a057c0af0ebd 0x17e61b58723060a 0x44003820d0c79)))) (q (q (q (w 0xbec1534007801a 0x4605580f0801b 0x1842264c4c9069d 0xf442034007800e) (w 0x14641f585e88bfb 0x14a629481da8bd3 0xa5227ac23f09e9 0x11d433046018486)) (q (w 0xbc218460784ee 0x13ec31e402f8866 0xe3c06983ec8867 0xea61d484f887db) (w 0xd321d9c3b30c0d 0x158c16c802f09a6 0x1a340d3852b0a76 0x1114121823f0962))) (q (q (w 0xeb4203402f890a 0x556127815485b3 0x11aa222c1630b89 0x135436f438b8716) (w 0x11ae29881ff09a2 0x262150c2a1092d 0x57424bc09d0602 0x8c423b84fc82bb)) (q (w 0x13461d8826e88ef 0x47a0a5c1490295 0x1dba08cc1190472 0x4d42054239804a) (w 0x4fc26844d58762 0xb0c193830289a3 0x130a27dc27f05aa 0x1532298c47d08c2))))) (q (q (q (q (w 0x158e1cf82fd05ba 0xc8e19683230a99 0xcb606a80cf0029 0x3ba0e8c1d10341) (w 0x35c13945c581a6 0x153206cc36d01b2 0x1072139c3210656 0xb1e37f841f058e)) (q (w 0x107421183e304e5 0x13040db81d0883f 0x1520e8c21d0986 0xeb4311405583de) (w 0x101a320c4070c5b 0x19861d686538d9a 0x16a60ac85a90a4d 0x1c22337c32f0a99))) (q (q (w 0x18ca194c45f0652 0x1d4c153468d8e76 0xcc424c42a78e42 0x1134317468f8942) (w 0xccc19b86958c42 0x189400b86228667 0x185a366c38f0d5f 0x1b7e02e86db8e2a)) (q (w 0x17ec30283910d91 0x2820a1c1430272 0xd6432f8019005a 0x16c4331834f069a) (w 0xf2c203859d0b36 0x2f4054402d8682 0x20430b82b7002a 0x49c310833b08a2)))) (q (q (q (w 0x189406985630742 0x41c06e84df005a 0xc2436986050292 0x189c1c183a50c66) (w 0x188c16e83bb059a 0x1262050c2cb07b6 0x17ac3b985f9066a 0x34c0a480a10722)) (q (w 0xb436986250c0a 0x18cc2b183a50612 0x41c1d086270706 0xeec1ed84df01ba) (w 0xb631182cb05ba 0xb5425c84b70a15 0x18a424c844b0c2e 0xdb4390832d0536))) (q (q (w 0x145c11a40a18722 0x28419c84a10e92 0xeec16683db0ac6 0x286016863505ba) (w 0xa963b485b90549 0x185a15bc3390942 0x186c28b87150a4a 0x88a225c611041e)) (q (w 0x5fc2ac82490df2 0x7bc0cb819502de 0x113c24c823500c2 0x28415b844b067e) (w 0xe841ed802d0c6a 0x18441dd82cb059a 0x8ea016c44305ba 0x165c133821d0216)))))) (q (q (q (q (q (w 0x186c30b81f104d2 0x11406280b28143 0x2842fd80b1027a 0x18bc13983b70bfe) (w 0xe943108451089a 0x106c20a841905ba 0xde401683330bea 0x83c31186250682)) (q (w 0x29406086e48167 0xedc1ed806309f6 0xc6c198854d089e 0x105422182dd0166) (w 0x1532059c02d0836 0x282062c31b01ea 0xb1c10985fb041e 0x1884228844d0c5e))) (q (q (w 0x106c34780b3018a 0x158c0168419082a 0xe441ed402d85ba 0x5c312829b06d2) (w 0x2ce01685630c46 0x1a74029823907c1 0xdb4196820f0c36 0xcf431180170c4a)) (q (w 0x2cc01682dd0ac6 0x4f620d841507b6 0xbec17f84570875 0xeea09ec13d0d3a) (w 0xade19c8223859a 0x2ce05982dd027a 0x11402380a10bf5 0xa0c2eb856d055e)))) (q (q (q (w 0x124c1b484ed0456 0xe1431a862509b2 0xedc3118749002e 0xcdc13986210bea) (w 0x106420a841b0662 0xb742b183a50612 0x11e059802d0c66 0x4ec3a485170c35)) (q (w 0x137c36981a90c6a 0x1d2209ec0d30c0a 0x114c30943338a2e 0x36423982750c2e) (w 0x18142b782ad0092 0x175c09b86670ada 0x136427681a90b9e 0x17ec0ad83330c6a))) (q (q (w 0xdb41b48283027a 0xb3a024c6210c22 0x25408b80bd017e 0x34c1b881270546) (w 0x168c20383d30c0a 0x124c27682250bae 0x55c1d0861109b2 0x2cc3138049072e)) (q (w 0xe942b18633005a 0xeec166833b0612 0x36602382cb05ba 0x9d43ba810b0109) (w 0xa0c1518095055a 0x94c12881270342 0x15b430280d30b86 0x13b40d485d70276))))) (q (q (q (q (w 0xe8425584290c22 0xe5c0ab86df0c42 0x18cc01686270092 0xb3419d8309074a) (w 0xccc30d84950596 0x11c1dd80d90c6a 0x137c2b180b305ba 0x136419986348093)) (q (w 0xe440d485fb02b6 0xa6c2fa83690286 0xe941848049066a 0x189c059802d0ac6) (w 0x12601686af008e 0x124042c3830c45 0x1a72023c0470c4e 0x18d42df847305aa))) (q (q (w 0x18bc314832d0e36 0x1d0c18d836d0093 0xe1c31286210bf6 0x106c3118017070a) (w 0xdcc04286270832 0x18cc2b183a50612 0xdb2059c047005a 0x4e40d440d98722)) (q (w 0xcd419885f50c4e 0x4c4380413d8612 0xc2431381a90596 0x158c06c832d0722) (w 0x11c31484db0166 0x1220a1c3a5005a 0x181409e81430832 0xc2417d80d901a6)))) (q (q (q (w 0xb43198563074a 0x2cc023862909b6 0x1262b1839106d2 0x136c13583cf005d) (w 0x93c0f18512805f 0x4f40178634827b 0x15341cc83a10c46 0x4dc2fa8605063e)) (q (w 0x101c0ad838b0262 0xc24315861d0352 0xd5c16e8563074a 0x16c402485fb0552) (w 0x173433b85ad0b9e 0x17542be85d70b46 0x2cc016862f09da 0x11c31484db0c66))) (q (q (w 0x43c10d84b2805f 0x8ac27b861b08ea 0xd3c26484cf044a 0x17fc058861508ee) (w 0x15341cc83b70c46 0x189c20c841b0636 0x16c4333857d005e 0x18bc27685cf0baa)) (q (w 0xb741d283090c3a 0x18a426d802d0c66 0xbe02480b3008e 0xcc42fa860f0c4d) (w 0x1242fd802f066a 0x136c01683a50612 0xbe05980470c52 0x3401f8081024d))))))))) (q (q (q (q (q (q (q (q (w 0x2ac13b83548093 0xf3c37c85b30a8a 0xdac31a81cf012a 0x150c12886990252) (w 0x18140a380d30092 0xe94308862b0c3a 0x188405980470ac6 0x17ec36f80910262)) (q (w 0x95c1d08399005e 0x16a2024c623020e 0x1241e986350a2e 0xc942a685fb0c22) (w 0xb2a024c1f505ba 0x12411a40918802 0x101c2e785b10122 0x6a427685d70b46))) (q (q (w 0xb4023862909b6 0x84c05983a50612 0x124111833a8093 0x12601782dd0802) (w 0x34c00681c70061 0x71c019403187da 0x9dc07980a08067 0x9142828231086e)) (q (w 0x1c8431a84ef0926 0x18141078033001a 0xb74184861d0062 0x173433b802f0c42) (w 0xcdc2fa85d70ada 0x188c13983a10732 0x105416385ff0c2a 0x189c20c841b0ac6)))) (q (q (q (w 0x13b42e786670092 0x18a426d80b3005a 0xc61d28633008e 0xa34048c2870159) (w 0xd3c1aa82af068a 0xc42fd80b1008a 0xb1c2fa83990c46 0x105420d833704e6)) (q (w 0x15b402486270832 0x13b42e785d70b62 0x158c1d283090c56 0x11c31484db005a) (w 0xc601786210166 0x10c401980b10211 0x3626d8283001a 0x8ac11e82650c35))) (q (q (w 0x18d4249826b044a 0x12cc0eb800d0e42 0x181c30a8477021e 0xe641db86230bfe) (w 0x158c1d283090c3a 0x173c33385b1005a 0x15f42e686770b5a 0xc4317872f0baa)) (q (w 0x136c01786210166 0x106431980470c52 0x1d8430d400d8836 0x8940ec84b3047a) (w 0x18d4249859504d6 0xc8c08e85f506c2 0x106420d800d0a9a 0xb416e83a50612))))) (q (q (q (q (w 0x17542be85cd0cee 0x2cc018862f0e5e 0x18a426d802f0c42 0xb7415b8633008e) (w 0xada006c02f0062 0xbc018800d082a 0x3601686af05ba 0xcb2016c2fb06c1)) (q (w 0x34318402f8e02 0xc61078630801b 0x1532019c6190991 0x2ea022c3f507f6) (w 0x15242ca40478032 0x34c33e40498906 0x11540e68440812b 0x28625184710536))) (q (q (w 0xa82043c0870a99 0xc2c20340b188a6 0x7c406340b3879e 0x124425086cc8177) (w 0x95c31386ad0eba 0x3ce01e81810c62 0x17d41e9831908dd 0x7bc302823d0c5e)) (q (w 0x98c31a81d703e2 0x1be42928527016a 0x302087c6310c22 0x39c001800b020e) (w 0x181208ec03d009e 0xbc431a813d8b4a 0x110c24c81f10a2e 0xe4431986250a06)))) (q (q (q (w 0x50e31186310c22 0x10d41a283430121 0x16c4084834f06aa 0x1b0c2e685ad0b9e) (w 0x4261d686328123 0x50c31084a10122 0x39c1b980ab0c46 0x17fc0ac86f90922)) (q (w 0x13c01586110c56 0x18a401e817d02ee 0x3cc31884df0302 0x50e26886328123) (w 0xdcc31886210942 0xebc1a08744828f 0x51c1c886230c4a 0x51e31884df06e6))) (q (q (w 0x51c076c0c101d9 0x5842fa81510c0a 0x13c0c080f3023a 0x41c0058003007a) (w 0x50a048c091007b 0x47631084a10712 0xf42ff8159021d 0x60431480f30122)) (q (w 0xe24310403d82fa 0x18cc23183d30d06 0x1b74221823d0c0a 0x67c0ee855f04ce) (w 0x1844292810f0c6a 0x56401e804f0c62 0x20c0ea85de8123 0x4e431681a88107)))))) (q (q (q (q (q (w 0x147412680830bea 0xc4c31883890802 0x17fc319862f0c42 0x20e318862909b6) (w 0x92c04481650ea9 0x20c302829d04da 0x157c063844308c6 0x18440cd819f03ba)) (q (w 0x56401e804f0006 0x20e2ff86290122 0x56412f87050d2d 0x31e30885ff0df2) (w 0x18c41c481090351 0x181409c86230626 0x7bc31785f5018e 0x136c0ac825f03e2))) (q (q (w 0x184404186f90c52 0x18c425086210bfe 0x5bc124851c8107 0x96c0ca818f08c2) (w 0x100401e804f0106 0x17fc30886290122 0x189406a875a8107 0x1aec24c862306a2)) (q (w 0xf402786310106 0x14dc041c5ff02b2 0x31e22b85708123 0x18c422683510c4a) (w 0x1dac31780910c42 0x188c027803d0106 0x3bc19685028107 0xa7409e40918d9a)))) (q (q (q (w 0x18943ae86230c66 0x18bc22680c70c42 0x85c31a803d0ed6 0x20c31380910c22) (w 0xc02785ff02b2 0x7c424c40c78c62 0x2442218195018e 0x17fc0ac80830c4e)) (q (w 0xf402780030c62 0x113429b86208107 0x6540f8862f0932 0x13c31880918886) (w 0x13740a140c7807a 0x39a079c3890c4a 0xc00580d50182 0x1084006841c821f))) (q (q (w 0x31c0878502827b 0x43e0418107009e 0x1aec0d483190c5d 0x3cc31986210762) (w 0x18c41ab84dd06fa 0x2c06a80ec81e7 0x20c083804f0006 0x189404880f28017)) (q (w 0xf402786310016 0x95c35681310106 0x2e08781610bea 0x9ba048c4df0c61) (w 0xe443118621075e 0xdcc31880f30c4a 0x17d40058091018e 0x43c09886ad02c2))))) (q (q (q (q (w 0x95c027803d0106 0xf602d839a8017 0x17ec041c2130c61 0x31e0b082348123) (w 0x3b61f585190279 0x3ce0b081f50139 0x43e1f183e90a99 0x50e05a81550a39)) (q (w 0xa020a3c1510ed9 0x712011c02305ca 0x9220aac21d035a 0x1d442894157800e) (w 0x70438e415b899a 0x3ec09541658306 0x5f6110837a8257 0xd22074c19d01d1))) (q (q (w 0x146c10a41ad89d6 0x7160b185e88383 0xc1a0e3c4e509e9 0x119c23d41cf87fe) (w 0x5560aa81d083ab 0xb5a062c3270189 0x1c13d41d188d2 0xde0cd803683b3)) (q (w 0x1920f1c05b09f5 0x83c0b440658266 0x5bc0d2810a8267 0xdc10684a082d3) (w 0xc8419581690342 0x99c1348155043a 0x1c0b1851b03e2 0x1a520aac69d0886)))) (q (q (q (w 0x2a0aac155041a 0x78c0528433041a 0x5540e080630726 0x1a740df813302c6) (w 0x4ce00b844306ae 0x5562a380db0a55 0x69628d81630e81 0xd341a78233008d)) (q (w 0x78e28a8592808f 0x58c0d2839f0d35 0x2421941a58a36 0x47c0d880288013) (w 0x46616e82db0232 0x122a0fac4550c15 0x3f210ac2f305ea 0x85e1fb80fd8292))) (q (q (w 0x195a10dc2710d69 0x11fc0ab4221846e 0x7c428b84bd045a 0x8ae28b861e8447) (w 0xd3c1a183450159 0xe443a3422d86aa 0x33c386423381aa 0xf442a54237871e)) (q (w 0x168c27c84fd0a66 0x94e2e785d70cce 0xc64132c1390821 0xe44119834a84db) (w 0x4d42fd85ff00be 0x4de0988621026e 0x18a424c84db09d9 0x9c60b086c084df))))))) (q (q (q (q (q (q (w 0x1c04052803f0865 0x16c161403f81de 0x9ee16a82df04fe 0x46e08d82e9022d) (w 0xa52140c27f0029 0xf0c0ba42a1891a 0xeac13e84a70356 0x131c1aa417588be)) (q (w 0x520d5c631010a 0x16c24d42ad8d46 0x17d41e9840e856f 0x2140a881610c0a) (w 0x133c02342c78c62 0xa72023c6bd09ee 0x18bc0a381f1056e 0xd3c38884af0156))) (q (q (w 0x17742bd859b0ade 0xd041ab83ad010a 0x169430280170886 0x188c10985fb0c36) (w 0x189c319820f0db6 0xd041e586910c62 0x188c2778631010a 0x4da00bc6330c4e)) (q (w 0xf4c36881378272 0x186c04a8605048a 0x6fc10780630722 0x18c436d808509be) (w 0x188c1d684ef0552 0x5c31286330c4e 0x1262558048802f 0x15442d5809303b5)))) (q (q (q (w 0x69c0ea819904ee 0x101c28084bf0aee 0x8ea049c3130822 0x15340b4821f01fa) (w 0x1c5c1e082d30252 0x18ac0e8852b0e3a 0x5c31384df0c3a 0x54431981f104be)) (q (w 0x83c30d86db037e 0x120c36240fd8c62 0xf04022848b065e 0x87c0928129011a) (w 0x3f40d181fb033e 0x179433b85a30166 0x18cc27784f90bba 0x7c4058825f044a))) (q (q (w 0x1a5422684a10892 0x189c04286110886 0x1b6c00580170c42 0x34c121823f047a) (w 0x186c122860502a2 0x11631881bf041e 0x2140f8868d04bd 0x3f636d86310c4e)) (q (w 0x101c2b783c50529 0x3f431783130126 0x15b42d1857d0166 0x173c2eb85d50cce) (w 0x18140a8804509da 0x8f411f82450486 0x21426f861d0c56 0x188431386db030e))))) (q (q (q (q (w 0x186c0df8623002e 0x2d2022c631041e 0x13fc249851d044a 0x101c1e986050c66) (w 0x1b6c308862f0626 0x21427685d70b46 0x6fc00b862109be 0x189c318820f0c36)) (q (w 0xc5426382b08127 0x39c3a780430bea 0x34c12381ab0156 0x3f431986650c0a) (w 0x15b42d182c70126 0x17342eb85b10cee 0x137c30884ed0b9e 0x188431386db010a))) (q (q (w 0x186c0df8623002e 0x14c2049c631041e 0x8c16d81bb04b2 0x11fc0b7810b02d2) (w 0x4c433c40b583e2 0xc2436883150bea 0x67c1e986d3011e 0x2d412381fb0c0a)) (q (w 0x18c404284df0c22 0x2c00b86210c4e 0x1d8a05ac4ef0db6 0x17b436882ab07de) (w 0x13bc33283d30da6 0x65c012869e81fb 0x5fc02e874f0df2 0x4b4094843d0dc6)))) (q (q (q (w 0x196c28283c10906 0x89427c85dd0cee 0x1814069815104be 0x184427780b501fa) (w 0x1884313808509be 0x110c02281bf0c46 0x1b6c107861b03e2 0x24c25086950162)) (q (w 0x1163198631002e 0x186a049c3250cdd 0x42431340b58062 0x11602280fd8c46) (w 0x1894319828b0c45 0x189c00b8621008a 0x11628b86b8802f 0x166c317830d0c81))) (q (q (w 0x4263188627010a 0x1d2c2d484d50bfd 0x42425581f10a2e 0x166c107861b037e) (w 0x18d436d80850c22 0xf243188633002e 0x1dec31441098c4e 0xbbc14784cf0cd6)) (q (w 0x17fc1ad835d0762 0x145c3a585a90192 0x137c30884ab03e2 0x18cc00b8635010a) (w 0x198c31383c90c62 0x28a085c6db0212 0xd3c1a682910032 0x1cbc31183410daa)))))) (q (q (q (q (q (w 0x16742cf85b10d62 0x6b416284df080e 0x18c404281090cc6 0x189c317830d0792) (w 0x189c319810b0c5a 0x18c40df8631046a 0x26c03780868033 0x5240f9805d013a)) (q (w 0x21e28b852480df 0x1d2a037c09300dd 0x1b6c018861b0a2e 0x12ac04880170c6a) (w 0x161c1a086228127 0x137c30880870bfe 0x5c31a86db010a 0x32407e80910c62))) (q (q (w 0x18c411a86270126 0x188c05586d88127 0x18c4313808501ce 0x24436d806301fa) (w 0xd3c055818a8147 0x189c04286230682 0x24c07e86310db6 0x186c0a880a3053a)) (q (w 0x140a051c0910062 0x24c3178357089a 0x144407341098c62 0x4b2085c29d002a) (w 0xc0c371827b01c2 0xb540c5803d00aa 0x93c14c810b02e2 0xf041e6860502a2)))) (q (q (q (w 0x24c31380170c6a 0x18c018861b0016 0x424310845d0122 0x8940a1403d8db6) (w 0xc6425785f509fa 0x173c2f2840709da 0x28c2d886ab0b3a 0x18cc04284df0c22)) (q (w 0x18bc07e86270c62 0x1b6c018861b0126 0x15608486210122 0x101c18884af008d) (w 0x198c2d886670b36 0x21431185990b12 0x6431386310c66 0x424049862f01fa))) (q (q (w 0x140c01e80550c0a 0x1264281401986ae 0x18c41ab80930032 0x189409b86268033) (w 0x19d4302403d8032 0x168c205803d807a 0x5c31a80850bae 0xeb431883910552)) (q (w 0x189431186270c66 0x1c4c0c240478032 0x145c04380bb04c2 0x1844137878303e2) (w 0x186c00580170c6a 0x18c43138085041e 0xa0415f40558db6 0x2c02a829b05a2))))) (q (q (q (q (w 0x13b410784430c36 0x137c0318391008e 0x189436d8627010a 0x8d2023c6310032) (w 0x18c434a84a10446 0x11c00b86350db6 0x18bc04385fe80ab 0x101c2058313026a)) (q (w 0x1b6c3088633075a 0x188431180170c6a 0x13b42eb85a3008e 0x137c313808500aa) (w 0x24e018861b0c62 0x1141d685d10c5d 0x18140a8824f0c66 0x168c018861b0126))) (q (q (w 0x137c02a84ed0bae 0x18d436d8627010a 0x18843188623002e 0x11631881bf008e) (w 0x18941c8802f0eb5 0x2440ac86db0032 0x1a5418981a8805f 0x18cc1d6802f0c42)) (q (w 0x137c30880870c5e 0x18d436d8627010a 0x18c40488623002e 0x641b68624805f) (w 0xdc2023c0450782 0xcb402283c1060a 0x15604880190c4a 0x18c42ff802f0469)))) (q (q (q (w 0x1ee0dc807a805f 0x15341c8803b04a1 0x189400b8635008e 0x8d2023c0910032) (w 0xa4c02380710b76 0x18c4308805500f6 0x1141e080170c6a 0x27433c802f020e)) (q (w 0x24436d805d03e6 0x11c00f80e6808f 0x7cc048805d013a 0x24431880c70db6) (w 0x6406c8624808f 0x15604880450782 0x4740f8845b0455 0x18c426f80470bea))) (q (q (w 0x186c36d8627005e 0x15400b86350062 0x6a411184a0808f 0x137c02a80470612) (w 0x5c31a86db010a 0x188c01783af0c62 0x11e018861b0c4e 0xcb402b816d0e3d)) (q (w 0x7c42dd819b008e 0x1844018861b0016 0x189400b86350db6 0x24402283c10032) (w 0x27400f80148063 0x5840f780a501e2 0x18842fa805f0722 0x189c18483130632)))))))) (q (q (q (q (q (q (q (w 0x24400580190c4a 0xa6c1b440478db6 0x1a5424c839100ab 0xf0400c86250c62) (w 0x8d202fc091008a 0x18bc02f81a9008e 0x137c01783af0062 0x18c43118627010a)) (q (w 0xaa41c8803c805f 0x5c31a80190c4a 0x462018c02f0122 0x52c19c8015017e) (w 0x27404c800d0602 0x147c0ec806d009a 0x11b40ef805d0062 0x24400c862501a6))) (q (q (w 0x5042ff80450782 0x18d4098813b0c0a 0x186c0a285f5002e 0x1b6c308802f0c4e) (w 0x34c12781ce807b 0x1a419682ac808f 0x17d42ff81ef02ba 0x11c302826d026a)) (q (w 0x100c09880170c6a 0x13b42eb85a30c5e 0x114017808500be 0x6431284df0c4e) (w 0x24401e800b0c62 0x148412940478db6 0x177c04781bd049a 0x4d42fa85ff03de)))) (q (q (q (w 0x100c30e860504da 0x13b42eb85a30c5e 0x189c022808500be 0x2c018863109be) (w 0xbc098803d0c66 0x1b6c00b86350122 0x50c2fa4047808e 0xcc2ff8225027e)) (q (w 0x39c08580ab017e 0x21402380d3049e 0x189431183c10c62 0x11431384030032) (w 0xf4319800b00be 0x18d4048802f0262 0xf630886db002e 0xcb4023c28306e1))) (q (q (w 0xf40218057055e 0x175c2b680310c42 0x21426f805f09da 0x189404883c10db6) (w 0xbc20286310032 0x1d2a018c627008a 0x21c28b85ff026a 0x18d436d86270c22)) (q (w 0x12ac0178091002e 0x3439c403d8062 0x34c10b83a300ce 0x181402e81f300de) (w 0x50409d85f50bfe 0xc401e861b028a 0x1894048802f0262 0x1b6c00b86350032))))) (q (q (q (q (w 0x4f2006c6110c4e 0x4cc31283eb071e 0x3428a86310c46 0x188c0998624802f) (w 0x34318838f0033 0x18941de8632805f 0x3431883e30ce2 0x110c01b84a08063)) (q (w 0xdfc0b3803104aa 0x11e4312832b04e6 0x13e41d2841f0846 0x89428385ed0cce) (w 0x9a411e821d0c42 0x1a740f886b90382 0x18d431983c109de 0x1ab40178017027a))) (q (q (w 0x95c28d80830bf6 0x100431884df016a 0x643184017801a 0x1dbc1964031801a) (w 0x1004356869d01d6 0x83c0df802f001a 0x14ec06d40378c62 0xabc1a182150a72)) (q (w 0x19dc2b686f50766 0x8a411885b10cce 0x173c2e685d7062e 0x13b42fa83b50066) (w 0x10c02e85ff070a 0x3bc05e86210d2a 0x18ac196801509ae 0x100435684df0c3a)))) (q (q (q (w 0x18bc34e800b005e 0x18cc2778623002e 0x83c30d800d037e 0xc401b80ab0c62) (w 0x19dc1d98154802b 0xf7c1eb85b10cce 0x173c2e682290462 0x1a5439784930d06)) (q (w 0x137c30e862b0c42 0x13bc00b862f0c62 0x1412019c245076a 0x137c2e686770092) (w 0xf600b862f0c62 0x9bc062829b012d 0x13bc00b8033007a 0x188c01b80bf0bfe))) (q (q (w 0x25430282450c66 0x3434e801500ae 0x186c01881bf005e 0x163a00bc631041e) (w 0x9c34e8057005e 0x18840df8037002a 0x188c3188017070a 0xad41b440278062)) (q (w 0x31419383d9021e 0x5c1c28621004e 0x188c00a80570472 0xbc20086ad0062) (w 0x186c006869d0016 0x2e31881bf041e 0x2c31a80ed0031 0x83c356802f0c36)))))) (q (q (q (q (q (w 0x342008631037e 0x36166871a8017 0x12c425981a70a51 0x5e182803a802b) (w 0xb8419c82fd0115 0x204025809b0132 0x9e059822c8033 0x172a017c24b0df1)) (q (w 0x133c367403187f2 0x16742d8822f0dae 0x1cca019c3ad0822 0xeb41a7403780a2) (w 0xf60e481848077 0x11622c829b0575 0x143a024c5910d39 0x1b2c2c4404b87ca))) (q (q (w 0x146198821a809b 0x8841a083750075 0x19e2a7811680bf 0x1b61d384f10ca5) (w 0x1be1b680d50865 0x1be03780cf06d9 0x1ada038c4eb0405 0xd415f407b806a)) (q (w 0x3c0044035853e 0x180428240098026 0xaf42f285f109ee 0x1aac0e384ef09ca) (w 0x22007c57b0cee 0x1bb41104013864e 0x20e0d781728103 0x21618683c9080d)))) (q (q (q (w 0x992043c0d30e99 0xa1c17c408b862a 0xff406b853c8123 0x4b2049c14d049e) (w 0xa9a04bc12f0222 0x71204dc2cd07e6 0x179c370402d805a 0xe3c04d40a38b0a)) (q (w 0x196425486428137 0x83400540b58c96 0x4e18d80128177 0x1d0c00980f50019) (w 0x1afa006c3eb0842 0x142a009c3b10e52 0xae41b440c587e6 0x8bc37e40c78566))) (q (q (w 0x17dc2e485da81af 0xb7422240d9833a 0x982076c3eb038a 0x142207ac51703ca) (w 0x6a07ec4070d16 0xb7c2404005800a 0x198c1e584a4820f 0xc4c16c41098cee)) (q (w 0x43e015822c8217 0xb2c01182e300cd 0x2be057822c80cf 0x446321873d0c95) (w 0x1a4a00cc14f0031 0x3541ab86430d52 0x4661458220822f 0xca08ec4f10751))))) (q (q (q (q (w 0x19c08f4125827e 0x4de18c855c80cf 0xefa09cc5bd0a09 0x544359413b832e) (w 0x33c06a863c827b 0x2d209fc36d01ab 0xef205ac3570266 0x1924322837f089a)) (q (w 0x2d431f86470c12 0x13f404285b48267 0x54401b41418762 0x13e02783be806f) (w 0x41ea82a1001d 0xd0430a82f70afe 0x19dc3318377076a 0x20435585e50af6))) (q (q (w 0x35a000c22109de 0xf4c009400f89de 0x274180808e8027 0x5840cd81eb01d2) (w 0x64c1df405380a6 0x23e16884328103 0xa9428682fb0981 0x114c28b8769092a)) (q (w 0x3a60f681ba81af 0x9a016c38f0059 0x192c11986430702 0x56429f805f0056) (w 0x17c430185b10b46 0x1394332872d0bda 0x2ac1e98651048a 0x193a013c3ad0016)))) (q (q (q (w 0xefa0a1c447089a 0xdd4038414588ca 0x1561fc805480e3 0x3b2006c38d0019) (w 0x93407a40ed871e 0x51e373822081eb 0x8820a7c6870441 0x14641f841558e62)) (q (w 0x596271816482bb 0x16da001c00300a5 0xe04085405388d2 0x59e124850e8217) (w 0x20adc4c502b5 0x79c1df400189c6 0x5b60ee83be82d3 0xefa0b9c1ef077d))) (q (q (w 0x11841df418783e2 0x64e22b83be8317 0xefa0cbc463077d 0x11741df419988b6) (w 0x6760f083be8337 0xefa02ec05d077d 0x18c1df406180c2 0x15e02b83be80c7)) (q (w 0xefa0bfc17f077d 0x5bc1df41818302 0x5c60b883be82df 0xefa02dc05b077d) (w 0x6441df41898312 0x63e0c783be8323 0xafa0cac195077d 0x8ea0cfc39100c6))))))) (q (q (q (q (q (q (w 0x12ec08341a3843a 0x69e0b7818e820f 0x6a606986a906d5 0x52406983fd03a5) (w 0x5c413f818c8357 0x146c0c584c2835b 0x6e6195847d030e 0x191c306814f0cb1)) (q (w 0x64c220414f8c96 0x192c0998656837b 0x2ee05d851b0a32 0xbfc03d82bb0865) (w 0xa6c2a484550142 0x28607f80a880f7 0x54a03dc2d100f5 0x5c09640ff80c6))) (q (q (w 0x4ec0e180808267 0x3ec0f4843282a7 0x6fe094812d01f2 0xd72001c06b0005) (w 0x3d2035c35f05e6 0xa5c21940f58e26 0xa0e0c237094e 0xcf40258167049e)) (q (w 0x714076806f0012 0xfac003802d071e 0x12e0b182688007 0x3b4016809b0011) (w 0x1ba41908008805b 0x78c0cc81870456 0x15c219409b892a 0x6cc09d40ed809e)))) (q (q (q (w 0x72c04c4167835e 0x121c0484099892e 0x89405580668123 0x9d4011876306aa) (w 0x17f20d7c3ad0b62 0x34433641b38616 0x6ae12781aa8387 0x97c0eb810d097d)) (q (w 0x7160ac86c6821b 0xea0d6c1970359 0xeb42d886670ae6 0x2040208152838f) (w 0x2060b982788083 0x1860b980610275 0x57c133816d0bc1 0x1860cb806082bf))) (q (q (w 0x11fc09d80c7084d 0x241f985bb02de 0x5140c3831d0652 0x14402440c78a2e) (w 0x514031839302c6 0x67c13f808e8093 0x7d40c0829b0336 0x154353800880a3)) (q (w 0x66c03183910e42 0x1274004408f8536 0x2624a8517018a 0x146404d808f0005) (w 0x6740bf81948007 0x1ba4004409b8332 0x61c28b84950332 0x3c400280c08013))))) (q (q (q (q (w 0x127c2e94005814a 0x15240fa8455006a 0x34c0e9403584fa 0x306113855a814b) (w 0x16c0cb81710275 0x6760c58708818b 0x109a0cfc16f0375 0x11fc0b780e90046)) (q (w 0x6ee0ac825e81d3 0x4e20a4c1490b89 0x14fa09cc4e1090a 0x21e0a48087009e) (w 0x3c407580cf01d9 0xeb432341498416 0x72e32686570393 0x14fc06a804f01dd))) (q (q (w 0x191c1da8603017e 0x195c0b1838f0292 0x81c31c820b0396 0x84403c41498e2a) (w 0x16c0d64079800e 0x68600381a080b7 0x1b720d6c007048d 0x1c37c41cb800e)) (q (w 0x74600386ee839f 0x5720e9c0070ea9 0x1c2d4415d800e 0x75e00385ba83ab) (w 0x35a017c007005d 0x1c0df40d7800e 0x31e00380c6837f 0x4ea003c00702bd)))) (q (q (q (w 0xf200ec427003a 0x13fc28e82670326 0x63c09d80330262 0x524117846b02d6) (w 0x5cc105805d016e 0xc4c1c081250bee 0xf632686570caa 0x29c10f85830209)) (q (w 0x294094825f0872 0xf0401e8659049e 0x63c09e801901a6 0x5cc306810b0276) (w 0x4d42ce816b00ba 0x71c23585f70262 0x2dc1c081250066 0x18e410581490c8e))) (q (q (w 0x180c11786430626 0x6632a864d0cae 0x62009c1350025 0x7c06a40198412) (w 0x5cc138809d01e2 0xc2418c85f702c2 0x183200fc0630722 0xd5c1e083d30352)) (q (w 0xdc00d84328067 0xde1c880d302a2 0x45c0a98171027d 0x65c03183910552) (w 0x169c3938040807b 0xf04018840d0d4e 0x5240cb81f7007a 0x195400f80630722)))))) (q (w 0x196432380b70416 0x25430681350026 0xe4431c8063003e 0x82432a822f0416) (w 0x3d8c06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314470925343007018028955312148),(1,77077544409622790311977000),(2,65289890186316335390335112),(3,9445746381771072839720),(4,9408924972110090608680),(5,52),(6,9445881507353758081184),(7,14020097521897116704797),(8,972865490711019541),(9,38388006895676051561898013),(10,500914421684389411279827512961182669799440),(11,126457260597391),(12,594278926635881708575905022005),(13,972865490711134341),(14,71335183565357609498476584),(15,4361215775017217904605665478451240),(17,13423386765),(19,3914883908193966534841528243363871),(22,77077507516134643362963609),(23,869299744127836317),(24,1148540514956050552),(25,532374064366060152035778224200),(26,77077544369090394471342121),(27,7933005281333752307858),(29,102763306790159455309414420),(30,39881505360131287242408039926867689525),(31,65289410746611903988179080),(34,72846304000439192561197189),(35,122060220317767),(36,77380144799400225215291432),(37,9445746381770938777753),(38,1544803399852851260),(39,84121834545192),(40,1040449724912705576),(41,277332120254960645426268094510),(42,9408879927867479810249),(43,84121834528808),(44,7416311779893550694533),(45,1080974421420711976),(46,84122371432488),(47,1531277205459083284),(48,905329638980591656),(49,110511187370024),(50,386578382959305066761281567924922548912145),(51,554657591159695024356519477388),(53,103367511405016791359545366),(54,37782510954695860020707388),(55,999917878961709188),(56,1540284404713824287),(59,66498484090646673965162644),(60,4462635249165329691952883770302608),(61,76775645023134608787054745),(64,7121298999745717608488),(65,1044942877569163397),(66,106389641527147773028917327),(67,534855083855247936189132374056),(69,106389051208817216156065809),(71,9408879927316784029736),(72,1022572628404580881875769827342),(73,9408807857625299656851),(74,7969961819875954598024),(75,67102393467518591308046478),(76,53198897996227114207117448),(77,1085494515534463016),(80,842259452048605331),(81,130568600618777928190623764),(86,262470492295739760873408970758),(87,540424893010434364458247192645979915853830),(88,132506655056079),(89,106390158035981836896297033),(90,9371959409322377273429),(93,9482639881464035418270),(96,1711436584052023349),(98,110512730841128),(99,9408924963313058062376),(106,968358042658701432),(107,9408924972110023557313),(108,477897147109520365625875038224),(109,115457101795695841719599151),(111,2576145825245727513675354702397462),(116,72846340821857649972060200),(118,84122438541352),(121,72845455346594921403482248),(122,1148550409084067996),(123,1144046262788169905),(126,314470019017617731374748925983),(127,534850851139099193152532447262),(131,130306155094188),(132,124826276843654475745517590),(133,106390084321065885277790281),(134,500938017753159896708284349996680447008841),(135,6896353541092103813877025575870484),(136,846815671781787608762110640150),(140,572010484829167689),(141,7564011834922329391252),(142,1711436583985127484),(146,309514329519480530407497375761),(149,67102393593621030745907342),(153,569519520833857488646804070550),(155,106389641527147773028442129),(156,314473646385435442613838282814),(157,1044931881580167208),(158,7932969233844632977544),(160,517287686287222004987772614203659488968733),(161,126451421356105),(162,132506789158952),(163,4501397413886855389213),(164,118205553811509),(165,8191345248066774179987),(167,1144031963700461656),(170,572010484829167669),(171,140200686117036),(173,886442145340542829720847048774),(174,1148541612990914717),(178,14093884498192559169583),(179,1067480666646577192),(180,106114751766568),(182,106114751782952),(183,11611185192),(184,11074052136),(185,106114751537192),(186,76775681912124103710023833),(190,123158724812887),(191,127005338427432),(192,127004801294376),(193,14093884498192559169598),(194,126455515504774),(195,132504104607784),(196,91820295004200),(197,16175145000),(198,72544109348923648565641349),(199,792724804889280552),(200,1044931881714614312),(201,15638257704),(202,1044931881714384936),(203,15638011944),(204,132506789404712),(205,128108608430120),(206,9445818447612454764584),(207,8707709976289488240680),(208,12483674284),(209,105016045437084),(210,8892344073854175944857),(211,792728653314195496),(213,631421964071191471888857800857),(214,106115691282591),(215,69290553035275519063719275102445699157),(217,106389051208817216559063071),(220,1085491219013312552),(221,7121298999746992775321),(222,127006881923112),(223,549702807765541161659186462852),(224,9408924968811555791001),(225,8818259823696691724431),(226,7969862720892540354693),(227,126035128817741066922328084),(228,68727530594397),(229,1153027619291390109),(231,106115557081245),(232,9445881489759759761553),(233,7121289985950399848601),(234,9445881489758954430617),(235,1148550411030372524),(252,716156463525953656),(261,10201530421),(268,1148540514217484408),(278,6896281736338437305702642129993734),(309,14093884498193834369086),(310,106389641527147773028458513),(330,309519165997544756919495245870),(356,63143522693401077372461681260232409148),(360,1040449724912705683),(373,8892371098750474723463),(391,106389051217826615441072201),(419,103367843581520306378563606),(429,12617996333166656798742),(439,1040450275608436886),(462,1753207),(476,140202833617055),(499,86869472370711),(502,1013428126947205273),(530,309519165997544756919897989124),(533,314474553079750605192651513876),(565,309512818362206001125912772628),(566,77077212197062438848536726),(583,14093884496543895789647),(584,972869339471618183),(590,1148545463832207567),(598,12885884981),(602,127558852591655),(613,15975416329177034686484),(627,1022571721747150195846537592854),(657,240188780772721990180549558292),(662,14130642861308592717904),(663,126035128795223068785541180),(666,3547445),(671,707149264137011320),(672,3547421),(681,3547447),(683,14610298737421724516418),(688,119860593524856),(692,3449161),(693,3481929),(698,8744747577974843482260),(700,139650795937950),(702,3481969),(709,3449175),(710,31133234447846165530722324),(721,3514721),(726,3383655),(728,3416405),(729,4401748402645823513273701432918152),(736,4686035995259021262879),(739,968361341395042451),(744,106389641527148872808988745),(748,1004420928095117432),(751,39881383643390443131807643919503704200),(795,3449173),(798,80273342496888),(813,14093884498194169839678),(814,1720444885033271327),(815,103367511432038939215175702),(816,309521885637935051963451965500),(817,3383639),(818,1720444885033295903),(819,3416445),(820,3121505),(822,131401304367238),(825,12544200349122673844244),(827,3383679),(829,12617964806319058239519),(830,7969862721992052097160),(831,977365239832772680),(832,977347096280104984),(834,1720444885033213983),(836,123709487833241),(837,3137889),(844,67101249760377172994998414),(848,9445881489758954447001),(850,17046626391),(853,3514709),(863,14020097521897922011165),(873,38388006895682650980876319),(875,102762273731957281459183645),(888,314474552157359355011298205716),(889,14093884498193834369118),(891,292182262422707962826025254932),(895,77380144799408473029337248),(901,812122821762932697843544236040),(903,106393183302011025042898976),(906,41),(912,1148538315999994054),(917,103367696007569365969592342),(918,314474553264218049226603929629),(923,9408924951216752156825),(940,15385134061506068627509),(946,1148550411634417862),(947,9445746381771072995481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2556423,get4 s2556423 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2556423 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xdc32c80130c19 0x18e432a808f003e 0x1ea009c20b05a2 0x158200fc20b0722) (w 0x7c02a8721006a 0x195c01e829b0026 0x180c10580190722 0x4ca009c2070c9a)) (q (w 0x91430683ed01a6 0x9ac379823d0782 0x13bc27c85dd0cee 0x524327802d0cb2) (w 0x66105865702c6 0x5dc2fb8173031d 0x2dc012820500ca 0x6c32380f10186))) (q (q (w 0xf041ef806f00ae 0x914272865d01b6 0xe3c31d865103ee 0x154c344860d02c6) (w 0x177433b85e70a82 0xc32c84ef09f2 0x195c11781490caa 0x195400c80038416)) (q (w 0x1c5431c8657045e 0x663018013040e 0x25413582450c19 0x8242ee80630cee) (w 0x6e31c820b001e 0xa006c5190019 0x196400d864f0e2a 0x18e40b18657001a)))) (q (q (q (w 0x191c105838f0caa 0x180c0098019040e 0x17409285f68007 0x62c21a813b0556) (w 0x8b4269817b051a 0x18dc05983550dae 0x178c2ce85af02d6 0x8bc35f81c708d6)) (q (w 0x19440a481870cae 0x13a431c80030416 0x19341c08603016e 0x193c32186470412) (w 0x4ec0278184801b 0x1c3c0ce40138322 0x15541e080310b46 0x5ac0b781ff03ae))) (q (q (w 0x82c0a4818b0026 0x8bc0c3851703ee 0x183409a865701ea 0x145c10581870d42) (w 0x180c05b86390006 0x196432382090702 0x363268643001a 0x40c0d685d9025d)) (q (w 0x11fc23e808d0342 0xac0bf805d01da 0x64409d80b1084e 0xd141a18275015a) (w 0xec1aa80b302d6 0x191c05b838108d6 0x168c332860d01a6 0x178c2f286770c6e))))) (q (q (q (q (w 0x195c11786bf0bba 0x61c00481990cb2 0x180c10586510292 0x82432686390006) (w 0x68a006c643001a 0x99c344804b0af2 0x4e28d8163030e 0x3401680030e2a)) (q (w 0x4a00cc6390416 0x3400c87150012 0x81c001820b0c72 0x9143968656801b) (w 0x193c27086030027 0x254306865907a6 0x82c006839100c6 0x18e40068003018e))) (q (q (w 0x66103864d0412 0x6e1c880d306dd 0x183430184e50025 0xa6c32c80330036) (w 0x3400c864d0552 0x6414d87650416 0x1582009c00d0006 0x69428d86ff02ea)) (q (w 0x82c1c8800302c6 0x704256800d0026 0x3400980030416 0xbac022863c8033) (w 0x4c198801905a2 0x82c001800d0722 0xdc400b86988007 0x3f2006c0d301f2)))) (q (q (q (w 0x6b4131401387a6 0x5b40b481cf002f 0x183400cc51d0396 0xc4c0a483730026) (w 0x1964242864d0c86 0xc0ac864f0caa 0xe04323401b8416 0x6c043860d0026)) (q (w 0x193432183130292 0x193c32a8659090a 0x82431c820b0006 0x43c29f4013840e) (w 0xaba00dc6510156 0x6c0738043008e 0xc0a482ed07f2 0x16c4105864706e6))) (q (q (w 0x7e2cf85690b3a 0xc4c1e8807f0121 0x8b40fe811c8057 0xabc04f828d015a) (w 0x39c02180ed0e16 0x199c2b4802b0036 0x16742cd859f0b62 0xc4c223865104da)) (q (w 0x13dc0ab815a8057 0x63c14a842f02de 0x3040bb8179002a 0x16b42be85e5040a) (w 0x15ec2c086ab0aa6 0xf1c090801b0b0a 0x42c20881b30782 0xc4c22386510c76)))))) (q (q (q (q (q (w 0x39c0b984e903ee 0x56401585f700ba 0xf4404840158c72 0x16c42ef801b00fa) (w 0x5242ce859b003e 0x195418984470006 0x191c1b986430c9a 0x7e105805d01ce)) (q (w 0x42c20881230029 0xac2fb8173003e 0x56432183130292 0x18e432b86550c9a) (w 0x82c32383730006 0x73c0e6818e802b 0x143c086851304ba 0x15f4014807302ae))) (q (q (w 0x5c42ce85a1035e 0x1a404c818e803f 0x7c13685f702e6 0x38c06a836502e2) (w 0xdcc323801501c2 0x56432184470292 0xc32b860d0c72 0x5632a864d0416)) (q (w 0x3bc07580bd01d9 0x35407681c4803f 0x54014c01f019e 0x82c001863902b2) (w 0x82c31c81ab0412 0x81c009864f0006 0x74c0c580e88027 0x1aac2f284f9044a)))) (q (q (q (w 0x2ca00ac4ef030e 0x196a015c48f0d16 0x17dc1e083150a5a 0x4f4076805d001a) (w 0x191c27080150036 0x195c27783730056 0x193c321820b0006 0xc5433040158292)) (q (w 0x17400685f70782 0x18dc00d813d01da 0x97c11284f90bc6 0x61c0ac8015047a) (w 0x13bc1b9802b0c8e 0x190c10580030cae 0x352006c1490c9e 0x17404e80e700d2))) (q (q (w 0x1b4c18483150bee 0x191c006860d004e 0x564321814906e6 0x82c0018657030e) (w 0xc0ac8028801b 0x145c0ea40158416 0x5400686590037 0x18e4001820b030e)) (q (w 0x193400982070412 0x4e00a8638801b 0x82c1c880158412 0x81c0094027840e) (w 0x36013800c8053 0x82c006838f0051 0x56400c400d8e2a 0x6610580030c72))))) (q (q (q (q (w 0x6430686d30cad 0xdcc32a83130292 0x6632686590026 0x9e0df81690375) (w 0x4f405f8029822a 0x93c049812901da 0x82c001815907fa 0xa8c0c081bc8057)) (q (w 0x158408080a8805b 0x6842ba84268063 0xce0c9817f0312 0x127c0e780770341) (w 0xce0c98033087a 0x5bc21e849f0341 0xcc17384270312 0x6bc0c9849d0062))) (q (q (w 0x2842fb808b0b3a 0x14fc07380ed00ba 0x524015860d005a 0xdcc31c8159001a) (w 0x6432b80130c8e 0x193410580030c86 0x8c0e780668057 0x5c421d818d093e)) (q (w 0x38c06a83670326 0x56400c802b01c2 0xc10586390026 0x661038643001a) (w 0x39429f81810329 0x183407c85c68047 0x1742fb83150da6 0x5640a480e701da)))) (q (q (q (w 0x2432c865706e6 0x4c31c81870046 0x82c001800d0332 0xc542d985f68057) (w 0x4ec36981cf0042 0x354071860d0136 0x1964011802b01a6 0x61c00483730cae)) (q (w 0x52431c801302b2 0x3410581990006 0x64321864d040e 0xe3c00a40038412) (w 0xe103820b0006 0x3400180510415 0x5a400b40038412 0x1a004c1cb029a))) (q (q (w 0x1742006c009005e 0x4e1d886bf0cd2 0xc4c27786610c8d 0x192c0be83cb0c86) (w 0x73a00ac4010006 0x260e5800902da 0x180a00ac0150ca9 0x168407c84890282)) (q (w 0x15ac094866709ce 0xabc06685670aca 0x82c31d804301da 0xa24189840102fa) (w 0x5e32180030c96 0x334096866d0a25 0x82c076804f00ba 0x163400b80108033))))))) (q (q (q (q (q (q (w 0x82c325864f0286 0x100400183950c86 0x17da008c647075a 0x180c09d812502e6) (w 0x7e4068853f004a 0x64c00c80ef01e2 0x5f432383950022 0xf0432183130802)) (q (w 0x1834127820b02a2 0x1954001864b079a 0x18e432b80150cb2 0x198c39584f88023) (w 0x17442ce859b0cce 0x191c1d68661098a 0x190c0be83130022 0x192c32a86570802))) (q (q (w 0x1842fb40118006 0x11ac2ce816b026e 0x192c1ba80b7038e 0x5632383ad0006) (w 0x39c09480590051 0x16a00bc15100c6 0xf0400b81f9017e 0x1004004851d049e)) (q (w 0x195400880150c06 0x8631c86570416 0x47427e80850849 0x198c333852f0b36) (w 0x197c011c0b90b12 0xaa41ce80210dee 0xeb4001864b06ea 0x195c32a80110c8e)))) (q (q (q (w 0x1c401186f68043 0xf341d68375073a 0x8430680030c96 0x195400882a90c8e) (w 0xc3c02940118cae 0xd6c1a3816505ea 0x19dc08485a30222 0x1afc2ee85e50cc6)) (q (w 0x5f4321863b0762 0x19641e586a50802 0x191a010c0030c96 0x1cdc011c6590232) (w 0x61c10580030c96 0x6d40ab40258c86 0x5840e880f304ce 0x102418483150bee))) (q (q (w 0x193c08886630b36 0x5f4321818701ae 0xa628b84010c96 0x133c0cc84950591) (w 0x198c088835d0c9e 0x10242ce859b0cce 0x1742fb839d062a 0x4d401085170052)) (q (w 0x61c255820b0762 0xf34200817d0c86 0xc32580250c1a 0x6e0c3801a8043) (w 0x190c01086030046 0x8610580030c96 0xdd41d6804d0cbd 0xf2c011c4ef0c8e))))) (q (q (q (q (w 0x9639b86590d4a 0xf3432c86a50045 0x82c0c380250c1a 0x1bda011c0030c96) (w 0x1b5c05b85850996 0xec4323834106ea 0xf34011801b0c06 0x4ec0b580250c1a)) (q (w 0x61c0108063028a 0x82c001864b0022 0x4610486570c72 0xf2c00980090c05) (w 0x195420086590a3a 0x19f2009c0030c96 0x30c1e08019072a 0x4c12781510022))) (q (q (w 0xc325817d0cae 0x18e410586430802 0x155c05786468027 0x133c23a8359050a) (w 0x199c33184f909fa 0x101c2ce859b0b62 0x1954189801300da 0x5f432186510c76)) (q (w 0xe7432b81c90802 0xc32580110196 0x19dc10081828027 0xf2c27784f90bba) (w 0x4c0c387370cb2 0x195c0e480030c96 0xf9c31c80110416 0x4e00880030c96)))) (q (q (q (w 0x5c213827d0431 0x11cc306824f032e 0x5ac2f284fd0192 0x17c23586590d56) (w 0x56407380ab0856 0x191c3018375075a 0x30c001864b002a 0x5632b820b00c6)) (q (w 0x39c1ba80ab08d5 0x192c0a886470392 0x5ac1f3820b0006 0x19540c381450276) (w 0x4c0318657002a 0x18e410580030c96 0x4610480110186 0x11b428981c30255))) (q (q (w 0x64c25a82048027 0x6a00ac2950482 0x4c30140178412 0x5b40b4822f0342) (w 0x89412f865702e6 0x18e4127820b02a2 0xf3430682090027 0xc32583cb0cb2)) (q (w 0x2200cc0110782 0x18e4200851d0412 0x4432b822f0c06 0x3ec055811a8037) (w 0xeb40d083190a46 0x5a42fb834106ea 0x204323821902da 0x195411280130376)))))) (q (q (q (q (q (w 0x54400c80030c96 0x195c11786030416 0x18e400d824f0022 0x7f437b40138412) (w 0x183400c839d0192 0xc32583750026 0x195c0088647075a 0x192c0aa86468027)) (q (w 0x180c00b86590006 0x440098657045e 0x46103820b0c72 0x109c04181070585) (w 0x5ac13a8197018a 0x3fc0ff835303f2 0x190c29a863700c6 0x18341b985e70bc6))) (q (q (w 0x1704378800f0002 0x8bc10581f70c76 0x2dc001864b0682 0x60088657076a) (w 0x1ac14180150c9d 0x179427e867b0b1a 0x15ec35585530cc6 0x19cc05184f109e6)) (q (w 0xe7431d8377028e 0x2dc1a0822f03ee 0xc32580c9076a 0x1a040318004801f) (w 0xee4306800f0c86 0x180c32380010cb2 0x82c0b180dd0006 0x4432686390cae)))) (q (q (q (w 0x44c0cf40018caa 0x49c01781ad04b6 0x96c0d34005812e 0x2240e78027035a) (w 0x4e4327400f8072 0x59c18b84430326 0x8f40d6847301b2 0x3840078097000a)) (q (w 0x193a002c0bf0a7e 0x63c0c9817701be 0x5a403c400f8276 0x5b412e811f00ea) (w 0x7e40b8800f02e6 0x3b400280e70186 0x192c20984170296 0x13bc00681630006))) (q (q (w 0x195c105815d0cb2 0x16008864d0c72 0x7c0fc80570389 0x1934105863902c6) (w 0xddc002400d8022 0x192c32383410caa 0x19fc000800d0006 0x4008820b001a)) (q (w 0x1c0b48156800b 0x3605d800783aa 0x18e41b98393029e 0x3600680b4801f) (w 0x10fc16080f70329 0xd8c216864f0336 0x154c3ac858b040a 0xf742f985ed0bde))))) (q (q (q (w 0x19642778685048a 0xd0432b81f7073a 0x124401f860d0192 0x3403180f10a7e) (w 0x14007864b0c8e 0x18e40b180030002 0x1610580110c9a 0x40028519000d)) (q (w 0x82c31c80110c9a 0x6e40c5801c8003 0x8ec0d881b70092 0x61c0258767043a) (w 0x193410580010a36 0x191a002c6390022 0x1240028009001a 0x192c31c80010a36))) (w 0x44326820b0006 0x2c1068715040e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h64 h91 h114 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have good : Claims4 f s2556423 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 (R u27 Z1347 27) 28),Z2435,Z3952⟩,⟨Z331,(R Z1760 u106 106),(R Z2803 u126 126),Z331⟩,⟨Z651,(R u101 Z1988 101),Z3231,Z651⟩,⟨Z972,Z2234,Z3712,Z972⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1487 85),Z2486,(R Z4038 u90 90)⟩,⟨(R u1 Z408 1),Z1808,Z2852,(R u1 Z408 1)⟩,⟨Z731,Z2045,Z3317,Z731⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2311 101),Z3761,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1570 27),(R (R Z2644 u113 113) u123 123),Z4105⟩,⟨(R (R Z510 u90 90) u106 106),Z1869,Z2910,(R (R Z510 u90 90) u106 106)⟩,⟨Z793,(R u57 Z2067 57),Z3458,Z793⟩,⟨(R u21 Z1144 21),Z2382,Z3829,(R u21 Z1144 21)⟩⟩,⟨⟨Z186,(R Z1654 u92 92),(R u114 Z2686 114),Z186⟩,⟨Z595,(R u101 Z1935 101),(R u57 Z3010 57),Z595⟩,⟨Z820,Z2195,Z3645,Z820⟩,⟨Z1215,Z2406,Z3875,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u28 (R u27 Z1396 27) 28),Z2457,(R Z3970 u106 106)⟩,⟨Z343,Z1773,Z2813,Z343⟩,⟨Z677,Z2011,(R Z3236 u64 64),Z677⟩,⟨Z1018,Z2240,Z3718,Z1018⟩⟩,⟨⟨Z87,Z1510,Z2594,(R Z4043 u90 90)⟩,⟨(R (R Z455 u89 89) u105 105),Z1818,Z2858,(R (R Z455 u89 89) u105 105)⟩,⟨Z773,Z2049,Z3325,Z773⟩,⟨(R u21 Z1085 21),Z2335,Z3769,(R u21 Z1085 21)⟩⟩,⟨⟨Z161,Z1583,Z2655,(R Z4123 u106 106)⟩,⟨(R u27 Z531 27),(R u101 Z1889 101),(R u57 Z2921 57),(R u27 Z531 27)⟩,⟨Z804,(R u57 Z2080 57),Z3521,Z804⟩,⟨(R u85 Z1166 85),Z2387,Z3840,(R u85 Z1166 85)⟩⟩,⟨⟨Z284,(R Z1658 u92 92),(R u37 (R u21 Z2716 21) 37),Z284⟩,⟨Z613,(R u101 Z1940 101),(R u57 (R u27 Z3014 27) 57),Z613⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2217 u105 105) u123 123),Z3654,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1220,Z2413,Z3880,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 (R u27 Z1403 27) 28),(R Z2461 u64 64),(R Z3984 u90 90)⟩,⟨Z353,Z1783,Z2824,Z353⟩,⟨Z698,Z2025,(R Z3261 u125 125),Z698⟩,⟨(R Z1037 u92 92),Z2258,Z3735,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z115 65),Z1520,Z2615,(R (R Z4047 u90 90) u124 124)⟩,⟨Z472,Z1844,(R Z2880 u64 64),Z472⟩,⟨Z777,Z2054,Z3333,Z777⟩,⟨(R u85 Z1107 85),Z2345,Z3789,(R u85 Z1107 85)⟩⟩,⟨⟨Z176,Z1595,Z2667,(R Z4156 u124 124)⟩,⟨Z543,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z543⟩,⟨Z809,(R Z2141 u58 58),Z3546,Z809⟩,⟨(R u85 Z1170 85),Z2391,Z3860,(R u85 Z1170 85)⟩⟩,⟨⟨Z289,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z289⟩,⟨(R Z617 u92 92),(R u37 Z1960 37),(R u57 Z3111 57),(R Z617 u92 92)⟩,⟨(R u114 Z925 114),(R (R Z2222 u105 105) u123 123),Z3663,(R u114 Z925 114)⟩,⟨Z1226,Z2418,Z3885,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),Z2475,(R Z4031 u124 124)⟩,⟨Z400,Z1797,Z2839,Z400⟩,⟨Z719,Z2031,Z3300,Z719⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2276,Z3756,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1548 u90 90) u126 126),Z2627,(R Z4076 u124 124)⟩,⟨Z479,Z1859,Z2899,Z479⟩,⟨Z786,Z2058,Z3412,Z786⟩,⟨(R u85 Z1112 85),Z2370,Z3824,(R u85 Z1112 85)⟩⟩,⟨⟨Z182,Z1636,Z2679,(R Z4166 u124 124)⟩,⟨Z556,(R u37 Z1911 37),(R u57 Z3000 57),Z556⟩,⟨Z815,Z2191,Z3579,Z815⟩,⟨Z1202,Z2399,Z3866,Z1202⟩⟩,⟨⟨(R Z296 u69 69),Z1727,(R Z2776 u50 50),(R Z296 u69 69)⟩,⟨Z645,Z1983,(R (R Z3181 u58 58) u64 64),Z645⟩,⟨(R u27 Z954 27),Z2226,Z3680,(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2425,Z3918,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1353 27),Z2439,(R Z3958 u124 124)⟩,⟨Z332,Z1765,Z2806,Z332⟩,⟨Z656,(R u101 Z1995 101),(R Z3232 u64 64),Z656⟩,⟨(R Z983 u91 91),Z2235,Z3713,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1496 u89 89) u125 125),Z2487,(R (R Z4039 u90 90) u106 106)⟩,⟨(R u1 Z411 1),Z1811,Z2853,(R u1 Z411 1)⟩,⟨Z734,Z2046,Z3318,Z734⟩,⟨Z1076,(R (R Z2325 u105 105) u125 125),Z3762,Z1076⟩⟩,⟨⟨Z141,(R u27 Z1571 27),Z2647,(R Z4111 u124 124)⟩,⟨Z512,Z1870,Z2911,Z512⟩,⟨Z795,(R u57 Z2070 57),Z3470,Z795⟩,⟨(R u85 Z1156 85),Z2383,Z3830,(R u85 Z1156 85)⟩⟩,⟨⟨Z187,(R Z1655 u92 92),(R u114 Z2689 114),Z187⟩,⟨Z600,(R u101 Z1936 101),(R u57 Z3011 57),Z600⟩,⟨Z822,Z2196,Z3649,Z822⟩,⟨Z1216,Z2409,Z3876,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 (R u27 Z1397 27) 28),(R Z2458 u64 64),Z3972⟩,⟨Z344,Z1774,Z2814,Z344⟩,⟨Z683,Z2016,(R (R Z3258 u123 123) u125 125),Z683⟩,⟨Z1021,Z2242,Z3719,Z1021⟩⟩,⟨⟨Z88,Z1513,Z2606,(R Z4044 u90 90)⟩,⟨Z459,Z1830,Z2859,Z459⟩,⟨Z774,Z2051,Z3327,Z774⟩,⟨(R u85 Z1103 85),Z2340,Z3774,(R u85 Z1103 85)⟩⟩,⟨⟨Z172,Z1587,Z2656,(R Z4130 u124 124)⟩,⟨(R u27 Z532 27),(R u101 Z1891 101),(R u57 Z2922 57),(R u27 Z532 27)⟩,⟨Z805,Z2135,Z3524,Z805⟩,⟨(R u85 Z1167 85),Z2388,Z3854,(R u85 Z1167 85)⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z285⟩,⟨(R Z614 u92 92),(R u101 Z1941 101),(R u57 (R u27 Z3015 27) 57),(R Z614 u92 92)⟩,⟨Z883,(R Z2218 u105 105),Z3656,Z883⟩,⟨Z1222,Z2414,Z3881,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 (R u27 Z1404 27) 28),Z2467,(R Z4011 u124 124)⟩,⟨Z370,Z1787,Z2829,Z370⟩,⟨Z702,Z2028,(R (R Z3263 u123 123) u125 125),Z702⟩,⟨(R Z1039 u92 92),Z2267,Z3737,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1521,Z2616,(R (R Z4048 u90 90) u126 126)⟩,⟨Z475,Z1848,(R Z2884 u64 64),Z475⟩,⟨Z779,Z2055,Z3337,Z779⟩,⟨(R u85 Z1109 85),Z2346,Z3810,(R u85 Z1109 85)⟩⟩,⟨⟨Z178,Z1599,(R u114 Z2674 114),(R Z4157 u124 124)⟩,⟨Z545,Z1905,(R u57 Z2926 57),Z545⟩,⟨Z810,(R Z2142 u58 58),Z3566,Z810⟩,⟨(R u85 Z1171 85),Z2392,Z3861,(R u85 Z1171 85)⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1698 65) 101),Z2753,Z290⟩,⟨Z621,(R u37 Z1969 37),(R u57 Z3112 57),Z621⟩,⟨(R u114 Z928 114),Z2223,Z3665,(R u114 Z928 114)⟩,⟨Z1227,Z2420,Z3886,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1456 21),Z2476,(R Z4035 u90 90)⟩,⟨Z404,Z1799,Z2840,Z404⟩,⟨Z720,Z2042,Z3310,Z720⟩,⟨(R u85 Z1060 85),(R u37 Z2290 37),Z3758,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1551 u90 90) u126 126),(R (R Z2641 u113 113) u123 123),(R Z4097 u124 124)⟩,⟨Z480,Z1865,Z2901,Z480⟩,⟨Z787,Z2059,Z3415,Z787⟩,⟨Z1128,(R (R Z2376 u106 106) u126 126),Z3825,Z1128⟩⟩,⟨⟨Z183,Z1641,Z2680,Z183⟩,⟨(R Z564 u91 91),(R u101 Z1932 101),(R u57 Z3001 57),(R Z564 u91 91)⟩,⟨Z816,Z2192,Z3598,Z816⟩,⟨Z1203,Z2400,Z3868,Z1203⟩⟩,⟨⟨(R Z298 u69 69),(R Z1735 u50 50),(R Z2778 u50 50),(R Z298 u69 69)⟩,⟨Z647,(R u101 Z1985 101),(R Z3183 u58 58),Z647⟩,⟨(R u27 Z956 27),Z2228,Z3707,(R u27 Z956 27)⟩,⟨Z1294,Z2426,(R Z3923 u90 90),Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z1367 27),Z2444,(R Z3964 u90 90)⟩,⟨Z334,Z1770,Z2811,Z334⟩,⟨(R Z669 u69 69),(R u101 Z1997 101),(R Z3233 u64 64),(R Z669 u69 69)⟩,⟨(R Z988 u91 91),Z2237,Z3715,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,(R Z2511 u50 50),(R Z4040 u90 90)⟩,⟨(R u65 Z434 65),Z1813,Z2855,(R u65 Z434 65)⟩,⟨Z771,Z2047,Z3321,Z771⟩,⟨(R u21 Z1078 21),Z2329,Z3763,(R u21 Z1078 21)⟩⟩,⟨⟨Z159,(R u27 Z1572 27),Z2652,(R Z4120 u106 106)⟩,⟨(R u27 Z522 27),(R u37 Z1873 37),(R u57 Z2919 57),(R u27 Z522 27)⟩,⟨Z797,(R u57 Z2074 57),Z3517,Z797⟩,⟨(R u85 Z1157 85),Z2385,Z3833,(R u85 Z1157 85)⟩⟩,⟨⟨Z261,Z1656,Z2692,Z261⟩,⟨Z606,(R u101 Z1938 101),(R u57 (R u27 Z3012 27) 57),Z606⟩,⟨(R u21 (R u1 Z849 1) 21),Z2203,Z3652,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1217,Z2411,Z3878,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 (R u27 Z1398 27) 28),(R Z2459 u64 64),(R Z3978 u124 124)⟩,⟨(R Z349 u69 69),Z1775,Z2815,(R Z349 u69 69)⟩,⟨Z694,Z2019,(R (R Z3259 u123 123) u125 125),Z694⟩,⟨Z1034,Z2254,Z3721,Z1034⟩⟩,⟨⟨(R u1 Z103 1),Z1516,Z2610,(R Z4045 u90 90)⟩,⟨Z466,Z1839,Z2862,Z466⟩,⟨Z775,Z2052,Z3328,Z775⟩,⟨(R u85 Z1104 85),Z2341,Z3784,(R u85 Z1104 85)⟩⟩,⟨⟨Z173,Z1588,Z2664,(R Z4138 u124 124)⟩,⟨Z539,(R u101 Z1895 101),(R u57 Z2923 57),Z539⟩,⟨Z806,(R Z2138 u58 58),Z3525,Z806⟩,⟨(R u85 Z1168 85),Z2389,Z3858,(R u85 Z1168 85)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z287⟩,⟨(R Z615 u92 92),Z1958,(R (R Z3073 u58 58) u64 64),(R Z615 u92 92)⟩,⟨Z921,(R (R Z2219 u105 105) u123 123),Z3658,Z921⟩,⟨Z1223,Z2415,Z3882,Z1223⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1410 28),Z2472,(R Z4012 u124 124)⟩,⟨Z383,Z1788,Z2837,Z383⟩,⟨Z703,Z2029,Z3298,Z703⟩,⟨(R Z1040 u92 92),(R (R Z2270 u106 106) u124 124),Z3739,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1529,Z2618,(R Z4049 u90 90)⟩,⟨Z477,Z1850,(R Z2885 u64 64),Z477⟩,⟨Z781,Z2056,Z3339,Z781⟩,⟨(R u85 Z1110 85),Z2348,Z3817,(R u85 Z1110 85)⟩⟩,⟨⟨Z179,(R Z1605 u91 91),(R u114 Z2676 114),(R Z4162 u124 124)⟩,⟨Z547,(R u37 Z1906 37),(R u57 Z2928 57),Z547⟩,⟨Z811,(R Z2143 u58 58),Z3569,Z811⟩,⟨Z1180,Z2394,Z3862,Z1180⟩⟩,⟨⟨Z291,Z1712,Z2767,Z291⟩,⟨Z622,(R u37 Z1970 37),(R u57 Z3118 57),Z622⟩,⟨(R Z930 u90 90),Z2224,Z3668,(R Z930 u90 90)⟩,⟨Z1228,Z2421,(R Z3901 u90 90),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1475 85),Z2484,(R Z4036 u90 90)⟩,⟨Z405,Z1800,Z2849,Z405⟩,⟨Z721,Z2043,(R (R Z3311 u124 124) u126 126),Z721⟩,⟨(R u85 Z1062 85),Z2299,Z3759,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R (R Z2642 u113 113) u123 123),(R Z4098 u124 124)⟩,⟨Z486,Z1866,Z2907,Z486⟩,⟨Z788,Z2060,Z3433,Z788⟩,⟨Z1129,(R (R Z2378 u106 106) u126 126),Z3826,Z1129⟩⟩,⟨⟨Z184,Z1647,Z2683,Z184⟩,⟨Z565,(R u101 Z1933 101),(R u57 Z3002 57),Z565⟩,⟨Z817,Z2193,Z3620,Z817⟩,⟨Z1213,Z2401,Z3873,Z1213⟩⟩,⟨⟨Z300,(R u114 Z1750 114),(R u114 Z2791 114),Z300⟩,⟨Z648,(R u101 Z1986 101),(R (R Z3184 u58 58) u64 64),Z648⟩,⟨Z968,Z2229,Z3708,Z968⟩,⟨(R u28 Z1300 28),Z2427,(R Z3937 u124 124),(R u28 Z1300 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 (R u27 Z1395 27) 28),(R Z2456 u64 64),Z3966⟩,⟨Z335,Z1771,Z2812,Z335⟩,⟨Z671,(R u101 Z2000 101),(R Z3234 u64 64),Z671⟩,⟨Z989,Z2239,Z3716,Z989⟩⟩,⟨⟨(R u65 Z70 65),Z1507,(R u114 (R Z2590 u113 113) 114),(R Z4041 u90 90)⟩,⟨(R u65 Z437 65),Z1814,Z2856,(R u65 Z437 65)⟩,⟨Z772,Z2048,Z3322,Z772⟩,⟨(R u21 Z1080 21),Z2332,Z3764,(R u21 Z1080 21)⟩⟩,⟨⟨Z160,Z1582,Z2653,(R (R Z4121 u106 106) u124 124)⟩,⟨(R u27 Z528 27),(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57),(R u27 Z528 27)⟩,⟨Z798,(R u57 Z2076 57),Z3519,Z798⟩,⟨(R u85 Z1159 85),Z2386,Z3835,(R u85 Z1159 85)⟩⟩,⟨⟨Z262,(R Z1657 u92 92),(R u37 (R u21 Z2710 21) 37),Z262⟩,⟨(R Z612 u92 92),(R u101 Z1939 101),(R u57 Z3013 57),(R Z612 u92 92)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2205,Z3653,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1219,Z2412,Z3879,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u28 (R u27 Z1401 27) 28),(R Z2460 u64 64),(R Z3983 u90 90)⟩,⟨(R Z352 u69 69),Z1782,Z2823,(R Z352 u69 69)⟩,⟨Z697,Z2022,(R (R Z3260 u123 123) u125 125),Z697⟩,⟨(R Z1036 u92 92),Z2256,Z3722,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),Z1519,Z2613,(R Z4046 u90 90)⟩,⟨Z469,Z1843,Z2871,Z469⟩,⟨Z776,Z2053,Z3331,Z776⟩,⟨(R u85 Z1106 85),Z2342,Z3786,(R u85 Z1106 85)⟩⟩,⟨⟨Z175,Z1589,Z2665,(R Z4151 u124 124)⟩,⟨Z542,(R u101 Z1898 101),(R u57 Z2924 57),Z542⟩,⟨Z808,(R Z2140 u58 58),Z3545,Z808⟩,⟨(R u85 Z1169 85),Z2390,Z3859,(R u85 Z1169 85)⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z288⟩,⟨(R Z616 u92 92),(R u37 Z1959 37),(R u57 Z3106 57),(R Z616 u92 92)⟩,⟨(R u114 Z922 114),(R (R Z2220 u105 105) u123 123),Z3661,(R u114 Z922 114)⟩,⟨Z1225,Z2417,Z3883,Z1225⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1413 28),Z2473,(R Z4017 u90 90)⟩,⟨Z386,Z1796,Z2838,Z386⟩,⟨Z718,Z2030,Z3299,Z718⟩,⟨(R Z1041 u92 92),(R (R Z2275 u106 106) u124 124),Z3752,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1540,Z2619,Z4070⟩,⟨Z478,Z1854,Z2888,Z478⟩,⟨Z784,Z2057,Z3341,Z784⟩,⟨(R u85 Z1111 85),Z2359,Z3820,(R u85 Z1111 85)⟩⟩,⟨⟨Z181,Z1606,(R u114 Z2677 114),(R (R Z4165 u124 124) u126 126)⟩,⟨Z551,(R u37 Z1908 37),(R (R u57 Z2929 57) u58 58),Z551⟩,⟨Z814,Z2170,Z3570,Z814⟩,⟨Z1182,Z2398,Z3863,Z1182⟩⟩,⟨⟨Z293,Z1723,Z2768,Z293⟩,⟨(R Z639 u5 5),(R u37 Z1972 37),(R (R Z3179 u58 58) u64 64),(R Z639 u5 5)⟩,⟨Z936,Z2225,Z3670,Z936⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2424,(R Z3915 u124 124),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1481 85),Z2485,(R Z4037 u90 90)⟩,⟨Z406,Z1801,Z2850,Z406⟩,⟨Z723,Z2044,(R (R Z3316 u124 124) u126 126),Z723⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3760,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1566 27),(R Z2643 u113 113),(R Z4103 u106 106)⟩,⟨Z496,Z1868,Z2908,Z496⟩,⟨Z792,Z2061,Z3447,Z792⟩,⟨(R u21 Z1133 21),(R (R Z2381 u106 106) u126 126),Z3827,(R u21 Z1133 21)⟩⟩,⟨⟨Z185,(R Z1653 u92 92),(R u114 Z2685 114),Z185⟩,⟨Z587,(R u101 Z1934 101),(R u57 (R u27 Z3003 27) 57),Z587⟩,⟨Z819,Z2194,Z3632,Z819⟩,⟨Z1214,Z2402,Z3874,Z1214⟩⟩,⟨⟨Z309,(R u114 Z1754 114),(R u114 Z2792 114),Z309⟩,⟨Z650,(R u101 Z1987 101),Z3211,Z650⟩,⟨Z969,Z2231,Z3710,Z969⟩,⟨(R Z1313 u58 58),Z2428,(R Z3944 u90 90),(R Z1313 u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
