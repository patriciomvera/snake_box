import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2566474 : Store4 := (node (node (node (node (node (lf 57349) (lf 876603) (lf 66526426882133) (lf 3342663)) (node (lf 42333143965709) (lf 11363464596172608667668) (lf 1013431976714764448) (lf 3539325)) (node (lf 100615985504407) (lf 106115691307167) (lf 679987) (lf 11275165736)) (node (lf 35736342732825) (lf 1695949) (lf 3522833) (lf 1015915))) (node (node (lf 4630585349) (lf 15906349229) (lf 6376104027) (lf 3359063)) (node (lf 82209907429028706310520840) (lf 66524279136309) (lf 130857454854310) (lf 126454038577176)) (node (lf 119307280507029) (lf 869299194305052832) (lf 114248139091603012690067514) (lf 13087719478)) (node (lf 123708011454617) (lf 15906480269) (lf 3490077) (lf 123708011454617))) (node (node (lf 11208351879) (lf 12819226791) (lf 123709890977949) (lf 3490145)) (node (lf 46732801122323) (lf 1548349) (lf 15638012073) (lf 10469965852)) (node (lf 102815008792731) (lf 56630687899719) (lf 8523849841) (lf 917571)) (node (lf 1368103) (lf 62127843385361) (lf 3162411) (lf 1368103))) (node (node (lf 79791760533807327459983364) (lf 106114751766697) (lf 140202833862875) (lf 3391859)) (node (lf 30238650343447) (lf 35738356211759) (lf 110620845065368920025317422) (lf 12215148598)) (node (lf 34636831121435) (lf 40136939708425) (lf 3187075) (lf 1015892)) (node (lf 1384489) (lf 12544200348022960848916) (lf 3473719) (lf 1384489)))) (node (node (node (lf 1204357) (lf 1532079) (lf 66526426882073) (lf 3162443)) (node (lf 95117487743109) (lf 93696104730989123407855654) (lf 13060772241828601151522) (lf 9664659472)) (node (lf 118209782161559) (lf 140200551866527) (lf 8523800663) (lf 139649252048936)) (node (lf 106113677910173) (lf 5436448837) (lf 3522835) (lf 1015920))) (node (node (lf 11074183301) (lf 7449485359) (lf 122060556427418) (lf 3539287)) (node (lf 7674566190327676371080) (lf 66524816023605) (lf 66528037642343) (lf 10201563160)) (node (lf 972865490711134356) (lf 581699) (lf 8389501021) (lf 12214689846)) (node (lf 417827) (lf 7449731143) (lf 3211553) (lf 417827))) (node (node (lf 13356032135) (lf 16040583343) (lf 53332690034775) (lf 3228003)) (node (lf 46730922074117) (lf 35738221977645) (lf 1007723) (lf 100066161770526)) (node (lf 981886983952621714) (lf 98531217785703672605851654) (lf 8523817025) (lf 1015875)) (node (lf 56628540153895) (lf 123709085556881) (lf 3309867) (lf 56628540153895))) (node (node (lf 110511187370119) (lf 3691421747) (lf 140202833862863) (lf 3449251)) (node (lf 47832447000599) (lf 69823216705567) (lf 140203773452463) (lf 983075)) (node (lf 52231030431767) (lf 99135754527527676485877768) (lf 3260675) (lf 15033262176)) (node (lf 26940786647049) (lf 103367511432038939215151174) (lf 3178813) (lf 26940786647049)))) (node (node (node (lf 1335431) (lf 4094009381) (lf 66526426865689) (lf 3293515)) (node (lf 112711552868493) (lf 93696104730988573316399126) (lf 61029808365639) (lf 10939990040)) (node (lf 1253401) (lf 1581121) (lf 7986667575) (lf 15033172020)) (node (lf 123708011454623) (lf 5167947789) (lf 3408153) (lf 17046683772))) (node (node (lf 2617319431) (lf 4228243471) (lf 51133398294557) (lf 3293533)) (node (lf 82814444134824463330082835) (lf 66524279021593) (lf 57731273269289) (lf 10469408796)) (node (lf 1269787) (lf 46734412161093) (lf 69827243532351) (lf 139650191573046)) (node (lf 1351717) (lf 14027448519) (lf 3227941) (lf 1351717))) (node (node (lf 22541666164743) (lf 26941189333009) (lf 69825498701855) (lf 3408231)) (node (lf 46732801122309) (lf 68723570810925) (lf 15906480301) (lf 126454441230366)) (node (lf 85837127663781805736280084) (lf 127008023109831) (lf 8389599297) (lf 126457259802696)) (node (lf 88859811084653856798556166) (lf 6107603027) (lf 3309875) (lf 88859811084653856798556166))) (node (node (lf 110512261111941) (lf 3691405331) (lf 140202699579551) (lf 3187075)) (node (lf 47830836371463) (lf 96114251527134608856891438) (lf 7584194641) (lf 11274715176)) (node (lf 8191210140627843104910) (lf 8560226109437932765320) (lf 3514795) (lf 139653010145376)) (node (lf 89464347826477860678565896) (lf 103367511432038939215052822) (lf 3244351) (lf 89464347826477860678565896)))) (node (node (node (lf 873787397950718084) (lf 12685025453) (lf 119311441666201) (lf 3424597)) (node (lf 87420906365063) (lf 12282282134) (lf 108203214755541699262988326) (lf 105563317338136)) (node (lf 84628054252200188107210772) (lf 4362477601) (lf 8389615675) (lf 983092)) (node (lf 123705863938193) (lf 15906513101) (lf 3244315) (lf 123705863938193))) (node (node (lf 10134560903) (lf 11879702695) (lf 68725718556749) (lf 3318163)) (node (lf 29138736029715) (lf 4228341787) (lf 66527500509225) (lf 123155772080156)) (node (lf 10404368998033204142098) (lf 13490495621) (lf 17114710206) (lf 12885819456)) (node (lf 10773132750418740527108) (lf 16040714439) (lf 3227943) (lf 10773132750418740527108))) (node (node (lf 40133852209157) (lf 62125695672361) (lf 52232641437727) (lf 3342703)) (node (lf 85771907383428) (lf 106115557073053) (lf 62129856897071) (lf 10604216350)) (node (lf 8117414157133615939724) (lf 8486466157489704943750) (lf 8121098337) (lf 13422788680)) (node (lf 127005875314855) (lf 51132995510293) (lf 3506485) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 11363464596172608782372) (lf 6510321697) (lf 3342715)) (node (lf 87421443301523) (lf 140200686117051) (lf 1007715) (lf 13087604776)) (node (lf 18144022470673) (lf 745549) (lf 3178765) (lf 917611)) (node (lf 1044931881915941000) (lf 122060220711062) (lf 3178821) (lf 1044931881915941000))))) (node (node (node (node (lf 548869) (lf 10994736881380318609442) (lf 48934106603545) (lf 3408201)) (node (lf 9887797121270329483268) (lf 1499191) (lf 1013431976714698912) (lf 3359103)) (node (lf 118208171548823) (lf 140200686117039) (lf 13651140118577370775602) (lf 11275206696)) (node (lf 87046201075363972919820312) (lf 1794253) (lf 3358995) (lf 1925244))) (node (node (lf 4630618117) (lf 15906218125) (lf 8255152219) (lf 3408215)) (node (lf 82209907429036952849072140) (lf 66524279136297) (lf 127558852591782) (lf 10201423896)) (node (lf 88520954912905) (lf 106115624206496) (lf 8389615709) (lf 109963377180726)) (node (lf 123708011454609) (lf 5436465223) (lf 3522845) (lf 123708011454609))) (node (node (lf 13355835527) (lf 11745419407) (lf 123709890863261) (lf 3514795)) (node (lf 29139004497941) (lf 35738222026805) (lf 893035) (lf 10469998620)) (node (lf 120407194837147) (lf 47833655336967) (lf 8523849825) (lf 1597552)) (node (lf 30239724216359) (lf 123709085573321) (lf 3195179) (lf 30239724216359))) (node (node (lf 79791760605864921497911300) (lf 106114751766673) (lf 123710025162959) (lf 3252619)) (node (lf 47830836387863) (lf 35738356211743) (lf 110621361578709332567638062) (lf 1335403)) (node (lf 52229017165847) (lf 44535120453641) (lf 3195139) (lf 14362214486)) (node (lf 26940786663461) (lf 12544200349672429617172) (lf 3506487) (lf 26940786663461)))) (node (node (node (lf 1335429) (lf 1053944579064430754) (lf 53332287332425) (lf 3195211)) (node (lf 112709673787525) (lf 93696104730989123407855638) (lf 129757942939812) (lf 9664692240)) (node (lf 118209782145171) (lf 140200551833775) (lf 8523800631) (lf 12214255668)) (node (lf 123705863954589) (lf 6241787981) (lf 3211543) (lf 17046683760))) (node (node (lf 13221666949) (lf 4228243495) (lf 1810525) (lf 3178845)) (node (lf 7674638256168252850316) (lf 31339638497305) (lf 62129454243913) (lf 139648178307096)) (node (lf 972861642219094152) (lf 680003) (lf 8389369917) (lf 12214730806)) (node (lf 811043) (lf 5302181903) (lf 3244321) (lf 811043))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 53332690001999) (lf 3309923)) (node (lf 46732801155093) (lf 35738221977629) (lf 1941739) (lf 105563719991326)) (node (lf 1286173) (lf 118211393167559) (lf 8523751521) (lf 1597564)) (node (lf 56627600613383) (lf 123709085524113) (lf 3522861) (lf 56627600613383))) (node (node (lf 84122371432581) (lf 3959857203) (lf 140202833862815) (lf 3473785)) (node (lf 47830836371475) (lf 34638307647519) (lf 1076488969238724782) (lf 1335416)) (node (lf 86441664369572614550798350) (lf 99135754527527676485861384) (lf 3293443) (lf 15033303136)) (node (lf 89464347826477860678582308) (lf 103366625961301253300994070) (lf 3244349) (lf 89464347826477860678582308)))) (node (node (node (lf 1597575) (lf 4094009357) (lf 66526426767385) (lf 3342667)) (node (lf 43432789811215) (lf 104465886920854) (lf 56631493189671) (lf 92369177608216)) (node (lf 18143619768341) (lf 35738356260897) (lf 8121032761) (lf 15435874356)) (node (lf 106113677893785) (lf 7315628109) (lf 3473689) (lf 106113677893785))) (node (node (lf 4764803079) (lf 7449600047) (lf 53332555767885) (lf 3342685)) (node (lf 10134659219) (lf 4228358203) (lf 66528037642313) (lf 100066027552796)) (node (lf 17044376608787) (lf 46734143692805) (lf 69826438225983) (lf 109964048269376)) (node (lf 29140078370853) (lf 14966989007) (lf 3309861) (lf 29140078370853))) (node (node (lf 40133852209159) (lf 62125695688745) (lf 69825364451415) (lf 3539303)) (node (lf 86321931657363) (lf 68723570810909) (lf 130307833036972) (lf 10604077086)) (node (lf 85837127663780156267462668) (lf 127008023044231) (lf 8389533793) (lf 13422649416)) (node (lf 88859811120682653817520134) (lf 5704933395) (lf 3375413) (lf 88859811120682653817520134))) (node (node (lf 92919001391241) (lf 92484965266054652776169490) (lf 1843297) (lf 3219847)) (node (lf 47832447049751) (lf 96114251527134608856825886) (lf 111225344864161882050265136) (lf 100066832859176)) (node (lf 8191210140627843072142) (lf 8560262138234951729288) (lf 3547567) (lf 15435956326)) (node (lf 792726454291169416) (lf 122060287959238) (lf 3277119) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 11879686285) (lf 123709622395033) (lf 3473749)) (node (lf 927837190414786694) (lf 104465886920854) (lf 108203214782563847118569510) (lf 109961363914776)) (node (lf 84628054252196339615170568) (lf 106115691421873) (lf 8523833435) (lf 1015860)) (node (lf 123708011454621) (lf 14027432077) (lf 3277083) (lf 123708011454621))) (node (node (lf 11208302727) (lf 12819243183) (lf 51132995575837) (lf 3342687)) (node (lf 46730922074131) (lf 8254906427) (lf 15638257865) (lf 126454307012636)) (node (lf 10404369013426501156891) (lf 1630279) (lf 17114579134) (lf 12885884992)) (node (lf 95119098552453) (lf 16040714383) (lf 3309863) (lf 95119098552453))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 69825364418591) (lf 3457393)) (node (lf 1237015) (lf 103916332482716) (lf 69826438291535) (lf 139648580960286)) (node (lf 8117414157133615890572) (lf 1646665) (lf 8121098305) (lf 139651399532616)) (node (lf 127005875364007) (lf 12544200349672429731908) (lf 3522869) (lf 127005875364007))) (node (node (lf 7379454313395251101828) (lf 11363464596172608782356) (lf 106389051217826615441096736) (lf 3391869)) (node (lf 100615582834835) (lf 106115691372719) (lf 1007699) (lf 109962437656616)) (node (lf 53328528793629) (lf 745551) (lf 3244301) (lf 1925232)) (node (lf 385069) (lf 1777753) (lf 3260741) (lf 385069))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433773) (lf 66526426882121) (lf 3457353)) (node (lf 9887797121271134789636) (lf 30239992635415) (lf 1013431976446263456) (lf 3383707)) (node (lf 100615582834823) (lf 140200686117023) (lf 8121147479) (lf 11275272232)) (node (lf 87046201075363972919820304) (lf 1794255) (lf 3391763) (lf 17046683755))) (node (node (lf 4630814725) (lf 3288719399) (lf 6376087635) (lf 3473751)) (node (lf 82209907429036952849072136) (lf 66524279136281) (lf 130857387475110) (lf 10201464856)) (node (lf 720660063086346376) (lf 106115489988768) (lf 8389615677) (lf 117659958689846)) (node (lf 303139) (lf 6376005711) (lf 3522847) (lf 303139))) (node (node (lf 11208417415) (lf 16040452263) (lf 121510666272924) (lf 3539297)) (node (lf 46731190542357) (lf 33539064504349) (lf 909419) (lf 92369580261406)) (node (lf 120407060603027) (lf 56630687948871) (lf 8523817073) (lf 983107)) (node (lf 56628003282983) (lf 123709085573265) (lf 3244331) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 140202833862871) (lf 3375481)) (node (lf 30238247673863) (lf 34638576148511) (lf 110621361574202983892762670) (lf 917539)) (node (lf 52231030448159) (lf 57729259970569) (lf 3227907) (lf 14362280022)) (node (lf 22542605918217) (lf 1761367) (lf 3522871) (lf 22542605918217)))) (node (node (node (lf 1597573) (lf 3288703013) (lf 66526426865737) (lf 3244363)) (node (lf 95118293082253) (lf 93696104703966975552176150) (lf 1892455) (lf 85772107743256)) (node (lf 118209782145159) (lf 140200551833759) (lf 7986798679) (lf 12885426228)) (node (lf 106113677910169) (lf 6241755205) (lf 3277079) (lf 1015928))) (node (node (lf 7231862348606289805445) (lf 3154436111) (lf 53332555817045) (lf 3244381)) (node (lf 7674638256168252833928) (lf 66524279119913) (lf 66527500755017) (lf 86871887822876)) (node (lf 972865490711134344) (lf 811075) (lf 14020088513050138345532) (lf 12214796342)) (node (lf 1351843) (lf 7449862223) (lf 3326241) (lf 1351843))) (node (node (lf 1122313) (lf 1450033) (lf 69825498701911) (lf 3342691)) (node (lf 46731190509573) (lf 68723839311925) (lf 1958123) (lf 109961766567966)) (node (lf 51131384569883) (lf 127007486189767) (lf 8389599345) (lf 13422461000)) (node (lf 56628540203047) (lf 941365585509941392) (lf 3522863) (lf 56628540203047))) (node (node (lf 92918464454789) (lf 3557187603) (lf 140202699612375) (lf 3506553)) (node (lf 47832446984211) (lf 69823216672815) (lf 1144045712696787118) (lf 1015843)) (node (lf 105014031999119) (lf 114912455614601) (lf 3326211) (lf 15033368672)) (node (lf 89464347826474012186542088) (lf 103367511432038939215151126) (lf 3309885) (lf 89464347826474012186542088)))) (node (node (node (lf 1335443) (lf 7315234829) (lf 123709622509769) (lf 3375445)) (node (lf 9961593105863934074886) (lf 12752183462) (lf 108203214782563847118798918) (lf 10200973336)) (node (lf 13745439023113) (lf 35738221944865) (lf 13872496543862660726840) (lf 876596)) (node (lf 123705863938201) (lf 14027432133) (lf 3490073) (lf 123705863938201))) (node (node (lf 4764917767) (lf 7449468943) (lf 68725987057749) (lf 3211615)) (node (lf 10403111059) (lf 4094124083) (lf 66528037642281) (lf 105563585773596)) (node (lf 32437673631771) (lf 11953832472922519257092) (lf 115457101795695841518534718) (lf 123158187999296)) (node (lf 29139809902597) (lf 14027448463) (lf 3162407) (lf 29139809902597))) (node (node (lf 13745036271621) (lf 35737416605737) (lf 52232909938719) (lf 3342701)) (node (lf 86321931657349) (lf 95509714830349899919622172) (lf 1957999) (lf 10604118046)) (node (lf 85837127663781805736230924) (lf 7896134315035445444742) (lf 8389533761) (lf 13422690376)) (node (lf 88859811120685952352403462) (lf 6107619411) (lf 3391797) (lf 88859811120685952352403462))) (node (node (lf 110511187435657) (lf 29140480991253) (lf 6510338141) (lf 3277179)) (node (lf 47832446984199) (lf 106115691405495) (lf 974931) (lf 105564391079976)) (node (lf 1318945) (lf 8560262142083443753096) (lf 3383707) (lf 15436021862)) (node (lf 1044928033423917192) (lf 122060287959190) (lf 3350935) (lf 1044928033423917192)))) (node (node (node (lf 872488965) (lf 15906250925) (lf 119311374549144) (lf 3490133)) (node (lf 927837191354310790) (lf 31339772813353) (lf 131407277777063) (lf 10201235480)) (node (lf 84628054252200188107210760) (lf 869299194305052832) (lf 8523833403) (lf 17046683700)) (node (lf 106113677861009) (lf 14832738501) (lf 3326235) (lf 106113677861009))) (node (node (lf 13355786375) (lf 11879702671) (lf 68725718556701) (lf 3375457)) (node (lf 29139004465171) (lf 94905178124558541550665754) (lf 15638257833) (lf 10469859356)) (node (lf 10404369013426366930962) (lf 47834058006599) (lf 140203706269886) (lf 12885917760)) (node (lf 11611218085) (lf 1712209) (lf 3457321) (lf 11611218085))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 105785658228184424664121374) (lf 3482023)) (node (lf 17044108140563) (lf 1564735) (lf 69826438291503) (lf 11275624488)) (node (lf 1302559) (lf 44535120453701) (lf 14167666970339222224960) (lf 917588)) (node (lf 6715398561535624495238) (lf 12544200349672429731860) (lf 3359031) (lf 6715398561535624495238))) (node (node (lf 15944059559941) (lf 11363446580124630417428) (lf 1013431976714764496) (lf 3416479)) (node (lf 118207768879251) (lf 106115691372703) (lf 811091) (lf 123156577386536)) (node (lf 18144022437905) (lf 876635) (lf 3211535) (lf 983147)) (node (lf 483373) (lf 53332287348821) (lf 3342661) (lf 483373))))) (node (node (node (node (lf 1106053) (lf 1532077) (lf 48934106505241) (lf 3490121)) (node (lf 86321394720901) (lf 93694038668630720082395158) (lf 1013430876934635680) (lf 3342721)) (node (lf 118207768879239) (lf 140200551866551) (lf 8121147447) (lf 11275305000)) (node (lf 87046201075363972785569808) (lf 1053962173398220994) (lf 3490067) (lf 983152))) (node (node (lf 10000343173) (lf 4228259887) (lf 8255168603) (lf 3490135)) (node (lf 6493974569610265067656) (lf 35737953542185) (lf 1908841) (lf 10201530392)) (node (lf 7969714099905612644488) (lf 565315) (lf 68727731888189) (lf 123157516910646)) (node (lf 319523) (lf 6375989319) (lf 3178785) (lf 319523))) (node (node (lf 13355901063) (lf 12819226767) (lf 1826911) (lf 3162467)) (node (lf 29138736029701) (lf 68723570860085) (lf 876643) (lf 10603626526)) (node (lf 120409073885339) (lf 56630687883271) (lf 8523817057) (lf 1597560)) (node (lf 30239321546759) (lf 123709085556937) (lf 3260715) (lf 30239321546759))) (node (node (lf 92919001325703) (lf 797232803100295312) (lf 123710025162911) (lf 3408249)) (node (lf 47830433718279) (lf 69823216705591) (lf 140203773452495) (lf 1335408)) (node (lf 34636696870935) (lf 99135754527527676485877828) (lf 3252619) (lf 14362312790)) (node (lf 57727112241161) (lf 52232641372183) (lf 3359035) (lf 57727112241161)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 48933972287513) (lf 3260747)) (node (lf 112710479126669) (lf 93696104730989123407757334) (lf 57731273252903) (lf 86871619387416)) (node (lf 7896026205551422750854) (lf 140200551768223) (lf 7986798647) (lf 13422362676)) (node (lf 123705863954585) (lf 7315497029) (lf 3375385) (lf 17046683768))) (node (node (lf 1105927) (lf 7449468967) (lf 68725718605909) (lf 3277149)) (node (lf 1543675923) (lf 66524279119897) (lf 66527500754985) (lf 92369446043676)) (node (lf 972865490711117960) (lf 1630403) (lf 2089087) (lf 12214829110)) (node (lf 1368227) (lf 6375989263) (lf 3178789) (lf 1368227))) (node (node (lf 13745036271623) (lf 35737416622121) (lf 53332690001951) (lf 3359079)) (node (lf 46732801187861) (lf 33538661785629) (lf 13429788191944845393964) (lf 123155906297886)) (node (lf 51131384602653) (lf 127008023060679) (lf 8389599329) (lf 117661166649416)) (node (lf 56628540137479) (lf 5839167571) (lf 3277107) (lf 56628540137479))) (node (node (lf 110511187370117) (lf 3959873587) (lf 140202699579599) (lf 3539321)) (node (lf 30238650327047) (lf 69823216607263) (lf 7584194665) (lf 1335420)) (node (lf 8191210140627843104918) (lf 7969930299079227113608) (lf 3350935) (lf 15033401440)) (node (lf 89464347826477860678582280) (lf 103367511405016791359471638) (lf 3326269) (lf 89464347826477860678582280)))) (node (node (node (lf 1597587) (lf 90673421238059478307602444) (lf 123709622509721) (lf 3391829)) (node (lf 9961593105864873598982) (lf 12752183446) (lf 108203214782563847118798886) (lf 100065759117336)) (node (lf 84628054144109948558278664) (lf 4362575921) (lf 8389615707) (lf 917556)) (node (lf 106113677893777) (lf 14832771277) (lf 3522841) (lf 106113677893777))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 53332555767837) (lf 3277151)) (node (lf 1220629) (lf 8254890043) (lf 62129453998121) (lf 109961632350236)) (node (lf 50029859676187) (lf 13758963909) (lf 17114710238) (lf 12885778496)) (node (lf 10773096719422698307588) (lf 14966972615) (lf 3211559) (lf 10773096719422698307588))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 69825364418639) (lf 3285391)) (node (lf 83572884127876) (lf 106115557187741) (lf 62129856897103) (lf 10604183582)) (node (lf 8117414157133615939732) (lf 8486430125394151096454) (lf 8389402689) (lf 13422755912)) (node (lf 100616656707719) (lf 5839151123) (lf 3424565) (lf 100616656707719))) (node (node (lf 110512261177481) (lf 33538661720085) (lf 53332690051105) (lf 3309947)) (node (lf 84022336846697872777953286) (lf 106115691405471) (lf 974899) (lf 11274838056)) (node (lf 18144022470681) (lf 647245) (lf 3178761) (lf 15436054630)) (node (lf 1044931881915957384) (lf 118761685827734) (lf 3547567) (lf 1044931881915957384)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 1794139) (lf 3539285)) (node (lf 1187857) (lf 31339772813337) (lf 130857454854342) (lf 123155503644696)) (node (lf 84628054252200188107194376) (lf 106115624304800) (lf 8255135803) (lf 105565330604086)) (node (lf 123705863905425) (lf 14832738445) (lf 3440925) (lf 123705863905425))) (node (node (lf 10134610055) (lf 16040468655) (lf 105181121531399715726917660) (lf 3408225)) (node (lf 46731190509587) (lf 12819341499) (lf 128108608430249) (lf 10469900316)) (node (lf 87421711769747) (lf 56630151028807) (lf 8523849849) (lf 139650862661696)) (node (lf 11342749829) (lf 53331750363153) (lf 3522857) (lf 11342749829))) (node (node (lf 40134926082057) (lf 106114751783057) (lf 123710025195735) (lf 3359091)) (node (lf 47830433718291) (lf 35738356244535) (lf 110621361578709332567834702) (lf 1335348)) (node (lf 18144022454295) (lf 57729259987013) (lf 3162371) (lf 983124)) (node (lf 8486285992611741450374) (lf 12544182333624451366932) (lf 3408183) (lf 8486285992611741450374))) (node (node (lf 24740957921293) (lf 11363464594523139899412) (lf 8302034753247350751392) (lf 3441021)) (node (lf 87421443301511) (lf 140200686117047) (lf 811059) (lf 126455112319016)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 3244303) (lf 1925240)) (node (lf 483375) (lf 48934106603593) (lf 3293511) (lf 483375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2290c4c90a41 0xc0c1054793879e 0x13d41f5479585f2 0x32c13d43eb87e2) (w 0x11bc1f943f184d2 0x1e5e342862088df 0x163c3ccc6850bb9 0x1e6e13481190516)) (q (w 0x19f433d479d8196 0xbb40e182888cf7 0x16bc2e281b70406 0x157c2b285610ace) (w 0x26a285c50b000a 0x100c08c479f8496 0x1e5c2c747a181d2 0x13dc28083ec8f47))) (q (q (w 0x11a423083868f4b 0x3cc134828a8f4f 0xf3c1ff83dc8f53 0x1a0e34286828f57) (w 0x14441ff80f307dd 0x64436c47ad879e 0x82a3d7c76f0e7a 0x1d5a17bc2f70602)) (q (w 0xc06353876d0836 0x188631086850c29 0x175e2eb86690b3d 0x1ec60d0818d0d9d) (w 0x197e2ba865f0a05 0x14ea3d9c46b0901 0x174a238c471060a 0xc3414b47b58f32)))) (q (q (q (w 0x185e33e86168f6f 0x9fa3dcc2a104f9 0x19022ebc1550bae 0x1edc38f46418c86) (w 0xd3c1fb47bb8e7e 0x186633486188f7b 0xf860aa83e10b3e 0x167e399841b0e69)) (q (w 0x19a63ad841b0ee1 0x1b3e366841b0d9d 0x82a2c5c58b01ed 0x8b4144475b84c2) (w 0x9a43dc42318462 0x15c62b885a08f73 0xdfc2e486390c21 0x75c14c45a18406))) (q (q (w 0x63418283228f7f 0x1f061828172831b 0x17523e1c5090f1d 0x1d1c00c47c58cfa) (w 0x190c2ec47c78dd6 0xc1c10547c98c3a 0x1876321861c860f 0x1f2e38881a10e19)) (q (w 0x1f360ca81930e69 0x6b60d681af03e9 0x1f3e1ef86170ccd 0xf7a327c6850c9d) (w 0x172410147d18a02 0x1f4e0ec82988b93 0x1f020a2c1450851 0x1b823e0c19108d6))))) (q (q (q (q (w 0x623eac1af0532 0x9ea3ebc10501f6 0x198c2b247d98a02 0x7e23edc0050b8a) (w 0x87e269821d043e 0x15b23eec2690511 0x190c313456d8ade 0xcd2313c5e30adf)) (q (w 0x18243efc5610bf2 0x33c1ee47e186fe 0xf3c1ee47e3886e 0x1ea628887a88fcb) (w 0x181a3f3c6270519 0x15cc2cb46078c86 0xc8c16c82f68b2f 0x1ac217bc189064a))) (q (q (w 0x186433f40c5818a 0x159c2b280048c33 0x159e2b985be8acb 0x9f22dfc5730bc9) (w 0x1796065829f04d2 0x80a2b9c5730bb5 0x171410145db8fb6 0x19fe0ba811e8b8b)) (q (w 0x196a306c60d06fd 0x19f42c8465b8cba 0x32c13e45d58baa 0x181632e86048fb7) (w 0x32c06247e98b26 0x1fae30b8590818b 0x15862b0855f0009 0x157a2dec65d0b79)))) (q (q (q (w 0xfba2afc0050fbe 0x1fac08c465d8fce 0x1fac1ee47df87ba 0xa3c27b82868fd7) (w 0xa3e063811e850f 0x13de2ba85dd0519 0x19722bac06b0151 0x1e409745dd8a22)) (q (w 0x1ed63da827a8cbb 0x1eaa121c2430139 0x98c3ca47ed887a 0x1e1a3f7c31f064a) (w 0x1fce3c687f18a82 0x82a3fac43d07b9 0x86413347f789d2 0x1fee22f83f28ff3))) (q (q (w 0x1ff617f84650a75 0x1ffe3c9862107b9 0x200616b82d90415 0x45a401c46b0a75) (w 0x1eec36547eb8fd6 0xc923ddc0db01c6 0x1fa408b48058336 0x12414c47e986d2)) (q (w 0xee42764049808e 0x136c26e85a089db 0x90612081de89b7 0x90226ec03b0259) (w 0xfdc14c82970092 0x18841f742418212 0x14341a083ff0f56 0xbec4004621879e)))))) (q (q (q (q (q (w 0x14b2403c323064a 0x4243ea46198c32 0xcec25242418482 0x14e424e82949013) (w 0x9c094449d85fe 0x8e41914027825a 0x20363cb86649017 0xa52407c2f50415)) (q (w 0x68418f481185fe 0x1fce3f9878e9027 0xc8a40ac5410f1d 0x15043c648178342) (w 0x206e21e86c09033 0xdaa40ec7f10f1d 0x8fc29c481f8782 0x12410c7950646))) (q (q (w 0x202c14a456d8ada 0x3cc36a480b85f6 0xc2c18348238e56 0x209629f873c860f) (w 0x1cf4413c54d0e71 0x24003810e9053 0x20b611c82929057 0x11a404582430ae9)) (q (w 0x22e14a853b0f4e 0x1e4a203c4070ead 0xf3c3fa457587fe 0x153438b482f8802) (w 0x20ce15688318e36 0x1c6a41ac53f0e39 0x20cc3c648378a7e 0x20ee06787f49073)))) (q (q (q (w 0x826102820905b5 0xb6e41987f11071 0x22c29d83c90f4d 0xc8c10c880b04ce) (w 0xb6c3c782ff063e 0x1cec0d0877f03c2 0x4140808719054e 0x22e41987470fae)) (q (w 0x202c18f87f90645 0x20b4191474785fe 0xf3c3ff47a785f6 0x1fc617f82968faf) (w 0x1cec16d87f98f1e 0x22c4198719054e 0xa9e1a083e88117 0x169216dc2fd0525))) (q (q (w 0xa8c38545a58bee 0xa7439647ff8e32 0x22e04587ff055a 0xac634a82b10e31) (w 0x1ffe15682ab0d4d 0x22e04582b18562 0x22c36f82ad0dd5 0x1b7e28287c28117)) (q (w 0x15443e1c55b0f11 0x12e425a87549017 0x82c184853a8973 0x15342a287908613) (w 0x1afc3fa8788905b 0x1e7e1dd879e8feb 0xd62121c0410485 0x13342754359865e))))) (q (q (q (q (w 0xd5e197835689d7 0x772197c32f06a9 0x6bc0ef41dd835e 0xd5626584d283bf) (w 0x133a269c4cd09d9 0x69c0e944cf8986 0x7560d381d483a7 0x9ca0d3c1a703a1)) (q (w 0xc9c19a41a98352 0x9ce194834883a3 0x139219ac4c509c5 0x131426f4349898a) (w 0x138626284e089bf 0x6da244c4c70911 0x6940dc41b7834a 0xfc614f83f08373))) (q (q (w 0x1eea10fc4cb043d 0xa7c3ce44cb81d2 0x131626284da89c7 0x142a120c2830481) (w 0x15ac00241a5834a 0x13962b1800489b7 0x2c2002c5690009 0x161405844ed8b06)) (q (w 0x158e2c380b08a17 0x80a058c5890161 0x170c10145698b82 0x80e2e382028ad7) (w 0x8da10bc5cb042d 0x173c0d442378b9a 0x6a62e881a88b07 0xdfa15ec5e70579)))) (q (q (q (w 0x182c1bf45858c12 0x1626307837e8b0f 0xdfa2e0c61106fd 0x1924244437f8c26) (w 0x171e32684888b87 0x12222e5c64b0911 0x198428144898c8e 0x173633a85208a07)) (q (w 0x14822e7c6790a41 0x1a1427645218cee 0xaf634282bc89db 0x140a285c67d0a15) (w 0x190c2ca45038cfa 0x158e32185628b2b 0x16022d1c5f70b45 0x17dc05845818bee))) (q (q (w 0x85e2fb82168163 0x16d211bc5f7046d 0x19c42b445b58ce2 0x161633885848ad3) (w 0x1392244c6710911 0x19cc2b544e58ce6 0x161e33985868ad7 0x16e22d8c6630b61)) (q (w 0x198c2e145b98cc6 0x174632b85fa8b87 0x80a002c6570009 0x195c2c442038cae) (w 0x179e31c85fe8b13 0x136a2fbc6390c61 0x18e42e044db8c72 0x16762fa859c8b83))))))) (q (q (q (q (q (q (w 0x16b22f7c5f50bdd 0x1be400c45ad8bea 0x17ee3a580188beb 0x622ffc7430031) (w 0x5c1c340198e42 0x360068386802f 0x171a009c013070d 0x6ac2e543878356)) (q (w 0x12260d584888b8f 0x17d20d5c1ab0b85 0x1bbc2fd45c38dba 0x17d637385fe8b97) (w 0x1f1a00cc6e10031 0x1dfc0068013002e 0xb8c079828a8bf7 0x17fe0ec84a285c7))) (q (q (w 0x1452304c307052d 0x182e15480cf0f9e 0xfac1eb83430ac9 0x11542e043d787da) (w 0x10043c9460f88b2 0x4cc27646118a0a 0x1ed43d444ed84da 0xc0c191461384d2)) (q (w 0x97c131880e8c63 0x9ea31cc325063e 0x190e3e286170fa2 0x72e0e281cb0bb5) (w 0x191e131825f0415 0x1926375877f0d12 0x1b22138c2710515 0x1b6a325c731060a)))) (q (q (q (w 0x192e32582fd05fe 0x37605d80dd0231 0xa2a326c3050dad 0x1e641ee850109ea) (w 0x4642c8858f0c2e 0xd2c237465781c2 0x198e0e3828c8cc3 0x562338c08d014d)) (q (w 0x80c2f941498292 0x47a101c2b305e6 0x19ba179c0570192 0x4f40b545f38b2e) (w 0x19d602f83688ce7 0x93e12782550b91 0x194a12ac3d107b5 0x4c2fa46538b7e))) (q (q (w 0x77233bc77b002e 0x776251849f048a 0xa22122c24909d5 0x73628782e1039a) (w 0x19e6002858d01ed 0x19f6383854d0e05 0x1c12342c4fb0a59 0x1b6e38187070a9a)) (q (w 0xfdc231803d06ad 0x4241fb46f987ea 0xb6441088008e43 0x135c19f84948e63) (w 0x1d0e27a83dc89af 0x4ba3a5c0f30c21 0x1c0a01cc1290072 0x14343c9479d8966))))) (q (q (q (q (w 0x37c073856c8f6b 0xf5e306837f07ae 0x2002284c5090fad 0xc1418f853d047e) (w 0x14ea0c4c2f70312 0x8fc29e4307860e 0x108421283dc8f77 0x1f3e07483ee884b)) (q (w 0x4623e8c1a10901 0x1f2413d480f8186 0x14f412581728f93 0x1d242a687409043) (w 0x139c1a6849e8e93 0x20e6234853c9067 0x14f241ec0cf04f5 0xedc1fb483f88d6))) (q (q (w 0xa7c145484187ea 0x120a421c26901c2 0x91429d48458336 0x9a428142458a6e) (w 0x2126134827a908f 0x120a3a4c7490e89 0x88c1aa484b88d6 0x213620085148447)) (q (w 0xd52214c4610851 0x7640fa42218442 0x213e034812c83eb 0xca428a880d07dd) (w 0xa4a428c5050656 0xf4390485385fe 0x215603c812c8e43 0x15543c648578836)))) (q (q (q (w 0x216e3c388598e76 0x176a42ec0cb0f41 0x73414682df015e 0x9743ad40af8512) (w 0x135e25584d6839b 0x176e06080d10ad9 0x1d6e1e183c70025 0x12b625684b30ee5)) (q (w 0x19da42fc2af0a29 0x203a33bc77b001a 0x9433c480f82ee 0x9ec140826904da) (w 0x12f42ff467987b2 0x3d433181b690c3 0x17242e284db0b62 0x92c1dd84ea8cc7))) (q (q (w 0xbfc398831e90c7 0xa3401b83ee8e63 0x19bc33285bf0f2e 0xe8c139486581ea) (w 0x178c2b785748747 0x219e28887a901e6 0x17ce08c85f30a29 0x1b92086c10d0f7d)) (q (w 0x1c8409646e58a9a 0x1efe21a87e48e43 0xee625083b9065d 0x19e08280670249) (w 0x14521dcc3b90bfd 0x1f9620085ff8542 0x1eca32ec41b0cb9 0x1e40934869831e)))))) (q (q (q (q (q (w 0xece1d9848690d7 0x19fa3dec0fd0f79 0x1b94376467f809a 0xcb42e346e58dd2) (w 0x6ae19681aa8b8f 0x12221c3c32d070d 0xe84111432d865a 0xe8620c87bc8447)) (q (w 0x13b2244c5051099 0x144417140bd817a 0x13b628887ce85c7 0x1f5a374c29f10b9) (w 0x64c39846ed8a0a 0x1ef628888648e63 0x1a22376c4010dd9 0xdfa03bc70500ee))) (q (q (w 0x197a216c42d0866 0x1b942af47cf870e 0x4643d187928abf 0xacc15a82888f47) (w 0x14142868774856b 0xa94074811a909b 0x1e2429f878a90bb 0x9f2436c82d10cb)) (q (w 0x1e2a437c4ff0552 0x1c06c48718ab2 0x18d422e4873801e 0xd041f748758b0e) (w 0x10bc1ed48778a1a 0x8bc1a4487986fe 0x83610681b890f7 0x1844406c80d0911)))) (q (q (q (w 0xb6111802c90fb 0x88e28285070e49 0x88c39685110ec9 0x1c962ac87888447) (w 0x13343fb487f8a9e 0xecc24044a5894a 0x133618288028767 0x1fea3fbc1d91021)) (q (w 0x11541f647fb869e 0x1804139488181c6 0x114c22b85a09107 0x1b9426248858dca) (w 0x72e37281ca898b 0x122b0c6e50ac1 0x1b9427240058dca 0x15b6372856c89cb))) (q (q (w 0x136a2b2c6e50ac9 0x1b942e444db8dca 0x171637285c48b93 0x15aa2b4c6e50ad1) (w 0x1b942d0456b8dca 0x93e372824e8b43 0xf5a101c6e50405 0x1b9405743d78dca)) (q (w 0x19e63728678815f 0x198a2edc6e50bb5 0x3543e346638dca 0x16ec0d346e581a6) (w 0x25604a816a910f 0x5ae0ec84bd0941 0x17242cc82350ce5 0x15da11ac4db0aca))))) (q (q (q (q (w 0x18e03185778ac2 0x19ce0db84db0b65 0x1e8e28880e90f45 0x2012444c56d06fd) (w 0x1ea434748059002 0xb7417f83050d2e 0x17fe28385fe9117 0x1d7a158c2b10db5)) (q (w 0x1e4a446c413081e 0x224053488f8806 0xe1a448c06b0c8e 0x224e1a083430bb6) (w 0x18322c5c4e50b15 0x20f244ac44b0892 0x153439e48978596 0xcc444448998ab6))) (q (q (w 0x20260e088089137 0x144414f80e90515 0x15343bd489d84d2 0xcba3bdc7830efe) (w 0x6ac306403d807a 0x4b4059812e8eff 0x1e0e0e487dc8167 0x46a44fc17d023d)) (q (w 0x7240f748a18196 0x15b444148a38546 0xa3428084ec9107 0x229e04586da914b) (w 0x182022c04509b9 0x16c42e240618aee 0x15de186880289bb 0x2272081c10307e9)))) (q (q (q (w 0x71c2b245b185ba 0x39c2b648038b8a 0xc445248a981be 0x1072018c0e90066) (w 0x229624184810796 0x215209dc2b90275 0x39c08d42b98832 0x38c2f9405180a2)) (q (w 0xf6a0bfc50502fe 0x108412a48558abe 0x9562fe837f03a2 0x132410085830cbd) (w 0x17f40e888788403 0x21e6211865e8b07 0x22ae2c4862f087d 0x22a42128633087d))) (q (q (w 0x19943cb83ef07d2 0xf741ef838d064e 0x22b63338617079e 0x802457c37b087d) (w 0x1d6c3cf4201898e 0x120c29e81430796 0x64423587c102de 0x8940ea48b18ef6)) (q (w 0x1612459c1ed03e2 0x10fc456862b074e 0xf741ef838d084a 0x22b63338617079e) (w 0x112c2f988a90859 0x10041ee850508ee 0x12243338617079e 0x6e40fe81a8916b)))))))) (q (q (q (q (q (q (q (w 0x16cc21188b30cbe 0x17c19e83d70b6e 0x157c27284db070e 0x39c06f80e91152) (w 0xe343cb83e90652 0x37c07480050402 0x1e5c1f4832901ce 0x7bc0fd81d48353)) (q (w 0x6e6459820d0372 0x37c0d483410abd 0x1e5c1f4832901ce 0xe941bf41a9871a) (w 0x142af82010cea 0x37c07483271152 0x14fc22e420187ce 0x162623b85890c6e))) (q (q (w 0x1de2290c5210cbd 0x11fc3b446378a8a 0x22de17f831e88ff 0x8360f6820d03dd) (w 0x22e601083610abd 0xe9c01083610fc1 0x47a45dc3ef0236 0x165c45a84770042)) (q (w 0xf3c1ef83dd0cde 0x100424486670c2e 0x223c21288ba916b 0xf3c1ee83df071a) (w 0x22fe11781ee917b 0x202c43e88250995 0x230e29582809183 0x1c34462c5510e35)))) (q (q (q (w 0x44415888c0918f 0x7bc11680a09183 0x197c13585c904a2 0x2140c2837d0846) (w 0x1e041eb422d887e 0x22cc0d9822d0862 0xd041ae833d0b8e 0x6a445c855f023e)) (q (w 0x19bc2c085670b2e 0x136c18880e301d2 0x16dc2d488a90c66 0x37c2b0857909ca) (w 0x1e5c28283e90652 0xe3443e80e70cca 0xf3c20083dd07be 0x8b624486670c2e))) (q (q (w 0x1b4c29f87b30f09 0xf5c0ba841d0ed2 0x157c08f835b067a 0xe34116842f1172) (w 0xf941ee83df0856 0x185c33785970222 0x38c07380df0cce 0x10041f4832910fa)) (q (w 0x19943cb83cf0a0a 0x22c438e422d8912 0x14fc266871c87af 0x32c36387110e36) (w 0x8b643e80e3045a 0x15a42fb837d087d 0x83c16a85e90bda 0x1f6c140826b029e))))) (q (q (q (q (w 0x20d21bec3110e36 0x1c3c35882fd1162 0x36c38586c70e22 0x20bc461842b10fa) (w 0x7b40f8822506fa 0xf7c1c68333004a 0x32402b82f307ba 0x3a407188c1045a)) (q (w 0x165c20083cf10fa 0x185c33785730ace 0x44415884890cce 0x1c5410088ba845b) (w 0x80619380510f2e 0x1324263826d0cbd 0xfbc08d88bd1172 0x5d423f837e86fb))) (q (q (w 0x107408f83bd074a 0x157c1ad805f0cea 0xf9406f83e71152 0xc9c02884470222) (w 0x1443cb820106fa 0xe34193842b084a 0x8061e783dd07be 0x8021bec45707ad)) (q (w 0x19bc2cb84010a0a 0x181c33286670c2e 0x44415884890cda 0x32c4184201845a) (w 0x1c32100c20107af 0xdf42c443198632 0x1c6c17e882f0d62 0x1c2c363870f0632)))) (q (q (q (w 0x109400187150e22 0x8b4179816310ba 0xccc1ee838d0856 0x7c42cb811b01b6) (w 0xf3c06483df004a 0x159c20086670c2e 0x44415884890cde 0x221218cc20100ae)) (q (w 0x22ca1bec4cb0e6e 0x15ac1d685b7092a 0x7b40f882250b42 0x1ca416d86d288ff) (w 0xc54107837d08fe 0x1f6c14084ff04d6 0x7c40e082250632 0x9406d83e703da))) (q (q (w 0x217408d8163071a 0xbcc1ee83df084a 0xc00080c900ae 0xf3c282822d0402) (w 0x15cc2b385970802 0x193c33386170cde 0x44415884890cca 0x19bc2b381a88007)) (q (w 0xf7c43e86650a0a 0x185c1e7840107ba 0xbca02bc4890cce 0x165c1ee805708f2) (w 0x100433386170cde 0x157a02bc489079e 0x10b41ed847b0712 0x16cc0dc8341068a)))))) (q (q (q (q (q (w 0x22a427284db0b6e 0x15c0648113022a 0x185c33785670e2a 0x3a433686410cce) (w 0xca443e80e701be 0xf3c282840107d2 0x15e24486650f2e 0x22a42af833d06fd)) (q (w 0x44e19480e701be 0x45645c8479023d 0x32c1ee83df0866 0x37c073832900ae) (w 0xf3c282887d07d2 0x185c33785970802 0x122433287970cce 0x58e2a7871a80af))) (q (q (w 0x36c3db41a98006 0x1e1437485f30e52 0xf7445a84770da6 0x11340d487490196) (w 0x14140018057089e 0x19bc2cb8401079e 0xac424486670c2e 0x10bc38340038222)) (q (w 0x15e1c687010226 0x94140852b0e0d 0x141443e83e900ae 0x19943cb866f0ae6) (w 0x1bc406583dd07be 0x199c30b83cf0802 0xc08882b10912 0x604166843e80af)))) (q (q (q (w 0x84012828f0502 0xdfc2c288a90c56 0x1bcc3db870908ae 0x1b1445e80db01d2) (w 0x165c28286f502fe 0x19943cb866f0ae6 0xf7c1c687010dee 0x15c21283cf07ba)) (q (w 0x185c00186f10196 0x44415884890cce 0x10414d41138802 0x53c357813f0b86) (w 0x84012828f0502 0x32c37b88a90036 0x1b1407486f301b6 0x14ec384401b81c6))) (q (q (w 0x5cc00d837f08ae 0x1b140c882fd02de 0x36c07480e30de6 0x111c2128113117a) (w 0x165c28286fd00ae 0x19943cb866f0ae6 0xf7c1c687010dee 0xc37880cb07ba)) (q (w 0x199c30b83cf0802 0x6e08882b10912 0xfa406f80e70229 0xe3400d88b510fa) (w 0x1c0406583dd07be 0x1e5c00186f10dee 0x199c33285970c2e 0x44415884890cde))))) (q (q (q (q (w 0xe20083cf0a0a 0x167c39f88690d95 0x10618288b08037 0x644458841d0901) (w 0xa141064057860a 0x152441240df8cbe 0x16cc21180de81cf 0x940f640df870e)) (q (w 0x22e41a081c90abe 0xccc19e88888227 0x15b426d80de822b 0x22e41e78333022a) (w 0xe3401a80ed0226 0x1c743f8870a81bf 0x5ce25d84a2829f 0x1ac436380410e1d))) (q (q (w 0x1d2c06f87110e3a 0x36c3a4853f029e 0xfa4215866f0ace 0x100424486650f2e) (w 0x1c6c43e83cf0a0a 0xf7c463871b105e 0x1224333861707ba 0x1de2020c3cf0802)) (q (w 0x1c5402040df8ab6 0xd140e285a08083 0x60615b865e82ff 0x5ce3aa81730ee5) (w 0xf7402084350e35 0xf3c24486670c2e 0x6bc10540418802 0xa5c14c82f505f6)))) (q (q (q (w 0x58c38841a98ef6 0x2222020c0410116 0x33606684310876 0x58e26484c70cbd) (w 0x13820dcc41b0eb1 0xdec28d85350a8a 0x836198837e8403 0x1c32116c2510b89)) (q (w 0x83c14042518a92 0x152439b42858366 0x7fc1738200851f 0x157c08981a5022a) (w 0x1ee42b681b30cb2 0x159c2df826901da 0xd4341866f0ae6 0x1414332879707d2))) (q (q (w 0xf741ef838d10fa 0x199c30b83cf0802 0x146c32f41138912 0xf3c19881151126) (w 0x224c32f42018182 0xe2c21f84230537 0x13410083db06d6 0x1f3409481250b3e)) (q (w 0x33c05b83cf0d6a 0x9a42a485db0c66 0x199c30b80db0e92 0xfa401a866d0c0e) (w 0x21f41e784010f2e 0x14142448665051e 0xea4270425184a2 0x147414485350392))))))) (q (q (q (q (q (q (w 0x9be0ff82e704de 0x44e3dc81b50225 0xbbc29a8229117d 0x6cc32f826b0b8a) (w 0x45445983870846 0x159c2af88b90682 0xf7c1c686830cde 0x1594333861707ba)) (q (w 0xd427285b70ada 0x1224332879707d2 0x21f41e785050802 0xfa401a87490b16) (w 0x100424486650f2e 0xa2643e83cf0a0a 0x22ca147c2fd063d 0xbbe1b082b18682))) (q (q (w 0x7c4051c0a300c1 0x84e3a4820f0426 0xb54173851d0a69 0x220c1d483ab0426) (w 0x1d242b285eb0746 0x6cc109827885e7 0xbb417385c5012e 0xddc1c488830f06)) (q (w 0x176c2fe820103a2 0x30406885650afe 0xf3c13481630e92 0x9be2a2826e85db) (w 0xbee13481b30349 0x1cbc36c87af051d 0x4b2147c3110a7e 0x7bc02683610372)))) (q (q (q (w 0xc74149824d0382 0x1cbc36c87af05fa 0xa3a0dcc3110d52 0x9b4075827b0582) (w 0xbf621882d4851f 0x17a4459817f0a7e 0xa142e285690b72 0x7b40f8826b044a)) (q (w 0x6d4010827d0502 0xd433785730ace 0x1414332879707d2 0xf741ef838d10fa) (w 0x199c30b83cf0802 0xa3c14443198912 0x1d2407383110632 0x18dc337857310fa))) (q (q (w 0x146c30642898912 0xf6c1b5865f0716 0x1d6419e82011126 0x4a4092841b009a) (w 0xf3c3b786a90342 0x3440608565016e 0x36c13a853f0e92 0x18dc33686070c2e)) (q (w 0xfa414480e7006a 0x122433386650f2e 0x14141e7840110fa 0x13415887588403) (w 0x68409481250836 0x80429f876f0d52 0x30427285b701ce 0x1d2414480b701a2))))) (q (q (q (q (w 0xd4337856701b6 0xf3c200879707d2 0x1414244866510fa 0x19bc2b9811281cf) (w 0x94435441138912 0x20dc31b80e70226 0x12a100c0030e92 0x4fc04385cb0132)) (q (w 0x1a2c215815702b6 0xbcc1b0805d07b6 0x7ac02681c10392 0x60c16a820f03e2) (w 0x1b0c10081a10622 0x14fc3b786a90db2 0x9bc17d82790582 0x180432c85ab0bd6))) (q (q (w 0x33c06885db0aca 0x9a40768113016e 0x20dc31b80e70e96 0x1a0c1f4833b006a) (w 0x15cc2c086170f2e 0x199406d85bf0ace 0x122443e866f0cce 0x1d2420083cf0a0a)) (q (w 0xab4388404b8006 0x22ca025c04b0116 0x7b42e2817f0b72 0x12e2a3804a810f) (w 0x94c0f7822f09e5 0x264405855c8133 0x197c267826b0b92 0xd742e38423085e)))) (q (q (q (w 0x22e42af8341022a 0x19941e785050366 0x19ac32d866f0ace 0x136c1c682ad0912) (w 0x39e2b686870caa 0x16dc07382ef0abd 0x19bc2b3874909ca 0x185c1ee83df071a)) (q (w 0x1e5c1f480350cce 0x141420084890cca 0x39e156887d079e 0x1dbc0dc880b0e79) (w 0x3ac13d82c10a56 0x44e06d82ad04da 0x15a404385e905f9 0x14ac1428225062e))) (q (q (w 0xa040f681f104d6 0x39c0da802104fa 0x44c01a838d0e92 0x1414332879707d2) (w 0x199c30b83dd07be 0x159c2b983cf0802 0xab443e84890cde 0x1fc406f8736810f)) (q (w 0x36c04387290f0a 0x742043c2ad10fa 0x18bc2c285d1067a 0x39e1c6843f0c56) (w 0x44e19e83410efd 0x1f842fc83450659 0x149c32f811303a2 0x148209fc38d01ce)))))) (q (q (q (q (q (w 0x5fe19e81130b82 0x12c00180870081 0xd240f484f28083 0xe4c1c581ff06d6) (w 0x108c2ae843f0b9e 0xd04449865f0a46 0x18cc06783cf067a 0x9d41ec86870cb2)) (q (w 0x197c1a285c6810f 0xf3c21c85230b06 0x8060d084868373 0x1d640d0841b0251) (w 0x8be3b786a91132 0x9be0dc82518aba 0x10042828275010e 0x199c30b8665016e))) (q (q (w 0x19ac32d866d0c0e 0x30426d82ad0912 0x1d242ed868701a2 0x96412985c4850b) (w 0x9661c984ce84a7 0x75443d81fb09e6 0x7562ae825303d6 0xa2621c842f0c19)) (q (w 0x754135818104f1 0x224c45983630512 0x15941e7833d0682 0x176c34386590caa) (w 0x30406884e50b6e 0x7ac0e0817283ab 0x95c11641738ace 0x22cc0308173045b)))) (q (q (q (w 0x10e42a68583068a 0x10041e7826b04a2 0x159419d86670c2e 0x13942db85db0d0e) (w 0xa140ea80c101a2 0x159c2b9866b0cb6 0xab424486650cde 0x9bc05b85050e92)) (q (w 0x1004282828503aa 0x15cc2b38665016e 0x196c33386170cde 0x136c15684890cd6) (w 0x176c34380d10182 0x1cc439b41738e92 0x1a8c39487850d7a 0x5cc0eac77b0dc6))) (q (q (w 0xd406d80cf1016 0x133c04c85c482e7 0x197c28b851f0aba 0xd7444983310c1a) (w 0x6cc1e7833d06c2 0x494352409984ea 0x8d40f78175009a 0x72c24b82330452)) (q (w 0x14b428c84f90b8a 0x16942b380db0aba 0x162c327867b0cde 0xe3c1bc81d50aca) (w 0xf6c2af83771106 0x21f401a86670c2e 0x19943cb83e90e92 0xf3c28284010912))))) (q (q (q (q (w 0x171426c84f28453 0x1534117423584a6 0x9dc04c8229045f 0x159c06d80b70366) (w 0x1594335865b0cde 0x1a1c32a80d10182 0xf6c3a480350bb6 0x19943cb83e902e6)) (q (w 0x199c30b887d0a0a 0x10041e782ad0912 0x946067880b03aa 0x75411482c70395) (w 0xf6c2af83771106 0x21f401a86670c2e 0x19943cb83e90e92 0x141420082ad0912))) (q (q (w 0x85a137c55d079e 0xe3c0f5826f05a2 0x16dc177855f0722 0xd4337856709ca) (w 0x1414332879707d2 0x185c1ed874910fa 0xf3c15684890cce 0x18210bc55d0802)) (q (w 0x9bc16381ed045a 0xbbc0ea85650452 0xf6c3a484e50b6e 0x21f401a86670c2e) (w 0x1004332879707d2 0x19bc2b383cf0a0a 0x85c2ae82ad0912 0xbc40c3809483ab)))) (q (q (q (w 0x7f40fd8257027a 0x162c2d2821703aa 0x16ac2cc857f0be2 0x157c1bc83770aca) (w 0x159c27285b705de 0x1e5c1f480350cde 0xf6c43e85050cca 0xab424486670c2e)) (q (w 0x8bc3a48401079e 0x36c05b825105de 0x176c343866f0ace 0x34401a84e50b6e) (w 0x5cc1ed87490182 0x1414332879707d2 0x1224333861710fa 0x202c20083cf055a))) (q (q (w 0x1840f64035819e 0x15942e2822d044a 0xc01a40618e92 0x1c5c01ac0410096) (w 0x36c0a740418ab6 0xd4025870d10fa 0x22c38840418082 0x22ba01ac0350082)) (q (w 0x28c0f7404186ee 0x72c03081ea812b 0x1d2404a40618e92 0x4542e38878812b) (w 0x10041ee83df071a 0x14141e7826902c6 0x7941b540a38682 0xb7c1c5813d8fba))))))))) (q (q (q (q (q (q (q (q (w 0x197c21185cf087e 0x18cc13483cf1126 0x70c2e2414f87b2 0xb24161817383d6) (w 0x61e1348279062e 0xb840e18231046d 0x45428f8663049e 0x224c1ed865f0662)) (q (w 0xd0426f80a3029e 0x185c2df8401067a 0x58c33686070cce 0x136c28283cf0cca) (w 0x15cc44b856d0cb2 0x9a415184890cde 0xe342af414f8366 0x2ba0e5c3dd07be))) (q (q (w 0x10442a40af8392 0x7f644181d586ee 0x6cc0a781cb015e 0x15442ad8897030e) (w 0x15cc2b385bf0802 0x58c33386170cde 0xa8c244866504d2 0x18cc2b28505079e)) (q (w 0xadc2e7414f8ada 0xa6c10bc423030f 0x1004144808704f2 0x181c33785730e92) (w 0x58c335865b0cda 0xa8c244866504d2 0x21e19e8505079e 0x70c10782b70b89)))) (q (q (q (w 0x7b40f882790cbe 0xf6c1b080990b8e 0x10041a080a3010e 0x185c33785730ace) (w 0x58c335865b0cce 0xa8c244866504d2 0x136c2b28505079e 0x53c2b686870caa)) (q (w 0x6c34c40878e92 0x11ac367401b8e6a 0x1dbc0d081270906 0x68409340998d52) (w 0x49e35587710cd2 0x8d404cc3bd0131 0x124404c84f283db 0x49c0f682bb0cbe))) (q (q (w 0x9a40b188a3009a 0x141415187830366 0x1a3417b868e8133 0x1dba093c77b0d22) (w 0x934093c127102e 0xb7400d82590132 0x157402088830f06 0x159c2df842b0372)) (q (w 0x9a40b1866b0cb6 0x136c2b285050cca 0x15b434386550c66 0x72c06780b7029e) (w 0x19bc3338617010e 0xc3a482a30912 0x6e0d983cf0802 0x25412681270e79))))) (q (q (q (q (w 0x157411a81ff012e 0x15b4343850502c6 0x15942d581830afe 0x198a04cc2dd0e92) (w 0x13e428c84970466 0x7243c180990a5a 0xe241c783911106 0x6c1ed855f06ee)) (q (w 0x3cc06d81b304ee 0x19ec2c085670b7e 0x58c335865b0c9e 0x53c282866504d2) (w 0x185c04381cb019e 0xa8c244866f0cce 0xc3a480ed01ea 0x7aa00dc3cf0802))) (q (q (w 0x7f204cc2b504a6 0x15942ae80990392 0x2662b686870c66 0xb4432f80610b8d) (w 0x58c04c8525058e 0x9e43a484db04d2 0x21c0e580cf0036 0xc3a48401029e)) (q (w 0x159c2df80f501da 0x199c30b866f0ae6 0xa8c244866504d2 0x1ee200dc505079e) (w 0x5ca030c0d1036a 0x9e416482c3049e 0x7943ee408784d2 0xe2c15d813c8133)))) (q (q (q (w 0xf64211843f0b9e 0x7ba093c0cf0c66 0x198c0e187dd044e 0xd84198837f0a3e) (w 0xf3c0d9812707b6 0x7c2093c33d04d2 0xb541ed820f06c2 0x49c13c82b7042e)) (q (w 0x49e0678269079e 0xa2428b820d07b5 0x58c449865f024e 0xcf42f583cf04d2) (w 0x15b431981d4824f 0x15cc030801a827b 0x6e15184890cde 0x23120a7c4f30f11))) (q (q (w 0x1e5c1f4804b0036 0xa8c43e84890cca 0x14141e78401006a 0x1c4426686c682e7) (w 0x3cc0b9870d0e3a 0x19943cb83e90036 0xf3c28284010912 0xd4151887d0096)) (q (w 0x5fc0c0827a8037 0xf3c089811504da 0x153c392801a806b 0xd0c01a401b8036) (w 0xcc41a18114806b 0xfbc07885da8097 0xf3c198804b06fe 0x116422a81138182)))))) (q (q (q (q (q (w 0x1cac39886be822b 0x1a943c586e70e72 0x3c41f741738ef6 0x1f842b6803502ff) (w 0xa0413d81b504da 0x6061bf8797079e 0x1cbc3b782ff1025 0xb043c8873d0d52)) (q (w 0xe343a484590302 0x1dbc26686d88303 0x10940c087910e7a 0x1e041e783dd07be) (w 0x6d60d782948303 0x1cbc36182ff0e62 0x1dec3c8873d0d52 0x15640c080cf0373))) (q (q (w 0x6c00184010a0a 0x185c33785730cca 0x1e2415684890cce 0x6063c485450f86) (w 0x15820eac26d0ad9 0x39c31583ef01da 0x158a073c38d087e 0x126c2e341ed81da)) (q (w 0xdfc0e1865f075a 0xbec33185cd0146 0x1426d81cb0ada 0x19b4162814d03da) (w 0x58c030864f0b7e 0x10943de85050cca 0xf7c1c6826904f6 0x185c1e7840107ba)))) (q (q (q (w 0x15cc3dc81b30cce 0x28e15684890cde 0x159401a80ed07dd 0x112c22688950fc2) (w 0x10941c680a301ce 0x199c30b83dd07be 0x19bc2b980610f2e 0x1ef4282866502c6)) (q (w 0xf3c200848904d2 0x2641b44035855a 0xe9c1d2813d05be 0x109c31d845d0b9e) (w 0x2bc1c3865f0a92 0x16fc17180870366 0x181c33386170ace 0x141433281630cda))) (q (q (w 0x159426d85db019e 0x9a43de80350182 0x1843a483cf0802 0xab4244866f0ae6) (w 0x2660e48882810f 0x4541f780a3851a 0x9a41e780f308b2 0x8cc19a40af8182)) (q (w 0x171c0e487830936 0x109c12a865f1126 0x58c327837b06f2 0x39e32c83cf04d2) (w 0xe1c32f82bb0b9d 0x9a432787dd0936 0x9e40c3865e83e3 0x7c40e481e5070e))))) (q (q (q (q (w 0xe941d6813d06d2 0x18ec134845d074e 0x135429e8790827b 0x7243c1849b05ba) (w 0x95432f88930b8e 0x4f41bd8379084e 0x176c067864f088e 0x58c05780c109b6)) (q (w 0x61e3cb83cf04d2 0x694173851d0579 0x69613481b304ee 0x7243c185330935) (w 0x7ec04b821283e3 0xe1c32f82b705aa 0x69413c809783e2 0x4e41bf83310712))) (q (q (w 0x61c176845308ae 0x193c3cb80af0306 0x33c1e7826902c6 0x15842f485a70bb6) (w 0x13942be80050b36 0x2620c3c7490182 0x3cc1f7828d024e 0x9a43cb83cf027a)) (q (w 0x3042b285db019e 0x72429887ce8133 0x25a093c28d0516 0x9e409383e706ce) (w 0x116c0c18139034a 0x10fc020838b0132 0x21c0c383db0842 0x185c2c085670b7e)))) (q (q (q (w 0x19b4303864f0cce 0x33c282866502c6 0x17a42d385db0c66 0x15f4002859b0ac2) (w 0x6c01a80c109ca 0x1ef4337857300c2 0xf3c200848904d2 0xc3a48181055a)) (q (w 0x25e1f380a2810f 0x9e43ee81e3029d 0x7fc15b82bb0692 0x9a41c3865f0b9e) (w 0x156419a40998cb2 0x7243c1849b0466 0xe241c780970132 0x225421683db0662))) (q (q (w 0x21c225844d0892 0x3042ed85650cb2 0x16fc00d8749006a 0x196c32786670c2e) (w 0x19bc2b980610cd6 0x1ef4282866502c6 0xf3c200848904d2 0x126a01ac181055a)) (q (w 0x3ac0e2845d098a 0x16842b681ab0c6a 0x21e1bf860d0b0e 0x74424d81e506d1) (w 0x199432785fd070e 0x14ea04bc66d0c0e 0x15340b9409985fe 0x20ec29f85510147))))))) (q (q (q (q (q (q (w 0x122433386170802 0xc01a83cf055a 0x116407b83ee81d7 0x141bf858d074e) (w 0x3443a483cf0bb6 0x15b404b40058182 0x21c07683a5075a 0x149c09f865f07de)) (q (w 0x10d421c81b3058e 0xf7c3dc842504f6 0x20ec327879707ba 0x15cc03086670c2e) (w 0x141433281630cde 0x100424482690f7a 0x126a043c2ad079e 0x89c04a40978392))) (q (q (w 0x21433181c30fba 0x15842bc82690366 0x149c13c40858e92 0xe1c32f8519010a) (w 0xd9c2a88183012e 0xe941d783ad08b2 0xf6421c8289074e 0x16042b385bf086a)) (q (w 0x20ec33686070c9e 0x19940b186670c2e 0x169c2b285db0a0a 0x1ef404380c10ac2) (w 0x1d241e7840104d2 0x1224337857300c2 0x15340734085855a 0x30426d86170b7e)))) (q (q (q (w 0x14fc337857300c2 0x10043de80870bb6 0x14141e7866504d2 0x25615684890cce) (w 0x39e31d854f08b9 0xb742a6853b0f15 0x7a40f28663046e 0x1d2428282790366)) (q (w 0x15cc2df82ad088e 0x3de1d683af04d2 0x70c3ee822703d5 0x3dc13b82d10b92) (w 0x25c1c3865f0a32 0xe941d681d106d2 0x2540738377074e 0x14fc04283db015e))) (q (q (w 0x3042ed84db0bfa 0x6c0018749010e 0x193c3cb85670b7e 0x185c01a866d0c0e) (w 0x19bc2b980610cce 0x1ef4282866502c6 0xf3c200848904d2 0x1de200dc0eb055a)) (q (w 0x5fc22e40358ab2 0x161c3f086350686 0x2fc06640618002 0x21e0768270810b) (w 0x82a04ac77b0f29 0x1dec40040978ef6 0x2fe3bd8806815f 0x1822066c77b0611))))) (q (q (q (q (w 0x1dec00640e78ef6 0x3ae3bd8638801b 0x191a07bc77b0fdd 0x1dec00941278ef6) (w 0x5e3bd80168027 0x62209cc77b060d 0x1dec398413d8ef6 0x5ce3bd81cc829f)) (q (w 0x20120bfc77b0eb5 0x1dec44841818ef6 0x61e2a6871a8307 0x6c38b81e10036) (w 0x644347401b83c2 0x1ae20c4c7b10d3e 0x1daa0d2c1930342 0x153435241ab8a9a))) (q (q (w 0x6640880188367 0x1a4a042c08507bd 0x2c2001c01b0006 0xa843de41338266) (w 0x4f435f41c584d2 0x1c5c36a86e7019e 0xe9c1d28366839b 0x78e0e285da83a3)) (q (w 0x1c5c3f280990e55 0x6cc35441e98a0a 0xc94130809483d7 0xf5c0f541f1863e) (w 0x7ac42f883083f7 0x7ec1ee86170cce 0x7f62008505079e 0x14ea0ffc01b0cf9)))) (q (q (q (w 0x4541ed420b812a 0x19943aa86170f2e 0x7340f4865d0cce 0x1afc0c9887f0ed6) (w 0x14141e78717019e 0x2dc3a484470802 0x1f2c06781a4822b 0x7f408a81fe834b)) (q (w 0x1b0a0e6c559022b 0x111c2a686d9027a 0x1e5c08983da841b 0x1d6433386650c2e) (w 0x1dbc0dc865d0bfe 0x83422c84550a9a 0x1d242008505079e 0x6940c380cf0222))) (q (q (w 0x7fc05b8115039a 0x15342e5411383fa 0x540058011030f 0x44e08a8113034b) (w 0x44c08ac82d0f15 0x1c6c2a681e88227 0x440d78018839b 0x7a200cc0150016)) (q (w 0xf7430b8667088e 0x1cba0d7c3cf0802 0x1f940d7854d0132 0x199c2238505039a) (w 0xf3c20083dd0c2e 0x44e414811310da 0xc72080c1010f6d 0x5cc19141af82e6)))))) (q (q (q (q (q (w 0xbd40b941cd812a 0x78a0f4c325063e 0x44a0f1c401079e 0x106c43541139016) (w 0x7fe24981a683fb 0x1caa106c34307dd 0xc3c41042138ab6 0x1a940658716842f)) (q (w 0x1a340678694844b 0x156c38140c5818a 0x11d408942278036 0x13b4152880c8453) (w 0x15b2117c401079e 0x47406e80c90062 0x3cc20085050f42 0x32445e4031854a))) (q (q (w 0x21c14380370aca 0x185c3cb803102ca 0x199c33285bf0b2e 0x8bc15284890cde) (w 0xc607984010a0a 0x21d206ec55b0da9 0x10e4144837f0062 0xe9c0898421086a)) (q (w 0xb640e64031845e 0x218a0e6c1f105ae 0x10d40d5422f83b2 0x1842b242318226) (w 0x9ec140826d004a 0x4ec0f6406187be 0xf7c0128565010e 0x71413481e304fa)))) (q (q (q (w 0x100428283cf0542 0x19bc2b985bf0cda 0x21e2ce86670c2e 0x100428280e91179) (w 0x8ce071880e8277 0x8a611882290edd 0xe3431d85db07bd 0x8c6210887508ba)) (q (w 0x10431980870c59 0x10040e284210462 0x21e3338617079e 0x1b2435980570e3d) (w 0x1a640c581cc80af 0x1b2a11ac6910d1e 0x7320c5c18b0336 0x209c0dac2ff036a))) (q (q (w 0xc114818b049f 0x62c3db86ac8317 0x1e5c1f780db00ae 0x14141e783e50cca) (w 0xe9c21584470802 0x44c210843910ea 0x1a3202bc22908e6 0x141402b885f046a)) (q (w 0xc11488310802 0x62e2d781b680af 0x15e3a4855100ad 0x9ac050820f05a9) (w 0xa042f785ad030a 0x8c319811f04fa 0xebc0208021004a 0x185c11883df074a))))) (q (q (q (q (w 0x42cb85730b02 0xabc456866f0cce 0x14141e780cb10be 0x11cc41881130802) (w 0x74c11b40418452 0xc4c16485b50ad2 0x18ac1358495062a 0xa041d383af075a)) (q (w 0x10fc08f827d10de 0x8401280011156 0xf7c02088ad071a 0x15cc30b864f0e92) (w 0x19bc33386650b2e 0x1aa4065885f055e 0x100428283cf00ae 0x20c408984210036))) (q (q (w 0x732000c22908e6 0x1a3434c80418336 0x1e5c45e40578d22 0x199442885970c2e) (w 0xabc071866f0cce 0x100428280cb10be 0x218435040a19062 0x3c41f7833b068e)) (q (w 0x100428283cf000a 0x1e5c34b80030842 0x10e415484890cca 0x10e414482cd00c2) (w 0x10842008505079e 0x1d2422c84730226 0x199c30b866f0ae6 0xaa424486650f2e)))) (q (q (q (w 0xc00080a100ae 0x28435488310452 0x8bc29e40018002 0x1cf418682db0f82) (w 0x36c405872f0db2 0x1d2443a83a707de 0x1aa442f86650f2e 0x111c2008505079e)) (q (w 0xc11484730842 0x421d843d1062 0x5dc2f940618226 0x1aa428282af01c6) (w 0x4067843d00c2 0x641881130802 0x1bcc35981cd0e3d 0x53c37a40618dc2))) (q (q (w 0x182050c6dd0d5e 0x61623986b30f9a 0x74e0d081950d69 0x6c0c2824f0141) (w 0x26435a40a183a6 0x6c0c284470142 0x4440dc82290002 0xcc11840a18002)) (q (w 0x185c0e8836b06ce 0xce33686070cce 0x752078c0f10419 0x141ef827b0666) (w 0x100428283cf01e2 0x163a4845906fe 0x1cf2050c80b0141 0x68408980a1087a)))))))) (q (q (q (q (q (q (w 0x3720c2c0010452 0x143f040dd831e 0xa0401280dd08b2 0x19942b986170f2e) (w 0x182c244866f0cce 0xf3c0c282a90596 0x8a421084010a0a 0x33c00081110e92)) (q (w 0x44c050843b1062 0x61604c873c81bb 0x28421e84470e5e 0x1f4c368418f8226) (w 0xeb41f7849501b6 0x1d520e8c875074e 0x142ad84810836 0x89c109810103a2))) (q (q (w 0x1e5c327889709fe 0x199c33285730c2e 0xaa416584890cde 0x28421d80dd031e) (w 0xf3c00081110e92 0x10ac22384010a0a 0x11cc41881130842 0x14ac13d40018452)) (q (w 0x19bc2b9803307b2 0x21dc1758886800b 0x3cc3d4860f051a 0x106c1de86fb000a) (w 0x6c28284810906 0x71415084730856 0x19bc2df8269079e 0x10042ff86650f2e)))) (q (q (q (w 0xc40d981d30872 0x44c41880010e92 0x157a002c229088e 0x2dc3dc83df004a) (w 0x15cc3a4835b03fa 0x17fc33386170cde 0x994008879e8143 0xc140c681cd0a7a)) (q (w 0x37639986cd0f82 0x1ee42b082d10315 0xcc1ec83330cf2 0x17fc33785730542) (w 0x10843a48875074a 0x37435b40338872 0x36c07680a10066 0x141443a83a707de))) (q (q (w 0x71423984210036 0x17fc3328797079e 0x6cc0e984390802 0x20c400087490062) (w 0x1411484470226 0x14ac0f1827a800b 0xa84210845906fe 0x19bc2b9874904d2)) (q (w 0xc621c84010bfe 0x44c01885510009 0x197a002c8310002 0x13942e785b703fe) (w 0xf7c06880c103c6 0xfbc17582e5071a 0x3cc3d488ab051a 0x1414002808708b2))))) (q (q (q (q (w 0x11cc08984210036 0xf3c0e282a10452 0x19bc2df874904d2 0x19943cb86670c2e) (w 0x20c420080010bfe 0xb3c0f68672800b 0x9ec1ef8025029a 0x185c00280cf0f72)) (q (w 0x19bc333866d0ae6 0xa840e282690e92 0xf3c41880010bfe 0x6089801b0802) (w 0x16000854d0f15 0x1e42018c141035d 0x13aa000c001000a 0x192c14b40058fee))) (q (q (w 0xa9443e40338996 0x940e5408781d2 0x1c7c0cd80608143 0x1a7a030c14b0e4e) (w 0x12c042411380ae 0x10c420083cf067a 0x4ce1368132810b 0x4fa0a6c1ab0edd)) (q (w 0xf7c1f48025085e 0x1ee413d883b07ba 0xf7c050827c827f 0x53643f814c8317) (w 0x15c30b883b0d51 0x21f43c982af0c46 0xc2008505079e 0x1a643f8869680af)))) (q (q (q (w 0x184359418f855e 0x38c06d803280c3 0x20ec08980610067 0x199c30b887f0036) (w 0x15c06d818f0912 0x53400183cf0002 0x1aa2030c4011062 0x15c030872f0066)) (q (w 0xce418814d0002 0xf72018c0af0061 0x1a34062818b010a 0x11ac0b782170062) (w 0x1a3c0c4888b07d2 0x16fc2b986170f2e 0x199406d80f301da 0x1a6443e866f0cce))) (q (q (w 0x17fc0e287490d22 0xcc04382a104d2 0x42008505079e 0xc0a6883110fe) (w 0x44405140039016 0xc41880cf0063 0x56c22180128067 0x25c093821b0136)) (q (w 0x2bc0a081430642 0x85c0b7853d0776 0x1abc23583050f82 0x15e36e86f50d8a) (w 0x1adc366846b01b9 0x145c281406183a6 0xa241ed804b1126 0x15c0fe8061067a)))))) (q (q (q (q (q (w 0x36c079879707d2 0x21f433386650aca 0xa8413485ff038a 0x100428283cf0066) (w 0x2dc3a480010036 0x33c0e980d10182 0xce0a680031062 0x185c33387e50145)) (q (w 0x33c08885050066 0x6e2019c0031062 0x1bbc0e640618222 0x15c36181d30e7a) (w 0xa8443e80db01e6 0x33c0e9803300c2 0x20c4000801b016e 0xc8a019c003029a))) (q (q (w 0x1ce202bc2ff04c2 0x15c07340858342 0x21439c87d50e56 0x153437680db0db6) (w 0x400d8031087a 0xc60198003029a 0x15cc30b8797027d 0x17fc33786670cca)) (q (w 0xf3c01882a104d2 0x21fc00084010a0a 0xc601987491062 0x14e2042c1a10e79) (w 0x824002c469000a 0x640f882ff030a 0x6c383873d0e5e 0x66030814b010a)))) (q (q (q (w 0xf7c01282110ce5 0x15cc30b87b904f6 0x21f4337866701da 0xa8413485ff038a) (w 0xf3c01980310032 0x20c4000801b0802 0x202c0018749029a 0xe05082808003)) (q (w 0x69a000c0010229 0xa9409d40198456 0xce29f80008063 0x15b2030c3331135) (w 0x5aa042c0bb0192 0x1e22043c86109a6 0x600080330a8a 0x2019c211036d))) (q (q (w 0x1c54000409b81be 0x2fc12e80ae8143 0xb4c30c40a383d2 0x1af43c0883b087a) (w 0x1b8c26187690082 0x1cdc31b87850992 0x1c0405083cf0136 0xd400084010036)) (q (w 0xb424540018002 0xb60cd80a28037 0xd607c80ff0f8d 0x17ea04dc4410bf5) (w 0x22f2050c3c50792 0x185c2ca80a38ade 0x5a05bc5df0bc6 0x1e1a05dc4410886))))) (q (q (q (q (w 0x3263c780c18a96 0x17ea04dc4430135 0x1e1a068c46108d2 0x438c40dd8aa6) (w 0x3b6029811a81bf 0xdcc1ba83b106b1 0x6fc19c848a81f3 0x1e9413d40ff8982)) (q (w 0x45611582028227 0x26209dc00110b5 0x1e3c002c2ff000a 0xb40f482090a82) (w 0x4fe3c3878d0dd6 0x63423582610199 0x50618d853a819b 0x134039881f0d11))) (q (q (w 0xb7414881c103e6 0x115402581410646 0x1eb409987d7088e 0x6c406686d701e6) (w 0x15cc3cb860504fe 0x187c30a861b0b7e 0xb04067883b087a 0x7340f886c10412)) (q (w 0x88c13485410f1e 0xf940d0813f0e5a 0x1a9c3758745079e 0x37c3c6813b0f0e) (w 0x154c3b641418002 0x1e343c3814102df 0x33408741418002 0x7340f8820910e6)))) (q (q (q (w 0x197409f80b3103a 0x1db418081a110ae 0x1e43c686eb07ca 0x5042a986a70eae) (w 0x4ec000878d0f0e 0x5060008814819b 0x50209fc13f0e59 0x1e1c09d878d099a)) (q (w 0x1bac02041418002 0x1f7c14f813e830b 0x614360843d02ee 0x205407180cb079e) (w 0x7d209fc78d0f0e 0x213413f84bf0362 0xdfc22c87d70f4a 0x15b43968081026e))) (q (q (w 0xa7c0aa81510eae 0x13402d804f00aa 0x15cc2d181330f2e 0x187c30a87eb0fbe) (w 0x1a2441d843d05a6 0x5d40cd81a30d82 0x50436b80e3027e 0x43c68745079e)) (w 0x37c06680cb0276 0x43c6878702de 0x9f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,254446339914430698248220875059955016675073271345070086),(2,9408852893623184113833),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,10847144917140509089798),(13,8560172045898083270789),(19,972865490711134341),(22,8301904128514037399709),(24,465562775817038979494213991597231269158932),(25,1315084628981489668),(26,716156463525953656),(28,972865490711117959),(30,963883583378350217),(32,9408852893622244491421),(34,972869339471618183),(36,13356163207),(37,2150158273491421285300415744196626),(39,6235476935654840655957),(40,693273021577830168731614085127),(43,9408708772936878989472),(48,2150158272886700121074969509773318),(49,178283314408939000453610389508),(51,6752269527285920596103),(59,905298849701363728),(66,15089819494548301324294),(67,1144041311227461801),(69,15099961385),(74,1148524020670759074),(75,102266259734690),(76,140202632290487),(77,1013431426018943096),(80,1013429776952729720),(81,39190304158754443914812588968680692409569705639956),(87,869298643609600157),(88,130869245464505973024653331),(89,972865490711109768),(91,423330872712738597788827455045128255881236),(93,1013431426018943123),(94,124824616379946375282081811),(95,7121267467951591915677),(96,8523808865),(98,85772108210197),(100,17046634593),(104,1148541615004549240),(110,8389591137),(115,1148518521837469846),(117,7121289989798019465361),(118,693273021061321325871452291079),(120,846786653429897554816993058823),(123,9408708775684919787665),(124,574473699433001609407595872390),(127,129755862343813),(128,140200014766233),(129,999917878961758361),(134,118209782292615),(137,56830744034722405244815056696246452244),(138,311992928795602618697113722910),(147,869296994543485073),(156,1148539963052490914),(157,105560096301141),(158,9408839382822892593309),(162,999920078253432979),(164,4462669911486872350414054800638092),(166,1835129),(167,9408708772936140693657),(177,1860051524471373874),(181,130857387352233),(183,123153691902065),(185,869296994543542434),(191,1013429776953188487),(192,8301904124666082246813),(193,3914965619491405717356738423931013),(195,657599221734514801),(210,10939736177),(212,106115154411670),(214,127554691555464),(218,9408708772936610480285),(219,1315075283132653572),(230,9408708765239559323805),(238,8560329690579020873862),(239,1035923583082487942),(245,10201538584),(248,9408708775685389566112),(253,83571004579861),(256,8302025743848535761049),(260,12685009052),(261,1148539963723579554),(271,1067480668727222408),(272,15906472125),(273,14362787959),(274,83570400600085),(278,14610298719827592028177),(281,693273021577830175329086578713),(288,8486475169635688054937),(289,113260906135695),(290,140203169398990),(313,12027736546106405347334),(323,11437260579666835849238),(339,846786653983331405525146026057),(348,7933005268139679883414),(350,124826092160020613624643610),(407,963883583378350214),(426,15906472108),(427,1035941177416278150),(447,15053020595190753755202),(464,1040449724912705683),(473,1013430876934627488),(476,574474001590606476477851811974),(496,1866192158128120523177374324523020),(501,12617996333166656798742),(504,11363577188362450542617),(515,900785902145167385),(532,1148541614803345562),(567,1148536666665377990),(568,140202162528415),(590,1148546013587841207),(594,77077544288009656045191330),(598,126451958227017),(604,109959283810345),(614,140202833617055),(619,108203214796074095909396553),(621,1823994134176776196),(622,1319612968828518444),(625,2393542236369772647757286555721750),(630,103366404595866019574505497),(635,124825944559043676800860182),(644,314465183129844807774209490964),(645,126033542186047456325828627),(690,1787965337157812228),(694,1842008532686258180),(696,3514653),(697,3547445),(698,103367511432038389325045782),(699,140202833535135),(704,3547409),(714,3514649),(715,3547417),(720,262470492037476332793191841836),(721,3547421),(728,11437841561061196996633),(734,3481897),(735,3547447),(746,2531609),(747,1866130252360779871084523250941964),(750,1785067471473744751977227037753366),(754,11363577185613537116185),(755,3318087),(762,80273342496880),(765,119860593524856),(770,3481929),(776,12618117933655130808342),(777,215420307399721715249061290004),(779,3416405),(782,3514709),(784,31133234447846165530722324),(787,2810167),(792,1148524019664150688),(801,1032468592268291441402105470996),(804,869296994543140880),(806,1148524020670332958),(809,2941239),(811,15287907014040200980392813865637978132),(813,3481969),(814,8301940149613870915732),(816,1148536666665377993),(824,53199119357155448965939336),(827,119860593524848),(831,84630747841657307924733972),(834,14020088505352483135548),(877,1376296),(879,17046626391),(882,707149264137011320),(886,36573474445607390108893204),(892,69521536635570077278847113),(912,65289927183388373549236359),(929,12544321949061593341972),(931,9408708772936543371408),(932,67),(933,103367622112502831582208031),(969,103367511432038939215175702),(971,3383639),(972,3383607),(973,19607897943394122334570776875350802452),(974,756671264898752552),(977,1906764406487444022121956890583060),(978,12617996333166656643094),(979,869295345141809302),(980,93694961032856553415680031),(981,12544200349122673844244),(982,103366367693365725098336287),(986,103366958029716727928627222),(989,1148539963522293935),(991,102763306790159455443656724),(994,3416373),(995,80273342496888),(996,12580949705037439189012),(1000,8302034753247350628505),(1001,127005875314838),(1003,292182262422707962826025254932),(1004,11363568181163262910484),(1006,93696104730989123407880230),(1007,1866199586675567090989660689842196),(1009,102762273731957281459183645),(1011,103669742715787666243502102),(1012,17281748995341499459303909360840900616),(1014,102763306745121808962527252),(1016,140200686051478),(1017,2080888),(1018,102764450555846019712172052),(1019,1148544911525994665),(1020,869295343463809144),(1021,8523409192380991725769),(1022,1148541614467588279),(1023,83566709350441),(1025,17613609726801645310645872814238875652),(1028,130857386434599),(1029,991297),(1032,140200686051494),(1034,139646366318705),(1036,8523808881),(1037,702630269400358997),(1038,17046675576),(1041,819742001116930071),(1045,963870386419851397),(1049,1148545463832142025),(1052,1148548761964372158),(1053,102763306749625409194074141),(1054,93090424327065744601137181),(1055,1148548761964232863),(1056,118761685901462),(1057,93696104730988573517668377),(1058,8302034753246813757597),(1059,126035018231857714196570165),(1060,11363464596172743024660),(1061,9408852908468268695711),(1063,7969898751338826875015),(1065,1148524020133838998),(1068,12885885041),(1069,1572984),(1070,693282995252875096854754394120),(1072,127006882062505),(1073,16040902799),(1074,17046642800),(1075,1906761930002459846718472539512863),(1078,2080889),(1080,139646433435745),(1081,10470203527),(1087,991329),(1088,846786653540582525608260788249),(1092,262470492037476332790507159556),(1094,5973286937),(1095,103367511432038389324652566),(1100,12885893233),(1102,11437373172956055117849),(1103,693273020434019437374509031432),(1104,693273021504043199033845661704),(1106,68010268698601194622484625),(1107,15100870713),(1115,1148524020469522592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566474,get4 s2566474 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566474 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x43a02ac0010fe5 0x7c41048873000a 0x2cc02a84cd039a 0x4ec0d0812d0cba) (w 0x1a9c3b6875700f2 0xfec20183fd07fe 0x41f286eb009e 0x13419d8370800b)) (q (w 0x1561688114809f 0xc92066c0af03e1 0x33206fc193015e 0x97419140cd8326) (w 0x3360c980cd0606 0x43e1a383451111 0x5ac04382490525 0xd1c2ee413383b2))) (q (q (w 0xc3214137839e 0xfb2001c7c50c2e 0x3d409b413b8fce 0xedc1d8848281eb) (w 0x4fe26a84f2826f 0x1e1a030c32700c1 0x12d43524141896e 0x12e437d41858d26)) (q (w 0x1abc25a86be8313 0x6b40b981f68317 0x1bfc25a877282e7 0x1c5c25a86f0831b) (w 0x1c0425a8778831f 0x69e064876c8347 0xfc20d5c0c10ed9 0x1c52019c5e50066)))) (q (q (q (w 0x187401841ad908e 0x17643cb81630b2a 0xf3c13483f10ba6 0x12a438b40318a0a) (w 0x1d2401841af8e26 0xa8442440318196 0x6ce28682a68363 0xfe20dcc4150ff5)) (q (w 0x66c0da41c588da 0x72e1ea8880836b 0x1e8a0e6c40910b9 0x2c0c141d18806) (w 0x40e23381028307 0x43a025c3290095 0x144409d410f8652 0x60e0ce81828277))) (q (q (w 0x1262081c4170205 0x13dc2c741d38ca6 0x12a4257870283ab 0x1b5425a86c483c7) (w 0x12e43ce818883d3 0x1bcc25a872a8313 0x21e124808683db 0x19da0f8c0cb0d41)) (q (w 0x12a43a841f388c2 0x49c05541f58eaa 0x25e11d80968157 0x5aa093c1d90771) (w 0x10242034087810e 0x7f60a2801683ef 0x326064854710e1 0x16e344805b0ead))))) (q (q (q (q (w 0x177414684fd03a5 0x1024202869a83a7 0x80e2df85b083ff 0x15b20fac4ad03e9) (w 0x16ea05cc0c70172 0x12cc391420d8bce 0x12a4352420f8e56 0x12a435f42138d42)) (q (w 0x12cc35f42178d76 0xbd414a421b8d6e 0x11a40f9417382e6 0x119420a83f283e7) (w 0x5940b48118844f 0x8a63ec83dc82d3 0x28a0e1c1c31005 0x28e1ff85950c3a))) (q (q (w 0x8be06787c91075 0xf3209ec46b0279 0x1a6a118c383070a 0xa11ac411081a) (w 0x262001c50104da 0xd2c1f9423788c2 0x1d5a11dc463082a 0xd4424f41418282)) (q (w 0x2bc18f424989ce 0x1212128c19b049f 0x6943e34253882e 0x1b9c00880150016) (w 0x4623282528017 0x228200ac137065d 0x61c3e3413780be 0x4de1558136830f)))) (q (q (q (w 0x61a0d2c627050d 0x5c006c677001a 0x8ba0bfc3c702fe 0xed4053422f85a6) (w 0x2ba0cbc197015a 0xd040e9425384be 0x4720e9c5110392 0x14e02981cf03aa)) (q (w 0x44a08ec45f07e9 0x16442c787c50f2e 0xdd41e3821e8227 0x27207fc33901fe) (w 0xff428441cf8496 0x18c406f41d5889a 0x50c0b840df8326 0x2fc12980ea8287))) (q (q (w 0x3ae1dd81ce817f 0x5c638784b30e2d 0x14041e981c30519 0x87e1d8846e839f) (w 0x272085c10b0531 0x86404b4247848e 0x223434e4097857e 0x61e0c385f48497)) (q (w 0x1cea129c54d0eb1 0x104c3a742558aaa 0x7de0fb876503fe 0x7fe44c880b0e71) (w 0x5bc3c6425790b6 0xbfc12b416f8f0e 0x15343b342598526 0xf3c117425f8ec6)))))) (q (q (q (q (q (w 0x1e2435f876304d7 0x11c12c426d8eba 0x6240a0870484b3 0x1d7406287f48283) (w 0x9cc10680188313 0x9be0058094841b 0x6614580190519 0x4343e9835707ed)) (q (w 0x9ce15788a084e3 0x7da0c6c1e30319 0x81c0c141118222 0x460d080108307) (w 0x1c8209bc40f026d 0xdc10641f7820a 0x8362088272806f 0x3fa0e9c4b103a5))) (q (q (w 0x394029407180e2 0x2de20180b680a7 0x27207fc32b039d 0x73e05680a9047a) (w 0x21b211ec5130001 0x1c400580d90082 0x129c03c80b3025e 0x1c60d0841b0002)) (q (w 0xd54110821d0649 0xa41ba848b078e 0x4bc00084a70056 0x128a014c41b0342) (w 0xa40c38045008e 0x106c253812d0166 0x4038818d0342 0x129c07d81dc8053)))) (q (q (q (w 0x1e22015c001031a 0x7b2022c707096a 0x8bc134886d0fe2 0x11409480d30316) (w 0x121c05d818a8253 0xd341b68269045e 0x4a407d802b03da 0xa40378069030e)) (q (w 0x106c11e8401079e 0x1140c7818d0342 0x1ca2014c00100e2 0xae26484c7035a) (w 0x14ac39581b10e2d 0xacc26e40718a9a 0x9414681b70456 0x179405b82110516))) (q (q (w 0x1cbc074803104d2 0xf7c1ee80710e36 0x14143e286170056 0x963a48401079e) (w 0x1844015c3a7006d 0x9a444e828d09da 0x1e2439784a901d2 0xf3c00085050e36)) (q (w 0xc631185df0802 0x13b4308848f0055 0x3a4134889d051a 0xc42a6872b0e2e) (w 0x428285df0c46 0x1aa2018c401079e 0xf743e28071004a 0x9620083cf0c2e))))) (q (q (q (q (w 0x7ec0f08029047a 0x21c14a40378052 0x7c40d7407183b2 0x8940da84a900e2) (w 0x2c0164087818a 0x12a441d8776805b 0x6bc0168189042e 0xb620083cf0002)) (q (w 0xb40ec881100e1 0xb601480370c2e 0x36c30884470271 0x19fc0fc403781ce) (w 0xdc13081bd00ae 0x129c04387f70426 0x1644014800b0002 0x8f4016886d0c46))) (q (q (w 0xc40f540378802 0x8f40f0802d006e 0xaa016c02906b6 0x734276861103ce) (w 0xf3c00085910c46 0xf72015c0e90802 0x1f1430b83f10a56 0x2dc146828b0056)) (q (w 0xf3c28280cb04d2 0x63c015c0e90802 0xa40c2874903da 0xd6c0d181e3008a) (w 0xc6000802d047a 0x1414106804f07dd 0x42538401079e 0x7a201bc6230b22)))) (q (q (q (w 0x142027c0e30aee 0x9ec00184470226 0x66c221852b0906 0x1f1430b87f507ba) (w 0xcdc1e3804f006e 0x8dc38187410cee 0xf3c436854d1066 0xd6c11e84a70802)) (q (w 0xc40c780cb008a 0x40168185031a 0xa32001c2570052 0x1072014c269016e) (w 0x124093402d8342 0x12cc3ac403190c2 0xde10d826d045e 0x1163ac84b30f11))) (q (q (w 0x1262a8820b0e71 0x122027c48b037a 0x114005804f09a2 0x40018141094e) (w 0x154406687328093 0x12cc3a9802b0d36 0x5c413480370092 0x2c11e8401079e)) (q (w 0x83c3a48045091a 0x129c0a081f50062 0xae000800307ca 0x95c241802d08f9) (w 0xc015839d072a 0x33c0b8402b87ca 0x10f42a688230dda 0x5040fa8031008a))))))) (q (q (q (q (q (q (w 0xf9400084a70006 0xb6015846b088e 0x89401286230e95 0x95c2a680cd0daa) (w 0x1b3425986d4804b 0xb4012821a806f 0x83c015844708d6 0x8f425383e50062)) (q (w 0x7d425c81410016 0x960008003008a 0xb74015c7a902e1 0x16fc2a681f30a76) (w 0x11411e874b0c52 0xb601280010006 0x21840ec8259024d 0x133412b404987ca))) (q (q (w 0x124107802d006e 0xc0fa8141094e 0x334352402d8002 0x10f41bf821b010a) (w 0x185c1ed83df0872 0x128c0e082870bbe 0x1eb4078833b06be 0x129c20083cf0a0a)) (q (w 0x95c0fa81410016 0x15343bc87410eaa 0xaa024c001008a 0x116402486290b7e) (w 0x14ec01b882305ba 0x111c11e841f099a 0x1142a68257005a 0xae14180010006)))) (q (q (q (w 0xdc41181a50f59 0xb74182833b0382 0x139c29e849f0942 0x129c141802b0cee) (w 0x111c01281f5047a 0x15343aa8257005a 0x960018001008a 0x764093804710a5)) (q (w 0x95c012820f10c2 0x7d40a084a707ca 0x9643680030002 0xae134829f04f5) (w 0xb624083970909 0x1e3201bc87f0edd 0xde3c68037004a 0x143407481c90051))) (q (q (w 0x46c0f285e48053 0x4ec31485970ae6 0xf3c07480cb0f26 0x1f7a024c2690a22) (w 0xf4c030404f8556 0x1461f183dd07a2 0x15e0838419109d 0x1c62030c1d902e5)) (q (w 0x122a038c7170a9a 0x4243f840858732 0x10405f8746810f 0x16602c836a8083) (w 0x91205fc0e501d9 0x1c438d40c5870a 0x227407480b680e3 0xdc3b040b7853e))))) (q (q (q (q (w 0x11b406240cd8ece 0x58c0b4811481db 0xb440ea828d07da 0xac0748511113a) (w 0x16fc1e7843504d2 0x1e5c30f85730b2e 0x3c606587bf0c2a 0x912089c86d0f0d)) (q (w 0x21fc3b584650476 0x1dac001875c822b 0x44c08a876310fe 0x1e1a001c7870eaa) (w 0xd3c113411390fe 0x1d8c012875c822b 0x1e1c089876b022a 0x1e1c43280030eaa))) (q (q (w 0x61c1d082408007 0x106402b82b9004e 0x10443b040578212 0x118429d41138d52) (w 0x4e61e484868253 0x9ea020c19b0081 0x176444e828d00aa 0x9a407485110bc6)) (q (w 0x41e083818680ab 0xfd209dc4e71071 0x3f41fa4107820e 0x4c00640fd820e) (w 0x110c05d8441001b 0x3600b800c8027 0x1e6a00bc1990271 0x155c07840bb853e)))) (q (q (q (w 0x4642ea802a81e3 0x1184006402b853e 0x5e00b84810766 0x11f424281950889) (w 0xda083c3850702 0x119412241198fda 0x16cc01941398cc2 0x4d415e403389b6)) (q (w 0x58e10f80108283 0x20f20b6c16d048d 0x21cc01c417184d2 0x5ce3d3824e8073) (w 0x4cc4308047024d 0x20241b44047897a 0xf0c0bf412783de 0x12040cd86c08267))) (q (q (w 0x3420bfc42b087a 0x61624084870736 0x62606782d30c25 0x121409981b90189) (w 0x3743c640c588ca 0x63623685368317 0xda083c3c3020d 0x12cc012876b0a9e)) (q (w 0x37401b40018002 0xdc0a7881c81bb 0x1e94117414f8dd6 0xc40d488a701b6) (w 0x1274191831f0432 0x6cc3ba87f305fe 0x1e5c0d083e506b6 0xf3c1ff883b0c2a)))))) (q (q (q (q (q (w 0x53c36080dd0eda 0x2643c74031806e 0x1c4018844708b6 0xb0409881588063) (w 0x12c13d81850a16 0x223c1f587a50dbe 0x1e5c3e288a70efa 0xf3c1ff83df0b1e)) (q (w 0xdc3d5842f0856 0x185c08c86c10336 0x32c38281370b22 0x12c223817e8097) (w 0x4dc2c886170f56 0x32c07180370e0a 0x184273803c8097 0x1dd40b58861008e))) (q (q (w 0x12c00284a70956 0x3743b6877d0f0e 0xf94018841d0d4e 0x4396807106b6) (w 0xf2404880aa8003 0x17ec103800580f6 0x76c0d4809d04e2 0x1f1c08588410df2)) (q (w 0x4b40fb8027023a 0x1db435381a10212 0xd6c1fd840b111a 0x142fd40318dd6) (w 0x4b4420809d04e2 0x1bac0d08417023a 0x4240d48207040a 0xf63728124800b)))) (q (q (q (w 0xd6c0ae8005034d 0x502002c1090fe2 0x29411682e9058a 0xf4c19980930aca) (w 0xf8c028850109f6 0x18f42c086170fc6 0x114423d86450c7e 0x17421b80cf077e)) (q (w 0x11c043878e808f 0x57401887450e0a 0x6743448175005e 0x6843b681930d82) (w 0x11c3c7404b821a 0xec03288530d12 0x36403381250e0a 0x3c3a2814b02f6))) (q (q (w 0x1924338402f805e 0x6aa01dc2070d12 0x1402581f7082e 0x1e3c17f8172808f) (w 0xbc36086eb008e 0x12c0fb84170eda 0x5740188109000a 0x1e3c17f8322800b)) (q (w 0xbe10c878d0a86 0x6a401788b70191 0x42401384170eda 0x3043fc4005800a) (w 0x42400281a10eda 0x1f1430b8228800b 0x1cb40028764805f 0x1f72000c77d0002))))) (q (q (q (q (w 0x4d40e180ff02ce 0x5540a882150046 0x5c42ec8571019e 0xa2a002c3d309ea) (w 0xa32011c15f02c2 0x15ea018c1c701de 0xc410a80830aca 0xcc40bc802302a6)) (q (w 0x14b41f180050666 0x8bc27a84fb07a6 0x10f4067802f0bbe 0x176430e857104d2) (w 0x160b885730d02 0x1874340868507b9 0xeca011c5d90ae6 0xc61c08385088a))) (q (q (w 0x119400883970fa1 0x9e4158026808f 0x1e32025c31104ad 0x3a401540618aa6) (w 0x19e068848480cb 0x1d32041c40d0495 0x1b6a041c083046a 0x15343ae408783f2)) (q (w 0x1616980048123 0x60c05683b50139 0x1ac0ce820504c6 0x24e20b816280d7) (w 0x29625584b30ee9 0x5b2055c1911095 0x1564030403f807e 0x30620a80c480c3)))) (q (q (q (w 0x1aa023c417008d 0xa74024406b800e 0x31620180f08093 0xda00bc199002d) (w 0x143c02940c98312 0x13e065804e80a7 0xa205bc0cb016d 0xa7c02a4029853a)) (q (w 0x37613086da80ab 0x1b6a077c1bb0db5 0x99436d40f184ba 0x43625e86da81ff) (w 0x1b6a08cc4c10db5 0x1e436d407380e6 0x1b603686da80f3 0x1b6a08ec1d90db5))) (q (q (w 0x6fc36d4125837a 0x4c60eb86da825b 0x99a09ac1e103bd 0x78403d414183c2) (w 0x48e091808680f7 0x31c08d801f04f9 0x52e0988186818f 0x742eb850107c1)) (q (w 0x6a00ec01f0042 0x204200dc12d0672 0x1d0c145401f823a 0x3fe07f80ac8043) (w 0x4d208ec31110b5 0xe8408582970616 0x1bc03c8069030e 0x214a034c1090256)))))))) (q (q (q (q (q (q (q (w 0x1aa037c1050262 0x3ec3f8406b8112 0x3ee12980028113 0x97c06680250121) (w 0x1ac1054025829a 0x11c08180fd079a 0x2c04984170022 0x210c36c401188ca)) (q (w 0x119429d82dd060a 0x141c28a866f0b7e 0x20c35482a5008a 0x7fc43680250022) (w 0x1163978071029a 0xb7418288430da9 0x145433785bf0a76 0xa94283808308ca))) (q (q (w 0x21b401280110d4a 0x1534395814d03fe 0xd941f14047808a 0x16541f8820d0a56) (w 0x177c2f187c50c2e 0xc1436a80e11086 0x32c023853b05ba 0x1d74041846501f6)) (q (w 0x21b401280110d4a 0x1cac283814d03fe 0x26403880450a9a 0x21b4012846503fe) (w 0x4a40064045829a 0xb4c0b840478276 0x534060802480d7 0x14ea041c86d008a)))) (q (q (q (w 0x384271809185ba 0x44c3fe872f0a0e 0x153423287610db2 0xd6c001802503d6) (w 0x6840c88175008a 0x21b40a681ff0106 0x3bc0a5400380e2 0x37409140258532)) (q (w 0x15c03480e7004a 0x2c04484190212 0x48406e80e6804b 0xce400d808701f2) (w 0x1bc0128187025a 0x46400580790112 0xc8c07882508037 0xd4c07540258336))) (q (q (w 0x11612184a10946 0x56c036814501ad 0xf2404680a7001a 0x9c06c40578026) (w 0x61a034c0b3025e 0x340fe81c506a6 0x6840608010801b 0x1b604780fe8023)) (q (w 0x1682037c43d0ebd 0xac05d82c705d6 0x20e070837f0172 0x20c05c82d10055) (w 0x162015c0e106fe 0x1bc36040598666 0xcfc015406f8f1a 0x5f407080530fd2))))) (q (q (q (q (w 0x102029c50f04d2 0x16c02940418016 0x133405086d70d12 0x1df43ba80ed014a) (w 0xef43c3878d0e8a 0x14e14f80c10eae 0x15c1e683950109 0x37416c8125008a)) (q (w 0x92429d8095060a 0x3042328053021a 0x1a9c3af80cb0336 0x10e400580410e5a) (w 0x12041fd875f085e 0x1194037819b108a 0x1cec3c6842b0fe6 0x49a022c16f0096))) (q (q (w 0x1cb202bc5bd0c0a 0x14e23280530132 0x51c27486490301 0x1a240508429031a) (w 0x20e0058465108a 0x164c32d813f00ad 0x96c0be811f0a52 0x14c23886d70106)) (q (w 0x1d7c065842f0872 0x1d5c1fd805f096e 0x21140608481077a 0x1fcc232806f0336) (w 0x10ac3c380450ffe 0x12c39d878d0d4e 0x10d43af404582de 0x2052029c76d0f1a)))) (q (q (q (w 0x443f9405f8022 0x12c39d804500a6 0x384326853a8023 0x136c26b85bb0032) (w 0x13c405f805900a2 0x180c328861d09de 0x13f41e985df0b22 0xbc2ec802309ea)) (q (w 0x9a414f8171045e 0xb4c06187450efa 0x663c385410f1e 0x1e1c2a087fd0f1d) (w 0x1cb2011c16f0f1a 0x1e3c23280230032 0x1b043af888d0a82 0x5bc3c686a70022))) (q (q (w 0x227a00cc7570f0e 0x82011c68900b6 0x16442c786170f32 0x3b4003800c8043) (w 0xf2401f809b013a 0x2b401d81970142 0x3940104007809a 0xccc29d803305ba)) (q (w 0x185c1ee83e307a6 0xa7c13485910f8a 0x234003400d8196 0x195c011811b02fa) (w 0xc1406e86d701c2 0x14ec16e80950606 0x1d7c44680cb001a 0x1194020872d053e)))))) (q (q (q (q (q (w 0x640cd85410f1e 0x1e3435387450022 0x1d5c3c3816f0e76 0xb7401040078016) (w 0x9a4070831f026e 0x1a9c06587ff0e5a 0x34160802e801b 0x1b0409b819b0b22)) (q (w 0x1df4396800501c2 0x32c3ff878d0e8a 0x11c436b87fd0d4e 0x1d7c44685410f1e) (w 0x1a9c0088757000e 0x1e1c0b7873b0f1a 0x1e3c08a8138800b 0x10543c3878d0a82))) (q (q (w 0x2ba002c16f000a 0x2c07b40078016 0x4600584a4801b 0x37a00cc00b0279) (w 0x2c04b40218016 0x9600580248047 0x12005c00b04a1 0x17c3c640058096)) (q (w 0x12c00287870e76 0x1f40e1400582de 0x104396402f80fe 0x5c344817d00ca) (w 0x10f426686c10dae 0x1db43af841d0196 0x1d9421580610a56 0x14088873b0f0e)))) (q (q (q (w 0x5e3f9878d0d4e 0x1f5c3ef816500a9 0x32c1e780b70146 0x88c14f80e90ebe) (w 0x1d943be87450e5a 0x4443ab87f30a5e 0x5c3c686a7000a 0x165c09b801e8077)) (q (w 0x1eac36b861f01c6 0xec3af80cb099a 0x1dd400b80610eda 0x1cec3f987870eca) (w 0x5e35380050eae 0x206a01fc0990e75 0x38c31080458082 0x1843b684cd0dae))) (q (q (w 0x5c01d875f0196 0x143b287570f1a 0x1cec3f987870d4e 0x1e34062875e802f) (w 0x143b2872d053e 0x138c0be86d68077 0x1a2402382dd060a 0x5c42288a5078e)) (q (w 0x1b040cd87f301d2 0x9a4201878d045e 0x143b2875f079e 0x11e39d86a7053e) (w 0xf7409d82030c3d 0x1b04023842b0026 0x32c1e78403045e 0x143b2878d0ebe))))) (q (q (q (q (w 0x1fcc353829f04d2 0x1a2403b806c808f 0x744360817502fa 0xf3c2018049045e) (w 0x1b5c099875f0196 0x111c235846101a2 0xa7c01d876d008e 0x1a9c396822304d2)) (q (w 0x1e3400b873b0fe6 0xee00287650eea 0x1e32023c0410d81 0xec39d87f3008a) (w 0x1163af818b0eda 0x133436b8233008d 0x187c2cb801f0ffe 0xf3c201804507ba))) (q (q (w 0x62c3b6875f0196 0x143b287750076 0xee39d87f30d4e 0x2ac43181430265) (w 0x1160cd846b107e 0xae22c81650055 0x165c2b980c70065 0x1ed40b086290162)) (q (w 0x11436b802b03a2 0x1d1405b802905ba 0x3a4286848d0efa 0x3d4062876d0196) (w 0xa7c13586c1079e 0x143b2840304d2 0x10ac3af8439085e 0x5c01d878d0e76)))) (q (q (q (w 0x2272014c6a70fe6 0x16fc2cb805502d2 0xf743eb861f0c3a 0x1d7c06583cf0806) (w 0xa7c074878d0052 0x1fcc29786a70efa 0x143b2803b0a1a 0x10f4023876c8053)) (q (w 0x1cec3c6875f086a 0xae3f980290e5a 0x43a019c46b007d 0xd1c00e80630102) (w 0x13c1f7811702aa 0x38c0e58177017a 0x1b0416980330dae 0xdc286877d0e8a))) (q (q (w 0x1e5c30f85a30b2e 0x100c06583dd0c2a 0x1040028765079e 0xac3af818b0eda) (w 0xd6c01d80290e5a 0x1fcc353873b002e 0x7c00d4017823a 0x760c9803c8037)) (q (w 0x8401280dd04dd 0x7040488290803f 0x4343d6833b0946 0x1dd422385bf0f2e) (w 0x18843eb861f0c2a 0xf3c067843d1076 0x9a411183fb0ebe 0x143b2872d01e6))))))) (q (q (q (q (q (w 0xb41e68484804b 0x1f5c059844700e6 0x33c21e83ff0f8e 0x9c3af80390062) (w 0x6841118757004a 0x1e3c26686d701e6 0x1cec3c3878d0a82 0x1cb400b818b0eda)) (q (w 0x9636080050eca 0x9420d807900d1 0x1e3c26681a1000a 0x1cec3c3878d0a82) (w 0x7c00b818b0eda 0x5c3c385410f1e 0x62c3b6873b0f1a 0x133440a401f823a))) (q (q (w 0x62c3b680010dae 0x1e1c00b801f0506 0x1d943af80370eae 0x1fca012c85b000a) (w 0x9400f80170036 0x17843d4401b90b6 0x4ec27382dd00ae 0x1eec005401f8116)) (q (w 0xbe40118148804b 0x8c41e6839b004a 0x8e0098019108a 0x1894005823f00ad) (w 0x111c433857505ba 0x1741e0801f0046 0xffc25b808b013e 0x32005c0f3049a)))) (q (q (q (w 0x36344864905ae 0x24007807b0039 0x1dd4006809f0016 0x8436b80f303a6) (w 0x1e1c3f982230032 0xffc13586c1032a 0x9a400d808b0eae 0x1d943af80370e5a)) (q (w 0x5c0c5876d000a 0x2c36b400990b6 0x35406980350042 0x1b0400b81a10446) (w 0xffc0e9877504d6 0x143b2808b04d2 0x36c40c878f0ebe 0x1e3439687570012))) (q (q (w 0x6c3c3818b0eda 0xb6411c8010803b 0x540ab82d7000e 0x84005800f016a) (w 0xf0400e801f0026 0x88c344805d04b6 0x74c3ba81a1096e 0x9ac36080190dae)) (q (w 0x9a400d808b07fe 0x36c3af80050eca 0x20643c7878d0e5a 0x1db400487570f0e) (w 0x82003c0170316 0x1b04003809f001a 0x1e3c3af83ff04d6 0x1d940d0878d1032))))) (q (q (q (q (w 0x6c0458017000a 0x9a43ab818b0eda 0x1e42d87870e5a 0x95c00081010dad) (w 0x1c1418757002e 0x2162000c7f30ebe 0x1fcc0c5876d099a 0xbc0aa40078f0e)) (q (w 0x1e6405e8571051a 0x3242e985d905ca 0xf3c067843d00d6 0x3cc3c682d30ebe) (w 0x1d14396822304d2 0x22c00287650efa 0x5e40c5876d0036 0x82410c8140800b))) (q (q (w 0x68417f8323063e 0x1b5c002811d0e76 0x1db400b8689000e 0x1b043f9801b0316) (w 0x2a4021836e800b 0xc41cf839d039e 0xf2c20d820100ce 0x1c12a819f00ea)) (q (w 0x1db400b80050f1a 0x1e1c3f980010316 0x1f440838012800b 0x110c10040078836) (w 0x106c00380d1078e 0x1db400287f310b6 0xc00080170316 0xe2)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h92 h114 h120 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566474 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1057 21),Z2226,Z3651⟩,⟨Z262,(R Z1314 u58 58),(R Z2484 u128 128),Z3879⟩,⟨Z544,Z1587,(R u57 Z2928 57),Z4028⟩,⟨Z789,(R u101 Z1889 101),Z3399,(R Z4158 u126 126)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R u37 Z2278 37),Z3716⟩,⟨Z376,Z1398,(R (R Z2642 u113 113) u123 123),Z3933⟩,⟨Z595,(R Z1656 u128 128),Z3129,Z4052⟩,⟨Z822,(R u101 Z1941 101),Z3456,Z822⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),Z2359,Z3762⟩,⟨Z469,Z1500,(R u114 Z2689 114),(R Z3958 u124 124)⟩,⟨Z647,Z1773,(R u64 Z3266 64),(R Z4095 u120 120)⟩,⟨Z936,Z2030,Z3517,Z936⟩⟩,⟨⟨Z163,Z1219,Z2411,Z3835⟩,⟨Z518,Z1558,Z2829,Z3986⟩,⟨Z727,Z1822,Z3318,(R (R Z4122 u106 106) u126 126)⟩,⟨Z989,(R Z2142 u58 58),Z3577,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),Z2233,Z3661⟩,⟨Z285,Z1363,(R Z2511 u50 50),(R Z3915 u124 124)⟩,⟨Z548,Z1595,(R u57 Z3011 57),Z4033⟩,⟨Z806,(R u37 Z1906 37),Z3410,(R (R Z4163 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),(R (R Z2325 u105 105) u125 125),Z3724⟩,⟨Z401,Z1407,Z2652,(R Z3938 u126 126)⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1672 1) 37),(R u64 Z3172 64),Z4059⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),Z3470,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),Z2383,Z3769⟩,⟨Z474,Z1511,(R u37 (R u21 Z2720 21) 37),Z3965⟩,⟨(R Z670 u69 69),Z1788,(R u64 Z3271 64),(R Z4099 u126 126)⟩,⟨Z945,Z2052,Z3524,Z945⟩⟩,⟨⟨Z176,(R u57 Z1239 57),Z2416,Z3861⟩,⟨Z522,Z1569,Z2850,(R Z4011 u124 124)⟩,⟨Z743,Z1843,Z3323,Z4135⟩,⟨Z1001,Z2191,Z3598,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1081 21),Z2239,Z3668⟩,⟨Z289,Z1367,Z2606,Z3921⟩,⟨Z565,Z1606,(R u57 Z3015 57),(R Z4041 u90 90)⟩,⟨Z813,(R u37 Z1912 37),Z3433,(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1143 21),Z2336,Z3747⟩,⟨Z429,Z1414,Z2657,(R Z3944 u90 90)⟩,⟨Z618,Z1723,Z3227,Z4064⟩,⟨Z883,(R u101 Z1985 101),Z3491,Z883⟩⟩,⟨⟨Z149,Z1188,Z2392,Z3786⟩,⟨Z479,Z1518,(R u114 Z2798 114),Z3974⟩,⟨Z694,Z1808,(R u64 Z3277 64),Z4107⟩,⟨Z959,(R u57 Z2070 57),Z3560,Z959⟩⟩,⟨⟨Z183,(R u57 Z1251 57),Z2427,Z3866⟩,⟨Z530,Z1575,(R u64 Z2873 64),(R Z4017 u90 90)⟩,⟨Z774,Z1867,Z3337,Z4140⟩,⟨Z1015,Z2195,Z3609,Z1015⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1104 85),Z2258,Z3710⟩,⟨Z331,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2618,Z3925⟩,⟨Z588,(R u64 Z1626 64),(R u57 Z3112 57),(R (R Z4047 u90 90) u124 124)⟩,⟨Z818,(R u101 Z1934 101),Z3445,Z818⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),Z2346,Z3756⟩,⟨Z462,(R u21 Z1461 21),Z2667,Z3952⟩,⟨(R Z640 u5 5),(R u114 Z1754 114),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4075 u120 120)⟩,⟨(R Z908 u50 50),(R u101 Z1996 101),Z3501,(R Z908 u50 50)⟩⟩,⟨⟨Z156,Z1195,Z2400,Z3825⟩,⟨(R (R Z510 u90 90) u106 106),Z1540,Z2813,(R Z3979 u126 126)⟩,⟨Z721,Z1817,(R u64 Z3281 64),(R Z4112 u126 126)⟩,⟨Z971,Z2135,Z3569,Z971⟩⟩,⟨⟨Z187,(R Z1310 u58 58),(R u64 Z2451 64),Z3872⟩,⟨Z539,Z1583,(R u57 Z2923 57),Z4021⟩,⟨Z779,(R u37 Z1875 37),Z3372,(R Z4154 u120 120)⟩,⟨(R Z1041 u92 92),(R (R Z2222 u105 105) u123 123),Z3632,(R Z1041 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 (R Z1059 u5 5) 21),Z2227,Z3653⟩,⟨(R Z270 u5 5),Z1341,(R Z2485 u128 128),Z3880⟩,⟨Z545,Z1588,(R (R u57 Z2929 57) u58 58),(R Z4030 u120 120)⟩,⟨Z800,(R u101 Z1891 101),Z3401,(R Z4159 u126 126)⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1112 85),(R u37 Z2284 37),Z3718⟩,⟨Z377,Z1403,(R (R Z2644 u113 113) u123 123),Z3934⟩,⟨Z602,(R (R Z1657 u92 92) u128 128),(R u64 Z3161 64),Z4053⟩,⟨Z823,(R u37 Z1959 37),Z3458,Z823⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2370,Z3763⟩,⟨Z471,Z1501,(R u37 (R u21 Z2710 21) 37),(R Z3959 u126 126)⟩,⟨Z648,Z1774,(R u64 Z3267 64),(R Z4096 u120 120)⟩,⟨Z941,Z2042,Z3519,Z941⟩⟩,⟨⟨Z164,Z1222,Z2413,Z3854⟩,⟨Z519,Z1559,Z2830,Z4007⟩,⟨Z731,Z1825,Z3319,(R Z4129 u120 120)⟩,⟨Z990,(R Z2143 u58 58),Z3578,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 (R Z1075 u69 69) 85),Z2234,Z3663⟩,⟨Z286,Z1364,(R u114 (R Z2590 u113 113) 114),(R Z3916 u126 126)⟩,⟨Z554,Z1597,(R u57 Z3012 57),(R Z4034 u90 90)⟩,⟨Z807,(R u37 Z1907 37),Z3424,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1140 21),Z2329,Z3742⟩,⟨Z403,Z1408,Z2653,Z3939⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1677 1) 37),(R u64 Z3174 64),(R Z4061 u120 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1971 37),Z3471,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z139,(R u85 Z1171 85),Z2387,Z3773⟩,⟨Z475,Z1512,(R u101 (R u85 Z2736 85) 101),Z3966⟩,⟨Z671,Z1796,(R u64 Z3272 64),(R Z4100 u126 126)⟩,⟨Z946,Z2055,Z3534,Z946⟩⟩,⟨⟨Z178,(R u57 Z1242 57),Z2418,Z3862⟩,⟨Z525,Z1570,(R Z2855 u120 120),(R Z4012 u124 124)⟩,⟨Z748,Z1844,Z3325,(R Z4137 u120 120)⟩,⟨Z1011,Z2192,Z3601,Z1011⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1084 21),Z2243,Z3670⟩,⟨Z309,(R (R Z1388 u89 89) u92 92),Z2610,Z3922⟩,⟨Z566,Z1609,(R u64 Z3070 64),(R Z4043 u90 90)⟩,⟨Z815,(R u37 Z1913 37),Z3436,Z815⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2340,Z3749⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),Z2664,Z3945⟩,⟨Z619,Z1727,Z3231,Z4067⟩,⟨Z894,(R u101 Z1986 101),Z3495,Z894⟩⟩,⟨⟨Z150,Z1189,Z2394,Z3792⟩,⟨Z486,Z1519,(R (R Z2803 u120 120) u126 126),Z3975⟩,⟨Z696,Z1811,(R u64 Z3278 64),Z4108⟩,⟨Z960,(R u57 Z2074 57),Z3563,Z960⟩⟩,⟨⟨Z184,Z1256,Z2435,Z3868⟩,⟨Z531,Z1577,Z2882,Z4018⟩,⟨Z775,Z1868,Z3339,(R Z4150 u120 120)⟩,⟨(R Z1036 u92 92),(R (R Z2217 u105 105) u123 123),Z3610,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1105 85),Z2267,Z3712⟩,⟨(R Z349 u69 69),(R (R Z1393 u89 89) u123 123),Z2619,Z3928⟩,⟨Z589,Z1634,(R u57 Z3117 57),(R (R Z4048 u90 90) u126 126)⟩,⟨Z819,(R u101 Z1935 101),Z3446,Z819⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),Z2347,Z3757⟩,⟨Z463,(R u21 Z1462 21),(R u114 Z2676 114),Z3954⟩,⟨(R Z642 u5 5),Z1765,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4076 u124 124)⟩,⟨Z921,(R u101 Z2000 101),Z3505,Z921⟩⟩,⟨⟨Z159,Z1201,Z2401,Z3829⟩,⟨Z512,(R (R Z1551 u90 90) u126 126),Z2823,Z3980⟩,⟨Z723,Z1818,(R u64 Z3282 64),Z4113⟩,⟨Z980,(R Z2138 u58 58),Z3570,Z980⟩⟩,⟨⟨Z190,(R Z1311 u58 58),Z2457,Z3874⟩,⟨Z541,Z1584,(R u57 Z2924 57),Z4022⟩,⟨Z781,(R u37 Z1879 37),Z3375,(R Z4155 u120 120)⟩,⟨(R u21 Z1044 21),Z2223,Z3637,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1060 85),Z2231,Z3656⟩,⟨(R Z272 u5 5),Z1355,(R Z2486 u128 128),Z3881⟩,⟨Z546,Z1589,(R u57 Z3002 57),(R Z4031 u124 124)⟩,⟨Z801,(R u101 Z1895 101),Z3403,Z4160⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R u37 Z2287 37),Z3721⟩,⟨Z378,Z1404,(R (R Z2646 u113 113) u123 123),(R Z3936 u120 120)⟩,⟨(R Z612 u92 92),(R (R Z1658 u92 92) u128 128),(R u64 Z3162 64),Z4055⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),Z3467,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R (R Z2380 u106 106) u126 126),Z3764⟩,⟨Z472,Z1506,(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨Z651,Z1782,(R u64 Z3269 64),(R Z4097 u124 124)⟩,⟨Z943,Z2046,Z3521,Z943⟩⟩,⟨⟨Z172,Z1225,Z2414,Z3858⟩,⟨Z520,Z1565,Z2832,(R Z4009 u120 120)⟩,⟨Z734,Z1834,Z3321,(R Z4130 u124 124)⟩,⟨Z992,Z2170,Z3579,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1077 21),Z2237,Z3665⟩,⟨Z287,Z1365,Z2594,Z3918⟩,⟨Z558,Z1598,(R u57 Z3013 57),(R Z4035 u90 90)⟩,⟨Z809,(R u37 Z1910 37),Z3427,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨Z87,(R u21 Z1141 21),Z2330,Z3745⟩,⟨Z405,Z1409,Z2655,Z3940⟩,⟨(R Z616 u92 92),(R u37 (R u1 Z1678 1) 37),(R Z3183 u58 58),(R Z4062 u124 124)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),Z3475,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z141,Z1182,Z2388,Z3774⟩,⟨Z477,Z1513,(R u101 (R u85 Z2742 85) 101),Z3969⟩,⟨Z681,Z1797,(R u64 Z3275 64),(R Z4103 u106 106)⟩,⟨Z954,(R Z2060 u120 120),Z3543,Z954⟩⟩,⟨⟨Z179,(R u57 Z1245 57),Z2420,Z3863⟩,⟨Z528,Z1571,(R Z2856 u120 120),(R Z4013 u126 126)⟩,⟨Z767,Z1851,Z3327,(R Z4138 u124 124)⟩,⟨Z1013,Z2193,Z3603,Z1013⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1086 21),Z2254,Z3707⟩,⟨(R Z323 u5 5),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2615,(R Z3923 u90 90)⟩,⟨Z567,Z1620,(R Z3076 u58 58),(R Z4044 u90 90)⟩,⟨Z816,(R u101 Z1932 101),Z3437,Z816⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1145 21),Z2341,Z3752⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),Z2665,Z3946⟩,⟨Z621,(R Z1735 u50 50),Z3237,Z4070⟩,⟨Z897,(R u101 Z1988 101),Z3498,Z897⟩⟩,⟨⟨Z152,Z1193,Z2395,Z3817⟩,⟨Z496,Z1524,Z2806,(R Z3977 u120 120)⟩,⟨Z697,Z1813,(R u64 Z3279 64),(R Z4110 u120 120)⟩,⟨Z962,(R u57 Z2076 57),Z3564,Z962⟩⟩,⟨⟨Z185,Z1296,(R u64 Z2438 64),Z3870⟩,⟨Z532,Z1580,(R u57 Z2921 57),Z4019⟩,⟨Z777,Z1870,Z3341,(R Z4151 u124 124)⟩,⟨(R Z1039 u92 92),(R (R Z2219 u105 105) u123 123),Z3613,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1106 85),(R (R Z2273 u106 106) u124 124),Z3713⟩,⟨(R Z352 u69 69),Z1396,Z2627,(R Z3929 u106 106)⟩,⟨Z590,(R Z1653 u92 92),(R u57 Z3118 57),(R Z4049 u90 90)⟩,⟨Z820,(R u101 Z1936 101),Z3449,Z820⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1158 85),Z2348,Z3758⟩,⟨Z465,Z1470,(R u114 Z2677 114),Z3955⟩,⟨(R Z643 u5 5),Z1770,(R (R Z3261 u125 125) u128 128),(R Z4077 u126 126)⟩,⟨(R u114 Z922 114),Z2011,Z3512,(R u114 Z922 114)⟩⟩,⟨⟨Z160,Z1213,Z2406,Z3830⟩,⟨Z513,Z1553,Z2824,Z3982⟩,⟨Z724,Z1819,(R u64 Z3288 64),(R (R Z4120 u106 106) u120 120)⟩,⟨Z983,(R Z2140 u58 58),Z3572,Z983⟩⟩,⟨⟨Z258,(R Z1312 u58 58),(R Z2482 u128 128),Z3875⟩,⟨Z542,Z1585,(R u57 Z2926 57),Z4025⟩,⟨Z782,(R u37 Z1885 37),Z3384,(R Z4156 u124 124)⟩,⟨(R u21 Z1046 21),Z2224,Z3641,(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1062 85),Z2232,Z3658⟩,⟨Z284,Z1362,(R Z2487 u128 128),Z3892⟩,⟨Z547,Z1592,(R u57 Z3003 57),(R Z4032 u126 126)⟩,⟨Z803,(R u101 (R Z1904 u69 69) 101),Z3408,(R (R Z4162 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),(R u37 Z2290 37),Z3722⟩,⟨Z400,Z1405,Z2647,(R Z3937 u124 124)⟩,⟨Z613,(R u37 (R u1 Z1666 1) 37),Z3168,Z4056⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),Z3469,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),Z2382,Z3765⟩,⟨Z473,Z1507,(R u37 (R u21 Z2719 21) 37),(R Z3964 u90 90)⟩,⟨Z654,Z1785,(R u64 Z3270 64),(R Z4098 u124 124)⟩,⟨Z944,Z2048,Z3522,Z944⟩⟩,⟨⟨Z175,(R Z1231 u120 120),Z2415,Z3859⟩,⟨Z521,Z1566,Z2849,(R Z4010 u120 120)⟩,⟨Z736,Z1839,Z3322,(R Z4131 u126 126)⟩,⟨Z999,Z2188,Z3589,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1078 21),Z2238,Z3666⟩,⟨Z288,Z1366,Z2604,Z3919⟩,⟨Z564,Z1599,(R u57 Z3014 57),(R Z4038 u90 90)⟩,⟨Z810,(R u37 Z1911 37),Z3432,(R Z4166 u124 124)⟩⟩,⟨⟨Z88,(R u21 Z1142 21),Z2335,Z3746⟩,⟨(R u1 Z408 1),Z1410,Z2656,Z3943⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1698 65) 101),Z3211,(R Z4063 u126 126)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1973 37),Z3488,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z146,Z1187,Z2389,Z3784⟩,⟨Z478,Z1517,(R Z2778 u50 50),Z3972⟩,⟨Z687,Z1799,(R u64 Z3276 64),Z4104⟩,⟨Z956,(R u57 Z2067 57),Z3559,Z956⟩⟩,⟨⟨Z182,(R u57 Z1248 57),Z2425,Z3864⟩,⟨Z529,Z1573,(R u64 Z2870 64),(R Z4014 u126 126)⟩,⟨Z773,Z1866,Z3328,(R Z4139 u126 126)⟩,⟨Z1014,Z2194,Z3604,Z1014⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1102,Z2256,Z3708⟩,⟨(R Z326 u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2616,Z3924⟩,⟨Z587,(R u64 Z1621 64),(R u57 Z3111 57),(R (R Z4046 u90 90) u120 120)⟩,⟨Z817,(R u101 Z1933 101),Z3439,Z817⟩⟩,⟨⟨(R u1 Z104 1),Z1154,Z2342,Z3754⟩,⟨Z459,(R u21 Z1456 21),Z2666,Z3949⟩,⟨Z622,(R u114 Z1750 114),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4073⟩,⟨(R Z906 u50 50),(R u101 Z1995 101),Z3500,(R Z906 u50 50)⟩⟩,⟨⟨Z155,Z1194,Z2399,Z3823⟩,⟨(R (R Z509 u90 90) u106 106),Z1529,Z2812,(R Z3978 u124 124)⟩,⟨Z720,Z1814,(R u64 Z3280 64),(R Z4111 u124 124)⟩,⟨Z970,(R u57 Z2080 57),Z3566,Z970⟩⟩,⟨⟨Z186,Z1305,Z2439,Z3871⟩,⟨Z533,Z1582,(R u57 Z2922 57),Z4020⟩,⟨Z778,(R u37 Z1873 37),Z3351,(R Z4152 u126 126)⟩,⟨(R Z1040 u92 92),(R (R Z2220 u105 105) u123 123),Z3620,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),Z2276,Z3715⟩,⟨Z353,Z1397,(R (R Z2641 u113 113) u123 123),Z3931⟩,⟨Z591,(R (R Z1655 u92 92) u128 128),(R u57 Z3124 57),Z4050⟩,⟨Z821,(R u101 Z1940 101),Z3454,Z821⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1159 85),Z2353,Z3759⟩,⟨Z466,(R u85 Z1475 85),Z2683,(R Z3957 u120 120)⟩,⟨Z645,Z1771,(R u64 Z3265 64),Z4078⟩,⟨(R u114 Z925 114),Z2029,Z3515,(R u114 Z925 114)⟩⟩,⟨⟨Z161,Z1216,Z2409,Z3833⟩,⟨Z516,Z1554,Z2827,(R Z3984 u90 90)⟩,⟨Z725,Z1821,Z3317,(R (R Z4121 u106 106) u124 124)⟩,⟨Z985,(R Z2141 u58 58),Z3574,Z985⟩⟩,⟨⟨Z261,(R Z1313 u58 58),Z2483,Z3876⟩,⟨Z543,Z1586,(R u57 Z2927 57),Z4027⟩,⟨Z783,(R u37 (R Z1888 u5 5) 37),Z3385,(R Z4157 u124 124)⟩,⟨(R u21 Z1050 21),Z2225,Z3649,(R u21 Z1050 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
