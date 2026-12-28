import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2378327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 11611185293) (lf 102762089264516544363790356) (lf 111225344864161882050265136)) (node (node (lf 96216999387271) (lf 126455917625396) (lf 96216999387271) (lf 96216999387271)) (lf 1098977826827436180) (lf 68725718605909) (lf 1121531563521933528)) (node (lf 50029859676187) (lf 125908377215173) (lf 123709890961569) (lf 3383707)) (node (lf 99517413499013) (lf 7315628109) (lf 132506789404901) (lf 3260743))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 103367511432038939215151126) (lf 1007667)) (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (lf 68723570810925) (lf 139103322218709) (lf 2072701)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 130307766132933) (lf 3326235)) (node (lf 95668787273862) (lf 5302181903) (lf 136905372803241) (lf 3424597))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 66526426882121) (lf 2056371)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 9298010295745849426076) (lf 53332690001999) (lf 140203773386943)) (node (lf 53328528793629) (lf 40136939708425) (lf 108203214782563847118569510) (lf 3227943)) (node (lf 97318121824421) (lf 62127843385361) (lf 139104396091621) (lf 3342687))) (node (node (node (lf 13490004101) (lf 138549069316126) (lf 13490004101) (lf 13490004101)) (lf 1482805) (lf 16711885013) (lf 8523817079)) (node (lf 14429708439) (lf 12685025441) (lf 140202833862863) (lf 8121098337)) (node (lf 15100813457) (lf 8560262142083443769480) (lf 66528037642343) (lf 3473717)) (node (lf 1433773) (lf 132506252353681) (lf 69826438291503) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 12544200349672429617172) (lf 132507192074417)) (node (node (lf 113810124955783) (lf 139650057355316) (lf 113810124955783) (lf 113810124955783)) (lf 8254890043) (lf 53332555767837) (lf 8523849851)) (node (lf 981886983818403986) (lf 117111747289221) (lf 1013431976446263456) (lf 3260685)) (node (lf 1026915284316102788) (lf 14832738501) (lf 132506789404873) (lf 3424585))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 9076798002144061571270) (lf 13651140118577370775602)) (node (node (lf 14161207443) (lf 138551887888456) (lf 14161207443) (lf 14161207443)) (lf 12685107381) (lf 139103322218653) (lf 8389501021)) (node (lf 52229017165847) (lf 127008023060679) (lf 9003074085041039229124) (lf 3522845)) (node (lf 22542605918217) (lf 14966989007) (lf 8855486620552901755048) (lf 3359063))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 136903762043093) (lf 9224480056518695862450)) (node (node (lf 14295408773) (lf 139653278580836) (lf 14295408773) (lf 14295408773)) (lf 1432179320012783646) (lf 69825364451415) (lf 1148555359906676926)) (node (lf 1297089471455658000) (lf 99135754491495030974873608) (lf 131407143297191) (lf 3522857)) (node (lf 128104447385737) (lf 123709085573321) (lf 139104396091565) (lf 3490145))) (node (node (node (lf 13490266249) (lf 109962437656616) (lf 13490266249) (lf 13490266249)) (lf 33538661720085) (lf 16711885001) (lf 7986798679)) (node (lf 14563942551) (lf 12752126112) (lf 140202699612319) (lf 3195139)) (node (lf 29140078370853) (lf 745551) (lf 66527500754985) (lf 3244349)) (node (lf 1417261) (lf 1728595) (lf 132507192058031) (lf 3457383)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 9003002018649834406084) (lf 8892402629997261095088)) (node (node (lf 82209907429036952849072140) (lf 1835104) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819325083) (lf 68725718556701) (lf 8523833403)) (node (lf 51131384569883) (lf 1026937276696404100) (lf 194620404039779) (lf 3178773)) (node (lf 25841275035655) (lf 14832738445) (lf 128108608430249) (lf 3195211))) (node (node (node (lf 1543577607) (lf 123154966773776) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 9076798002144061472918) (lf 2007251)) (node (node (lf 46731190509573) (lf 138552827412566) (lf 46731190509573) (lf 46731190509573)) (lf 12685058221) (lf 9298167940976811344076) (lf 139104127525053)) (node (lf 86441664369572614550798350) (lf 118211393151111) (lf 9003074083391570215076) (lf 3178789)) (node (lf 26940786647049) (lf 16040714439) (lf 68727060930661) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 139648446742556) (lf 40134926016521) (lf 40134926016521)) (lf 16174686377) (lf 15101272279) (lf 16712114357)) (node (node (lf 7822230220957683957892) (lf 136355548954736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325087) (lf 69825364418591) (lf 8523849841)) (node (lf 15100813471) (lf 119311039013063) (lf 9076843046387410583718) (lf 3309867)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 1080994217999302828) (lf 3228003))) (node (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11363464594523139899412) (lf 8255152219) (lf 17114783975)) (node (lf 14563942537) (lf 55530505183301) (lf 8265145767599913156766) (lf 3293443)) (node (lf 55528088969221) (lf 1794255) (lf 62129454227497) (lf 3350935)) (node (lf 4094009381) (lf 14430150867) (lf 140203773452495) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 9003002017000365523092) (lf 974931)) (node (node (lf 7674638256168252850312) (lf 2031736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33539064504349) (lf 123709890977949) (lf 16980599003)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 13134568226422340206660) (lf 3211543)) (node (lf 1324114368627269638) (lf 5436465223) (lf 136904835899593) (lf 3211601))) (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 48934106603593) (lf 2023635)) (node (node (lf 10537312403) (lf 131956428636256) (lf 10537312403) (lf 10537312403)) (lf 16980091053) (lf 9298154428528259072156) (lf 1139548160517701820)) (node (lf 8191210140627843104910) (lf 1035941177416278150) (lf 56631493189671) (lf 3309861)) (node (lf 89464347790445215167578120) (lf 1712209) (lf 68726792429613) (lf 3342685))) (node (node (node (lf 13490004103) (lf 117658348077086) (lf 13490004103) (lf 13490004103)) (lf 3557187603) (lf 136904298930389) (lf 16443547861)) (node (node (lf 1252017190627065862) (lf 139654620758136) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 17114325151) (lf 123710025195679) (lf 8523751521)) (node (lf 15100813469) (lf 8560262142083443769540) (lf 62129454243941) (lf 3277107)) (node (lf 385069) (lf 123709085556881) (lf 69826572574823) (lf 3391845))) (node (node (node (lf 918820095555379332) (lf 1474612) (lf 918820095555379332) (lf 918820095555379332)) (lf 134702859460757) (lf 14967087323) (lf 13872496543862660726840)) (node (lf 118757323341960) (lf 55531042021381) (lf 1843297) (lf 3416479)) (node (lf 125905692598437) (lf 6241787981) (lf 66528037642313) (lf 3260741)) (node (lf 11879686309) (lf 14430134419) (lf 1080995317645164718) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (lf 15906218149) (lf 12544200349672429731860) (lf 132507192107241)) (node (node (lf 113809185431687) (lf 131953475846196) (lf 113809185431687) (lf 113809185431687)) (lf 1098981675319459988) (lf 51133398294557) (lf 136905708339416)) (node (lf 10404369013426366930962) (lf 117111478853765) (lf 1013431976714764496) (lf 3178761)) (node (lf 125906229502117) (lf 14027432133) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 103367511405016791359471638) (lf 811091)) (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 68723570810909) (lf 123709890928797) (lf 8389615725)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 130307766132901) (lf 3375389)) (node (lf 126455515504774) (lf 7449862223) (lf 132506789159081) (lf 3473749))) (node (node (node (lf 10134610055) (lf 116558702215196) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 53332287332425) (lf 1859795)) (node (node (lf 12147990677) (lf 131956697071716) (lf 12147990677) (lf 12147990677)) (lf 1564735) (lf 69825498701911) (lf 1148555360443678942)) (node (lf 53328528793617) (lf 44535120453641) (lf 131407277777095) (lf 3309863)) (node (lf 92919941079177) (lf 62128917192721) (lf 132507057823949) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 139648580960286) (lf 110512261111941) (lf 110512261111941)) (lf 31339638579237) (lf 136904298930377) (lf 8121147495)) (node (lf 14429642887) (lf 12752224432) (lf 123710025097375) (lf 1729451534465237088)) (node (lf 1843361) (lf 8560262142083443753096) (lf 62129454243913) (lf 3506485)) (node (lf 1532077) (lf 8265082710607389065360) (lf 13503584177088541343790) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 121510330785941) (lf 132507057856689)) (node (node (lf 783713206245908614) (lf 1638472) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959840795) (lf 68725987057693) (lf 8389615707)) (node (lf 981886983952621714) (lf 125908377182341) (lf 1013430876934635680) (lf 3244303)) (node (lf 1026919682362613892) (lf 15906480325) (lf 132506789404841) (lf 3457353))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 8191327264458147414166) (lf 2023669)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 12685107357) (lf 139103053717709) (lf 8389369917)) (node (lf 17044242358287) (lf 118210990497927) (lf 9003074085041039229092) (lf 3522847)) (node (lf 31339370061863) (lf 16040730831) (lf 9150634525732254580904) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686289) (lf 14564384981) (lf 16980582645)) (node (node (lf 14295670933) (lf 131956831289446) (lf 14295670933) (lf 14295670933)) (lf 1432213954964701230) (lf 52232909938719) (lf 1148553160883421374)) (node (lf 10805829789) (lf 99135754527523827993837576) (lf 9076870068535266394310) (lf 3162411)) (node (lf 128104984289417) (lf 132505178595529) (lf 132507057627309) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 123156577386536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11363464596172608782372) (lf 9150593986187843240136) (lf 17114800375)) (node (lf 10805747849) (lf 12617908384) (lf 140202699579599) (lf 3227907)) (node (lf 55528357437477) (lf 181425459019852) (lf 57731273269289) (lf 3162431)) (node (lf 3288703013) (lf 5839167571) (lf 140203907735759) (lf 3506535)))) (node (node (node (node (lf 4630585349) (lf 3309947) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 8117540287063797563540) (lf 1085498367919390896)) (node (node (lf 6493974569610265067656) (lf 1867876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845889723) (lf 105181121531399715726917660) (lf 8255135803)) (node (lf 51129505521685) (lf 1026937276964839556) (lf 15504023779) (lf 3227925)) (node (lf 56628003282983) (lf 15906480269) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 9076798001593970114710) (lf 2007219)) (node (node (lf 46732801187861) (lf 139652339056726) (lf 46732801187861) (lf 46732801187861)) (lf 12685058205) (lf 8265136760400524181660) (lf 1139548161054703836)) (node (lf 105014031999119) (lf 127007486173319) (lf 9003074085041038983332) (lf 3195173)) (node (lf 31339370061833) (lf 16040845519) (lf 62129722662989) (lf 3440987))) (node (node (node (lf 9740205138888510980100) (lf 98966650126366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686353) (lf 136903762043081) (lf 16980549861)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 17114325179) (lf 105785658228184424664121374) (lf 8523849825)) (node (lf 10805829777) (lf 128106595147913) (lf 9076870068535266164902) (lf 3326251)) (node (lf 1044928033423917192) (lf 123709085556937) (lf 1135039063399170220) (lf 3309923))) (node (node (node (lf 9887797121271134789636) (lf 136350717116456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11363464596172608667668) (lf 6376087635) (lf 17114783959)) (node (lf 87970997764232) (lf 55531042054213) (lf 9371954918371161194654) (lf 3318163)) (node (lf 10773348927599370608644) (lf 14631420108) (lf 66527500738633) (lf 3547567)) (node (lf 7315234853) (lf 14698586323) (lf 140203773452463) (lf 3342703)))) (node (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 9003002018649834291348) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 2064508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860085) (lf 139103053766869) (lf 16980598971)) (node (lf 85837127663780156267462668) (lf 47833655336967) (lf 13134568226422340206628) (lf 3277079)) (node (lf 96218610196615) (lf 6376005711) (lf 136904835899561) (lf 3342673))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 62125695672361) (lf 66526426882133) (lf 2023603)) (node (node (lf 12147925139) (lf 136354475212896) (lf 12147925139) (lf 12147925139)) (lf 16980091037) (lf 9298167940976408625308) (lf 1139544861982818492)) (node (lf 8191210140627843072142) (lf 1035945575865442438) (lf 108203214782563847118798918) (lf 3326245)) (node (lf 89464347826474012186542088) (lf 53331750395977) (lf 13429734148748914294828) (lf 3211615))) (node (node (node (lf 110512261111943) (lf 123155906297886) (lf 110512261111943) (lf 110512261111943)) (lf 1378133375302656018) (lf 15101272277) (lf 16443547829)) (node (node (lf 10671546515) (lf 139654889193596) (lf 10671546515) (lf 10671546515)) (lf 1144019321196232862) (lf 123710025162959) (lf 8389599345)) (node (lf 10805813393) (lf 7969930299079227113608) (lf 66527500755045) (lf 3309875)) (node (lf 483373) (lf 132506252353737) (lf 62129856897103) (lf 3424613))) (node (node (node (lf 918828892453732493) (lf 109963242962996) (lf 918828892453732493) (lf 918828892453732493)) (lf 846776247694688404) (lf 14967070931) (lf 1121531563521933528)) (node (lf 118757994446984) (lf 11953940561512800755716) (lf 6510338141) (lf 3449251)) (node (lf 99517145063557) (lf 6241755205) (lf 66528037642281) (lf 3293509)) (node (lf 12685025453) (lf 1744981) (lf 1974385) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (lf 12684992653) (lf 12544182333624451366932) (lf 132507192107185)) (node (node (lf 96217938927759) (lf 136351522422836) (lf 96217938927759) (lf 96217938927759)) (lf 66524279119913) (lf 53332555767885) (lf 136905574121688)) (node (lf 837756402579759250) (lf 125907571875973) (lf 1013431976714764448) (lf 3178765)) (node (lf 125906229436549) (lf 14832771277) (lf 128108608659657) (lf 3375433))) (node (node (node (lf 11074117765) (lf 3342721) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 122610110881991) (lf 811059)) (node (node (lf 3422740499) (lf 131954818023496) (lf 3422740499) (lf 3422740499)) (lf 68723570745373) (lf 139103322218701) (lf 8389615709)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 128108474179749) (lf 3440925)) (node (lf 1384489) (lf 6375989263) (lf 136904835670185) (lf 3490133))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 16174686383) (lf 66526963769429) (lf 1859763)) (node (node (lf 14295474325) (lf 136354743648356) (lf 14295474325) (lf 14295474325)) (lf 69823216705567) (lf 53332690001951) (lf 1148555360443678910)) (node (lf 53328528777233) (lf 99135754527527676485877828) (lf 131407277777063) (lf 3326247)) (node (lf 128104447402149) (lf 101553901283135817486237712) (lf 132507057823917) (lf 3408225))) (node (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 33538661834773) (lf 15101272265) (lf 8121147479)) (node (lf 963857191810515078) (lf 12752224416) (lf 140202833862815) (lf 3162371)) (node (lf 15100813457) (lf 647245) (lf 62129454243881) (lf 3522869)) (node (lf 1532079) (lf 8855378520966094717072) (lf 13503584176538181550126) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 121510599237829) (lf 1085498367919587536)) (node (node (lf 927837191354310790) (lf 1736788) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819341499) (lf 68725718556749) (lf 8389615675)) (node (lf 1286173) (lf 954875284611965060) (lf 1859683) (lf 3326223)) (node (lf 1026919682631049348) (lf 13758931085) (lf 136904835915977) (lf 3490121))) (node (node (node (lf 13221798021) (lf 1179664) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 9076798002144061571222) (lf 2056437)) (node (node (lf 46731190509587) (lf 136353669906516) (lf 46731190509587) (lf 46731190509587)) (lf 16980091067) (lf 139103053717661) (lf 68726792364093)) (node (lf 52228882882575) (lf 127007083520135) (lf 8707908163813707907236) (lf 3244321)) (node (lf 31338833174537) (lf 14027448463) (lf 9150666052579047833768) (lf 3473751))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 16174686381) (lf 123709622509769) (lf 16712114405)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 1432213954964701214) (lf 69825364418639) (lf 9408965512754617893054)) (node (lf 10805829777) (lf 99135754527527676485877768) (lf 9076870068535266394278) (lf 3195179)) (node (lf 792726454291169416) (lf 132506252353743) (lf 139104127590605) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 125355600674856) (lf 24740957921293) (lf 24740957921293)) (lf 11363464596172608782356) (lf 1794139) (lf 16712130791)) (node (lf 14563942549) (lf 1613893) (lf 140202699579551) (lf 3252619)) (node (lf 29139809902597) (lf 1695949) (lf 66528037642341) (lf 3244351)) (node (lf 4094042157) (lf 6107603027) (lf 140203907735727) (lf 3244397)))) (node (node (node (node (lf 4630618117) (lf 3342715) (lf 4630618117) (lf 4630618117)) (lf 4228243495) (lf 9003002018649834406036) (lf 1085498367650955440)) (node (node (lf 7674566190327676371080) (lf 1884262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 123709890978005) (lf 13946306041455445753914)) (node (lf 51131384602653) (lf 1630279) (lf 1876069) (lf 3277077)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 132506789388489) (lf 3293515))) (node (node (node (lf 4764852231) (lf 136349106503696) (lf 4764852231) (lf 4764852231)) (lf 26941189333009) (lf 1777753) (lf 2056439)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 16980091061) (lf 9298167940976811344028) (lf 1139548161054703804)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 1892455) (lf 3227941)) (node (lf 57728186064937) (lf 14966972559) (lf 62129722662957) (lf 3178845))) (node (node (node (lf 9731907719) (lf 1294366) (lf 9731907719) (lf 9731907719)) (lf 8855234388183685070992) (lf 16711885015) (lf 16980549845)) (node (node (lf 47830836371475) (lf 139654083887216) (lf 47830836371475) (lf 47830836371475)) (lf 12819226783) (lf 123710025195735) (lf 8523817073)) (node (lf 15100813471) (lf 128107668971721) (lf 9076870067985174806694) (lf 3522861)) (node (lf 1044931881915957384) (lf 132505178579145) (lf 1135037413527748780) (lf 3342691))) (node (node (node (lf 95117487743109) (lf 138549740404776) (lf 95117487743109) (lf 95117487743109)) (lf 103915996995749) (lf 8255168603) (lf 16577781975)) (node (lf 972865490509791368) (lf 46734143692805) (lf 9371954918370892693662) (lf 3326211)) (node (lf 99517413531813) (lf 1679437) (lf 66527500738601) (lf 3178821)) (node (lf 7315365933) (lf 14295916691) (lf 140203773255855) (lf 3408241)))) (node (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (lf 7449468943) (lf 1761367) (lf 1007715)) (node (node (lf 1204243) (lf 2080894) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 139103053766813) (lf 17114816731)) (node (lf 85837127663781805736230924) (lf 56630687948871) (lf 13134550210374361710628) (lf 3293463)) (node (lf 127005338443943) (lf 6375989319) (lf 128108474212521) (lf 3375445))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 62125695639569) (lf 53332287348809) (lf 2056419)) (node (node (lf 14295408787) (lf 138553498501216) (lf 14295408787) (lf 14295408787)) (lf 139100905971885) (lf 1826911) (lf 2089087)) (node (lf 1318945) (lf 1646665) (lf 108203214782563847118798886) (lf 3162407)) (node (lf 89464347826477860678582280) (lf 62128917192777) (lf 13429788193594314162220) (lf 3277151))) (node (node (node (lf 9731907717) (lf 131951999451166) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 136903762026697) (lf 16443416757)) (node (lf 14429642899) (lf 12819341489) (lf 140202833862871) (lf 8389599329)) (node (lf 15100813469) (lf 8560226109437932765320) (lf 57731273498697) (lf 3375413)) (node (lf 483375) (lf 123709085524113) (lf 62129856897071) (lf 3457381))) (node (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 136905708437736)) (node (lf 118757994430600) (lf 125907840344261) (lf 106389051217826615441096736) (lf 3514795)) (node (lf 125906229469349) (lf 7315497029) (lf 62129453998121) (lf 3342661)) (node (lf 15906250925) (lf 51132995510293) (lf 62129856946257) (lf 3359091))))) (node (node (node (node (node (lf 141838207991812) (lf 3449251) (lf 141838207991812) (lf 141838207991812)) (lf 15906349229) (lf 12544200348022960848916) (lf 132507192074449)) (node (node (lf 96217938911367) (lf 138550545711156) (lf 96217938911367) (lf 96217938911367)) (lf 1531963) (lf 68725987057749) (lf 2056315)) (node (lf 981871590655615122) (lf 125908377247941) (lf 1013431976714698912) (lf 3244301)) (node (lf 810742502202318980) (lf 15906513101) (lf 136905372803303) (lf 3408201))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 122609976533143) (lf 679987)) (node (node (lf 10134659219) (lf 136352864600136) (lf 10134659219) (lf 10134659219)) (lf 11658900734477227884572) (lf 123709890863261) (lf 68727731888189)) (node (lf 1302559) (lf 113812943986823) (lf 130307497435301) (lf 3490077)) (node (lf 26940786663461) (lf 14027448519) (lf 9150666052579048063176) (lf 3539285))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 66526426865737) (lf 1728691)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 69823216607263) (lf 69825498701855) (lf 1148555360443547838)) (node (lf 1297089471455674396) (lf 99135164195684672269221896) (lf 128108608413863) (lf 3408169)) (node (lf 97318121808009) (lf 101553901350691461298487312) (lf 139104396091597) (lf 3440993))) (node (node (node (lf 13490069641) (lf 1376296) (lf 13490069641) (lf 13490069641)) (lf 29140480991253) (lf 16711950553) (lf 8523800663)) (node (lf 10134659209) (lf 104466222547104) (lf 140202699612375) (lf 3187075)) (node (lf 1351717) (lf 745549) (lf 66527500755017) (lf 3178813)) (node (lf 12483674284) (lf 8855446076609906966672) (lf 140203907735783) (lf 3424615)))) (node (node (node (node (lf 9798992004) (lf 3187075) (lf 9798992004) (lf 9798992004)) (lf 3288719399) (lf 121510330671253) (lf 1085498367919587504)) (node (node (lf 82209907356971112272592904) (lf 1753174) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12685107355) (lf 51132995575837) (lf 8523833435)) (node (lf 51129237069845) (lf 1026932878649892996) (lf 6913040483) (lf 3522833)) (node (lf 1368103) (lf 15906611405) (lf 136904835915945) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 109960827043856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 9076770979996205891734) (lf 2007267)) (node (node (lf 46732801122323) (lf 139652204838996) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021045) (lf 139103053652125) (lf 14020088513050138345532)) (node (lf 86440483642843358226989070) (lf 127008023109831) (lf 9003056068993060733092) (lf 3326241)) (node (lf 31339370061861) (lf 14966972615) (lf 1941613) (lf 3539287))) (node (node (node (lf 40134925950983) (lf 138548935098396) (lf 40134925950983) (lf 40134925950983)) (lf 11879653521) (lf 136904298930391) (lf 16712114389)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 1432213954964602910) (lf 52232641437727) (lf 8523849849)) (node (lf 1319071) (lf 99135754527527676485861384) (lf 8781695141208057757862) (lf 3244331)) (node (lf 1044931881915957412) (lf 123709085573265) (lf 139104127590573) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 126455112319016) (lf 42333143965709) (lf 42333143965709)) (lf 11363446580124630417428) (lf 6376104027) (lf 16712130775)) (node (lf 14563844233) (lf 46734412161093) (lf 140202699514015) (lf 3260675)) (node (lf 55528894308389) (lf 1794253) (lf 62129454227529) (lf 3326271)) (node (lf 7315267629) (lf 6107619411) (lf 132507191861423) (lf 3342701)))) (node (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 3154436111) (lf 9002984002601856041108) (lf 1085497268139327664)) (node (node (lf 7674638256168252850316) (lf 1966192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 139103322218715) (lf 17114833147)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 59930162520101) (lf 3293461)) (node (lf 1324083581899038726) (lf 1695823) (lf 132506789388457) (lf 3342667))) (node (node (node (lf 2617434119) (lf 139647641436176) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 53332287348821) (lf 2023651)) (node (node (lf 10182836931262867980292) (lf 126458870415456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12684992669) (lf 9298167940976811278492) (lf 1139548161054572732)) (node (lf 8191075032088930599054) (lf 963883583378350214) (lf 61029808365639) (lf 3260709)) (node (lf 89464347826477860678582308) (lf 8781650092566125265038) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 11342520455) (lf 109961766567966) (lf 11342520455) (lf 11342520455)) (lf 3959857203) (lf 123709622493385) (lf 16980549813)) (node (node (lf 47830836371463) (lf 138555109113976) (lf 47830836371463) (lf 47830836371463)) (lf 17114325167) (lf 140202833862875) (lf 8523817057)) (node (lf 1319069) (lf 128107132035209) (lf 1908841) (lf 3522863)) (node (lf 1044931881915941000) (lf 132506252353741) (lf 1957999) (lf 3375461))) (node (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (lf 134702859460773) (lf 104576584825608357357961242) (lf 2039929)) (node (lf 118757994446996) (lf 55531042086981) (lf 9371950412022486253726) (lf 3350935)) (node (lf 95119098552453) (lf 5436448837) (lf 57731139051561) (lf 3227973)) (node (lf 90673421238059478307602444) (lf 14698602707) (lf 1144046262788341934) (lf 3441009)))) (node (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122137102) (lf 103367511432038939215151174) (lf 1007699)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 33538661785629) (lf 123709890928845) (lf 17114816699)) (node (lf 121508719730837) (lf 56630687883271) (lf 13134568226422339960868) (lf 3244315)) (node (lf 127004935774343) (lf 7449731143) (lf 136905372803273) (lf 3391829))) (node (node (node (lf 11208302727) (lf 1277980) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 66526963769431) (lf 2056403)) (node (node (lf 117110136283283) (lf 139653010145376) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971869) (lf 53332690034775) (lf 115457101795695841518534718)) (node (lf 18144022470673) (lf 44535120453701) (lf 108203214755541699262988326) (lf 3211559)) (node (lf 89464347826477860678565896) (lf 53331750363153) (lf 13429788191944442740780) (lf 3318163))) (node (node (node (lf 11342520453) (lf 136350046027806) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 14564368585) (lf 2023543)) (node (lf 10671546503) (lf 12819341473) (lf 123710025162911) (lf 8389533793)) (node (lf 1319057) (lf 8560262138234951729288) (lf 57731273498665) (lf 3391797)) (node (lf 163831125229612) (lf 132505178546321) (lf 69826438291535) (lf 3506533))) (node (node (node (lf 9961593105863934074886) (lf 125356405981236) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1098981675319574676) (lf 1810525) (lf 136905708437720)) (node (lf 32437673631771) (lf 112713432342661) (lf 123709890961617) (lf 3547567)) (node (lf 125905424130181) (lf 5167947789) (lf 66527500509225) (lf 3227975)) (node (lf 12684992677) (lf 12544200349672429731908) (lf 7584194609) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237618c843d083d 0x237e18e84c1083d 0x238644a8561112d 0x238e02a805d001d) (w 0x9ee13d86330505 0x79a210c3eb0841 0x3a169c2d305ae 0x1f62472c05900c2)) (q (w 0x18b435c48e79032 0xacc13f46b98d76 0x19cc27584288d77 0x23ae41087a891d3) (w 0x14ca40bc819102d 0x1b0a296c52d0c5e 0xc3a299c6390c7e 0x10542e088ed8056))) (q (q (w 0x195434c86b30822 0xa3c08548ef87e6 0xdca085c121024a 0xa3e271812189b2) (w 0x1384478c4d706e5 0x106c318841291e7 0x195434b86b28827 0xfac21c84028837)) (q (w 0x2ec063800e91eb 0x23e6410881e91ef 0x23ee06d80df001d 0x10ae21586390861) (w 0x10c60678303082d 0x220c44385c110fd 0x23fe31a86b291fb 0xb540f349018cfe)))) (q (q (q (w 0x143c29d42d185a2 0x11a4233889e85ab 0x22ec23288a69207 0x1a5c35b49059206) (w 0x24260658414920f 0x221c2d2864b0d09 0x242e442887b10ca 0x24363d488210f39)) (q (w 0x236a200c41f0802 0x19fc31a866b0d6a 0x10061f58400921f 0x2446342862b0d05) (w 0x244e0b1814f10b5 0x245615a8657120d 0x10123e1c8210f85 0x10ec20f8917921a))) (q (q (w 0x1ff4314491987d6 0x193c33d47fd8e02 0x1fa43fd87ac9237 0x247e2d28910923b) (w 0x1e7a490c6230a39 0x167429449239032 0x13f43e187a8924b 0x1c06380875c8f87)) (q (w 0x19fa3e4c7cb0f91 0x201c3d049278c96 0x22ac23288be8f43 0x24ae34b86b49253) (w 0x2232484c65d1211 0x2462496c88b08be 0x55c41c49198cca 0x1c6638c80d8925f))))) (q (q (q (q (w 0x9fa498c59f1221 0x91c0f349338c76 0x21ec2348884926b 0x24e612882ea926f) (w 0x223249dc3db0a15 0x22b249ec8790196 0x1ae249fc8850196 0x1bcc38e49418b82)) (q (w 0x1c7632086b48de7 0x1bf439349438c66 0xa7c14c81de8dfb 0x1d443df87948533) (w 0x79a14fc1df06d6 0x1c9e15682b90bda 0x1a024a2c66f0cfd 0x94417149478b4a))) (q (q (w 0x252e195800e9293 0x183a4a6c62104e1 0x25462e0894f8bda 0x254e32b82b50d6d) (w 0x25560a782d905d1 0x1d4e0ef86f70ea5 0xb8a4abc3f10829 0xad40ba895985a6)) (q (w 0x2576312851c92b7 0xafe15f86570d6d 0xd824afc69b03cd 0x79a4b0c35f0706) (w 0x20643af496383f2 0x12bc2e386b88ebf 0x1e943e5876292cb 0x1e8a4b4c26f12cf)))) (q (q (q (w 0x10144b5c7dd0ff6 0x189c203496d8a3a 0x1f2c3d2496f84e2 0x25ce335867c92e3) (w 0x75a4bac16310f9 0x16bc35c497784a2 0x25ee491880492f3 0x25f624f849506e5)) (q (w 0x77a4bfc8210fc5 0x19ac33f49818ea2 0x261625388f29307 0x67e2c8819f03a9) (w 0xdca15fc4a9057d 0x142c1d784790712 0x8bc2fc49878a12 0x1a744c4c6c30d8e))) (q (q (w 0xf4c1b988f31317 0x5d40eb498d8792 0x374007498f848e 0x30c07e499181c6) (w 0x9440ea499382ae 0xaec17549958b46 0x201c40d499782ae 0x32405e800e9333)) (q (w 0x267603380fa9337 0x22324cfc329111d 0x3a4d0c88b0886 0x268205cc0c10172) (w 0x151c4cf84351236 0x10dc446499f8cda 0x268e06080fc9343 0x10d448d89a1133d)))))) (q (q (q (q (q (w 0x14ba4cfc5470cda 0x201c3c449a18602 0x269e34b86c2934b 0x14437d87890699) (w 0xb1c0ef46fb8f8e 0x200437542c5858a 0x26a6003874f0f13 0x174c0fe820303ad)) (q (w 0xabc15e81e69357 0x1c3c48792855f 0x20043c9478986d6 0x26be261841e935b) (w 0x20643c349b18cce 0x26d61a289b38f3e 0x146237ac6f70de9 0x1e7c3ec83ff0c46))) (q (q (w 0x5bc0db46f78df2 0x2cc20146f98ae2 0x15dc28e49b78912 0x16c444b49b982de) (w 0x172c1b949bb9126 0x26f630a860f074e 0x26fe30a81fd0c19 0x244431684250d85)) (q (w 0x18b433d49c18cfa 0x109636586c5084a 0x183630689bf0ba9 0x1e324e1c69f03cd) (w 0xadc168478d8f96 0x27160a582eb05d2 0x79c16882ab05c9 0xffa4e3c14b048e)))) (q (q (q (w 0x194433e49c985e6 0x1e863d0881a9397 0x1bb637686eb000d 0xd1e20489b3068d) (w 0x199c201890d135d 0x88417149af87d6 0x189c20149cd8452 0xe1c2ea49cf84de)) (q (w 0x21fa4e8c60f0c2a 0x222a4e9c87b05e6 0xc424eac89305e6 0x1bfc3a44311805a) (w 0x275e0ce81e68e93 0x27661de857d0699 0x77a37fc6ff0ec9 0x26d420447659352))) (q (q (w 0x23242b783bd05e6 0x77a4d4c8ab11aa 0x1e4c1b5474f8e9e 0x276e15481e6936b) (w 0xd124eec7fb0ff1 0x1e1a2b7c2f30ade 0x7fc13f49df91ce 0x1e2e3fd878a93c3)) (q (w 0x278e1de83c3105d 0x1a4f2c5cf0a55 0x1b12372c6e70dca 0xb400746e78d2e) (w 0x2cc24489ae93cf 0x246e230891a93d3 0x19f24f5c4ad0829 0x27be2a389ed8cda))))) (q (q (q (q (w 0x27bc4f8c64b1135 0x27ce026834c93df 0x1a024fac469066d 0x1a407e49f788d2) (w 0x27ee328868093f3 0x4ec09c80db0211 0x276e15889da8273 0x26a2457c6d3115d)) (q (w 0x1b4c44488510166 0xaac45789a9890e 0xc544d449fd862a 0x79c15b88af915e) (w 0x271c16d49a993fa 0x48c17582e50522 0x26a445780b902ae 0xe9c25886c30c1a))) (q (q (w 0xcdc1b68371075e 0x18b4326845508d2 0x272c48d867d0d06 0x151c024866d0342) (w 0x1a844cf84f90a92 0x1b7c46a40b993de 0x27d433d44b18da6 0x1b14365862d075e)) (q (w 0x18542584425884a 0x11542348337074e 0x12411484251222 0x151c2a480b90442) (w 0x244205cc9ef0cda 0x12c645f842588ce 0x11a436183af066d 0x19f434189c10c5a)))) (q (q (q (w 0x151c33680490962 0x105a05cc0b90a92 0x20843eb44b187e2 0x9bc312851a8a8f) (w 0x18541c3860e8a93 0x3340fc81888c1b 0xacc13f827d05d6 0x26ec30040cd82ba)) (q (w 0xd6c15a83b91136 0xa4016802104fe 0x226a341c8970312 0x225c15a88af8da2) (w 0xb8c0aa82da9237 0x7e40f081e305d6 0x246c13e8683133f 0x622341c89d0fee))) (q (q (w 0x1fde13f8029133e 0x246e21186230a75 0xba4172824313b5 0x26a624888f4933f) (w 0x128433f86390821 0x148c13e445988b2 0x18d431d89c18d6a 0x271e32889110cfe)) (q (w 0x1ad417285cf05a5 0xb4a4f7c697056a 0x27d617282eb0496 0x9f24a2c44f1289) (w 0x7f435a864103f2 0x1fdc0c182d093fb 0xd324ffc27d05ca 0x12442014a018782))))))) (q (q (q (q (q (q (w 0x3fc080829e9407 0x2816403882281ff 0x281e33685870cf9 0xd3a504c65110f1) (w 0x19444a249b39366 0x26664cc87da9417 0x10a2506c4db0851 0x9ea507c3f709aa)) (q (w 0x100a0fcc2eb03f2 0x79a508c421121a 0x1b1a509c2ab056e 0x24742114a1589ca) (w 0x62413e491d8a82 0xbaa50bc1e304ba 0x1fdc13e4a1982ba 0x177c2f0829e8fef))) (q (q (w 0x17862c686808bbf 0x108a50dc03f01f5 0x10e447a890d921a 0x28761f586690632) (w 0xa024a6c94d0d5d 0x287e06380fd0042 0xb44510c24505d1 0x5544ff82b113b6)) (q (w 0xd2c0d6853e93ff 0x1f6440c87870fca 0x143c17984391372 0x12444b741ad8cd2) (w 0x142a4b7c0b30546 0x4e2511c4a507a6 0xb441748225051e 0x11da09cc1e702c6)))) (q (q (q (w 0x1e8435742258202 0x266428d47a1880e 0x26662dc816b0d5e 0x101c00a813f00e1) (w 0x1c8c3ce811b022e 0x1c64b58518802b 0xa641b58101022d 0x1efc40087510f26)) (q (w 0x1c09f86f10dd6 0x2394033809d105a 0xbb417b82f906b6 0x20fc1f580b3080e) (w 0x12842548855111a 0x1424285828f08fe 0x180443c81930772 0x1c9434187a30a7a))) (q (q (w 0x201c3fd87e50fea 0x1f643ed87dd1032 0x1764449850f034a 0x58c511889d112e) (w 0x46e15a87f6813b 0x5bc287809d0a35 0x224c0d2811b10f2 0x9c4380881e813b)) (q (w 0xb1434882570d7e 0x208400a429983be 0x1a3c08082250f62 0x1efc382879506d6) (w 0xa643a58751101e 0xfac059885509a2 0x128424b888d0272 0x79c480820d08fe))))) (q (q (q (q (w 0xaec15685d1107e 0x18ac23382970572 0x223c335889d0cbe 0x16bc35a40158cde) (w 0x16cc2da80150273 0x223c32f8635013a 0x227444b85d90cde 0x5bc23381631446)) (q (w 0x18ec335811b10f2 0x226c44981a50c56 0x16642cf88970da2 0xc7418c831f1116) (w 0x155c18a889d111e 0x276337866b084a 0x215421c84d10801 0x27fc24889d51116))) (q (q (w 0x225c055893d0b3e 0x226c0c486d10502 0x33408d82b1107e 0x69443c8a1f0fee) (w 0x145444e816308ce 0x95c11285de819b 0x1abc13885b70c4e 0x206c3d987610a76)) (q (w 0x206440387fb0fca 0x143c3ec87db0fba 0x2084391411b8d12 0x40411281170f62) (w 0xb1435f422587de 0x1efc40387511046 0xdac29d87950fce 0xa1c09f82250bbe)))) (q (q (q (w 0x93412982c1105a 0xf3428483b30c26 0x127c24a8373072e 0x16bc2db82ed0822) (w 0x266408d851b0a3a 0x1a840b782610a1e 0x134408682970d12 0x10541eb88ec8533)) (q (w 0x18e4315850b0822 0x105c011830e858b 0xfbe31c862b01fa 0x11fc08f8299107d) (w 0xf34284828f10aa 0x2ac24f849506e6 0x1afc50287e68533 0x146c2db85df0a76))) (q (q (w 0xa1c09f811b044a 0xa8c16d882d1332 0x20fc161822304a6 0xa6425182e505d6) (w 0xa3c42a83ef0156 0xdcc1e68509097a 0xb1423f849f092a 0x167c44581ad111a)) (q (w 0x155c34486d1112e 0x227431c816308ce 0x3340b7850f0a2a 0x197c335866f111e) (w 0xb1208dc62b0c76 0x222c0d6888d0942 0x19bc44785570b3e 0xe5c1b942258a2a)))))) (q (q (q (q (q (w 0x1ad44808015092e 0x146c2d785b30b6a 0x14ec3f188210fae 0x225c2d485d91446) (w 0x5bc08d889b044a 0x69428a850f019a 0x58c23384250aae 0x197c31d86350c56)) (q (w 0x223c335889d013a 0x12f428440158cde 0x1eac1a6841f0772 0x3ec40c804d0f0e) (w 0x287447a80d30f3e 0x33621c83eb0166 0x33443c82b5138d 0x1284254888d107e))) (q (q (w 0x22bc23f816308ce 0x19bc447865f0aae 0x164c44b85991116 0x107a066c66b113a) (w 0x1fec1f584390f5a 0x180422c87f9111a 0x226c48085af0a42 0x142c25e83b90da2)) (q (w 0x225c2ec80cd0a0a 0x224c2cc85931116 0x155c44e888f002a 0x18ac0b18467084a) (w 0x274337866b0cbe 0xbac12682d0802b 0x1fec3f4409d85ca 0x46e2488a1c819b)))) (q (q (q (w 0x19fa143c3cd0a11 0xfbe233828f9412 0x14220d6c3190359 0xdcc200c3cd09b6) (w 0xf5c253850a8947 0x135424c85048b67 0x223c2d984a30d07 0x1d844b781ad107e)) (q (w 0x26e43ee87fb0f46 0x224c0b182f302de 0x69419e85a90aae 0x128c28788928947) (w 0x193432583ef1136 0x22341f7c4670cfe 0x5433f864f084a 0x167c44544a388ce))) (q (q (w 0x109c19d45b3912e 0xdb417f800906b6 0x29c08f84b901a2 0x142c07d80fd08f2) (w 0x47e1ee80670a12 0x253217fc0611345 0x1d8441f82a30166 0x201c3fd84a71036)) (q (w 0x1f6c3ee88f308fe 0x263428d85090a16 0x1b4444e887902de 0x27c4449850f0b62) (w 0x17ec33f86510c9a 0x16a4446846702c6 0x193c25185b30bf6 0x119c00a867f0c9a))))) (q (q (q (q (w 0x22540d284250aae 0x175c18a8554802b 0x6e43008349031e 0x142a0dcc0510782) (w 0x1b0a1a4c509130a 0xf6430088f30bae 0x1b4444e83490772 0x25bc41f81b9105a)) (q (w 0x1e1c3fa87a30ec2 0x1f7440c87fb0e8e 0x27544dd851f0fb2 0x5bc44688971116) (w 0x58c4f888791126 0x16342c185870aae 0x193c317862d1222 0x19b4233867f0ca2))) (q (q (w 0x1e8c3b0896e8373 0x128e3fd87dc8693 0x16ce07d801f01ed 0x238a348c5871221) (w 0x58407d80f70176 0x560dc80148dd7 0xb440dcc22105d1 0xb42380c2b113b6)) (q (w 0x1c1617282eb0496 0xb4412180850461 0x1c1415889db0e02 0x276c12582ea810b) (w 0x8c64cf82d705a6 0x1c0635b864104fd 0xffc202847f0156 0x190409c851e8e47)))) (q (q (q (w 0x4e6141827f02ce 0x1744392c1fd05d5 0x1adc1c785010e8f 0x1d8c13845018d6a) (w 0x1e944dc87cb0c4a 0x2cc3fd83ff0fba 0x5bc17983490922 0x1e4e47588028ea3)) (q (w 0x228a3cfc97b0805 0x6823d2c57f0ad2 0x93416947b3808a 0x1b3c36d889d112e) (w 0x1a5c12685008f97 0x140617582d313de 0x1ea23ecc5c10d69 0xbcc211851d0a8e))) (q (q (w 0xbaa2a3c50f0632 0x1ea616982b10f96 0x1ea43e5c6cf1139 0x20c04a47db82c6) (w 0x13fc03e825506e6 0x23dc2e685c1092e 0x1ad435b80c701de 0x974149827f0fee)) (q (w 0x140411189fd03ce 0x1f6c44d82b505d6 0x88c4b140ef82c6 0xa0c12e82eb09ff) (w 0xacc061828384fe 0x3be0b181a501de 0x14060b189db05c9 0x226a3edc16305d1)))))))) (q (q (q (q (q (q (q (w 0x1b6c17287e7856a 0x1f6c2808245112e 0x3be44c816301de 0x252280c0cb082d) (w 0x10c2e08255079e 0x23dc0c4837300fa 0x125c11181fd01ce 0xb94141827d094a)) (q (w 0xafc35b86b505d6 0x1f2a021c163056a 0x1b6c44b409585a6 0x17043758254857f) (w 0xa4c50b80430d6a 0x88c4fe81e704ba 0xb9414182eb018e 0x6940b1889b056a))) (q (q (w 0x2262021c01501de 0x191413e40ef802a 0x191414042938c5e 0xfc428047f58c5e) (w 0xe3c2ea47f78cba 0x1aa3fcc6130a16 0x8bc3fc83e107b6 0x1b12403c24505d2)) (q (w 0xe1c285481b844e 0x16541ed8614903f 0x184c1c9807c9047 0x208c03583e1012e) (w 0x914174822d045e 0x1bd637a80069047 0x45c08e806d01fd 0x135421540ff827e)))) (q (q (q (w 0xba41178612822f 0x1441a748ed848a 0x276a47bc9d511e7 0x240617282e9048a) (w 0x1b6c44e88970f52 0x3bc3d4c1630d9e 0x10c32b889a81df 0x15d4461404381de)) (q (w 0x8f441b40ef8af6 0x226241bc8e311aa 0x251444c48e38ca2 0x2c4118806929b) (w 0xad44ed82d101ca 0x253401e82b10566 0x58c07e82eb05d2 0x8f441a480791c6))) (q (q (w 0x20d6248883e9047 0x2274471c6d1112d 0x6941198807129b 0x14940c448078086) (w 0xba4169880692c7 0x8cc0b182eb0562 0x46c44548078086 0xacc2cf888f107e)) (q (w 0x34c119816305d6 0x22544a6888d1222 0x251433f866b0cda 0x2ac06582791132) (w 0x8cc0b182eb100e 0xc641a3411b8086 0x275444584910872 0x164c2cf888f107e))))) (q (q (q (q (w 0x8bc3fc83b9111a 0xacc15a82e913b6 0x251406580ab0562 0xbac13c89110b26) (w 0x281c44a823302c6 0x3dc13c81b31132 0x8cc0b182eb0236 0x1bac41141b38086)) (q (w 0x238c41b434791a2 0x6cc1a3867f0cd6 0x3dc07d80bb04f2 0x8cc0b182eb0236) (w 0xbac15a889b0086 0x46e021823302c6 0x46e08d84671131 0x58c17587a90fcd))) (q (q (w 0x10e021811b0466 0xa0208dc50f0a79 0x2407241b393c2 0x143c29f42798016) (w 0x1bae3348319068f 0x199c2ec83191239 0x1fe64e186c48f53 0xa0420b83010311)) (q (w 0x55416882e8900f 0x10ec1f58a0282ab 0x20de11389c29047 0x79a48ec4bd0a09) (w 0x280a4a6c2b9055a 0x794160496f8166 0xfac508497b83c2 0x26360118416930b)))) (q (q (q (w 0x18e431580c901fa 0x268e18c841e9333 0x1caa4f0c0511401 0xa1444c472b8ee6) (w 0x8b44a649ff90f2 0xf7408f80991403 0xbac174858d00ce 0x25f208fc4671222)) (q (w 0x142c2848099076a 0x21e21dac06707ba 0xa6420b4a058086 0xb14176889d1136) (w 0x26e431c866b044a 0x208432787d70cfe 0x1bac0d687e3111a 0x167c44586690632))) (q (q (w 0x224c34888950a1e 0x10c4ff89110b26 0xfbc327888c835b 0x6b4447866f128a) (w 0x1a442cf88951116 0x8cc17581ab036a 0x119c4888163002a 0xb4a0d6c04313fe)) (q (w 0x20fc44e8225856e 0x193444987510da2 0xa6614b89ff13e2 0x23d420f847f1239) (w 0x1fec055879d0f5a 0x1f8c3f480f71042 0xc643d4854101a6 0x19b444e88950bb2)))))) (q (q (q (q (q (w 0xa6433f865f0cd6 0xfac08f888b0872 0x6ac0da846707f6 0x58c11982eb05d2) (w 0x6b444b823d105a 0x281402189ff002a 0x116429086b28357 0x16a4457864f0942)) (q (w 0x18d4335866d113a 0x223432783b50cfe 0x119c48881a50356 0x8f441681630466) (w 0x27fc00a81ad112e 0x20fa0d5ca050086 0x1fec1698349056e 0x147c36887dd113a))) (q (q (w 0x26ec446811f13aa 0x27c4326864f1126 0x20b40d5888f128a 0xbac0d68897047a) (w 0x6bc0da816305d2 0x27fc50280150466 0x118c49840158086 0x1b1c2f689c28087)) (q (w 0x26b43bb411f8d96 0x22920d5c2fb06d6 0xbaa0d6c57f0af6 0x14c20d7c2b1049a) (w 0xb920dac6b30c7a 0x236a141c2b50506 0x1b2a14cc6db0daa 0x231a162c6c90c6a)))) (q (q (q (w 0x3921dac8a905e6 0x8040c443ef84be 0x112c3fb4459804a 0x1a4606186ba8a43) (w 0x26820cfc05b033d 0x194c4f246bb8cb2 0x140632e85008d93 0x2372365c55d0dd5)) (q (w 0x19a446f46eb8cd2 0x6d632981b48f53 0x242a3eec2bd13f9 0x194434247e3920a) (w 0x1fa621b89ae8d0b 0x212382c1530e09 0x194c4f7408582a6 0x1c8e32b87228fef))) (q (q (w 0x151a09cc6570271 0x1bc400345478cd2 0x1ba637480068de3 0x77a003c6ef000d) (w 0x1d340ef46ef8e96 0x7de3aa81f683bf 0x96a10fc757043d 0x1d6c12d474b8eb2)) (q (w 0x1d363c7836a84b7 0xdaa3aac79106d5 0x1e5c1b547578f2a 0x11de3d8847686d7) (w 0x14423acc7d10a21 0x1f4c288475b8faa 0x14463e785108f1f 0x1a52314c7ff0c51))))) (q (q (q (q (w 0x204c34a4791902a 0x11de41084768d2b 0x1ca2314c8190c51 0x1dcc38747298ee6) (w 0x7de3b981f68e1f 0x1daa10fc773043d 0x203c39e476b901e 0x1bbe40786ee8e7b)) (q (w 0x14423a6c80f0e99 0x20443994511901e 0x1ba640886e88e67 0x1d520efc81103bd) (w 0x200438947559022 0x1cd640087348e27 0x1dda3a0c8010e81 0x20043bf47739002))) (q (q (w 0x1d6640087588eef 0x1de239bc7f10e6d 0x1fc438447798fe2 0x1dfe3f887808e13) (w 0x1c5a003c7f1000d 0x1efc3bd47178f7e 0x1bc63df86f08ef7 0x1dba3abc7bf0ead)) (q (w 0x1dc4386476f8ee2 0x1cee3b8873a8e1b 0x1d12390c7710e41 0x1dc439747458ee2) (w 0x1dc632b87dc8e5f 0x23ba3c0c43713d1 0xa8c3a8479586de 0x151e2ae85468ea3)))) (q (q (q (w 0x147a2a4c16f0a91 0x2574135479782de 0x15d445047b182de 0x840c447bf8afe) (w 0x1ec23e7c2810366 0x1ada3afc75f11ce 0xa023d8c5d1040e 0xd823e8c17d04be)) (q (w 0x183a3e9c3db0b46 0x1d5a3eac58b0bce 0xa023eec4cf0996 0x15b443f47f182f6) (w 0x15b446a47fb9106 0x15b444b47ff9192 0x15cc46448019126 0x15e4450480f9156))) (q (q (w 0x15cc44548118ada 0x15b446948139126 0x10ec2104815918e 0x15b446544218cca) (w 0x1ec435948198ab6 0x7ee0fd88368f63 0x2086111822d0125 0x97441bc02904f9)) (q (w 0x88c0f388dd942e 0xa0c17582e50ee2 0x9ec22c812491bf 0xe3c10185d088b3) (w 0x1ad435b827d11df 0x257a47ac6350c76 0x242e35c86b703fa 0x19bc32784490cfd))))))) (q (q (q (q (q (q (w 0x64c0ca87648893 0x247634b86c68ecb 0x237e15a865711bd 0x9fc01482030311) (w 0x1ae435b864104fa 0x97446e827e92bb 0x92c12181e691bb 0x20fa125c82d0487)) (q (w 0x24720adc82d02b6 0x11fc4bc495f8ce6 0xb340ee82ce92f3 0x227416c8854859b) (w 0x13b416c895e859f 0xe361c6807c9343 0x23a24d6c38f0d6d 0x197421849af8646))) (q (q (w 0x26ee00c851e8863 0x1bda4f2c1ef0b79 0x14fa37bc5b705ee 0x83c08d49e98072) (w 0x128c40449ef8426 0x198c28786790a36 0xad4159884e93e3 0xdc4f449fd85c6)) (q (w 0x28162f3861493d3 0x26ea503c50f0a31 0xe0428f417182e2 0x179c16249bb86f6) (w 0xd1e33183469423 0x62250bc5af0d65 0xe2425b4a1f8b92 0x17244954a25882e)))) (q (q (q (w 0x201a15ec657057a 0x197412f80bf0366 0xfb41ff48078862 0x289e169811e87db) (w 0x7b428d861d0d5d 0x205c47381ef03d6 0x91416987f883df 0x1a641b947f9849a)) (q (w 0xf2c1ea83729453 0x105c1c4830e87ab 0x2c05f8a2b882a 0x28be34d86b4945b) (w 0x276a518c4ab06e5 0x1c14042899f045e 0x9140f3408582a6 0xaf41694153849a))) (q (q (w 0x28d632082809467 0x276c16985f30589 0x23bc35a4a378562 0xc4c1af4a398c82) (w 0x8ac0d04a3b92c2 0xf9a51ec5510a96 0x9fa51fc36112c2 0x26b44954837906e)) (q (w 0x29061fc800e935b 0x106a521c5ed0d89 0x9f2522c5c70956 0x18ec35a8837143e) (w 0x16dc28c48378c6a 0xe2c18742f185e2 0x287e27384288b6f 0x1af42a580b90a99))))) (q (q (q (q (w 0xec419c40b98cd6 0x115433f45438a86 0xdbc25a4a478cde 0x117449844b58976) (w 0x26400e807c88bb 0xf24284401d812e 0xdca498c4e30977 0x193c20b4a49892e)) (q (w 0x293602c800e9497 0x293e07b80fb0176 0x18603080c701f9 0xac40fc4a4f949e) (w 0x195c14141f985a6 0x23ac25e841e8507 0x294e2e086b294a3 0x2956068800d00d5))) (q (q (w 0x295e2d980f701f6 0x1e8630e86230f41 0x1f7c52cc971080d 0x1e8435785190c3e) (w 0x19c42f387f894b7 0x297e020833894bb 0x260a530c3d706e5 0x21c2531c4670c9a)) (q (w 0x24aa532c86d0ada 0x17b44a682e30c0a 0x17407e4a678dce 0x10b41d7833894d3) (w 0x29ae33783f9085e 0x1540a680df01f5 0x29be16982e494db 0x159c4374a71835e)))) (q (q (q (w 0x20dc47a4a7390d2 0x258e0168962906f 0x29d607b803d01f9 0xbea53bc7f50a5d) (w 0x9fa53cc6e50eea 0x15e44384a7b8cba 0x29fe2c9867c94fb 0x17e2540c3f1085d)) (q (w 0x28cc5334a838766 0x2a1e1dc8612950b 0x2a2615d84ad120d 0x2a2e33685830cf9) (w 0x29fa546c60b05c5 0x23fe32685c111fe 0x258a2f0c4530bc1 0xbcc4b649638366))) (q (q (w 0x115c1808410951f 0x23ac4bf891a88af 0x1e163c2834c9237 0x1022548c0710809) (w 0x146a549c44305e6 0x142254ac50f0ab2 0x2a662268a9787b6 0x11ce23784730805)) (q (w 0xbac172829109fd 0x104401584149537 0x141254fc64f153b 0x97c4f34aa182c6) (w 0xb124f3c27b04fe 0x116c4844aa38bda 0x2a9e1f08506954b 0x19c42f883250a95)))))) (q (q (q (q (q (w 0x2aa60be827a864b 0x2aae33885e70d85 0xb1203bc0770215 0x2ab62f5810b89c2) (w 0x61a3e8c65b0fa1 0xaec35c4aaf8406 0x2ace12889969563 0x1ada55ac25112a9)) (q (w 0x2ae63298ab78576 0x24aa54dca9b04f5 0xc0420b4abb8b82 0x17ac27782c4957b) (w 0x1a5c15c86b489df 0x142255fc5cf0ca6 0xebc2174ac1879e 0x58c07b4ac3885a))) (q (q (w 0xe2420b4ac588ce 0x289420a4ac7882a 0x2b260ab80f6944b 0x19ea565c65104fd) (w 0x10b2566c66d0b0e 0xdca567c429008e 0x10bc21583a907ee 0x19bc229836112c2)) (q (w 0x262201fc03f008a 0x11a44a343618cd6 0x251e02b81d488a7 0x27aa4b0c6591579) (w 0x294a4f5c655018a 0x207c35c4abd8ca6 0x32c1808412903f 0x73c11482e895a3)))) (q (q (q (w 0x28be2e08a2e95a7 0x19e256ac2230c25 0xfd44b04ad78876 0x2b6e0b1828295b3) (w 0x2a2256ec6530fb1 0xeac1624a898caa 0x18fc3594adf8752 0x19541c183870822)) (q (w 0x2b860b185088707 0x1ff2571c15109ed 0xfdc56746898d12 0x2b9e2c7868095cb) (w 0x19bc51e803f0aa1 0x185201fc58d0652 0x6942d545518796 0x1641d4835a947b))) (q (q (w 0x10a2574c0e30856 0x12dc1b884790672 0x2b7c3094aeb958e 0x55c061812295db) (w 0x2b4622f8ad08247 0x255e065844b12ad 0x10b253fc64d14fd 0x2abc2944aef87ee)) (q (w 0x2abe31886430a5e 0x2b62578c3db06c5 0x1a5c5294ad9817a 0x118433f4a538ca6) (w 0x11fc50b4af38c9e 0x99c3144a178a32 0x2bde325867c95eb 0xa0257cc4a10835))))) (q (q (q (q (w 0x3e257dc0cb0cba 0x2bda57ec0230056 0x2ec1404aff8b0e 0x3ea580c65b02fa) (w 0x2c162328b0380d2 0x2902583c201030d 0x19d4215842d066a 0x5f412e827c866b)) (q (w 0x10b611f893484fb 0x24d60ce824103a9 0x19b4234864b0d01 0xac20783128d03) (w 0x2906338854a881f 0x1b2c18c81a90695 0xe04237836a9613 0x179c33885529617))) (q (q (w 0x61e0168186961b 0x14ec29f8219032d 0x2bc05a86f48a7f 0xa461488108961f) (w 0x2c461e483d306e5 0x2c4e2b385791195 0x7e014801f0399 0x287e33983f7143d)) (q (w 0x105a09bc291026d 0x18e43158461017a 0x18f415d86b48523 0xe641904b158c5e) (w 0x151e1f58546962f 0x260a58cc5b10a35 0x33c3f84b1b88ce 0x117c21840cf8cba)))) (q (q (q (w 0x1fc632382808863 0x2c7625285d10d69 0x1b9a58fc14f05c9 0x2c8e2f38b218ce2) (w 0x201a592c651148d 0xaa413e480787ea 0xb4c5104b278cb6 0x288653881af13b6)) (q (w 0x24ea2a8c5eb0aa1 0x8242e8493b88ca 0x11944fc42098726 0x27e64b589c88727) (w 0x142a538c4a90d6d 0x18bc05c4b298752 0x2e62c385e70cfa 0x3f2595c15f05d5))) (q (q (w 0xa5c4bc4b2d80be 0x2cbe016830c92f3 0x259240fc4a5103d 0xe2420749658576) (w 0x2cc6325892a881f 0x2b62599c66b124d 0x19744ab4ad988be 0x272e33589ca92af)) (q (w 0xd1a05cc6710171 0x199456b43478ab6 0x178633685e095af 0xe0a22bc65908ad) (w 0x19ac3634383870a 0x28be3298a2e966b 0x48a49ac58b1269 0x163434041238566))))))))) (q (q (q (q (q (q (q (q (w 0x9f632d827c8d03 0x27c23cac49b0f29 0x197451649f18ab6 0x29ae0068a6a945b) (w 0x151a4d6c6971359 0x18ac47a45478872 0x2cde1e68a6091eb 0x261241bc62b106d)) (q (w 0x195c4ae49858cca 0x2b4e11f8ad292bb 0x13d248dc6691235 0x154a279c4f306e2) (w 0x2c0227ac54f0c6e 0xfd4516454f84be 0x1bde24686f68aa7 0x2a124c2c43b1309))) (q (q (w 0xac51d4a2d8cae 0x15d44604a3b86be 0x5bc28e4a858ad2 0x1e945394b018a1e) (w 0x29ce57a84048f4b 0x49635c82090249 0x9ca104c9b307fd 0x11fc14b840312ce)) (q (w 0x2bda4d9c6b30d6a 0x2c2428e4af58b42 0x25fc3c584a31613 0xfac4e4879d0f46) (w 0x1ae259cc50f0872 0x258c57d4b3b8716 0x19fc31c863b0a02 0x2cba4b1c4610196)))) (q (q (q (w 0x23fc294852b0712 0x149418748ff8b82 0x19742808ac7005a 0x15c00745018196) (w 0x234c36788d48a4b 0x1b5c46442998532 0x12a40924b2f916a 0x55c46388b50576)) (q (w 0x2cf62fd86db0dc2 0x21da59fc15d0a15 0x240684b418aea 0x1eec2694b43801a) (w 0x108a5a3c755168b 0x10ca5a4c6690632 0xffa5a5c67307ee 0x29e45a6c36b0902))) (q (q (w 0x8642f24b4f8dea 0x1b9438880b696a3 0x2d560f5817296a7 0x3da534c0c714d1) (w 0x2b5a5abc0dd0176 0x3f2210c4210f26 0x2baa3c9c45b02c6 0x9e40e689db033a)) (q (w 0x2a7407c814f05c2 0x17c004865d01fa 0x9ec15982b50c76 0x191c21880cb02f6) (w 0xe4403d4aeb819e 0x22ca017c40d005e 0x224a03dc8b10da6 0xd143c687eb0d96))))) (q (q (q (q (w 0x1b4c455440d8632 0x1b4c46747eb9152 0x1ec3f5840d119a 0x1b142d386130772) (w 0x155c0c7819d0456 0xc2c18485d513b6 0x75c017841905da 0x57c16f82e1039a)) (q (w 0x190431d805f0cba 0x9ec15982b50562 0x191c21880cb02f6 0x11842258435019e) (w 0x1ee21682e8805f 0x33c13c82d104ba 0x3cc0bd827b0562 0x2bac2258891005e))) (q (q (w 0x1062017c0cb00be 0xc3c20c40cf896e 0x1b3c37088d48613 0x131c26288b28617) (w 0x21642618862881b 0x1b84469440d881a 0xc2e44c830b0863 0x2292263c6df11ad)) (q (w 0x1fae40888c30ae6 0xad4408c6dd1135 0x11e418448599132 0x2162184c4f106de) (w 0xc3c067485988c2 0x22c64a3800e819f 0x254c459c49b1461 0x155400783330616)))) (q (q (q (w 0xb4c07881d50b4e 0x8fc17182eb045e 0x2aa4230845f139a 0x97c32286410c76) (w 0x9ec0ba865d04fe 0x97401781e70196 0x9ec0ba865d04fe 0x33a078c0cb10b2)) (q (w 0x2272067c36d06e2 0xcce44c830b8dae 0x3c412882e305a6 0x32c42c827b02ea) (w 0x13c2078c89108c2 0x1b1436383f30bea 0x47c2d345f58c92 0xc2208fc2b1146e))) (q (q (w 0x190c2fa40cf819e 0x197408f80cf0c7e 0x33e4ed82b3056a 0x3a08fc19b0399) (w 0x18e428040db81b6 0x7540e68af3123e 0x114c44c430985c2 0x191c5638417061e)) (q (w 0x1974554827f0c76 0xc2444c44538196 0x32c0e281c901fa 0xc2601780f108a6) (w 0x3f22d3c02f1161 0x154a2fac2e1038e 0x5f40ea85a700d2 0x169e06580f10bea)))))) (q (q (q (q (q (w 0x27441b8833b147d 0x374115819d144a 0x3c0f383f50aa6 0x3e40af8045033b) (w 0x17d42d381c301fa 0x32c32e817d0612 0xacc15482b50562 0xc2601780f108a6)) (q (w 0x15c216811f03cd 0xa0408fc25f001e 0x114c15882a90612 0x3c401780cb0cba) (w 0xac4154811e8613 0x32c32e827b0502 0xaa40ce411f805e 0x5f4017865d056a))) (q (q (w 0x264c0e281c102ea 0x3e402280fd02be 0x3c4065811f0386 0x279c29083ee833b) (w 0x53c022819d04fe 0x19740e180fd01f2 0x67608f80f10196 0x10b417182d30531)) (q (w 0xc3c4ca825d02ea 0x15c0ce8ac702fa 0x3c43238417001e 0x47c017827f04be) (w 0x1ad4184865d0196 0xc3c02b89950ba2 0x97c5638417001e 0x197413f86410c8e)))) (q (q (q (w 0x5f4078802f0196 0x7060ce811f02ea 0x236a0e1c6dd0861 0x18e436b86dd019e) (w 0x38c0e189950a02 0x9d433b8891005e 0x53c0be8309056a 0x72407c80fd05be)) (q (w 0x47c0ce81c10b4e 0x70a067c0f10196 0x33c0078553132a 0x70415a85a70392) (w 0xc2408f817d033a 0xbe01780f11122 0x33e41481451071 0x33c0a08143104d))) (q (q (w 0xf0c1df88a4819f 0x47e594850481e3 0x51633984dd0865 0x6761e484e10a0d) (w 0x154a0e0c2d91429 0x10aa05fc0bf0fa2 0x283a01ec03d0082 0xc820e2c6750652)) (q (w 0x2c0c43342758f06 0x1aca184c465002a 0x13c2194c7b10b9e 0x19b444a43c388f2) (w 0x224c2ad889487eb 0x1bc43a181968863 0x4c20cbc09f13d2 0xdf42de445380fe))))) (q (q (q (q (w 0x5bc2878b010a36 0x154e37287028a03 0x19f42d3c66b1139 0x191622789268beb) (w 0x233a324c50f151d 0x2862414c66b0cda 0x145c3d048599426 0x1bfc3fe851784e2)) (q (w 0x1e8620387a70f3a 0x185a28bc6250a2d 0x2cea458c3db0b82 0x1a6425948cd8712) (w 0x9ba46bc6b50d72 0x1c9c37348db82de 0x75401081ce9327 0x1b9c31586b2932b))) (q (q (w 0x198c46749cd8d2e 0x114428546618cc2 0x275c27a466382c6 0x90c03a8092942b) (w 0x2c3c3ad407580ba 0x1c6250cc3190636 0x27c5a947198dd2 0x130425f89b4944b)) (q (w 0x2b41778788897f 0x110441183ff0162 0x110618d831707d6 0xc34011802b01f9) (w 0x130622f84128057 0x201437f8923139d 0x1e7c33c49cf901a 0x28c62c0854c8f3f)))) (q (q (q (w 0x1dde4da87770641 0x29e07d80a701f9 0x1b1251bc66b0d89 0x1bd413a4a3f8ce2) (w 0x14ac0c3852884eb 0x2aa600a8866951f 0xcea50dc0451435 0x7d428d4aeb808e)) (q (w 0xbcc5804b0383e2 0x154e2a980529653 0x9ca59dc56b1671 0x277c1a24b5982ce) (w 0x31407b49df8a32 0x3842d9833496b7 0x15407d40e182a2 0x143c0b78b1896bb))) (q (q (w 0x2d7e12b826a9633 0xfb6179848107d9 0x2d860ca831f068d 0x184a5b1c2c30589) (w 0x1441a643e187c2 0x2d9e033809896cb 0x24825adc15716b5 0xec0de492185e6)) (q (w 0x28925b4c3210066 0x1994210841f0072 0x200c475843b07d6 0xe742114b6b95ae) (w 0xa2e145847696db 0x46c1a3839f0bc5 0x1fcc4f289f1034e 0x2d320d3c9ef0fde))))))) (q (q (q (q (q (q (w 0x269a1a3c77d05f6 0x2a9a1cfc5e70ce2 0xfb4190447789ca 0xffa1f6c78306d6) (w 0xa2c12d44e585ee 0x1a2c3fe828b8c42 0x27be483889c8bc7 0x6625a6c657056a)) (q (w 0x2dbe0dd81bf041e 0x25725b8c03b0375 0x76c12d495d856a 0x7640cc4b7382e6) (w 0x2dbc5aa8173037a 0x1a5634a87fc96eb 0x1bc439f873916e9 0x2d3444d4b778dd2))) (q (q (w 0x6ec5aa81bc969b 0x4c1a08a7896f3 0x2df610c81bc96f7 0xe8c39f853b16dd) (w 0x6fc107829f03be 0xf6c1ac41df8376 0x225c44a84650b12 0x1194527458993aa)) (q (w 0x22440b1895d076a 0xed628a842101a6 0x47c36a88f11111 0x24ec5508a231106) (w 0x274c443897508ca 0xed628a83b510fa 0x116606182b308b1 0x1162527c163107e)))) (q (q (q (w 0x2dfe422845982ae 0xf4c4784a4f949e 0x6760ce850b0a0a 0x274c4ba888908ca) (w 0x208c3678a4f10fa 0x1454201847f076a 0x2b5c4028923080a 0x1ff21dac43b07d6)) (q (w 0x1d045ba4a4f8a6e 0x2e063a689b50e62 0x1d6c398874516e9 0x11c45c047458a22) (w 0x2ddc05287450ffa 0xbd418b87889703 0x1cec29c8b789707 0x294238877d0ffa))) (q (q (w 0xdec53c81ab05f6 0x24ec4414b858072 0x2e1e43e887b12ea 0x1afc36a82c313fa) (w 0x11fc33284710906 0x58c3f382ea8587 0x27f615a89408fcf 0x1f9c45a88bd1172)) (q (w 0x6fc11986d5170e 0x1d245c2801b8036 0xc64210847f101a 0x200c475841f063a) (w 0xfac332843b15ae 0x76c0ec82c88fcf 0x1afc11981b702e6 0x1cec29c85370586))))) (q (q (q (q (w 0x1dd43be87fd0ed6 0xbec05280d508e2 0x1f9c0098b7b0356 0x20343a48319063a) (w 0x107c01c837b11f2 0x10ec56b880311d6 0xb0e21083eb0cca 0x1df439e873b16e9)) (q (w 0x6e00d82fb0eea 0x6c17a83171701 0x1d2440183eb0cca 0xdec23f8ad7101a) (w 0x254c44d401b8072 0x14443fe868710f2 0x2dec17d80a50eea 0xb0c00d80130682))) (q (q (w 0x107c01c837b08fe 0x10ec56b880311d6 0x6e21083eb0cca 0x11fc052cb4d10f1) (w 0xb2615a82ea8587 0x2a6a00dc01b0585 0x55c06181230566 0x48e23f8879107e)) (q (w 0x101400d82c39046 0x2b5c40289230806 0x6e1da83eb0876 0xbd618e8193053d) (w 0x2142144c2890ff9 0x21e422c884f122a 0x121c23f85150dae 0x55c41f43b58912)))) (q (q (q (w 0x121c23f8b4c8a6f 0x20f434b8ab88a73 0x14e4443888910fe 0x121c23f83b50dae) (w 0x248c201801b0912 0x10ec1f58ad7100a 0x227451688968037 0xed644d82b5106e)) (q (w 0x2aec44b453993fe 0xed432b82b5113a 0x1b5c37089ff1136 0x6c00a88910dba) (w 0x123c3c4401b8cee 0x11da1dac0b10906 0x20e4413884b02a2 0x11dc417448f908a))) (q (q (w 0x226a23bc93b10ae 0x54448473d8d9e 0x1f9e56d88908ed7 0xb22411c2350e9d) (w 0x2ac3f3484f82c6 0x221e39e82610036 0x7b60b481ed04e5 0x2e0c50c868f0ff9)) (q (w 0x2bc1f582f305de 0x641798b768d1f 0xf6c2ca835892a7 0x221c43c435988ca) (w 0x9cc0fa85bc9537 0x2df255cc16f0a92 0x1d3c16386bf0426 0x11c40b487fd04ae)))))) (q (q (q (q (q (w 0xc645c18b6f0eb6 0x1b5455c8a7916f6 0x239c40686ff0e92 0x100c202837b11f2) (w 0x1fbc37688051246 0xe4374873f0dea 0x2b5c40188eb083e 0x10841f586650876)) (q (w 0x23ac20f80390e32 0x199421d8ad71006 0x225a163c42107d6 0x1b5435fc8931282) (w 0x9b40b788f9852e 0x1bfc163825904de 0x100c23f86a1101a 0x201449183eb0876))) (q (q (w 0x23e413942c795ae 0x1bfc163816d05f2 0x100c23f8405101a 0x201449183eb0876) (w 0x11944ea42c795ae 0x279207ac16301ea 0x2dbc0df89f10daa 0x10ec17b80f5009a)) (q (w 0x1fbc56b880d0e92 0x25e43af48f98a2a 0x23e44bcc3ff0f2e 0x248c21d83eb02de) (w 0x1a8456b880511ce 0x21041ac884a91f3 0xaec25486be93cb 0x279636a889313ca)))) (q (q (q (w 0xc5433282ed0d1e 0xaec41f468f8166 0x11fc36a86bf1577 0x99c34786bf87fe) (w 0x23e405988051246 0x2bc05a86e90e7e 0x107c01c80ab161e 0x10ec56b880311d6)) (q (w 0x108406983eb0cca 0xd0418c8b6e8d1f 0x1d2417689e5169b 0x23e40598315101a) (w 0x2bc05a86e90e7e 0x107c01c80ab161e 0x10ec56b880311d6 0x108406983eb0cca))) (q (q (w 0x34c47c868f0d7e 0x2cc05588051246 0x2d4374873f161e 0x200c475841f0072) (w 0xfac332843b15ae 0xb1e16380af0842 0x2a6a347c0910aa5 0xa9a163c891058e)) (q (w 0xb1c39e44838906 0x54142887c858f 0x2dba163c887058e 0x6ec3a782f50e82) (w 0xb1e36b82c685eb 0x180235fca53112d 0x86611b81bd0432 0x16042f385131481))))) (q (q (q (q (w 0x260410c86e2910f 0x12043fe85bf04ae 0x2e0c19f878f08e2 0x5a45bd8a790632) (w 0x200c1f5866502de 0x20244ee880d0e92 0x1bc41bd828515ae 0x23e637a88250fde)) (q (w 0x85408a81110261 0x1be44c082a7042e 0x152455c8b030bfe 0x189412b86ab14f2) (w 0x23e41378273169a 0x1bc43f787690e7e 0x1c6437a86ed0dd2 0x203437f872b0e92))) (q (q (w 0x100c202837b11ce 0x107c01c88051246 0x10ec56b880311d6 0xa1421083eb0cca) (w 0x224c32989ee8223 0xa5c35581159136 0x964137826d02de 0x120a10ac47f050a)) (q (w 0x83c37782f50ece 0x6fc12b86ab03da 0x4c13782730376 0xe41bd811102da) (w 0x200c475841f042a 0x248c20184050cca 0x1bfc1f5843b100a 0x108456b880d0e92)))) (q (q (q (w 0xc5c17d4111850a 0x1ed43db874d0ef2 0x1e3a0f6c37b0926 0x85618b83190eae) (w 0x6ac3ba831d0a21 0x1a9c3fe821505f6 0x1a520f6c37b03da 0x120e18b82150eae)) (q (w 0x44616381110035 0x22e41ee84650a15 0x24ea34ac833114a 0x160458646f982b2) (w 0x17940d886008ecf 0xe041bc81dd069e 0x11c437184930f22 0xc6450c87fd0d4a))) (q (q (w 0x1ee405983eb062e 0x99c1fe88250fe6 0x1ff418e878e83bb 0xfac24686a5068e) (w 0x11c659e884686f3 0x179634b8abb0d6d 0x11c444e889b0ca6 0x7741bc87798dc6)) (q (w 0x2ac21d866504ce 0x201449188030166 0x20244ee880b0f1a 0x2bc378828515ae) (w 0x11fc5878825016a 0x8ec11b874e83bb 0x18041c085be8477 0x6dc0cc8b5103b2)))))))) (q (q (q (q (q (q (q (w 0x26d20ccc6e30476 0x9aa1c0c48d0902 0xe040cc82570512 0xc6450c8b6f0686) (w 0x1fbc37683eb062e 0x1cfc58788250fe6 0x66605780b50dd2 0x225a1a1c2391045)) (q (w 0x6dc0c788950ece 0x2dbc2a988930686 0x123436d8347063a 0x10ec1f582570ef2) (w 0xc5440289230166 0x1cfc58788250dda 0x11fc05780b50dd2 0x27740ee8199113a))) (q (q (w 0x20343a486ff1012 0x19941428ad71006 0x194c48343478156 0xa5c37184711136) (w 0x22741a3826b06f2 0x10ec33281dd0332 0x1d2440180b30156 0x2014491880d0dfe)) (q (w 0xa1456b880913ba 0x209405a80af0de2 0x226a0ccc47f161e 0x16bc35682970d72) (w 0x6640b7851f0ebe 0x2014473847f07fa 0x66601c828515ae 0x77645a84a9108d)))) (q (q (q (w 0xd1e44f84a91081 0x1b8c2df82190e9d 0x26d43fe868b0d26 0xd0419f8a1905de) (w 0x99c0b483eb062e 0xc5e07a88b48433 0x107c18a83591121 0xbb4332880311d6)) (q (w 0xfac402892307fe 0xc5c44588970876 0x14f410981bd009a 0x1a3430e874f0eca) (w 0x1d2406986e30d5e 0x1bb44bf8817101a 0x29e41b2827506fa 0xe4402892307fe))) (q (q (w 0x200c475841f0842 0xfac332843b15ae 0x2244254883e8427 0xc5e44d86530bca) (w 0x227410986db08e2 0x2ac0b482690432 0x20244ee880d0e92 0x1fbc05a80af0dda)) (q (w 0xffc01c8b0f104a 0x200c475841f0332 0x201449184210cca 0x10ec1f5828515ae) (w 0xa6c3b242198166 0x29e41b282750426 0xe4402892307fe 0x200c475841f0842))))) (q (q (q (q (w 0x199421d828515ae 0x7da19fc6e307d6 0xdf40db833f0542 0x1cfc5a68a7906fe) (w 0xe440687490dd2 0x199440188eb083e 0x201449183ff0842 0x10ec1f5828515ae)) (q (w 0xd0c2a941f78dc6 0x84c19f829b0376 0x1ba439f8b4d0dda 0xe4402892307fe) (w 0x200c475841f0842 0x1d241f586650876 0x1b8c1428ad7101a 0x524229421383ee))) (q (q (w 0x76411c81030596 0x1cac0fb821303b6 0x1c7c385876d0e32 0xd9c1b286ed0e5a) (w 0x1ba439f8b4d14f2 0x107c01c880d0e92 0x1084332880311d6 0x2b5c402892307fe)) (q (w 0x7de21d83eb050a 0x224c0fb86db062d 0x20940558219113a 0x2bc05a8039161e) (w 0x200c475841f0332 0xa1456b84210cca 0x7de059843b07d6 0x6fc02680f51121)))) (q (q (q (w 0x5bc28a880d0e92 0x6641ff81f701eb 0x2ac06988051246 0x2b5c40188eb083e) (w 0x10841f586650876 0x84e1638111050a 0xd0c10785530375 0x2d7a10cc6ed0e9e)) (q (w 0x84c0f782190536 0x1d2405780b50dc6 0x2c3c412880d0dfe 0x7dc179816f0072) (w 0x23ac20f819907fe 0x44421086651006 0x2b5c4028923058e 0x7be21d83eb050a))) (q (q (w 0x201449180f507fd 0x34c21d83eb15ae 0x44405582850842 0x2a542a98b6e81eb) (w 0x7bc07a85ff047a 0xffc0fb816f05e6 0xe4374873f0332 0x248c47388eb083e)) (q (w 0x203440288030e92 0x2d40578ad70842 0x10ec1f58665050a 0x4c207ac111058e) (w 0x44c08783b50742 0x225c1ac8892821f 0x1a2c22088911116 0x209418a86e30d5e)))))) (q (q (q (q (q (w 0xfac1ff82ed0dea 0xd044a941138876 0x293c30041998632 0xd9c1bb82750f22) (w 0x1b6c0cc8a7906ca 0xb2c08783ff0226 0x7640f881f304b6 0x1ce40b98b5503b6)) (q (w 0x1bd437686f10eda 0x27c00b8a250e32 0x248c406872b0e92 0x20244ee8805102e) (w 0x200c475841f0072 0xfac332843b15ae 0x1f9c43c410f8842 0x12440edc89b02e7))) (q (q (w 0x48e055812303df 0x1d3a0f8c0ab03b5 0x4ac08c82a5053a 0x154c0c9813f0122) (w 0x4ae37681bf036e 0x7ce346829d0d5d 0x1bb43a782a50225 0x862089c1f30db6)) (q (w 0x4ac0f9811303b2 0xdf41bf827503e2 0x1c6453c836506ee 0xffc00c8199144a) (w 0x1d2404f810f0246 0x248c406870f0e52 0x107c01c8805102e 0x10ec56b880311d6)))) (q (q (q (w 0x43e21083eb0cca 0xe405581ef1449 0x10ec40188eb083e 0x2b5c21083eb0cca) (w 0x5c435480a48227 0x2014473847f0226 0x5ca089c10f15ae 0x48e07a81110156)) (q (w 0x4ae17685891121 0xc7428785e306d5 0x48c44d86db0256 0x6417b86f50de2) (w 0x43c28a811307fe 0x23ac20f83150072 0x2014401809f1246 0xfac3328ad70842))) (q (q (w 0x3d408882c70876 0x1a3c0de40f58ed6 0x1d9410c81b6821f 0x87409f81308223) (w 0x6f408d85530436 0xda408082750eca 0x1a52089c6ed0e9e 0x9b208dc91308ee)) (q (w 0x2e0c12c84830512 0x2b72091c3eb042a 0x224c34b88971576 0x248c4db889b113a) (w 0x10ec1428ad7100a 0xb1c07a86e107d6 0x294095c0f50dba 0xb1c07a848708fe))))) (q (q (q (q (w 0x5041bb84fc8263 0x27c0cc871914f2 0x645b580390032 0x23ac3e483ff083e) (w 0x200c40587491246 0x2b5c210880d100a 0x3d421d83eb0cca 0x4ae098812b0036)) (q (w 0x224c15a8add112d 0x226c44e869713fe 0x4ac36e81318dc2 0x4ae07a82c70cee) (w 0x95c3768769054d 0x121c17c81f504b2 0x10142a4826f04e6 0x5bc4db82850806))) (q (q (w 0x7d437085bc82e7 0x12141fe87970ebe 0xe40b98b0f0fde 0x200c475841f0842) (w 0x203437f89230cca 0x201447383eb0876 0x2dba0ecc28515ae 0x1b120f7c1bf034e)) (q (w 0x18ac1b982d30bd6 0x225c55d89650d6a 0x227444d8697107e 0x140423685af03d2) (w 0xe6458b836b13e2 0x7bc2a9814309fa 0x5bc3a482850e32 0x1ba439f87ef0f06)))) (q (q (q (w 0x1f244bf82c70072 0x2bc58789b71016 0x108401c8173016a 0x199440188eb083e) (w 0x2724473880d0dfe 0x3d40ec83ff05ee 0xa1456b88051246 0x1b84095843b07d6)) (q (w 0x5ce07a86dd01ea 0x16bc41f8ab11135 0x11fc2448b6b02e2 0x5cc00d812b01ea) (w 0x76656b880511ce 0x44c0368b030231 0xa2c08087fd0d26 0xdac1e2850f034e))) (q (q (w 0x50427e8399162e 0x1e0c378897f0e32 0xe601c86f50f36 0xe2036c9db04f5) (w 0x1ca43958749058e 0x202c3e488e7101a 0x2dac17b80f51392 0x248c0ec83ff05f2)) (q (w 0x23ac20f812b100a 0x199421d8ad71006 0x6c210809f07d6 0x1b7407a86e102e6) (w 0x145429c401b81ea 0x3d416386770dc2 0x3d436e801b0256 0xe618d81228037))))))) (q (q (q (q (q (w 0x6d207ac6bf1125 0x17044a0829716b2 0xbbc18d8b828203 0x108c06b8b0e8227) (w 0xfac177811306d6 0x119454b4119815e 0x133c26581188247 0x4ae25486f88233)) (q (w 0x4ac0b9c1511071 0x4ae44588910246 0x108c0d3c03316e1 0x132c1b58b0f01ae) (w 0x4ac0dac3eb099e 0x5bc25e82f305ee 0x248c4bc412b8166 0x4ac44b41d991ce))) (q (q (w 0x2252095c3eb03b2 0x12fc3768b61073e 0x10ec1f581d905ee 0x2014401897f097a) (w 0x4ac44b828515ae 0x1d24402843b0cca 0x2b5c40188eb101a 0x4ae05780b5050a)) (q (w 0x108c01b80310375 0xf341b941a7834e 0xd1c55e85070d32 0x5ca0ecc1231142) (w 0xbbc44881d902b2 0x26ec272417386ea 0x40444941d986d6 0x230c35f88d483d3)))) (q (q (q (w 0x3d446441ef91a6 0xbb40f7889b0202 0xfac201840508fe 0x170455d892a81eb) (w 0x2cc449889d0ca6 0x3d607a88971136 0xbb444d81e9112d 0x406201840508fe)) (q (w 0x7a64498abb1281 0x144c58a89e91091 0x69c0b385310a1a 0x6ac0898b0f0846) (w 0x77432985c106d6 0x2d405983eb03d2 0xffc0b982ed015e 0x2cc1f581e908fe))) (q (q (w 0x1334080889b112e 0x3d426184d10992 0x25fc47584bd07d6 0x2ae437687ec81eb) (w 0x9bc4dd82f904b2 0x4060b78403080a 0x40444e812b1135 0x3d4475816f034e)) (q (w 0x199400d88030e92 0x1bfc402892311ce 0x10ec1428ad7101a 0x13340ec412b87d6) (w 0x404587812b0992 0x199407a816f034e 0x1d2400d843b07d6 0x239c491880d0dfe))))) (q (q (q (w 0x2b5c40188eb100a 0x9458340f5850a 0x35c21140258a62 0x9640d586f50072) (w 0xfac139826d02da 0x1ada01cc36b11d6 0x40634b88930ca6 0x133c01c82970229)) (q (w 0x14f201cc37b08fe 0x189412c82570eca 0x9b444a816d02d2 0xa5c33885d704e6) (w 0x2274080891d058a 0xe444d84bd059e 0x1014239847f12fe 0x40201cc3eb0806))) (q (q (w 0x227455d883f0952 0xe4059889b1122 0x6c21d86650dc2 0x248c40686ff1006) (w 0x3d41428ad7100a 0x1bd201cc0f50daa 0x9bc17c8b0b04b2 0x5bc20184050a92)) (w 0x203 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(10,15099961385),(13,50779349004306307181355049),(14,515044718053547161499015979150),(15,792726454291046533),(18,604186074244249544311061151885),(21,7969948315127138263200),(23,123159597981865),(28,3407751859117066822048974518001705),(30,999917878961578119),(31,9187519004480523280552),(33,136905372737737),(48,972888032578633861),(54,99517480599700),(56,12581165904211053658180),(58,6862968006126150467717),(59,4462669916623847844076646281920645),(61,104466088272032),(66,12148007057),(74,105014904201337),(78,132503768924319),(82,120954735788084),(83,118757994422408),(92,140204444623079),(95,7969952816526467080339),(102,3481959),(103,711654512695975969),(109,87421308944516),(112,8523409194030259167391),(119,1080989263015518249),(120,1080973868241920017),(122,3407751859117361987968552380309545),(127,47189460025189667374672626098035130385),(128,2182528096533118592742354435513617244236604529383408041990),(133,1148548761964372158),(135,1814678264449886429629721034218077748269536200645098389508),(136,3300651863962442258188312994172551781987434500),(137,27204041057644087159070738),(139,8302021240249378193558),(140,465525885987828461618117563235593846251541),(141,631417430229969111461489000464),(143,1013430876934627488),(144,1013432525530955935),(145,1085491220154228896),(146,626470203840285489743847989396),(152,614056345224203997985940906025),(155,4503234731599910820776388678795406),(156,881489779466072385641662685252),(162,9408852905719624155286),(169,16174760113),(170,123706870694047),(173,10804756496),(184,107598382910851807147368453),(195,887308094182588581),(203,487303957653347351236924142602197741510660),(204,27038940047804415795905038687192502760219653324806),(206,9408852908468805902496),(207,1040442026653720711),(211,465555461777269711263840507267469782843399),(213,30226466255621554296102916),(214,1080973869852729385),(215,132503299268768),(217,1098977826827509908),(218,2096675404180411074620933654831284766662375959207895883797),(220,104465350058144),(224,1148555360443572383),(225,138554572218465),(226,8523409192380991725769),(237,81372182741044),(239,17979433933175422694526315748896128977274526737037239661953030),(246,309054069913186666690230012899579581824927147011309572),(248,68176163799061),(249,14020088505352482938909),(252,1148522920487944340),(253,1148555909729329329),(260,2109598406346506581414622848909320),(266,30226798351064124178899015),(268,3300651858811399815833437085958517461230862340),(271,130870278536229392593764366),(274,140200551882909),(280,140199880556689),(285,1783487578738401321),(289,12483698833),(293,12483698704),(314,30830486416546749686530052),(316,117658348609669),(317,103366241058964),(318,1031427681311695017),(321,139100368928916),(323,8892344075504450134176),(327,136905708208180),(328,1121532111197077651),(329,124807187701924),(332,139654890127481),(335,3320765255823988736044),(343,139100905971886),(350,1148557009375109293),(351,16107151481),(353,841837010110452492530631475220),(354,140203706269886),(356,139100369060000),(358,174830805049374),(359,12818825246),(360,12819202207),(361,17114325164),(362,108203214782563847118823494),(376,107599010100150317097787465),(378,221502996905067614755245850330154633730705906957615110),(383,972888031169323141),(388,1013420427815600185),(389,17046642785),(392,1026937276696404133),(402,9408884439714182586569),(404,76473782561672415315329197),(409,17047683169),(410,8523395679932774531204),(417,1783457341564592145),(419,9335047906772287815708),(420,128150748948012475185659933),(428,8892362091551220351172),(432,77078245493997728710770894),(437,224306412503116),(448,1783494178157273166),(449,1139529467276435661),(454,887303695062114436),(457,1013420428419661972),(481,8265145769249180598430),(490,132505782591689),(496,8892402629996791070865),(502,555397317540346202049922746773407391080454),(503,7896021713497137275014),(506,16712130662),(512,8892344072205848141984),(518,1144031963700273247),(519,125359158239381),(521,990910679573102740),(525,1148557009039884501),(530,16712007905),(533,999917878962077846),(534,12483698857),(536,126459139006569),(548,16711868629),(555,8449622216635707965641),(556,1026941673467609245),(558,136905372639433),(569,12544213862120780636180),(571,631422266118201434659411443728),(583,631415916711511351737379422224),(593,3481957),(600,9002984003701568995476),(602,1135030266232471708),(605,8302034751047723458720),(607,1783478785128718412),(608,990909029500354708),(611,1135043453593198689),(631,1148550410023714975),(633,1144037465621446814),(634,1071984270166769830),(639,105015844151461),(648,213861857525859),(651,51177813389013529809865595747207389204),(656,118211795779765),(658,92918531563652),(662,1062977070777794724),(665,140203706269907),(667,1318940),(671,7261830582517546880698291272876038),(673,1076488417469587590),(675,31133566489239492302766102),(676,7221300422609028972431230869250068),(679,125906229469331),(680,9408924972659309617328),(681,2656412220204165152772),(695,812122821652252239999162458182),(723,16712130686),(729,118757994446981),(731,1067478469435760772),(751,38387490413869084560539692),(752,1121530463137751241),(762,136905574121598),(774,1085498367650930864),(788,15385134061506068627506),(802,1139547611433017559),(804,2109625644956490467504556098224148),(816,139653412757623),(817,123709823836368),(832,139104932913353),(833,8302021240249377882269),(834,136904768684213),(836,124826276911220015699214386),(840,134152566751389),(860,139104060407996),(861,8560320698775009566884),(868,9335097462319832473764),(869,13208332683068834390054),(882,213856219611140),(883,1148557009711120574),(884,216055242866692),(885,103366958043230825345597513),(886,218254266122244),(887,213858904293420),(888,222652312633348),(889,3318039),(890,224851335888900),(891,126035128849273411341033549),(893,874017103053775739517267157009),(894,3514653),(895,3547445),(896,9335151500565008523412),(898,12617769105),(900,3285261),(902,3350799),(903,3547409),(905,3252501),(907,3318037),(908,135120634412843012),(910,1139544861982556339),(912,3350811),(913,841875698208940183858266652740),(914,130304745775264),(915,1148557009375584445),(916,3547421),(917,3547423),(919,3350817),(921,3219749),(922,3252517),(923,3285285),(925,3350821),(926,16912474233),(928,3252519),(930,402911604467389742150291048996645355175940),(931,8855504633850288898208),(932,3547433),(933,1801471740275482642),(934,213861052039244),(936,2535551290943898797158613677056029),(937,224854020571180),(938,216060075294796),(939,222657145061452),(940,218259904036963),(941,224307217989731),(946,31131979875570177766735876),(949,6442917929),(951,3350847),(952,139100369068205),(953,3252549),(955,30830929165428868883472390),(957,3318085),(959,3285319),(960,38386973832974677473402909),(962,124523196739434889154707464),(964,3320765255821304053764),(965,3481929),(966,3514697),(967,222108194734179),(969,123709353525384),(970,9335137989218249908424),(971,107598382910851808959569961),(975,2454463747326589378295916654952468),(976,1393962652311383053320290390642009411860971540),(978,1035937876733272169),(980,103366958043227526810714191),(984,76473782561672415852331212),(985,95668787273879),(991,1026930674324283433),(993,103668968123693699798007840),(996,3514721),(997,17046675577),(999,73752887527039391577047177),(1000,1031423831812767891),(1001,72846082639502610793832584),(1002,9408924974859943280809),(1004,9335178535360469442748),(1005,15101051056),(1006,1824010081726464031),(1009,54406237215673329505435688),(1012,38386973855493776128655380),(1013,1080989268317249641),(1016,1098994319703179412),(1018,124806717800596),(1019,1148557008569802912),(1020,1148553161084879025),(1021,8855464075059792781364),(1022,15237560108916392214578),(1023,9372026978707803414633),(1024,131956697145449),(1027,7969952817076222886035),(1031,9371972920119112179817),(1032,16912425057),(1033,125357748330601),(1034,9298240002412830990441),(1035,3416445),(1036,1080990362527146085),(1037,9408965512751396298927),(1039,9335065929974206136480),(1040,7047444454062500708488),(1044,136905774579814),(1050,85770296336469),(1051,9335165015761937146024),(1063,139103321890992),(1068,123706870710429),(1091,1148550411634647238),(1111,16912474225),(1112,76473450466229846036521136),(1113,139103053717710),(1126,139101979844796),(1131,626471413061271037147977580700),(1133,93091014604860055328464916),(1134,9003038032051945513128),(1135,1139536062198382752),(1136,131956831363177),(1137,16107167869),(1138,13490077833),(1139,3416421),(1140,9408812373322977894598),(1141,3383639),(1142,1085497266528444576),(1143,1080994217999442085),(1144,1148541615004565708),(1145,812120101089506725772176728081),(1146,9335165022361691324597),(1147,54502972711778634402384646689551360017),(1149,10671546500),(1150,8744567407048492089396),(1151,5132066197616804108732484799856840),(1152,132503903314080),(1153,136903761068104),(1154,119305065463880),(1155,1148557009576755388),(1156,990910679573217461),(1157,9335151500565008490670),(1158,103065279950113134065795094),(1159,75264635345086908319383676),(1160,16712007896),(1161,10805313566),(1162,140204712886453),(1163,12654862798066708676628),(1164,36573474423088291454156820),(1165,1022571721747150195846537592854),(1166,1148557009710989502),(1167,136903694819497),(1168,107598235323379625314820132),(1169,3416405),(1170,73753182891143743537709225),(1171,139104933036248),(1172,1144033610820223048),(1173,1148557009576886460),(1174,14563311688),(1175,88521289482268),(1176,8302007724501753921695),(1177,1112523260997050516),(1178,1085494515534733448),(1179,977380083239551028),(1180,132503768998048),(1181,1085491220020011168),(1182,9999908916),(1183,1116974629257904180),(1184,1139543212245614780),(1185,139104060145843),(1186,136905574064343),(1187,1044931881915957383),(1188,132503903371433),(1189,968384434159108228),(1190,16980091054),(1191,9408924974860010389679),(1192,77078356138428975835119791),(1194,17114202271),(1195,120960709206197),(1196,140200350449836),(1197,9408978987815210918053),(1198,1139536064815734952),(1199,1148557008100319422),(1200,8449581680390569533588),(1201,9187577555123835412648),(1202,139104395829405),(1203,2793781),(1204,12580931688989460824084),(1205,2924885),(1206,2109620692289638961272484285153300),(1207,102763306749625409194074141),(1208,3514709),(1209,140204444647656),(1210,98966851813428),(1211,1085495064887853192),(1213,1135011022027219100),(1214,123709890928846),(1215,3383655),(1216,222105241501740),(1217,140204444647640),(1218,36573474445607390108893204),(1219,8302007725051375820960),(1220,77078245480486929828659406),(1221,77078097879507244292989134),(1222,73752444949314401467441285),(1223,1044934630963486856),(1224,14429642884),(1225,9408979023553701068989),(1226,1044931881915957381),(1227,16979984541),(1228,1112507869511811205),(1229,14295408774),(1230,972888031169265809),(1231,104465752653969),(1232,140204712845471),(1233,846786653983331405525146026057),(1234,3449161),(1235,1148557009711120606),(1236,102763306745121808962527252),(1237,76171182140357687318487176),(1238,1148557009576632508),(1239,9408812373322977894601),(1240,103367843486943064869191750),(1241,344407298648350281235017976964796685516820),(1242,217709342736460),(1243,102762273731957281459183645),(1244,107598124629397786098835497),(1245,13134550210374026240036),(1246,72846562326915467196104877),(1247,1085498367650955437),(1248,626473226745188906012513837234),(1249,140204578291884),(1250,11812462749),(1251,9335174023512826806453),(1252,102762421323925919114084425),(1253,140204444549301),(1254,9408979019155319259326),(1255,933434598162037657476048125972),(1256,76171219038349435975631020),(1257,8412616116498780954676),(1258,125357748035653),(1259,1040433780048076967),(1260,812122821504678280811744927752),(1261,12685058222),(1263,2190757759251544668352068463411268),(1264,812122821762932697843678650385),(1265,900799097895395409),(1267,9002898420463094104198),(1268,108203214755541699262603271),(1269,1139529467276443805),(1270,136905574121703),(1272,36573991003988746660413476),(1273,99136972084698533870510150),(1274,140200350318737),(1275,1121531563521933513),(1276,107900356057288093106585673),(1277,1121531562716496053),(1278,1139543212245614773),(1280,139101040255119),(1281,102763306749625409193877524),(1282,9408924972660920287408),(1283,13134568226422474448964),(1284,16712114228),(1285,136904298913973),(1286,74357239914028594649227462),(1287,9076811514592278274246),(1288,1148550411634589886),(1289,12685000861),(1290,71939646596761015184359593),(1291,7221164292126739278796507256168516),(1292,247617931981227831982626873365),(1293,118758464290951),(1294,31133234447846165530722324),(1295,1148538315999994054),(1296,140203907260576),(1297,9335065929974206242976),(1298,1918587497101152796676),(1299,1148553161084747948),(1300,139105066926284),(1301,604183655912936430039030988932),(1302,1148557009711145141),(1303,1139543212245352635),(1304,74357830308926942525276326),(1305,1148557009375191221),(1306,1130537659036631188),(1307,1148555360645005502),(1308,626471413208863009082891985061),(1309,574473094970082794893888102536),(1310,9150634525732254580777),(1311,1148555359906750654),(1312,9408911461862038323398),(1313,9408965512754818957487),(1314,1148557009375371469),(1315,16712106199),(1316,1139534415615606988),(1317,9187451443338951557268),(1318,110510717608068),(1320,124829818654540477128917062),(1321,1148557009375502556),(1322,4300366066397728973297321344311428),(1323,4381525421418350378099866479018128),(1324,15827720793143261036564),(1325,63140865368410444705342629295335899156),(1326,140203907670193),(1327,1035941177416278153),(1328,1085491219885859022),(1329,140204444524769),(1330,8855464068462723014696),(1331,9408979023553902813374),(1332,972877036052947077),(1333,75264118746180302954217619),(1334,118757927297159),(1335,140200350417056),(1336,9335178535359395365021),(1337,567647482688692371098211988829132670017573),(1338,118757994430599),(1339,73753035317174659844440212),(1340,30225949719762040749342724),(1341,959370086871089300),(1342,8855193826645483528232),(1343,136905708413157),(1344,9076770979996407218326),(1345,1080995317645303982),(1346,1035953266741813289),(1347,1085498367919128657),(1348,140204712829085),(1349,136905574113509),(1350,1085497817962102972),(1351,604186074354943536044875022504),(1352,2190757759251544668354817846444052),(1353,102762421346446116274118676),(1356,8892344075504382976160),(1358,9003002018649834406021),(1359,9187469459386929922181),(1360,123709958095064),(1361,1148550411030347951),(1362,1013430876733325493),(1363,8892344075504718184593),(1364,15100870713),(1365,1148555360108077278),(1366,1148550411231813822),(1367,70126147096801536703266948),(1369,139104395534493),(1370,140203907162271),(1371,1139548161054572701),(1373,16980090908),(1374,1139548160853319900),(1375,140204712960173),(1376,8302034751047723122833),(1377,9076770979996205965462),(1378,136904298381460),(1379,9002984002601856114836),(1380,118757793120404),(1381,1121499673456427156),(1382,1121530463808970968),(1383,9076798002144061571207),(1384,1031445275242733749),(1385,1044931332160127136),(1386,8892402629995650343087),(1387,13872496536164938457144),(1388,125908377215123),(1389,139103321890964),(1390,1139548160853319868),(1391,140201759989950),(1392,123709958062288),(1393,76775091584784699926102177),(1394,9076798003793396162695),(1395,9187586568371612352681),(1396,65289927291497307614773383),(1397,1035945575865442455),(1398,77077913403062605470744752),(1399,9076798003793396162710),(1400,72846340934460285912645768),(1401,16712122581),(1402,1139547611433148585),(1403,139104933036264),(1404,1148557009039925461),(1405,117110136520868),(1406,118760477474949),(1407,1139547611433148647),(1408,107598235332395619655786537),(1410,1013420428419661974),(1412,3992318007127934411533373064717028596948434985),(1415,1842018980395655174),(1416,123709689569481),(1417,1080990362527146057),(1420,881451091072486304541118472233),(1421,140204444647649),(1422,5132068673496845767988289310523564),(1423,12752224415),(1424,1148557009174192318),(1425,1148557009375518910),(1426,16711868597),(1427,125906632220841),(1428,881444743842984925567394422825),(1429,12617908369),(1430,972870438983204997),(1431,1144039664711049316),(1432,1148557009912430780),(1433,140204713124056),(1434,1148555360644874430),(1435,132506252427473),(1436,2109625644956638050465994297081897),(1437,255046176864326375480163336233),(1439,1013430876934635677),(1440,9371702663459204046949),(1441,954862087519248519),(1442,118479379334138030998536222),(1443,38084705520614419095715870),(1444,103366958002694580072947734),(1445,9408839397120100843670),(1446,402943173672822258811090086771638007005190),(1447,3791296841550801413123966087799968236669288452),(1449,1918587496001439842308),(1450,10773348927599706152964),(1451,972895729160028307),(1453,118761551274134),(1454,972865490509766791),(1457,140203706269759),(1458,812120101089506725772310945809),(1459,7674750854956036792462),(1460,54172044679000361373051270024059551785),(1462,846786653688156478197937594390),(1463,6004321182859828947085543893696518),(1465,1000343807017002160010809196548),(1466,3300910509964962717898521593580833262075428868),(1467,402911604467389729154190864634551765876740),(1468,49187358565167906968323662714765377540),(1471,68917036850270319936274460),(1473,1825632291587963895034968969199622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2378327,get4 s2378327 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2378327 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45626787190845 0x40417c8259073a 0x5bc1f5840504de 0x4ae12b81108203) (w 0x27c423a87fd0b6a 0xe7413a836b0a1e 0xbdc0da87190846 0x2c3c05780b505e6)) (q (w 0x201449188e70202 0x23ac0b781a70dfe 0x2b5c40687491006 0x19941f5843b050a) (w 0x11bc25f849282e7 0x1ee40b983ff1376 0x2d40578b0f0dda 0x5bc0d381010166))) (q (q (w 0xfac33280f50072 0x1bfc3a4801b0876 0x20144738923101a 0xa1456b880311d6) (w 0x2e0c08a836a8073 0x199412c8a790dea 0x150207ac43b07d6 0x3540c984d30bbe)) (q (w 0xa7c37a87590f76 0x3561b589b50eaa 0xbec2a081a90699 0x200c4bf877d0eb6) (w 0x87a08ac80b0f1a 0x15020b9c1b10352 0xbec3ba85110326 0x1d4c1668173069a)))) (q (q (q (w 0x133426781150ede 0x3541cd83a50746 0x1a9c0f687fd0846 0x9bc13681690536) (w 0x1e344bf866501ea 0x1234243896f1016 0x248c20284730806 0x1bfc402880311d6)) (q (w 0x10ec1428ad7101a 0x8d41e340d587d6 0x6441a681bd046e 0xa7c18d804f0f32) (w 0x224207ac1ab0eaa 0x2274247815708ee 0x1dcc11d8343112e 0xdc1a681bd05f6))) (q (q (w 0x133426784230062 0x95c07a839d0736 0x199414281a702d2 0xbec3bd878e822b) (w 0xc401b834d0a82 0x1ff4211839b0746 0xa6c35381ed01ea 0x69c0b4811504da)) (q (w 0x1e344bf866501aa 0x121c23f896f1016 0x10142398403091a 0x201440188eb1246) (w 0x2b5c40687490dfe 0x3561f5843b050a 0xa8410782f503bd 0x6ec0df862504ae))))) (q (q (q (q (w 0x5b4009826f04e6 0x11cc24680d50002 0x1d243328403080a 0x200c4bf880d0dfe) (w 0x2b5c40289230876 0x108a009c3eb050a 0x6d453c8719169a 0x18841fe86af06fa)) (q (w 0x69c374873f04ca 0x2bc05a83eb04ce 0xe0438c8b6c81ab 0xfac0d386ed036a) (w 0x3d624680af016a 0x199413380d507fe 0x23ac40b880d0e92 0x2014491843b1006))) (q (q (w 0x4c1f5828515ae 0x286423a87fc81ab 0x46438c84230226 0xfac05780b511d6) (w 0x18dc2e285308227 0xb1436180950c56 0x9d43b2853d0bae 0x55c09140958cca)) (q (w 0x144c2f38a30822b 0x1d9444a816d8ce2 0x56c0914173831e 0x43c1a188911116) (w 0x108c094812d02e6 0x1a3444e8897012a 0x1abc36d86870c3a 0x19940b3816904d2)))) (q (q (q (w 0x224c3768285097a 0x85c0948090812b 0xc840db80530846 0x2604088821916de) (w 0x254135829b0542 0x1bc4142866509a6 0x1ba439f86e50e06 0xddc1be837f0dba)) (q (w 0x44c17d836506ce 0x1df43c187c10d9e 0x1c3c37f8749161e 0x25fc4758817101a) (w 0x2014491843b12de 0x200c06a80af016a 0x19941f5828515ae 0x14e00983fd05da))) (q (q (w 0x18ac31682cf0d8d 0x14342d7889d0a62 0x132c23a87fd0d5e 0x25625e83eb0cca) (w 0x6ac3aa81191689 0x19c444a410f816a 0x1ff434382cf0d8e 0xbec44e87750a22)) (q (w 0xc401b834d0a82 0xe6c1d184cf0846 0x25fc25e810f073a 0x43e1f588eb016a) (w 0x20fc44881151115 0x43c17786db112e 0x205c25e8893012a 0x248c4b7880b0f1a)))))) (q (q (q (q (q (w 0x1b3c0b382ed100a 0x1d2447581a704d2 0xff4029843b101a 0xfac56b880301aa) (w 0xa1401c80130cca 0x14e01c86dd0036 0x133c04ac0d90845 0x1c1b5871b073a)) (q (w 0x2bc05a83eb161e 0xc6c027834a800f 0x8440a4812e81b3 0x1a3414f8103046a) (w 0xd40de87590ffa 0x108c019803b063e 0x1cbc39088eb01ae 0x1b3c269403586d6))) (q (q (w 0xe043aa87bb006a 0x203439587490876 0x19941f58ad71006 0xd6246846f090e) (w 0x179c047811b116d 0x1cb41628073028e 0x1ff43ac82cf0e0e 0x11fc36d86a5112e)) (q (w 0xc401b889d0a82 0xe8c26684cf0846 0xd41ce839b074a 0x3d40b4800701b2) (w 0xffc243846f091a 0x2d405780d500a6 0x6c25e86650026 0x23ac406870f0e92)))) (q (q (q (w 0x202c3c6880312fe 0x248c21d803912de 0xfac1428ad7100a 0x1ff42dc812a8027) (w 0x108c13a850f13e2 0x1c644e4836908ea 0x2bc0da80f5000e 0x1bdc0d38101016a)) (q (w 0xfac332801302de 0x1bfc3a4801b0876 0x20144738923101a 0xa1456b880311d6) (w 0xd045ba40078072 0x2dca009c4231692 0x1dec39c40358e72 0xdc1a68b7905f6))) (q (q (w 0xe741cd84230062 0xdc21140398002 0x1ce418d804f16f2 0x401c87570356) (w 0x224c4fe889680a7 0x11fc05286d510f2 0x10ec40289230806 0x1c44d83eb15ae)) (q (w 0x13ec20140a58ed6 0xfac56b88051246 0x53c42a40af8876 0x130c09880ae81ab) (w 0x29600d8677014a 0x132c26780530f11 0x1ce43a18012815f 0x14c0d58013813e))))) (q (q (q (q (w 0x133c00c80af0fba 0x66421140af8996 0x3d600c83eb0e32 0x4c07a410194f2) (w 0x6417780530eae 0x4e00c81ab07d6 0x222a029c63d0a51 0x1c0f841038246)) (q (w 0xad458f40a5814a 0x131443c8855059e 0x6c052889b0986 0x160429440a5800e) (w 0x58c0fc82e4821f 0x43e289810e8223 0x292089c1231105 0x1d2a08ac1a50dba))) (q (q (w 0x1ff405b85bb03e6 0x7ac28887170fde 0x1cc439c873b0e6e 0x108c01b8b79037a) (w 0x69c002831b009e 0xd43fe404f91d6 0xbec3ba877b0a22 0x69c0028019009e)) (q (w 0x11d4009403591d6 0xfac01c86db006a 0x1c00d843b0cca 0x20343a481a5014a) (w 0x200c4758805102e 0xff456b880b0f1a 0x1ff41a08744806b 0x3d404f80a30846)))) (q (q (q (w 0x1c21d866507d6 0x23ac4068749034a 0x13e00c8ad71006 0x28c3ba85110ff9) (w 0x11d40278b4f05f6 0x10ec33283eb0026 0x69405280070036 0x2014491880d0e92)) (q (w 0x202c3c6880311d6 0x4e01a801915ae 0x2db4027c09f0e31 0x23ac00d80350026) (w 0x69456b88030032 0x4e1f586650876 0xdc01ac03116f1 0x2d545b480378846))) (q (q (w 0xc8421140f5834e 0x1ccc3bf80f5009e 0x1b3c26987bb0f7a 0x4c1b2836705de) (w 0x6c21d866507d6 0x1d240d280a5000e 0x2b5c40188eb101a 0x44c43d40138032)) (q (w 0x834036887d12ea 0x2dc0f986ef0476 0x1ce439a81eb0e2e 0xec5bc81bd0e62) (w 0x35c0b384230066 0x2ac3b58005034e 0x154c1a180908067 0x28945bb86ed03e6))))))) (q (q (q (q (q (q (w 0xee04f8129025a 0x225c44883591115 0x108c18a88930db6 0xdf41bf80330076) (w 0x4c057837705de 0xfac17683fd0032 0x6c25e843b0cca 0x20343878749014a)) (q (w 0x200c4758805102e 0x1dac56b880b0f1a 0x4e0d28007022a 0x1d3439b839d006d) (w 0x405b87110e2a 0x2d1a000c8eb000a 0xe743bb82150d12 0x13c5a984230146))) (q (q (w 0xe7404a401991d6 0x1cfc3a187550de6 0xc008801716de 0x1dac00088eb0032) (w 0x66553882a8007 0x2d4c05186a50ff9 0x4400b8b6e8067 0xe043a087590066)) (q (w 0x12340008003099e 0x4c1ff849108de 0x201440187491246 0x2943b58ad7101a) (w 0x1c21d866507d6 0x608a81a50036 0x444174822713b5 0x4543b5400382c6)))) (q (q (q (w 0x59c3048a768023 0x22740db8897058a 0x224c174865b0466 0x20343a4801b097a) (w 0x244c16781a515ae 0x4c0ca81008027 0x2ac0d280070cca 0x200c475880d0e92)) (q (w 0xffc17680b1015a 0x2b5c40289230922 0x108a009c43b07d6 0x1ba418f8195006a) (w 0xd9c00940178e66 0x5c3dd801b09a6 0x200c47580ad0162 0x1c56b880d0e92))) (q (q (w 0xfac332843b034a 0x13c21140138db6 0x5e1b2839d0072 0x5c08a80130001) (w 0x2014491849107fe 0x23ac405878d0162 0x2b5c40687491006 0x69400d80070022)) (q (w 0x21e41f586650876 0x225a000c1a5000e 0x4e44881630206 0x405782ef0db6) (w 0x6c25e80070cca 0x20343a48115034a 0x202c3c6880311d6 0x2014491849107fe))))) (q (q (q (q (w 0x10ec1f5801115ae 0x58c42240018d9e 0xc162401182ae 0x2274448801103f2) (w 0x1c00086cf10f2 0x2ac0d2801b097a 0x60d280a5022a 0x100a001c6dd1121)) (q (w 0x2b5c40289230586 0x10ec1f580031552 0x29400081a5000e 0x196c3484001834a) (w 0x5e13d88788007 0xce4e989750225 0x201449189c90025 0x10ec1f58aa915ae))) (q (q (w 0x6c25e80011122 0x4e36e86db034a 0x4ba01acb7f10f9 0x6201bc14900fe) (w 0x2d8c01b401992ea 0x64036820d0bda 0xee429b85068033 0x1c34397801911e6)) (q (w 0xe741f68777168e 0x1404f80a10846 0x12f421d866507d6 0x1cac246801b08de) (w 0x200c4758923101a 0x225c055880b0f1a 0x143c36786db113a 0x1aa428f81670a32)))) (q (q (q (w 0x2b5c40288e707fa 0x121c24880351552 0x428a801308fe 0x46a002c1a5000e) (w 0x51c2118031011e 0xe6c1d284cf00e6 0x1d34384872d073a 0x1c4438a871301b2)) (q (w 0x5ac00280b716a6 0x1aa444e81710a3e 0xfac1fe86cf0db6 0x6c237843b0cca) (w 0x239c406870f091a 0x1e3440188eb100a 0xd45548ad71016 0x4c23f84870922))) (q (q (w 0x69400380010a2a 0x48c22c8840800b 0x1b6c01988970022 0xbcc00d84bd006a) (w 0x248c1f58005080a 0xd45548ad7100a 0x4c23f84870922 0x10ec0d280070a2a)) (q (w 0xad441b40058002 0xb3c44d891d10f2 0x4e26284c3113a 0x5444884bd034a) (w 0x14540d280070036 0x4a00cc0050002 0x100c05581db097a 0x6456b88051246)))))) (q (q (q (q (q (w 0x6c003843b07d6 0x40028515034a 0x6615a827a8027 0x1c43c895d1135) (w 0x140008515034a 0x219c000c01308fe 0x218455a81c2800b 0x436e8875000f)) (q (w 0x6e36d889a8027 0xb3c1748251112d 0x6c018c00110ce 0x4e44e80131226) (w 0xb4a019c1631121 0xd617482eb0562 0x8fc12389db14dd 0xde0b18035806a))) (q (q (w 0xca01cc0051122 0x894175403b898a 0x2cc41f404f85d2 0x2164039c87900db) (w 0x94417482d704a2 0x1fe36d8891112e 0x1a8c28e82630f41 0x21e44ea8a5b0a2e)) (q (w 0x94409182eb052e 0x201440e8ad7112e 0x25c436d86ff0946 0x100c3d387a31246) (w 0xfac01d889100fe 0x145425e843b0cca 0xe4002889b098a 0x4e44e8013098a)))) (q (q (q (w 0xe603485a315e1 0xb94175824705a5 0x25d405980108077 0x1f5402b81a28023) (w 0x17142cb81d7039e 0x1714296407f82f2 0x1a047c59702f2 0x224a003c4c50dba)) (q (w 0xba416b82d300fe 0x1c019889704a2 0x4c002889d0036 0x256c12e842c800f) (w 0x195c15a827b04fe 0x6e51989488027 0x131437080d50061 0x1fe169807a8063))) (q (q (w 0x24601d82b9055a 0x73200dc2b50035 0x5d44c785f90a8a 0x174436181e1048e) (w 0x12cc1b8801b11ea 0xec1c7816301d6 0x2454009892b0186 0x25634b8657056a)) (q (w 0x224404fc1630121 0x1e0038031000a 0xc6048814f125d 0x2c9c55f842d12b1) (w 0x2c7204ac2b5012a 0x10b44858b270d36 0xb2449c823f0ee2 0x2272050c657056a))))) (q (q (q (q (w 0x143c28d4007800e 0x22409b813a8147 0x18ac499408981be 0x2b64f4853e814b) (w 0x2be23280690fa5 0x147201cc4650071 0xee44f940b18a1e 0xaac15b807e816f)) (q (w 0x121c448407f8076 0x9240f340d5800e 0xc443340d78482 0x122406a80011136) (w 0xc64488007098a 0x55c433807f107d 0x36600080d5907e 0x226a018c1630061))) (q (q (w 0x443380df8122 0xc400380d90922 0x6c44b4007913a 0x1b74370889b10f2) (w 0x14dc06f4031800a 0x1b0a080c6dd01eb 0x149c18941038762 0x75c30b838b005a)) (q (w 0x222c03485a306ba 0x225c4168251077e 0x4f40af84fd0772 0x107c18a80df0dc2) (w 0x1e7449188eb0f8a 0xfac1fd8101136e 0x40636e843b0cca 0x247437383b309e1)))) (q (q (q (w 0x40608080048227 0x122400080f510cd 0x1c0188101090e 0x224401b88788063) (w 0x3d60188005006f 0x1852080c3b9069d 0x224208ac3db0b46 0x2cc06c40318062)) (q (w 0x81c3ea411981ea 0xc64174889505a6 0xec44b888b04a2 0x2b5c43381630612) (w 0x23ac40280d3083e 0x1b6c3ce8923130a 0xfac06c896f0922 0x1c000843b0cca))) (q (q (w 0x1e08c803101ea 0x4433816301bd 0x1e44e8031000e 0x1a018c0a11135) (w 0xad4380403b8d9e 0xc444840d98cae 0x167421681d68063 0xc206fc17d164e)) (q (w 0x91c16840318076 0x55207acb1f05d6 0x3d415c82ad085a 0x46e36b88908233) (w 0x4ae003812982c6 0x4ac01886d7000d 0x15c0e64005800a 0x1443c40318336)))))))) (q (q (q (q (q (q (q (w 0x7542cb818c800b 0xe4c445412b839a 0x46444d412d9122 0x215444881510d9e) (w 0x219c00384d10986 0x162c27a41198002 0x246418a8319112a 0x253411480b3045e)) (q (w 0xbac174888b107e 0x58c128893b132e 0x1400386d5112e 0xec44d847f0232) (w 0x14a097c0070236 0x2af42cb85c10ca6 0x2294559884080a7 0x14c44b41319152))) (q (q (w 0x1c19e89d50daa 0x226c09782ed08fe 0x1b5444b40538076 0xbb40038039026f) (w 0x14e029888b025e 0x4be44d8ab3112d 0x14e00380530235 0xc5444a858b1429)) (q (w 0x23ac445841f0632 0x100c117879d022a 0x2cc15c82ad129a 0x94441f82eb05d2) (w 0x225c097889102c6 0x14c44d86d50dae 0x10ec33283eb0076 0x219c08c8005000e)))) (q (q (q (w 0x72407e40018002 0x1e231891e800b 0xee0ac846701ed 0x1b22029c58f13d9) (w 0xf641b9411982f2 0x4ee026834a8237 0x75a0a3c4a706e5 0x184a0a4c5a30482)) (q (w 0x165c295415b8bde 0x1b240f341698b82 0x5c6000889882d7 0x28ea0b9c1630141) (w 0x5aa0c7c591065a 0x884157827d0526 0x16740b5c1d303ae 0x225a0c8c17d00d2))) (q (q (w 0x66621281958b42 0x14920cdc5a11221 0x119c493405f80be 0x142c5718502834f) (w 0x1acc1b6836f070e 0x25ac39141a98f62 0x174459841398272 0x5f40b541ab935a)) (q (w 0x6c618c89de82d7 0x51a0dac66d15cd 0x1c41ff41478932 0x6de16c8b3480e3) (w 0x192c4b941bb90a6 0x6fe50b83fe837b 0x22420e4c4670335 0xdc44e41998332))))) (q (q (q (q (w 0x226a01bc1990da2 0x226401b889102e6 0x6542fa40378002 0x2920cac6d30dbe) (w 0x66c57a893901da 0x226c15a86d9112e 0x4a0e9c651032a 0x2274599803501da)) (q (w 0x19440ca889b03a6 0x2bf2009c03702e2 0x11e4259403784f2 0x23520e9c38f032b) (w 0x22e20ecc8b91636 0x1c20edc8bd0da2 0x11a448f407185e6 0x77e2f689d083bb))) (q (q (w 0x6ee25e84c50375 0x21e20f4c32706e5 0x12941b941eb8026 0x248c53941ed892e) (w 0xfac5a485470f56 0x7be28782f30872 0x18a420282670a39 0xcea0f8c92311ce)) (q (w 0x7ce1af8363074e 0x16740bf83050a59 0x18ac31b852e83eb 0xbcc48b86ea83ef) (w 0x246c3c2420787d6 0xe2107c5d90632 0xe61ed80af130e 0x2442057c3d70a15)))) (q (q (q (w 0x57403f42118b1e 0x84e212889082bb 0x85644a80b91139 0x222a10bc741097d) (w 0x2a0c59a421983ba 0x91c11f82d3146e 0x8760ee88a08437 0x241410e859b1221)) (q (w 0x2244003888a843b 0x1fe0ab807e843f 0x8964b6862504e1 0xd12119c40512ce) (w 0x24c452442358772 0x241451142378a0a 0x1ea11cc8bb114e 0x3d415c82ad05a2))) (q (q (w 0x8fc485407b829e 0x142207ac9970576 0x14c44a423b88ce 0x18d40d4423d8c96) (w 0x19fc44f83470a2a 0x241432581dd043a 0x248c47381be843b 0x2d240f787ab0d0e)) (q (w 0x143c179866907d6 0x7c434381be83df 0x65a0dfc92311ce 0x1f9436582d50bba) (w 0xbcc28781ef037e 0x2d418c866907d6 0x65e33581a6816b 0xb520f8c89d1122)))))) (q (q (q (q (q (w 0x1e1c3f2856f0bfa 0xbcc2878a91037e 0x1e1c09d80f28483 0xbcc0f781bf01a6) (w 0x3ce18c83eb0a1e 0x224c448859b0849 0x192c0d280b50277 0x2d4120813a816b)) (q (w 0x7c4333819907d6 0x192c10c823d0632 0x143c17981be816b 0x20fc36c812e8277) (w 0x225435083190f02 0x85a097c64b00a6 0xd1437580ad0776 0x4ec3c387ab0fca))) (q (q (w 0xfac28781ef05e6 0xc6433481eb034a 0x17d42cd88951126 0x2d43258053025e) (w 0x2952056c21903d6 0xab415d81550486 0x88c48540b58572 0x11fc097c2eb05ca)) (q (w 0x192c1368403052e 0x22dc54588b48333 0x212415d8a70837f 0x192c0d386350cda) (w 0x2124545884683df 0x5bc4b4840283e3 0x21043408848842f 0x19b42c689f6847b)))) (q (q (q (w 0x91e0b786488483 0x222a12bc9ed1129 0x192c120c8950482 0x96e36c889684b3) (w 0x192c12b88950b0e 0x22542c1889284c7 0x7bc131889084cb 0xefc47941ef8166)) (q (w 0x20b41258b2a84c7 0xa5c35a869b04c6 0x5bc3cb82250b5e 0x1e2c3d386ff0c96) (w 0xbcc20287a30946 0x161c36c8870844b 0x95c1f5822510de 0x95a112c2590c96))) (q (q (w 0x2302125c64b04ca 0x92a12bc5870b26 0x69c4484225844a 0x89444a866d0497) (w 0x222a0f7c0ad03de 0x996488822588d2 0x17dc27983b706e5 0x19c045849d095e)) (q (w 0x88c47d835306ae 0xbfc07e8a75024a 0x11a42cf82e51592 0x2aec445899702ae) (w 0x1eaa045c265107e 0x145404586eb0276 0x14d432583eb083a 0x22e27c80b30156))))) (q (q (q (q (w 0x225a133c5991115 0x18d455d88930fb2 0x164c44b42698c96 0x9a433e826b9126) (w 0x130c04586d904d3 0x7bc33386bd0c96 0x2aec538408b8166 0x192c31a8891107e)) (q (w 0x2cc045824b04df 0x222c2cf825a8117 0x1664449424b84ca 0x1e0413442719116) (w 0x92c18c86d9040e 0x22c0f7864b0986 0x17443588724840f 0x166451189b30352))) (q (q (w 0x5bc0b180150086 0x219c448888b04e2 0x241413289270c6a 0x192c33b83eb083a) (w 0x664312853a8087 0x1eb437f8923019a 0x1c120ccc7af0f56 0x21545a1806b016a)) (q (w 0x134456285b301f6 0x6645a4841f01a6 0x9ac13785d9021a 0x542338425034e) (w 0x219c448824702c6 0x199c13083eb07f6 0x1af40218319067a 0x2b40f7808b040e)))) (q (q (q (w 0x10e55f82d2802b 0x7f4495408b8d8e 0x11a417288ab05a6 0x249c15d899702ae) (w 0x2d63258829047a 0x265c0ccc6090ff1 0x11a445588410b52 0x14d432589270cfa)) (q (w 0x55c53740b5816a 0x210455f82bb03df 0x249c05a84691156 0x166425785d0816b) (w 0x244435b860b03fa 0x11a415d8997121e 0x18d433588ab10a2 0x2d632586a1016a))) (q (q (w 0x81e028878b13b1 0x16bc23f89f90f2d 0x8f6179892b120e 0x253416985f30d89) (w 0xae415d8849048f 0x7f40d5424b8d2e 0x20ec05c8265932e 0x9a6325892b10de)) (q (w 0x8f412b826503e1 0x996325892b04d2 0x173c28a81ef03e1 0x19f4125892b04ca) (w 0x98c41341f18c96 0x440ab815f0f0e 0x3cc179813b10ce 0x2ac130864b07d6))))))) (q (q (q (q (q (q (w 0x265a008c6690166 0x3ce2d488470c16 0x12cc16984791239 0x241c0798abf03de) (w 0x192c33e892b135a 0x1444ec40f3834e 0x1eb4413878b1076 0x12f4174841f02be)) (q (w 0x1b1448e884b044e 0x211c4a682d314fe 0x3cc15c82bb108a 0x14d433483190022) (w 0x69c44e869703e2 0x2d419e83eb07f6 0x462d380ad0166 0x11e4361860306c1))) (q (q (w 0x26b448384b306e2 0x14634b864b1256 0xb4c53382670b51 0x96429a80510572) (w 0x19f40d384691156 0x43432583fb124e 0x224a09dc5a7016a 0x160c43383eb047a)) (q (w 0x7be32583fb00a2 0x8ce179816f0465 0xae434b82471181 0xba409e84fc847b) (w 0x1b1448e8227097a 0x232c4a682d3077a 0x248c11e87c50b06 0x95c0df89b70912)))) (q (q (q (w 0xae434b864b0cfa 0x8cc123886e837f 0x7bc14b82b9037e 0x19f41f581f1021a) (w 0x6fe34b81a70c96 0x3cc30585150b51 0x24ac028810d132e 0x3ce0d3864b0cfa)) (q (w 0x57c3d68207104d 0x89c25e82e90dd6 0x29fc362891d1096 0x2114423894d05a6) (w 0xae418c8697034e 0x26dc44841ef8576 0x12f420f87ab1246 0x19a41f582d3123a))) (q (q (w 0xfac11981ef0572 0x3cc14b8319034e 0x7be1fd833d0a6a 0x26dc48e8a510f39) (w 0x7bc435883b05a6 0xc6407982b90576 0x22740df85350cd2 0xcf41f583fb034e)) (q (w 0x169c05680110276 0xecc48e4011802a 0x249a00ac6970d8a 0xad443c413b844a) (w 0x7be41b8878837f 0x7c623485991221 0x4ec0f782079116 0x4ee00880ad037e))))) (q (q (q (q (w 0x21f40f7c6d91105 0x9ec51c8aca844b 0x366325822501b2 0x220409cc2f30271) (w 0x2c22119c58704ae 0x1eb4473878b019a 0x274c4d8850f0f56 0xfac432887d10fe)) (q (w 0x224a066c319067a 0x36411980cd0272 0x69c325867d07d6 0x2b2c291871c81b3) (w 0x894119c64b04f6 0x192c33e80d914fe 0x8cc46440d9834e 0xfac06c88890272))) (q (q (w 0x220a06cc64b0cfa 0x33436c88810b0e 0x29fc0f740cd90fa 0xad4444887d019a) (w 0x19f40d380d90273 0x29443c40d98c96 0x3660df80d9014b 0x33646f80cd1111)) (q (w 0x79c34d825d1381 0x89444441ef8ee2 0x88c0668a7f03de 0x192c33e82e505d6) (w 0x19f40d380ed0272 0x2202066c64b124e 0x21fc4e988651672 0x224209cc33d106e)))) (q (q (q (w 0x119c44e88970db2 0x4e456e8879138e 0x18d432586b708fe 0x3640df80cd0cda) (w 0x33600880ad0276 0x237c10180ed0031 0x14449585830356 0x24dc08682b5145a)) (q (w 0x1af43258677016a 0x6f4335892708ce 0xbac07680168033 0x2e40d581fd0406) (w 0x192c49580f30b06 0x6f4335892708d2 0x4f43e1405187f6 0x220417483bd0dd6))) (q (q (w 0x299c2f982271106 0xb4c0dd84890d8a 0xad443e883d129a 0x6402882b90576) (w 0x1a5c335892708ce 0x192c1f583fb019a 0x1522008c011015a 0x1e9c3d186ff0946)) (q (w 0x14623c83728033 0x24ac17281fd05a5 0x2b615d8157132e 0x119c0b989c711bd) (w 0xb4a05ac2b502c6 0x155c57b40b98b92 0x11a443440cd8022 0x155c488821901b3)))))) (q (q (q (q (q (w 0x441fa855d0abe 0x192c47f40f3819a 0x11a445288a10273 0x244431b85650ad6) (w 0x4e4438413b8aae 0x36443684690ac6 0x158c44b40d98aae 0x11a444981390432)) (q (w 0xfd4488813b01b2 0x18dc008855707f6 0x24aa008c0f3019a 0x2332066cb230172) (w 0xb40c3830d0572 0x17042c085290a56 0x5c2016c5130ca6 0x30c14140d98022))) (q (q (w 0xbf446b40f382ae 0x226209cc6530a52 0x2e430740118022 0x4ee52e85e71646) (w 0x4e207ac4a901e9 0xc3209cc5130b82 0x6160c2813d919a 0x185a0c3c3bf09f9)) (q (w 0x54c17e83730796 0x1efa0d3c5290d32 0x22d20d5c869005a 0x17040ddc86b0aea) (w 0x155c30a860f07b6 0x7be1428866837b 0x28bc449857510cd 0x4e40dd41fd82a6)))) (q (q (q (w 0x155c175899702c6 0x6ac36b81fd0273 0x36400883fb04c2 0x17a436b81bc8377) (w 0x6ec156894d02a6 0x98406c83fb0356 0x3bc53241bb8022 0x6f60d6886881df)) (q (w 0x7f644b857b10cd 0x6ee06c80110376 0x4a6128812905d5 0x265430785c10319) (w 0x25344eb85e9039e 0x94409482b9055a 0x3d4068412984c2 0x194c07ac0a704f2))) (q (q (w 0x4b44008465160a 0x98420e83fb1122 0x222c019806900f6 0x440dd81290dae) (w 0x752019c0d90aae 0x18f40d34129885a 0x17043298add145e 0xce0198894825b)) (q (w 0x4ec0d3cb411191 0x6ae2ab81ab025a 0x6ee43b857b11a9 0x10c48e801500a1) (w 0x19c4483892b071e 0x6ac07786530376 0x183c2e088c880a3 0x253443b85e90aea))))) (q (q (q (q (w 0xab42ab81530276 0x8962f98b208357 0x3bc0dd8043129a 0x2272028c0510356) (w 0x1b8444b41ab8276 0x22e42b688b4844f 0x1ffc0488163044e 0x247423c81128467)) (q (w 0x194c3388043120e 0x107427c889d047b 0x3d4582424780f6 0x22fc49481630726) (w 0x8f207ac06900f6 0x8f603d809102c6 0x91c11e80f51155 0x10741fd82330ca6))) (q (q (w 0x3d62ab81ab04c2 0x19c4119c5f30a99 0x63403485131156 0x275c4ca81cf03aa) (w 0xae4156894d085a 0x155c1fd805101ea 0x54c4a740f584c2 0x170456e82ad129a)) (q (w 0x155c542857b1196 0x3d444a41d58d2e 0xce00880d90066 0x3d643f857510c9) (w 0x1b5c0b18139113d 0x195c46f88dd02a6 0x21ea09cc3fb01ea 0x4b42958529030a)))) (q (q (q (w 0x4e432985130b82 0x4406c855707f6 0x15ec43241398066 0x4e40fe42479106) (w 0x183a09cc01101b2 0x25342e081530bd2 0xab415a80f5048e 0x4406c85570272)) (q (w 0x2ec13f40f58066 0xb6c0bd825d001e 0x1a40cf893503ae 0x213c03d86d7113e) (w 0x155c43c865705c6 0x1af4019801101b2 0x73a09cc0f504a2 0x5f408c842d13ae))) (q (q (w 0x200408cc513164e 0x4409c855710f2 0x4e606c80f50066 0x275c43d80690251) (w 0x5ee15c82ad056a 0x3642ab80f50272 0x4b446540f58066 0x4e62ab8a850af6)) (q (w 0x21bc0b986d7116d 0x228c44082b50272 0xcc00880d901ea 0x4b42ba88c881eb) (w 0x155c09d88ab10ee 0x58c0a783c28273 0x24543fb891d002a 0x3bc0dd80430ce2))))))))) (q (q (q (q (q (q (q (q (w 0x21ba00ac0510272 0x52021c8cf03aa 0x560218051056a 0x10e444823d0ff5) (w 0x245404a81d31255 0x5cc07981190ffe 0xfec0d580430cae 0x2302021c557083a)) (q (w 0x22040c8801b1032 0x10a028c8cf1146 0x3d400a805102f6 0x155c20e83fb0066) (w 0x61200ac01101b2 0xb42958529056a 0x21b432985130b82 0xb62ab87a510e2))) (q (q (w 0x17040bf813d0a51 0xce329851302d2 0xcc1758163165d 0x1af42ab83fb04a2) (w 0xcc4074043912e 0x2352019c5570276 0x10c01987eb047a 0xf8a019c41d07f6)) (q (w 0x58c0af83850756 0x250417586170c1e 0x2c4c46082510b82 0x15cc01685570066) (w 0xfec19e857f0af2 0xe9c4a383368067 0x25342f48615142a 0xab415c89d704a2)))) (q (q (q (w 0xcc44a841d112e 0x15fc2bc8573005a 0x155c1fd8015067a 0x4a200ac01101b2) (w 0x21b2016c06913ae 0xce4348871025a 0x250446b83850c2d 0x58c44986530b82)) (q (w 0xfec128899705d6 0x42ab8033112e 0x42b485610ab6 0x183a019c0150022) (w 0x1704021c1290456 0x211c2168069129a 0x1a8441d884b0262 0x21aa028c2bb055a))) (q (q (w 0x256434886d1162 0x45430785c11169 0x36603481290456 0x54c36b80951116) (w 0x253447080010aae 0xcc29a8001055a 0x44000855b0ad2 0x254443b4095802a)) (q (w 0x170444940ef90da 0x3ce094822b0c1e 0x1be08e806f01fd 0x1a4067882f10ae) (w 0x23ac3d480f300ca 0x26dc3d3879d0e52 0x156c2ab83eb0912 0x3ce10680b30002))))) (q (q (q (q (w 0x36444f809f1155 0x54c077807b01e6 0x42ad85690aae 0xab414b894d112e) (w 0x14400085610576 0x15a42ab8033012a 0x44000855b0ac2 0x10b40214051802a)) (q (w 0x220c47e8069129a 0x1a84028887b10ca 0x155c01982b5055a 0x42ad85610ad2) (w 0x2019c0150022 0xcc00880438ace 0xb4c1124011802a 0x230200ac94d0572))) (q (q (w 0x54a019c8c30ac2 0x275c1194051945e 0x63a03dc67103ce 0x157c051405b80b6) (w 0x2a3c0ff852a812b 0x194c31a863715ba 0x8da051c5930b82 0x288c448885502a2)) (q (w 0xe1c3d840d99122 0x3ce2338b3e81df 0x1aca07ac6691345 0x47c51440ef81de) (w 0x12a448282390d6e 0xe3208ac8bb02b2 0x11340e24027804e 0x4762738b4a8233)))) (q (q (q (w 0x2c02094c66f0c89 0x193c4b1412d8abe 0x4e62bb8b288263 0xe209dc5591631) (w 0x1644016403988ca 0x38626f80e0805b 0x86a044c00d0111 0xbcc59d413d84a2)) (q (w 0x1d60af807482d3 0x222070c45101c1 0x19b457f408986e2 0x5ee179840482e7) (w 0x5fe2cf84691221 0x6162be856b1195 0x3620c7c5591169 0x5444988a230242))) (q (q (w 0x1a6424b81a881b3 0x36609380d88243 0x49e21a8b331139 0x1d1c35a41918022) (w 0x3fc033882c833f 0x4b417682f706b6 0x1d843b184a30dfa 0xa5c4a68273041a)) (q (w 0xf2411d83af033e 0x48423f8373072e 0x167c31a826f0f62 0x109449388551446) (w 0x90406c816f02c6 0x1454554864b10ce 0x22440c886bd083a 0x4421a8439086e)))))) (q (q (q (q (q (w 0x4421c888b10f2 0x4b41388424825b 0x4421b84391122 0x19fc15a88f4825b) (w 0x227c0bf86850b32 0x10dc21c84350c96 0x4b6008812d016a 0x64600884371121)) (q (w 0x4b400884390431 0x5ac0c78012825b 0x169403488b71172 0x66c4458261000e) (w 0x103c1ad4007836a 0x4b444c401381fa 0x5ae27084ba825b 0x63e21b8439113d))) (q (q (w 0x9e20d4c22902d9 0x3f407c818902a2 0x18ec3e782810366 0x6ae3258467124e) (w 0x24ec06c812109ed 0x47c28284f91116 0x192c20e84a902b2 0x4b403984350872)) (q (w 0x6440cb80110322 0x644055841d0356 0x10e410340d9825a 0x49206cc01101b2) (w 0x12a428583db0576 0x10d421c8159114e 0x2214059884d0022 0x3640c8812d0156)))) (q (q (q (w 0x65e0b188de824b 0x452092c1250322 0x213400884390576 0x13e409688850166) (w 0x36409286530322 0x64409680ab15b6 0x4563c589e081b3 0x66c3f180b30439)) (q (w 0x10d421b84391666 0x4b4350841d0022 0x1a092c0d9034a 0x4421a84370872) (w 0x1e06c864b024a 0x22ec45381630725 0x1c00884370872 0x1e09680ab01b2))) (q (q (w 0x22da06cc7bf10d1 0x21b2092c86b0ad2 0x3663df80d90ae6 0x4b60d68a7d0379) (w 0x1ee06b89bd00f5 0x35e2b9855b1145 0x35c45085671181 0xce40c803281af)) (q (w 0x646423856d1095 0x6ae45285611145 0x1e003843b0021 0x73c4ca82030319) (w 0x6b618383728023 0x6ce1b6836f09e1 0x2982040c0810125 0x24ec285811f0f2a))))) (q (q (q (q (w 0x58c049c45b0942 0x6ee003888c836b 0x25320dec43f1131 0x71617482eb0452) (w 0x253435882e102b5 0x6f412d812682b7 0x10f444581bd08ba 0x4c60988910824f)) (q (w 0x10420dec2271131 0x195424d81cf87e6 0x5600a80cc83a7 0x2e649580b905c5) (w 0x13a448387270589 0x291432a83731166 0x13f2066c2d909de 0x75623f86b1150e))) (q (q (w 0x224c2d782ed140d 0x754529841b0822 0x201440588e70f92 0x13c20ffc6550cf2) (w 0x126c358820795da 0x3ac0a44219858a 0x2a7420a85b7031a 0x864529841b0822)) (q (w 0x25344c985ed0c72 0x24405c82df0572 0x7fa075c65504a2 0x54c2f689930c72) (w 0xae4156894d05a6 0x16bc0b789f08293 0x52456e892b1126 0x3ac0f788670ad2)))) (q (q (q (w 0x215441f84c50282 0x98427c8655083a 0x225454486650d2e 0x195444c8015019a) (w 0x42075c1bd024e 0x162c4eb860f0b82 0x3ae07583328023 0x24b428783bf0361)) (q (w 0xbb444a8893105a 0x294c20c85af01ae 0x17b431c8219139a 0x1954003841d14ce) (w 0xb4c4a6845f09f2 0x3b40af82ad085a 0x24644b82b90122 0x24444b82510171))) (q (q (w 0x57c17440918caa 0x16ac30a8adf07c6 0x54c2f6821914a6 0xae4156894d05a6) (w 0x291422f84f9083a 0x20b41df892c8293 0x33c16284bd09fa 0xb4c05c82530c0a)) (q (w 0x241c495847f0b92 0x2a2432a80070292 0x1e9433c880b0f92 0x225c33281ef08be) (w 0x5444b40918122 0x225a00ac6550122 0x1b8400a8091819a 0xc2c07581271132))))))) (q (q (q (q (q (q (w 0x6c41b40159132 0x6e34b8add10f2 0x172400d82d30225 0x6fc483892b0936) (w 0x89c27c8655083a 0x5636b889d002a 0x1b8436b80911139 0xb6a00ac899002a)) (q (w 0x249a00dc1e103c6 0xb4c4c9409188c2 0x19ac04840b98572 0x16dc20840cd802a) (w 0x3ae32a86b3153e 0x1bea089ca8d0d69 0x56c0ea882d0772 0xc6417485ef02be))) (q (q (w 0x222c0a9894d0282 0xdcc55d889510ce 0x18d408982ad10aa 0x44e20e840d0aae) (w 0x1f34055872900dd 0xf440ea8a4b105a 0x23b4106822f061e 0xb7c16e894d1332)) (q (w 0xe5c23f82970d62 0x3ac255879506e6 0x20fc0a0845d0c6a 0x1184048863913d6) (w 0x1f240c3882c8293 0x25417587df02be 0x52435a85af0c16 0x219c445816f0282)))) (q (q (q (w 0x21544498895107e 0x2b3420e840d0226 0x27ac3ca89110caa 0x18e407584ab08fe) (w 0x118422e80910c6a 0x1ad430582ea8227 0x253404381348283 0x42447d800f05a2)) (q (w 0xa440a082b9055a 0x44c0a78999061e 0x1e544f580eb0956 0x244431a86390146) (w 0x1954230809108ba 0x33400a812710f2 0x19542568ab6810f 0x21c230819a8123))) (q (q (w 0x33444e4087802a 0x4c2043c08704b6 0x21c00a80a388c2 0x5427c802e802b) (w 0x6d400ac891010e 0x33626b8aaa810f 0x116c075c1630a15 0x195434b80ef0213)) (q (w 0x3be00a80870942 0x128422d88f11541 0x540778af90b9a 0x4841c1837281df) (w 0x195422d81630a16 0x54043841d0942 0x15404040ef81de 0xf9405e8243001e))))) (q (q (q (q (w 0x105401382ad129a 0x2441948457153a 0x1a641f981d30d6e 0x142c1c1865506e6) (w 0x3bc22d84a102c6 0x47a013c015010e 0x54250845b02c6 0x2c4c0d54015804e)) (q (w 0x2062308910804f 0x61445285651145 0x21a42b1886e810f 0x6ea043c08710e2) (w 0x58c01c4015802a 0x25c102801c8073 0xb640a782e6803b 0xc0422f84108123))) (q (q (w 0x2f60f4835a812f 0x21e2077c45f12c1 0xc7416a41138196 0xc0426041218bb6) (w 0xbac50082e8824f 0x93c032815f0132 0xbe01788788133 0x117c034859d06c5)) (q (w 0x167435d41318602 0x225c2bc888a826b 0x233c2b388aa8283 0x56e0648aae8293) (w 0x10420c2c6310851 0x6820adc41302b6 0x61e2a6854b0092 0x2a820c6c2290371)))) (q (q (q (w 0x2b3c19c41ab892e 0x172415c86b88363 0x7b42e686b88373 0x136c25d41bb86e6) (w 0x1ac07e41bd889a 0x6343d941d381a2 0x10a4321855483ab 0x19843cf41e98cea)) (q (w 0x274a0f7c3e91132 0x100c204862704da 0x203440286ff1246 0x67c44c82970cf2) (w 0x18ac31a865f03ee 0x16b404381ef0852 0x7be223888a810f 0x22620fbc673134d))) (q (q (w 0x2234043c08703de 0x21a0f7c0ab0052 0x3f4010888d00e6 0x7540f481f703de) (w 0x136c28483a70756 0x3740e983730802 0x4a40158a5701c6 0x11fc22881631552)) (q (w 0xae24b84a9094a 0xdca043c0e3001d 0x136c0f641d3874e 0x7a63258a4683ab) (w 0x226444e83d7026d 0x47c0f4837303df 0x141426e84d50cc6 0xae015816308a2)))))) (q (q (q (q (q (w 0x47c331837307b2 0x58c228850509aa 0xf3c0f641ff87f6 0x7560ea8508841b) (w 0x7fc1fd820d0055 0x11440b181ff03aa 0x136c560802a83ab 0x11440b184a103da)) (q (w 0x24c1c183e48057 0x47c26a811b111a 0x75401586630a0a 0x12a015c45102c6) (w 0x286c02a80830662 0x11440dd800f01c6 0x88c24b80c704aa 0x144172812f0506))) (q (q (w 0x65c15a8b570ee2 0x58c0158657109e 0x7c03e402b88a2 0x2640e2882107b2) (w 0x265c07e82b9129a 0x93c03282eb05d2 0x45c1b9404b82c6 0x445a180e70672)) (q (w 0x28422881b50256 0x265c0c681e503c2 0xac11f82e9045e 0x2924331401182c6) (w 0x1144025801107ca 0x4dc44e40118056 0x7bc331404b9132 0x27c0f48011094a)))) (q (q (q (w 0x264407b40118056 0x460b184510022 0x634008801f1659 0xac2288163047e) (w 0x7e26a81aa8023 0x58c228894d103d 0x114400f801106e6 0xae31581848023)) (q (w 0xeac0fb81e90095 0x136c0b185090802 0xdca008c4510022 0x7c0088a23037a) (w 0x5b2008c16308a2 0x142200fc8870092 0x1a5c56e404b88a2 0x12e26e804a80a3))) (q (q (w 0xb9202ac4950a09 0x11a44c1406583f6 0x138c0a8808880fb 0x22626a8ace8107) (w 0x1a7434f807b1481 0x2aac2f3858b0c7a 0x24e2be88d080f7 0x1c630f861d00e1)) (q (w 0x29ea04cc0c9082d 0x118c0ce409f8196 0x239c49083fe8143 0xc0455740e79246) (w 0xcbc506411792c2 0x127c057411b8cea 0x2661818098815f 0x7d41b183d31355))))) (q (q (q (q (w 0xdc425b411f860a 0x129c03b412b86da 0xa5c4fa407786de 0x4de32781ce825f) (w 0x19ea027c157009d 0x91450941518b26 0x1934545409d813a 0x118c2c6891082db)) (q (w 0x43e2e1810e830b 0x63650f8ae50671 0x7e443801f066d 0x23a208dc11b06e5) (w 0x65e1d583a70a66 0x7da045c6730115 0x10a20cec5eb09d6 0x289a074c43301d2))) (q (q (w 0x94c1f041ab8ce6 0x6ee064898c836b 0x26e0af82530135 0x1da0dec22d0119) (w 0x2e0ac800b0182 0x2b0c217835314bd 0x96012839480ef 0x4b44398093114d)) (q (w 0x14e32580528127 0x25a03ac1e300e9 0x58c02540978cb2 0x2261fb80888097) (w 0x65a096c64d02a1 0x19a4090415189d6 0x39e17980e68243 0x56a0acc563041d)))) (q (q (q (w 0x18c08f415b8cb2 0x1be09f806e823f 0x65e44585671129 0xfec068815d0531) (w 0x24344b740d1800e 0x1fec51d8191062a 0x34408f80c1102a 0x3ec05380fd01a6)) (q (w 0x1c1fd866500d2 0x42ab843b07d6 0x40fe816308ca 0x3460fe80008183) (w 0x29c019805b001d 0x344034839301be 0x11940b180c100c2 0xe402dc00107f6))) (q (q (w 0x346003873c8183 0x226a087c2fd021d 0xc9444e411f800e 0x144c000855706e6) (w 0x8840c3415d81a2 0x22720c3c6110a9a 0x43c31581870bce 0x42ab815d0b86)) (q (w 0x304289805b07b6 0x1a7406640c181a2 0x344060889d019b 0xe443340c180b6) (w 0x16c00088950ad2 0x12e2060c0c101a3 0x15d443a410f86da 0x2974502415d918e)))))))) (q (q (q (q (q (q (w 0xf6c01c8557034e 0x1b3c01c815c830f 0x16c0008007030e 0x26fa01cc0d10182) (w 0x155c2f380cd166e 0x8c0d181d080b7 0x185c1eb830d0012 0x9242e2808f02f2)) (q (w 0x78402d87a501ae 0x65c00040238aae 0x7c409405b8072 0xe420e84e100b6) (w 0x6a44e1401f8002 0x1ec55582c501b2 0x8c00f81970bce 0x50401c800107f6))) (q (q (w 0x227200fc0010072 0x7c00380238e7a 0xe6063827a803f 0xaa02ac4d900a9) (w 0x10e40bd405b8362 0x21443c407b87d6 0x109c1d78aea810b 0x8ec28580fb0026)) (q (w 0x119c0b083dd00ce 0x13da009c18503e2 0x8ec2858479021e 0x188c52c408f88ce) (w 0xfcc24a84568183 0xfcc24a8aa481a3 0x6ec01087f081b3 0x28d2065c65d0196)))) (q (q (q (w 0x68c0e6410f8c5a 0x5760af899c8283 0x5ee2ee81930a79 0x262a02dc63100b5) (w 0x17c0eb418786e2 0xe1c0e9405f8b2e 0x6462ce892506be 0x21e20cbc4e1050d)) (q (w 0x135c55041a79442 0x6c64ed88788353 0x225a04ec09d1389 0x23d20ddc88b02fe) (w 0x71649382b5138e 0x100a0e7c4e7030d 0x13b40db41d3890e 0xfe317803e83ab))) (q (q (w 0x75e33984e715dd 0x78632e89e70961 0x79c16989c30529 0x2454477827a83c7) (w 0x37a0f2c2b51256 0x60401c406980d2 0x121c24588428073 0x60636f889a81bf)) (q (w 0x14c0f6c8971122 0x4ba029c21108ce 0x207441686af02ca 0x1b444b883c1113a) (w 0x16c44e480710412 0x1c636f889105e6 0x60201fc03f0bc1 0x1e34080412f800e))))) (q (q (q (q (w 0x1e5c23f87df01e6 0x222c4ea843900e2 0x55c07e8185009a 0xfac2b8887900e6) (w 0x224c003889b0b62 0x4bc448846702da 0x194433f40718156 0x2244233866d00e2)) (q (w 0x225c0298867025e 0x119c336867e80e3 0x222a079c12f1122 0x21e400c807b030a) (w 0x2aa403880f30ca2 0x226c2d8812f1122 0x14c4338571000e 0x1c60b68893112e))) (q (q (w 0x9cc31386ab080d 0x1e5c3f086ff11b6 0x16c42b8816f0032 0x1ee50588788033) (w 0x226c55488670032 0x46a00cc8930252 0x3c34186310016 0xec53a80dd128a)) (q (w 0x2ac505807302ae 0x115444b80e10032 0x1c4447803f13aa 0x226a005c16d00a6) (w 0x224436f801983d2 0x225c038888f0016 0x22343368af28017 0x6dc42a400b8016)))) (q (q (q (w 0x12f426184c5113a 0x1d8c06089b88077 0x2cc1a482730946 0xfe248816f0546) (w 0x1b4c00585870425 0x14e0058535042a 0x2c02981731135 0xfac21b81d28017)) (q (w 0x3da029c0071136 0x17c4085407181b6 0x21e043833480e7 0xcd2060c1e110f1) (w 0x1e1a043c08701ba 0x21e206dc26301ce 0x29a403840e19596 0x20ca038c14d14da))) (q (q (w 0x52c04e40e781e2 0x2840b58146813b 0x40c02d40f188c6 0x1374015c62d0056) (w 0x3ce24a813680b7 0x244433f864d0b51 0x2408b41018016 0x18e447289fb03e6)) (q (w 0x1664234800b1496 0x226a081cad90602 0x283a085c0071352 0x66408041178cde) (w 0x4a633981868237 0x2622097c2b310f1 0x18c431689af09ba 0x25540a78064826f)))))) (q (q (q (q (q (w 0x28c43c406585b2 0xdcc4be81a88147 0x52e1918ae8828f 0x53622f830102b5) (w 0x56e2f68ad50d89 0x632061c0c310f1 0x21e20b2c37109ce 0x544025416b84be)) (q (w 0x5b60ba887882a3 0x21e20b9c28110f1 0xaa443c417584fe 0x61615888788303) (w 0x21e205dc0bb10f1 0x195c43c40c7818e 0x63632d8878830f 0x21e20dbc2610581))) (q (q (w 0x5f443c41d384ba 0x60e0c1887882fb 0x21e20c5c2610315 0x242443c41e184ee) (w 0x6be0d7887883d3 0x21e20f7c52110f1 0x267c43c41f1855e 0x7d63fa887883e7)) (q (w 0x21e20fbc26112f5 0xfbc43c41fb8506 0x7fe3e8887883fb 0x21e2104c7cf10f1) (w 0x201c43c420d857a 0x84648a8878841f 0x21e20fcc1f910f1 0x18443c4213945a)))) (q (q (q (w 0x856519887880c3 0x21e210ccad110f1 0x2bec43c421b964a 0x8861308aae843b) (w 0x21e2111c95710f1 0x2d5c43c42258a9e 0x8a65348878844f 0x21e205fc0bf10f1)) (q (w 0x9845a1422b9396 0x4460888878845f 0x21e2001c00310f1 0x2d443c4035806a) (w 0x27e04f8878816b 0x21e2012c2610049 0x43c43c40d981b2 0x32e0658878821f))) (q (q (w 0x21e2119c90110f1 0x1a443c40398072 0x7960f2887880d3 0x21e20e2c1c510f1) (w 0x1c443c42318462 0x536130814c80e3 0x6f20b2c45102c9 0x8bc53a41338266)) (q (w 0x2c4408c8128837b 0x46626e85091532 0x182094c1f50a5d 0x57c0d3406182c6) (w 0x1a7427386c283eb 0x584114422f8ce6 0x18ac31d817282c3 0x12c1c28aa082e7))))) (q (w 0x5cc147404b89ba 0x2c625180b08453 0x1aa11bc9231525 0x8a410480210b32) (w 0x244450480fd14ea 0x3ba104c28f0c76 0xb6413c40ef818a 0x11cc6cd01f2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,125906028044340),(2,8597155608787969900692),(3,16979255381),(5,2040039),(8,16980386007),(9,136904298799249),(10,2072663),(11,103365100077108),(12,16711868540),(13,139650795937950),(14,515044718533180521813973803150),(15,123703179010133),(17,17047715961),(18,40546241087151246336802813209816137781),(19,1080990367828877417),(21,631423778013390785985061249224),(22,1040442027324833961),(23,123159597883444),(24,792729753027379335),(25,1080990369707925609),(26,140199075250228),(27,972895180477939845),(28,103365703934004),(29,1126036802550620247),(30,999917878961578119),(31,2535551290036761647530132134764573),(33,544992185599828041),(37,1148541614534877389),(39,17114202269),(40,1148557009375502524),(41,1531277205459083284),(42,8302021240249243664543),(45,631423778013390787634328690888),(47,8892362064611037708434),(48,1013428676904132660),(50,140204578824351),(52,125907571646516),(54,85767611654165),(55,5760432131980570209328342092644369),(56,972864940619735092),(57,1148544913673674942),(58,95117487751301),(59,609136927743874817037295599753),(61,136904298913844),(62,140204444647625),(63,17114144925),(64,16712007893),(65,1013423726283423879),(66,10671497268),(67,1040453574210543748),(68,9076811514592278274183),(69,9408979025751919280343),(71,42208100649953348723276749690704740508),(72,140200350449823),(73,1117024662406365289),(74,13134568225872583925796),(75,1031445275242807497),(76,9002984002601856082053),(77,1085481869137510536),(78,16174538909),(79,117110606282804),(80,9408960997608910299296),(81,136903493222452),(82,135802303709236),(83,118757994422408),(86,140204713083037),(87,8892344072205713907872),(88,15680200893645992788004),(90,139104932864052),(91,99139628564472732379062342),(92,1148557009711145149),(93,10000425012),(94,539807146797449369332682391687),(95,7969952816525661593652),(96,65289927318511755197464628),(97,10537312308),(99,10000310324),(101,972894626695389236),(102,1148550411634614491),(103,711654512695975969),(104,1031448024424554697),(106,17113088028),(107,1035953272043544681),(108,123709756710964),(109,141574248110178724484604095163747841376273),(111,954848891298914397),(112,1121499673254854708),(115,8855337954478413062225),(116,9076798001593970114721),(117,123709823844560),(119,1031441426750709917),(120,9408960997607634895005),(121,9187491979034535567556),(122,103366958029716727928602697),(127,47189460025189667374672626098035130385),(128,9187586566171582333096),(129,75264081843683856836001940),(132,123709823819984),(133,12544177830024219697172),(135,137999716352052),(136,1148541612655280180),(137,14295408692),(138,1052283189384296471174108749841),(139,9187491979034535583942),(140,9408852906269715538080),(141,631424684744662492603634557096),(142,1148538315932745878),(143,8322211925),(144,108203030288100962368938063),(145,1085491220154228896),(146,8486511172590022500448),(147,1031445275242733716),(148,73753035317174658703458356),(149,1135030266232430748),(150,1121531563320582360),(151,12684861492),(152,1031441426616492201),(153,927846536733384838),(154,8449626716386238996644),(155,5172623589486066289704840833196233),(156,107598198429891477224464425),(157,107599010140683813456879657),(158,9408965514403348095145),(160,69519728665474378209755270),(162,9408852905719624155286),(163,9408852906269581361356),(164,9371981927318366920809),(165,7969961827575354916999),(166,70126147137343280607723573),(168,1148541614534877391),(169,16174760113),(170,123706870694047),(172,2576145825245727513674255190638600),(173,77078245480487479987011759),(174,118760745910417),(176,1013428673146036276),(178,77078097834468499038855368),(180,31133566511758590756855849),(181,12013690932),(182,95119098552372),(184,136346421878869),(185,135800693096500),(186,1098981675118002228),(189,886400735609443500039457857577),(190,125905424130100),(191,16712081609),(192,12685107252),(193,125905692565556),(194,12684992564),(195,16980549684),(197,1026913085091250229),(198,16443547700),(199,1008916273667170389),(200,40546099102853962540188883482240688264),(202,8265145769249046364316),(203,9408924968811622949024),(204,1148553161084838065),(205,136905372663977),(206,1148557009375387855),(207,626473226745220430661223415968),(211,140203907088436),(212,1148541614803345624),(213,1148550411030552748),(214,1031444175731146949),(215,132502762291252),(216,12685000756),(217,1008928926440464542),(218,1085498367919530129),(219,9298010295745312423989),(220,139104395952301),(221,16711024712),(222,7969948290934929154101),(223,16980090932),(224,1148555360443572383),(225,138554572218465),(226,1139547611030290484),(228,136905372737705),(231,9408947495057036632279),(233,12550823988),(234,1148555360644817055),(235,1148538315999994006),(236,9187577558966287073376),(237,1135039062526124128),(238,16711753897),(239,631425591254555265834251837612),(240,134702859329588),(241,9408686252190030200986),(242,77078356151944172696404020),(244,990910679573217332),(245,761165517469425716),(246,16913400032),(247,118211795779636),(248,139100905914420),(249,104464343244852),(250,140203906965556),(251,1135011021691519029),(252,1148522919078559796),(253,139098959544372),(254,7896012694752540540980),(255,1031417233333706804),(259,347128062080528114399027715335780220403870),(260,75263602021143216913514548),(262,1148557009375043636),(263,7969952817075350298676),(264,140204712886324),(265,1148557009711145012),(266,1148557009375191092),(267,16783369646371238462501565343279161364),(268,1031445275242733620),(269,16711868468),(270,117109935079476),(271,136900539842632),(272,70126147096801535897665589),(273,120960709206068),(274,125905423982644),(275,972895727750635572),(276,1121515065478119476),(277,140204444549172),(279,140203706245335),(280,140198471147572),(281,132503903141940),(282,99139628415845147576156228),(283,126034243374027727887212564),(284,42374213577183544972416266449751965829),(285,1121520017173250208),(289,12483698833),(299,1121528814003601508),(309,136904834941028),(327,136905708208180),(328,1121532111197077651),(332,139654890127481),(351,16107151481),(354,140203706269886),(359,12818825246),(360,12819202207),(361,17114325164),(376,107599010100150317097787465),(389,17046642785),(392,1026937276696404133),(457,1013420428419661972),(481,8265145769249180598430),(490,132505782591689),(506,16712130662),(512,8892344072205848141984),(518,1144031963700273247),(530,16712007905),(533,999917878962077846),(536,126459139006569),(548,16711868629),(593,3481957),(602,1135030266232471708),(611,1135043453593198689),(639,105015844151461),(665,140203706269907),(673,1076488417469587590),(680,9408924972659309617328),(729,118757994446981),(774,1085498367650930864),(817,123709823836368),(860,139104060407996),(869,13208332683068834390054),(894,3514653),(916,3547421),(936,2535551290943898797158613677056029),(965,3481929),(969,123709353525384),(978,1035937876733272169),(997,17046675577),(1005,15101051056),(1012,38386973855493776128655380),(1013,1080989268317249641),(1032,16912425057),(1037,9408965512751396298927),(1050,85770296336469),(1111,16912474225),(1113,139103053717710),(1137,16107167869),(1138,13490077833),(1139,3416421),(1141,3383639),(1147,54502972711778634402384646689551360017),(1153,136903761068104),(1160,16712007896),(1161,10805313566),(1170,73753182891143743537709225),(1173,1148557009576886460),(1182,9999908916),(1183,1116974629257904180),(1185,139104060145843),(1189,968384434159108228),(1194,17114202271),(1199,1148557008100319422),(1202,139104395829405),(1211,1085495064887853192),(1215,3383655),(1217,140204444647640),(1228,1112507869511811205),(1229,14295408774),(1232,140204712845471),(1234,3449161),(1238,1148557009576632508),(1255,933434598162037657476048125972),(1256,76171219038349435975631020),(1258,125357748035653),(1265,900799097895395409),(1274,140200350318737),(1281,102763306749625409193877524),(1284,16712114228),(1288,1148550411634589886),(1294,31133234447846165530722324),(1301,604183655912936430039030988932),(1310,9150634525732254580777),(1311,1148555359906750654),(1313,9408965512754818957487),(1314,1148557009375371469),(1315,16712106199),(1318,110510717608068),(1326,140203907670193),(1329,140204444524769),(1333,75264118746180302954217619),(1338,118757994430599),(1343,136905708413157),(1344,9076770979996407218326),(1353,102762421346446116274118676),(1361,1148550411030347951),(1364,15100870713),(1365,1148555360108077278),(1366,1148550411231813822),(1378,136904298381460),(1379,9002984002601856114836),(1385,1044931332160127136),(1388,125908377215123),(1391,140201759989950),(1392,123709958062288),(1401,16712122581),(1416,123709689569481),(1421,140204444647649),(1453,118761551274134),(1454,972865490509766791),(1458,812120101089506725772310945809),(1459,7674750854956036792462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2378327 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x226211ec015111d 0xfc411c823d0532 0x266c00786390c7e 0xd6c1d883af064e) (w 0x117c1b185990b2a 0x8e61808ad911ca 0xcec023811301f1 0xd8c2c283f10472)) (q (w 0x239422f830106b6 0x102c07c423f95b2 0xfc419d804708be 0xc041ad83630b0a) (w 0x2b6411c88e508be 0x20fc151889a8483 0x1b6c07588bc848f 0x226444b845f0386))) (q (q (w 0x8fc12080250b9a 0x16642ca823906e6 0xc0432c813106c6 0x23941f9864308be) (w 0x166444c402595b2 0xc04064822101d7 0x4c61c284b68193 0x2c4409880c9024d)) (q (w 0x174a064c3f3004a 0x24940bc83d5070e 0x190c1808659026a 0x2262093c02507e6) (w 0xfc406480c50206 0x1b6c45c40c9824e 0x70c45e41038dba 0xf2c58881038206)))) (q (q (q (w 0x941f9838506e6 0x165408141278192 0x945888127029a 0x642064c0c907e6) (w 0x190c22f83010cb2 0x9456c88e507e6 0xfc411e80c8824f 0xc09840c9824e)) (q (w 0x2c440648219047a 0x191c1f983f1004a 0x127c58880bc8007 0x16404b830101a2) (w 0xc04c8ad9001e 0x4c2012c65908be 0x10ac1ad88b308f2 0x117c071832b0296))) (q (q (w 0x5408140bd80b2 0xf9a064c0bd111e 0x322023c04702ba 0x26456c800f004a) (w 0x3bc04b865908be 0x11a064c3010006 0x2b640078025074e 0xe1432c845f0132)) (q (w 0x131a023c003012e 0x34646888bb1166 0x166406880150255 0x223c02c804706be) (w 0x3c01280bd0192 0x196422f809915b2 0xc0400180ef012e 0x940758362804b))))) (q (q (q (q (w 0x2b6400780590192 0x117c32c80990602 0x29341b140258006 0x22640bf8024808f) (w 0x126c408889080b3 0xf6c04b838506e6 0x2642ca80470796 0x1640128ad90cb2)) (q (w 0xe180845f0006 0x113c08b80890671 0x9600583710cde 0x1e8a023c15f16cd) (w 0x2a4c179855d0162 0x223400f888e80b3 0x12ca04bc8910113 0x12da04cc36d06e2))) (q (q (w 0x2a0423c80a5037e 0x2d6c0b18041007a 0x44c0718a7501f2 0x88c0f783890896) (w 0x61c10981e48163 0x13740fc86c6817b 0x1ec3e588988193 0x8408781730192)) (q (w 0x7ec22880fd1136 0x223c063889102c6 0x58c113800e8193 0x223c064889108a2) (w 0x8441c7892a8193 0x1b12068c187037e 0x1ec44c40eb821e 0xf426e87ca80f7)))) (q (q (q (w 0x114444d80e301f6 0x224403d81630022 0x1b7401ec88f0192 0xe60c2803880f7) (w 0xf2064c9e301cd 0x2c406040e38616 0x21a058c1130896 0x2f40cf803901da)) (q (w 0x73c4af808b05a6 0x2b404c8373032a 0x84c108869701a2 0x6fc05880e30ce6) (w 0x223c03d889b030e 0x17a01cc03d09f2 0x226201ec22502fa 0x74c27f40398072))) (q (q (w 0x36a02fc2eb05ca 0x1ee2bb844305e6 0xe6447821b0071 0x2d72043c6df11a1) (w 0x19040ba408b82be 0x38444c40998c5a 0x79c40d82e2815b 0x5b42d440b185a6)) (q (w 0x260c23480b10306 0x74c319800b0456 0x6cc1d483e2817b 0xdca060c6c30c26) (w 0x17ac303847d072a 0x80408280c10d82 0x13c17184b50406 0x84c0fa83110122)))))) (q (q (q (q (q (w 0x66423080b114fe 0x8ac4c180bd0b3e 0x191c0e9816b1132 0xe420e80ad0c66) (w 0x5c0888099014a 0x84c44d86dd0123 0x2660888891014a 0x26444b86e11121)) (q (w 0x2252048c0910222 0x1b4444e40998016 0x13e420e8096814b 0xe4058c899015b) (w 0x2f2060c45b017b 0x17e02f80e1013e 0x27e44e86d31121 0x5444d40918122))) (q (q (w 0x226a048c0390122 0x58c02f409f813e 0x2f200bc0170122 0x29d4030800f041e) (w 0x82423281630726 0x11941c980fd00ce 0x5641fa405f82c6 0x223444e88970872)) (q (w 0x2142c9808f0772 0x82402680210312 0x3f4069828f0452 0x282444589830146) (w 0x10742128467158a 0x6fc0c2812f0072 0x8602f8163002e 0x2b1c0d683cf0039)))) (q (q (q (w 0x8740f08189082e 0x226200ec16101b2 0x74058404d803e 0x6c412181f3045a) (w 0x107407281fd0152 0x6040c2812f0072 0x3dc53a8021002e 0xe200ec07102c6)) (q (w 0x30400e4061809a 0x2b4456401d8042 0x1aa033c0390042 0x1e4c22d80cb14ea) (w 0x134033406b82c6 0x7403580390042 0x14114401d80be 0x160b1842508ce))) (q (q (w 0x55407280bf1119 0x860c2841d038e 0x2c2033cad30361 0xe420e80e5017e) (w 0x19c0e582e905a2 0x29d407e80f70042 0x1840b181850072 0x5c02f801d000a)) (q (w 0x8422d888c8043 0x1600e800500c2 0x762ab81df0fd5 0x4a401b8031001d) (w 0x740c6817d03fe 0xe420e80010aae 0x226400b8185037e 0xd40a782e10362))))) (q (q (q (q (w 0x1074002846b002e 0xf8a00ec3fb0072 0x17b4306861515be 0x155c04981f502a6) (w 0x226400082d30362 0x6040c28039003a 0x225a00ec005002e 0x6c412288910dbe)) (q (w 0x1a742ea82068043 0x2a8c2f68a430366 0x7b2018c66b14fe 0x844aa8031037e) (w 0x6fc44d8039083a 0x7416981b1000a 0x1f200ec017030a 0xcc00040219412))) (q (q (w 0xe4034802d1132 0xb60108181030a 0x219c0b8857b1131 0xe40108897005a) (w 0xc60108898805b 0x1a7451f86dd0249 0x2a8c4e884f100d2 0x6fc44d81b10bda)) (q (w 0x15444aa8039083a 0x54c0c282d30aae 0x7401680310002 0x1400b81810072) (w 0xf8c001888c803b 0x2744306861515be 0x6c416981f50bda 0x1400b81bf030a)))) (q (q (q (w 0x5c0c08153003a 0xd540f4888c8007 0xf0c27883e308f6 0x3aa016c1b315be) (w 0x184c2ea852302e6 0x17b455181b3005a 0x10740d882d303ea 0x5c0df81850072)) (q (w 0x2554001801d000a 0xe00b818102a6 0xc0df82bf1135 0xbc0518899002e) (w 0xe00e8005111a 0x216c422813f1061 0x1b7c448401d819e 0x5c0df809e805b))) (q (q (w 0x2272001c003000a 0x44c05640058da6 0x226200bc0390006 0x2262017c0171636) (w 0x227400b802f1412 0x20d40b4826a805f 0x225c0cd8867111a 0x1094233889b0376)) (q (w 0x44c0618039016a 0x13449f40318006 0x5c00180390062 0x5e00b88988063) (w 0xbc05a88af0061 0x29444d4017802e 0x17ec0108469038a 0x15940b880388043))))))) (q (q (q (q (q (q (w 0xc089888d0042 0x24f4001402190ce 0xcf40dd8898805f 0xc42b480008063) (w 0x223401088670072 0x7aa010c0030226 0xe401780310862 0xc601080690a6a)) (q (w 0xe2019c5610001 0x774462403783d6 0xe401980370ab2 0x2234018802100d2) (w 0x20c2010c0030226 0x158c43387a3022a 0x42c01a82310632 0x1b7c42288bf113e))) (q (q (w 0x47c00180c30156 0xe4010802f031e 0xbc08f86d1002e 0x76c45f40318072) (w 0xc40768983000a 0x47c00b80030bf6 0x282401c802f000e 0x47c06f87e8800f)) (q (w 0x8cc0d782d08063 0x134442d89130067 0x42c3ce88eb01ea 0x2ac01888451172) (w 0xfac00181130186 0x5c010802f031e 0xe400381bb0632 0x69c07689828063)))) (q (q (q (w 0x5c00181d9117e 0x103201bc0071412 0x10740a780ed1306 0x13650480030072) (w 0x219c41980c916c9 0xd411881a70aae 0x1e8c3c583190456 0x1e7447580f5009a)) (q (w 0x6ec00180ab00a6 0xbc0c783eb000e 0xdc00b80390042 0xcc46a40358062) (w 0x1314026803510c6 0x14c3ce88eb01ea 0xc0558031006e 0x84017818f07d6))) (q (q (w 0x1c0dd80170072 0x23640a48000800f 0xce369811e8063 0x1e9402b817d12ed) (w 0x42ab802701ae 0x31c01c88a7001e 0x8429a80030176 0xf2013c007005e)) (q (w 0x219c04388c504a2 0x1c2b585670aba 0xe4017811f004e 0x217c0a781a6806b) (w 0x131401a8001010e 0x23ac019803101ea 0xc05580530f3a 0x63c08f83eb0a6a))))) (q (q (q (q (w 0x5c01c8021005e 0x22ea000c027000e 0x1c01380010086 0x601c8017005e) (w 0x7c44886dd023d 0x44c44688990072 0x600080990006 0x19ac21284670235)) (q (w 0x91c037883e8007 0x11fc416885500da 0x28400981c101e2 0x2244090817b02c6) (w 0x1f843eb872912fe 0x1a84000850f0276 0x224c04c86690cd6 0x17ec33588670202))) (q (q (w 0x155c4c1864d0c5a 0x6ec481821f1222 0xb12003c1bb0dbe 0xec42a82cf00ca) (w 0x19ac53f88968027 0x224c0b480d4802f 0x13140094017802e 0x1e7447580f5097a)) (q (w 0x1b7c00b80b31406 0x1af41f58001090e 0x4e00384390132 0x8ec2ab89d50469) (w 0x22440b1842514c6 0x1e2c07a84bd067a 0x280c3ce87a311d6 0xc641f580010166)))) (q (q (q (w 0x4c00384390132 0xc316813c802f 0x20fa001c00b1636 0x2244001801f809e) (w 0x1c19e8013002e 0x72409c88668007 0x239c368889704d6 0xfac26880f50f56)) (q (w 0x1e21c800b112a 0x1c42a809d11c5 0xc000888b113a 0x6ea003c83f084a) (w 0xc003833d014a 0xc00240079122 0xc0524007800e 0x155c05b80fa8027))) (q (q (w 0x224421284670476 0x34c25e84d11226 0xfac18c8a1d01ea 0x1d4443340178872) (w 0x232c21281c904ae 0x1e2c44e8017116e 0x42c3ce87a311d6 0x2c00981bb0872)) (q (w 0x4059800307d6 0xc00280070922 0x37403b80a68007 0x222c09b802c800b) (w 0x19bc4c181bb0bf6 0x2c001888f08aa 0x1ea003c1bb014a 0x4b443388c902de)))))) (q (q (q (q (q (w 0x115400088d50336 0x1c001888f0cde 0x269447b4013890e 0x219c00e84fd0f8e) (w 0x13e40cc819b009e 0x19341df84870886 0x18b40ea89110aae 0x2c4c1802b097a)) (q (w 0xc44784550cde 0x8da00bc007067a 0x13f442587c50166 0x404461814300fe) (w 0x75425e801710ba 0x260c316864d0056 0x2c00083bf0026 0xc447866f08aa))) (q (q (w 0x121c0038443067a 0x7a009c82d0dbe 0x1fc425401784a6 0x19bc22a80170202) (w 0x1c19e8003111e 0x22c0074017913a 0x11540058a6b0b66 0x1b7c00b401d82be)) (q (w 0x4f40a040178026 0x27d4080862d03ee 0xa436f88d51306 0x374007805d01fa) (w 0x19bc350800b003a 0x4340de8007067a 0x4c0af83fb002e 0x4001888f08aa)))) (q (q (q (w 0x26c1d68132803b 0x3c2d9805d00ea 0xa3400281e7040a 0xbac174863103ee) (w 0x741298a471222 0x57c00b810d037a 0xfec00580010026 0x223c33784550d42)) (q (w 0x16c44840058006 0x2c003833d0cde 0x223c22a8005148e 0x198a002c89d0006) (w 0xdcc41f84a707ae 0x2aa40128401007e 0x4179889102c6 0x66c4338007067a))) (q (q (w 0x9ac001888f08aa 0x223c22a89110bf6 0xe00286d30006 0xc44b86d10009) (w 0x47c00c888e8007 0x6411e40038006 0xc44640059136 0x1e36880048007)) (q (w 0x55c06289991455 0x2bcc31c84610c9e 0x2e00180810b26 0xdca009c6d30009) (w 0x5e05780550106 0x16bc07f81b51059 0x1b2c04a82f10326 0x1d8c4bf84a30dfa))))) (q (q (q (q (w 0x2154139875d0ec2 0xecc135850f02de 0xdcc1cb83cd0476 0x2ac007847f002e) (w 0x28ac07982910822 0x2bc5548999061e 0x1441f889102c6 0x2c32780130002)) (q (w 0x11840cd8867067a 0x164c2ab8af30c72 0xc224888f0102 0x91c00381bb0132) (w 0x1435080010016 0x225c00381bb067a 0x11844c1889d000e 0x184a001c0030c9e))) (q (q (w 0xe1430940058b8a 0x2e126820a800f 0x6a009c45102a1 0x116c0b181a900aa) (w 0x168c4334017892a 0x6e22681188033 0x290a00ec4510095 0x19cc0b2401f85ae)) (q (w 0xe00188988043 0x219a012c17710cd 0x162c433402784a2 0xae03188668053) (w 0x219a016c1cd10cd 0x6940d0402f83a2 0xce0d2818a8063 0x152c2aa80310051)))) (q (q (q (w 0xa655585e70c7a 0x56a018c6730171 0x26b435981f1070a 0xd60c386970b8e) (w 0x47201bc03100a1 0x85a01cc33901ba 0x273c33c861b0c32 0xa142ba80b30912)) (q (w 0x20fa01dc44502de 0x1b04074403d92ca 0xfe33982e305d6 0x184c30b80190a86) (w 0xec4494043804e 0x10c44680d1007a 0x29142e386b9070a 0xc400783f9006e))) (q (q (w 0x1e41ef8046807b 0x11e12680330016 0x3740eb83510239 0xe402380190c2e) (w 0x6e412685c9093a 0x257c55581ab042a 0x23401e837309ce 0x3c4d0801f0062)) (q (w 0xdc0ce86730d2e 0x18c41c28042801f 0x171c018892b0d72 0x9c012802e8073) (w 0x9601580190356 0xae446803b107d 0xbe52289650072 0x8bc1fb8339007d)))))))) (q (q (q (q (q (w 0x9401d888c8073 0x127401c849b107e 0x139c0d581b9049a 0xc40d1802f06e6) (w 0x19cc34b8893003e 0x223c0078037033a 0x6aa007c891002a 0x83401a837309ce)) (q (w 0x223c0ce8673001e 0x1c35c400f802a 0xdcc2e3803114ba 0x3c003c5e7045e) (w 0x3e00a888f033a 0x222a003c19d000d 0x224c44a806d00b2 0x185c00c888d004b))) (q (q (w 0x2c12681670066 0x11fc1c2839103c6 0x259435c8943020e 0xdbc52285c7006a) (w 0x1a5c00f89a1006e 0xb2005c0310ce6 0x124020802502ce 0x24006803f1296)) (q (w 0x8bc1fb8031000e 0x11fc126895f042a 0x139c0d581b9093a 0x6ac0dc849b111a) (w 0xac449401989ce 0x6e424e849b0032 0x139c4af81ab042a 0x340ce800b06e6)))) (q (q (q (w 0xdc00780070012 0x226c4488015111e 0x1b5c44e88910dba 0x224437088971122) (w 0x54008888e800f 0xafc44d8009800e 0x360b182ea8017 0x1c009802106e5)) (q (w 0x1a007c007003a 0x3e00780118112 0x17ac30a80051479 0x65c1b94005879a) (w 0x2bc14681b7002e 0x58c027800d0fb6 0x1c013845b0002 0x6007800b0012))) (q (q (w 0x116c0b180af028d 0x3c0058aad001b 0x140064013800e 0x19dc00982d3049a) (w 0x4007800b000e 0x284426e80968003 0x1c005800109f2 0x15540228144800b)) (q (w 0x179c29986710052 0x3e26e8aab0c7a 0x4e1eb85cb0c25 0x44007832f06e6) (w 0x1416982d7049a 0x42f38007019a 0xf5c08440058016 0x3340398373093e))))) (q (q (w 0x138422d8ae0801f 0x140668373079a 0x4c00580070002 0x1400782d3049a) (w 0x2c00380010bce 0x1600480228003 0x6c04440018002 0x32005c0070002)) (w 0x1b6c44b812309c2 0x400380091136 0x1c0b180050016 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h32 h58 h64 h91 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2378327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),Z2139,Z2882⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,(R Z1338 u92 92),Z2335,(R Z3102 u92 92)⟩,⟨Z622,Z1752,Z2474,Z3341⟩,⟨Z926,(R u37 Z1913 37),Z2674,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2193,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4106,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1518,Z2367,Z3158⟩,⟨Z719,(R Z1788 u33 33),Z2579,Z3449⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1971 37),Z2691,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2231,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z496 76),Z4141,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1551,Z2387,Z3257⟩,⟨Z781,Z1822,Z2619,Z3501⟩,⟨Z1016,Z2030,Z2790,Z3757⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3979,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1288,(R u76 Z2265 76),(R u57 Z3000 57)⟩,⟨(R u76 Z545 76),(R u96 Z1646 96),Z2416,(R u64 Z3281 64)⟩,⟨(R u76 Z821 76),Z1869,Z2652,Z3568⟩,⟨(R u85 Z1060 85),Z2057,Z2824,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R Z2143 u58 58),Z2892⟩,⟨⟨Z344,Z4049,Z344,Z344⟩,(R u21 Z1456 21),Z2342,(R u57 Z3106 57)⟩,⟨(R Z669 u69 69),Z1756,(R Z2486 u128 128),Z3376⟩,⟨(R Z932 u81 81),(R u101 Z1936 101),Z2679,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2217,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1527 96),Z2371,(R u64 Z3172 64)⟩,⟨Z731,Z1799,Z2588,Z3458⟩,⟨Z992,(R u101 Z1986 101),Z2696,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,Z2252,(R u121 Z2945 121)⟩,⟨⟨(R u76 Z500 76),Z4147,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1574 u27 27) u32 32),Z2394,(R Z3261 u128 128)⟩,⟨(R (R Z803 u12 12) u32 32),Z1841,Z2639,Z3515⟩,⟨Z1031,Z2042,Z2794,Z3762⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4022,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1305,(R u76 Z2269 76),(R u57 Z3013 57)⟩,⟨(R u76 Z598 76),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2424,Z3319⟩,⟨Z894,(R u37 Z1879 37),Z2656,Z3601⟩,⟨Z1076,Z2064,Z2839,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),Z2164,Z2908⟩,⟨⟨Z377,(R (R Z4056 u27 27) u91 91),Z377,Z377⟩,(R u85 Z1487 85),Z2348,(R u57 Z3118 57)⟩,⟨Z681,(R Z1762 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3412⟩,⟨Z942,(R u101 Z1940 101),Z2683,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3909,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,Z2221,(R u121 Z2933 121)⟩,⟨⟨Z477,Z4131,Z477,Z477⟩,(R u96 Z1537 96),Z2376,Z3204⟩,⟨Z748,Z1809,Z2592,Z3488⟩,⟨Z1001,(R u101 Z1996 101),Z2764,Z3733⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,(R u96 Z1226 96),(R u76 Z2256 76),(R u121 Z2976 121)⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,(R u96 Z1582 96),Z2401,(R u64 Z3266 64)⟩,⟨(R u76 Z810 76),Z1849,Z2644,Z3524⟩,⟨Z1038,Z2047,(R Z2802 u117 117),Z3769⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4030,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1313 u58 58),(R u37 Z2284 37),(R u121 Z3036 121)⟩,⟨(R u76 Z609 76),Z1724,Z2430,Z3325⟩,⟨Z899,(R u101 Z1895 101),Z2660,Z3613⟩,⟨(R u21 Z1081 21),(R u121 Z2093 121),Z2849,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z2168,(R u57 Z2921 57)⟩,⟨⟨Z404,(R (R Z4062 u27 27) u91 91),Z404,Z404⟩,Z1506,Z2359,(R u121 Z3137 121)⟩,⟨Z695,Z1773,(R Z2562 u58 58),Z3424⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1959 37),Z2687,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,Z2225,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z486 76),Z4137,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1541 96),Z2380,(R Z3208 u128 128)⟩,⟨Z774,(R Z1814 u97 97),Z2610,Z3495⟩,⟨Z1012,Z2011,Z2771,Z3749⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3971,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1245 57),Z2261,(R u121 Z2980 121)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4166,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u96 Z1589 96),Z2412,(R u64 Z3272 64)⟩,⟨(R u76 Z816 76),Z1865,Z2648,Z3559⟩,⟨(R u21 Z1044 21),Z2052,Z2811,Z3776⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4034 u27 27) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1333,(R u101 Z2304 101),(R Z3076 u58 58)⟩,⟨(R (R u76 Z615 76) u92 92),Z1732,Z2435,Z3331⟩,⟨Z922,(R u37 Z1907 37),Z2664,Z3637⟩,⟨(R u85 Z1103 85),(R u121 Z2106 121),(R Z2855 u117 117),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1109 85),(R Z2140 u58 58),Z2886⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,(R Z1340 u92 92),Z2336,(R (R Z3103 u92 92) u128 128)⟩,⟨(R Z643 u5 5),Z1753,(R Z2482 u128 128),Z3351⟩,⟨Z927,(R u101 Z1932 101),Z2675,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2194,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1519,Z2368,(R u64 Z3160 64)⟩,⟨Z720,Z1796,Z2580,Z3451⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1972 37),Z2692,Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3950,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1216 96),Z2234,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z497 76),Z4144,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1553,Z2388,(R Z3258 u128 128)⟩,⟨Z786,Z1825,Z2626,Z3505⟩,⟨Z1018,Z2031,Z2791,Z3758⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z1290,Z2266,(R u57 Z3001 57)⟩,⟨(R u76 Z547 76),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2417,(R u64 (R Z3288 u32 32) 64)⟩,⟨(R u96 (R u76 Z822 76) 96),Z1870,Z2653,Z3569⟩,⟨(R u85 Z1062 85),Z2059,(R Z2830 u53 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,Z2150,Z2898⟩,⟨⟨(R Z347 u69 69),(R (R Z4053 u27 27) u91 91),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1464 21),Z2345,(R u57 Z3111 57)⟩,⟨(R Z670 u69 69),Z1758,(R Z2487 u128 128),Z3385⟩,⟨(R Z933 u81 81),(R u101 Z1937 101),Z2680,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z2218,(R u121 Z2930 121)⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R u96 Z1529 96),Z2372,(R u64 Z3174 64)⟩,⟨Z735,Z1800,Z2589,Z3467⟩,⟨Z994,(R u101 Z1987 101),Z2697,Z3718⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R u96 Z1222 96),(R u76 Z2253 76),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z501 76),Z4150,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1575 u27 27) u32 32),Z2395,(R Z3262 u128 128)⟩,⟨(R u96 Z806 96),Z1842,Z2641,Z3517⟩,⟨Z1034,Z2043,Z2795,Z3763⟩⟩,⟨⟨⟨Z190,Z4025,Z190,Z190⟩,(R Z1310 u58 58),Z2270,(R u121 Z3026 121)⟩,⟨(R u76 Z602 76),(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2425,Z3321⟩,⟨Z896,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2657,Z3606⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),Z2840,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3871,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),Z2165,(R Z2909 u128 128)⟩,⟨⟨Z400,(R (R Z4057 u27 27) u91 91),Z400,Z400⟩,(R u85 Z1488 85),Z2353,(R u57 Z3124 57)⟩,⟨Z684,(R Z1763 u97 97),(R u121 Z2516 121),Z3415⟩,⟨Z943,(R u101 Z1941 101),Z2684,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2222,(R u121 Z2934 121)⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,(R u96 Z1538 96),Z2377,(R Z3205 u128 128)⟩,⟨Z767,Z1810,Z2593,Z3489⟩,⟨Z1006,(R u101 Z1998 101),Z2765,Z3737⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3964,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u96 Z1228 96),Z2257,(R u121 Z2977 121)⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u96 Z1583 96),Z2406,(R u64 Z3267 64)⟩,⟨(R u96 Z811 96),Z1854,Z2645,Z3525⟩,⟨(R Z1039 u92 92),Z2048,(R Z2803 u117 117),Z3773⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4031,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1314 u58 58),(R u37 Z2287 37),(R u121 Z3037 121)⟩,⟨(R (R u76 Z612 76) u92 92),Z1726,Z2431,Z3326⟩,⟨(R Z908 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2661,Z3620⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),Z2850,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),Z2169,(R u57 Z2922 57)⟩,⟨⟨Z405,(R (R Z4063 u27 27) u91 91),Z405,Z405⟩,Z1507,Z2361,(R u121 Z3138 121)⟩,⟨Z696,Z1774,(R Z2563 u58 58),Z3427⟩,⟨Z968,(R u37 Z1960 37),Z2688,Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1195,Z2226,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z488 76),Z4138,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1542 96),Z2381,(R Z3210 u128 128)⟩,⟨Z775,(R Z1817 u97 97),Z2615,Z3496⟩,⟨Z1013,Z2022,(R Z2776 u53 53),Z3752⟩⟩,⟨⟨⟨Z177,Z3972,Z177,Z177⟩,(R (R Z1256 u17 17) u27 27),(R u76 Z2262 76),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z539 76),Z4167,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1605 u91 91),Z2413,(R u64 Z3275 64)⟩,⟨(R u96 Z817 96),Z1866,Z2649,Z3560⟩,⟨(R u21 Z1046 21),Z2054,Z2812,Z3778⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4038,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1335 u92 92),(R u101 Z2313 101),(R Z3099 u128 128)⟩,⟨(R (R u76 Z616 76) u92 92),(R Z1735 u33 33),(R u64 Z2438 64),Z3333⟩,⟨Z923,(R u37 Z1910 37),Z2665,Z3639⟩,⟨(R u85 Z1104 85),Z2117,Z2859,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R Z2141 u58 58),Z2889⟩,⟨⟨Z334,Z4047,Z334,Z334⟩,Z1409,Z2340,(R (R Z3104 u92 92) u128 128)⟩,⟨(R Z665 u69 69),Z1754,(R Z2484 u128 128),Z3372⟩,⟨Z929,(R u101 Z1933 101),Z2676,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3892,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),Z2201,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1520,Z2369,(R u64 Z3161 64)⟩,⟨Z723,Z1797,Z2583,Z3454⟩,⟨Z989,(R u37 Z1973 37),Z2693,Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1217 96),Z2235,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z498 76),Z4145,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1569,Z2389,(R Z3259 u128 128)⟩,⟨Z792,Z1839,Z2627,Z3506⟩,⟨Z1019,Z2034,Z2792,Z3759⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4017,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1294,(R u76 Z2267 76),(R u57 Z3002 57)⟩,⟨(R Z564 u91 91),(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2418,Z3317⟩,⟨(R u96 Z823 96),(R u37 Z1873 37),Z2654,Z3570⟩,⟨(R u85 Z1066 85),Z2060,(R Z2832 u53 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2154,(R Z2906 u128 128)⟩,⟨⟨(R Z352 u69 69),(R (R Z4054 u27 27) u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1475 85),Z2346,(R u57 Z3112 57)⟩,⟨Z671,(R Z1760 u97 97),Z2488,Z3390⟩,⟨(R Z934 u81 81),(R u101 Z1938 101),Z2681,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3902 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2219,(R u121 Z2931 121)⟩,⟨⟨Z466,Z4121,Z466,Z466⟩,(R u96 Z1530 96),Z2374,Z3178⟩,⟨Z742,Z1801,Z2590,Z3471⟩,⟨Z997,(R u101 Z1988 101),Z2698,Z3721⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u96 Z1223 96),Z2254,(R u121 Z2974 121)⟩,⟨⟨Z502,Z4152,Z502,Z502⟩,(R (R Z1576 u27 27) u32 32),Z2399,Z3263⟩,⟨(R u76 Z808 76),Z1843,Z2642,Z3519⟩,⟨(R Z1036 u92 92),Z2045,Z2796,Z3764⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,(R Z1311 u58 58),Z2276,(R u121 Z3027 121)⟩,⟨(R u76 Z604 76),Z1712,Z2427,Z3322⟩,⟨Z897,(R u101 Z1889 101),Z2658,Z3609⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),Z2841,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3872,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1140 21),Z2166,(R Z2910 u128 128)⟩,⟨⟨Z401,(R (R Z4058 u27 27) u91 91),Z401,Z401⟩,Z1496,Z2356,(R Z3129 u53 53)⟩,⟨Z687,Z1765,Z2541,Z3417⟩,⟨Z946,Z1957,Z2685,Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3915,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1188,Z2223,(R u121 Z2935 121)⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R u96 Z1539 96),Z2378,(R Z3206 u128 128)⟩,⟨Z771,Z1811,Z2594,Z3491⟩,⟨Z1007,(R u101 Z1999 101),Z2766,Z3742⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z3965 u27 27) u91 91),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1231,(R u76 Z2259 76),(R u121 Z2978 121)⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,(R u96 Z1587 96),Z2409,(R u64 Z3269 64)⟩,⟨(R u96 Z813 96),Z1861,Z2646,Z3534⟩,⟨(R Z1040 u92 92),Z2049,(R Z2804 u117 117),Z3774⟩⟩,⟨⟨⟨Z285,Z4032,Z285,Z285⟩,Z1319,(R u37 Z2290 37),(R u121 Z3039 121)⟩,⟨(R u76 Z613 76),Z1727,Z2433,Z3327⟩,⟨Z920,Z1905,Z2662,Z3632⟩,⟨(R u21 Z1085 21),(R u121 Z2100 121),Z2852,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1145 21),Z2170,(R u57 Z2923 57)⟩,⟨⟨Z406,(R (R Z4064 u27 27) u91 91),Z406,Z406⟩,Z1510,Z2365,(R u121 Z3143 121)⟩,⟨Z697,Z1782,(R Z2565 u58 58),Z3428⟩,⟨Z969,(R u37 Z1969 37),Z2689,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,Z2228,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z489 76),Z4139,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1544,Z2382,Z3211⟩,⟨Z777,Z1818,Z2616,Z3498⟩,⟨Z1014,Z2028,(R Z2777 u53 53),Z3754⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3977,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1268 121),Z2263,(R u121 Z2982 121)⟩,⟨(R u76 Z542 76),(R u96 Z1634 96),Z2414,(R u64 Z3276 64)⟩,⟨(R u96 Z819 96),Z1867,Z2650,Z3563⟩,⟨(R u21 Z1050 21),Z2055,Z2813,Z3780⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1336 u92 92),Z2325,(R (R Z3100 u92 92) u128 128)⟩,⟨(R (R u76 Z617 76) u92 92),Z1750,Z2457,Z3337⟩,⟨Z924,(R u37 Z1911 37),Z2666,Z3641⟩,⟨(R u85 Z1106 85),Z2135,Z2862,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3861,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1111 85),(R Z2142 u58 58),Z2891⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,Z1447,Z2341,Z3105⟩,⟨(R Z666 u69 69),Z1755,(R Z2485 u128 128),Z3375⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),Z2678,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2214,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z434 65),Z4111,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1524 u32 32),Z2370,Z3168⟩,⟨Z724,Z1798,Z2586,Z3456⟩,⟨Z990,(R u101 Z1985 101),Z2694,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1219 96),Z2237,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z499 76),Z4146,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1573,Z2392,(R Z3260 u128 128)⟩,⟨(R (R Z800 u12 12) u32 32),Z1840,Z2630,Z3509⟩,⟨Z1027,Z2035,Z2793,Z3760⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4018 u27 27) u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1296,(R u76 Z2268 76),(R u57 Z3011 57)⟩,⟨(R u76 Z593 76),(R (R u96 Z1656 96) u128 128),Z2420,Z3318⟩,⟨Z883,(R u37 Z1875 37),Z2655,Z3598⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2061,Z2837,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3866,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1130 21),Z2161,(R Z2907 u128 128)⟩,⟨⟨Z375,(R (R Z4055 u27 27) u91 91),Z375,Z375⟩,(R u85 Z1481 85),Z2347,(R u57 Z3117 57)⟩,⟨Z678,(R Z1761 u97 97),(R u57 Z2490 57),Z3399⟩,⟨Z936,(R u101 Z1939 101),Z2682,Z3661⟩⟩,⟨⟨⟨Z87,Z3906,Z87,Z87⟩,(R u85 Z1170 85),Z2220,(R u121 Z2932 121)⟩,⟨⟨Z469,Z4123,Z469,Z469⟩,Z1533,Z2375,(R Z3183 u58 58)⟩,⟨Z745,Z1808,Z2591,Z3475⟩,⟨Z1000,(R u101 Z1995 101),Z2753,Z3724⟩⟩,⟨⟨⟨Z151,Z3959,Z151,Z151⟩,(R u96 Z1225 96),Z2255,(R u121 Z2975 121)⟩,⟨⟨Z505,Z4153,Z505,Z505⟩,(R (R Z1578 u27 27) u32 32),Z2400,(R u64 Z3265 64)⟩,⟨(R u96 (R u76 Z809 76) 96),Z1844,Z2643,Z3521⟩,⟨(R Z1037 u92 92),Z2046,Z2797,Z3765⟩⟩,⟨⟨⟨Z262,Z4027,Z262,Z262⟩,(R Z1312 u58 58),(R u37 Z2278 37),(R u121 Z3028 121)⟩,⟨(R u76 Z606 76),Z1723,Z2428,Z3323⟩,⟨Z898,(R u101 Z1891 101),Z2659,Z3612⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),Z2842,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1141 21),Z2167,(R Z2911 u128 128)⟩,⟨⟨Z403,(R (R Z4061 u27 27) u91 91),Z403,Z403⟩,Z1500,Z2358,(R u121 Z3132 121)⟩,⟨Z694,Z1770,Z2548,Z3418⟩,⟨(R (R Z957 u17 17) u27 27),Z1958,Z2686,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3917,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2224,(R u121 Z2936 121)⟩,⟨⟨(R Z480 u12 12),Z4134,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1540 96),Z2379,(R Z3207 u128 128)⟩,⟨Z772,(R Z1813 u97 97),Z2606,Z3493⟩,⟨Z1011,Z2009,Z2770,Z3746⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3969,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1242 57),Z2260,(R u121 Z2979 121)⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,(R u96 Z1588 96),Z2411,(R u64 Z3270 64)⟩,⟨(R u96 (R u76 Z815 76) 96),Z1863,Z2647,Z3543⟩,⟨(R Z1041 u92 92),Z2051,Z2806,Z3775⟩⟩,⟨⟨⟨Z291,Z4033,Z291,Z291⟩,Z1332,Z2299,Z3052⟩,⟨(R (R u76 Z614 76) u92 92),Z1729,Z2434,Z3328⟩,⟨Z921,(R u37 Z1906 37),Z2663,Z3635⟩,⟨Z1102,(R u121 Z2102 121),(R Z2854 u117 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1154,Z2191,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1517,Z2366,(R u121 Z3144 121)⟩,⟨Z716,Z1785,(R Z2567 u58 58),Z3445⟩,⟨Z972,(R u37 Z1970 37),Z2690,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3945 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),Z2229,(R u121 Z2940 121)⟩,⟨⟨Z495,Z4140,Z495,Z495⟩,Z1545,Z2383,Z3237⟩,⟨Z779,Z1819,Z2618,Z3500⟩,⟨Z1015,Z2029,(R Z2778 u53 53),Z3756⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3978,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1271 121),(R u76 Z2264 76),Z2999⟩,⟨(R u76 Z543 76),(R u96 Z1635 96),Z2415,(R u64 Z3278 64)⟩,⟨(R u96 (R u76 Z820 76) 96),Z1868,Z2651,Z3564⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2056,Z2823,Z3782⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4042,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1337 u92 92),Z2329,(R (R Z3101 u92 92) u128 128)⟩,⟨Z621,Z1751,Z2472,Z3339⟩,⟨Z925,(R u37 Z1912 37),Z2667,Z3645⟩,⟨(R u85 Z1107 85),(R Z2138 u58 58),(R u64 Z2874 64),Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
