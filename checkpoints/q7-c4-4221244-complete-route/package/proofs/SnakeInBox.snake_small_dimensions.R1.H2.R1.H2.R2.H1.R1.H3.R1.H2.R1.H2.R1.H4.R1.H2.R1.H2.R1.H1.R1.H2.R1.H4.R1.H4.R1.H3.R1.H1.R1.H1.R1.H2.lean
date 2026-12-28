import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2494559 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906513101) (lf 3522869) (lf 9518817198302440767492)) (node (lf 87421443301511) (lf 123709622509781) (lf 86871887822876) (lf 87421443301511)) (node (lf 10920940892388331913224) (lf 131407143297191) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 17114325167) (lf 2007219) (lf 17114325167) (lf 17114325167))) (node (node (lf 11208351879) (lf 16040845519) (lf 3539297) (lf 11208351879)) (node (lf 120407060603027) (lf 68725987057749) (lf 1597603) (lf 120407060603027)) (node (lf 12819226791) (lf 132506789404873) (lf 12819226791) (lf 12819226791)) (node (lf 55531042054213) (lf 991319) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 24740957921293) (lf 132506252353737) (lf 3506557) (lf 24740957921293)) (node (lf 53328528793629) (lf 9298167940976811278492) (lf 1925302) (lf 53328528793629)) (node (lf 33538661720085) (lf 139104396091621) (lf 33538661720085) (lf 33538661720085)) (node (lf 127007486189767) (lf 9445872513900345000124) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 10403111059) (lf 9003002017000365523092) (lf 12080840756) (lf 10403111059)) (node (lf 1859747) (lf 12986944728738600517712) (lf 131956697071716) (lf 1859747)) (node (lf 9224227824150620029082) (lf 132507192058031) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8560262142083443769540) (lf 17249067233) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 1597575) (lf 15906611405) (lf 3195211) (lf 1597575)) (node (lf 118208171532435) (lf 123709622509721) (lf 126454307012636) (lf 118208171532435)) (node (lf 1925293) (lf 1071984270166769830) (lf 1925293) (lf 1925293)) (node (lf 140200551833775) (lf 1859795) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 13356032135) (lf 62128917192783) (lf 3457393) (lf 13356032135)) (node (lf 85837127663781805736280084) (lf 68725718556749) (lf 12215189544) (lf 85837127663781805736280084)) (node (lf 1450033) (lf 128108474212521) (lf 1450033) (lf 1450033)) (node (lf 112713432342661) (lf 17114833147) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 112709673787525) (lf 14698586323) (lf 86871082516496) (lf 112709673787525)) (node (lf 88521357631641) (lf 53332690001951) (lf 17047142526) (lf 88521357631641)) (node (lf 1387141674136010772) (lf 132507057627309) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 127007083520135) (lf 141304358887647) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 46732801122309) (lf 119311441649815) (lf 13423018056) (lf 46732801122309)) (node (lf 125905692565637) (lf 12986944727638820388896) (lf 16643981419) (lf 125905692565637)) (node (lf 12685107357) (lf 140203773452463) (lf 12685107357) (lf 12685107357)) (node (lf 8560262142083443753096) (lf 3326211) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 10000343173) (lf 7449862223) (lf 3391829) (lf 10000343173)) (node (lf 6715326495144419672198) (lf 136903762026697) (lf 12215107614) (lf 6715326495144419672198)) (node (lf 15906218149) (lf 62129454227529) (lf 15906218149) (lf 15906218149)) (node (lf 565315) (lf 16980549861) (lf 565315) (lf 565315))) (node (node (lf 110510650499207) (lf 62128917192721) (lf 3449251) (lf 110510650499207)) (node (lf 8117414157133615890572) (lf 121510733455517) (lf 1597622) (lf 8117414157133615890572)) (node (lf 11879702673) (lf 1941739) (lf 11879702673) (lf 11879702673)) (node (lf 117111747289221) (lf 16846119099) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 927837191354310790) (lf 14698569875) (lf 131951059927056) (lf 927837191354310790)) (node (lf 88521223381137) (lf 123710025162959) (lf 125357748158536) (lf 88521223381137)) (node (lf 12282405017) (lf 8855504637150434525356) (lf 12282405017) (lf 12282405017)) (node (lf 8486466154191170060422) (lf 1153061709118554302) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 117108525703317) (lf 972895731106496662) (lf 15302066276) (lf 117108525703317)) (node (lf 127005875314855) (lf 8634112179769926238370) (lf 139654083887216) (lf 127005875314855)) (node (lf 12684992669) (lf 13577312605488242360368) (lf 12684992669) (lf 12684992669)) (node (lf 1925325) (lf 3522845) (lf 1925325) (lf 1925325)))) (node (node (node (lf 4764803079) (lf 14027448463) (lf 3408225) (lf 4764803079)) (node (lf 32437673631771) (lf 14832853147) (lf 138549069316126) (lf 32437673631771)) (node (lf 11879702695) (lf 62129453998121) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 16443547829) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370117) (lf 123709085556937) (lf 3219847) (lf 110511187370117)) (node (lf 8191210140627843072142) (lf 121510330736797) (lf 15033876576) (lf 8191210140627843072142)) (node (lf 16174686353) (lf 1941613) (lf 16174686353) (lf 16174686353)) (node (lf 8412634141899923931268) (lf 208915598770236) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 7674638256168252850316) (lf 9003002018649834406084) (lf 10604445726) (lf 7674638256168252850316)) (node (lf 15100813465) (lf 140202699612375) (lf 136353804124246) (lf 15100813465)) (node (lf 1482905) (lf 62129856897103) (lf 1482905) (lf 1482905)) (node (lf 99135754527527676485861384) (lf 141304359002353) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 117110136348821) (lf 53332287332425) (lf 16107372656) (lf 117110136348821)) (node (lf 8486322024707362447522) (lf 9003074085041039229092) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819325111) (lf 9445818464107209818288) (lf 12819325111) (lf 12819325111)) (node (lf 1925339) (lf 3326251) (lf 1925339) (lf 1925339))))) (node (node (node (node (lf 1106053) (lf 14832738501) (lf 3547567) (lf 1106053)) (node (lf 118208171548823) (lf 119311441764553) (lf 12215091228) (lf 118208171548823)) (node (lf 10994736881380318609442) (lf 1071984270166999238) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 17114325151) (lf 2056419) (lf 17114325151) (lf 17114325151))) (node (node (lf 13355835527) (lf 16040714383) (lf 3391845) (lf 13355835527)) (node (lf 120409073885339) (lf 53332555767837) (lf 15436374118) (lf 120409073885339)) (node (lf 11745419407) (lf 128108608430249) (lf 11745419407) (lf 11745419407)) (node (lf 46734143692805) (lf 1040487) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 42333143965709) (lf 8855378520966094717072) (lf 3539325) (lf 42333143965709)) (node (lf 53328528793617) (lf 1826911) (lf 16107618416) (lf 53328528793617)) (node (lf 169328817643556) (lf 132507057823949) (lf 169328817643556) (lf 169328817643556)) (node (lf 113812943986823) (lf 9445872513899808129212) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 1220629) (lf 9003002018649834291348) (lf 1491096) (lf 1220629)) (node (lf 1351717) (lf 12986944728738600517664) (lf 138553766936676) (lf 1351717)) (node (lf 1548349) (lf 140203907735759) (lf 1548349) (lf 1548349)) (node (lf 7969930299079227113608) (lf 17249050865) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 1335443) (lf 15906480269) (lf 3244363) (lf 1335443)) (node (lf 118209782145171) (lf 119311441666201) (lf 131951865233436) (lf 118209782145171)) (node (lf 1532079) (lf 1071983720075411622) (lf 1532079) (lf 1532079)) (node (lf 140200551833759) (lf 1728691) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 7305658333200028598407) (lf 62128917192781) (lf 3482023) (lf 7305658333200028598407)) (node (lf 85837127663781805736230924) (lf 68725718556701) (lf 136350717116456) (lf 85837127663781805736230924)) (node (lf 62125695688745) (lf 9150634525732254580904) (lf 62125695688745) (lf 62125695688745)) (node (lf 125908377215173) (lf 16980598971) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 112710479126669) (lf 14295916691) (lf 12214992912) (lf 112710479126669)) (node (lf 88521357631633) (lf 53332689936415) (lf 15436636262) (lf 88521357631633)) (node (lf 105015642742935) (lf 139104127590605) (lf 105015642742935) (lf 105015642742935)) (node (lf 127008023109831) (lf 141304358756543) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 117108257235091) (lf 122609976533143) (lf 14228324436) (lf 117108257235091)) (node (lf 125906229436549) (lf 9445746397716005191840) (lf 16644923512) (lf 125906229436549)) (node (lf 16980091067) (lf 8855513644349823500462) (lf 16980091067) (lf 16980091067)) (node (lf 12175328519692063703106) (lf 3350935) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 11074084997) (lf 14027448519) (lf 3424597) (lf 11074084997)) (node (lf 14563877015) (lf 119311307448473) (lf 125354929586206) (lf 14563877015)) (node (lf 15906349229) (lf 66527500738601) (lf 15906349229) (lf 15906349229)) (node (lf 581699) (lf 16980549845) (lf 581699) (lf 581699))) (node (node (lf 110511187370119) (lf 123709085573321) (lf 3473785) (lf 110511187370119)) (node (lf 1302559) (lf 139103053766813) (lf 13423263816) (lf 1302559)) (node (lf 16174686383) (lf 1958123) (lf 16174686383) (lf 16174686383)) (node (lf 125907840311429) (lf 2072701) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 1187857) (lf 1531274456747122756) (lf 136349106503696) (lf 1187857)) (node (lf 10805813401) (lf 140202833862871) (lf 126457259802696) (lf 10805813401)) (node (lf 1499305) (lf 9298240007368015970476) (lf 1499305) (lf 1499305)) (node (lf 1646665) (lf 1153061709118423230) (lf 1646665) (lf 1646665))) (node (node (lf 117108257235077) (lf 999917878962077846) (lf 15436284006) (lf 117108257235077)) (node (lf 127005875364007) (lf 1603340847951945764) (lf 138555109113976) (lf 127005875364007)) (node (lf 16980091053) (lf 13577312604388730732592) (lf 16980091053) (lf 16980091053)) (node (lf 1794255) (lf 3293473) (lf 1794255) (lf 1794255)))) (node (node (node (lf 9597689991) (lf 14966972615) (lf 3473761) (lf 9597689991)) (node (lf 50029859676187) (lf 9224371956933029675162) (lf 139648580960286) (lf 50029859676187)) (node (lf 12819243183) (lf 66527500509225) (lf 12819243183) (lf 12819243183)) (node (lf 1859779) (lf 16443416757) (lf 1859779) (lf 1859779))) (node (node (lf 110511187435657) (lf 114912724066449) (lf 3391869) (lf 110511187435657)) (node (lf 8191210140077751713934) (lf 139103053717661) (lf 15302312036) (lf 8191210140077751713934)) (node (lf 12550856883) (lf 68727060930661) (lf 12550856883) (lf 12550856883)) (node (lf 1630279) (lf 208915598639164) (lf 1630279) (lf 1630279))) (node (node (lf 7674638256168252833928) (lf 8117540287063797563540) (lf 1245219) (lf 7674638256168252833928)) (node (lf 1351843) (lf 140202699579599) (lf 125359358771296) (lf 1351843)) (node (lf 1384601) (lf 62129856897071) (lf 1384601) (lf 1384601)) (node (lf 114912455614661) (lf 17249067261) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 117110136283269) (lf 66526963769429) (lf 16644243576) (lf 117110136283269)) (node (lf 1384489) (lf 9003056068993060733092) (lf 1384489) (lf 1384489)) (node (lf 17114325179) (lf 9445818464106941382832) (lf 17114325179) (lf 17114325179)) (node (lf 1053962173398220994) (lf 3391797) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 1335429) (lf 15906480325) (lf 3227975) (lf 1335429)) (node (lf 118207768879239) (lf 119311441764505) (lf 109961632350236) (lf 118207768879239)) (node (lf 1433773) (lf 1071984270166999206) (lf 1433773) (lf 1433773)) (node (lf 140200551866551) (lf 2056403) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 11208417415) (lf 1712209) (lf 3211631) (lf 11208417415)) (node (lf 981886983818403986) (lf 68725987057741) (lf 1925283) (lf 981886983818403986)) (node (lf 16040452263) (lf 132506789388489) (lf 16040452263) (lf 16040452263)) (node (lf 117111747322053) (lf 2039929) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 86321394720901) (lf 8855446076609906966672) (lf 10201726992) (lf 86321394720901)) (node (lf 53328528777233) (lf 53332690034719) (lf 16644489336) (lf 53328528777233)) (node (lf 169328817643540) (lf 139104396091597) (lf 169328817643540) (lf 169328817643540)) (node (lf 127008023060679) (lf 9445872510601273245884) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 46732801122323) (lf 1761367) (lf 1245251) (lf 46732801122323)) (node (lf 55528894308389) (lf 12986944728738600452128) (lf 136354877866086) (lf 55528894308389)) (node (lf 68723570860085) (lf 140203907735727) (lf 68723570860085) (lf 68723570860085)) (node (lf 8560226109437932765320) (lf 3227907) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 1597587) (lf 1695823) (lf 3293515) (lf 1597587)) (node (lf 118209782210711) (lf 123709622493385) (lf 136349911810076) (lf 118209782210711)) (node (lf 1532067) (lf 1908841) (lf 1532067) (lf 1532067)) (node (lf 140200551768223) (lf 1126034062429536434) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 1122313) (lf 62128917192777) (lf 3252619) (lf 1122313)) (node (lf 6936696433977169445004) (lf 123709890978005) (lf 12215287860) (lf 6936696433977169445004)) (node (lf 62125695672361) (lf 9150666052578913616040) (lf 62125695672361) (lf 62125695672361)) (node (lf 117111478853765) (lf 17114816731) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 87420906365063) (lf 14698602707) (lf 109960827043856) (lf 87420906365063)) (node (lf 10805829789) (lf 123710025195735) (lf 16644595832) (lf 10805829789)) (node (lf 855784546461073558) (lf 139104127590573) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127008023044231) (lf 140203773386943) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 117108525670547) (lf 999917878962176198) (lf 14362542166) (lf 117108525670547)) (node (lf 6641602578041397330052) (lf 9445746397715736690848) (lf 136355548954736) (lf 6641602578041397330052)) (node (lf 139100906021021) (lf 1974385) (lf 139100906021021) (lf 139100906021021)) (node (lf 1695949) (lf 3416479) (lf 1695949) (lf 1695949)))) (node (node (node (lf 13221601413) (lf 14966989007) (lf 3490133) (lf 13221601413)) (node (lf 10805780629) (lf 9150593986187708924056) (lf 131951999451166) (lf 10805780629)) (node (lf 15906218125) (lf 66528037642313) (lf 15906218125) (lf 15906218125)) (node (lf 1614019) (lf 16980549813) (lf 1614019) (lf 1614019))) (node (node (lf 84122371432581) (lf 132505178595529) (lf 3506553) (lf 84122371432581)) (node (lf 8191075032088930599054) (lf 123709890928845) (lf 14228570196) (lf 8191075032088930599054)) (node (lf 11879686289) (lf 1925347) (lf 11879686289) (lf 11879686289)) (node (lf 125908377182341) (lf 68726792364093) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 6493974569610265067656) (lf 1531274456747122708) (lf 138548129792016) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 123710025162911) (lf 131954818023496) (lf 10805813393)) (node (lf 1499289) (lf 1957999) (lf 1499289) (lf 1499289)) (node (lf 99135754527527676485877828) (lf 1153061708313116862) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 117110136316053) (lf 999917328870719638) (lf 1245291) (lf 117110136316053)) (node (lf 127005875298439) (lf 13134568226422339960868) (lf 139654620758136) (lf 127005875298439)) (node (lf 16980091037) (lf 9445818464107210014896) (lf 16980091037) (lf 16980091037)) (node (lf 1925327) (lf 3522857) (lf 1925327) (lf 1925327)))) (node (node (node (lf 10134560903) (lf 16040714439) (lf 3490145) (lf 10134560903)) (node (lf 87421711769747) (lf 1810525) (lf 1490979) (lf 87421711769747)) (node (lf 11879702671) (lf 132506789404901) (lf 11879702671) (lf 11879702671)) (node (lf 1613893) (lf 1040505) (lf 1613893) (lf 1613893))) (node (node (lf 110512261243017) (lf 132506252353741) (lf 3416479) (lf 110512261243017)) (node (lf 1318945) (lf 139103053652125) (lf 15436529766) (lf 1318945)) (node (lf 6863008549520194945170) (lf 68727060930637) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 98531217821735768159698950) (lf 9445872513900345131228) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 10134659219) (lf 9003002018649834406036) (lf 1335448) (lf 10134659219)) (node (lf 1368227) (lf 140202699579551) (lf 136354475212896) (lf 1368227)) (node (lf 2039961) (lf 110621361574202983892762670) (lf 2039961) (lf 2039961)) (node (lf 119311039013063) (lf 141304358904033) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 87421443301523) (lf 66526426865737) (lf 16912679036) (lf 87421443301523)) (node (lf 10920940892388331929636) (lf 9003074083391570215076) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12819292319) (lf 2056437) (lf 12819292319) (lf 12819292319)) (node (lf 14027432133) (lf 3424565) (lf 14027432133) (lf 14027432133))))) (node (node (node (node (lf 1597573) (lf 13758931085) (lf 3490121) (lf 1597573)) (node (lf 118209782161559) (lf 123709622509769) (lf 125354795368476) (lf 118209782161559)) (node (lf 1532077) (lf 1044962122311188646) (lf 1532077) (lf 1532077)) (node (lf 140200551866527) (lf 2056371) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 13355901063) (lf 53331750412361) (lf 3342703) (lf 13355901063)) (node (lf 981886983952621714) (lf 68725987057693) (lf 16644333688) (lf 981886983952621714)) (node (lf 16040583343) (lf 136904835899593) (lf 16040583343) (lf 16040583343)) (node (lf 125907840344261) (lf 206716307046488) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 95117487743109) (lf 14430150867) (lf 85771570872336) (lf 95117487743109)) (node (lf 1297054836638056464) (lf 69825498701911) (lf 16912924796) (lf 1297054836638056464)) (node (lf 169328347742228) (lf 139104396091565) (lf 169328347742228) (lf 169328347742228)) (node (lf 118210990497927) (lf 2089087) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 46732801187861) (lf 122610110881991) (lf 1597592) (lf 46732801187861)) (node (lf 125906229469349) (lf 12986944728738332016672) (lf 139653412798566) (lf 125906229469349)) (node (lf 68723570810909) (lf 140203773452495) (lf 68723570810909) (lf 68723570810909)) (node (lf 8560262138234951729288) (lf 3252619) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 873787397950718084) (lf 6376005711) (lf 3342667) (lf 873787397950718084)) (node (lf 118209782145159) (lf 123709622493337) (lf 138548935098396) (lf 118209782145159)) (node (lf 1053944579064430754) (lf 66527500754985) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1153025970829394080) (lf 16712114389) (lf 1153025970829394080) (lf 1153025970829394080))) (node (node (lf 40134925950983) (lf 53331750363153) (lf 3408249) (lf 40134925950983)) (node (lf 8117414157133615939732) (lf 139103053766869) (lf 1491011) (lf 8117414157133615939732)) (node (lf 62125695639569) (lf 909419) (lf 62125695639569) (lf 62125695639569)) (node (lf 125908377247941) (lf 17114816699) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 927837190414786694) (lf 14430134419) (lf 126453501706256) (lf 927837190414786694)) (node (lf 15100813471) (lf 140202833862875) (lf 116561655005256) (lf 15100813471)) (node (lf 1499317) (lf 130307497500845) (lf 1499317) (lf 1499317)) (node (lf 8486430125394151096454) (lf 1153061709118554334) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 117110136283283) (lf 999917878962176150) (lf 15033630816) (lf 117110136283283)) (node (lf 1368103) (lf 15504023779) (lf 138554572243056) (lf 1368103)) (node (lf 16980091061) (lf 13577312605488510992464) (lf 16980091061) (lf 16980091061)) (node (lf 1679555) (lf 3547567) (lf 1679555) (lf 1679555)))) (node (node (node (lf 13221666949) (lf 16040730831) (lf 3318163) (lf 13221666949)) (node (lf 7969714099905612644488) (lf 14967087323) (lf 136350046027806) (lf 7969714099905612644488)) (node (lf 7449468967) (lf 66528037642281) (lf 7449468967) (lf 7449468967)) (node (lf 1630403) (lf 16443547861) (lf 1630403) (lf 1630403))) (node (node (lf 110510650499205) (lf 114912858284177) (lf 3539321) (lf 110510650499205)) (node (lf 8191210140627843104918) (lf 139103053717709) (lf 14362787926) (lf 8191210140627843104918)) (node (lf 16174686381) (lf 2056427) (lf 16174686381) (lf 16174686381)) (node (lf 7822338331541218279556) (lf 208915598770268) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 7674566190327676371080) (lf 1531272257522401300) (lf 10470227996) (lf 7674566190327676371080)) (node (lf 10805780625) (lf 140202833862863) (lf 126458199326806) (lf 10805780625)) (node (lf 2039991) (lf 69826572574823) (lf 2039991) (lf 2039991)) (node (lf 99135754527527676485877768) (lf 1148555359906676926) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 117108525670533) (lf 1777753) (lf 1925272) (lf 117108525670533)) (node (lf 6715398561535624495238) (lf 9003074085041039229124) (lf 139654889193596) (lf 6715398561535624495238)) (node (lf 139100905906333) (lf 8892402629997261095088) (lf 139100905906333) (lf 139100905906333)) (node (lf 1794243) (lf 3309867) (lf 1794243) (lf 1794243)))) (node (node (node (lf 11208302727) (lf 13893165199) (lf 3514795) (lf 11208302727)) (node (lf 102815008792731) (lf 68725987057755) (lf 1491107) (lf 102815008792731)) (node (lf 16040468655) (lf 128108608659657) (lf 16040468655) (lf 16040468655)) (node (lf 46734412161093) (lf 991335) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 7379454317793297612932) (lf 132505178579089) (lf 3441021) (lf 7379454317793297612932)) (node (lf 18144022470673) (lf 8265136760400524181660) (lf 1491051) (lf 18144022470673)) (node (lf 1482805) (lf 68727060930605) (lf 1482805) (lf 1482805)) (node (lf 118211393167559) (lf 9445872513900345131196) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 12013707411) (lf 9002984002601856041108) (lf 11275534376) (lf 12013707411)) (node (lf 1466531) (lf 140202699514015) (lf 126459138850916) (lf 1466531)) (node (lf 1116992775226982552) (lf 140203907735783) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 119310502125705) (lf 17249067249) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 118207768879251) (lf 66526963769417) (lf 17046896766) (lf 118207768879251)) (node (lf 10920940892388331929608) (lf 1892455) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 17114325175) (lf 2007251) (lf 17114325175) (lf 17114325175)) (node (lf 14832771277) (lf 3506485) (lf 14832771277) (lf 14832771277))))))
set_option maxRecDepth 65536 in
private def p2494559 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ee0bd8181021d 0xf0a211c43d0845 0x9b21e1c3c506fa 0x10f421d43c585b6) (w 0xf3a27cc4190877 0xdfc12d44fb870a 0xea41de425b84c6 0x6b412f42638726)) (q (w 0xf6c1e044fd80f6 0x5bc1ca84ff8752 0xbae1f082ea8a03 0x10421fec43107f9) (w 0x141620c8503887a 0x12a2283c32905ed 0x117a254c15502b6 0x54e254846302a6))) (q (q (w 0x1072183c1c5060d 0x117e172841d883e 0x9c220cc41905c9 0x10c420944a9838a) (w 0x10c60d282588827 0x96a284c3a9077d 0x105c206450b834a 0x103608181eb07ee)) (q (w 0xfe2286c1c7001d 0xfea1fcc10307d6 0x1334007443d887a 0xd141e144a7894e) (w 0x107c1ff44cd857a 0x96a287c147082a 0x14460d282b900da 0x43a078c0f10611)))) (q (q (q (w 0x107c20a4185830a 0x14360cb850c882b 0xa6a081c3f70205 0x10fa050c2510142) (w 0x142a128c3bb07fa 0x57423643f78572 0x5740ab846287fb 0x14560d582fa8a27)) (q (w 0x59c15382510285 0x14661d483ce8a2f 0xbdc17d811106a5 0x146e14e826086a7) (w 0xbda27cc4f90775 0x5dc087451d8696 0xfac1f4416d82da 0xfb4208825287d3))) (q (q (w 0xfae09d838c84a7 0x1046151806704a9 0x63a282c50505c5 0x148605e851f82c6) (w 0xdd4109834903f5 0xb8a291c19706f6 0xebc08744f989f2 0x101e20f84068a4b)) (q (w 0x2209c413087d 0x2da1f2c3e707ca 0x58c1dd409f813e 0xfd61f783f487cf) (w 0xeda1f7c3ef0801 0x9440a244018672 0x107e11681d484a3 0x104e1db841304a9))))) (q (q (q (q (w 0x10a2205c40b03d5 0x10ae20d84298856 0x10fe11682310899 0x149205bc09d016d) (w 0x4ec0b04337866e 0x5861d483d08277 0x2ba226c18b07ad 0xfec0a2409d813a)) (q (w 0xffc0a240af87da 0x59c033825087db 0xfee123826e84a3 0x97a027c123009d) (w 0xaac12843ff848e 0xdec100837484a3 0x48e09180508a4b 0x26604c809b0819))) (q (q (w 0x9b204dc2d104d9 0x9c2293c24d059a 0x14ae0458529849e 0x14b60bf82d307a5) (w 0x5a60b48171021d 0xc2a16ac2d505d9 0xa041fd452f8376 0x14b61f0852c8a63)) (q (w 0x4840a5802501ed 0xd061a083be8297 0x2299c07504bd 0x10404c400187d2) (w 0x10605f80a90156 0x9ba04cc1890309 0x4bc23c40a985a6 0xcdc1e84185888a)))) (q (q (q (w 0x7c01080548313 0x5cc0b5810e803f 0xf4c1b2833687d3 0xc5c26a453587aa) (w 0xe0c17e45378636 0x48e01081228a73 0x52a010c021009d 0x37407c404f81ba)) (q (w 0x37e06f813c81f3 0x73a09ec33306d5 0x66c178414b832e 0x6de0ca81b6839f) (w 0x3da0dcc1950371 0x65c0e840dd81ba 0x746198835081ef 0x6f206dc0db01d9))) (q (q (w 0xcbc1ae40ed8326 0x6f61cb85148327 0x148a178c39b0a65 0x10240f541098212) (w 0x7ae20781ea8663 0xcc2199c40307e1 0x10b420243318872 0xd7620b83f286a3)) (q (w 0x3a0ccc199001d 0x65c0074195832a 0x66e0cd800e832f 0x3a0f7c1ef001d) (w 0x12c400741f783ee 0xfc6265800e86d7 0x7ea007c467001d 0x12840fd400d801a)))))) (q (q (q (q (q (w 0x1e00381fa87e7 0xfca004c00903f5 0x3840e741fb894a 0x386070819a839f) (w 0xfc20cdc49f06d5 0x1174007436b8946 0xfc60728146801f 0xfce21e80e50285)) (q (w 0x1c004800d094d 0xfbc0a1440389d6 0x39419d83b90886 0x74408983c08287) (w 0x9641028113877a 0xbce21182f2880b 0x43a204c3a907a5 0xb8a098c1350262))) (q (q (w 0xb74204440f858a 0x13240c18490882f 0x5f40bf849a885b 0x60c204442d885a) (w 0xf0221cc3db05ba 0x6fc1e244438412 0x126e15b843088cf 0x113c1b5804500b5)) (q (w 0x7140e381dd03be 0x11401b805a83bb 0x113e1ed840886d7 0x146a115c22b05d1) (w 0xcec17944a180c6 0xdae11d836a8947 0x5610380150371 0x1422103c39b09f9)))) (q (q (q (w 0x5ec20444a587b6 0x12c61f184a5068e 0x1462265c1c504d9 0x12c426144eb87b2) (w 0x12c626484c1093e 0x126227ec3d90811 0x66a24cc4f705ba 0xb6c0038009001a)) (q (w 0x142425882970412 0x13041ca816f09fe 0x130a258c4c70992 0x13c228ac4c707c6) (w 0x13da278c3db07c6 0x13c627884ef07be 0xc0a27bc35f07a9 0xd7c190851b838a))) (q (q (w 0x14ce12382608a47 0x14ee26482dd0921 0x14f612382830951 0x9d229fc00d032d) (w 0xc122a0c3d7009e 0x9c21b0c36101e6 0x14d22a1c1c7011e 0x6222a2c3df02f6)) (q (w 0xf7c09b813302f6 0xc841af85248267 0x6261ef835f0266 0x132e14182470995) (w 0x97c10180070371 0xa8426341b984ba 0x151e15082528a4b 0x14fe0df81c70a7d))))) (q (q (q (q (w 0xdcc215c42b05c9 0x81e12382068a93 0x97a0e7c335039d 0x49c09e433580de) (w 0x152e00e81e2824f 0xdc0d4823b03c5 0x153612781988353 0xf422a7c04b0161)) (q (w 0xadc131455186ca 0xb2c1734345868a 0x155616c826c8aa7 0xeea2abc41d0869) (w 0x4ca20ac4150882 0x21c137444186be 0xa9c0b384f88ab3 0x156e2ab82e689f3))) (q (q (w 0x6622aec3db02c1 0xbbc17c455f8066 0x1586123827085f3 0xaee0ba82bb09fd) (w 0x158e14681ab04b1 0x1596143824105d9 0x5e12c801704b9 0x159e03b81ad04b5)) (q (w 0x7061b381c10605 0xf522b4c35f079d 0x15ae1b182d785ae 0x97a2b6c11101b5) (w 0x5cc1df456f8356 0xefe1a683910752 0x80e12e820304bd 0x9ba2b8c1cb0789)))) (q (q (q (w 0xf4a2b9c26d004e 0x15ba093c3cf024e 0xe4c24d456f872e 0x79a24dc2470506) (w 0x46c1bc41c98392 0x15d6125856e8237 0xaea1a0c3910681 0xe40f142bb8726)) (q (w 0x15e612685728aef 0x16a254c24f0951 0x3ec195457b8096 0xcc10a81e28657) (w 0x12ba2bec08504e6 0x93413744af82aa 0xbec2b682f68aff 0x15d21bfc37f0712))) (q (q (w 0x12bc232456d80d6 0x9bc0e6854c88cb 0x30428244af84e6 0x3a208c2a30822) (w 0x11dc0038009001a 0x8cc11c800888ef 0x26604c81608a0b 0xb9a2a6c24d0aa9)) (q (w 0x10c22aac22f0186 0xa0c1034431856a 0x146e177851a840f 0x15d61eb838504e9) (w 0xdba24ec1550939 0x127422d458186aa 0x82c08a81d088b7 0x7461c28260822b))))))) (q (q (q (q (q (q (w 0x1572105c36507d1 0x1fc254449d82fe 0x160e1a383c28953 0x522c2c1750999) (w 0x974058825b072e 0xefe1ed83be802b 0x12a22b6c2930ad9 0xf8c2c244a98516)) (q (w 0x158e1cb85628b0b 0x622258c5150961 0x174294418983e2 0xf0c08a80b080bb) (w 0x14561268274822b 0x2e405d80c90149 0x2ee1ce84c8814b 0x12da064c3690611))) (q (q (w 0x14a626284c98742 0x112622480c50901 0x112406080c3088d 0x8c411784d4888f) (w 0x120616982748893 0xe9a26ac1c50a4d 0x116c0204315862a 0x622d80008083)) (q (w 0x40a1f2c45b07c9 0x116c1fc410388b6 0x103622d840c87f3 0xdc222dc31f0a35) (w 0x40f5451b845a 0xa5c11084768003 0x8241ed855d0812 0x5bc1ca84a50a02)))) (q (q (q (w 0x7ae15d845682df 0x5be0b7817f08c5 0x826127808b04dd 0x139a105c20b0ab9) (w 0xfea15dc39d073e 0x11c02a4395810e 0x21fdc0350262 0xa4c12d4001833e)) (q (w 0x14ba0cfc1ad00e6 0xfbc0a344e781de 0xc741824527886e 0x161e0aa84768a5f) (w 0x7c40fc81f50982 0x20e041827283e3 0x10320fac3f9084d 0x8b417041f986b6))) (q (q (w 0x1a603483e487f3 0x83e108820f06e1 0x53e230814f08c5 0x564108c1550959) (w 0x11fa1f2c14f02b3 0x5be230847d02de 0x12fa213c21108c1 0x55426144ad82aa)) (q (w 0x13060aa8482897f 0x162623781550971 0x11f42c5c155098d 0xd7c17783028b1b) (w 0x12b423a458f863a 0x12b60aa84b288eb 0x12fc23c459188d2 0x113e0bf844e8b27))))) (q (q (q (q (w 0xb407f45958976 0x165e1af83d0805b 0x14be177835f0a5d 0x166623981550979) (w 0x36a2cdc31d05ed 0xbbc2cd459d869a 0x5ee0f8817a8b37 0x5b2087c1f1021d)) (q (w 0x7c41a9416d83e2 0x5a60f8816886a7 0x1a1f4c1f107d1 0x7c4098400783e2) (w 0x260f880088263 0x4ca006c1f10019 0x7c40dc413383e2 0x15160f885448373))) (q (q (w 0x14fa220c1f10881 0x7c404c453f83e2 0x14160f885048133 0x82a1fdc1f107f5) (w 0x4ac1b941f183e2 0x66a105c36f0326 0x14d22cfc007001a 0x19c230453582fe)) (q (w 0x113c23e446188ae 0x167e004859e8b43 0x21adc35b06e1 0x20425340018346) (w 0xd34087407d80fa 0x68e0e180088103 0x31e063835d0205 0xdc204fc187013d)))) (q (q (q (w 0x143c12a41038462 0xefc0bd418781ca 0x10221a6c3d30387 0x8861d483d10442) (w 0x1312000c1910001 0xd7623d819182aa 0xbea1dfc5130742 0xd7217dc2f70b3a)) (q (w 0xe4417d435d8a26 0x10261b4855c85f7 0x10605580430081 0xfa40b9817b0811) (w 0x2ae0d3851c8087 0x5b40bb83650131 0x5de18e82f88133 0xf041e183ab0101))) (q (q (w 0xd640fc408182da 0x7e614384d482db 0xe5217cc2d90a29 0xf6404c4359850a) (w 0x2061c880808133 0x5b2002c00507f5 0x35c002416d865e 0x95e0d08256800b)) (q (w 0x14221c3c3870299 0x63405243958886 0x6360fa8192814b 0x64e0ed81fd036d) (w 0x13fa0dbc43d07e1 0x1dc05841db8086 0xc7c0de41f5808a 0x1b404e41bd85de)))))) (q (q (q (q (q (w 0x240068194813b 0x6560da81af03f6 0x6be18a822d0ab5 0x11c218ac0990999) (w 0xeae07180e5037a 0x7c60b9817b03e1 0x5ea0dbc063036d 0x37a1f4c17f093e)) (q (w 0x17e1c6826100be 0xb206fc2cf0ad1 0x7ec0cc402d8252 0x7ee0aa846a8333) (w 0x98624f815508b9 0x167a1c6c155001d 0xa4c12c43f18b0e 0xa4c2b743fb8356))) (q (q (w 0x84603a82108813 0x11ca064c0f30191 0x68c0f1443d873e 0x110e2ab83a68347) (w 0x3a22ec07306fd 0x5e409d400f80f6 0xc0410e813c80f7 0xe141c38275024a)) (q (w 0x9b2092c3d307aa 0x43a09dc2d3050e 0xebc1b083030212 0x11041e88383075a) (w 0x4260bf83df06be 0x4f629683850275 0x5e6123828104d9 0xd8612d845d04b1)))) (q (q (q (w 0x3721c3c3190a35 0xebe18283030052 0x11b222ec27d08d1 0x5cc1e1449f8742) (w 0x55c23d4173868e 0xa1c0df826c868f 0xe2418543c385a2 0x72c18144c584da)) (q (w 0xa429744cd86ce 0x5b41b740298b1e 0xdbe14482ec82db 0xd061d483d90681) (w 0x2e410f82230ae9 0x1a60328068843f 0xb82111c2130295 0xb4c1b744d58596))) (q (q (w 0xcf41db436f87c2 0xede1698530867b 0x24411180cf05a9 0x66a048c26f04da) (w 0x5fc1ea40cf871a 0xb4c0a58091043a 0x5f40a6409187c2 0xaa419e417d811a)) (q (w 0x21e043819a843b 0xb820cdc39b04b1 0xa4412c42238542 0xbd40a083b88523) (w 0x140c211843b04ae 0xb442b942578342 0xb4616685728553 0x79216ac0d905d5))))) (q (q (q (q (w 0x4c0f242eb8476 0xbdc088820101b6 0x1cc12f401386a6 0x3400380ce81b7) (w 0xeea088c2390a0a 0xac400341e58876 0x72c04d425f8572 0xbd61cd83348137)) (q (w 0xbd2053c299014d 0xb342bf424b8496 0x36e0d680da85eb 0x7b60f681f30581) (w 0xbde29f81bf000d 0x4b618c812d06e5 0xc662a685790295 0xba219ac08d04e9))) (q (q (w 0xa14136433d8886 0x4c402a4353848e 0xdce1ef856880ab 0xf12026c04d0169) (w 0xe3610b821309f6 0x8821e2c41504a9 0xf6c1a641c38386 0x70e1ed81c2869b)) (q (w 0x157a20ac03303c5 0xb6c27540398072 0x64076442386c6 0x9c200cc1d503b2) (w 0xeb409340ed839a 0xe5c0da8532824f 0x13ae1ef84f683b3 0xd12148c38f0521)))) (q (q (q (w 0x10ec1dc434587b2 0x13de18d83a6871f 0x3e03a806f001d 0x2aa002c1070009) (w 0xe5c1fd406f8722 0x2ae146843080eb 0xb421b7c0d906dd 0xb6c1c6424d849a)) (q (w 0x87e16f821e85a3 0x94a043c085010d 0xe5c1b041a18342 0x10605f804084a7) (w 0x142a048c09101ed 0x47402840bf80da 0x1ea02bc05b00ae 0x1ee1d881690146))) (q (q (w 0xddc1828119075d 0xf741d680de8147 0xbbc18f830681bf 0x466169857281ef) (w 0x3ac07381930145 0x166c0bb82ef0606 0x158a051c399063a 0xbaa073c249055a)) (q (w 0x6ac00940eb834e 0x4e1cb82ef037a 0xa2403f824f0151 0x8c406182e88153) (w 0x5de0d8825a823b 0xfaa0c9c37d079d 0xf5a087c10f066e 0x4b20d3c2750602)))))))) (q (q (q (q (q (q (q (w 0xc7c009412d867e 0x6f60fe825a8027 0x12da093c1f3024d 0x220fec46d02aa) (w 0xf4a118c24d0552 0x1ac067424d875a 0xb7e15a81768553 0x952076c08501d9)) (q (w 0x1b406742e98542 0x284286406d80ee 0x33a050c3ad05b2 0xa2c25481c5082a) (w 0xc0e15a850a85d7 0x33a182c27b0821 0x135a183c08f0116 0xbda19fc3a1073e))) (q (q (w 0xa1c045852b05ea 0xa36146830285eb 0x14ca181c1670789 0xb3c1264361872e) (w 0x7d404e80ce859f 0xdde07282f2813b 0x5da053c0a70159 0x95a056c00704be)) (q (w 0xb5a0bbc3110676 0x21c257425786ce 0x21c03f84ae810f 0x6660038198810f) (w 0xb5e1b382db0a31 0x662188c44908a1 0xaf41f840098012 0xadc1f841998566)))) (q (q (q (w 0xe360ed82af855e 0x9621c7c33b071d 0x7fc0cf4399832a 0xec62008378875f) (w 0x15ea1e2c07107ed 0x2fa1f5c0d50272 0x2da05fc2b90506 0x3340c182dd0112)) (q (w 0x12c00f809c8113 0xdf40e8401f8572 0x2de0df857c813b 0x6fe14981ab04a5) (w 0xf4203cc079084d 0xc6208dc3650236 0x14e20e8c1f305b2 0x1cc16f425386fa))) (q (q (w 0xf8c0b9428f851e 0xdbc1f082d082e7 0xc661cd842685bf 0x57a0a8c151084d) (w 0xbc4213415f827e 0xd96258842685e3 0xdfa1cdc501084d 0x81c213437f827e)) (q (w 0xf4609f8460840f 0x17a17dc13f05f5 0x66c213405f827e 0x92e12584268337) (w 0x109a007c00f084d 0x4fc00940a38146 0x4fe09f81be8027 0xc0a0dfc28903a1))))) (q (q (q (q (w 0x139c0eb41d18556 0xae41f840ff81fe 0x150418441d78562 0xd9c07883830712) (w 0x3c60e582db099a 0x49a088c2330221 0xbb42b2811103f2 0xe5c1cc411185a6)) (q (w 0x7142bb82ea824f 0x20e16e808283f3 0xc8c262804f07ad 0xe1413981c106ce) (w 0x13e0e2826d0712 0x70614b81ff0805 0x8ce123828308cd 0xa4415d83a309c9))) (q (q (w 0x2ac1be852d034a 0xa1c02e81c5048e 0xdf4296847f051a 0xa3403582470156) (w 0xdf4296847e80bb 0x150c067819f002e 0x5a055c287048e 0xe74055429186fa)) (q (w 0x129c0cf847a8157 0xa1c12385430156 0x17417a40ab82ae 0x33a005c0ab0016) (w 0x158200ec1e3003a 0x2ae0e3805d8a96 0x67c035826103dd 0x2e005846282af)))) (q (q (q (w 0x8e40d280ab02ae 0x33a055c28d050e 0x2ac12382870462 0x2e005806b033e) (w 0x8c412d81ad019d 0xa1c05582470016 0x15fc030829a82af 0xf0c0ab800d059a)) (q (w 0x2ac005825d06fa 0xfc2005c247050e 0xad415682470786 0xb641e7400b8016) (w 0x29c058400d875a 0xb52030c10702e2 0x2ae169836f03fe 0x1022058c3fd09b1))) (q (q (w 0x91c294410780e2 0xe414981e9064e 0x55413081ab0ada 0x5c60aa852882af) (w 0xb020cfc3270321 0x117c1f641ad83fe 0x1f424b80c10592 0x6420f7c2a702ce)) (q (w 0x84c00341918a26 0x84c009833e800f 0x91c0ff8009046a 0x6442b6824902ae) (w 0x8c6095835a8027 0xcfa057c167015d 0x91c009813f063e 0x84c00440138322)))))) (q (q (q (q (q (w 0xca428381e70402 0xe2414981ab072e 0x15b413080390492 0x1bc003400982ae) (w 0x1e1c481e706fe 0xd5c163842b06e1 0x114c24680c5025e 0x12ac26e84ed09ca)) (q (w 0xc9c0b8406f8162 0xa4c0d58013000e 0x9840ab8039048e 0x564004856d0492) (w 0xad428281a2800f 0xcc03a81ab01ce 0x1c06d856d019e 0x722004c3970526))) (q (q (w 0xa5c0d64013863e 0x2dc13981e3055e 0xcc1498085038e 0xcc009833f0073) (w 0x36c2b680cf0012 0x41c03a83970526 0x106205bc1ab000e 0x125c05780c10592)) (q (w 0x2be26e848d09e6 0x18c04a80b502ba 0xfc414b82990162 0x84c0138023055e) (w 0xe414e856f05e2 0x36c2b680cf0012 0x6ac08383970526 0x1d40ff8225016e)))) (q (q (q (w 0x1340574023800e 0x13cc14c81ef01ae 0xabc12283f10382 0x13740ff8225053a) (w 0x42c0524027891a 0x1292026c44d01f2 0x10a4118804102c6 0x108420d83390666)) (q (w 0x13a416482e50a92 0xaa020c0c5025e 0x10424b807d009a 0x114c03784f50752) (w 0x8540f682170432 0x9c0f9820d046e 0x13b4272848d0956 0x79c186832709ba))) (q (q (w 0xbc423282250046 0x4c14e856f00c6 0xe405b80b10066 0x36c2b680cf0012) (w 0x41c03a83970526 0x260ad81ab000e 0x2dc004819f03d1 0x6ac2b680cf0066)) (q (w 0x1c149839701b6 0x78401981968013 0x71c19f402383d2 0xc94019801303ce) (w 0x6ac14981910012 0xb0401e82fa8027 0x65c0fb80e103ce 0x8c0ff82410026))))) (q (q (q (q (w 0x1d406d8009064a 0xa4c00382f1020e 0x6ac1cb82610ada 0x261ef8550800f) (w 0x153a009c3dd0ad5 0x8b411140238572 0xae1448558804f 0xce127808b04e9)) (q (w 0x11aa01cc06904a9 0x1174267403d84fa 0xd2c1f8403d807a 0x9b404982748083) (w 0x1a61ce847a809b 0x5fc23f839d068d 0x11fc289806880df 0x11140c2810280d3))) (q (q (w 0xa84209407588f2 0x24e29284b480fb 0xc4204ac1c50275 0x95425a40a5887e) (w 0x124408e844a815f 0x86402840b18972 0x41409a800500b6 0xef2002c03501ae)) (q (w 0xe0c1b94035880a 0x12e205ac2db099a 0xa2416f40b782fe 0x35e1d48394818b) (w 0x36e15e82b30b3d 0x2b203dc10d00f5 0x8fc1f5407780ee 0x13e16d804e815b)))) (q (q (q (w 0x2aa070c2870221 0x60400440ab8512 0x39e13f81ae8013 0x21a07cc3a90699) (w 0xcbc0c6408784c2 0x41e14581f88207 0x9a001c0030009 0x5ec126400584f2)) (q (w 0x7e065801e804f 0x37201ac3930069 0x3ec19640cb81f6 0xfe07d803e81bb) (w 0x103a07dc0fb02bd 0x12840a4410d853e 0xce41dc411183ca 0xe5c08880e305fa))) (q (q (w 0x48406540e38876 0x48615081a08223 0x9bc19a81dd0529 0xa5209ac2ff0a26) (w 0xf5c180827306d6 0x4c400f8135070a 0x84067816900a6 0xf8428980f501e6)) (q (w 0x27c0aa84eb024a 0x33410f80b90112 0x32c0a9401f8316 0x15a41af83830616) (w 0x14e1ec83148043 0x6e02d801b00b1 0x11da008c011007d 0xdda02dc2ad056a))))))) (q (q (q (q (q (q (w 0x27e23880898676 0x28205cc25f0acd 0x8cc05c854d0562 0x32e044842e8143) (w 0x66408f80810229 0x5d40b08221031e 0x3360da83fe8103 0x512001c0470005)) (q (w 0x7c41a0404782ca 0x19c151818681e7 0x5fc263411f84f6 0xd8c168837a8263) (w 0xb640208262826b 0x1060e180f9055e 0xf04102816b00bd 0xea41cd811304c6))) (q (q (w 0xb5c1c6405f8726 0x160c29a41138726 0x9c0c180028277 0x21c1f88243059e) (w 0x314144836f0156 0x94a001c2d304c2 0x9e1a780e90366 0x3a612b82cf07e1)) (q (w 0xedc2968291060d 0xfc209fc2470502 0xfc2062c0c5037e 0x4c1e98149875a) (w 0xc2c01284808027 0xe0c1af84fb0042 0xde2010c2d30ad2 0xfc411e80258692)))) (q (q (q (w 0x1352010c0210396 0xa8408e4157844e 0x19e03381d0823b 0x56623e843908b1) (w 0xa7c15283b502d9 0x576114855282b7 0xfc416c82b30275 0xf6421180530132)) (q (w 0x26613d858880a7 0x11f422c811d0889 0x128c0a0807c823b 0x11f4238838f0676) (w 0x12f203ec3a7085e 0x66415f413b873e 0x3e40ed80d705b2 0xb5c13080430722))) (q (q (w 0x2d41f840d787b6 0x2d61af83df001a 0x11e4234817708e1 0x57e1cf859881f3) (w 0x33c01981df0411 0x952018c0370062 0x6dc08a403780ca 0x47c24180d301b6)) (q (w 0x35c1ed84bb05ae 0x10bc0af82610086 0x54c04c8317074e 0x6a405840438972) (w 0x13c043808307e2 0x13e0e2828b0a9a 0x1034017812b0201 0x55c162840b0072))))) (q (q (q (q (w 0x45c081403988ca 0x1961c3820f01fa 0x194095812f018d 0xeec0b281410072) (w 0x14057812d067a 0x13c259822d043a 0x10dc1fa82ff078e 0x1074217843b0a06)) (q (w 0xe9c2198429086a 0x131c1288475062e 0x10c25c80930132 0x151a027c15302be) (w 0x12cc1128107033a 0x13c161800505c2 0x12e402184c70126 0x10d420e842f02be))) (q (q (w 0x54c04c8317074e 0xe040d3814c8087 0x196068854e809f 0xe2021c1550085) (w 0xeec17481650282 0x874002822d025a 0x10ec281843707ea 0x10a421a841d085e)) (q (w 0xa8418b83a70866 0x3540db8080800b 0xc14238807508ae 0x12740bf82c306aa) (w 0x35c1ed8463089e 0x10bc0af826108fa 0xc5c1d384330852 0x56402181530132)))) (q (q (q (w 0x1ec02a40398086 0x3ac06783f1008a 0xc606a80310066 0xfc40c7802d01d5) (w 0x5a401882d90792 0xda407780f50246 0x116c07b831f06ce 0x1bc03e80d5038a)) (q (w 0x1408e845708d2 0x57c13080b308c6 0x10d420e843707ea 0xecc23a8317074e) (w 0x5f2002c15304a2 0xe141c583d70602 0x118c046827304de 0xb616e83a5052a))) (q (q (w 0xfc2018c04308c5 0xba41b383d1003e 0xe141c583d702fa 0xc4046833505f2) (w 0xb74216802d038a 0xf1c01c800508b2 0x10bc281815f04c2 0x54c04c8317074e)) (q (w 0x16021846f0086 0x160028479097e 0xf8406c80e10005 0x7e002815f0007) (w 0x141d4852d08c5 0xb600f847d003e 0xda419b802701f1 0xf540748095060e)))))) (q (q (q (q (q (w 0x14b40bf8385024a 0xe9c217846307c2 0x14169815f04c2 0xb400f8153062e) (w 0x118c0e2813c804f 0x140af8027007a 0x7c23c4005803e 0xf941d081fd000a)) (q (w 0xeb404d83f0800b 0x140fd401f870a 0xb6152822a804f 0x1600280270969) (w 0xfc42c284c108ad 0x108c16182d9060a 0xefc00281fd09fa 0x5ba013c5890b1a))) (q (q (w 0x7f41b283c702a2 0x141b683c7077e 0x11041f3818e8063 0x10bc15081e48067) (w 0x12f401584728073 0xf1c013853a8057 0x142c684fd0062 0x121c1828492804f)) (q (w 0xf4429380e509b6 0x14c0f881550682 0x13f420b82c3004e 0x13c401883a70b1a) (w 0xdb40a98261078e 0x57a013c099000a 0x57a01ec00509d6 0x107417180bd0066)))) (q (q (q (w 0xe9c21784350876 0x141ef82c304c2 0x9c01e85890542 0x36c0b940278132) (w 0x47c0bf85450906 0x98421180f30b2a 0xce018800502a6 0x10b42c283050905)) (q (w 0xb0c16c83f102fe 0x108c01883c70066 0x9c05b80050262 0x3fc01780008063) (w 0x12cc16582c503aa 0x13429182e10376 0xec427d8383044a 0x118c09d835f0ad2))) (q (q (w 0x5fc2a2842d026e 0x101c20e803707be 0x10d41fa85030876 0xf1c1d38437085e) (w 0x11d4002815304c2 0x92000c3e50542 0xb8411283e90266 0xf2c161800504c2)) (q (w 0xb6416d83f1079a 0x162415080010886 0x601380990062 0x9629780290221) (w 0x61d0800103f9 0x4e16983dd0025 0xf541c2835f0055 0x9e16983dd07a6))))) (q (q (q (q (w 0xd7c00980ab0879 0x1416983dd07aa 0x4e00083a103fa 0x2ac06c80e10189) (w 0x5fc07d402987ba 0x141d28029005f 0x2ac00f402982a6 0xf7416985690512)) (q (w 0x141d28029005e 0x7f400983e502a6 0x4ea000c0010742 0xc3c2cc401382fe) (w 0x86c0a4401f82a6 0x13ac0c4858f0b2e 0x9425984bb07be 0x98400f81090976))) (q (q (w 0xc4c18d830d000a 0x60a98001003f 0x147a014c3430169 0xf7c231803901a6) (w 0x409480050906 0xe8401881fc805f 0x984084802e8063 0xbe002815f063a)) (q (w 0xe9c01781090049 0x264018826100ce 0x140af831d02a6 0x42401480a2804b) (w 0xd7c130831d004a 0xe8400281fd02be 0xb8c2908038804b 0xf7c0bf84eb0586)))) (q (q (q (w 0x10d420e82a10976 0xdd419085908053 0x394179833907be 0xe9c21780290242) (w 0xc40af835f0252 0x140a980010132 0x7c2c483e5004a 0x37c010401f82a6)) (q (w 0x8608283dd06be 0x7f41cf8013004d 0x4e00f83a1000a 0xf540bf80210a89) (w 0x9841ee82d306be 0x140fe80010252 0x6009801f0742 0x600084b503f6))) (q (q (w 0x21c2b882af002d 0x161c98247050a 0x44a009c27f08d1 0x27200bc26107b6) (w 0x144417b401f8362 0xa0c05c80a10a1a 0x332010c2610466 0x32c27b4025872e)) (q (w 0x130c25984bb04fe 0x1426380278a6e 0xa140438073004a 0x409d84cb02a6) (w 0x1682002c4630972 0xa6000800506b2 0xbe00083590879 0xed423882ef01c5))))))))) (q (q (q (q (q (q (w 0x64105819d0676 0x102c1988351084a 0xb419e810d02ba 0x101c21b83ef085e) (w 0x10cc2148435083a 0x6617f822d074e 0x1b4299809d009d 0x72c20f81d7033a)) (q (w 0x91c13a81bb039a 0xc6012809e805b 0x43c0b1810b014d 0xbbc0ec81b501c6) (w 0xfbc2178247072e 0x7d2019c261086e 0x324078816903ae 0xc4134803301ba))) (q (q (w 0x22c036804500c2 0x1114016808f060e 0x2f406080c308ae 0xf1c1d284590032) (w 0x11941328475048e 0xe9c21a8407085e 0x11a40a985370026 0x5fc017800106b2)) (q (w 0xa9c1dd401984c2 0x234016845702ce 0x10ec234802f0032 0xe9c21a8407085e) (w 0x14dc00083590026 0x14014817f02a6 0x14000835908f2 0x4c265843c8027)))) (q (q (q (w 0x11bc002800106b2 0x16000800506b2 0x4e0a5832b0269 0x15c40c9800d0371) (w 0x151409b801306be 0x33c039802507be 0xd4c137857300fe 0x412383a5050a)) (q (w 0x118c130800502a6 0x34265813a801b 0x13ac21e400d8002 0x41ac800502fe) (w 0xa002c3e5001a 0x4ec04d83f101be 0x118c05480cf051e 0x1414082470232))) (q (q (w 0x16c09f40038002 0x91c1ac802b0136 0xbfc048400d8502 0x22c0bc800b001a) (w 0xa041238119076e 0x40018359000a 0x1602080348007 0x192005c0c103d5)) (q (w 0xf6c002400d80e2 0x91c1d48345056e 0x73c02f400584c2 0xadc1ed80170082) (w 0x4e1308247068a 0x80a00bc19506c1 0xc6412382850422 0x11e40aa80128033))))) (q (q (q (q (w 0xb0c00080e709de 0xc16d82d907e2 0x58c1f984e28027 0x75c038800d002e) (w 0x15540608455091e 0xf1c14280050932 0xb6c16c83f10586 0x11f40058458804b)) (q (w 0xb740008013004a 0x10d420e842f0006 0x9fc0a9831b074e 0x58c1f984e08017) (w 0x122c038800d002e 0x13e423c80a5053a 0x407382e705c6 0xb6c16c83f10586))) (q (q (w 0x107421781d30006 0x54c18d83a7086a 0x9a006c00b04fe 0x5540eb8071002e) (w 0x74c00182d905b6 0x4e000800b02a6 0xb84243829d024d 0x96245822d0112)) (q (w 0x30415383f90929 0xa140098024804f 0xb6416d8001048e 0x2c0068027085e) (w 0xc6c1d38435083a 0xb0c16e827f02a6 0x56c0a240138006 0x96023822d025a)))) (q (q (q (w 0x38c18583b50b01 0x9423982ef01ea 0x18c036826708c6 0xe5c0ca801704b2) (w 0x10bc23282d9048e 0x10cc214843707de 0x34013845703ae 0xb6c00082dd0016)) (q (w 0x4c23c822d05c2 0xc6c1d38435083a 0xc161827f02a6 0x58c0318022802f) (w 0x11c40728143028e 0x115c2aa8445002e 0x9c009847908b2 0x4005800d017a))) (q (q (w 0xb641f882dd0586 0x10dc1f7800305b6 0xc6c1d38435083a 0x53a005c27f02a6) (w 0xfc4005800d8032 0x400182db05b2 0xfc41a2858c8017 0x400182db05b2)) (q (w 0x46c0b440138016 0x80c00a820506fa 0xf7c03880d304b6 0xa14260801584c2) (w 0xb641f88001048e 0x89427c81d305b6 0x1074171829d05ce 0x54c18d83a7086a)))))) (q (q (q (q (q (w 0x2c00182c304fe 0x4400f8008802f 0x16400d8051007e 0x2b406a804b0013) (w 0x5c22b84450272 0x13e4112822f053a 0xb0c00082e705c6 0xb6c16c83f105ba)) (q (w 0x107400581d30006 0x54c18d83a7086a 0x52008c01304fe 0x4e15c8071037a) (w 0x55429d80c10905 0x91c1e382850026 0xb6c16c83f10002 0x5600581d30006))) (q (q (w 0x2b402582b90011 0x111422b823f0272 0x5422c85550182 0x10d420e8011017a) (w 0x74c16e82c3074e 0x2c13f81530636 0xc16d82d907e2 0xb641f8800d0002)) (q (w 0x1624000800305b6 0x11a2004c00305a6 0x134a005c47d0936 0x21413881c7073e) (w 0x1ac03980cf01da 0x9dc0048001048e 0x41c1d780ce801b 0xa1412380ed0952)))) (q (q (q (w 0x142c54011834a 0xb6c16c83f1050a 0x12b2002c0010006 0xe7c26f40158012) (w 0xb641f880110286 0x4003800305b6 0x59c1cf8488800f 0x541e28011000e)) (q (w 0xb641f882850b26 0x1e000800305b6 0xe5c26880e50a2d 0x121427c800d0406) (w 0xfc416182470026 0x2400182db05b2 0x360038001050a 0x340c481550275))) (q (q (w 0xfc40a98005000e 0x98400182db05b2 0x145c05c8456800b 0x118c29e83ab060e) (w 0x2c0a9839f08e6 0xc16d82d907e2 0x2400284690506 0x12415440058002)) (q (w 0x71c1358057012e 0x111c01d823b03c6 0xa1400a81a5078a 0xb641f882dd0002) (w 0x1e05e800305b6 0x2fc03b801d0ac1 0x111422b823b0042 0x30c0608283034a))))) (q (q (w 0x14003845908d2 0xb641f882dd0002 0x16004800305b6 0x3c28681ad00b9) (w 0x80c125819b00f2 0xa0c103849b034a 0x1418c801908d2 0xfc41698001048e)) (q (w 0x2400182db05b2 0xc169858904c2 0xd74034849f0003 0xd7400080ba8007) (w 0xd74264800302aa 0x302aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2494559 : (runProg 5 (evenMask 217) (s2494559,get4 s2494559 0) p2494559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h58 h59 h64 h92 h96
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2494559 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1934 101),Z3570,(R (R u1 Z18 1) u5 5)⟩,⟨Z543,Z2250,Z3940,Z543⟩,⟨(R Z1015 u28 28),Z2639,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u96 Z1588 96),(R u121 Z2934 121),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1998 101),Z3764,(R u65 Z126 65)⟩,⟨Z651,Z2341,Z3992,Z651⟩,⟨(R u85 Z1166 85),Z2679,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1726,(R u59 (R u57 Z3002 57) 59),Z1726,Z1726⟩⟩,⟨⟨Z261,Z2054,Z3878,Z261⟩,⟨Z781,Z2379,(R Z4060 u27 27),Z781⟩,⟨Z1305,Z2790,Z1305,Z1305⟩,⟨Z1797,Z3207,Z1797,Z1797⟩⟩,⟨⟨(R u65 Z443 65),Z2168,(R Z3923 u12 12),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2456 u64 64),Z4144,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1496,Z2839,Z1496,Z1496⟩,⟨Z1865,(R u96 Z3300 96),Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1939 101),Z3663,(R u65 Z27 65)⟩,⟨Z551,Z2256,Z3954,Z551⟩,⟨(R u85 Z1064 85),(R Z2645 u123 123),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1597,(R u121 Z2942 121),Z1597,Z1597⟩⟩,⟨⟨(R u65 Z130 65),Z2019,Z3829,(R u65 Z130 65)⟩,⟨Z694,Z2346,(R Z4018 u27 27),Z694⟩,⟨Z1182,Z2689,Z1182,Z1182⟩,⟨Z1751,(R u121 Z3132 121),Z1751,Z1751⟩⟩,⟨⟨Z286,(R u121 Z2096 121),Z3897,Z286⟩,⟨Z804,Z2389,(R Z4064 u27 27),Z804⟩,⟨(R (R Z1314 u28 28) u58 58),Z2795,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1801,Z3245,Z1801,Z1801⟩⟩,⟨⟨Z479,Z2205,(R Z3928 u12 12),Z479⟩,⟨Z928,(R Z2461 u64 64),Z4156,Z928⟩,⟨(R u96 Z1529 96),Z2850,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z1870,Z3327,Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1972 37),Z3708,(R u65 Z63 65)⟩,⟨Z559,Z2263,(R Z3965 u27 27),Z559⟩,⟨(R u85 Z1109 85),Z2659,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2977 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z174,Z2031,Z3861,Z174⟩,⟨Z723,Z2362,(R Z4052 u27 27),Z723⟩,⟨(R u96 Z1216 96),(R u101 (R u85 Z2736 85) 101),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1756,(R u121 Z3150 121),Z1756,Z1756⟩⟩,⟨⟨(R Z352 u69 69),(R u121 Z2109 121),Z3914,(R Z352 u69 69)⟩,⟨Z814,Z2413,Z4106,Z814⟩,⟨(R u92 Z1423 92),Z2802,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z1815,(R Z3259 u123 123),Z1815,Z1815⟩⟩,⟨⟨Z498,(R Z2220 u123 123),(R Z3932 u12 12),Z498⟩,⟨Z971,Z2537,Z4164,Z971⟩,⟨(R u96 Z1540 96),(R Z2884 u64 64),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u101 Z1892 101),Z3458,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u101 Z1988 101),Z3759,(R u1 Z92 1)⟩,⟨Z621,(R u101 Z2311 101),Z3979,Z621⟩,⟨(R u85 Z1156 85),Z2666,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2981 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z182,Z2048,Z3868,Z182⟩,⟨Z775,Z2373,(R Z4056 u27 27),Z775⟩,⟨(R u96 Z1228 96),Z2753,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1761,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1761,Z1761⟩⟩,⟨⟨Z403,Z2164,(R Z3919 u12 12),Z403⟩,⟨(R u96 Z822 96),Z2420,Z4130,(R u96 Z822 96)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2812,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z1844,Z3292,Z1844,Z1844⟩⟩,⟨⟨Z504,Z2234,(R Z3936 u12 12),Z504⟩,⟨Z984,Z2589,Z984,Z984⟩,⟨(R u96 Z1580 96),Z2909,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u101 Z1901 101),Z3525,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1936 101),Z3620,(R u65 Z19 65)⟩,⟨Z545,Z2251,(R Z3945 u27 27),Z545⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2641 u123 123),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1589 96),(R u121 Z2939 121),(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z2000 101),Z3776,(R u65 Z127 65)⟩,⟨Z654,Z2342,Z4004,Z654⟩,⟨(R u85 Z1167 85),Z2683,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1727,(R u59 (R u57 Z3010 57) 59),Z1727,Z1727⟩⟩,⟨⟨Z262,Z2060,Z3879,Z262⟩,⟨Z786,Z2382,(R Z4061 u27 27),Z786⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2791,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1798,Z3208,Z1798,Z1798⟩⟩,⟨⟨Z459,Z2169,(R (R Z3924 u12 12) u27 27),Z459⟩,⟨Z883,(R Z2458 u64 64),Z4146,Z883⟩,⟨Z1500,Z2840,Z1500,Z1500⟩,⟨Z1866,(R u96 Z3305 96),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1941 101),Z3665,(R u65 Z31 65)⟩,⟨Z554,Z2258,Z3957,Z554⟩,⟨(R u85 Z1066 85),(R Z2646 u123 123),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1598,(R u121 Z2944 121),Z1598,Z1598⟩⟩,⟨⟨Z139,Z2025,Z3830,Z139⟩,⟨Z697,Z2348,Z4031,Z697⟩,⟨Z1189,Z2697,Z1189,Z1189⟩,⟨Z1752,(R u121 Z3138 121),Z1752,Z1752⟩⟩,⟨⟨Z288,(R u121 Z2100 121),(R Z3902 u27 27),Z288⟩,⟨Z805,Z2391,Z4090,Z805⟩,⟨Z1384,Z2796,Z1384,Z1384⟩,⟨Z1808,Z3247,Z1808,Z1808⟩⟩,⟨⟨Z489,Z2214,(R Z3929 u12 12),Z489⟩,⟨Z929,Z2484,Z4157,Z929⟩,⟨(R u96 Z1530 96),Z2855,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3328,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1985 101),Z3710,(R u65 Z64 65)⟩,⟨(R u92 Z601 92),Z2264,Z3973,(R u92 Z601 92)⟩,⟨(R u85 Z1111 85),Z2662,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2978 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z176,Z2042,Z3862,Z176⟩,⟨Z724,Z2365,(R Z4053 u27 27),Z724⟩,⟨(R u96 Z1217 96),(R u101 (R u85 Z2742 85) 101),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1757,Z3158,Z1757,Z1757⟩⟩,⟨⟨Z353,(R (R Z2138 u41 41) u58 58),Z3915,Z353⟩,⟨(R u96 Z815 96),Z2414,Z4107,(R u96 Z815 96)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2803,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z1818,(R Z3260 u123 123),Z1818,Z1818⟩⟩,⟨⟨Z500,(R Z2221 u123 123),(R Z3933 u12 12),Z500⟩,⟨Z980,(R (R Z2563 u49 49) u58 58),Z4165,Z980⟩,⟨(R u96 Z1541 96),(R Z2885 u64 64),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u101 Z1895 101),Z3473,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u101 Z1995 101),Z3761,(R u65 Z115 65)⟩,⟨Z622,Z2325,Z3980,Z622⟩,⟨(R u85 Z1157 85),Z2667,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2982 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z185,Z2050,Z3874,Z185⟩,⟨Z776,Z2374,(R Z4057 u27 27),Z776⟩,⟨(R u121 Z1274 121),Z2764,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1765,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1765,Z1765⟩⟩,⟨⟨Z405,Z2165,(R Z3920 u12 12),Z405⟩,⟨(R u85 (R u65 Z862 65) 85),Z2425,Z4133,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z2813,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨Z1845,(R u96 Z3294 96),Z1845,Z1845⟩⟩,⟨⟨Z505,Z2235,(R Z3937 u12 12),Z505⟩,⟨Z989,Z2591,Z989,Z989⟩,⟨(R u96 Z1583 96),Z2910,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3564,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1937 101),Z3645,(R u65 Z22 65)⟩,⟨Z547,Z2253,Z3949,Z547⟩,⟨(R u85 Z1060 85),(R Z2642 u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1592,(R u121 Z2940 121),Z1592,Z1592⟩⟩,⟨⟨(R u65 Z128 65),Z2011,Z3820,(R u65 Z128 65)⟩,⟨(R Z669 u69 69),Z2343,Z4008,(R Z669 u69 69)⟩,⟨(R u85 Z1168 85),Z2685,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1749,Z3052,Z1749,Z1749⟩⟩,⟨⟨Z284,Z2061,(R Z3895 u12 12),Z284⟩,⟨Z792,Z2386,(R Z4062 u27 27),Z792⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2793,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1799,Z3210,Z1799,Z1799⟩⟩,⟨⟨Z469,Z2170,(R Z3926 u12 12),Z469⟩,⟨Z898,(R Z2459 u64 64),Z4151,Z898⟩,⟨Z1507,Z2841,Z1507,Z1507⟩,⟨Z1867,Z3321,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1958,Z3668,(R u65 Z32 65)⟩,⟨Z557,Z2260,Z3958,Z557⟩,⟨(R u85 Z1069 85),Z2647,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1599,(R (R u121 Z2945 121) u123 123),Z1599,Z1599⟩⟩,⟨⟨Z141,Z2028,Z3854,Z141⟩,⟨Z718,Z2356,(R Z4034 u27 27),Z718⟩,⟨Z1195,Z2699,Z1195,Z1195⟩,⟨Z1753,(R u121 Z3143 121),Z1753,Z1753⟩⟩,⟨⟨Z331,(R u121 Z2102 121),Z3906,Z331⟩,⟨(R u96 Z806 96),Z2409,Z4098,(R u96 Z806 96)⟩,⟨(R Z1393 u123 123),Z2797,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1811,Z3257,Z1811,Z1811⟩⟩,⟨⟨Z492,(R Z2217 u123 123),(R Z3930 u12 12),Z492⟩,⟨Z930,Z2486,Z4162,Z930⟩,⟨Z1536,Z2859,Z1536,Z1536⟩,⟨(R u101 Z1889 101),Z3331,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1986 101),Z3713,(R u65 Z68 65)⟩,⟨(R u92 Z603 92),Z2275,Z3977,(R u92 Z603 92)⟩,⟨(R u85 Z1112 85),Z2664,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2979 121),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z178,Z2043,Z3863,Z178⟩,⟨Z772,Z2366,(R Z4054 u27 27),Z772⟩,⟨(R u96 Z1222 96),(R u101 (R u85 Z2745 85) 101),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1758,Z3178,Z1758,Z1758⟩⟩,⟨⟨Z400,(R (R Z2140 u41 41) u58 58),Z3916,Z400⟩,⟨(R u96 Z817 96),Z2415,Z4110,(R u96 Z817 96)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2806,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z1839,(R Z3262 u123 123),Z1839,Z1839⟩⟩,⟨⟨Z501,(R Z2222 u123 123),(R Z3934 u12 12),Z501⟩,⟨Z982,(R Z2567 u58 58),Z4166,Z982⟩,⟨(R u96 Z1542 96),Z2907,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u101 Z1896 101),Z3515,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u101 Z1996 101),Z3762,(R u65 Z116 65)⟩,⟨Z645,Z2329,(R Z3985 u27 27),Z645⟩,⟨(R u85 Z1158 85),Z2674,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1712,(R u59 (R u57 Z3000 57) 59),Z1712,Z1712⟩⟩,⟨⟨Z187,Z2051,Z3875,Z187⟩,⟨Z777,Z2375,(R Z4058 u27 27),Z777⟩,⟨Z1282,Z2767,Z1282,Z1282⟩,⟨Z1791,Z3205,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z434 65),Z2166,(R Z3921 u12 12),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2427,Z4138,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z2832,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z1849,Z3298,Z1849,Z1849⟩⟩,⟨⟨Z539,Z2237,(R Z3938 u12 12),Z539⟩,⟨(R Z1011 u28 28),Z2592,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u96 Z1585 96),(R u121 Z2931 121),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u101 Z1932 101),Z3566,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1938 101),Z3658,(R u65 Z23 65)⟩,⟨Z548,Z2254,Z3953,Z548⟩,⟨(R u85 Z1062 85),(R Z2644 u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1595,(R u121 Z2941 121),Z1595,Z1595⟩⟩,⟨⟨(R u65 Z129 65),Z2016,Z3825,(R u65 Z129 65)⟩,⟨(R Z670 u69 69),Z2345,Z4012,(R Z670 u69 69)⟩,⟨(R u85 Z1170 85),Z2687,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1750,(R (R (R Z3078 u28 28) u58 58) u64 64),Z1750,Z1750⟩⟩,⟨⟨Z285,(R u121 Z2093 121),Z3896,Z285⟩,⟨(R (R Z798 u12 12) u32 32),Z2388,(R Z4063 u27 27),(R (R Z798 u12 12) u32 32)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2794,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1800,Z3211,Z1800,Z1800⟩⟩,⟨⟨Z478,Z2201,(R Z3927 u12 12),Z478⟩,⟨Z924,(R Z2460 u64 64),Z4153,Z924⟩,⟨Z1519,Z2849,Z1519,Z1519⟩,⟨Z1868,Z3322,Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1960 37),Z3670,(R (R u65 Z34 65) u69 69)⟩,⟨Z558,Z2262,Z3959,Z558⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2656,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 Z1656 96),(R u121 Z2975 121),(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨Z151,Z2029,Z3859,Z151⟩,⟨Z720,Z2361,(R Z4051 u27 27),Z720⟩,⟨Z1201,(R u37 (R u21 Z2716 21) 37),Z1201,Z1201⟩,⟨Z1755,(R u121 Z3144 121),Z1755,Z1755⟩⟩,⟨⟨(R Z349 u69 69),(R u121 Z2106 121),Z3911,(R Z349 u69 69)⟩,⟨(R u96 Z813 96),Z2411,Z4103,(R u96 Z813 96)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2798,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z1814,(R Z3258 u123 123),Z1814,Z1814⟩⟩,⟨⟨Z495,(R Z2219 u123 123),(R Z3931 u12 12),Z495⟩,⟨Z936,(R u121 Z2516 121),Z4163,Z936⟩,⟨(R u96 Z1539 96),(R Z2880 u64 64),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u101 Z1890 101),Z3339,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1987 101),Z3756,(R u65 Z70 65)⟩,⟨Z613,(R u101 Z2304 101),Z3978,Z613⟩,⟨(R u21 Z1142 21),Z2665,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2980 121),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z180,Z2044,Z3864,Z180⟩,⟨Z773,Z2372,(R Z4055 u27 27),Z773⟩,⟨(R u96 Z1223 96),(R u101 (R u85 Z2746 85) 101),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1760,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1760,Z1760⟩⟩,⟨⟨Z401,(R (R Z2141 u41 41) u58 58),(R Z3918 u12 12),Z401⟩,⟨(R u96 Z820 96),Z2416,Z4126,(R u96 Z820 96)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2811,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z1843,(R Z3263 u123 123),Z1843,Z1843⟩⟩,⟨⟨Z503,Z2223,(R Z3935 u12 12),Z503⟩,⟨Z983,Z2588,Z4167,Z983⟩,⟨Z1546,Z2908,Z1546,Z1546⟩,⟨(R u101 Z1898 101),Z3524,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u101 Z1997 101),Z3763,(R u65 Z117 65)⟩,⟨Z647,Z2332,(R Z3986 u27 27),Z647⟩,⟨(R u85 Z1159 85),Z2676,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1723,(R u59 (R u57 Z3001 57) 59),Z1723,Z1723⟩⟩,⟨⟨Z191,Z2053,Z3876,Z191⟩,⟨Z779,Z2377,(R Z4059 u27 27),Z779⟩,⟨Z1288,Z2768,Z1288,Z1288⟩,⟨Z1796,Z3206,Z1796,Z1796⟩⟩,⟨⟨(R u65 Z440 65),Z2167,(R Z3922 u12 12),(R u65 Z440 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2428,Z4141,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u92 Z1444 92),Z2837,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z1853,(R u96 Z3299 96),Z1853,Z1853⟩⟩,⟨⟨Z542,Z2240,(R Z3939 u12 12),Z542⟩,⟨(R Z1014 u28 28),Z2594,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u96 Z1586 96),(R u121 Z2933 121),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u101 Z1933 101),Z3569,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2494559 ok2494559)
