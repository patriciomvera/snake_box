import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2728311 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304359002353) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 17046683683) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705591) (lf 53332690001999)) (node (node (lf 95118293082253) (lf 3522869) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005338427527) (lf 14362894422) (lf 127005338427527) (lf 127005338427527)) (lf 1035941177349128326) (lf 1892455)) (node (node (lf 99516071190661) (lf 3342703) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 16913358972) (lf 1450033) (lf 1450033)) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 120407060603027) (lf 92369446043676) (lf 120407060603027) (lf 120407060603027)) (lf 12953510069) (lf 6510288981) (lf 1040503))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454621) (lf 138549740404776) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 140202833862863)) (node (node (lf 113811198828687) (lf 3342663) (lf 113811198828687) (lf 113811198828687)) (node (lf 792726454291169416) (lf 14227767368) (lf 792726454291169416) (lf 792726454291169416)) (lf 1925325) (lf 925797)) (node (node (lf 17044108140551) (lf 3408255) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766697) (lf 1744981) (lf 1153054011731607728)) (node (node (lf 51131384569877) (lf 10603487262) (lf 51131384569877) (lf 51131384569877)) (lf 94905178124558541550665754) (lf 6241869907) (lf 7919796312))) (node (node (node (lf 2617434119) (lf 3522833) (lf 2617434119) (lf 2617434119)) (node (lf 1859747) (lf 139650057355316) (lf 1859747) (lf 1859747)) (lf 17248559295) (lf 53332690018337)) (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 15906480325) (lf 1941613)) (node (node (lf 100615985504407) (lf 116557896908816) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 8117540287063797563540) (lf 2007267)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 68725718605853) (lf 14020088513050675347516))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 13087801408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 55531042054213) (lf 15504023779)) (node (node (lf 29138736029701) (lf 3514795) (lf 29138736029701) (lf 29138736029701)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 16040714439) (lf 69826572574799)) (node (node (lf 10330573015638421454868) (lf 10201096216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996881045) (lf 118211661586583) (lf 958565)) (node (node (lf 18144022470681) (lf 14228414548) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 123709890928845) (lf 14093884496544902529118)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358904001) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 105564391079976) (lf 88521357631641) (lf 88521357631641)) (lf 96114251522628260181950494) (lf 53332689936415)) (node (node (lf 112711552966797) (lf 3506487) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 15302418532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4899528713) (lf 131407143297191)) (node (node (lf 117108525670533) (lf 3539315) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 1008921229322190992) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 10469531676) (lf 120409073901723) (lf 120409073901723)) (lf 12953510041) (lf 6510288969) (lf 8523800679))) (node (node (node (lf 10000343173) (lf 3293443) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 12080144436) (lf 123708011454609) (lf 123708011454609)) (lf 140200551768223) (lf 122610245099679)) (node (node (lf 44533509398543) (lf 3195211) (lf 44533509398543) (lf 44533509398543)) (node (lf 876591) (lf 15435874376) (lf 876591) (lf 876591)) (lf 1794243) (lf 925737)) (node (node (lf 47830433718279) (lf 83572547584016) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833297) (lf 51132995510293) (lf 958547)) (node (node (lf 86322065875085) (lf 100066161770526) (lf 86322065875085) (lf 86322065875085)) (lf 12819325083) (lf 16846135515) (lf 8389615675))) (node (node (node (lf 11208351879) (lf 3293463) (lf 11208351879) (lf 11208351879)) (node (lf 55528894341157) (lf 12214403126) (lf 55528894341157) (lf 55528894341157)) (lf 106115557105825) (lf 12986944728738600452128)) (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 8707854109071898083468) (lf 139104396091621)) (node (node (lf 118209782161559) (lf 15771762704) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 9003002018649834291348) (lf 2023651)) (node (node (lf 88521357615255) (lf 12080930868) (lf 88521357615255) (lf 88521357615255)) (lf 68723570810925) (lf 68725987057693) (lf 141304224719037))) (node (node (node (lf 84122371432583) (lf 3309863) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239321546759) (lf 123158187999296) (lf 30239321546759) (lf 30239321546759)) (lf 125908377182341) (lf 6778806309)) (node (node (lf 46732801187861) (lf 3424613) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 15772450916) (lf 7449468967) (lf 7449468967)) (lf 16040714383) (lf 69826438094895)) (node (node (lf 88520954929301) (lf 117657945423896) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578662) (lf 9076798002144061571222) (lf 8389566549)) (node (node (lf 18144022437905) (lf 15033720928) (lf 18144022437905) (lf 18144022437905)) (lf 7084401006900703232156) (lf 123709890863261) (lf 14093884494345342271550)))) (node (node (node (node (lf 1597573) (lf 141304224555201) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 116559507521576) (lf 88521357598865) (lf 88521357598865)) (lf 106115691372719) (lf 69825364353055)) (node (node (lf 1171471) (lf 3277119) (lf 1171471) (lf 1171471)) (node (lf 3288670247) (lf 1925187) (lf 3288670247) (lf 3288670247)) (lf 99135164195684672269221896) (lf 1108012517094375590)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446953) (lf 102157552558725185994768402) (lf 141303419363565)) (node (node (lf 981886983952629915) (lf 117658213859356) (lf 981886983952629915) (lf 981886983952629915)) (lf 12148088985) (lf 123709622509781) (lf 7986667575))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 140202699579551)) (node (node (lf 7674638247921714299016) (lf 3342667) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1532077) (lf 16912449608) (lf 1532077) (lf 1532077)) (lf 6241787981) (lf 893035)) (node (node (lf 30238650327047) (lf 10939924496) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827497320616) (lf 102762974726246480931749908) (lf 974899)) (node (node (lf 103914654638229) (lf 10603790366) (lf 103914654638229) (lf 103914654638229)) (lf 9224227824150620029082) (lf 14967070875) (lf 16980599003))) (node (node (node (lf 13356032135) (lf 3490073) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 125356540198966) (lf 125905692598437) (lf 125905692598437)) (lf 581699) (lf 141302345474257)) (node (node (lf 15944596496403) (lf 3178845) (lf 15944596496403) (lf 15944596496403)) (node (lf 12684992677) (lf 131955757547606) (lf 12684992677) (lf 12684992677)) (lf 7449747535) (lf 139104396091565)) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (lf 11363716799950764785684) (lf 103366625961301253300994070) (lf 2056403)) (node (node (lf 105014166282383) (lf 12886237248) (lf 105014166282383) (lf 105014166282383)) (lf 139101174472891) (lf 105180088500219139439820828) (lf 139104127525053))) (node (node (node (lf 92919001325701) (lf 3260715) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 131954281152576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 125909316706469)) (node (node (lf 86321931657363) (lf 3178861) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 15435915366) (lf 16040468655) (lf 16040468655)) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 10805780629) (lf 10201423896) (lf 10805780629) (lf 10805780629)) (lf 12282388647) (lf 1777753) (lf 7852433461)) (node (node (lf 53328528793617) (lf 15436374118) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244511) (lf 139103053717661) (lf 140204578824383)))) (node (node (node (node (lf 1335443) (lf 1157564758318907584) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 126455112319016) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117039) (lf 123710025195679)) (node (node (lf 96217938927759) (lf 3440961) (lf 96217938927759) (lf 96217938927759)) (node (lf 11342766245) (lf 16912449603) (lf 11342766245) (lf 11342766245)) (lf 12175328519692063703106) (lf 925799)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 14698602707) (lf 1153054011731837136)) (node (node (lf 18143888236565) (lf 15771861020) (lf 18143888236565) (lf 18143888236565)) (lf 105565331456152) (lf 119311374647448) (lf 16577781975))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 811043) (lf 12080472116) (lf 811043) (lf 811043)) (lf 1441187619047604256) (lf 9371950412022486253726)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 1925295) (lf 125358553464916) (lf 1925295) (lf 1925295)) (lf 14027432133) (lf 1941739)) (node (node (lf 87421443301523) (lf 105562780467216) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 121510599237781) (lf 679987)) (node (node (lf 8117288054694580748428) (lf 125354929586206) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311931) (lf 1810525) (lf 16846119099))) (node (node (node (lf 40133852209159) (lf 3359007) (lf 40133852209159) (lf 40133852209159)) (node (lf 99517413499013) (lf 131953610063926) (lf 99517413499013) (lf 99517413499013)) (lf 1630403) (lf 9445746397716005126304)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 126458870415456) (lf 15906349229) (lf 15906349229)) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058213) (lf 103367511432038389123694614) (lf 1728691)) (node (node (lf 8191210140627843104910) (lf 1597603) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472885) (lf 123709890977949) (lf 9445872513899808129212))) (node (node (node (lf 756688309946753158) (lf 3375413) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 127005875314855) (lf 1597512) (lf 127005875314855) (lf 127005875314855)) (lf 118211393151111) (lf 1062975421309026468)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226767) (lf 139653412798566) (lf 12819226767) (lf 12819226767)) (lf 101553901283135817486237712) (lf 140203773452495)) (node (node (lf 87421711769747) (lf 139648178307096) (lf 87421711769747) (lf 87421711769747)) (lf 16577388711) (lf 5973401673) (lf 16443547861)) (node (node (lf 53328528777241) (lf 16107044899) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 1826911) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 155655) (lf 141304359002337) (lf 155655) (lf 155655)) (node (lf 53328528744465) (lf 17046986878) (lf 53328528744465) (lf 53328528744465)) (lf 69823216672815) (lf 69825498701911)) (node (node (lf 112710479126669) (lf 3359031) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875298439) (lf 15033172035) (lf 127005875298439) (lf 127005875298439)) (lf 1035945575395639430) (lf 7449927719)) (node (node (lf 117108257235077) (lf 3482023) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416622121) (lf 17046683755) (lf 35737416622121) (lf 35737416622121)) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (lf 12282405033) (lf 53332287332377) (lf 974951))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1409392645) (lf 1409392645)) (node (lf 106113677861009) (lf 139649252048936) (lf 106113677861009) (lf 106113677861009)) (lf 105015642808479) (lf 123710025097375)) (node (node (lf 783713206245908614) (lf 3457353) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 385069) (lf 14362001480) (lf 385069) (lf 385069)) (lf 1695939) (lf 827465)) (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 51133264076883) (lf 1153054011597390000)) (node (node (lf 85837127663781805736280084) (lf 10940039198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819341499) (lf 6376087635) (lf 2056315))) (node (node (node (lf 9597689991) (lf 3178773) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 141300197744817) (lf 53332555800609)) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 13758931085) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 117657408552976) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 9003002018649834406036) (lf 2007251)) (node (node (lf 86441664369572614550798358) (lf 11274616867) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221912093) (lf 68725987057749) (lf 14020088513050675216444))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 12885491776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377247941) (lf 8634112179769926238370)) (node (node (lf 46730922074117) (lf 3539297) (lf 46730922074117) (lf 46730922074117)) (node (lf 3288719375) (lf 139653010145376) (lf 3288719375) (lf 3288719375)) (lf 13893165199) (lf 69826572574767)) (node (node (lf 10330573011789929414664) (lf 13087473688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9002857884217955877012) (lf 122609976533143) (lf 958549)) (node (node (lf 18144022470673) (lf 14362001443) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 139103322218709) (lf 14093884496544902529086)))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 1106053) (lf 1106053)) (node (lf 88521357631633) (lf 11274838056) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405495) (lf 69825498701855)) (node (node (lf 918828891648401540) (lf 3522871) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1384489) (lf 15435874371) (lf 1384489) (lf 1384489)) (lf 5436416069) (lf 1108016365720846534)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605713) (lf 139654889193596) (lf 35737416605713) (lf 35737416605713)) (lf 1080978823360118928) (lf 7584210993)) (node (node (lf 120409073868947) (lf 13087506460) (lf 120409073868947) (lf 120409073868947)) (lf 12282306713) (lf 6510288921) (lf 8523800663))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 13087703092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084410014100092207262) (lf 140202699612319)) (node (node (lf 82209907356971112272592904) (lf 3244363) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 10994736881380318609442) (lf 876616) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1053962173398220994) (lf 7583899689)) (node (node (lf 47832447000599) (lf 85771570872336) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 102762974726248130400632900) (lf 958515)) (node (node (lf 103914386186389) (lf 105563719991326) (lf 103914386186389) (lf 103914386186389)) (lf 16845889723) (lf 14832853147) (lf 8523833435))) (node (node (node (lf 13355835527) (lf 3375385) (lf 13355835527) (lf 13355835527)) (node (lf 55528894275589) (lf 116560447045686) (lf 55528894275589) (lf 55528894275589)) (lf 9445602264933595480224) (lf 12986944728738332016672)) (node (node (lf 14161240211) (lf 3539287) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 126458199326806) (lf 11879686309) (lf 11879686309)) (lf 1695823) (lf 132507057823949)) (node (node (lf 100615985488019) (lf 131951059927056) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 1761367) (lf 2023635)) (node (node (lf 88521357615247) (lf 12214255651) (lf 88521357615247) (lf 88521357615247)) (lf 68723570810909) (lf 68725718556749) (lf 141304224653533))) (node (node (node (lf 92918464454791) (lf 3162411) (lf 92918464454791) (lf 92918464454791)) (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (lf 1026937276964839618) (lf 7315693605)) (node (node (lf 46732801122309) (lf 3178857) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 8781650092566125265038) (lf 110620845065368920025317422)) (node (node (lf 88520954929289) (lf 123155503644696) (lf 88520954929289) (lf 88520954929289)) (lf 11437512784544503578646) (lf 9076770979996205891734) (lf 8389566517)) (node (node (lf 35736342749209) (lf 15301640227) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 139103322218653) (lf 141304358887647)))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 117659019165736) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 105784551419033653416149022)) (node (node (lf 9961593105863934074886) (lf 3350935) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288670245) (lf 1597547) (lf 3288670245) (lf 3288670245)) (lf 647245) (lf 1108016365720617126)) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 91882494582086001678942224) (lf 14430150867) (lf 132507192107217)) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953395353) (lf 119311441764505) (lf 17114783975))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 123157382692916) (lf 303139) (lf 303139)) (lf 11806208975238779502624) (lf 140202699514015)) (node (node (lf 7674638256168252850316) (lf 3178833) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1925293) (lf 17046683720) (lf 1925293) (lf 1925293)) (lf 7315529805) (lf 909419)) (node (node (lf 47832447049751) (lf 92368640737296) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 102762974726248130400518164) (lf 1007699)) (node (node (lf 121506840682637) (lf 116558836432926) (lf 121506840682637) (lf 121506840682637)) (lf 1548349) (lf 14698569883) (lf 16980598971))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 126456051843126) (lf 99517145063557) (lf 99517145063557)) (lf 680003) (lf 9445746397716005191888)) (node (node (lf 29138736029715) (lf 3277149) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611185293) (lf 138552827412566) (lf 11611185293) (lf 11611185293)) (lf 7449731143) (lf 132507057627309)) (node (node (lf 118208171532423) (lf 86871619387416) (lf 118208171532423) (lf 118208171532423)) (lf 11363716796102272647188) (lf 103367511432038939215151126) (lf 2056371)) (node (node (lf 7010483411371519295630) (lf 548899) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 9445872513900345131228))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 138551351017536) (lf 100617059377319) (lf 100617059377319)) (lf 47833655336967) (lf 130307497435301)) (node (node (lf 117108257235091) (lf 3244397) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 15772467302) (lf 12819226791) (lf 12819226791)) (lf 53331750395921) (lf 140203907735759)) (node (node (lf 7969714099905612644488) (lf 15771828248) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292327) (lf 5973401685) (lf 16980549861)) (node (node (lf 53330676293663) (lf 1925155) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 139103053652125) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 1157563658807279808) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 11275165736) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 123710025162959)) (node (node (lf 113810124972175) (lf 3506497) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879653543) (lf 16913031292) (lf 11879653543) (lf 11879653543)) (lf 1695949) (lf 843849)) (node (node (lf 17044108140563) (lf 3539325) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783057) (lf 14430134419) (lf 1153054011731837104)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (lf 105565197238424) (lf 123159866687640) (lf 16577781943))) (node (node (node (lf 4764803079) (lf 3211529) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 15772057652) (lf 1351843) (lf 1351843)) (lf 1441187618913386528) (lf 1843297)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 1532067) (lf 126458065109076) (lf 1532067) (lf 1532067)) (lf 14832771277) (lf 1958123)) (node (node (lf 100615582834835) (lf 9664225296) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 119311307415701) (lf 111830139851395718072385586)) (node (node (lf 8117414157133615939732) (lf 126454441230366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 68725987057755) (lf 9372081034554964132026))) (node (node (node (lf 13745036271621) (lf 3490079) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229502117) (lf 138550679928886) (lf 125906229502117) (lf 125906229502117)) (lf 1728707) (lf 9445746397715736690848)) (node (node (lf 15944596496389) (lf 3375457) (lf 15944596496389) (lf 15944596496389)) (node (lf 15906218125) (lf 15033262176) (lf 15906218125) (lf 15906218125)) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058197) (lf 122610110881991) (lf 9224480056518695862450)) (node (node (lf 8191210140627843072142) (lf 589859) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557073053) (lf 139103053766869) (lf 9335178535360133824700))) (node (node (node (lf 756688309946753156) (lf 3391797) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 127004935774343) (lf 14227767363) (lf 127004935774343) (lf 127004935774343)) (lf 127007486173319) (lf 1099004218327990436)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040583343) (lf 16107044971) (lf 16040583343) (lf 16040583343)) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 86871887822876) (lf 102815008792731) (lf 102815008792731)) (lf 16577388695) (lf 48934106505241) (lf 16443547829)) (node (node (lf 35736342732817) (lf 16107462768) (lf 35736342732817) (lf 35736342732817)) (lf 35738356146207) (lf 53332690034775) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 548871) (lf 141304359002305) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672799) (lf 53332690001951)) (node (node (lf 95118293049477) (lf 3408183) (lf 95118293049477) (lf 95118293049477)) (node (lf 6715398561535624495238) (lf 15033983072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5436416071) (lf 61029808136231)) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622097) (lf 17047576702) (lf 35737416622097) (lf 35737416622097)) (lf 132505178579089) (lf 1974385)) (node (node (lf 102815008776339) (lf 100066027552796) (lf 102815008776339) (lf 102815008776339)) (lf 12282405017) (lf 5973385289) (lf 974935))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 100067638165556) (lf 123705863905425) (lf 123705863905425)) (lf 140200551833775) (lf 140202833862815)) (node (node (lf 927837190414786694) (lf 3539273) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 368675) (lf 15033172040) (lf 368675) (lf 368675)) (lf 1794255) (lf 827433)) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 48933972369429) (lf 974965)) (node (node (lf 88521223397525) (lf 92369580261406) (lf 88521223397525) (lf 88521223397525)) (lf 12685107355) (lf 14967087323) (lf 8523849851))) (node (node (node (lf 11208302727) (lf 3277077) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 12214362166) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744801) (lf 12986944728738600517712)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 139652204838996) (lf 4094042157) (lf 4094042157)) (lf 15906611405) (lf 68726792429613)) (node (node (lf 100615582834823) (lf 123154966773776) (lf 100615582834823) (lf 100615582834823)) (lf 12282388627) (lf 9002984002601856041108) (lf 2007219)) (node (node (lf 86441664369572614550798350) (lf 11275624488) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311917) (lf 53332555767837) (lf 14020088509751603462204))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 1876069)) (node (node (lf 46732801155093) (lf 3195235) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 16040845519) (lf 69826438291535)) (node (node (lf 10330573015638421454856) (lf 10201137176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1499191) (lf 9076798002144061571270) (lf 958517)) (node (node (lf 35736342749213) (lf 14362632278) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 123709890928797) (lf 14093884496544902398014)))) (node (node (node (node (lf 1204357) (lf 141304224686305) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 13087604776) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 69825364451359)) (node (node (lf 918828892453732493) (lf 3522875) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786663461) (lf 15436636262) (lf 26940786663461) (lf 26940786663461)) (lf 4899512329) (lf 1108016365720846502)) (node (node (lf 117110136283269) (lf 3449251) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446957) (lf 6107619411) (lf 7584194609)) (node (node (lf 837756402579759250) (lf 10469572636) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953493673) (lf 5973286937) (lf 8523800631))) (node (node (node (lf 13221568645) (lf 3326211) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 12080185396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588751548590) (lf 140202699579599)) (node (node (lf 6493974569610265067656) (lf 3260747) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1433773) (lf 1925192) (lf 1433773) (lf 1433773)) (lf 1679437) (lf 598057)) (node (node (lf 30238650327059) (lf 86871082516496) (lf 30238650327059) (lf 30238650327059)) (lf 132503030800529) (lf 102762974726248130400632852) (lf 1007735)) (node (node (lf 121506572230805) (lf 10603749406) (lf 121506572230805) (lf 121506572230805)) (lf 12550824091) (lf 14967070931) (lf 8523833403))) (node (node (node (lf 11208417415) (lf 3408153) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 117659958689846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 12986944727638820388896)) (node (node (lf 7748434236364146507923) (lf 3178841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 14362173526) (lf 12685025453) (lf 12685025453)) (lf 5436465223) (lf 132507057823917)) (node (node (lf 118208171532435) (lf 138548129792016) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 52232775720983) (lf 2023603)) (node (node (lf 105014166282395) (lf 12215148598) (lf 105014166282395) (lf 105014166282395)) (lf 95509714816837451367415836) (lf 68725718556701) (lf 141304224653501))) (node (node (node (lf 92919001325703) (lf 3195179) (lf 92919001325703) (lf 92919001325703)) (node (lf 56628540203047) (lf 126456722931776) (lf 56628540203047) (lf 56628540203047)) (lf 954875284410613892) (lf 107598678076771388835266596)) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 1712209) (lf 140203907735783)) (node (node (lf 119307280507017) (lf 125354526933016) (lf 119307280507017) (lf 119307280507017)) (lf 11437512780695877238806) (lf 9076798002144061472918) (lf 7852564565)) (node (node (lf 53328528793625) (lf 15302156388) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 139103053717709) (lf 141304358887615)))) (node (node (node (node (lf 1335431) (lf 1157564759124345024) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 123156577386536) (lf 123705863954577) (lf 123705863954577)) (lf 140200686117047) (lf 123710025195735)) (node (node (lf 87420906365063) (lf 3375425) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288670217) (lf 16107044931) (lf 3288670217) (lf 3288670217)) (lf 647235) (lf 9076870067985174806694)) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751783081) (lf 14698586323) (lf 141303419363537)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 105565331554472) (lf 123709622509721) (lf 17114783959))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 125356405981236) (lf 319523) (lf 319523)) (lf 1441187619047702576) (lf 8265145767599913156766)) (node (node (lf 7674638256168252850312) (lf 3227987) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1433763) (lf 117661971955796) (lf 1433763) (lf 1433763)) (lf 7315497029) (lf 876643)) (node (node (lf 47832446984199) (lf 98965710602256) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 117112149942421) (lf 1007667)) (node (node (lf 121506572181645) (lf 117658348077086) (lf 121506572181645) (lf 121506572181645)) (lf 35738222026805) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 1122313) (lf 3326235) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 12214689846) (lf 125906229469349) (lf 125906229469349)) (lf 811075) (lf 8302034753247350751392)) (node (node (lf 46730922074131) (lf 3342685) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 139652339056726) (lf 15906218149) (lf 15906218149)) (lf 7449862223) (lf 139104127590605)) (node (node (lf 118209782210711) (lf 10200834072) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764670996) (lf 103367511405016791359471638) (lf 1859795)) (node (node (lf 8191075032088930599054) (lf 1597475) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100906021045) (lf 123709890978005) (lf 9445872513900345131196))) (node (node (node (lf 756683911430455428) (lf 3326251) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 139650862661696) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 1099008066820260036)) (node (node (lf 99516339626131) (lf 3260781) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745419407) (lf 131956831289446) (lf 11745419407) (lf 11745419407)) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (lf 12819292311) (lf 6510288983) (lf 16980549845)) (node (node (lf 18143888220177) (lf 1335403) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211759) (lf 8265136760400524181660) (lf 9445881521099734106334)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938201) (lf 15771959336) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 140202833862871)) (node (node (lf 96217938911367) (lf 3522881) (lf 96217938911367) (lf 96217938911367)) (node (lf 11342766217) (lf 17046683715) (lf 11342766217) (lf 11342766217)) (lf 1679555) (lf 843817)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607919) (lf 14698569875) (lf 1085498367919390896)) (node (node (lf 51129505521685) (lf 138548935098396) (lf 51129505521685) (lf 51129505521685)) (lf 4228358203) (lf 123159866671256) (lf 16577650871))) (node (node (node (lf 1543626759) (lf 3211535) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 131953475846196) (lf 1368227) (lf 1368227)) (lf 106115691421857) (lf 53332690051161)) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (node (lf 1925307) (lf 14227955796) (lf 1925307) (lf 1925307)) (lf 15906513101) (lf 1925347)) (node (node (lf 118207768879251) (lf 13087408144) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 121510330671253) (lf 2023669)) (node (node (lf 8117414157133615939724) (lf 15771877406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977645) (lf 53332555816989) (lf 2072701))) (node (node (node (lf 22541666164741) (lf 3522847) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229436549) (lf 139650191573046) (lf 125906229436549) (lf 125906229436549)) (lf 1859779) (lf 9445746396616225063072)) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 15772418144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448463) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 122610110881943) (lf 2007157)) (node (node (lf 8191210140077751713934) (lf 1335368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472877) (lf 121510733455517) (lf 9445872510601273245884))) (node (node (node (lf 86321394720901) (lf 3424565) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059360903) (lf 14228676692) (lf 100617059360903) (lf 100617059360903)) (lf 127008023044231) (lf 9003074083391570215076)) (node (node (lf 99516339658901) (lf 3244399) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452239) (lf 16108052592) (lf 16040452239) (lf 16040452239)) (lf 123709085573265) (lf 131407143362735)) (node (node (lf 120407194837147) (lf 10469269532) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 5973401625) (lf 16443416757)) (node (node (lf 53328528777233) (lf 16912449571) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956079) (lf 69825498701915) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 286739) (lf 141304358904033) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 100066832859176) (lf 53330676293649) (lf 53330676293649)) (lf 69823216607263) (lf 69825498701903)) (node (node (lf 112710479093893) (lf 3424567) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486285992611741450374) (lf 15301640259) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453641) (lf 131407143526599)) (node (node (lf 99516339626117) (lf 3391859) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 132506252353681) (lf 7584211053)) (node (node (lf 120407194820755) (lf 105563585773596) (lf 120407194820755) (lf 120407194820755)) (lf 12953510057) (lf 5973385241) (lf 974903))) (node (node (node (lf 9463472261) (lf 3260675) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 140200551833759) (lf 140202699612375)) (node (node (lf 927837191354310790) (lf 3162443) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 483373) (lf 15301640264) (lf 483373) (lf 483373)) (lf 1925327) (lf 925769)) (node (node (lf 30238247673863) (lf 3539327) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607917) (lf 51133264076821) (lf 1007733)) (node (node (lf 103914654638235) (lf 98966650126366) (lf 103914654638235) (lf 103914654638235)) (lf 16845873339) (lf 14832853203) (lf 8389615707))) (node (node (node (lf 13355786375) (lf 3277079) (lf 13355786375) (lf 13355786375)) (node (lf 55528894308389) (lf 13087719478) (lf 55528894308389) (lf 55528894308389)) (lf 12953559201) (lf 12986944728738600517664)) (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 123159664394326) (lf 7315267629) (lf 7315267629)) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 118207768879239) (lf 125353990062096) (lf 118207768879239) (lf 118207768879239)) (lf 12550824083) (lf 9003002017000365523092) (lf 2056439)) (node (node (lf 86441664369572614550765582) (lf 12080021539) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311901) (lf 53332555702301) (lf 139105067180221))) (node (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311429) (lf 7315693667)) (node (node (lf 29139004465157) (lf 3342691) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243495) (lf 15301697636) (lf 4228243495) (lf 4228243495)) (lf 14966972559) (lf 69826438291503)) (node (node (lf 10330573015638421438472) (lf 116558433779736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437260579116744491030) (lf 8191327264458147414166) (lf 8389566565)) (node (node (lf 53328528793629) (lf 15033172003) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 139103322218701) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335429) (lf 141304224686273) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 11274879016) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117051) (lf 69825364418591)) (node (node (lf 918828892453707908) (lf 3277117) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2751782949) (lf 876611) (lf 2751782949) (lf 2751782949)) (lf 5436416009) (lf 1071983720075411622)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416572945) (lf 5839151123) (lf 7583965233)) (node (node (lf 981871590655615122) (lf 116558702215196) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953493657) (lf 103971162662587912732344344) (lf 7986798647))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 116560312827956) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588751483038) (lf 122609976598687)) (node (node (lf 7674566190327676371080) (lf 3293515) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1417379) (lf 16107044936) (lf 1417379) (lf 1417379)) (lf 5436448837) (lf 13282160192310947151912)) (node (node (lf 47832446984211) (lf 9663963152) (lf 47832446984211) (lf 47832446984211)) (lf 7084346957107568115856) (lf 102762974708232082422267924) (lf 974931)) (node (node (lf 103914386186381) (lf 13087522846) (lf 103914386186381) (lf 103914386186381)) (lf 16845856923) (lf 16846151899) (lf 17114833147))) (node (node (node (lf 13355901063) (lf 3424537) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 123157516910646) (lf 99517413531813) (lf 99517413531813)) (lf 565315) (lf 123709890961569)) (node (node (lf 1220629) (lf 3211609) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 15772336214) (lf 15906250925) (lf 15906250925)) (lf 6376005711) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 139647641436176) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785700) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 122606352326811) (lf 12885426211) (lf 122606352326811) (lf 122606352326811)) (lf 106115557187741) (lf 68725718491165) (lf 141304224522429))) (node (node (node (lf 84122371432581) (lf 3244331) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540137479) (lf 15772155968) (lf 56628540137479) (lf 56628540137479)) (lf 1026932878448541828) (lf 130307497681093)) (node (node (lf 83418980840616371454885892) (lf 3260777) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 53331750412361) (lf 132507192058063)) (node (node (lf 14563877015) (lf 126454038577176) (lf 14563877015) (lf 14563877015)) (lf 11437512784544503480342) (lf 9076798001593970114710) (lf 7852564533)) (node (node (lf 35736342749201) (lf 15435874339) (lf 35736342749201) (lf 35736342749201)) (lf 35738356244535) (lf 121510330736797) (lf 141304358756543)))) (node (node (node (node (lf 1597575) (lf 1157564759124213952) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 125355600674856) (lf 123708011454623) (lf 123708011454623)) (lf 106115691307167) (lf 140202833862875)) (node (node (lf 113809185431687) (lf 3408193) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318121824421) (lf 16107724912) (lf 97318121824421) (lf 97318121824421)) (lf 745551) (lf 843877)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318524493969) (lf 14295916691) (lf 132507057660081)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 100067639099544) (lf 123709622493337) (lf 17114783927))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 126455917625396) (lf 417827) (lf 417827)) (lf 1441187619047702560) (lf 9371954918371161129118)) (node (node (lf 7674638256168252833928) (lf 3277139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532079) (lf 123159530176596) (lf 1532079) (lf 1532079)) (lf 7315628109) (lf 1007723)) (node (node (lf 84023517438318590189256710) (lf 100065222246416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187603) (lf 121510599237829) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 123155906297886) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026781) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 22541666164743) (lf 3490077) (lf 22541666164743) (lf 22541666164743)) (node (lf 125905424130181) (lf 15772074038) (lf 125905424130181) (lf 125905424130181)) (lf 1614019) (lf 9445746397716005191840)) (node (node (lf 29139004465171) (lf 3211615) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992653) (lf 125359358771296) (lf 12684992653) (lf 12684992653)) (lf 14027448519) (lf 139104127590573)) (node (node (lf 118209782145159) (lf 10939990040) (lf 118209782145159) (lf 118209782145159)) (lf 103915996995749) (lf 103367511432038939215052822) (lf 1859763)) (node (node (lf 8191210140627843104918) (lf 1335363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 139103322218715) (lf 9445872513900345000124))) (node (node (node (lf 756688309476966532) (lf 3309873) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 100616656707719) (lf 589891) (lf 100616656707719) (lf 100616656707719)) (lf 127008023109831) (lf 1099008066820260004)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 53331750363153) (lf 132507191861423)) (node (node (lf 10404369013426366930962) (lf 138548666662936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12282290327) (lf 53332287348761) (lf 16980549813)) (node (node (lf 35736342732825) (lf 1925283) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 9298154428528259072156) (lf 9445881521099734106302)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 131952670539816) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866551) (lf 123710025162911)) (node (node (lf 113810124955783) (lf 3547567) (lf 113810124955783) (lf 113810124955783)) (node (lf 11342749833) (lf 17047249022) (lf 11342749833) (lf 11342749833)) (lf 1794253) (lf 6912811049)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849681) (lf 8043744303020015894674) (lf 9445818464107209818288)) (node (node (lf 51131384602653) (lf 139648446742556) (lf 51131384602653) (lf 51131384602653)) (lf 4094124083) (lf 6376104027) (lf 974937))) (node (node (node (lf 4764852231) (lf 3293455) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 138550545711156) (lf 1466531) (lf 1466531)) (lf 12953575585) (lf 53332690051105)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430754) (lf 15772319828) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14832738501) (lf 2056427)) (node (node (lf 87421443301511) (lf 9664266256) (lf 87421443301511) (lf 87421443301511)) (lf 12550840499) (lf 9003002018649834406084) (lf 2056437)) (node (node (lf 8117414157133615890572) (lf 131951999451166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977629) (lf 68725718605909) (lf 14020088513050675347548))) (node (node (node (lf 40133852209157) (lf 3178789) (lf 40133852209157) (lf 40133852209157)) (node (lf 6641602578041397330052) (lf 12885450816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 106993846205060452603936802)) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 14966972615) (lf 1957999)) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (lf 12148056213) (lf 119311441649815) (lf 1024117)) (node (node (lf 1318945) (lf 14227767331) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 139103053766813) (lf 2089087))) (node (node (node (lf 95117487743109) (lf 3506485) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875364007) (lf 14362001475) (lf 127005875364007) (lf 127005875364007)) (lf 963883583311200390) (lf 1099008066820014244)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 16912449643) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 132505178595473) (lf 140203773255855)) (node (node (lf 102814874558611) (lf 10940022812) (lf 102814874558611) (lf 102814874558611)) (lf 9076653868811560468630) (lf 53332287332425) (lf 2023543)) (node (node (lf 53330676293661) (lf 16912769148) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 53332690034719) (lf 9408965512754617893054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2c360f283f7086d 0x2c3e2c485811541 0x2ada588c7630f41 0x2b1a589cab50aea) (w 0x2c4e58985810ae6 0x101458ac7a50fc9 0xb4c0db4b178f1a 0x1ccc2954b1985a2)) (q (w 0x106415f4b1b8f7e 0x1ccc3f2440f881e 0x1cbc2a84b1d8e5e 0x20e446185518aae) (w 0x1f622abc1651096 0x15423ecc7dd0e7e 0xd423eec6050aee 0x2c7e199877101ca))) (q (q (w 0x2c863ca862d0ac9 0x220a591c91f1185 0x2c9e4258b25923e 0x2ca6199816106d6) (w 0x245c48a4b2b81ca 0x19fa597c8dd165b 0x29233cc6790e82 0x1d5c346467f85fa)) (q (w 0x93c36c4b318e9a 0x14d4260836304aa 0x25c0584b338eb2 0x10aa04bc4ab011e) (w 0x2c63fa87fb0f2e 0x2cd63a587510fe9 0x150c364803508dd 0x1dd43d887d30a7e)))) (q (q (q (w 0x2fc0c64b378a2a 0xe940ca4b39834a 0x212a59dc1b9037e 0x1cd41b54b3d9646) (w 0x248c4448b3f8fca 0x23144648833106a 0x1cc439c85529683 0x15243a185409687)) (q (w 0x1f4c3a885428a83 0xccc1b545498eea 0x1f4a5a3c133168b 0x15a25a4c7750f5e) (w 0x2d360a18b4b8f2a 0x244c5a7c91f1239 0x183c3e187e516a3 0x15525a9c7a50f16))) (q (q (w 0x1d2c2b64b558266 0x4943ee45678ace 0xbcc1b982888adb 0x28fc3648a348fbb) (w 0x1b2455c4b57947a 0x28225accac11586 0xafa5adc391071e 0x1e82206c40d082e)) (q (w 0x20143eb4b5d8ebe 0x4142a14b5f8f5e 0x230c48f88b896c3 0x2d8e48b88969173) (w 0x23d25b2c9111151 0x1ebc3eb48f591fe 0xf643bb8b5e96cf 0x2dae48f88da96d3))))) (q (q (q (q (w 0x2dbe3258b6d923a 0x241641c89050e75 0x195a5b8c5750c95 0x10a415f4b739016) (w 0x2a942cb8aa096eb 0x2de6486887c96ef 0x2a8a5bdc6830fc5 0x21e25becaa50b2a)) (q (w 0x1d943d04b7f964a 0x2e0e48b88ba9703 0x1b2433a4b8591ba 0x2e262ba87a0970f) (w 0x2e2e504838b1485 0x2e2c1c48393140d 0x25641c3895e9717 0x230a5c6cb8b12ba))) (q (q (w 0x220c1b448c396d6 0x2e3e461854e96d7 0x237a5c8c83910f1 0x2e4e44d88df91c2) (w 0x10cc5cacb6310f5 0xd4c5c88b6a8867 0x2e5e48688bc96d7 0x1f825ccc61f0ad1)) (q (w 0xe344af4b9b8e66 0x1f8a5adcb5b12b2 0x1ebc3ea4b9d8f4a 0x2d863be8b60973f) (w 0x93c12a8ae9057d 0xfe43f2424f8476 0x2e8e39587a09743 0x247c44a4ba586d2)))) (q (q (q (w 0x2ea64018b66974f 0x2252298c7630a61 0xc8415f4bab964a 0x2eb610481d48643) (w 0xd325d7c33306a5 0x1f621a6c3550e56 0x20ac42443558d92 0x212641a88569057)) (q (w 0x1f5c3ec877516b1 0x1ddc3ba8a2e90af 0x21cc46c88ae9763 0xafa5d9c2ab0932) (w 0xf745dac6bb0dea 0x1dd43eb4bb787a2 0x2eee3b087a09773 0x1ddc5dec3d90fad))) (q (q (w 0x14ce3b18532977f 0x21d6155882f10e9 0x2daa5e0c5130a85 0x1e825b5c3330f0e) (w 0x1ddc3eb4bc38f0e 0x1ecc15f4bc587ca 0x2d363188b4c978f 0x150a5e4c7651785)) (q (w 0x2f362f88bcb8eea 0x28925e7c2091349 0x281a5e8ca050716 0x2f441c88bd3870a) (w 0x2f5648b887a97a3 0x2f5e50d838b14a9 0x2f662f986cf0fb1 0x22fc5edc8e110fd)))))) (q (q (q (q (q (w 0x2f7e297835317bb 0x2f864ba86a112d9 0x2f8e2f887af1789 0x2f9613c879b0d25) (w 0x24725f3c41f057d 0x2fa621c8ba7974e 0x2f7a5f5c8e1117d 0x19b44b64bdf8ee2)) (q (w 0x28cc1138a268cdb 0x2fbe2b987a097db 0x8740b94bf18ec6 0x2fd61df898c97e7) (w 0x1f925fbc61f0acd 0x1ec42db4bf98f56 0x2ff63c28bf097f7 0x14045ffc5e70ca5))) (q (q (w 0x21ce43982aa9803 0x300e10986250cb5 0x1c62602c5eb1789 0x12fc2554c078982) (w 0x196c32e84df0b4a 0x14740c085b69813 0x303619587209817 0x303e36883230e45)) (q (w 0x2212608cb1d0aa5 0xccc43d836b1062 0x304e3c38765175e 0x26be4d189af0039) (w 0x2a8a60ac5750aa1 0x2eac21b4c1788ee 0x306e5bc89189833 0x17241e587c306a2)))) (q (q (q (w 0x1f0a60ec76b01ba 0x11a42a24c1f9836 0x2d465a887c09843 0x1f0c1b48b251225) (w 0x308e3d283f90f1a 0x10da612c3f906d1 0x30641b44c27912a 0x2452614c78d07f2)) (q (w 0x30ae21b8b6396c6 0xd3a616c7b90eb5 0x1ce41a84c2f983e 0x30ce0f989529863) (w 0x1bac24c8b6511f5 0x231648688c4986b 0x1ebc3fa4c379246 0x248c48688869873))) (q (q (w 0x30ee3f28369110f 0x19d433d82d50db5 0xf541f182be987b 0x20c448a87c2987f) (w 0x2cbe59787c29883 0x11a461e4c438c9a 0x311e199834e988b 0x31263c586030a9d)) (q (w 0x312e0be85df0b6d 0xda2626c6d50ced 0x31463c68c4f8666 0xf5e1eb83e7057d) (w 0x2db43f24c53837e 0x7541d4842c98ab 0x20bc416442d83b6 0x20be1a080cc905b))))) (q (q (q (q (w 0x1ee462bc3430eb5 0x23844644c598a32 0x316e3d287be9193 0x1d6a628c3f918a1) (w 0x3a42964c5d8f62 0x1f0a62fc7710b8a 0x244c3e14c618f4a 0x2e3e5c7864698c7)) (q (w 0x10da632cc2b0f85 0x31a61a88c67972a 0x1c6c26b86d30955 0x191a635c4590e42) (w 0xb3c38c4b2f965e 0x230c3234c6d8e42 0x2d1e3c88b4698df 0x1b7638c8c6d0db9))) (q (q (w 0x31c6176829b0509 0x1f02639c7b7057d 0x20dc4294c7596c6 0x31de06f898290a7) (w 0x14b263ccb971231 0x246445f87c30e66 0x21f443f8833106a 0x20944118008906b)) (q (w 0x20963b488349047 0x1ce441988bd0a59 0x20943e183511232 0xbb422548338ed2) (w 0x5ec0eb483585e6 0x22f6030816490fb 0x20ca45fc5191859 0x21d44804c7b8782)))) (q (q (q (w 0x31ee0728c7a98fb 0xafa445c8371115 0x20dc4404c7f84ea 0x20964128350906f) (w 0x1da463d83c10e6a 0x1da4412488181ca 0x1edc1a3875a98f7 0x21be43782aa9903)) (q (w 0x320e50782791491 0xafa455c8ab0931 0x1f0a642c3e107a6 0x22ec48a852b0e66) (w 0x1ecc62b48319062 0xbb414d82bf050a 0x22ee11e872118da 0x213248ac17d0b6d))) (q (q (w 0xd4a43dc87b122e 0x3092643c77101ca 0x10145954c258f1a 0x228a644c78d0246) (w 0x39463b48a39206 0xd2606483489207 0x6fa63bc08105b9 0x1b5c33b4c8b80fa)) (q (w 0x1e34091836e991b 0x324639a87e4991f 0x207640f881d0011 0x10ea40fc405191d) (w 0x17143234c8f912e 0x31ce35f8c729927 0x321e1198237190d 0x32563da862b0ffd))))))) (q (q (q (q (q (q (w 0x213a64bc45f0a55 0x31bc624484f921a 0x1ebc3fb4c6f8c06 0x31c611e8c709933) (w 0xd9e1b7873106cd 0x31f21b7c1251351 0x1f9417586eb07e6 0x225421d4c7d8fc2)) (q (w 0x33c2dc85429937 0x327e234867a993b 0xdb2650c7290aa9 0x313a41cc8391106) (w 0x5e40dd48839832 0x328e04080b29833 0x2f6e4288bdb06a1 0x2ca652c8c30c95))) (q (q (w 0x11a42a04ca78652 0x284c3018a229953 0x145c1a2875a9957 0x32be21087fe995b) (w 0x32c652182791411 0x6ea659c5f10a85 0x3a44124cb582fa 0x313a412c76b0796)) (q (w 0x319c1a74cb787ee 0x32e6289856898cf 0x32ee1d783ad0eb5 0x1b0e36183c90f81) (w 0x235e24c8b6511ad 0x1ffa5b2c3a507d5 0xadc3db8285083e 0x1edc6574cbd847a)))) (q (q (q (w 0x29617a80a4995f 0xd9a65fcb7f06a1 0x19da1b3c4391756 0x1512660c67b0982) (w 0x17344124cc38a26 0x183c1ff87e4904b 0x1c8425e871a998b 0x332617a80a6998f)) (q (w 0x332e00c801502b5 0x10ba666c5cd0a59 0xafa667c2ad0562 0x186c2b24cd18df6) (w 0x105430e87f899a7 0xf6c15f4cd58f3a 0x18943fc43cf879e 0x1db63b6852e99af))) (q (q (w 0x1a3266cc4e10e05 0x16ac0c94cdb8cc2 0x337e3078b1699bb 0x2472474c90d11d1) (w 0x13ec32d490d9722 0x2e4630f865a923b 0x338627d861b0cb5 0x338e30a85d90cad)) (q (w 0x1c6a672c69d12dd 0x5ec1d84ce79026 0x33ae352896c99d3 0x3352676c5911971) (w 0x5ec0dd4cd59016 0x1ab434e8aa899df 0x1d7c3b18ac299e3 0xdf4026828499e7))))) (q (q (q (q (w 0x1b243ea437d85e6 0x33de3568a4899eb 0x76a67cc0470d21 0x4142a24cfb813a) (w 0x14ac63c87be99fb 0x1a543a787f699ff 0x144c67e4d018f26 0x12f432e4d038efa)) (q (w 0x20b641680089a0b 0x1a42683c7930d19 0x76a684c6610f32 0x1e2c6624d0b8132) (w 0x2d4e1ff8b529a1b 0x1c825f3c42517cd 0x1ab45314d0f89f6 0x2d2e30e8b4a9a23))) (q (q (w 0x2272689c3a70eb5 0x31cc3fb489d913e 0x345e2f185429a2b 0xafa68cc6ad1459) (w 0x28da68dc3dd07a2 0x19843454d1d8d3a 0x348616786769a3f 0x2c5242ec89f10b9)) (q (w 0x1e946624b5196a2 0x1fe437a8c72998b 0xf1c4cb4d238ffa 0xf1c4c64d2595ee) (w 0xffc5f44d279562 0x1aa45574d29998a 0x2dd46914d2b8d5a 0x2dd63c986ed195e)))) (q (q (q (w 0x1f4c696c74f0cf9 0xafc21087f89a5f 0x1d1c3fe4d3198e6 0xb4c13147fb8ff6) (w 0x13a433f4263805e 0x1ff60248cc88cff 0xdf2052c0490149 0x8ec131437d847a)) (q (w 0x1eee35f87ba84c7 0x1202380c6bb0e01 0x1174331448188b2 0x11fe22c847e8cc7) (w 0x147a235c45708d5 0x115c236451f88b6 0x11be22b846e88db 0xa22142c23d0509))) (q (q (w 0x8f41434289847a 0x120e22c8482850f 0x1b62381c6bb0e05 0x1ae436d46d98d72) (w 0x97e11d825e8db7 0x1f72130c23b04c1 0xeb41a447dd847a 0x33262c98d028693)) (q (w 0x1b1a66cc6bb19b1 0x8d413846c78d62 0x1446229851084e3 0x1baa23ac45108e9) (w 0x1ad432f46eb8d66 0x936119824c8cbf 0x313235ac765175d 0x1dcc6464baf8ee6)))))) (q (q (q (q (q (w 0x32363bc8c9e989b 0x1f9264fc77d19f9 0x1e345d04cfd8f02 0x2dae3b28b6a9743) (w 0x3332681c7731a5d 0x1e2c6624ccd8ed2 0x2d063c68b40998b 0x215a604c4571811)) (q (w 0xacc63548578f7a 0x2cde2548b368567 0x2e92599c6b91665 0x1de46224ba58f0e) (w 0x30ee3c68c3a988b 0x1e82635c78b1a51 0x5c04b4d298f02 0x2dee3c18b7a812f))) (q (q (w 0x22414c8290011 0x209c00448219042 0x209e43582aa8013 0xaaa435c86d0555) (w 0x22341d042ab90e2 0x21b645384988743 0x1262438c8a90931 0x22bc24c488d915a)) (q (w 0x12664588498914f 0x1442454c8b50a21 0x239c32f4511916e 0x197e472865e915b) (w 0x1cea457c9070e75 0x247c42c473b9212 0x22be48b88ae90b3 0x216a428c8e110a1)))) (q (q (q (w 0x227c420485b91c2 0xe8644f83a09083 0x209a432c90f10c9 0x243c4364827921e) (w 0x2086488882090db 0x21c2435c91110d5 0x244432f48719222 0x218648588608cbf)) (q (w 0x23ba44fc90b1151 0x23fc00448a991fe 0xaae47f82aa8013 0x20fa446c8ff1119) (w 0x2364414483f91b2 0x229e46c88a69053 0x7242ac89310a9 0x116c00e44a38946))) (q (q (w 0x115e22b801c88b7 0x72449c9d50039 0x113400e48b19526 0x116622c801c889b) (w 0x7222ec45d0039 0x12a400e449d893a 0x22d6506801c8953 0x7245bca890039)) (q (w 0x29f400e48d994f2 0x2396530801c91c3 0x72473ca9b0039 0x2a5c00e48ef953e) (w 0x241e540801c91ff 0x72484ca470039 0x258c00e490b951a 0x2446542801c921f))))) (q (q (q (q (w 0x7248bca2b0039 0x262c00e491f927a 0x6e00d84aa803b 0x12aa49ec9d90955) (w 0x5c25540118022 0x12ae4fb893c802f 0xd22331c2410cc5 0x8c44494349847e)) (q (w 0x22c64fa88b09127 0x1172226c9d70899 0x8e4456445d8482 0x197e11c865e915b) (w 0x22da45ac9c51169 0x277446c48b793da 0x23864f088e091b3 0x239a472c9d111c9))) (q (q (w 0x280c47748e793fe 0x23fe4fd88fe91df 0x2422483c9e5120d 0x27c44854909939a) (w 0x243e4ab890e9217 0x245a488c9e91221 0x24c448f49179392 0x764bf801c923f)) (q (w 0x2cca498c49f166d 0x2c04b493d8e86 0x5c008845a812f 0x145c59a86f312c7) (w 0x262c31089629317 0x145c28a86b90d9e 0x1dd42f185430a92 0x1ab43528aa692c7)))) (q (q (q (w 0x51409d84569317 0xfdc099836a939b 0x27663cd869093ab 0x222c1b549f584f2) (w 0x337c506c92713ef 0x1e140998333080a 0x1ecc19183e89457 0x1b243ec87d30e46)) (q (w 0x140438c4a478ee6 0x188400b4a618d96 0xb643eb4a798c2e 0x1d44540c6d914fb) (w 0x1dd42a185410982 0x2a82542c5e30a92 0x2ae2544c5730af2 0x1c6a546c7630ec2))) (q (q (w 0xbec2154a938dda 0x2a5e3d78c390ff2 0x154428784731045 0xfdc52e4a9b8aa6) (w 0x1a8c5774a9f87fe 0x1a8c4d84b339566 0x1a9c5534b379372 0x1a8c5244cdf8d42)) (q (w 0x1a8c5504d2f94a2 0x1a8457a4d339572 0xf1c4c14d358d2e 0x2a043e94d378782) (w 0x1d7c3b08aec9503 0x34ee27d86529a73 0x15045b0851708ad 0x26c41fb8a489a7b)))))))) (q (q (q (q (q (q (q (w 0x1d843b28a349a7f 0x28b43518a349a83 0x2bb43518ab09a87 0xccc65f8b469a8b) (w 0x9d46394cbf87ee 0x2a4c3fb868d0d9a 0x351e33087930dda 0x1bb46a4c2790d19)) (q (w 0x35363cb86611a97 0x1f643eb82cf178d 0x20cc39a8c7a978f 0x31ee3d787f89067) (w 0xc6e192831b057d 0x2fe26a7c11d1045 0x3d44704bf98bfa 0x354e06d81669aa3))) (q (q (w 0x33a22ffc5ff0c8d 0x2a343d04ce9867e 0x18a428c8c4a9aab 0x5340664c4b8f62) (w 0x3d40bc83410a36 0xcee19d836a9aaf 0x17f43234d59823a 0x1e543188c7a9ab7)) (q (w 0x357e3ca8c7a9abb 0x46e06a811b02c1 0x2e0c5a78b1d0a59 0x358632388dd11b6) (w 0x14b439c872f06d5 0x21344258b83164a 0x1f5a6b1c12302c2 0xaac4474d658f66)))) (q (q (q (w 0x2442243cd879a 0x223e2de8d5a908b 0x356e07c810d0899 0x1ddc2f8810b0a85) (w 0x35a626287d69acf 0x4400b801b11c9 0x4400b88ee9ad7 0x4840b24d6d960a)) (q (w 0x49c6a7405780ae 0x1f945a7884a9a9f 0x35c642e81c29adf 0x236c4458b4f167d) (w 0x1f0457f4b3f91c6 0x11ba6b9c6b10d6e 0x151c6bac4c30062 0x35de3be810b037e))) (q (q (w 0x1f0a6bcc62f0acd 0x1e642b24d7b8f52 0x114c227852a9afb 0x36064028b9e9aff) (w 0x360e1b1833d0731 0x22ca6c2c479002d 0x30e227cc4f910da 0x109c63d48b39002)) (q (w 0x357e4008d5e9b0f 0x59a077c84501dd 0x1c82071c05d01c6 0x13bc45548458dda) (w 0x1ddc1ec8b9e9b13 0x290c4078a589b17 0x3442e94d8d94b6 0x223441188d301aa))))) (q (q (q (q (w 0x203c52f40d59156 0x1f5a6c7ca99152a 0x364e1b18d918ea6 0x1ade35b86b30fc1) (w 0x36561f987ad19f9 0x1fea6c9c7771b25 0x1df45614d978dda 0x366e28985469b33)) (q (w 0x181c32584d10fc1 0x367e01b84569b3b 0x36861dc83f1086d 0x22da6d1c27f06fd) (w 0x3696008801b002e 0x1fe43ff86ed1035 0x36663bb8d989b4f 0x36a6289810b0a8d))) (q (q (w 0x15ba6cfc23b1b3d 0x35aa6d5c37f00a2 0x23f43754d6b94de 0x36b630387e491fb) (w 0x1f8a6d7c3fb0871 0x1bcc61c4db18f5a 0x36d63688b9e9b67 0x36de04d84ff0165)) (q (w 0x36e649585f11299 0x2d9e3bb880116cd 0x12be25784b31635 0x12ce45388f70d8d) (w 0x15ba58dc9010dd5 0x1a321bec7ff06fa 0x9fc3464dbb8dda 0x1a945644dbd8de2)))) (q (q (q (w 0x4400b89069b7f 0x10226e0cacf0036 0x1d3c3ff44099122 0x1fa439687e69123) (w 0x1fa621c8ba70fcf 0x2e826e1c7b30fb5 0x2c945a7836b0e6a 0x20242078d229b8b)) (q (w 0xc742078d149b8f 0x1f5a68ac809064e 0x1f926e4c7b10bb6 0x1bb46634dcb969e) (w 0x373640486ed1a2a 0x2c9e0b28b27103d 0x1a4434582f7057d 0x1f5c368874f0f66))) (q (q (w 0x48c5934dcf8fb2 0x151425f846e964f 0x30ac6304dd18a86 0x374e3d987d49857) (w 0x1f526eac6f10d25 0x375e15f8c3f0da2 0x15c08d80e31045 0x38e00b8d9e80af)) (q (w 0x1a2a08dc01108dd 0x376e3fa8dd98e9e 0x31962e483c718c9 0x229a63acc75086d) (w 0x22aa6eec6070bfa 0x35b22fec6070bfa 0x1f8a303cb050036 0x18c44d84d6d8f1a)))))) (q (q (q (q (q (w 0x249c3f34ddf9566 0x2e4e5c986469bc3 0x358a6f1c4e10ffd 0xc7415f4d6381be) (w 0x170c52d4de5864e 0xd8c13181b69bcf 0x37a618f80b284c7 0x2bf400d801711fd)) (q (w 0x2254592836a9bd7 0x37163c68dc49bdb 0x12aa59fc78d167d 0x117422c823f18ba) (w 0x37161fc8dc49bdf 0xd9a331c6bd0cc5 0xbec380426b84d6 0x37ce28d845a9be3))) (q (q (w 0x2db63238b6d0fc1 0x6fa6fac6f30db9 0x17b45a44df78106 0x2640594df98d9e) (w 0x10a43fb4dfb863e 0x14f41b14dfd8dea 0x380609189b49bff 0xdaa6d7c3051b5d)) (q (w 0x11ba701c12307ee 0x9b41b44e058982 0x2ca703c78f07ea 0x10ea704c0b5004e) (w 0x18243254e0b8616 0x383631385648c13 0x2a2c707c7830f41 0x384e1e087c09c23)))) (q (q (q (w 0x11fa70ac4e10901 0x385e02784df0ac6 0x283a70cc0c50329 0x387650c8e1b8d36) (w 0x2cc05a8027011d 0x324e2c08c929c3f 0x22bc4904e2183fe 0x38963508a1e9c47)) (q (w 0x1f4a713c7971931 0x1a9c50f4e29901a 0x38b634d8a189c57 0x1f4a717c5e30a81) (w 0x1a8c50b4e318d92 0x38ac5074e33941e 0x38de26b847e9c6b 0x34563c986ed1a29))) (q (q (w 0x2e6271cc3a50325 0x19e25ccc5950286 0x11467c4e3b8d82 0x33e63658678808b) (w 0x323271ec6cb0e45 0x230c2a9402b8056 0x5242b448c38c8e 0x38967128a169c7f)) (q (w 0x283a720c589141d 0x203c71a4e438d4e 0xbdc34482869c8b 0x201464c4e4780a2) (w 0x15a426f84809c93 0x393603788b49c97 0x2812727c7270fc9 0x96c33b4e518eca))))) (q (q (q (q (w 0x1e6466d4e538d9a 0x395e33086769cab 0x2d7a72cc5130ad5 0x191a72dc3df0be2) (w 0x4a44164c5598aa 0x22ac24c8a9b023e 0x397e2c88bc09cbb 0x3962730c5e30fb1)) (q (w 0x1d7c6944e6382ae 0x399e09585549ccb 0x141c24880631275 0x39a6227845109da) (w 0x2c42735c7850f41 0x1a8454a4e6d8b0e 0x39c63508a869cdf 0x2a72739c6610eb5))) (q (q (w 0xd42a14e7587f2 0x5f44d64e778a7e 0x8140b04e799312 0x39f66ad85429cf7) (w 0x156273fce7514bd 0x14ca2acc60f1682 0x113206fc0df0b8a 0x2f741a84e81817e)) (q (w 0x1d942c080e918be 0x3a1637a87fa9d07 0x2f22740c1031d01 0x15c43d04e878ae2) (w 0x3a2e74085431d13 0x29ec746c5810f41 0x16cc3b28e8b1d1f 0x28a2745c7870b56)))) (q (q (q (w 0x3a2e7458e91871e 0x3a3e3ae87751d1d 0x3a2e3c38a991d16 0x29da749c75f1d19) (w 0x1e1c5ae8e958b12 0x2a1c3518a769d2f 0x3a2e74b8e8a9d33 0x39c274bc58514ed)) (q (w 0x29ec74085430ef2 0x195c4098a951d2e 0x2a0c5e482270ae2 0x16cc2d885ab1d16) (w 0x165c5b04e8b948a 0x3a2e7458e909d37 0x39b2748c5870f41 0xf6442b4e9d8f0e))) (q (q (w 0x1d843538a991b1e 0x29fc2188e6b0ebe 0x150c2b8859114ee 0x3a7453d8d5b0efa) (w 0x3a7e2d585b30b6a 0x3a62750c0c502b1 0x2c7c1d987d70ee6 0x39429788c1106e)) (q (w 0x1d9422784530b0e 0x2fc01a810e9183 0x16ac2d985430a7e 0x16447338a7e963f) (w 0x16447358a7e9d47 0x15f47354ea58ae2 0x3aa62c68a769d4f 0x291474f8a291792))))))) (q (q (q (q (q (q (w 0x150a74fce8b12c2 0x56408485690e7a 0x16cc0be8181089a 0x2c7e58f85ab0b62) (w 0x162c755cbc91489 0x3a2c4b08e9f1506 0x3abe3c38b5c9d5b 0x1aa45054eb18b16)) (q (w 0x29ea75ac38d1d67 0x3ad46c74eb79622 0x2a641ec87770fae 0x16d47568a291d62) (w 0x2a0c52284310b56 0x3a2e74589611d3e 0x3a3a74fc5811701 0x3a32747ca990f0e))) (q (q (w 0x3ab653d8e8d8ec6 0x1a9c53b4eb58f0e 0x3aee2c587a09d73 0xefc4c44ebd8eca) (w 0x424199876506a2 0x2fc6ad844d1452 0x39d421b4ebf819e 0x1f6c3e983b31002)) (q (w 0x3b063518a869ceb 0x39e60f981ff1cf1 0x2a1c54586f11ca9 0x1d841328b7b187e) (w 0x2e9453f8a290e4e 0xfe46248b810f42 0x2a745928b23169e 0x1f4c73a8801112a)))) (q (q (q (w 0x2a444eb84510fb6 0x2a1a5bdc78708a6 0x2dec3648e559776 0x3a044b04e758f0e) (w 0x39d42b8858b0a86 0x2a5473c8ead1ceb 0x16cc2da8e8f1d72 0x39e654c87870b56)) (q (w 0x29ea747c7611785 0x15c453b89310b0a 0x1f4c3648a871d1e 0x3b0e2d585b5101a) (w 0x1d9453d8e7d1451 0x3ae454a4ec58ec6 0x2a0c764cec31d8f 0x150a73cca991cf2))) (q (q (w 0x3b2e2d585b31d02 0x2034766c5070cb1 0x4642ca85689d9f 0xfdc4ea836b14fe) (w 0x28a474b8eaa9da3 0x39e43ba877714f6 0x3a2c52f8a451532 0x3a2e74b8a7a9cf3)) (q (w 0x1e941fc8905184d 0x194c0ef8807153a 0xccc22a84530caa 0x1de474c4c278782) (w 0x1e1c3d08e8b1da7 0x3b5673c875f148a 0x3b467018ed112c1 0x1e842b88ecb1d15))))) (q (q (q (q (w 0x15a276bc75f0f0e 0x29fc75785711d42 0x291476b89611d4e 0x39e43af85b10b66) (w 0x3aa43d04ea19daa 0x29143c389611daf 0x3b2a76cce790ebe 0x2fbc53d4ecb8b2e)) (q (w 0x3b645cc8a7f1d96 0x29143c385b31d42 0x3a8676a8e790ebe 0x2d56229845116a9) (w 0x3b2c53d8e971d5d 0x38462c38e109d97 0x39f458f4ed98ebe 0x1e6476c8a7b1d4a))) (q (q (w 0x3b2c4b08ea714fe 0x16cc5228ed51d42 0x2c7e73c875f0b56 0x29dc73ec5891791) (w 0x16cc2c98b611452 0x2e2453f4ea18b56 0x29ec75889611d42 0x1d7c58f8a831d26)) (q (w 0x2c7e52287871cf2 0x314a73cc5751d5d 0x2a444eb807d0132 0x3a864008ec698a7) (w 0x314c33f4eb18ff6 0x11a40b7854098a7 0x76c3d08761150e 0x17c42268eb118a6)))) (q (q (q (w 0x15d43c3820902f2 0xfe454e8e8107da 0xd8c12e8a8698a7 0x2e043d08a290ec2) (w 0x3ac60c983ad074a 0x2a1c514825d06c5 0x3ac2765c7610eca 0x1dd42ba8787001a)) (q (w 0x2f0a758ca7b1532 0x39d454a4ed58aea 0x375a73ac7751d72 0x2a444eb88011d0a) (w 0x28a47638ed98f5e 0x11340c28ed50eca 0x2a7474083ed1d62 0x2a64629877507f2))) (q (q (w 0x39d2629ca7b1cf2 0x2a44065801b0bda 0xf94645844c9d63 0x262449d81790be2) (w 0x2eba76dc1ff040e 0x39d4008825d0eaa 0x2e3c75885b9089a 0x28a43b08a871db6)) (q (w 0x18cc0e78b810f42 0x2a643d78c530bf2 0x114453d8e811cf2 0x15d43c384531522) (w 0x73e5fe83f9153a 0x29ea629c0a103b5 0x1a945434edd97fa 0xd8c1c8825d1416)))))) (q (q (q (q (q (w 0x3b7e2268193075a 0x3b863c986ed0fe9 0x1a7454a8a8b1002 0x64a771c7af0d52) (w 0x282a772c3a507ca 0x2e045148ee30722 0x393c3d04ee38f0e 0x312430188c9124a)) (q (w 0x393e2ba845308a2 0x39d412e87551919 0x3ac454385b9089a 0x18cc5148761171e) (w 0x3b8c5c087a10bf2 0x3b742ba845308a2 0x73c7278a9d0f5e 0x2f2451441cf8f0e))) (q (q (w 0x73c0ef8edb171f 0x297c76e8e810aea 0x2a620e7ca45163e 0x1e1c0e78eb196ba) (w 0x232a0e7c575148a 0x2d5430281331ae2 0x73c4d683f703e6 0x29143c381750aea)) (q (w 0x20fc43b41cf94be 0x1c3c14880930626 0x192c16282e10152 0x10dc21c8ba5038a) (w 0x2274445885d11b6 0x1424a88cb1646 0x28a2054c1f307ee 0xc4e3c38b810722)))) (q (q (q (w 0x21ac19c829106d1 0x282c1878093107a 0x71416282e30626 0x222c42e84370872) (w 0x2a3c4e98495113a 0xfdc3c38175000a 0x1ebc73a400583e6 0x2a6453d8a9d0a26)) (q (w 0x1c9c3af876319fa 0x249c32387a10b72 0xfdc3c3800511c6 0x3b8c54c400583e6) (w 0x182c54e87a10ebe 0x1e1c4d680050bf2 0x2d32002ca5f1506 0x2a2a049c5130b26))) (q (q (w 0x159c23b82e38d36 0x113453b801b0c5e 0x332476284bf08d2 0x29ec51485130b26) (w 0x1d843b18765150e 0x50c5488bc30eba 0x1653f800514fe 0xccc1e0890518c5)) (q (w 0x12189c45508a6 0x291454181cf1d2a 0x3b4c2a14005963e 0x73e2ca85131d02) (w 0x161419cc7631785 0x21c59d449594ee 0x125624a8a7a810f 0x84c0c741cf839e))))) (q (q (q (q (w 0x2e04514483d843a 0x21de34c8a8a907f 0x15624e9c799152a 0x1566099845308a2) (w 0x6a547c57914ed 0x15e43d04c6389f6 0x2a1a769ca771ae3 0x28a43b08d3d08d2)) (q (w 0x15044eb8b810f42 0x3a042cb8a770af2 0x140e78a7f0f0e 0x2fc453d4d3d948a) (w 0x1e1c0e78a7f1a7a 0x3ada0e7c005148a 0x2fc63c385710b2e 0x1bcc69ec6210ff5))) (q (q (w 0x64400d83a91db7 0x22e46bf4edd831e 0x1d8c3c3857316aa 0x32c06285689173) (w 0x18743ca865b107a 0x300c4d688b914fe 0x6c008844c907b 0x2a4425d84fb1173)) (q (w 0x17842f28edc9dc7 0x201c601883d14f6 0x23a41ec5b91522 0x26c21680b3055a) (w 0x23e00680c50036 0x17e40478e391dbd 0x2d3c21a8b150602 0x26b449d877d113a)))) (q (q (q (w 0x7ec514891b1226 0xc4c3e181df03ca 0x1d7c3d283c71856 0x17842f28a991312) (w 0x1e1c2dc8a910bc6 0x3b8c41e8a9d07f2 0x2c7c00281cf17e2 0x14c2002ca4514be)) (q (w 0x3a41df835117ba 0x1d8c22784530666 0x29140028494811f 0x178c53d40059d8e) (w 0xc4e3af87631532 0x29ec080808f1451 0x6b4740844d1312 0x73c2dc8005017e))) (q (q (w 0xd42002ca4514be 0x3a54541408f81d2 0x73e2b88bc2835b 0x29da298c7990ad5) (w 0x2fc6505883d8d5a 0x1f62002c0050726 0x19cc2a34c0387be 0x3a061c68bf09c73)) (q (w 0x162c76ecbc31489 0x314e3118c529dbf 0x39ba771c7871dad 0x18cc3fd4ee79026) (w 0x17c43ed4ee98de6 0xf743ea4eeb8eea 0x3bb636b87730f5e 0x3bbe1d285ed0fad))))))))) (q (q (q (q (q (q (q (q (w 0x3bc605f81090899 0x3a0451487651dad 0x291400289610f0e 0x3b8e3af8ee29daf) (w 0x3bce522800512c2 0x2a62734ce6914ed 0x359c53d4ef39de6 0x301277ac5710b0e)) (q (w 0x3bd47474ef78f5e 0xd8c1cc8255150e 0x2fc522896107ca 0x3bd63bb80c90196) (w 0x275c6eb84291db1 0x3b663d787771522 0x3be640186251d8e 0x3bee2b885911d6d))) (q (q (w 0x3b1243bc79910ed 0x1b3c6314ec58626 0x318e40687d30ca6 0x318c2f18e1114f5) (w 0x15a43a387991d8a 0x318e548861f1df6 0x4ac39589f71195 0x27de2be8ea71cce)) (q (w 0x3ae454a8c6314fe 0x61477c8a9d07f2 0x32c3c3845308a2 0x358a0c2c777018a) (w 0x16e42f18a7b1d2e 0x20347374c638fae 0x954543876118c6 0xe941d783630732)))) (q (q (q (w 0x6144d6819107ee 0x1ddc06480bf148a 0x3bd44b0898903ee 0x3b5c52f8ef3000a) (w 0x3b7c4b04185963e 0xebe1718a768323 0x1b2433b8c638cc2 0x2fc412a8eb9152a)) (q (w 0x2a0c0c88761150e 0x3bcc0028777030a 0x6463c38ebc830b 0x23243ba8ea30a85) (w 0x380c595888914f6 0x26b41fb81eb0246 0x114c22881790bd6 0x2cae19980cb017e))) (q (q (w 0x16e453d85911795 0x399c0d1852f14fe 0x21fc591884917d6 0xefc06e835110f2) (w 0x1144595898903ee 0x2fc0ba844f08a6 0x345a0d1c3330196 0x161c53d88498eea)) (q (w 0x64454181a30ae2 0x32c0c28a290eca 0x144b08787017e 0x3bcc76b8a5f148a) (w 0x151c2348e98830b 0x399c46588371d7e 0x114473b859114fe 0x28a20d1c78708a6))))) (q (q (q (q (w 0x2cae3b28ecb1dca 0x232c41b8ebf1d4e 0x1d642898a7f1cce 0x11443ba85e30346) (w 0x1134754878708a6 0xd8c12983988347 0x3aa43b18edc84a7 0x2c7c0d18a7b12c2)) (q (w 0x297c522800512c2 0x68e0c28ef31dae 0x25841ccc58b0671 0x1d4c59587a09797) (w 0x262477885f11cea 0x29fc2898775089a 0x358e3c383f91c9e 0xd42129cd5b04a5))) (q (q (w 0x94c41f4d5b906e 0x65c0c983ad074a 0x25842c58787163e 0x2a0c5e58a7b0eea) (w 0x3b5c0c2844d0346 0x94e7798a45000a 0x144c5958ea714fd 0x2a743d78e750eb2)) (q (w 0x26246b18ef10be2 0x2f2c53d877504a6 0x68c54182050b16 0x297c7798185089a) (w 0x291400289611dae 0x9c0b94005963e 0x15aa013c0fb037e 0x15520c2c56909be)))) (q (q (q (w 0x68e22984510f22 0x160c3238b8501bd 0x2a0c53d8989040a 0x16e42f385ed0be6) (w 0x77c0df40df889e 0xccc091836a84a7 0x150c25f8544889f 0x2c7e23b8b20907f)) (q (w 0x191a595cded086d 0x1e945d04b8583e6 0x358e202844e9797 0x15a2708c5e10a81) (w 0x1b62737c565009e 0x11e42b34e758982 0x63c00b81531d2f 0x3a8e00985eb0bce))) (q (q (w 0xfdc0e1885b1111 0x5a75fc1231c06 0x54c2b74ec589b2 0x3b5e36486769d97) (w 0x22ba76ec46d0cf5 0x1b3c2374edf8f46 0x18c0b24ee58d92 0x24ee0ef82151276)) (q (w 0x37c63fa8df10ff1 0x114c22885771ccd 0x1dac1a84ef18f22 0x20047584ef38666) (w 0x15d43c386a7152a 0xfe47274ef594ee 0x2d746c74e4f8f0e 0x3bd454e86a71c9e)))))) (q (q (q (q (q (w 0x29142ba878714ee 0x3be61df83509deb 0x2a2a5d1cba306d5 0x95434d82a104f6) (w 0xc0414a8a0b14ee 0x22540b2843900aa 0xdac4448b2510a2 0x1cac102858b0f0e)) (q (w 0x2a5202ac761150e 0x3a8454e4efd8d4e 0x28a454c805507f2 0x143d08b810ebe) (w 0x25842c58a450f0e 0x1d7c75c8d8e80ab 0x162c6c7c7870f42 0x3bfe39387a09d43))) (q (q (w 0x1547504f018f0e 0xafa02ac961148a 0x2a444eb840d19f6 0x25841cc8a449e07) (w 0x5c23c856e8733 0x36a45bd84630e8e 0x1d945438a290d92 0x17c40be8bc30ec2)) (q (w 0x144c08c8a911312 0x16d40c94f058eea 0x1d2433a4f078f66 0x11e42b3856f0a6e) (w 0x2dec2d585ed002e 0x144c08c8a910d92 0x3c140cb8f070eea 0x8141cc8a7b1032)))) (q (q (q (w 0x205c2c58123135a 0x3a84218863b0fbe 0x3bd453f896100aa 0x39540028013148a) (w 0x2584522858b0f0e 0xb8e23e82e29cab 0x2a743ca8a770ade 0xe6453d85131caa)) (q (w 0x3bd453f80550232 0x118c6d44399800a 0x1d843b28a871452 0x1dd45bd8f071786) (w 0x3adc36780130bda 0x18c400b88171032 0x8141cc85b10c5e 0x48c4d68ea10862))) (q (q (w 0x2a444b0858b00aa 0x18ec5228787000a 0x32ca02acef514fe 0x35e21ccc77501fe) (w 0x16ac0c7801708f2 0x28a40828b61107e 0x164c1cc8bc30eca 0xce453d85130eea)) (q (w 0x29fc0a380131522 0x144c2c9839896f7 0x10c45bd88169967 0x3abc54c4b7b8c76) (w 0x3a545bd8d8e9af3 0xebe23e83ae96f7 0x51c28985930ad6 0x1545bd8eb50f2a))))) (q (q (q (q (w 0x29140028ef514fe 0x2dee1d28cdc80ab 0x29ea6c7c38f171d 0x16245e14e558672) (w 0x2dec3ea4ea194ee 0x32cc78386c916c2 0x1d9454c8a871452 0x3a843ae875f0ec2)) (q (w 0x164c53b86a7152a 0x1475680130a26 0x2dee02a8a450f0e 0x29fc750c7631da9) (w 0x64c77780169d6b 0x1ebc00985b10c66 0x16cc2d585429ddf 0x1f541d28ed89deb))) (q (q (w 0x1ebc5f186c91dde 0x393c3538a9d152a 0xe3c52f4e4f9522 0x2a645438a291c9e) (w 0x1d743af87610eca 0x3b6653d8a771daa 0x2d540548d8f14bd 0x3ad476c89ad0c0a)) (q (w 0x5d45bd8a7f0aea 0x1545228787000a 0x3a040c88a288153 0x39b453d4b5592c2) (w 0x1e1c7588b7b8eea 0x162c6bc4d8f8b16 0x3a0652280a912c2 0x2f645e483e51451)))) (q (q (q (w 0x29dc00b86a7152a 0x162c548856f08f2 0x3c1c3a8874712c2 0x4c3d9819502a6) (w 0x2f6454a4eb18b6a 0x10e432583b30e1e 0x249444e88df086e 0x18bc5d08017124e)) (q (w 0x2a741fc8eb10bf2 0x1ebc2da8f07032a 0x4c54887a30f66 0x2d5452f82050b16) (w 0x2e0c6bf4eb192c2 0x191c53d88dd0ec6 0x5a6bfc5b90be2 0x29ec3178d9b0982))) (q (q (w 0xe940d58e6d032a 0x2a446bf87d70fa6 0x16c42fc858b0026 0x5c06f87d68357) (w 0x63c0c9862f074a 0x2a442fc85b10356 0x25a06fc2050026 0x2a54035832d09fe)) (q (w 0x29dc35686a71416 0xea404f81db045e 0x64c00b81530562 0x1f542d584c5031e) (w 0x18ec0098a910fae 0x1b247478a8680d7 0x16ac04bc7d31d8e 0x4c03583a50326))))))) (q (q (q (q (q (q (w 0x3a0475880df0b16 0x25845aa8a5f1b1e 0x29143c380550152 0x17c404b406b800a) (w 0x1e1c758806b1d6e 0x25840028d8f0b16 0x3a0452280550152 0x26b47278a7680d7)) (q (w 0x2a1c53d8a2913aa 0x1d843b187651116 0x3bc475388cb0e56 0x363c740806b14fe) (w 0x2a44b08b5514be 0x29143c3800500aa 0xe94764819280ab 0x1dd42f18f070fae))) (q (q (w 0x114c22889f680d7 0x188c21640978f0e 0x118c02182b7002e 0x16cc71781730326) (w 0x2a1c5148b61020a 0x4c54887610eca 0x2a0c10985970bc6 0x3b4c002813f00aa)) (q (w 0x15644d6809712c2 0x1ac4018a9d07f2 0x1e1c00280130862 0x1ae02a8a83148a) (w 0x258446580dd1ab5 0x46409f85710346 0x16c410b81db0cae 0x64c0c68417013a)))) (q (q (q (w 0xe9468d83330eca 0x2ef43eb8a290766 0x1dd40358a5f1022 0x291454889d70bc6) (w 0x3c1c4c480551506 0x38c2035c0050026 0x15cc19c40a98ee6 0x29140358a7b01bf)) (q (w 0x37e06f8a4480d7 0x197432b84c11d89 0x1b475941a38fa6 0x15644d6813f02e6) (w 0x297c54e8a9507f2 0x68c4088803101a 0x3bd42a18e2f0ea2 0x29ec3ba859701fe))) (q (q (w 0x14548821d01be 0x1ac2f58a450f0e 0x25a06fc0551506 0x68e40888031cfe) (w 0x28a453d8be31539 0x25c5c0876307f2 0x68c2be87871d4e 0x13946068a0a812f)) (q (w 0x2a1c2d880170d4a 0x39a41aa8bd90cb2 0x17ac1ef82211522 0x8be3a887d68357) (w 0x25c52f81ab1d8d 0x399c46388a30346 0x1ac06f89610afa 0x1e1c002845308a2))))) (q (q (q (q (w 0x1ae02a8a83148a 0x19642b784bd1b09 0x16d40ca861f02a6 0x4c3a387510f66) (w 0x1dd44608a7a812f 0x301406fc7d71452 0x8841ef87d9012e 0x20444b08a910bd6)) (q (w 0x16c430f818e812f 0x1dcc38b86d88357 0x1f643eb844b097a 0xac41d283a90cb2) (w 0x20440c78193042e 0x230451444179e0e 0x1f5c2acca7b0eee 0x3c0c32b83dd0b22))) (q (q (w 0x20440a982170312 0x1f5c3ba85588ae7 0x105c2b9818d074a 0x4c0d58f071022) (w 0xea404f81da882f 0x63c0c9801702a6 0x16ac751864f0bce 0x25c0d584170ab3)) (q (w 0x25e4b080131522 0x105e00981ab0ab1 0x5c54a86d51ce1 0x1f5c3ed8479101a) (w 0xe9477d8b7b0ace 0x3c1c0c7819302a6 0x2a4420b80130356 0x39bc76189d2831f)))) (q (q (q (w 0x4c0d58efb16f6 0x1e1c4b0818f0b66 0x29fc3c38efa831f 0x1545418a4500d6) (w 0x144c43b8e6e882f 0x203454a8e9d14f6 0x39ba23cca7f1506 0x37a2acc7470ea2)) (q (w 0x17ac32b8c05034e 0x258420b855908f2 0x2a0c0358a7f031e 0x37e522800500aa) (w 0x216c39a89251741 0x7ac1fb81c31d7e 0x18744d68a9d0246 0x297c06f85f90c3e))) (q (q (w 0x140ba8961012e 0x1545418a450f0e 0x1f6204bc06b14fe 0x161458840df9a0a) (w 0x6ac659849482eb 0x89c32b418f8026 0xebc2b344179022 0x25c2ca8147031e)) (q (w 0x2914002806b14fe 0x10da035c0551506 0x39a477e409783ee 0x9ec684418f94ee) (w 0x35c453f43af88fa 0xd4223cc787028e 0x17942a144958666 0x15ac0d5873d01fe)))))) (q (q (q (q (q (w 0x29ec17185130ace 0x3abc2bc858514fe 0x3b8c4b084790026 0x1453b8e890ebe) (w 0x1545418a450f0e 0x160358a990ebe 0x399202ac75f1d4d 0x1634757406b8b0e)) (q (w 0xb8e2c687a08357 0x10da23ccefb0b31 0x73c522457383d6 0x2a743128658839f) (w 0x26b41fc81a31276 0xc4c701836b1532 0x222c095872b0ebe 0x114c73388cb10a6))) (q (q (w 0x63c752878708a2 0x29fc73388c71146 0x1e1c22984510b22 0x1e1c23c8a770ae2) (w 0x1c8a0c7ca4502ba 0xd5476341a38656 0x2a1c514881107b2 0x1d843b283131532)) (q (w 0x63c52f81cf0ebe 0x25842cb8e54831f 0x63e5228571031e 0x35e20e7c39117e1) (w 0x282c12a86770d92 0x3aa43bd8a45107a 0x73e63181cf12c2 0x150a189c61d0ca5)))) (q (q (q (w 0x73c74c44798a2e 0x193e00b88b8839f 0x193a41ec6c91ba5 0xbbc38f464f9522) (w 0x21de1fc8c2a90b7 0x1b6a451c1471d2d 0x198433d48b985b6 0x231e30a8bfa9183)) (q (w 0x3b1a465c8111779 0x1dcc67a41cf839e 0x29140e78b8e9277 0x27de1fc843493a7) (w 0x16da53dc7751cb5 0x1fea548c6170f6a 0x11625aac4d909b6 0x186c6be4b7b9cde))) (q (q (w 0x2a2c53f84770a26 0x193c53b869b0af2 0x2e3e74585e10baa 0x4f439e8e770899) (w 0x144c2b38565028e 0x16342bc896114fe 0x113626c84d714ee 0x2c9454587991da1)) (q (w 0xefc58688950d36 0x84c4c48a5f135a 0x186c32a821d044e 0x15e44b08a7f0a26) (w 0x113419987870b1a 0x11365148a77171e 0x2c5a5deca8f13a5 0x115422987a51c46))))) (q (q (q (q (w 0x118c7604be38f0e 0x1dd4631ca770a7e 0x2a743278be31532 0x187c30e8615135a) (w 0x17e45de8a7f0a26 0x28a45c787650666 0x63c0e789d3089a 0x1d443e949ad948a)) (q (w 0x12e425e853f153b 0x14545fd4bbd8eea 0x156453f4be38c9e 0x3dc4b084a90afa) (w 0xd441e5898901fe 0x39dc48280cf10f2 0x16dc39f87a30a86 0x115422989d70a2a))) (q (q (w 0x3b9c52f49898eca 0x2a542808c270ca6 0x275e3b287870d42 0x318c2898a8f14fd) (w 0x193c4eb8a870ef2 0x2e3c22689ad1312 0x73c514833313a6 0x145228787031e)) (q (w 0x14fc3aa86748c9f 0x3a643ba84630daa 0x193c54c8be3171e 0x2e3c002844d135a) (w 0x29140c781cf13a6 0x196a002c9d31d16 0xfe41b5418f844e 0x113616c86da839f)))) (q (q (q (w 0xd3a327c5191cdd 0x2dbc3f349898782 0x160e2c18880935b 0x274e30183f91681) (w 0x275e2828083016d 0x291252fc6610ce9 0x90c33c4a7f9d1e 0x2dbe37b871a951f)) (q (w 0x19dc12a8eab1451 0x1a6c5058a8b0cc2 0x29fc54386c90d5a 0x29fe3ba8a77152a) (w 0x29fa54ac1ff086d 0x145418e951d72 0x6b600281ac94ff 0x30825c7c6f30e41))) (q (q (w 0x6b43d04be38206 0x2a643af8a450f0e 0x181432341ad94fe 0x2a66240856494ff) (w 0x3ab25fdcb550e3d 0x1e1c0028a83035a 0x164c5e04005948a 0x14642b441ad820a)) (q (w 0x2a0e3c28b80948b 0x1dcc5c34bc18aea 0x30864068354970f 0x1f4a613c79d06fd) (w 0x1dcc3d786c91002 0x33d63c28b8898c7 0x34162f187750a7d 0x356e2f188031691)))))))) (q (q (q (q (q (q (q (w 0x2fc26bcc3a30fb1 0x127c31b4bf18716 0x32e63ce8cb89afb 0x36ca6bfc61d0fe9) (w 0xb4c12f4d858c42 0x2fc65f880049b1f 0x36ce3cb842706fd 0x37d26e9c3c1086d)) (q (w 0x37d6403849b09f6 0x2382701cb4306d9 0x2afc00b80110036 0x33a62108ce89c47) (w 0x159c2b4847d1be5 0x20c0dc4df38f32 0x18fc61d4e318bd2 0xfe43d28c291846))) (q (q (w 0xc8618a83208c7f 0xf5c37883190e35 0x1e4c3454e4f8fb2 0x1a3c3cc847e9cab) (w 0x167c24c4e5b8d1a 0x1e6c62b4e69896e 0x1bb43c9869298af 0x39fe01b825e9ce3)) (q (w 0x30ca740c66113e9 0x1c941b54c33840a 0xf5c6e14e8b8e56 0x3ac4164e8f857e) (w 0x170c4184e9581b2 0x5c00d890e9063 0x231a74bc9730022 0x64a463c5d70a32)))) (q (q (q (w 0x200c66b4e998752 0x2bd2751c7510e96 0x389a752c69b0d4e 0x2d0c1b54e2797ce) (w 0x2c8c592812b0f22 0x3aae1d182be9d53 0x3ab63eb87d305b2 0x37ae57e80111bd5)) (q (w 0x3832758c5750c8d 0x752706c7950a32 0x1e147464e999d32 0x1d3c1ef87d49d1b) (w 0x13a43804eb38e82 0xadc1f5470185fa 0x180c6084eb5855a 0x8dc4c44eb787f2))) (q (q (w 0x34324c4c76b0466 0x232449287a10e4e 0x1ca43d049258f02 0x249475cc5531a1b) (w 0x2496307857d0f02 0x3afe2e483c7165d 0x15aa760c45f0cf1 0x4944924ec38292)) (q (w 0x3b160f28436924b 0x276a66dc27f19b5 0xe0c763c9c30d5a 0x141c11280b49d93) (w 0x2e6e5cd85529da3 0x224a030c06102cd 0x3b4e53c801b0022 0x175c00884fb1a55))))) (q (q (q (q (w 0x27cc32d86570bce 0x1ddc2f181ac9db3 0x9543648e569dc7 0x1a6c4f589ef1dcf) (w 0x276a777c7770d46 0x3bbc4ed4ef18d46 0x27e435389da9ddf 0x3bbe7638eef1deb)) (q (w 0x3bee00b801b1125 0x1a9c4fc4efd8022 0x3c1612d8c4c9e07 0x3262783c58913b5) (w 0x279a784c6ed0f26 0x1a1c2b74f0b9e0e 0x2c23746878eb6 0x3c3e44387e29e1b))) (q (q (w 0x3bf2788c4c108d9 0x3c4e4f986290c5e 0x1e8278ac57913b5 0x16344ed4f178afa) (w 0x255478dc7a11e33 0x3bbc4fe875f0f0e 0x276a764cec91396 0x3c1c3d04eef8d36)) (q (w 0x3c7e2c287a09e3b 0x3b2676483911d8d 0x3752790c4f70c99 0x1a844f54dd584ea) (w 0x3c965e189ca9e47 0x3c9e34784d71cb5 0x59a794cf2313f1 0x138423f41f583ea)))) (q (q (q (w 0x29fa796c68d1e57 0x26244e34f2f83da 0x3c545c049899d92 0x3b1a78acec9138e) (w 0x16e464b4f318726 0x1b2433087d30cea 0x27ac4fc89ef0ee6 0x1dc435286a90d3a)) (q (w 0x27aa64bcec9138e 0xb6c36c4f339de2 0x2e044e34f35898e 0x17ac3eb4f379d92) (w 0x3a41d9897d1e73 0x8cc11b8353069e 0x3cee76489c70ee2 0x1f5a79ec7510a8d))) (q (q (w 0x1bd468d4f3f8be2 0x178c1178d169e83 0x1972117c7750b2e 0x89c20b8f4389b2) (w 0xefc26089cf002e 0x1ec4449897d1a0a 0x40c07f80f30ea2 0xecc1178e610fae)) (q (w 0x1dd476489c713e6 0x10da117c5e30b2e 0x27cc7694f4587fe 0x1b3c7944ed38c2e) (w 0x31ec2728ed30daa 0x2d2416c8be71c4e 0x27cc11887971752 0x174a769c5e30eea)))))) (q (q (q (q (q (w 0x81475845d38962 0x1d9478b4f478c06 0x13343998c489e93 0x1e6c66d4f4b9b3a) (w 0x3c563c28f149e9b 0x87430a80271df5 0x3c544f189f30bd6 0x3bee3b98f32804f)) (q (w 0xdb277ec9f31df9 0x4640a489cb0f0e 0x3c544f18237046a 0x3b4e76989de9e67) (w 0x87430d80df004d 0x1d444be85690bd6 0x277c79d80e90e8e 0xd4c78a89e3045e))) (q (q (w 0x1d94119834f0766 0x9e11b8ec9138e 0x32cc3d0858113bd 0x9c1df89e712fa) (w 0x313c4428bd5069e 0x8cc11b82350f0e 0x271c3b28f1513c6 0x32cc4ef40df9d92)) (q (w 0xefc4f3897d0b02 0x8cc11b834f004e 0x271c3b28f1513c6 0xefc54a40279d92) (w 0x277c289839912fa 0x278c76489c70b02 0x141c5c84f4f9e2a 0x7ec0f2892f1342)))) (q (q (q (w 0x271c1df843703be 0x3d4678a89e31d92 0x277c7a9c58513b5 0x3d5e4be8cb31eab) (w 0x225c7a789e71ea2 0x3c544f1802717aa 0x3bd479889cf1e6e 0x12ec77e40279df6)) (q (w 0x31b4212862d1d5a 0x3c2471387f50c4e 0x28044f787af0dda 0x27cc11887810f06) (w 0x3d3e78a89e30f3a 0x3bec06f89cb004e 0x9e79889cf1dea 0x277c43f88df1925))) (q (q (w 0xf5c2f6834f12fa 0x1b3c5cf87d30766 0x1bd44f38efd03e6 0x187431686271342) (w 0x1e543d78d5d1932 0x8cc4f98231046e 0x271c3b28f1513c6 0x323a06fc5f91d92)) (q (w 0x25f45ea830103fe 0x12ec2f9834f0e46 0x8dc3ea87d30766 0x3b244e387650466) (w 0xb341974c8f8d9e 0x12ec28282ed0fb2 0x14472388bb198e 0x1d4c2b5837f0716))))) (q (q (q (q (w 0x1b3c647874f0ea2 0x187c789879d13ce 0xffc1fc89a11396 0x278c4f980df1402) (w 0xfb477a8efb1e2a 0x37e79889cf004e 0x2804197c7811e6d 0x9c1f68ef51abe)) (q (w 0x22ee78a89e301be 0x16044f382131db1 0x1444e188931176 0x146c1bf89df0716) (w 0x1e742b487590a26 0xffc1fc89a11396 0x37c6af85671402 0x3cc44e7802707da))) (q (q (w 0x9e77a8f1513c6 0x277c2928edf1e75 0xd3c1a98239045e 0x271c3b2823317aa) (w 0x1e8478582371d92 0x3ccc4e588850f0e 0x278c77d80270292 0x3b244e387651e2a)) (q (w 0x1fd42ad8e54804f 0x278c7a786ed0e82 0x1e1c4e5877f1e2a 0x28043d7878313de) (w 0x9c4ed8f030f02 0x8be01b846c81bf 0x9c2b880df0f41 0x9e76489c70eca)))) (q (q (q (w 0x3b244e387651e35 0x224e013895501bf 0xecc4ef87751e7d 0x8cc11b834f190e) (w 0x22ee76489c70eca 0x27e436886ed1c4d 0x26864f982311e46 0x162c2c38ed313cd)) (q (w 0xf5c37d8cda990f 0x26863e987d71342 0x27cc11887750be2 0x27bc3c389cb0efe) (w 0x1e0450087af0f06 0x27cc11889a0991f 0x16e43c189ef0efe 0x271c3b280e50a5a))) (q (q (w 0x1cbc64789df1d92 0x22ec643887f17d6 0x272c3c08a010f5e 0x8c601389550f0e) (w 0x1d043b98d4b1e51 0x277c64b89c30462 0x21fc5f58c87191e 0x28044f787af1176)) (q (w 0x1e1c3c087831396 0x2554449877f0e5e 0x14043914231804e 0x1e0444948bb8d9e) (w 0x268678c89549127 0x33544e783bf012d 0x31ec1f68b6b1396 0x2f5444b82350c3a))))))) (q (q (q (q (q (q (w 0x8c44be80dd06a6 0x8dc3b2802712aa 0x1e541198ec9138e 0x28043d78f1513c6) (w 0x1b2454949f39126 0x1a6c35189ef13d6 0x321e6a689ea96d7 0x24bc4e1832d16d5)) (q (w 0x1a9c031806513f2 0x7e40b388931402 0x1d941a9887f10a2 0x25f406e8233046e) (w 0x162c76489c70462 0x9c4aa89f313ce 0x141c32d402793b6 0x164468b4065844a))) (q (q (w 0x27f2118c5130eea 0xc0438d4027804e 0x1b043f0843b0dbe 0x1e843e0863d0c86) (w 0x1d943c087a518c2 0x2d3c76489c70782 0x246c5ea889710f2 0x18f60138989106e)) (q (w 0x3b1a449c7651e39 0x27bc77889eb1a9a 0x2e043c387831396 0x3c1c497cec9138e) (w 0x1b1a31ec63d1402 0x168428888f51de2 0x1f0448284b70a46 0x8dc3c087a518c2)))) (q (q (q (w 0x3c541528239000e 0x271c1e087050eca 0x20dc48d88791d92 0x2552003c0271312) (w 0x2cd42c68b4b1e66 0x280430e86ed13b6 0x15c477789ef000e 0x21e45928f1513c6)) (q (w 0x18f44f380271312 0x24bc3c08a00800f 0x3b244e380071702 0x15043bc8d74800f) (w 0x27ba013c543037e 0x1d943fb86ed1c1e 0x278c1978a010f2a 0x8e676489c71e2a))) (q (q (w 0x271c3b284151e49 0x352c76342a59d92 0x1e1c3c189cb13de 0x1e8478a89e30f2a) (w 0x280415282390e9e 0x3b244e38765065e 0x3c1c11cc007139e 0x17842ea8efc854b)) (q (w 0x18542808efc865f 0x15c467086570cba 0x148e78a89e30472 0x3384291832f1ea9) (w 0x8e42b88f1513c6 0x2682197c2a513ce 0xa944f3832f044e 0x3bd411c8007139e))))) (q (q (q (q (w 0x27bc64389f8800f 0x1a9c35189cb1402 0x1e843c387810f06 0x8e676489c70eca) (w 0xa964e7898913f9 0x2e02197c2391385 0x1ab419745238f02 0x150a197c9db0ae2)) (q (w 0x37a2d0c5e50ef2 0xe4c4aa40df8f02 0x3d5c4fe463d81be 0xd3c4c487a1077e) (w 0x278c119823710f2 0x271c3c087651e2a 0x8ce31e89cf1d92 0x2c94612838b1395))) (q (q (w 0x273c11b82350466 0x37e06f89550c7a 0x8ce78c823913b5 0x8ce119838b12a9) (w 0x1c401880b0549 0x271c7a98bc8800f 0x8e611989cb1d92 0x1e1c7648893138d)) (q (w 0xa964f382331396 0x1c08c883910f1 0x277c28982a51696 0x8cc4e587870472) (w 0x8dc11a80df1402 0x3b1c1978f1513c6 0x37e5f88960800f 0x197a119c4551159)))) (q (q (q (w 0x131c45c423588aa 0x8e64028eec846f 0x6b2152c8011e11 0x1df46d441ad8efa) (w 0x18f63c98d4a865f 0x20f232fc4bb1779 0x1e74731483d8ee6 0x22b63bb88ca9127)) (q (w 0x39a245cc21f1c61 0x176c49848cb8d62 0x24be3c889d491eb 0x399a498c1ef1b5d) (w 0x129c6fa49558f22 0x258e403896292c3 0x37324bec1ff18c9 0x1ddc6eb49898f26))) (q (q (w 0x12be3b484ae9343 0x380a1bec79506f9 0x1e2c5cd49c38f22 0x1a1e3cc8686938f) (w 0x3ada4e5c7931b4d 0x2c03d49cf8f1a 0x3408b407980f2 0x1d24349407b8226)) (q (w 0x12844c441138d1e 0x12862e584ae822f 0x12be25f84c30379 0x1f646c987511c71) (w 0xf942f8868f8fae 0x6c07146938216 0x151c01b8e0481c7 0x2f146c987d90ea2)))))) (q (q (q (q (q (w 0x1dd42f8810b07ca 0x27566788e1c9313 0x1f644edcf35037d 0x278e125835293bf) (w 0x3b324f3c8031871 0x13043ec49eb900e 0x2c9459189c293df 0x27ce25f822e9387)) (q (w 0x361a4fcc5990cad 0x31e466649fd8f2e 0x1da439a87390f86 0x58e09581629403) (w 0x1d6a5b5cae91b49 0x1f625cdc7af0f2e 0x1925dec6d107c6 0x151a5e2c61d0b2a))) (q (q (w 0x1a9c57e4bf188de 0xc841958c65955a 0x1e043c38a5c8643 0x2c1c3538ab098f3) (w 0x2bac3518aae990f 0x2bda649ccdf191f 0x1a6c5794c978d36 0x1e1c5264ccd955a)) (q (w 0x1a8c4c64cdb8f0a 0x1bec3ff4d17932a 0x35763518aa49a97 0x1a6c56c4d7595ae) (w 0x364e3518ad69b0f 0x7f649681fd12f5 0x7f40f381f11255 0x1a5435d8cd083e3)))) (q (q (q (w 0x162455141fd8f26 0x1dac31f4cd18aea 0x195a31fc3330782 0x18742b74da59e86) (w 0x17a432c4da78f2a 0x16446824da98a02 0x168e2d185109b5f 0x10d26e6c2011c15)) (q (w 0xfe43c683331bda 0xbe416b8eaa9baf 0x75c5d681b90376 0xda40208136975b) (w 0x5346f94ded86d6 0x37d600c800d0c3e 0x11d2701ca9f1681 0x13f400844759142))) (q (q (w 0x200c4fe48a18a06 0x2a0436b87d29c17 0x1d043aa85469c3b 0x192c25886469c63) (w 0x31f60038c7c8963 0x2240ec0071039 0x1c4104009800e 0x20b6003882c9043)) (q (w 0x20a2411c0071045 0x1c4394829800e 0x21d6003887490e7 0x209a437c00710dd) (w 0x1c4354827800e 0xaae00382aa90d7 0x2eca54dc0071535 0x1c1e64bb3800e))))) (q (q (q (q (w 0x15e0038056879b 0x3ba06ac00701a9 0x1c6a740ef800e 0x38e60038e5c9a9f) (w 0x15ca003c0071d29 0x3dc45a457387fe 0x32463988c909c8f 0x1c9c64881f318d1)) (q (w 0x39761ff860b0fca 0x398e414886904e1 0x2ec09882e90d06 0x2c943058dc518a2) (w 0x39a61c58a489ccf 0x2e04733858912ca 0xa2c30587e701be 0x397421b8895004a))) (q (q (w 0x234a733c1f307fe 0x399a446c5d3111a 0xf441648d39d7a 0x66c06b81c3038a) (w 0xf40e2419b81ce 0x36400381770386 0x2154468819b0ba6 0x12c4268849910da)) (q (w 0x216435986470c96 0xf644d88df112a 0x1c9c4698b79069d 0xffc3058c910fca) (w 0x5dc44c843682ef 0x18da0bbc3ff03e6 0x150c26f819b8b4a 0x15ac3ce85130ad2)))) (q (q (q (w 0x1dd4551879d0a26 0x18ec5878aa30292 0x29244b285890ae2 0xa3c6278ab10b12) (w 0xf47208cf50b12 0x7cc0e087df01be 0x1c9c5fc8b150fce 0xffc30587e50f5a)) (q (w 0x3af444a8b25019e 0x10dc44b8bd5069e 0x1c9c64881f302ee 0x39741ff860b0fca) (w 0x13e41858bb2807b 0x70e3308d4882ef 0x10da01ec7810079 0xf40e2c927113a))) (q (q (w 0x1c7201ec1f307fe 0x218a147c2d50596 0x2442268c24d1052 0x2b7400d8011002e) (w 0x17cc2ef8e968ba7 0x21662ba8c4890ab 0x1b9c2018f0f189d 0x53c2b4426d84da)) (q (w 0x27ba373c51b0f3a 0x3d047244863897e 0x7860f08c8891a7 0x26c44c68ab31542) (w 0x2be24f7ca49145a 0x19725bcc7810f06 0x6fa5fcc2270b2a 0x31fa72ec2db05b2)))))))))) (w 0x399e0898c7f847a 0x174265cc1491971 0x159a468c86d11a2 0x74acdf30902))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,15089819494550180372486),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,544758907139085345617897300116),(21,1031448573777092741),(30,4685909879624235917343),(34,1108012517093875847),(42,8389320729),(43,8052809885671217246535492279984153),(48,84628054184646193696636945),(50,77380144799411771630887057),(53,69827377668121),(60,92369178460297),(61,954862087519273109),(67,4462669916623847844076646281920645),(71,93091568137790504300855325),(73,1148536116774953113),(75,11806208975238779346969),(82,113260906021007),(84,9445872513900143747292),(88,5192928283521508548468786924470430),(106,168797668150216573936684183442075429158916),(111,548888),(113,8634058124478226407589),(119,207993875794555023565875363844),(137,130857387475110),(139,9408924972109419520162),(141,8634103167071704154309),(177,84628054391824420939399176),(186,7919542345),(187,1248986025796747394734326425294449235749904430),(194,9076770979996205965462),(199,77379554490087314971697305),(200,53330005368857),(205,9371954918371362455710),(209,9445818463005819019433),(213,68724376133657),(214,990910129817165977),(225,9076870067985376010409),(226,1724914395572043808),(231,93696437024588977114857494),(240,314463369482712331315488989209),(248,711654512695975969),(250,84628054130599149541924872),(254,631419243840446821342454792354),(279,116561924366501),(280,1139534415213011092),(281,224307217989731),(282,216060880781411),(283,138554573168781),(284,1148557008569901229),(294,10773348923201055662084),(295,6863004042621361627236),(297,8117414155483744403489),(303,810742502202318980),(304,1026919682631073957),(305,40546078726349731936860903593536077972),(309,255035295425001063863829135382),(310,38387896309799845997486127),(312,10847144907794660253702),(322,819750800968704134),(323,1035923583082487942),(324,1035927981531652230),(327,1085498366040055973),(338,1148557009375518910),(341,1806001728584532012),(345,77380144857956366622785709),(369,64878971265049),(393,77380661308244735987212496),(397,8633945523490613641361),(400,869296994543542434),(407,8117535783463230546077),(412,5906276407),(413,11437512784544503349267),(420,100067639189659),(422,1387141674136010772),(426,9445872508951536042172),(435,19647332212727234408218646),(439,6715326459403781218327),(446,5172633490890096238072543470485671),(460,9335025395928627650713),(464,130870721258093759498174490),(471,1040457422433755271),(486,307041168527758110209454997532),(487,8633945525139679756445),(491,9335106447525364908189),(516,120897230824728158263427102),(518,8633945526239057166495),(519,9408893426020367302818),(523,76472860125378542650794137),(534,5152281742740121736583994464714894),(537,11400380605617169367072),(550,1135039063399170237),(551,93696104730988573517668377),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(565,125358554316997),(566,116561924366468),(567,125358017388676),(570,15053002574194771812358),(572,9003002018649833898131),(575,117661570228358),(576,126457663250566),(577,126458200121478),(586,11363716799950899027988),(588,15053020595190753755202),(590,923326993851793540),(592,114860497212358231730036813),(593,932334193106534532),(596,986377388634980484),(597,119860593524899),(599,7564052382712339865754),(600,12986944728738331992096),(601,2271899778577775274351287710793772),(616,247607956756593339174915981316),(636,2271892346101135253292025345753104),(648,14757800630218742456338),(655,981902380739747986),(657,8523546677),(664,8523368657784919343254),(665,12544200349672429617172),(672,990910679573102740),(676,77380587570808037050065044),(680,12617996333166656798742),(683,232759326963731751916120752136),(684,1130525566757953671),(691,999917878962077846),(694,12618009843414641926169),(697,11806488200064943775769),(705,37782510945685360687357977),(720,69219305180665321144688788),(721,14757823148216879308818),(745,1008926177124515936),(766,119688342092277903713206338),(767,106389051208818866430148639),(771,1144034165945630846),(772,106389051190798420002734111),(798,9408924972110828724393),(799,38388006895667805359087654),(807,9076798003793396162695),(815,9445872495206566863053),(817,15436906723),(822,7221102365501370080754225102749720),(828,129757741613220),(831,131401304367238),(835,5071206587893929989214439466221718),(839,5192923329947630627136762545610900),(841,77380587606841781669765277),(858,1387138925356941332),(859,1720444884563615838),(865,114852565098911132782338093),(867,13429734148748914294828),(876,1080994217999302828),(877,1135039063399170220),(878,633901471333153051283839123660),(883,999917878961954963),(885,13503521126143398363182),(896,131957436235919),(897,1144046262788145326),(925,130568490055422470280331314),(950,102762421305909871135719444),(989,1144052860663316666),(1004,1153060608667254972),(1006,126456656355462),(1011,1720444884026638398),(1012,38387453479834795660148768),(1021,1153061708313116862),(1022,113260906135695),(1038,1751936540138848260),(1039,11437553313091718209561),(1040,1769950938648330244),(1041,1787965337157812228),(1042,4612082381927397867549),(1043,1751958533056086060),(1044,1823994134176776196),(1045,3318039),(1046,1842008532686258180),(1047,7748447747163028619411),(1048,1032479775975951629076266516540),(1049,37782326460230224746815508),(1050,9445602263833211363488),(1051,3547445),(1052,15237542059880044871702),(1054,9445872508951535780027),(1055,9002984002601856114836),(1056,3547409),(1058,9445881516150924902576),(1060,9335065929974743187604),(1063,3449113),(1064,3514649),(1065,3547417),(1066,9335047910074916995096),(1067,633901773896568258178059108436),(1068,12618144956902162448454),(1069,77380144857966262831538351),(1070,3547423),(1072,3252517),(1073,1153060606586691772),(1074,3186983),(1077,1769972931565568044),(1078,14352044320389790793794),(1079,1783483730447679532),(1080,14499618272979467206722),(1081,1819512527466643500),(1082,1842030525603495980),(1083,314474553190408538990576066592),(1085,2531609),(1086,67102393593621030745907350),(1088,37782326460230225082359833),(1089,292173496603584993958035767328),(1091,3137847),(1093,3547447),(1094,20605184100368234344513846969725632540),(1095,106390158035981287140098077),(1096,9408947493957323702462),(1097,7969961830873688367239),(1102,3547457),(1103,14647120165776485146642),(1104,8634089656273022886021),(1105,8191327264457945718919),(1107,14942340130748496445506),(1108,3285353),(1109,14610298737421724516418),(1110,9335178524913699397813),(1111,126035018231867610875183154),(1112,80273342496875),(1113,9408979023553701462238),(1114,756685010740740136),(1115,1026900988382969956),(1116,8301958157414907936913),(1117,9445872508951267483824),(1118,84628054184646193696653329),(1119,74357940935341591244529842),(1120,1099005318040944804),(1121,2393564522011669832017055712542742),(1122,3449175),(1123,1139534415481462938),(1124,3514711),(1125,15053034108739421585474),(1128,2150173130585465956269840052797468),(1129,5172640920948884651417298712109218),(1131,12950091770787864870978),(1132,80273342496840),(1135,3514721),(1136,954843394345042004),(1138,864771401797632064),(1139,1134987379439861884),(1140,3449189),(1143,1143994578694602878),(1146,9445872508950864920789),(1150,14610325770565971460142),(1151,1080944183911415920),(1153,810733700538114069),(1154,124826092412252981700476978),(1155,963850593599782998),(1156,819735405523927094),(1157,1035908187637710950),(1158,3137845),(1159,684627416702812184),(1160,1008886589873487968),(1162,75566055071195379098968221),(1163,810728206269186100),(1166,77380144799411771631329440),(1167,657604719426961424),(1170,572004985794191385),(1175,11437373174605322534943),(1176,1441187618040832017),(1181,9445872513900143747260),(1182,594282855571058041966338416809),(1194,103366404595866019574505497),(1200,9408974517204422500559),(1201,631425893485978637699567075476),(1214,37783433390982034291671069),(1220,9445872501803636400285),(1221,1867817),(1232,5192923331761462141452026243301538),(1238,314470019017617729175188652064),(1239,711649014467035166),(1249,124825059259460919339827222),(1251,945889557857576023181557948438),(1253,631425591586592153365460287678),(1254,7268841412844082880644),(1255,7748727257968783139535257269100566),(1257,103670074941846170930438166),(1258,1884328),(1259,72845344589573134576918664),(1260,1040455772025577638),(1261,594282856124500891624589729940),(1263,5192923328738667914020240177209492),(1265,93091568209844249846513669),(1267,9408979023553500029150),(1269,77077913344508114605703313),(1271,5152256980916947620905830880706585),(1273,121510263562405),(1274,1040455772025577641),(1275,11806488200064943972400),(1276,633893310382813301946463813784),(1278,9445881522747390484639),(1280,309512818362206001125778497556),(1286,14130737419306098114582),(1301,4686035992508094652447),(1314,9076798003793396162710),(1315,42540427911503349861769561325069213852),(1327,1099008066954502340),(1328,9445818464106740195533),(1340,9408893443614701092999),(1341,1148557007496159389),(1342,77380587633871627382128813),(1343,106389051208817217095598111),(1344,633901773896676373164203933900),(1345,5906292789),(1346,633901773527669425848832401556),(1348,14227808343),(1350,15302557813),(1351,129757741613093),(1352,9408852908469007302810),(1353,9445881516151260635312),(1354,11806353092076257116189),(1355,5192928284428498061084938158391454),(1356,609136020754362200886062203014),(1357,65969876167093161339265914265216925700),(1358,9445872510601273245907),(1359,1144014365272825887),(1414,11806208974138932191261),(1415,14227873881),(1416,7919566933),(1417,123159665344601),(1418,14093884498194169839678),(1419,14093884498192558907423),(1420,6383316631413488566420),(1421,15053047628335000698926),(1422,1720444882952806462),(1423,9408879927867479834831),(1424,9408812373322977894598),(1425,3383639),(1426,3383607),(1427,314463368375831114154378469384),(1428,2393542229418190921537392270819348),(1429,292173496603584993957834391574),(1430,3416445),(1431,2535603292888472296343975930331168),(1432,130857387319462),(1433,17047519358),(1434,1153061708313116883),(1435,15302115358),(1436,837758051981418645),(1437,544759509646406076895413289100),(1438,2810137),(1439,13023973324872827199510),(1440,12655038443398636167190),(1441,12617996333166656643094),(1442,11437512784544503603222),(1443,11437373172956055117855),(1444,9445881522748330311893),(1445,9408852906269715611798),(1446,9408812373322977501337),(1447,3383679),(1448,2576175541550174941234547688718396),(1449,314474553190408551085539557407),(1450,1153061706366836926),(1451,8744567407048492089396),(1452,8744711522236567945300),(1453,99510097608728),(1454,8389574744),(1455,9408979022452780179644),(1456,8117540287063797440665),(1457,3121473),(1458,9298023808193998979227),(1459,9408979020803512697013),(1460,1148557007965921461),(1461,1026940575633997924),(1462,2576168112700718175857000131002400),(1463,9445818463005751771311),(1464,12986944728738264907808),(1465,77077323035185857238147232),(1466,5192928280801277920932169986097311),(1467,977365238222061640),(1468,17047535735),(1469,4990022473165680938140083596443780),(1470,977365238222078024),(1471,2548021),(1472,7919566901),(1473,3416405),(1474,106389051217826615440973855),(1475,1139543212245663940),(1476,64878971461719),(1477,84116934934568),(1478,35187996295192),(1479,9445881516149381390512),(1480,77379554463065167451390111),(1481,11843246596168608317472),(1482,2629941),(1483,3449173),(1484,9076811512392851906713),(1485,77078356151936474907336882),(1486,14093884498194169970750),(1487,9445881522748867313852),(1488,14093884496543291547703),(1489,11437512798838624542742),(1490,1396164267157676070),(1491,3137857),(1492,9408979022453115945148),(1493,2629943),(1494,318541185977412686956187226029941211709588),(1495,1139536614974398628),(1496,139104663273524),(1497,262470492037476332793191841836),(1498,9408924976506190790818),(1499,77078356138432821710004386),(1500,9445872513898734330044),(1501,7919673432),(1502,9445872508950931742893),(1503,9445872513898734166197),(1504,6510272565),(1505,7785349175),(1506,77380661380305078736593041),(1507,5192923329947815094563755007525026),(1508,5906030645),(1509,14093884498192558989367),(1510,9335025395928627650708),(1511,6198831174628346757150),(1512,84116263829544),(1513,815243901798891560),(1514,3416373),(1515,84119820615720),(1516,9445872508949925167261),(1517,10367592619970448998420),(1518,2793781),(1519,217903139613466041255649902612),(1520,131956697399320),(1521,73752924578172770226217093),(1522,1071983718196240553),(1523,9408893424920318804130),(1524,1724914395571945504),(1525,3514709),(1526,6641553030194527731764),(1527,64878971379797),(1528,604183656060510382628975837316),(1529,68010047053911997807755400),(1530,702601128650973237),(1531,8302007728899599098006),(1532,77379554481079565961142425),(1533,633902378027517763353822347440),(1534,712789),(1535,77380587521269540660576461),(1536,77380587593328784368664781),(1537,9445872506202152771741),(1538,9445872513899069612189),(1539,9445818464105330745541),(1540,633896030576569881606447734944),(1541,9224371956933029240979),(1542,9445818464105330647209),(1543,9445872508950126370985),(1544,7748727257969557929808502066757654),(1545,2287643992258964013076),(1546,12618009847264073793558),(1547,1040445326731427912),(1548,66497856775239681491239059),(1549,3121461),(1550,37783433305389451108917273),(1551,11400650854583918886972),(1552,9335137994716412084412),(1553,2576175539735826751410799137669158),(1554,11437553318590417354790),(1555,7932955736241568268438),(1556,38385793119740276106379296),(1557,314474553190408538990710325280),(1558,74357940935341590908985522),(1559,309521886338902304169849667620),(1560,11363716812595618291732),(1561,711652310518341665),(1562,2271904730338006202848682145497134),(1563,3137879),(1564,9445881522749001547998),(1565,38387896201690914952200230),(1566,623995533130319274531454812356),(1567,9335106447525834768546),(1568,15385147574505182036028),(1569,2535603292888472287334577115463712),(1570,623994323983116211369488777349),(1571,11363716799950899028004),(1572,103367843486943064869191750),(1573,1139531116677685405),(1574,1139536614974136484),(1575,11437512784544503603238),(1576,11437553318590417379366),(1577,68009715161149554038136982),(1578,2576168112700238546999185020272672),(1579,75566866777478066511241399),(1580,74357940935341591244529847),(1581,14020097521899197530204),(1582,76473634987712128990462130),(1583,102762273731957281459183645),(1584,14020097521899197399100),(1585,1148557009375502556),(1586,1966315),(1587,287221736446443471758726299680),(1588,287221736446443471758726266900),(1589,38388006850631808615448607),(1590,1153054011731607725),(1591,314466089824209518745889587232),(1592,100067437764742),(1593,1148555905367113890),(1594,309521886338974364513270726688),(1595,71333560125763489279221905),(1596,17047142519),(1597,9445881522749001416894),(1598,519972560624373217060128007931352217821228),(1599,8634116660276118233255),(1600,77078097897519442973646995),(1601,1040423327975784488),(1602,8633927506343123763357),(1603,16913399932),(1604,314463369482712331315556114457),(1605,66497856775238581375606917),(1606,1031448573777313925),(1607,16107995248),(1608,1720444882952634419),(1609,1966308),(1610,9408947493956786569375),(1611,138553901154377),(1612,9445881522749001547966),(1613,1855518784631472160),(1614,9002984002601855197205),(1615,7969952822025031950489),(1616,103367511535621730644574230),(1617,62870636653085369849487502),(1618,12654903335411560087584),(1619,72845455256526777146785932),(1620,8449599696438547349637),(1621,9371909852130196578344),(1622,75566940623001156706558099),(1623,9408947493956987871391),(1624,8523260544995784310824),(1625,1139528917520195737),(1626,66499000599473590939918484),(1627,93696104744499372399837215),(1628,8191327264458348617881),(1629,9076897086833086128283),(1630,631423777755100320911433457798),(1631,287228385649131817761157406740),(1632,1099004218328064164),(1633,9002984003701568995476),(1634,14093884498192089227295),(1635,1153054011731583152),(1636,968391031027835033),(1637,963859941059395735),(1638,1925350),(1639,1144019871287582878),(1640,14362091609),(1641,74357239914028594649227462),(1642,9408965501208202059959),(1643,77380661420849020926410911),(1644,1144046262788087982),(1645,14362787959),(1646,995397782700515474),(1647,1867889),(1648,77380144799408473029337248),(1649,77379554476576516559077533),(1650,126454038077464),(1651,8892402629996791210160),(1652,77078245219249011094184093),(1653,125354526449688),(1654,9076811516241478590614),(1655,66497856896837421320347796),(1656,1884201),(1657,16913170549),(1658,7785422935),(1659,12214255657),(1660,1085493418036592804),(1661,67102393539577835217404039),(1662,1720444884831944766),(1663,2535603292888878115704199061323844),(1664,77380661366797577248817318),(1665,77380587570812985120686244),(1666,9335065929974743187652),(1667,1148548762367180966),(1668,1040457422433992870),(1669,67102393539577835217404049),(1670,7919566931),(1671,9445818464106471612592),(1672,12885426217),(1673,74357940935336641697374386),(1674,77077913385045457242562722),(1675,15302098972),(1676,12080021545),(1677,9335106449725394895010),(1678,126455917215785),(1679,1108016365720871110),(1680,9003042556541622657188),(1681,633902378211998707192077582498),(1682,9298194926832661831741),(1683,1134992872836702269),(1684,8523776088),(1685,1966121),(1686,9261364533069014925476),(1687,15302311990),(1688,5192928282312435154891671529078943),(1689,15302557780),(1690,16108011621),(1691,810733703222796349),(1692,16913301621),(1693,77380144799411771899838671),(1694,9445881514501254799550),(1695,819741998432395327),(1696,15302295669),(1697,15302295604),(1698,16913301628),(1699,5192928280801167231442936556495010),(1700,9076870067985174683817),(1701,77078245480481981489201327),(1702,9408924972111030050985),(1703,14647012062339038109700),(1704,64079746868077093224218708),(1705,84628054144112147782762501),(1706,125358553612376),(1707,968373436358566035),(1708,11437512784544503373843),(1709,1148557009039925461),(1710,15033213024),(1711,9408979020803647135934),(1712,21103847432788343848839105142306635796),(1713,93696437024583479422345241),(1714,9445872510600199241915),(1715,9335025395928627847325),(1716,77380587633871627382005948),(1717,981897982156210240),(1718,14093884496544365264951),(1719,10367642193655572971582),(1720,64878971379785),(1721,1711506404651393084),(1722,15302656096),(1723,564567156693471044646867304605),(1724,9445872506202152755387),(1725,14020088509750529458235),(1726,9371954918370355814558),(1727,77380661420849021799112919),(1728,9408979022453853921468),(1729,604172774547398091968487817364),(1730,77380661434359820882550991),(1731,126458870366281),(1732,980480551227314684194674253890),(1733,9445881522748330090677),(1734,9482446177196128600118),(1735,810740302977540228),(1736,9445872510600199241907),(1737,125359358738505),(1738,1720444882952659003),(1739,9445881516150925017278),(1740,134702322122836),(1741,9003002018100078477460),(1742,7748752016770491319457928652120096),(1743,108312969494662),(1744,11806479192865621934111),(1745,74357461157846294518423702),(1746,9445746396616225054880),(1747,9408852905719624155286),(1748,77380144799411770892746909),(1749,4990022472863264925714901640593543),(1750,115457101795695840645996606),(1751,9335065929424987373764),(1752,14093884494345342009403),(1753,9408663734191356371094),(1754,77380661434358721370620077),(1755,72845418376549429549342860),(1756,8154420226473410658320),(1757,9408947495606859612326),(1758,9076883578784056795311),(1759,125358687567913),(1760,981902380337037398),(1761,9335151509363249086651),(1762,15237582613718174720022),(1763,631423777865834847792350462114),(1764,9445872510600132337852),(1765,15237582629114894598206),(1766,11806208974138261053457),(1767,348491185552484634634873119233963940348066),(1768,73752887684684622807072900),(1769,11806479192865823432736),(1770,9076883578782177681577),(1771,38385793119740276307787798),(1772,1130538762374013126),(1773,77380661402830224773333190),(1774,122408425186410819356295234),(1775,1004420922859913246),(1776,1945624865395163198),(1777,77078245480477032680317118),(1778,8892384591956164354210),(1779,9297978721614351212598),(1780,72845455265533976401526924),(1781,1080983771162443888),(1782,51513223638715148703515830934464299026),(1783,42041825443638678169279933591151755396),(1784,633902378359595187678180262094),(1785,69823657410009289765077124),(1786,8523409190731656716435),(1787,66498484090639526938181777),(1788,9445881522748665798861),(1789,72845455265533977341075596),(1790,77380661420849022000029855),(1791,604181540181999570305777287332),(1792,7895918079571503816727),(1793,6957495422603290617428008413421590),(1794,130307430326404),(1795,11437445232199360462895),(1796,7674638256168252850309),(1797,9408979012007553851551),(1798,1148538315999994054),(1799,7785472088),(1800,8302007727800557535380),(1801,114852565098911132446892085),(1802,131407076188294),(1803,14966907031),(1804,981886983952621719),(1805,11275132968),(1806,633901773896676373163666931885),(1807,515044718053547161499015979150),(1808,12986944728738130567197),(1809,981901280825409620),(1810,131956697530408),(1811,633902378470239620021729198242),(1812,76473782561672966145056988),(1813,131952670220328),(1814,126455112081448),(1815,9335065929974743072916),(1816,1022438075987951764),(1817,15302197288),(1818,16107503656),(1819,117661771554950),(1820,31240913386210107012432263249245265173528812134404),(1821,125907236061293),(1822,9445818459157528420528),(1823,74357129233564152391721113),(1824,92365487022120),(1825,11275214888),(1826,1157564205408518184),(1827,64381498707634834069553192),(1828,9408979023553499766974),(1829,609136020532996765652402487430),(1830,50780529785106249844572200),(1831,42540427911505465998566319173846450333),(1832,98967321747496),(1833,9003096601389706944685),(1834,1148548762367180998),(1835,1099008066954502308),(1836,9076770979996407218326),(1837,8781690634858308878470),(1838,8744747577974843482260),(1839,9003024538847128756372),(1840,9445872506202488479932),(1841,252559716987521837668862312452),(1842,8523849816),(1843,71939720383737310022566057),(1844,92919000793142),(1845,7785349207),(1846,7919542297),(1847,9076798002144061571207),(1848,1148550411634393254),(1849,75566940623003906559590578),(1850,1080994217999245484),(1851,9003002018649834406021),(1852,68725987008567),(1853,84628386437726844896854036),(1854,53331213344821),(1855,887308094182588581),(1856,1040457421293019305),(1857,29319587441475446460792861),(1858,9445881516150320775343),(1859,14563074101),(1860,14563590260),(1861,1396180210076278806),(1862,6510272597),(1863,5132053815798301307210009802981533),(1864,64878971363353),(1865,68727396376661),(1866,549710667369995814319500083332),(1867,981897982155882520),(1868,4503234731599910820776388678795406),(1869,8302025742199402438809),(1870,5704704025),(1871,64877696294965),(1872,53332153114679),(1873,9408979012006815711391),(1874,16108011593),(1875,7785340953),(1876,124825059259460919809728537),(1878,5192923331761572821935160869372066),(1879,8389328951),(1880,12986944728738600509472),(1881,9445872506202622533789),(1882,1135012671898681519),(1884,12618104422856315822102),(1885,64878971461657),(1886,64877696032793),(1887,2535603292888472296341775363342365),(1888,129757741350981),(1889,74356907868128918665355417),(1890,11806208975238779363357),(1893,74357129229057803179778183),(1895,76473450434700800018350225),(1896,72846082459332233862955144),(1898,63778184683575),(1899,9335151512112632447140),(1901,9445881516150522241214),(1902,73752924623208216341545092),(1904,9445881521099398504670),(1905,9335065929424987136153),(1906,1139543212782297220),(1907,76473561187227784720064681),(1908,9445881516149314142367),(1909,9335178530960543547549),(1913,11363757332347545362452),(1915,9445881522747591794845),(1916,93091568047714663261249556),(1919,8255357016),(1920,8255111223),(1922,1139536614974202029),(1926,125358017388679),(1928,130306356584580),(1931,64878971379737),(1935,64878971363401),(1936,106389051208817216156074001),(1939,8781690634858510205062),(1941,131406002446470),(1942,74357461319992924943204486),(1943,106389051208817217095589913),(1948,77380587633871626576560285),(1950,9261364524271848161428),(1954,11806488200064943783967),(1955,106390158035981836829073433),(1956,64877024944153),(1957,520009949623907065356184682592640187359264),(1958,1071983720276615343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728311,get4 s2728311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c1a8802509a1 0xc6c03f80ac89a3 0xb3c2254eab80de 0xadc1f44eb785b2) (w 0x11f43484ec7855a 0x3b363cc827b1d93 0x17ee30085fb1155 0x232300cbe70ffd)) (q (w 0x2eac5864ed385b6 0x23a76cc3f706d6 0x2ad2047c771077e 0x3b7e5448aa30b0a) (w 0x28725c2c5c31709 0x1e6c0e14eed8d5a 0x3bc6023847e9ddf 0x1a2a6a4c79b1a91))) (q (q (w 0x1aec77ac68d00a2 0x11f47654efb8d7a 0x3bf62c68aac9d97 0x1542781c7930fed) (w 0x85c0ed4f078256 0x11d641684749e13 0x26665808eeb1331 0x19da785c03508d9)) (q (w 0x39fc33a4f0f8486 0x1e4c7244f138cee 0x2b742898b989c93 0x2ab42c28589157e) (w 0x15e45564f158f32 0x129c2a5847e9e33 0x1aec14d868c9e37 0x1ab45564f1d8d7a)))) (q (q (q (w 0x3c74792ca1d1e47 0x1e6478c8ace9e3b 0x1d7c5c44f199e3a 0x180c4e985509713) (w 0x1c9c5a78cfc9e3b 0x1e0421c87a1112a 0x3bee77d8f1a9e53 0x19da78dcbc314ad)) (q (w 0xaf415c8ae9049e 0x3522127c6bd0d72 0x93a15cc6bd0d76 0x1e845dd8a3b0eba) (w 0x3c9478c82bd9702 0x144c6d74d498f0e 0x1dd42898e769b5f 0xae452b4f198bc6))) (q (q (w 0x26626a4cf251a92 0x1afc1d983bf0782 0x1dec12749998d72 0x1a6c556424f95d2) (w 0x33366a48ccc9e63 0x1aec35f87951afd 0x2e565ca84348d7f 0x9bc37280071195)) (q (w 0x2e841a887c118c2 0x2f545968c4f0fc6 0x225444b8b25169e 0x1e241fc8333086a) (w 0x1e1e087a50ee2 0x2eca3c4ce6f1531 0x81421c48cb878a 0x35fe02884809a93))))) (q (q (q (q (w 0x1f022c1c5c30b05 0x28343f34f338f4a 0x4ac1fc89d31686 0x314279ac6030aee) (w 0xae43468a5704ca 0x30ea79bc6bd0d76 0x274c78e8b430d0a 0xfe479a85770c06)) (q (w 0x2e4c21d46858256 0x28365a18a0c9727 0x91e123876f069d 0x3c1a79dc04b0901) (w 0x93c50e4f078c06 0x3cfe19a834e849f 0x25cc2c6875f1c1d 0x1d7c15c8f1a9e83))) (q (q (w 0x3d045798eed0b1a 0x164432a4eed92e6 0x23c27a0c5e50c3e 0x3bb45564f43904e) (w 0x1e042c582bc9ddb 0x20044068b0515ba 0x3c9438d8b0115fa 0x1ae435d8afd1dda)) (q (w 0x208a580c973199a 0x20b2134c86f04d2 0x1f0208fc11f0252 0x28723d4c7a90776) (w 0x2bca416cb010d52 0x20b458086990572 0x3bb63c08e909603 0x2c0452b87870579)))) (q (q (q (w 0x20b64b98efd105a 0x374a4b9c04f08fd 0x21ac4334a57840a 0x1f9c3718b0184e2) (w 0x20442f58c029dfb 0x32a60848ca89e9f 0x2ab435686a3049d 0x3d462bc8b80849f)) (q (w 0x1e041278a3b155a 0x1a9c6738afc9ea7 0x333435c86bb155a 0x7bc7a24ce795ba) (w 0x2afc4de89491332 0x1c742c28f150a0e 0x1a9c44a8afd057a 0x1e6479b8aad164a))) (q (q (w 0x1aec3c08f53159e 0x2b744168ccd0d72 0x3c8c50e8f3115e6 0x339c537824f1476) (w 0x1e4c77d8e54849f 0x2bcc35e824f160a 0x3192416c6bb1e62 0x20b456786bf100e)) (q (w 0x93e56e824f160a 0x18140998b43125d 0x313c146834e8d7f 0x22744458837086a) (w 0x37b40048846851b 0x23c39c8c5e8013 0x2bca39cc8371706 0x16043b182b91c1e)))))) (q (q (q (q (q (w 0x1d8c78d8f25049e 0x287215cc24f0b02 0x15d43c28f23057a 0x19da127c24f159e) (w 0x1a8c57487790532 0x93c7668e5b155a 0x3cc45798f23143a 0x1ae435e82b9157e)) (q (w 0x382a127c6bb094e 0x200c63d42998c4a 0x12417a82868573 0x83c6d9842703b6) (w 0x20341f28f38857b 0x267c6d9897a894f 0x189415e46b9930a 0x1aee31289ea857b))) (q (q (w 0x1af621388070ff5 0x290c4d5829914e9 0x1e8c3f0482d94d2 0x8844db48478fb6) (w 0x20d41bf420d841a 0x1f5c2258747178e 0x20d612787731022 0x25444bb88031ded)) (q (w 0x24be4ad896b12f2 0x29244d882991565 0x26663d780a89293 0x36424dec2830d21) (w 0x395241ac8350ee6 0xdfa4f5c6ed0cc2 0x27445f34a1d8f2e 0x22aa51dc24f082a)))) (q (q (q (w 0x2872537c5cb0b7e 0x17ac4c64a3b9476 0xeec79f4aad954a 0xfc41fd886e957f) (w 0x2b761ef844a959f 0x2ba63b987d10cf9 0x29cc535899914e1 0x2bce02482869333)) (q (w 0x2bf60ed84e90ffd 0x2412582c02f1b1d 0x19846dd4b43866a 0x10543fc4bc78f26) (w 0x203451e4c5f8f2e 0x1d3c33a4c659466 0x1e4c37d89e6999b 0xcee097833a99cf))) (q (q (w 0x28dc5ab877314bd 0x93c2074d8f946a 0xafe12782be881f 0x1032604c24f1811) (w 0x93c622440d849e 0xf5e12783d6988b 0x30f2642c24f1909 0x93c1e74c3d849e)) (q (w 0x1b7612786dc879f 0x2f9a5bac24f16e9 0x93c68d4be7849e 0x30fe1278c3e9a37) (w 0x42698c24f1a61 0x93c18d4011849e 0x5e12780168637 0x29e200dc24f0035))))) (q (q (q (q (w 0x93c6e74a79849e 0x268612789a09b23 0x46a6ddc24f1b8d 0x93c6f2411b849e) (w 0x34561278d149b8f 0x389a6e7c24f1d59 0x93c7274de5849e 0x382e1278e8e9bdb)) (q (w 0x2eb2450c24f1141 0x93c0714bad849e 0x1806127860081c7 0x3aaa707c24f1ccd) (w 0x93c63f4e27849e 0x93e12788d298ff 0x280c4fd8bc713e1 0x245a469c23d13da))) (q (q (w 0x6c4844e4f8022 0x6c4734e678022 0x6c00b890a9d1f 0x85c4bd4eab8022) (w 0x393a106c20d1326 0x19da727c01b002e 0x19e2756c2510d9a 0x22d277bc2510d9a)) (q (w 0x34c277dc0110036 0x10a47424f159bfa 0xafa78dcc3f1d0b 0x3a640ed4f238852) (w 0xe204fc13f013e 0xf043e24e9980fa 0x1cd639a834e8f8b 0x3a3e00880171d1d)))) (q (q (q (w 0xd3c26882c30869 0xed41de88729e4b 0x1cd639a87c29e63 0x1be46e785e71d2d) (w 0x1e4c4f38c7b0df6 0x3cde40187af12ae 0x256a495c2011255 0x240e481895101d2)) (q (w 0x352a79cc0e512d9 0x26026a5c7930852 0x3c6c5b34bcf979e 0x10a467d4f1b9002) (w 0x9544604cfb857e 0x7bc4944f3f8ef6 0x3c407d89109ea7 0xc6419182be9eab))) (q (q (w 0x2040bd82be9eaf 0x3d661eb81bf0376 0x1076211841d057d 0x31ec64c84e50c69) (w 0x281c1c28a049eb7 0x6c00b801c9ebb 0xb443ec4f5f8022 0x2eb60bc8bac9ec3)) (q (w 0x3d8e3bb8c3f0fad 0x254407a8107121d 0xef4124834e9ecb 0x1bb4191871a9ecf) (w 0x3bee00b8efa9ed3 0xafa733c0171ccd 0x33bc15f4f6b8816 0xb9c1384cef87ae))))))) (q (q (q (q (q (q (w 0x3db61d882be85cf 0x3daa5d6c1391759 0x2d5c38d4f6b8822 0x1b8c3f14f6f947a) (w 0x2eb600c8bac9ee3 0x1e6c7408cd90385 0x3dce164834e8387 0x3dd640684fb0cb1)) (q (w 0x3dde20e887d057d 0x2a436487731999 0x3cb67968690999b 0x373a7bcccd90d19) (w 0x9446264425884a 0x3df6378868c9ef7 0x33a615f8c7319d1 0x1972790c2071e41))) (q (q (w 0x188c7ba4f7f8a0e 0x3e0e37b871e9f03 0x3e1661f87d10632 0x76a7c3c80d0151) (w 0x12fc2364f8985de 0x3e3678886769f17 0x3c427c7c201127d 0x3c4633d8677006a)) (q (w 0x6a461c1ed1185 0x230a7c8c5d90bd2 0xba43f148c38c0a 0x3e5612b846c9f27) (w 0x279e37c879313cd 0x3df22fac5a50be9 0x1ecc7cbc2bf18fe 0x179c7274f998e9e)))) (q (q (q (w 0x1b7c0894f9b8bae 0x38ee22f8e3a9f3b 0xa827cfc6f908fd 0x3c92690c2511a42) (w 0x1b1a7d0c89d106e 0x108443e4f439e86 0x3e8e211837e90fb 0x5827d2c5010cb9)) (q (w 0x5f40dc4fa783d6 0x3e762388f9c9f53 0x3b5a0e7c333039d 0x3eae3b98f870e9e) (w 0x1d5c1a18f7d057d 0x3eb63cd841d06fe 0x1ec427d850101c5 0x3e1c7d58a47199a))) (q (q (w 0x37541eb8d909f5f 0x37560928fa69b23 0x3cdc67385d71b9d 0x3cde4ab87af18f6) (w 0x3e9e11d8ed713f5 0x103a7d8c04b08fd 0x3ece3fc82398472 0x1ebc3fb84e518f5)) (q (w 0x22f610188bc9f6b 0x103a030c20300c1 0x1b445f342038da2 0x80c5cf4fb7854a) (w 0xf744314fb9854a 0x19dc01b8e7f08da 0x19843b986c90cea 0xa94101871a9cff))))) (q (q (q (q (w 0x1c6a101cd150dda 0x346c2254fbb8dbe 0x28543528ad69f7b 0x3b5e3b98ed69f7f) (w 0x9044e286a513da 0x1aa44cd4fc18476 0x1bec7244fc39302 0x31ec2d28f5a9c93)) (q (w 0x1dcc3c9823916be 0x3d6e37d868c98f7 0x28d47e2c6a51409 0x256435489749f8f) (w 0x3b9e3bd8ee69f93 0x3f2e50c86a915e9 0x3f364b28393141d 0x39227bccf790d21))) (q (q (w 0x392668d83dd081e 0x1aa41458fc113f5 0x4400b88d89f83 0x21ec1a64fcf8036) (w 0x2bac34c8ae49fa3 0x1c6c3788d1a9fa7 0x3f5e41e8dc69fab 0x3d6a7b4c6d11ed1)) (q (w 0x3d6e3c982bf18fe 0x298a7ecc6a314c5 0x3f765368fdb8d36 0x29c47efc6a714c5) (w 0x1bb437786069fc3 0x3f9636882be9fc7 0x1d3c3d98dbd0fb2 0x54423f4fe78fae)))) (q (q (q (w 0x9fc7c081131f5a 0x16da7f4c3d7041e 0x3fae3a1873f0306 0x3df47f6c2ed0e35) (w 0x3fc636786069fdf 0x3fb27f9c6f70e31 0x2e9c6484fed85ee 0xfe461484371923)) (q (w 0x3c4c16886769feb 0x3fe60fb89929fef 0xb2e78982cb0ced 0x3fee3d885df0fb5) (w 0x3c8a7fec2651f39 0x2d3c5d04f238842 0x1ecc6de82be9fff 0x1bc47f450018e9e))) (q (q (w 0x5ca7f4c3d707ce 0xb6c0db50038282 0x40164148f3085b7 0x1f4a803c8970869) (w 0x3bea804c6d50be6 0x12f4540500b8c56 0x403e1d183e8a01b 0x3e8a806d00d0fa5)) (q (w 0x3d846264fa384fe 0xccc0474c4d8dae 0x404637d8f4c9ec3 0x322a122c245069d) (w 0x32446344c8b81f6 0x3e8e3cd8fa29923 0x32e06585b30a3d 0x404e1a18c570762)))))) (q (q (q (q (q (w 0xccc1fc8b9506a1 0x405e23d8690a02b 0x32e2263c4c71da5 0x164478c4cb98b26) (w 0x36164018d849da7 0x1a4a5e2c8071789 0x203445d46938ef6 0x316e3af8c5a9177)) (q (w 0x1aea253c777094d 0x1e4419d46bb842a 0x3c661078f408677 0x3e9a0e7c78d039d) (w 0x1d9424a4f418482 0x36f63cd8dbc892b 0x3cba7d3c7732011 0x1dbc4f14f2f8aee))) (q (q (w 0x58e2be816293c7 0x363a300c7970c01 0x114423a4d8f8f7a 0x3c1e2bb8f0688eb) (w 0x3d9a361c76b0d85 0x32146744f678ede 0x384e3b58e1299d3 0x80a3e2c76b0f89)) (q (w 0x1da441842039012 0x28062e68a009063 0x9b2713c00f1c4d 0x4c04f426d8f1a) (w 0x1a163c78684813f 0x230a79bc7931e6d 0xd9470148c38aee 0x1ade35b8c7c9c07)))) (q (q (q (w 0x262263ec57b1c71 0x1dcc7a046938d26 0x2e263c28b889313 0x27a713c2231c4d) (w 0x3c45d6409f894a 0x38e63c68f34975b 0x230a79ac8031e6d 0x1f7c70148c3824a)) (q (w 0x1db6230876c9c07 0x1a2a79bc4211341 0x1ecc7f24f4189ae 0xf5c7f2c7d70fb2) (w 0x406637b8720a013 0x59a80dc2551dad 0x24fa80ec20100c6 0x1d4c1bf501f89fa))) (q (q (w 0x1d3c3ed50218e8e 0x10746858f76a047 0x1c643788c3e9a17 0x974236850110c6) (w 0x1ddc3308e570cea 0x3c6a812c6c9101a 0x35a45cf50278c4a 0x40a60fb81609ad3)) (q (w 0x10da41cc8391095 0x8144a84c919922 0xbcc5e3502b83fe 0x1bc0b9502d854a) (w 0x40c61078658a05f 0x40ce4c680e91459 0x2252216cf890859 0x1b3c6f64f899d52))))) (q (q (q (q (w 0x40d64c58a0e9bdb 0x269481bc6a51371 0x40ee34e8ad8a073 0x33944ac503d942a) (w 0x33ae675895899cb 0x40fe34c869d143d 0x2be2719c98b1c65 0x38d2820ca230d3a)) (q (w 0x3f044e250439a56 0x1a8c3568a169f83 0x411e25c846ca08b 0x3df2824c78517dd) (w 0x1ab4552504b8e8e 0x3c4a827ca15209b 0x41463308e5705a2 0x20041528f6917cd))) (q (q (w 0x3da4120863c9ed3 0x28d434b8a368c7b 0xdfc1f687e69ed3 0x1a4408987570dbe) (w 0x31242a984710232 0x180c3cd8b23169e 0x41565c08d42a0a7 0x20045e382971525)) (q (w 0xa5e36487731cae 0x398a802c0eb2009 0x1a6c516505785d2 0x259282dca3720b3) (w 0x417e4b6905d8d46 0x1ddc61f8d65057d 0x27b434b89f09acb 0x1a8c34b8aa8a0c3)))) (q (q (q (w 0x2a9c34d8ae4a0c7 0x1bb46835065a0c6 0x341e11e82411406 0x419e4f686a313b9) (w 0x5c00d801108b9 0x34d669a8fd2a0d3 0x3f4e3a787410fad 0x41ae3ab83431eb5)) (q (w 0x27b64fd86a113d9 0x28b2836c2fb0385 0x41c651e906f8d4e 0xa9e15383b509a1) (w 0x3a9455786991551 0x123c6528c48a0e7 0x192a652c6030912 0x2c8c4718c49090a))) (q (q (w 0x32940b3884b10a6 0x414461050758c06 0x13f432a50778d92 0x176c2f68efaa0f3) (w 0x3dc28b8bcca0f7 0x300e2f88c02a0fb 0x1c8283fce4916bd 0x2e0451250818de2)) (q (w 0x1ebc53e8b48a107 0x1d945164a7d8eea 0x2c8c75c50858f42 0x181409281611096) (w 0x2162843c5750f0a 0x13bc2438c7d0a1a 0x2812844c78500be 0x17c4470508b9702)))))))) (q (q (q (q (q (q (q (w 0x64007801512fe 0x39443569084a11b 0x26c0ed4e518f42 0x179c711508f8c46) (w 0x15f472850918bae 0x15e44b250938f0a 0x1d943c287a1212b 0x424e849909792b6)) (q (w 0xafa204c2ab0811 0x373c152509985de 0x27d47d18cd8a137 0x1f5c7e987530d1a) (w 0x28ba84ec2790f36 0x1e145fe909f9702 0x17b47af50a18afa 0x343482950a38bb6))) (q (q (w 0x289a852c8db1a1b 0x1e1485250a79702 0x42a65dd8a34a14b 0x13b460790010152) (w 0x42947a38b710b72 0x28cc52082050c06 0x15f43c28b811392 0x18f631e82790f36)) (q (w 0x42ae2be8785214d 0x42aa856c57d1505 0x2cf460a463d8c7a 0x27d408c847102c2) (w 0x3d1c2dc8fd3213a 0x15f45208603214a 0x81484389a704f2 0x18cc3158e4e967b)))) (q (q (q (w 0x2e7c4fe87d7098a 0x421c4d38b3d0f5e 0x414c64d4b3d840a 0x1e143d087290e1e) (w 0x15f4852860316e2 0x1b54854470f840a 0x18ac72785ed1692 0x1c3c52089fd0c66)) (q (w 0x421c4d38b3d0766 0x42b45198a3d040a 0x9e4850857d0f0a 0x15f43c290a70c7a) (w 0x421439490748c7b 0x8142be87850f42 0x20048568a331482 0x198412b8c8c967b))) (q (q (w 0x2eec48b8a351937 0x4152829c1510296 0x1d5c1a18f5b1ef6 0x421c4d390531b66) (w 0x28bc4e48a33040a 0x2ff459e8819215a 0x18f413c857d0f0a 0x15f43c290a72126)) (q (w 0x1dcc5dd8ab88c7b 0x2ff431e8b3d8eea 0x263a31ec57d0f0a 0x27d2829c5e30bd6) (w 0x3bba4fac45d08b2 0x141c49a506da0da 0x3eb45168c0f203a 0x303e40689c904f2))))) (q (q (q (q (w 0x4648148fe91305 0x1e6c4068fe7181e 0x303e83885e31392 0x155408c8fad20e1) (w 0x11c4607884b1646 0x35043308e811ef6 0x1e142a587a10e52 0x28bc4e482790afa)) (q (w 0x32822aacbfd215a 0x2c8c74087a108e2 0x37545dd884b146a 0x42b42aa89a7024a) (w 0x42022aac57d0f0a 0x2034804832d0a0e 0x1e142aa90a6981f 0x2cf431e90930afa))) (q (q (w 0x15562be878517fa 0x155231ec4b908dd 0x15f48419093070e 0x1a9c4ba45558f0a) (w 0x425a650c965167b 0xffc64845558aaa 0x3fa62be8bc89bab 0x1e445d1cb251745)) (q (w 0x24d2843c57d0256 0x40a480e8983181e 0x40a451990531392 0x28f4843884b1cf6) (w 0x2ec451383f90d4e 0x15f40958bfd1fd2 0x350414b8a3c981f 0x3fa452087a10d4e)))) (q (q (q (w 0x303e2be8791181e 0x303c73dcfe91459 0x346c6e44c0f8aaa 0x3dbc37786f101c6) (w 0x3b5c231880f0656 0x35046c78a3d0cc2 0x1ef43d08bbb0d4e 0x2ec4071c9c90d02)) (q (w 0x1e445fe8fe9145e 0x303e60785550afa 0x3c1c4e18ffd138d 0x303c73d85549387) (w 0x15543c8857d1ca2 0x306607b8c18981f 0x4ac5918b4f1385 0x249c3f249c38c06))) (q (q (w 0xc3480a47e59116 0x365477e430d877a 0x73c62881350a9a 0x42545e4454d87f2) (w 0x1556607895b0aaa 0x1a34270801708fd 0x151c63f84630d22 0x1d1c3a887b30f62)) (q (w 0x38da607c6610eea 0x1bc47d6872102a2 0x364480483e70632 0x9e43cd87751fce) (w 0x1e2c7a443e78be2 0x36563c587a09b23 0x36526e4c5e3181d 0x87c7674d958eca)))))) (q (q (q (q (q (w 0x5c00d84569c6f 0x39ee23484630956 0x46c00d845b0a8d 0x3bf625580170022) (w 0x34363c582791a19 0x271c54d84d311f9 0x155a47ec78b0aa2 0x1f6a239c05908e6)) (q (w 0x3df434683d70e22 0x41c22abc7510eaa 0x3ebc8544a9b9b22 0x1e2c54d8e510bc6) (w 0x2ff46c88a2f0afa 0x2a6c1f3839a9e0f 0x28bc2a58f0707cf 0x269c5128bfd1392))) (q (q (w 0x3c1e6c88a27124a 0x429438781a11e8d 0x28f4728857d04f2 0x35020d0c57d0f16) (w 0x33d427685b9148e 0x343446d8b711e8e 0x394410286030afa 0x1e2c2aa89830342)) (q (w 0x3c1c519857d144a 0x152c1f38d91144e 0x28945fe89c9145e 0x36445138925134e) (w 0x35409484728343 0x12c4447908509de 0x1ef446d8b711e8e 0x814301857d0f16)))) (q (q (q (w 0x343472843e781b6 0x28e43c5855507ce 0x31942be8a251452 0x289c0d08a9b0e0a) (w 0x166c5e643e79b22 0x33c2a582790aae 0x17c4406879b0aaa 0x134c28684f888e7)) (q (w 0x305445e8553138e 0x155e301857d0f16 0xf9c4c184731ca1 0x28bc3c581a11536) (w 0x28945fe8bb11392 0x28b20d0cd910afa 0x2ec4517878b01c6 0x2c72071c57d17fa))) (q (q (w 0x23f44e3855305d6 0xe1c72843e78f16 0x3644512857d0342 0x15dc4e741a18f16) (w 0x37247c344738256 0x249c2398a330bc6 0x3dec444888b1192 0x1e846a08e8b0cc2)) (q (w 0x28bc095878b0a96 0x39441fc857d17fa 0x3644513857d20e2 0x6843c58555019e) (w 0x15f40718e508343 0x38e3c581a11b22 0xf9a0d0c78b1821 0x5921f3cb23169e))))) (q (q (q (q (w 0x3bf21f3c3e71096 0x10a417f44738c2e 0x1bec13a83170132 0xdba18bc20b1eb2) (w 0x42b4838436f8256 0x22f62f68e4e8e1f 0x37f46e7862b0c66 0x272440082a51dc2)) (q (w 0x290438787930f5e 0x2ff45178bb101c6 0x1b3c23948fda15a 0x28f47708d851f0e) (w 0x356c2f1880320de 0x2ec45178555019e 0x29043c987af17fa 0x10da239d0ad01c6))) (q (q (w 0x37941d98a251f12 0x41fc53e87d7144e 0x2ff45d889c9145e 0x18140f6857d0f5e) (w 0x23f44d384731466 0xa941f686ed1002 0x38c8568a410e1e 0xfc3518474938f)) (q (w 0x27ac0e3856d146a 0x132c26f885d1646 0x238c46d850f01b6 0x3cbc46189830c6a) (w 0x271c2dc85f10bb6 0x20041528ee107da 0x28cc0f686050e1e 0x23f44d3812508e6)))) (q (q (q (w 0x1554340854b0f0a 0x29043d78bfd145e 0x22f201fc0e3215a 0xe941f440e38bb6) (w 0xc401680ae824b 0x398a239c46f038f 0x314409a8311060e 0x222c44e81cf13ee)) (q (w 0x207442180ec8623 0x36544ad40ed81be 0x3d6223ac03f12f2 0x223c6c444cb8416) (w 0x11d22b6c4b10c96 0x312223ac03f212a 0x2c743f382651f3a 0x2c945918b4f184a))) (q (q (w 0xc5a302c3f90c06 0x2e044ad43178be2 0x39ea387c03f0f0a 0x38bc54286210c2e) (w 0x255c4018f3512c6 0x15d44b5481d8eea 0x11d43878571103a 0x1554067803f12ce)) (q (w 0x400c59d447597fa 0x24422aac031005a 0x3ca2387c0f30206 0x207630783ff03ca) (w 0x2a92421ca8320e1 0x254057485d8d4e 0x4cc7018eb8815f 0x9418848bd8c1e))))))) (q (q (q (q (q (q (w 0xccc3b28495069e 0x222c0e7812f106e 0x116c22b8d04825f 0x5c008801b0956) (w 0x19746d288f50a02 0xc4640685970bc6 0x2812461c8751635 0x2074512830f0716)) (q (w 0x269c1128935117a 0xc4410e89830426 0x28cc1888bed08ea 0x1e144218a831482) (w 0x11bc682481d88ea 0x23f61a2837e9087 0x2074562878b213d 0x1dcc72b493597fa))) (q (q (w 0x91e5ca824692c7 0x3ee24e3c0e713c5 0x21ec24a49cf9c92 0x2624830487b82c2) (w 0x2d7c5db87fa93c7 0x1dd477d907b0c56 0x28a620d8ee91bf2 0x2d7c49d85db16d5)) (q (w 0x2a166fc87af0eea 0x176c3e88bfb0c69 0x137c23f46358ff6 0x2c6e7ec8a6a9537) (w 0x2aca59dc6c920a1 0x2ede57c8b958d36 0x1bd431a8c6320c9 0x103c68d863b0a96)))) (q (q (q (w 0xc861ee83d10642 0xc845e6cea5155d 0x24ec832432193c6 0x27543d78321179a) (w 0x1f7c68389ce8643 0x392463d8c92979b 0x152c1908bcd13f6 0x3da2190c63b0eea)) (q (w 0xafc37a863518c6 0xf444e4840f1b8e 0x1dd45e683d907ba 0x24ec5e68f688c6b) (w 0x1dd431d86350f5e 0x1a7c5534bfb8a96 0x2fec1c68697142e 0x18ec31a87af1276))) (q (q (w 0x1a9450c469f8a96 0x1a7c51b8ae5071a 0x18d43d7893b179a 0x18d63ba854b0c76) (w 0x1c6c78286f1057d 0x1b243308fd7107a 0xe3451186a515de 0xf645018b9515f2)) (q (w 0x2d5438c469f9482 0x176c6b586c90dea 0xbbc38d4b959bf2 0x29ac4cc86c9172a) (w 0x30fc37a87bd0d2e 0x266653889d1144e 0x2664536902d1635 0x289c53889d1187e))))) (q (q (q (q (w 0x24ec34b8a6a9333 0xa6c3904b958f5e 0x13643528a090226 0x2e545368ee109be) (w 0x176c5358d6b0de6 0x1ebc4cc8b671276 0x26665138a711bf2 0x393c15f862b1d09)) (q (w 0xf641ee83d11392 0x28a25b3c41b1dd2 0x393c255838d0d4a 0x2d9c5af8a850bb6) (w 0x106c3ba8df91dd2 0x2bd41c6903e950b 0x17b46f58fb50f26 0x2a1451e8b690bb6))) (q (q (w 0x37fc33e4a858836 0x2c9459186be96bf 0x2d9e179842a8d7f 0x93e1ee840f049d) (w 0x90425585150eb5 0xb3438f4b95847e 0x10aa5e6c4d90da2 0x151a215c2ad0562)) (q (w 0x4400b845b021e 0x1b5473d84ab0036 0x10a46e74bfb8eea 0x1d3c49d4c118f5e) (w 0x30967e88166982b 0x2a466687b11cf5 0x2a0426085409893 0x2a063d787751692)))) (q (q (q (w 0xc42632c01b021d 0x15e45524c7b844e 0x3bf40088c64999b 0x19746d288f50a02) (w 0x178c3ba83df088e 0x371c7c14c6598f6 0x30e2686c3d11a36 0x1bcc3cb8de5179a)) (q (w 0x362630b8ee0979b 0x3f926c8c6331d09 0x2dbc15f4dc99a36 0x1d3c3d98f7b1eae) (w 0x106469e4b6f8d92 0x37ae06e84949bcb 0x39826fec57d2129 0x178c3ba8ba91fe2))) (q (q (w 0x15243678efc9bff 0x426a2a4c8f50eea 0x3b1c59990650f5e 0xc4447a821d1bfe) (w 0x417c2f187750b2e 0x3407c8bf09bff 0x2fc628a8a91031a 0x2fc45b586a31f9d)) (q (w 0x1a4c3ba8df9204e 0x178c5de8d65056e 0x3c342a34bf19666 0x403c27581b10906) (w 0x1fec7ba8dcf05f2 0x29f4310874b0f26 0x1ebc5d48d850de6 0x13ec24d85e30eea)))))) (q (q (q (q (q (w 0x3dd217cc54b1666 0x18841f480b1041e 0x280c3d78ba90de6 0xbe415782b50576) (w 0x406217cc5e30eea 0x2ef427d8d650632 0x74424184ea87d3 0x1fec3c980b11eea)) (q (w 0x1ebc6c286f30c42 0x5415a82bb1406 0x178c2a582f907d2 0x39dc42140b189f6) (w 0x31220e8c5e30eea 0x116c68242f996de 0x3a6c1cc812487d3 0x178c5d485151522))) (q (q (w 0x3692092c5970eea 0x37921ccc597044e 0x3a6c80744838dfe 0x87426d8b55166a) (w 0x18842cb8da50ca6 0xa0423d86948dff 0x41fc69a42818dfa 0x210e2f1877513da)) (q (w 0x41fa4f6c6a712c9 0x1b548398793172a 0x1dd43d78d5b1086 0x1a644fd48438bc6) (w 0x120c4f38d1b13e2 0x178c3ba8ba90c42 0x2a040b8865c8907 0x1dd43d7900d0b2e)))) (q (q (q (w 0x2f408741718bc6 0x2a4626d868a9503 0x1f5c367875103a1 0x178c3ba8c651cc2) (w 0x3196223865c972b 0x218a69ac7d7201a 0x74429f865f18ca 0x1dd45ca8d350ea2)) (q (w 0x2a746824b958bc6 0x178c3ba8e7b17f6 0x2fee255845a953b 0x32a43a88fa7002e) (w 0x39ec54e8d0520fa 0x18844f34a9d8bc6 0x31965de8d6493cf 0x18d269ad0251cfd))) (q (q (w 0x15d46664635950a 0x33363158f1a950b 0x387a6f2c7851775 0x25ba701c2ad063e) (w 0x3792724c99703f2 0x171c3264e51950a 0x10e2278c4f11cff 0x36c08f4e858606)) (q (w 0x39448228aa69d73 0x288c51483209ca3 0xc8650489c50e0a 0x266231ac7050c69) (w 0x26661a586350e0a 0x182514c09b1c3d 0x28340d040619d72 0x68620281331682))))) (q (q (q (q (w 0x27f64cf89fd1309 0x1ebc7748d911e6d 0x3bec83d8ccc941b 0x28144d28df9141a) (w 0x29fa506c9c51446 0xf0c6e64a7f83e6 0x3d2a666c4f91766 0xa4461d4d918f0a)) (q (w 0x3ca467a872b0e4e 0x3a126e6c60307f2 0xf648454e8587fa 0x3eea75cc78506aa) (w 0x1c9c1ec8b6d1fae 0x1b245c087a1140a 0x2a0c5024ee9938a 0x3ba40fc8959071e))) (q (q (w 0xc843018eb90b72 0x1e145048c031302 0xc862ba8e510d92 0x387e05982d71c3d) (w 0x1d3c1ee83d91e25 0x3ae636480a906aa 0x1b241ec9051146d 0x3f3c377871a9dd3)) (q (w 0x2f047748fd713aa 0x3f0475c85db0bda 0xc8434e86ad1a22 0xc8672886c90eea) (w 0x151a68ecb3b1a39 0xd863ba8d0306c2 0x39ec37b8fef13a9 0x27145028c6506c2)))) (q (q (q (w 0x1d443a787470d92 0x2f041aa80a90f62 0xd543ba8d1c9a07 0x3fba681cd031782) (w 0x3f044ea8c650dde 0x1ec468183611cf6 0xd543a3874f0ea2 0x236a1b0c6c90152)) (q (w 0x2f3453f8a070d7e 0x27145118a0d20f6 0x117433a46bf8b72 0x39ec00b80110036) (w 0x30fa506c6c90eea 0x29fe37b86f31406 0x135c5aa81132081 0x1c6461f82ef05da))) (q (q (w 0x283453f8fc10e36 0x176c36487751a3a 0xd845e086bf0bda 0x1ab455946bf8aea) (w 0x2e7c53fca23141b 0x1afe36487750d7e 0x33d43938fbb0fc1 0x2e4c46d8301169e)) (q (w 0x180c2ba87851d62 0x13fc18f8e1e9727 0x25ec6dc8c3f0142 0x81c4c1908d2146) (w 0x2e4c0ef81f303fe 0x16e45fe87bd0766 0x27525c9c5ed0be2 0x1ca463784710d16))))))))) (q (q (q (q (q (q (q (q (w 0x1e145b686df19ea 0xafa5b6c6030aea 0x13fc04d825b1c06 0x428c4bd8db916be) (w 0x7fc1038983211a 0x1e8c5b681df03e6 0x20f43a3874f0ea6 0x2f0435f8b931276)) (q (w 0xd842dc85f10bda 0x1dd45fe87bd0642 0xafa190ce510d92 0xc848274361863e) (w 0x1afe75b86d88643 0x114622884530a9d 0x39ec00d845d15d1 0x17b42ed80170022))) (q (q (w 0x2d7e04d81d895d3 0x410a5c9c2cd0661 0x1aa472143218642 0x1a3e3ba868e979b) (w 0x31f2637c79b0d15 0x15d43c290891aa6 0x5c27f80b498fb 0x5f445a808300d2)) (q (w 0x6ec64581bf1832 0x2eec50b40b581fe 0x13e250bc5750f0a 0x31f424c855700c2) (w 0x223c258864b1b22 0x186301857503f2 0x6760cf819d0699 0x67e2f889db1dd5)))) (q (q (q (w 0x285a02ec05d1aa5 0x213c03044999316 0x225444c8b23169e 0x3ca41f983fd199a) (w 0x223c5b884f9061e 0x18610286030aea 0x154c375811f1201 0x33d439387290fc2)) (q (w 0x2c8c5a78e8500ba 0x238c46d889d10a6 0x180c2ba878500c2 0x216202ec69d040a) (w 0x1334030c923118a 0x15d43c28b711b3a 0x134c3f0411f8c06 0x236c5918b4f0a9e))) (q (q (w 0x33d43938729023e 0x47e30185750f0a 0x1adc1e183090875 0x2d3c67a869d0e4e) (w 0x12c447188db113a 0x180c2ba878503fe 0x391450443c38926 0x1c721f9c63b0642)) (q (w 0x2cec16588470dbe 0x1baa165c6c90cc2 0x1ccc58e87e105d6 0x410c4078a6285d7) (w 0x18ec19083f30d5a 0x2e845e982ca87e7 0x3baa165ca231432 0xff61f28d670ea2))))) (q (q (q (q (w 0x269429188bd17a1 0xd6482844d38f0a 0xafa2abc6c91cae 0x13fc3778e03051e) (w 0x1ecc3d88e7b0136 0x395c10885570fb6 0x1b24330867508c6 0x18145e8428f8eea)) (q (w 0x236c5c08cf50e56 0x24ca2abc5750f0a 0x192c2dc84f7051e 0x275426985571d62) (w 0x288c24c8fc10aea 0x7fc31d83211002 0xa3e50783f31302 0x373451683851491))) (q (q (w 0x1ab42ba8ab31782 0xc8440084d387e6 0x263235bc28f0c76 0xa3c35686b703fe) (w 0x2e047ae428f87e6 0xb2a35bc785117a 0x14343d5854f186e 0x12c4276888d090a)) (q (w 0x1ef408f8eb10c96 0x37c2ba878517fa 0xb2e5118a1b02ba 0xc7c78983e50169) (w 0x24cc26582ad0132 0x26942ab82cb040e 0x288c50786b7179e 0x20047e083f30aea)))) (q (q (q (w 0x1a040cb863b0642 0x17c407f89d50cc2 0x12643ba86c9051e 0xc8440084d3016b) (w 0x3fec7e742cb8c76 0x3c4c38e83e509fe 0x132c156831f0de2 0x7cc10389b1127e)) (q (w 0x118c05a86ad0596 0x3fc4ea86610cea 0x1dd4364828f0be2 0x410c7e083f30932) (w 0x16f42e380d4816b 0x4ac503879b16da 0x36c33083e70252 0x1a6c83a8ca513aa))) (q (q (w 0x47c50d8a0b0aea 0x1c9c3948a0f040a 0x25644c08a2319ea 0x1c1405a83f30f7a) (w 0x126431d83211002 0xf0c08f805c8253 0x25944c68aab1566 0x4a481586ad14ee)) (q (w 0x200438280b507e6 0x11d202ec63b0642 0x152c4ea859b07fa 0x126431d86c900ba) (w 0x32aa02ed043016a 0x180c8218801141a 0x18ec190854b00ba 0x203c31a869e80bb)))))) (q (q (q (q (q (w 0x47e40781a2816b 0x2922094c3911479 0xfbc43541a38706 0x192c2438550851f) (w 0x352165c4f10bf6 0x12c42a884cd0b7a 0x39fa06ac64b0c8e 0x19c06a85fb09e6)) (q (w 0x208c410883b0596 0x3ba033c02101a2 0x8401d80670a1e 0x5940b085530aa2) (w 0x1a6c524402188a2 0x19e1c9805c8077 0x1a6c531869b12ca 0x35623a896e81a3))) (q (q (w 0x352077c6a713b9 0x352033c0d100ce 0x1a9c55940d58726 0x1a8c53542cb9612) (w 0x1e1403390a68643 0x2f0482c40678aea 0x294c7f48a368787 0x19c0ae803f0786)) (q (w 0x1e145c08a3680cf 0xa5c82a43e78aea 0x1742ba878507ce 0x29643538a4887e7) (w 0x12f425c867487fb 0xfcc5e0907088a3 0x121442c43f38786 0x236c491864b118a)))) (q (q (q (w 0x1c9c39486051742 0x180c67a90850e56 0x2f045128a41146e 0xfcc03385750f0a) (w 0x3c0434240678786 0x1216400899887e7 0x2592243c28b16b5 0x1a6c02e84998722)) (q (w 0x13361c68a6a8997 0x174269c38d14c5 0x30e2286c69b09e7 0x1d247c286f309b2) (w 0x2624631893b15d2 0x1ebc38282552036 0x174832850f9002 0xfcc559454f8d02))) (q (q (w 0x132c286869b0aea 0x1a6c52480670a9e 0x19c243805c87e7 0x15461c68a6c8a9f) (w 0x594325848f09e5 0x180c4e1884b11b6 0x29d2279c12b0aea 0x1742a884f3016a)) (q (w 0xe3452140b58696 0x174242854f016a 0x2b9205ac3f300ce 0x12162ba87851776) (w 0x2eec1d985b910ad 0x225446d84371d62 0x13ce2ba878517fa 0x25b22a7c39112dd))))) (q (q (q (q (w 0x15d43c28bbb0722 0x153c773805d0aaf 0x166e1f9806700ba 0x121602e850f0909) (w 0x2cfc5a0884b0041 0x2be430183f91b8a 0x2ff43de8af1090a 0x17414585750f0a)) (q (w 0x13ca242c12b0696 0x3b841f685f91d52 0x15d43d78801054a 0x1acc01044f38e0a) (w 0x38e459f8b411096 0x4ac30183f91386 0x143e2ba8de48043 0x842878ee715dd))) (q (q (w 0x2ff43de848509e6 0x17414585750f0a 0x2eec52844858696 0x143c7738a5089e7) (w 0x2d42cd848514a6 0x2d6033805d07e6 0x134a1f9c38d14e1 0x1741f9c3f30d4e)) (q (w 0x25d2242c0b500ce 0x25d2269c96f0d32 0x1a9c24c459b8722 0x24f43ad44998b36) (w 0x1e4c7ad83d5067e 0x27ec584859b8f5e 0x166c55945bd8eea 0x842de86a713ba)))) (q (q (q (w 0x198478286770932 0x324c12a90731e7e 0x1e143ba8bfd0f7a 0xd2c02e828b0aea) (w 0x19c05a848507fa 0x1e145c08f688043 0x35453640678aea 0x300a05ac0d100ba)) (q (w 0x298c4c680d1901e 0x29b40688e4881ab 0x34434d80d481a3 0x1b2405a815d03f2) (w 0x14342a8406780ce 0x19e010805d00ce 0x429a01dc03b14a5 0x11d42ba87850726))) (q (q (w 0x2d6033805d090e 0xfc773850f0999 0x17403380b502ba 0x2d61e183e680cf) (w 0x17405a84cb0a9d 0x3460108067040a 0x2e8206acd4119e9 0x1c9c394847100c2)) (q (w 0xadc3788cf51c1e 0x260c30185f11c16 0x19847bd8bc11482 0x35414b86c91312) (w 0x7fc382805d0eea 0x19c2ba87852106 0x155a030c0d10042 0x81406880611dce))))))) (q (q (q (q (q (q (w 0x186010805d00ce 0x1a9c4cd4067a0e6 0xe4c7f040d1931a 0x17403383f308ea) (w 0xc5c4df406780c2 0x26c206ac9fb1296 0x1a9c4ee893f062e 0x41bc09440d581aa)) (q (w 0x3fc06a82cb1b2a 0x7fc2ba849901a2 0x81483981f3040e 0x174030802100ce) (w 0x35424c847481ab 0x184033820520e6 0x4202010c05d0042 0x11d2030cc650632))) (q (q (w 0x1a6c4b240678716 0x2d2094c96f01ab 0x2d6010805d0706 0x19a05fc0bf021d) (w 0x17401080b50706 0x17611286548043 0x19e4018c111d45 0x58205ac15106fd)) (q (w 0x3b1218bc57d0256 0x2c46ff43c3877e 0x2c45f843e7901a 0x3e1a058c3e7101a) (w 0x1c144c485e305f2 0xf9e241884285f3 0x1bfc0928e7b1c5d 0x1dd45d488030b2e)))) (q (q (q (w 0xfce6ad86d70bc6 0x5c73d84ab07d1 0x1bfc09280f30206 0x2ea4401859707e6) (w 0x1b5c36a85e30eea 0x203417c41259ab6 0x41cc34d8aa505f3 0xfce1c88a2c87d3)) (q (w 0x41944ea802107d1 0x120e5c08a3287d3 0xa9a242c69b1549 0x68c51642a7866a) (w 0x5c640181708347 0x275483982f920c9 0xfa61f4802115b2 0x35d2243c3f9210d))) (q (q (w 0x23d425544cb8042 0x200c4f38df90162 0x5741f487df02e2 0x1f6a058c4cb0b2e) (w 0xa0c05a41718982 0xaec15b8c64816b 0x3bc41ac82a0899b 0x3d5c37884fb0226)) (q (w 0x255c030cc6500c2 0x31fc3ba87d70722 0x20342f18bbd099a 0x3a6c4ab8d648a1b) (w 0x1d1c3a787511efa 0x2ef42668c7f0a1a 0x182286c80d0bc6 0x20345de84cd18fe))))) (q (q (q (q (w 0x3f4c3a3868c80c3 0x319403086f10fae 0x1a2c26f865280c3 0x1d2c3aa86ef09f6) (w 0x20342f188490a92 0x15e45fa8c908a1f 0x2ccc49a860f07fe 0x143c0678b1b0162)) (q (w 0x77c10e8213166e 0x350c2cb8c7b0622 0xfa401084751a82 0x14347198c930996) (w 0x324c26583e90a96 0x419c03040b19c66 0xfc5de84cd18fe 0x203471980b102ba))) (q (q (w 0xfa43ba854b1926 0x3fda01fc4cb0bc6 0x2ec07640618f9a 0x1f6c33983628163) (w 0x1436010904e8997 0x120a287c6a715bd 0x166a241c0210f0a 0x3b9c28745498eea)) (q (w 0x2a14552850d0906 0x120e1f4803f0042 0xfa43ba90772085 0x2822286c5e3007e) (w 0x3084821454f8d5a 0x178c2a783d90aa3 0x155e01f84830a1a 0x23647e782811ac9)))) (q (q (q (w 0x3e408686d50dae 0x1a3c3ec87470f62 0x298c40883d9115a 0x1984286855713ba) (w 0x120c2f183e9007e 0x11d4092881c8aaf 0x166e01f83e90042 0xa0622b8281187d)) (q (w 0x3e1c3648fed2095 0x30fc821880d0cc2 0x166c2f1803f07d2 0x154424185570862) (w 0x3f0401f84830bc6 0x143628684828aa3 0x39ec23482810995 0x1d6428b85151c5e))) (q (q (w 0x2d84082874b0ea2 0x15e46fe89dd0a1a 0x19843ba85510ae2 0x120c2f183e9007e) (w 0x166c40283e68503 0xbe41f48021103a 0x86241803f0502 0x116c73d827b202d)) (q (w 0x38bc3a585170a2a 0xf9e64d86611092 0x12544938b7f0a99 0x39a43b2812f061a) (w 0x33c07f898d077e 0x298c0928ab307ce 0x27741f98aaf0726 0x37c01085791556)))))) (q (q (q (q (q (w 0x1a0423a815d0b2e 0xfc24182f90516 0xa82010c28107d2 0xafc0228b3105e2) (w 0x1a9c538412598fe 0x841c682f9025f 0xbc601f84830502 0x3421f3c6a71611)) (q (w 0x121c44a843703ee 0xecc24c83e707f2 0x1a9c52c43f387ca 0x115a1f9c3f30a1b) (w 0x1d341a0833f024a 0x303c1f984ca824b 0xbc42f1854b0706 0xbe43ba86770a92))) (q (q (w 0x95479f81250906 0xa0464d8f7b0042 0xfce1f4803f0cc2 0x1a9c42590291335) (w 0x126409583e7090e 0xe0c28680cf0af2 0xbe42a483f30216 0x95433b8f3f1ef6)) (q (w 0xa0401087750cc2 0xbc41f4803f0906 0xbc4353898885e3 0x25c4c642f1807e) (w 0x121c1d983e5112a 0x303c0d184cb07f2 0x259464d81250a96 0xe341a58a630722)))) (q (q (q (w 0x27742a48ab30bc6 0xbe43ba82550cee 0x8479f8f7b0906 0xfa401f86610502) (w 0x212c18b412585e2 0x7dc1c18a49090e 0x494067810b131a 0x259453185491566)) (q (w 0x19dc1c882f113ba 0x8412a8f3f071a 0x120c14082f91ef6 0xfa401f86610eea) (w 0xefc0ff8c668043 0x49630781a0807f 0x92c43583b5069d 0x1dbc1388e6310ce))) (q (q (w 0xcec1b581351ece 0xccc4458837189e 0x1a2c15982be826b 0x1d3c3da87b71b7a) (w 0x20243768d151e06 0x1a9c55541a1882a 0x2aaa140cafb0347 0x353450d82f18d5a)) (q (w 0xf0463a42818502 0x2bc41408ae6862f 0x2aaa140ca551606 0x2aaa140c2810d46) (w 0x1a6c55543e78b1a 0x16442b242818502 0x1e0c5c043e98a26 0xbc61788bd687e7))))) (q (q (q (q (w 0x1592241c6ef1a3d 0xf9c73244998e86 0xf9e1f387a08997 0x25c4265c4cb15fd) (w 0x2af22a4c28105e2 0x1e74676854d9cda 0x3b4c2a645518f02 0x55c3c0814f1162)) (q (w 0xa0417889710aa2 0x15262a48a55159a 0x2af45738e7b1b5d 0x1e041f387630ec2) (w 0x7ac1ff831687cf 0x25c41f384ca862f 0xbc42a4861b0c2a 0x2bea1f3cacd0502))) (q (q (w 0x1a9c50d8af11dce 0x2aac265c6ad0d36 0x1d7c3b08aff15ce 0x25c43c0858b0f42) (w 0x1e0475e454995b6 0x152451c8adb12e2 0xa0614082f107ce 0x9a2178cc310a59)) (q (w 0x1b7c3f4426784ce 0x29bc2e080ec84d3 0xf9e06f88231156 0x246c3f187091c25) (w 0x405443c8837169e 0x1e943b5833306a2 0x175432a452d8f1a 0x188c83c45498c32)))) (q (q (q (w 0x1546103864a8a9b 0x3841338d4f06d9 0xa12133c33301a6 0x155e346868b00a2) (w 0x6322cdc78d1ac5 0x72406283a5034e 0x129447a850a8b7b 0x3e1c6aa45c7893e)) (q (w 0x844b3857d0a16 0x127c252878517fa 0x1e822fdc5d70f62 0x72452286058efe) (w 0x2ad42c68a8d118e 0x171c5508f8712ce 0x1ec424f84a50a16 0x195c10982150bf6))) (q (q (w 0x25a231ac5d70ca6 0x2b52339c7631d22 0x1a163bf878119ae 0x1a8c564468f8ce6) (w 0xafa35bcaa30d3f 0x35fc24082ff002a 0x129452285670f32 0x3e1c38b87130d6e)) (q (w 0x7240e681cb0a16 0x17ec24f84a50312 0x194c32b82150426 0x175c3e987d705b2) (w 0x1e0433941cb8f62 0x16dc4f2806715aa 0x17ec3d881cb118e 0x195c10a86350426)))))))) (q (q (q (q (q (q (q (w 0x1a3a033c5d70ca6 0x16dc0e481cd0ad2 0x18d4033873d0e86 0x1ec410982150bf6) (w 0x19e2eb86570ca6 0x284a0e5c2bb0319 0x1a8456441cd8d52 0x159c00984808bf7)) (q (w 0x18d61d285bd031a 0x1e22339ce6f0901 0x18d631a87d70e7a 0x320c8198c131459) (w 0x4152347ca631a7e 0x90c347858518f2 0x155c79380390516 0x133426387130952))) (q (q (w 0x3f4c3ec82bb056e 0x5240b4816b031a 0x39bc08c80c50b7a 0x18d43cc8ee1148a) (w 0x105c0338519118e 0x142c7c3846b043a 0x12943298657044a 0x148424f85d70f62)) (q (w 0x8942858f870d6e 0x194c3d8849f094a 0x5a65fe85d70cae 0x3c9c6de823d057d) (w 0x159473781590902 0x1cf43688713148a 0x69c7e987d70fb2 0x129428c88c70306)))) (q (q (q (w 0x302c03386530cae 0x1ada0b5c5d70f62 0x195c115816b17fa 0x1ec47c3816900ce) (w 0x69e2eb86530a0e 0x105e2c3858512c9 0x1f6438983770d19 0x3142de81591fa6)) (q (w 0x18d43cc8a451cde 0x1ec42528519118e 0x195c11080670ca6 0x69c35b84c78bae) (w 0x2ff42eb87b11f0e 0x1a9c551416982d2 0x2ff4266cad1034f 0xac43b986d88d1f))) (q (q (w 0x16f40c687d70fb2 0x18d43cc8a45018a 0x87c3478519118e 0x127c25281690a16) (w 0x175c32b86530f62 0x131c115416980ce 0xac43b986d90a0e 0x16f40c687d70fb2)) (q (w 0x18d43cc8a45018a 0x195c3d8849f094a 0x146403385d70ca6 0x5ac28544c7918e) (w 0x127c25284c7043e 0x5ae2eb86530cae 0x171c2858f871a65 0x5ac2dec225098f))))) (q (q (q (q (w 0x194c3d8849f094a 0x5ae0b485d70cae 0x1ec424f84a50b79 0x5a42eb86530cae) (w 0x127c25284c68b7b 0x299a263c5d70f62 0x2ce22e3ca650042 0x212451885b707aa)) (q (w 0x175c3d880210a2a 0x2a843538ac08c6b 0x2ec43eb86350d1f 0x19c26385070f62) (w 0x5ac2eb86570ca6 0x2fc2db406782d2 0x1dd428a88491cee 0x87c033834b0d1e))) (q (q (w 0x1ec42de84c70a0e 0x5a42eb86570ca6 0x2fe05380ac80cf 0x1a5c5608f871571) (w 0x2a456041698d32 0x5ae5508d330d4e 0x2b2a263c7b10bae 0x1a9c56845bd8d36)) (q (w 0x2b447c38ac88c6b 0x2a8c37fc6a70d46 0x1c5e2eb87b10e13 0x427a395c1df13f1) (w 0x15c438b87850042 0x121c44a471780ce 0x2aea243c3f9086e 0x2b146a5816982d2)))) (q (q (q (w 0x2d62243c021090e 0xe0c50886a90d4a 0xecc3e984871496 0x1f5c01089e1187e) (w 0x1ec42eb87bd1b32 0x2b146738168890f 0x26ca0b4c021124a 0x30fc3958169090e)) (q (w 0x171c01089e112ce 0x1c5c6cc87d7115a 0x5a63d885d70f7a 0x1c22243c7611a51) (w 0x5a62eb87b102d2 0x5aa38bcfa31afd 0x175c3d881690b22 0x165c263416980ce))) (q (q (w 0x2df20b4c06702d2 0x18ec3d885950dfe 0x5a45fe80670bae 0x1bfe2b88d28898f) (w 0x19c14c8ad50ec6 0x1afa395c16917fa 0x1cce3eb87d90ee6 0x1e2610b84130d7d)) (q (w 0x1e24416848714d5 0xd940e0863b0da2 0x1f641ee8b1a8f13 0x1d8c74447898f12) (w 0x23c5ee876c8f57 0x29044a489fd15de 0x704398872f0f02 0x1e243d5829906ca)))))) (q (q (q (q (q (w 0x19c2b885d7093e 0x131c62581691206 0x2a43b98e1c811f 0x127c7b182bf011e) (w 0x231c0c485d70f62 0x1dcc833408f8e56 0x23c00780151bde 0x1e740aa81870ade)) (q (w 0x12943958519118e 0x1c5c1bf408f893e 0x1cf421181550ade 0xe6a14cc7450e86) (w 0xdfc13982f51e12 0x7244fc439b8846 0x1ddc2db82990736 0x129439e87430e8a))) (q (q (w 0x5a429085d70f62 0x2c420e4c08f098e 0x2ff42b881550d0a 0x1e401c42998846) (w 0x12a404686630cde 0x16cc0c382150eb6 0x9f417a81dd03b6 0xdfc7d1835b06b2)) (q (w 0xab4602833d0706 0x1f5c3e98423056a 0x131c04781c90532 0x1ec42eb806702d2) (w 0x3df4240435b893e 0x2744fc856f0a16 0x19640ed83710132 0x16dc0be8ec7042e)))) (q (q (q (w 0xd6c1cd87570eb2 0x1f5c2118521094a 0x131c04781c90532 0x1ec42eb806702d2) (w 0x19c2b88605093e 0x1d6a047c1690ec6 0x24b204ec23f0482 0x24e20b4c20103d6)) (q (w 0x7260b489ab03d2 0xdfa0e5c0190395 0x55c6d5429980a2 0x11ac13080390952) (w 0xeb404687d70ee6 0x63415883a9074a 0x14643ce87b1093e 0x368c15f40398396))) (q (q (w 0x1b44649408d9ed6 0xf743ec87d70ee6 0x3242b78481011a 0xe400980c50316) (w 0x1ec0e5838700f2 0x129410b82290442 0x1e7446385d7177e 0x16442ca85190f62)) (q (w 0x8a6408861500ce 0x98636883dd0fb1 0x3242b78481011a 0xe400980c50316) (w 0x127c252850b00f2 0x2efc03d85190f3a 0x3c9c24040398f62 0x3f4c225801306e6))))) (q (q (q (q (w 0xf741928703031a 0x120203cc2ad0562 0x4c0c580c9011a 0x20d435f408d894a) (w 0x2340c683a50fb2 0x12942af80791ed6 0x1ec466a879d093e 0x19641c380391d9e)) (q (w 0x231c03385950b22 0x1e630a85d71022 0xdd40c683a50e65 0x3b3c03c856f029e) (w 0x231c3d8849f0072 0x16442ca85190f3a 0x18542eb865900ce 0x3ef201cc811070e))) (q (q (w 0x309a03cc0990636 0x1e4052867f1662 0x76c2b7804b0902 0x12940c4841302aa) (w 0x112a025c5190f3a 0x1e66e386d11ed6 0xa4208800b017d 0x1b64040831b022a)) (q (w 0x1e428589db0d7e 0x3d3c0c187d70ee6 0x12c01c8c0b07be 0x1ec45df849f094a) (w 0x19c2c88595118e 0x18542eb88110cb2 0x6fc71b808a8073 0x1dcc0e583df13be)))) (q (q (q (w 0x3c04e8115011e 0x127c01c82af0032 0x231c3d885d7177e 0x16442ca85190f3a) (w 0x8a4408861500ce 0x28bc5fe8a308073 0x1e634e8aca8097 0x2aec045c69d1421)) (q (w 0x23623a8bfd0042 0x317a03cc0791425 0x175c384408f8c2e 0x5aa01cc7b10072) (w 0x175c01c8bfd0042 0x238201cc8110f62 0x284a052c02117fa 0xe1c04540bf9b7e))) (q (q (w 0xe0401084751576 0x28443528ab88117 0x3b4c08788488193 0x12aa0b5c5130b22) (w 0xf7c11088631b4a 0x16446d7816b0bc6 0x204400c89e513c2 0x20442c88b9482d7)) (q (w 0x22c1c080c9017e 0x60e3568aa08193 0x1b9c5bd418b9422 0x3b4c54e861b07d2) (w 0x6363ce85130b22 0x1dcc3548eb915a1 0x178c01c818d1426 0x5ac064818b1022))))))) (q (q (q (q (q (w 0xe1c04580390702 0x22e2c385228073 0x284c064c6ad1545 0x62e3c08ad482d7) (w 0x25920c6c3871c65 0x8a64ac81cb8d5a 0x281218dc6c92085 0x101c7b8435b9a32)) (q (w 0x410c69a89d486e3 0x6341cdc8111f82 0xe601c83870a42 0x388a1d2c79d1d85) (w 0xe21d6cdc117fa 0x1d5434a40398712 0x12021eec7990aca 0x2b02203c4d7002e))) (q (q (w 0x388c50885010d56 0x18546d28bf91542 0x204411385950cae 0xe6e1cd8e3288d7) (w 0x178c1cd44c78a42 0x12ac22b8dae8737 0x228471180170036 0x197c28544ab8a06)) (q (w 0x1854255846b0622 0xe6c5fc86571b4a 0x16541138811098e 0xe6e3a0868c8623) (w 0x1262033c61500cd 0xe4c188446b8e7a 0x1d8c3b28a2e8623 0x12ae00581588933)))) (q (q (q (w 0x131e37c84771ca9 0x16ce0ab814f08ad 0xae2302c3cb1bd5 0x206215cc7950c3a) (w 0x197e3ec87db0f5e 0x1464f58051178d 0x39ec331c5e10a7d 0x19fe3bc8fcf0cdf)) (q (w 0x20fa122c3c90489 0x13e2342c7450eb2 0x1e8227cc305060e 0x23745c1852b0e5e) (w 0x1df40858e5e8d57 0xd140a780cc8d7f 0xb845d246d98a36 0x19c6008fce8e13))) (q (q (w 0x116422d85648e2f 0x242c77388b48e57 0x1a6c35688ff11ce 0x2e04353875f122e) (w 0x2ff452547338f42 0x372c44a476d949a 0x1eae1df803c8f13 0x2ada3e6c3c10079)) (q (w 0x1a423f0cbfd0042 0x269a3f4c23d0482 0x2894520895b164e 0x28c4010804a9033) (w 0x20761e084348097 0x419c416c6c912c5 0x1a4415a823b19b2 0x29448387990d1a))))) (q (q (q (w 0x5400c800f13fe 0x196a15ac23d0482 0x1a9c4fd48358b2a 0x1a3415a86ed1077) (w 0x27fc05289070f32 0x3c46c8241047a 0x20ea15ac019002a 0x27842c28e651a0e)) (q (w 0x16bc32989e89077 0x1c4438985890b52 0x395c3768e650f76 0x1de447f88d3013a) (w 0x8ec35190670d4e 0x3c46c89f10576 0x164c3de8019002a 0x1e64346883b0a26))) (w 0x3c46c8241047a 0x27c415a8019002a 0x13b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,2576175535806559587752570792615984),(4,3456776133339973017135667135255494038388785156),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,16980287575),(19,544758907139085345617897300116),(21,1031448573777092741),(28,139103321989303),(29,15436529718),(30,4685909879624235917343),(31,287231407963689860433635999773),(34,1108012517093875847),(37,139102583685172),(40,1148550411634647175),(42,8389320729),(43,8052809885671217246535492279984153),(46,68010268698602297355346065),(48,636377653753818643135878037672),(50,77380144799411771630887057),(51,9445872500154771898583),(53,69827377668121),(60,126458199867478),(61,954862087519273109),(67,4462669916623847844076646281920645),(69,69824693051417),(70,1139509673046769751),(71,77380661420837475651690679),(73,1148536116774953113),(75,11806208975238779346969),(78,118208439984230),(79,67103020661321796974485639),(82,1139490979067232343),(84,9445872513900143747292),(87,62870046294216368882516103),(88,25388475337674377253666820),(90,74357461157846294518292615),(95,125358688239702),(100,14362001449),(101,117661972979867),(104,16107405340),(106,10201391128),(111,548888),(113,9335047913926496256052),(118,25388475337673277540712452),(119,1335409),(137,130857387475110),(139,9408924972109419520162),(141,1026940575633998021),(143,9335137998563561709737),(146,4686004467862606372895),(148,15436283928),(151,131954280833088),(154,39553203948530946810815529063941601174741299085352),(177,10330568524683177787400),(180,711647910324084761),(181,14362673238),(184,76473782561661419192361148),(186,7919542345),(187,1248986025796747394734326425294449235749904430),(193,14227767337),(194,9076770979996205965462),(197,139652338999382),(198,15302402231),(199,77379554490087314971697305),(200,53330005368857),(205,9371954918371362455710),(206,11363613213309903577117),(207,5132068672287477158941551637012628),(208,77078097884011391729721506),(209,925803),(211,14362222678),(213,68724376133657),(214,990910129817165977),(225,76775645023141753464930473),(226,1724914395572043808),(227,7674732831760427630725),(228,864777999537676313),(229,10200883224),(230,117659019386966),(231,11437553318590417379350),(232,76472970819351584565772492),(240,314463369482712331315488989209),(248,711654512695975969),(250,84628054130599149541924872),(254,631419243840446821342454792354),(257,9408979020804250935458),(262,869283245211238428),(276,11275534360),(279,116561924366501),(280,1139534415213011092),(281,224307217989731),(282,216060880781411),(283,138554573168781),(284,9408979014204631015586),(290,93091900318791571029205033),(291,250083535267882063511752671273),(294,10773348923201055662084),(295,77078356160951919358484642),(297,8117414155483744403489),(303,810742502202318980),(304,9445872508950931841197),(305,40546078726349731936860903593536077972),(307,4427119891651573693960647503465179189317148693),(308,72238003618342918676676640),(309,255035295425001063863829135382),(310,4686022490505305563183),(312,10847144907794660253702),(320,7181353014),(322,819750800968704134),(323,1035923583082487942),(324,1035927981531652230),(326,71946858883413538964472055771764768809),(327,118780872779649556926545964),(331,9408979020804251230377),(332,74356280566225577106915463),(338,1148557009375518910),(339,51177630844841242232007917163149148166),(341,1806001728584532012),(345,77380144857956366622785709),(346,15503483004),(348,1148557008301646014),(350,5172583969358076896419974768468118),(351,102266259734690),(357,17047617662),(365,71635791567149200395419796),(369,64878971265049),(371,10847144917140509089798),(373,7748786679091443709134187568717902),(376,6896781871368011104488712401494036),(380,9335137994716412027049),(390,314471832996512338944708681748),(392,1139534415212847257),(393,77380661308244735987212496),(395,2576175541550101118205813579833369),(397,139104127590568),(400,125357211066432),(407,8117535783463230546077),(412,5906276407),(413,1396163717401862163),(420,100067639189659),(422,1387141674136010772),(426,9445872508951536042172),(429,12080971828),(432,8892168410377017901201),(435,19647332212727234408218646),(439,819741999438700567),(440,115457101795695841719476255),(446,5172633490890096238072543470485671),(460,77379554481078466382405785),(461,1108020214481346726),(464,130870721258093759498174490),(466,7969961829224420925593),(470,981902380739707084),(471,1040457422433755271),(481,11806208975238309601309),(486,307041168527758110209454997532),(487,869298643609600157),(491,1139514621251829917),(494,71939609662750368669941926),(499,20771337599837721755763337266649415684),(500,9076811516241478590662),(505,6912933941),(510,16107618358),(515,1035947775090065607),(516,311992928758686608703401328670),(518,869299742987010207),(519,1148524020670759074),(523,10201276501),(526,860288145685758111),(530,5192928284428645734132113135296674),(533,864796144030818462),(534,5152281742740121750094793346826382),(537,11400380605617169367072),(550,1135039063399170237),(551,93696104730988573517668377),(552,1099004218328096973),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(565,1103503968993730758),(566,116561924366468),(567,125358017388676),(569,68916446482411162749247630),(570,1139537711398584407),(572,9003002018649833898131),(575,117661570228358),(576,126457663250566),(577,9076883578784258318534),(578,15033229408),(579,8523653208),(586,1387141674270367764),(588,14228553845),(590,923326993851793540),(592,114860497212358231730036813),(593,932334193106534532),(595,9335178533710127866013),(596,986377388634980484),(597,6715326495144419672197),(599,7564052382712339865754),(600,12986944728738331992096),(601,2271899778577775274351287710793772),(611,1148544913740849359),(613,1139536611953696841),(614,16107880534),(616,419247151880939454853230208444748456411142),(617,131956831617048),(632,106389051190796770332639261),(633,1026920778518167606),(636,17614096561584327188257083269163917359),(646,131953609744438),(647,131956428505161),(648,14757800630218742456338),(655,981902380739747986),(657,8523546677),(662,2576175538828136249009048058765332),(664,8523368657784919343254),(665,12544200349672429617172),(672,990910679573102740),(676,68010158000121807321170079),(678,68010194893606652984156305),(679,105564391153728),(680,106389051217824415880847377),(682,299484708734799264883805447305401067520133),(683,74357719596934550942761128),(684,1130525566757953671),(691,999917878962077846),(694,539065757810709554696403300039671404560413),(697,11806488200064943775769),(705,4612122914324849532953),(717,11437553313092724842521),(720,69219305180665321144688788),(721,14757823148216879308818),(729,7932987261437885997188),(734,126458199195721),(739,1139528366354497600),(745,1008926177124515936),(762,8265145769249046364316),(765,125358687789142),(766,119688342092277903713206338),(767,106389051208818866430148639),(768,77078245444448234050519202),(770,11363757329598631878681),(771,1144034165945630846),(772,106389051190798420002734111),(794,131955757334601),(798,125358352932996),(799,38388006895667805359087654),(807,9076798003793396162695),(815,626471413208899039531325980860),(817,73752777004220180550230212),(822,7221102365501370080754225102749720),(823,4949474987839121394242693149343949),(825,609136020754362200886062203079),(828,129757741613220),(831,567044548113810799563835555912),(834,972894631259168916),(835,5071206587893929989214439466221718),(839,16107864148),(841,1153060607123431581),(847,125358687567945),(853,13023923784179159572548),(858,1387138925356941332),(859,15302574166),(860,440756830163169145189180882972),(861,9408924968811890991249),(862,77077913403056559163367583),(863,8302025743299115393181),(865,14020088513050473570349),(867,13429734148748914294828),(876,968374535534575763),(877,1135039063399170220),(878,77380550699847784177729740),(883,999917878961954963),(885,13503521126143398363182),(895,14563663988),(896,131957436235919),(897,1144046262788145326),(900,11437377676555682455599),(903,8265100695865148883040),(907,5192923329040788697482051322495048),(917,609133602681357510002217107588),(921,69216390225761969195647049),(922,940927521757207821935511511076),(924,1072182108116898856954573004829),(925,130568490055422470280331314),(950,117661972742198),(964,11843381719552337100862),(980,14020088509751603191861),(981,4685909879623765975069),(989,1144052860663316666),(994,14020088505352482988085),(998,4686035998006323879967),(1004,1153060608667254972),(1006,126456656355462),(1008,139103254085719),(1010,11474446838078146068542),(1011,1720444884026638398),(1012,135255433986211),(1021,1153061708313116862),(1022,113260906135695),(1036,42206680710425115889531253144485625864),(1038,11806479192865823432752),(1039,11437553313091718209561),(1040,1769950938648330244),(1041,1787965337157812228),(1042,4612082381927397867549),(1043,1751958533056086060),(1044,1823994134176776196),(1045,3318039),(1046,1139543212379906212),(1047,7748447747163028619411),(1048,126035128817741066922393660),(1049,37782326460230224746815508),(1050,77379554490086765215613081),(1051,3547445),(1052,10367601624420723245078),(1054,9445872508951535780027),(1055,9002984002601856114836),(1056,3547409),(1058,9445881516150924902576),(1060,9335065929974743187604),(1063,3449113),(1064,3514649),(1065,3547417),(1066,9335047910074916995096),(1069,77380144857966262831538351),(1070,15033311328),(1072,3252517),(1073,1153060606586691772),(1074,3186983),(1077,1769972931565568044),(1078,14352044320389790793794),(1079,1783483730447679532),(1080,14499618272979467206722),(1081,1819512527466643500),(1082,1842030525603495980),(1083,314474553190408538990576066592),(1085,217895582830901704302031716372),(1086,77077212197062438848536726),(1088,37782326460230225082359833),(1089,292173496603584993958035767328),(1091,3137847),(1093,3547447),(1095,106390158035981287140098077),(1096,9408947493957323702462),(1097,7969961830873688367239),(1102,3547457),(1103,14647120165776485146642),(1104,1013429776952729733),(1105,8191327264457945718919),(1107,14942340130748496445506),(1108,3285353),(1109,14610298737421724516418),(1111,126035018231867610875183154),(1113,9408979023553701462238),(1114,756685010740740136),(1115,1026900988382969956),(1116,8301958157414907936913),(1117,1139543211977056432),(1119,74357940935341591244529842),(1120,1099005318040944804),(1121,277332120402588641210264829996),(1123,1139534415481462938),(1124,3514711),(1125,20771337592410081520240230993746149422),(1128,2150173130585465956269840052797468),(1129,734156016010969188),(1131,12950091770787864870978),(1132,80273342496840),(1135,3514721),(1136,954843394345042004),(1138,864771401797632064),(1139,1134987379439861884),(1140,3449189),(1143,1143994578694602878),(1146,9445872508950864920789),(1150,9076653868810755031187),(1151,1080944183911415920),(1153,810733705034899477),(1154,124826092412252981700476978),(1155,963850593599782998),(1156,819735405523927094),(1157,1035908187637710950),(1158,3137845),(1159,684627416702812184),(1160,1008886589873487968),(1162,75566055071195379098968221),(1163,810728206269186100),(1166,77380144799411771631329440),(1167,657604719426961424),(1173,5756032705080064180249),(1175,45943830283361617287807000),(1176,1441187618040832017),(1181,9445872513900143747260),(1194,103366404595866019574505497),(1200,9408974517204422500559),(1209,117661570228375),(1214,37783433390982034291671069),(1220,139103590178928),(1221,1867817),(1232,633901773896662832675353378978),(1238,314470019017617729175188652064),(1239,711649014467035166),(1246,9076838540037124972679),(1251,11363649242107862032389),(1253,631425591586592153365460287678),(1254,7268841412844082880644),(1255,633902378470266645471005515938),(1257,103670074941846170930438166),(1258,1884328),(1259,72845344589573134576918664),(1260,1040455772025577638),(1265,139103657287792),(1267,1148557008704381135),(1269,1148550411634647238),(1270,10201473048),(1271,5152256980916947620905830880706585),(1273,121510263562405),(1274,69822218352273219801628804),(1275,11806488200064943972400),(1280,37782178872753091688767508),(1294,9408695262138332397718),(1300,4219253766397522424581977686638737),(1301,4686035992508094652447),(1309,77075773310498890396647488),(1314,9076798003793396162710),(1315,42540427911503349861769561325069213852),(1323,96718677692073663508422681),(1327,1099008066954502340),(1328,9445818464106740195533),(1340,1148541615004549255),(1341,1148557007496159389),(1342,9445881522747256512685),(1343,17047027838),(1344,6641530511650326749316),(1345,5906292789),(1346,15033114711),(1348,14227808343),(1351,129757741613093),(1352,9076838540037863366854),(1353,9445881516151260635312),(1354,11806353092076257116189),(1355,5192928284428498061084938158391454),(1356,609136020754362200886062203014),(1357,122609909424262),(1358,42540427881791579919349884147113296024),(1359,1144014365272825887),(1366,1139532208202645532),(1375,11363757363134139375652),(1383,14610298723676822274079),(1390,77380587377136757713928349),(1401,1035923583082487951),(1406,5172633493307947841262007134445718),(1408,262474118076930293647676858374),(1410,98967322140813),(1414,11806208974138932191261),(1415,14227873881),(1416,7919566933),(1417,123159665344601),(1418,14093884498194169839678),(1419,14093884498192558907423),(1420,6383316631413488566420),(1421,15302393920),(1423,9408879927867479834831),(1424,9408812373322977894598),(1426,3383607),(1428,2393542229418190921537392270819348),(1429,292173496603584993957834391574),(1430,3416445),(1431,2535603292888472296343975930331168),(1432,130857387319462),(1433,17047519358),(1434,1153061708313116883),(1435,15302115358),(1438,131951596478488),(1439,13023973324872827199510),(1441,1022575349041176426090307477557),(1442,11437512784544503603222),(1443,11437373172956055117855),(1444,9445881522748330311893),(1445,9408852906269715611798),(1446,9408812373322977501337),(1447,3383679),(1448,2576175541550174941234547688718396),(1449,314474553190408551085539557407),(1450,1153061706366836926),(1451,8744567407048492089396),(1452,8744711522236567945300),(1454,8389574744),(1455,67103020796430335752749201),(1457,3121473),(1458,9298023808193998979227),(1459,7084410014100092149918),(1460,1148557007965921461),(1461,1026940575633997924),(1463,633901773933556344464017268898),(1465,77077323035185857238147232),(1466,633902378027486230457500319903),(1467,977365238222061640),(1468,17047535735),(1470,977365238222078024),(1471,2548021),(1472,7919566901),(1473,3416405),(1474,871547570167862407739535269919),(1475,1139543212245663940),(1476,8389402711),(1477,84116934934568),(1478,35187996295192),(1479,9445881516149381390512),(1480,77379554463065167451390111),(1481,8855301950424768430248),(1483,3449173),(1484,9076811512392851906713),(1485,77078356151936474907336882),(1486,14093884498194169970750),(1487,9445881522748867313852),(1488,14093884496543291547703),(1489,15237542078022792175638),(1490,1396164267157676070),(1491,3137857),(1493,2629943),(1494,67103500276667713489936531),(1495,1139536614974398628),(1497,262470492037476332793191841836),(1498,9408924976506190790818),(1499,17047535742),(1500,9445872513898734330044),(1501,7919673432),(1503,9445872513898734166197),(1504,6510272565),(1505,7785349175),(1506,9408924968811555397777),(1507,1148550411634647206),(1508,5906030645),(1509,14093884498192558989367),(1510,1376369),(1512,84116263829544),(1514,3416373),(1516,9445872508949925167261),(1517,10367592619970448998420),(1519,217903139613466041255649902612),(1520,131956697399320),(1521,73752924578172770226217093),(1522,1071983718196240553),(1523,1148522920622260386),(1524,1724914395571945504),(1525,3514709),(1526,6641553030194527731764),(1527,64878971379797),(1529,68010047053911997807755400),(1531,8302007728899599098006),(1532,77379554481079565961142425),(1533,65894242622850078675615876),(1534,712789),(1535,77380587521269540660576461),(1537,9445872506201683009693),(1539,9445818464105330745541),(1540,77379554463061318557016224),(1541,9224371956933029240979),(1542,9445818464105330647209),(1545,2287643992258964013076),(1546,9445872508951536099516),(1547,1040445326731427912),(1549,3121461),(1550,37783433305389451108917273),(1551,11400650854583918886972),(1552,9335137994716412084412),(1553,2576175539735826751410799137669158),(1554,217895582757038166813528195080),(1555,7932955736241568268438),(1556,38385793119740276106379296),(1557,314474553190408538990710325280),(1558,74357940935341590908985522),(1559,309521886338902304169849667620),(1561,711652310518341665),(1562,2271904730338006202848682145497134),(1564,9445881522749001547998),(1565,38387896201690914952200230),(1566,76171329727819428086251716),(1567,1139514621721690274),(1568,15385147574505182036028),(1569,2535603292888472287334577115463712),(1570,76171182104325592368906373),(1571,11363716799950899028004),(1572,77380587593330983257678030),(1573,1139531116677685405),(1574,9445872502354264948909),(1575,11437512784544503603238),(1576,11437553318590417379366),(1577,68009715161149554038136982),(1578,2576168112700238546999185020272672),(1579,75566866777478066511241399),(1580,74357940935341591244529847),(1581,1711437685778645084),(1582,76473634987712128990462130),(1584,14020097521899197399100),(1585,1148557009375502556),(1587,287221736446443471758726299680),(1588,287221736446443471758726266900),(1589,38388006850631808615448607),(1590,1153054011731607725),(1591,1071983720075411639),(1592,100067437764742),(1593,1148555905367113890),(1594,309521886338974364513270726688),(1595,71333560125763489279221905),(1596,17047142519),(1600,77078097897519442973646995),(1602,851279847053607069),(1603,16913399932),(1604,314463369482712331315556114457),(1606,1031448573777313925),(1607,16107995248),(1609,1966308),(1610,9408947493956786569375),(1611,138553901154377),(1612,9445881522749001547966),(1613,1040457422299537541),(1614,9002984002601855197205),(1615,7969952822025031950489),(1616,16107372568),(1617,62870636653085369849487502),(1619,72845455256526777146785932),(1620,8449599696438547423365),(1622,75566940623001156706558099),(1623,9408947493956987871391),(1624,8523260544995784310824),(1625,1139528917520195737),(1626,66499000599473590939918484),(1627,93696104744499372399837215),(1628,999917329071923353),(1629,9076897086833086128283),(1630,631423777755100320911433457798),(1631,287228385649131817761157406740),(1632,1099004218328064164),(1633,9002984003701568995476),(1634,14093884498192089227295),(1635,1153054011731583152),(1636,968391031027835033),(1637,963859941059395735),(1639,1144019871287582878),(1640,14362091609),(1641,74357239914028594649227462),(1644,1144046262788087982),(1645,14362787959),(1646,995397782700515474),(1647,1867889),(1648,77380144799408473029337248),(1649,77379554476576516559077533),(1650,126455112728600),(1652,77075699505508196780597405),(1653,125355601100824),(1654,9076811516241478590614),(1655,5131994375935777747448446611333268),(1656,1884201),(1657,16913170549),(1658,7785422935),(1659,12214255657),(1660,1085493418036592804),(1661,5172564150530015688661328234463367),(1662,1720444884831944766),(1663,2535603292888878115704199061323844),(1664,77380661366797577248817318),(1666,9335065929974743187652),(1667,132506654630014),(1668,1040457422433992870),(1669,4503148070054836992469201363058833),(1670,5192923329041194462796328870584482),(1671,9445818464106471612592),(1672,12885426217),(1673,74357940935336641697374386),(1674,9408924972108614082722),(1675,15302098972),(1677,1139516821281816738),(1680,73752924623186773516009608),(1681,633902378211998707192077582498),(1682,9298194926832661831741),(1683,1134992872836702269),(1684,8523776088),(1685,1966121),(1686,9261364533069014925476),(1687,15302311990),(1688,633902378211913112409670434975),(1689,15302557780),(1691,810733703222796349),(1692,16913301621),(1693,77380144799411771899838671),(1694,9445881514501254799550),(1695,819741998432395327),(1697,15302295604),(1698,16913301628),(1699,5192928280801167231442936556495010),(1700,11806353092076257017881),(1701,9408965504507206557855),(1702,9408924972111030050985),(1703,14647012062339038109700),(1704,64079746868077093224218708),(1706,125358553612376),(1707,968373436358566035),(1708,11437512784544503373843),(1710,15033213024),(1711,9408979020803647135934),(1712,21103847432788343848839105142306635796),(1716,77380661434362020106969276),(1717,981897982156210240),(1718,14093884496544365264951),(1719,10367642193655572971582),(1720,64878971379785),(1721,1711506404651393084),(1722,15302656096),(1723,564567156693471044646867304605),(1724,9445872506202152755387),(1725,14020088509750529458235),(1726,9371954918370355814558),(1727,126457663250599),(1728,9408979022453853921468),(1729,604172774547398091968487817364),(1730,9408979023553701355727),(1731,126458870366281),(1732,77380661420846272550281435),(1733,9445881522748330090677),(1734,9482446177196128600118),(1735,76471790025011701868167220),(1737,125359358738505),(1739,9445881516150925017278),(1741,9003002018100078477460),(1743,108312969494662),(1744,11806479192865621934111),(1746,9445746396616225054880),(1747,9408852905719624155286),(1748,77380144799411770892746909),(1750,115457101795695840645996606),(1751,1139534415213011140),(1752,14093884494345342009403),(1753,9408663734191356371094),(1754,77380661434358721370620077),(1755,72845418376549429549342860),(1757,77078097884006443927306402),(1758,1085494518957400239),(1759,125358687567913),(1760,981902380337037398),(1761,9335151509363249086651),(1762,15237582613718174720022),(1764,633901773675301922483341738146),(1767,633901773896676362166604251298),(1768,73752887684684622807072900),(1769,11806479192865823432736),(1770,2576153250165031459983562205552660),(1771,38385793119740276307787798),(1772,1130538762374013126),(1773,77380661402830224773333190),(1774,122408425186410819356295234),(1775,1004420922859913246),(1776,1945624865395163198),(1777,77078245480477032680317118),(1779,9297978721614351212598),(1780,72845455265533976401526924),(1782,5192923329041010049397686181052573),(1784,633902378359595187678180262094),(1785,69823657410009289765077124),(1786,8523409190731656716435),(1787,66498484090639526938181777),(1788,9445881522748665798861),(1789,72845455265533977341075596),(1790,10201276503),(1792,7895918079571503816727),(1794,130307430326404),(1795,11437445232199360462895),(1796,7674638256168252850309),(1797,626471413061253001856599474333),(1798,1148538315999994054),(1800,8302007727800557535380),(1801,14020088513050138124341),(1802,131407076188294),(1803,14966907031),(1804,981886983952621719),(1805,11275132968),(1808,12986944728738130567197),(1809,981901280825409620),(1810,131956697530408),(1811,58337533764408135539343493),(1812,76473782561672966145056988),(1813,131952670220328),(1814,126455112081448),(1816,1022438075987951764),(1817,1867944),(1818,16107503656),(1819,76473450434700800018325649),(1821,125905088127045),(1822,9445818459157528420528),(1823,74357129233564152391721113),(1824,92365487022120),(1825,11275214888),(1827,64381498707634834069553192),(1829,609136020532996765652402487430),(1830,50780529785106249844572200),(1831,981897982156111924),(1833,9003096601389706944685),(1834,1148548762367180998),(1835,1099008066954502308),(1836,9076770979996407218326),(1837,8781690634858308878470),(1838,8744747577974843482260),(1840,9445872506202488479932),(1841,252559716987521837668862312452),(1842,8523849816),(1843,981897982156128310),(1845,7785349207),(1846,7919542297),(1847,9076798002144061571207),(1848,1148550411634393254),(1849,75566940623003906559590578),(1850,1080994217999245484),(1851,9003002018649834406021),(1852,68725987008567),(1853,1031444175731146949),(1854,53331213344821),(1856,1040457421293019305),(1857,29319587441475446460792861),(1859,14563074101),(1861,1396180210076278806),(1862,6510272597),(1863,1135026966690889852),(1865,68727396376661),(1866,549710667369995814319500083332),(1867,981897982155882520),(1868,59243416400319521383055493),(1869,8302025742199402438809),(1870,5704704025),(1871,64877696294965),(1872,53332153114679),(1874,16108011593),(1875,7785340953),(1877,1035947774888738918),(1878,9003096601389706879145),(1879,8389328951),(1881,9445872506202622533789),(1882,1135012671898681519),(1885,64878971461657),(1886,64877696032793),(1887,2535603292888472296341775363342365),(1888,129757741350981),(1892,9076838540038265684103),(1893,74357461301979076927676551),(1894,1040455773166313607),(1895,76473450434700800018350225),(1896,72846082459332233862955144),(1897,1139534415213011077),(1898,63778184683575),(1899,1139543212245663908),(1900,292173496529775496914805170198),(1901,9445881516150522241214),(1902,73752924623208216341545092),(1903,14363033689),(1904,9445881521099398504670),(1905,9335065929424987136153),(1906,1139543212782297220),(1909,9335178530960543547549),(1910,69826773688345),(1911,1071983720276615337),(1913,11363757332347545362452),(1914,1108016365720846471),(1915,1085493417432424617),(1916,93091568047714663261249556),(1917,981897982156013608),(1919,8255357016),(1920,8255111223),(1921,9445881521099197178046),(1922,1139536614974202029),(1925,116561924366485),(1927,1099008066820259877),(1928,9003042556543971393685),(1930,5192928283521803781958850932129951),(1931,64878971379737),(1932,8302003224201131188381),(1934,314466089676631053209595994134),(1935,64878971363401),(1936,106389051208817216156344337),(1937,1148522919883980959),(1938,29233467219286267020100236437038163127508077264902),(1941,131406002446470),(1942,9076838540038198575238),(1944,14905446628856040955950),(1945,14020097521899197530172),(1948,8412399899736201928725),(1949,126457663250575),(1950,9261364524271848161428),(1952,9076870067985174896847),(1953,277331515939669825596911108140),(1954,11806488200064943783967),(1958,1071983720276615343),(1960,64877025108021),(1961,5608458752490387791896),(1962,8264848494286016135264),(1965,77077544414110445611589794),(1967,981897982155915292),(1968,11363577191111229612061),(1970,6678405983748827086872),(1973,869299743725289634),(1974,619027450555899340452879679642),(1976,115457101795695841719599151),(1977,93091568245876895357747245),(1979,4503148070659668846165739286274198),(1980,76775866424604137023193254),(1981,1139536614974136489),(1982,9076883578784056729766),(1983,77380144799410672119316625),(1984,76473450434699699634307231),(1987,9335178533710396661980),(1989,121510263562372),(1990,73752924623208215871783044),(1991,648557933122297881),(1992,1013431426018943123),(1993,115457101795695838296924199),(1994,8449563661043385049253),(1995,609139345632452554493869236386),(1996,626473529050466815860102471842),(1997,9335065932723052249140),(1999,9408915964910768808070),(2000,4828269243116819972885765104543256983550181382),(2001,8523220018653901873302),(2002,77380144799410672119685280),(2003,9445872513899338244253),(2004,66499000473372251483439244),(2005,9335137994716412084388),(2006,596756921153919078720158818454),(2008,117661570228367),(2009,5192928284428645743144262272819362),(2010,9445881522749001294014),(2011,77078356138431724748464290),(2015,125359359328352),(2017,131952670900252),(2018,98967321616436),(2019,125356406538292),(2020,131952670867480),(2021,131956831748198),(2022,106107704246296),(2023,119860593524808),(2026,5192923329041194566371423450169506),(2027,633901773564567400001813487778),(2029,12885745728),(2030,15436611648),(2031,12885827648),(2032,16107700288),(2033,8892407130847169839230),(2037,9039904516195933970589),(2041,9445818463005819134127),(2042,38386863053417298511839264),(2044,8264843959344669401113),(2045,9335151509363181977757),(2047,15237582629113283747895),(2048,626473529050466815860840693922),(2050,17613995112394178188941906138840055814),(2051,1873533183275270192),(2053,77077249176143169047486504),(2056,1148544913941913775),(2057,41543324348218522390642658449754120375),(2058,314471831225602389870454898708),(2060,9445818447612588982447),(2063,1013424829015588880),(2064,1130507972356915350),(2065,9335151509363719110844),(2069,702645111263600673),(2071,65287897906426778783719557),(2072,77379554490089513994674333),(2073,810733700538499093),(2074,15302197320),(2075,125354929102878),(2076,125355601149982),(2077,126458870366249),(2078,126458870956128),(2079,16107503719),(2081,1966248),(2083,116562259910788),(2084,7785341013),(2086,15033172009),(2089,1139534415614607388),(2091,274853518764904977228000968708),(2093,15436513332),(2094,10201374744),(2095,15302066200),(2097,1884261),(2098,1884388),(2099,1867939),(2100,124809201172684),(2101,77077544220451813343961250),(2102,76775645023141754001875113),(2104,16107601972),(2105,1966310),(2107,5132053817309347941824291428270248),(2109,9335047913926496157736),(2111,77078356151939224357576866),(2119,68009715161141307633746065),(2120,9335065932723455115348),(2124,860289795288826018),(2134,5838905369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90411e80151e59 0x1e4c7328a028577 0x2744f285790576 0x3c46c89f1056a) (w 0x234204ec019002a 0x235c30942b5896e 0x20ee34d88d88c27 0x210e00a800f0032)) (q (w 0x211e4ab809d813a 0x215e3d788011275 0x8ec3b986c90cf9 0x3ac00448598482) (w 0x20d2446c33301b2 0x330241ac80b0c3a 0x36c2120c2410476 0x17942a048ad8802))) (q (q (w 0x22f610b8b909163 0x2362462c4bb0cad 0x1a9c46c48d78b1a 0x249635688d89247) (w 0x1854496c5d50cad 0x24e60aa8db2926b 0x342a35fc5e50d7d 0x50c5fb493d82aa)) (q (w 0xf0459549498b2a 0x1de42a249638666 0x163439949998b22 0xbdc38147338f02) (w 0x14fa17bc6910d16 0x2040db49c38b22 0x277e856890e93b7 0x15c42be8c9f1d2d)))) (q (q (q (w 0x22c62cb88b093f3 0x27e3118213013d 0x39ba4fec61b1cdd 0x89c5b94a0b8c2a) (w 0x285e0f78c6a941b 0x1d043a784bf02e1 0x4f45f1845c82e3 0x1d242c985691cde)) (q (w 0x2a8a50dc7550e82 0x2cb439a45bd8b7a 0x32b4477473597aa 0x120e23b8482946f) (w 0x291251cc6cb0ce9 0xf046334a558c52 0x15e45594a6f8ed6 0x288a56dc7a1151b))) (q (q (w 0x3b348394ae58d5a 0x3cc4778ae505f2 0x34143388ed31092 0x19c655985130b22) (w 0x2c245bc82f920ed 0x25e42c686a71702 0xd2c2f18ab30ce2 0x3e6451b46718ef2)) (q (w 0x288c12b82511d9a 0x280c55982cb0d5a 0x31e45bc86610ef2 0x2aca51bcb810efe) (w 0x19c45718a370b12 0x19847668a228ce3 0x28de5598bb70d5a 0x185473d86630c0d))))) (q (q (q (q (w 0x198e3bc85130c36 0x28dc511825711dd 0x309a51bcab30d5a 0x32b413c82bf0756) (w 0x1e640a78dbd068a 0x4f43318cec95cb 0x16342c4897915c6 0x2b9452e8eaf0ae2)) (q (w 0x94452086711616 0x19843cc8a2304aa 0x2edc1658a370d5a 0x2b143bc8a031566) (w 0x169426f8e7a8cc7 0x1e642898df30ad6 0x1a2c27285648b4b 0x1d4c06646718f32))) (q (q (w 0x1640208164946f 0x17bc2ee801080b3 0x1e6423b8cd295d3 0x2bfe1c3842e95f7) (w 0x3e92331c6631665 0x19844ec4b038bc2 0x2c8e3af8e6a963b 0x6da593c0211616)) (q (w 0x65259cc0bd018a 0x2c9c56a41958b56 0x2b545468ac50cc6 0x8245d645ab8cc6) (w 0x6e45b281be8413 0x2a362bc8eae8cc7 0x1dcc4168f9514bd 0x2cee30a8a44964f)))) (q (q (q (w 0x150a5a0c6291cf5 0x3fc4584b5b8bba 0x145c07c85429163 0x1ce446e4b618efa) (w 0x374634473991c6 0x1f8a5b2c33303ee 0x2d3c1f38bcb09aa 0x225401280d70082)) (q (w 0x29bc6348b2b0b9e 0xccc6148877086e 0xfe45b2878d0f4a 0x2d1a1f3c3c70ed6) (w 0x201c4224b4787ee 0x1e8439687be96cb 0x128432686ab096a 0x15aa250c5c30ed2))) (q (q (w 0x118c70844b5827a 0x127c2f480868ad7 0x1aae07d8172810f 0x30aa17ec2fd014d) (w 0x8947bf4b6d87fe 0x285e1878a16844b 0xafa324cb3f0c91 0x371444a4b3f85f6)) (q (w 0x54c0a6872a96e3 0x3e9472741539be6 0x2dce0338ce11f36 0x2dee27d85011c9d) (w 0x2cfa5cac57d1a51 0xe8c391872105b2 0x1e740aa8cec967f 0x224e23e88929753)))))) (q (q (q (q (q (w 0x32ec3ad85b50f75 0xc7468d8fd68b6b 0x225c3968c40863b 0x2ec61a380cc975b) (w 0x19be3bc866f1c9d 0x175459d80bd0a85 0x3b3464d89170cde 0x198457d8779140a)) (q (w 0x416c6a186ad0f32 0x19be2898591145a 0x3042b485af0eb5 0x31c3ad40c1817a) (w 0x150c2a285a90b4a 0x1e643bc85130182 0x1e6424140c18cc2 0x120e3658a5e818f))) (q (q (w 0x31c72785459cf6 0x3b3464d89170182 0x1a9c3308a05147a 0x2724516905b0d5a) (w 0x26b22d2cd430ef2 0x7b42028819091e 0x99452086df0c16 0x27ac34589a7144a)) (q (w 0x157c0a6814f1a12 0x19843cc895b0ae2 0x35ba2afc6a7147a 0x101409181651e02) (w 0xac457f45a98f02 0x36f41a28ae506fe 0x7042d48a2504f2 0x16a63ef87991392)))) (q (q (q (w 0x18a40c38a370b6d 0x144c29d85371cf6 0x14de7578a3e830f 0x269c0c3853b9b1e) (w 0x289406385710b52 0x326c48b8ead15ca 0x198451e87791d9a 0x16a62c9895b1392)) (q (w 0x38c3e9880f144d 0x28fc5ab8ba11f32 0x2d3c6948e650e4e 0x16a4247864b11b6) (w 0x1e6434d86a30ae2 0x2b94512855f018e 0x3b3464d89171d5a 0x28f43568a050ef2))) (q (q (w 0x416c3308a2d0d4e 0x16942c989c91a86 0x61c4d3860b03da 0x1a6c35185710a76) (w 0x2b94512855f018e 0x3b3464d89171d5a 0x28f43568a050ef2 0x416c3308a2d0d4e)) (q (w 0x164c4ad89c91a86 0x32047ad40e38b4a 0x61c0718a40830f 0x3b3464d89171d5a) (w 0x19843bc8a05147a 0x350c35686a70f32 0x144c4e48a2d20b6 0x38c3378a3281c7))))) (q (q (q (q (w 0x30600680c081c7 0x61e706864f0901 0x12060aa879d0add 0x11ba17ec4e905f9) (w 0x164c2b2446f8ef2 0x1e7471f44e98a26 0x1b245938a048a77 0x28b482d8d430d5a)) (q (w 0x27ac028847e8abf 0x16a682d8d430b4b 0x13a22d7ceaf1449 0x2024770466f8f32) (w 0x135c59a8b209033 0xfe46b648db89b6 0x2ac0118166935b 0x11bc2a1402380b6))) (q (q (w 0x162c694405b8a82 0x1f6c38887d68157 0xc76407831c88df 0x8e63ca82391f69) (w 0x28de40287951f65 0x22ca51ec49b1af9 0x1bcc31688b38f2a 0x2be03480ae95cb)) (q (w 0x28ba49ec20b1279 0x16045188aff81c6 0x1e546dd4b358aea 0x2d5c1278db496af) (w 0x14c25d0c80f0f2a 0x3fc5f9453188fa 0x2f3e3cc8568977b 0x2c0a174c2e910e5)))) (q (q (q (w 0x177448a48739026 0x2f4e2ee8fa8922b 0x2ca2b6c5fd0ad9 0x1d7c79945fd812a) (w 0x2f763da8df097af 0x2f8e3bc84691b35 0x232a5f8c8091b2d 0x36846a4843b07f6)) (q (w 0x20046fc48cb840a 0x373c17d8c3897e7 0x19525fac7af0ff2 0x13bc304421f843e) (w 0x1dd44008bf48c13 0x2ed65da860097ef 0x10e2600c2fb0e05 0x3ec043443987f2))) (q (q (w 0x3dea602c21d001a 0x3f44b24c0f8cc2 0x2382608ca2d131a 0x426260cc1450276) (w 0x259a615c3a3059a 0x1e140c54c318b1a 0x25a406e89908317 0x31060ff8ebe986f)) (q (w 0x317e23f84df1bc5 0x20ba28ec51d1859 0xbec1bf482f86ee 0x30b63cd827f1e9a) (w 0x4c3308f2b13b1 0x3e3433d4c658a36 0x1dec330901306b2 0x146c28b8751001a))))))) (q (q (q (q (q (q (w 0xdcc632868c86b3 0xd66330879b06b2 0x13841b9c14f08fd 0x4c4ec868d06fe) (w 0xcf41ac875b0756 0x31963bd879b0cc2 0x20bc07c835f1e21 0x1e6c1ac8cbb18ca)) (q (w 0x1e821acc77b0cc2 0x3c42417c75f1626 0x19dc16c836301f2 0x198413f82bf04b6) (w 0xd6400c877b067a 0x19dc3668c0098cb 0x1d6c15f835f0fe2 0x2f40618c2d06fe))) (q (q (w 0xd6400c877b067a 0x319434689d909c2 0xd8a061c79b0cc2 0x1dec12d867705b2) (w 0x2b0c5fe8ad286bf 0xafc1b98c2c9803 0x1a3427080c306be 0x641ac8c6513b2)) (q (w 0xcf4330879b0026 0xafc28f8d128027 0x3c4436684a506c6 0x2c12e867708fe) (w 0x3e2c33a40c38ef6 0x30fc364900108de 0x13c23d8c2d0e06 0x1e6c14189d90d1a)))) (q (q (q (w 0x1984782877b067a 0xdce5fe890686b3 0xd66009835911c2 0x8ec077882d13f5) (w 0x11ee3c2882e88df 0x11ec4b4806b1569 0x1ae1c18a7f070a 0x2762237c46f13fd)) (q (w 0x9fc7a686fd08fe 0x9747888363187e 0xcf433083590016 0x3a3457043598ef6) (w 0x11bc1ac8ac315a6 0xf5415f406b80d6 0x119c1af83630db6 0x30c33d86771e22))) (q (q (w 0x8f4141845904ba 0x1e6c346868b1e9a 0x4c3bd833d0cc2 0x32c61f8f6c8187) (w 0x2e6c3d786fb17ce 0xcf43308f0506b2 0x11b2065c0c30ef6 0x1b6c61e867704ba)) (q (w 0x31cc3ad851f093e 0x1dec19e86610f36 0x30c37680cb0026 0x96c788835e86b3) (w 0x11be3bd833d0cc2 0x19d438887130ca5 0x16b42d3849f08da 0x1ac1d5875b0a3e))))) (q (q (q (q (w 0x33641c2837f0b32 0x1e6c14189d9009e 0x4c3bd833d0cc2 0x1e2c5f7447b8186) (w 0x241c47788e70ed2 0x32c009847b11c2 0x11ee2378359057e 0x442d685a70ca5)) (q (w 0x1bbc38887130eb6 0x1ac2cc86db074e 0x19dc788846706c6 0x11ec1c2825d0cf6) (w 0x19843cd82bf06b2 0x32c061877b067a 0x25cc4ec406b88de 0x1ac13f86fd185a))) (q (q (w 0xaec061833d0cc2 0x1dec729406b8f36 0x39ec51c80168187 0xdfc1d5875b0a2a) (w 0xcf4344847f009e 0x36f406182bf0ef6 0x1e6c03582bb0cc2 0x1ab445a40cb8dde)) (q (w 0xa0c1acc25d11b2 0x19ec646845688f7 0x11fc740847a88ff 0x4c06586910506) (w 0x1ac15d86610ef6 0x97423f40cb8f36 0x1a34345828308b2 0xaec009877b0cc2)))) (q (q (q (w 0x23fa23dc79b00d6 0x11fc12e851f9246 0x14d433d45998ef6 0x2f9c3ad825b06be) (w 0x30b41bf8cd90fe2 0x166414189d9009e 0x4c3bd833d0cc2 0x11ec3cd806b0576)) (q (w 0x243a035c47b0196 0x33243458fe30e66 0x116446c849d0952 0x11fc2cc825d1b3e) (w 0x1e6c330806b0026 0xe0c45a40cb8ef6 0x32c00789dd0d5a 0x11f44de40cb8026))) (q (q (w 0x1bbc36d42838f36 0xd8c33b801107aa 0x115c01a8d9f08ce 0x19ea15dc77b0cc2) (w 0xafc45f82bb06b2 0x1a2c3f4827f08de 0xcf43cd86911d02 0xa0c06580130ef6)) (q (w 0x1b6a15dc66100d6 0x1d6c13f8f7d0f8e 0x4445f8519057e 0x19dc788846706c6) (w 0x11bc22c825d0cf6 0x4c3bd833d0f36 0x11dc33082830196 0x3b72009c06b0576)))))) (q (q (q (q (q (w 0x4c007823b0482 0x198403582830196 0x3bc4fd40138ef6 0x32e6948b0880d7) (w 0xd8a120c51918b9 0x9fe3bd825b07c6 0xaee6fe858d1545 0x1f6a1acc7b703f9)) (q (w 0x1e6c05a435f8bda 0xf8e0f5897a816b 0x11be07a81070a3d 0x11ee4b38bfd12d1) (w 0x11fe41280e91401 0x14d63bc8e7b0ce9 0x21ac22984551685 0xb1c37588fb10e2))) (q (q (w 0x167c172870b096e 0x31847098d7309aa 0x246c67e87e3086a 0x2f5441b8b4f112e) (w 0x1d7c3de878110f2 0x3bea229c3c10f4a 0x7d222ac5d50bc2 0x27cc41641f581ba)) (q (w 0x27c22d3c6c914be 0x27ec3ef88431a0e 0x1a8c46945ad81de 0x341c4fd46898d36) (w 0x16b420746eb81de 0x1c0e07789e28dfb 0x1c0a389c0ef1311 0x3bc4fd87df1a0e)))) (q (q (q (w 0x277407786888e07 0x3b841778c728d13 0x1de473942ef96ca 0x1fa600989ba8e67) (w 0xb9e1b582e706d9 0xf1421a82c70f81 0x10d45b18c60904b 0x30ea1e3c3f9078e)) (q (w 0x234a417c333080a 0x216403540ef81de 0x216681f8fca9087 0x2ea2435c5e32121) (w 0x57415d48718c3e 0x23ee1588e2691a7 0x38da47fc215211d 0x89c41a49238bd6))) (q (q (w 0x23e3da808e906b 0x282a3d4c76b0f51 0x146c25a49738a32 0x26262898998896b) (w 0x236a456c78d1159 0x165c5de48db8c5a 0x245628a89149333 0x273a1afc77506bd)) (q (w 0x1c4c5b749bd900a 0x273e4078dc88e27 0x682092c78b0249 0x1dac12241a18f2e) (w 0x27663a38f98848b 0x19c2043c00d010d 0x1e640a9467188ee 0x278e6158b3e82a7))))) (q (q (q (q (w 0x11fa1acc74f06b1 0x1acc461447f8796 0x230e4078d0c8d67 0x2c9a030c7c900c1) (w 0x1dac39a47c98d92 0xbae39782ea8e6b 0x1c2238bc80d0e2d 0xaa427c47098806)) (q (w 0x13e601a85548553 0x5da18bc76b062d 0x37c44641778552 0x4d63c881348553) (w 0x26e22aacc971561 0x1b04547488d8d2e 0x117c29487c50e6a 0x6fa294c3c1165a))) (q (q (w 0xb46582866305a2 0x8de11b8e5d0cc5 0x27aa4f8ce65147d 0x6c00b801108b2) (w 0xbb42ab46078c0e 0x36224f9c71d0d1a 0x40c24fdc8070f6a 0x348a500c5d90c32)) (q (w 0x2f9a505c79717ce 0x301c36e45ad8b5a 0x19a633489048dbb 0x1d3c63982ed0d19) (w 0x1a8c5b542ed8f26 0x13ec2808fcf0c0e 0x1f7c37689fb18da 0x1fe2157c2af100e)))) (q (q (q (w 0xa8414487dd06f2 0x4401687b50c2e 0x13ec280846d0016 0x1b3477b82510e46) (w 0xabc4ea90650646 0x13aa157c807055a 0x1a6c7e7437989f6 0x1a6c4cb44eb9d56)) (q (w 0x1a9c4df4607931a 0x147a482c9b10fbb 0x5f40bc89bf8022 0x2ac43568a209473) (w 0x29240098a2c94ff 0x281c0098a04951f 0x38ca547ca8f0d5a 0x2422582cc930656))) (q (q (w 0xe9622c845b074a 0x24263d3859f0f85 0x2ae2593cb711e89 0x2d0e5648b3f97fa) (w 0x6fa264c6d30991 0x2a925b1c5eb07ca 0x161423f4b6f8b0a 0x4f40a3891096e3)) (q (w 0xe7c1ce836a9737 0x1b24696893a873b 0x2b721cfc773101e 0x18747374add9022) (w 0x17847e74ba98f2a 0x20347304bbd8baa 0xfe40e289ac97df 0x3dc23c4c0783ee)))))))) (q (q (q (q (q (q (q (w 0x95482389f288f3 0x395c330879904ba 0x2e424f9c77b14be 0x37a2462c61f118a) (w 0x8455d4c2d8a0e 0x186c32a4c3d97fa 0x30f45654c5d89fa 0x60409e80cc987b)) (q (w 0x31960ab8c268303 0x31242f685db09d5 0x47c407871b09b6 0x275419590650d92) (w 0x84508411fa0e6 0x186449644eb9442 0x195c25d865a925b 0x11ae339846a9893))) (q (q (w 0x1bf2339c33318d1 0x20245498d470d9a 0x18ac3fc4c6b8656 0xe4453f462b8f6a) (w 0x2116404884498f7 0x31f628a85d51d35 0x2d2a63fc6ad1561 0x32062ca813d0a36)) (q (w 0x1ca439286030aa5 0xcbe2f8832e8aa7 0x28cc30e86210b51 0x2dec63682ee8b53) (w 0x272437689fb0ff6 0x1502177d05b100e 0xca41b0446588ca 0x11ae3a1846a86c3)))) (q (q (q (w 0x180e3b485cd078d 0x3152392c5cd10ed 0x2dee1ff81f30c16 0x395a641cb89147d) (w 0x15f47324c8b8ef2 0x57423a8a3f1923 0x32960408ca6993f 0x121a64fcc9f1481)) (q (w 0x329e0718a2f0b0e 0x39943ad8773147d 0x53c1a2837f0756 0x94448b82bf0a36) (w 0x27c21d5c9c904ae 0xebc7be83ab105a 0x41c46538a350cc2 0x28bc2c3879b04f2))) (q (q (w 0x290464f8a3101c6 0x146e1b28a8e8757 0x281435283ab146a 0xa2c28d43ab8756) (w 0x256c5e8828b1f8e 0x350a1d5c3650756 0xeac13c9071178e 0x315a48bcfc50757)) (q (w 0x146a4e4c2bf18e6 0xeae48b8a350756 0x192a28dc7af1035 0xeac82d44ef89de) (w 0x206e07d902e8757 0x34a248bcbc31449 0x38c24c8a33166a 0x28d6365871c93e3))))) (q (q (q (q (w 0x27c4518804b1905 0xa5c29b49f19466 0x28948388d4320b6 0xd6c5198b350756) (w 0x245a14bc9f11482 0x16a417749178932 0x291a177c2970c76 0x157c6a185010bce)) (q (w 0x1c922afc297101a 0x157c51f45a99a6e 0x38c51784990b52 0xbbc52083ab144a) (w 0x8744c181df144e 0x34dc5934499852e 0x12c099860f147e 0x8744d384991462))) (q (q (w 0xa5c51281df0426 0x289c1778a410756 0x20342ca8b728933 0x34a22afc2970096) (w 0x28fc3af8a2d0b0a 0x29040718a2f0abe 0x15e469445a985de 0x29042d48a31145a)) (q (w 0x157c51f875f05de 0xd6e1ad849905df 0x245a24cc58715fd 0x256c24c80e30756) (w 0x16bc51f449986b6 0xeac518857d0096 0xd6c4ad84990097 0x12661578b5686b7)))) (q (q (q (w 0x14da2afc5011c79 0x157c02580e30f92 0x16343568a050656 0x204c516905b1a86) (w 0xeac512829706b6 0x10c45f682ee8097 0x256c14b863b06b6 0x1502025d0710096)) (q (w 0x179410f40e38972 0xe5403886aa843f 0x2f7214bc14302a6 0x138c79d42ef894a) (w 0xeae77f8c5486b7 0x1f52271c6211239 0x30ac38f45379186 0x188437984fb0ff6))) (q (q (w 0x24ec2eb85e71b82 0x1ebc4f28f870d92 0xe3e1c7804a8b53 0x16be07483cb0929) (w 0x27ac0288a9b17e1 0x1bb433085568c1f 0x1ec47c346ab8f26 0xe3402547258bae)) (q (w 0xefc21983509187 0x3702219c0e90666 0x12a48bc5d70bce 0x18846e043d987b2) (w 0x27f400b491d8c2e 0x1984061495b92e6 0x24d62c889348187 0x260e3c987b50ff1)))))) (q (q (q (q (q (w 0x82c0ec81af1bf5 0x1bb435e49a78132 0x27c64068bfe8d7b 0x94096813101d9) (w 0x5cc039839481db 0x28160108b3e93fb 0x12ca512c5dd1969 0x1f8c26a8bb31ee2)) (q (w 0x845514a27962a 0x1e1c5d1884a945b 0xd140a7837e945f 0x28c63cd83af13ea) (w 0x28ea519ce6514e5 0x11c0278d2120d6 0x39ec46040478cc2 0x27243da82511183))) (q (q (w 0x11c4fa8517195a 0x1384330879b2022 0x11e64d87791dde 0x19841568ead0385) (w 0x1de42a28d6a93eb 0x14543dc8c569477 0x27440e182bf1476 0x27d63bc89f50cc2)) (q (w 0x257c23a857b1465 0x299c009838b14c6 0x13844fa82fb1462 0x11c53a8c9b1dde) (w 0x1784232404793a2 0x27d609e8b3a8af7 0x147a518c1470a61 0x2d4207bc10901ee)))) (q (q (q (w 0x2ff45604a338f4a 0x179432b4a3f8042 0x221c58b4a418442 0x1e1c7494a478b36) (w 0x2bfe3c38e9e9537 0x29163ca86271489 0x16bc1e585cd183d 0x1f9474545af8eca)) (q (w 0x2ac202860b0e4e 0xec2055c1230f0e 0x69415f86fd18e6 0xe061c0804a8763) (w 0x1bf60ab814f0a3d 0x263a3f2c61d1415 0x2b2a505c9510b0e 0x2ad258bc7850f06))) (q (q (w 0x2b12593c57d0b0e 0x399259acad517fa 0x2cfe6008b35164e 0x2d464c88bfd131d) (w 0x2dce5658bfd1575 0x27541958e3d20c9 0x40d25d1c5011026 0x196431c83870b4a)) (q (w 0x140424f849b1026 0x2d7455846398bc2 0x18e41138dfd0072 0x18e655187851746) (w 0x18945d1ce651565 0x85c58186590ae2 0xe455888130c72 0x18e655785e10a02))))) (q (q (q (q (w 0x3f3a5e8c4151745 0x2e8c409808f1db6 0xe45588dfd17a2 0xe2455786391546) (w 0x39dc3bc818c811f 0x3f3c30a86e711b2 0x16443ce895b177a 0x30344ea46398a26)) (q (w 0x186c57d83e909c2 0x16443ce863909f6 0x63231cc8130a26 0x18e424d849f0cfe) (w 0x2abc04785910a26 0x105430e8bf0811f 0x399434e8ab31552 0x2a8c01c8ab1141e))) (q (q (w 0x2a841c3841717fa 0x23e1c4808f155e 0x12a0c6c7a91765 0x684554449f9342) (w 0x27743c087831566 0x18e64b2858b1702 0xd32373c7791b35 0xb261e48bd70592)) (q (w 0x23c5528639155d 0x1cb460e46398712 0xe024d0cebd0e62 0x1a743f446398c72) (w 0x1fa602589a52072 0x25da1c6c38d14fd 0x16044b34a7f98f6 0x1f845634ba38b16)))) (q (q (q (w 0x2f465028ac89767 0x2c6433b82d905b5 0x27642d380a885b3 0x147400d42db981e) (w 0x119e23380108a3b 0x15ba4ecc6171305 0x6da58cc4770c5e 0x17640084bdd832a)) (q (w 0x306c6304bed8bd2 0x2ffe0f58dd497e3 0x2a8a606cc85037d 0x354223acab108ea) (w 0x3df260ec98f020e 0x3e41b14c5784ea 0x1a422d4c838682 0x1192034c1731036))) (q (q (w 0x4d2232c01115d2 0x1b0c0c642e185c2 0x1f1659687c4831b 0xaa2296c3f90a59) (w 0x31441a982a98082 0x1e344458837039e 0x206e3b8833307f2 0x246c44582a9039d)) (q (w 0xfe431f803d18c2 0xf61e087710f1a 0xccc1b582a906d1 0xd4c09890048553) (w 0x20dc40d81cf069e 0xccc1b280051116 0x135461a481b8ee2 0x327e0a3851e9937))))))) (q (q (q (q (q (q (w 0x26ca653c6f91a79 0xa32655cbfd0042 0x91c363428d8666 0x30d447b82a30606) (w 0x167c25b84d5114e 0x35cc7098bcb0fc6 0xa3448d892718c2 0xd94002878d0f4a)) (q (w 0x91e3b583c10666 0x37ca181cc9f1be5 0x2d6a181c303027a 0x844057459f8a2a) (w 0x1ef41fc8246815f 0x1ccc1ab87da848f 0xd5e3d885db0a2a 0x10a604c842903b1))) (q (q (w 0x352c6748c8513b5 0x380247bc7b502fa 0x445fd49db8256 0x4ac2bb8f1c96b7) (w 0x239448889070dd6 0x26fa472c47108b2 0x3e442ec89bf802e 0x6c4df45d98bd2)) (q (w 0x6e403e850a937f 0x26b20dcc00b1472 0x18b461c4887910e 0x5c5ad4a398df2) (w 0x2fee2f98dec96b7 0x26fa61ac3b518d1 0x3de264fc5db0bda 0x1a041328b0105be)))) (q (q (q (w 0xd1e1a3851c995b 0x14763d28887039d 0x3c3a296c3c10a59 0x1dac63a8a6f0d82) (w 0xfdc4b148878782 0x1f0460d8ef2996b 0x330606e83cb0ed6 0x1dac1e48f730f81)) (q (w 0x3bcc133886e8793 0xccc1b28005048a 0x196c10e85f6848b 0x99e252849b0ca6) (w 0x258a2fbc5e508f1 0x7dc495465b87f2 0xccc1fc8c689257 0x2e4c2ec81be999b))) (q (q (w 0x71c05b80990136 0x1f41058035005a 0x26e2c08d28806b 0x3bea0e3d07b1771) (w 0xe9c3dd4b938c4e 0x2ee673d853e8f77 0x18b459084e11871 0x39ec73a44e18f2a)) (q (w 0x29f429f824f0c4e 0x41ec0e38b4917ea 0x284c3ca851309c2 0x20143d780210eea) (w 0x390475741c7938a 0x16245ae44e19442 0x71c2704b21941e 0x2e8471241c79446))))) (q (q (q (q (w 0x1ddc26285f5146e 0x18ec4e28d8b16d2 0x12a2fac7af100a 0x2a6c51085f515fe) (w 0x71c5088e8d1426 0x28820e3c1971446 0x1d7482189d5137a 0x1e1c4e287a11d5e)) (q (w 0x71e51181c70ae2 0x29ec50885810671 0x288c0e3898109c2 0x410c0d089d4838f) (w 0x17d64e28a0709c3 0x1e845c4876309d5 0x402a3aec7850aea 0x18cc57e48058c66))) (q (q (w 0x288c0e385f48c67 0x1aac179860e838f 0x275471984e1178e 0x17d639f8f3c89c3) (w 0x28544e2859109c1 0x390c50f8a23038e 0x287c4fd89d48c1f 0x71c50a8a231c86)) (q (w 0x287c4e284e0937b 0xaca270ca231c86 0x2d5c19389d50dda 0x18743ca85130aca) (w 0x271430789bd09c2 0x288c0e38a151016 0x1262193ce43143e 0x2ff4509861d138a)))) (q (q (q (w 0x390c50f8a231422 0x71e0e38a15064e 0x71a04dc7630135 0x2dfc30243279cca) (w 0x31c719444f889e 0x42472344e193aa 0x2fdc5f98b928c1f 0x26f63ca89c515ca)) (q (w 0x3aba35fc6bf0095 0x42c0254a378b0e 0x27c628089f094f7 0x1de43648e7b14bd) (w 0x1bd442d87f695fb 0x3f607e804a90b7 0x76a419c3c11065 0x40ba0d2c1dd034a))) (q (q (w 0x189c0c341dd8422 0xd040254187894a 0x1e9c2dd8b2e8423 0x42e0858c0c8683) (w 0x17945f68f910229 0x15163bc8544822b 0x388a130c80f04c1 0x37ec1eb47a79b52)) (q (w 0x28047118bd90106 0x2784283880d1f02 0x1a3c0cb9053042a 0x2bfe34d8aba87af) (w 0x2cbe41a880b11b5 0x12a1f0c3e10095 0x414025425984b2 0xd8e1b1804a820b)))))) (q (q (q (q (q (w 0x12a087c34b021d 0x3d40254107820e 0x3e607c804a81eb 0x12a080c1010095) (w 0x1ddc025410d821a 0x1df63be804a8eef 0x12a3bdc77b0095 0xe44025435d86ba)) (q (w 0xe0e1c1804a8723 0x12a1c2c3850095 0xcfc025433d867a 0xf4e1e9804a867f) (w 0x12a1eac3d50095 0x96c025425584aa 0x97612e804a84b7 0xe521cbc34b072d))) (q (q (w 0xd2c12f43958696 0xfae1a583ea84bf 0x12a1f2c3e50095 0xd2c1a44b49990a) (w 0x2dfe664804a8693 0x12a5c9cc3f0095 0x360c0254ba19aae 0x30366bb804a97b3)) (q (w 0x12a5b4cb690095 0x2efc025426384c6 0x30e674d804a977f 0x3ad261fcee30095) (w 0x6b40254c858696 0x1a4e349804a835b 0x27ba03dc34b00f5 0x129c02549ef8696)))) (q (q (q (w 0x240e1a58902894f 0x12a664cf650095 0xd2c8194cd399d2 0x2a761a58a9c99ab) (w 0x232030c34b00c1 0x132c025408d8696 0x2a061a58a808997 0x198a5b0cb610095)) (q (w 0x27e402546638696 0x4e009804a93f3 0x12a168c34b05a1 0x9fc02545998b32) (w 0x11be237804a84ff 0x12a11bc34b046d 0x27cc0254c7d98fa 0x2d8e5b1804a93e7))) (q (q (w 0x12a63dcc7b0095 0x29fc025432f865e 0xa5e1a5829694ff 0x27f21c6c38d0095) (w 0x320c02549fd8696 0x307660e804a9907 0x12a23ac34b08e9 0xd5c02540c38186)) (q (w 0x23de47b804a86af 0x452025c10b0095 0x336c3d0410b8696 0xd2e28280b6822b) (w 0x32d2282c595030d 0x1aac5654cb58266 0x33665888ab499af 0x33a666d8ce79dbe))))) (q (q (q (q (w 0x1f8c58a84d50c25 0xe1c6744d038f4a 0x52c48341cd839a 0x1ab45094d0582a2) (w 0x34260478d07870e 0x7d20e6cce9039a 0x2e0446141f580c6 0x342466d8a1319d3)) (q (w 0x1c8c25c86789a13 0x146c3fd4d0b8d96 0x44a28dc7930ffe 0x2f943a7875506fa) (w 0x11dc31684c70df2 0x1edc19f875a86fb 0x144c3bc8bb897cb 0x30ac5494bb98b22))) (q (q (w 0x2a4e40082a50fb2 0xccc63a866b14dd 0xf043d2876707f2 0x343641088ce8ecf) (w 0x147a689c20f1b51 0xb6c5084d1982f2 0x1a9c35687731582 0x2aec4f08aa11a66)) (q (w 0x18943d34d1d9022 0x1fd23d3c8071402 0x28063ca87b50c4e 0x2a8268fc33306d9) (w 0x3b946d74d218356 0x22aa5f7cbef1da6 0x3840af88230962 0x61459d8e7a81c3)))) (q (q (q (w 0x57e28985911b5e 0x29ca258c0131315 0x2f442488239d5e 0x39bc67689d10e56) (w 0x16343cc85910a26 0x3b4c411484994c6 0x298c2c68a431092 0x9e402383209047)) (q (w 0x1e641f48a631046 0x29ac51d8a70808f 0x1854411c6a30d4e 0x298c289859115f6) (w 0x2124023854e9093 0x474173404794c6 0x165430f8296823b 0xdc63c08370852f))) (q (q (w 0xf6c2a7cbdd037d 0x2f6c0b043db8562 0x2f545c182f09093 0xcac2af42f18ee2) (w 0x20d425d8a0c8abf 0x3c424e48ab8c3a 0x1d4460640f181f6 0xf9453d85f1033e)) (q (w 0x3e841de8b0081f7 0xf320cfc837054e 0x222c21b81cf073a 0xe761fc878d113a) (w 0xf3619983bf1655 0x1f0c70984b70d8d 0x2f22363c3c10ed6 0x2eac65b49d199a2))))))))) (q (q (q (q (q (q (q (q (w 0x2fc41a84a0d961a 0x170c19983c1007a 0x220e1e08882807b 0x28ee64c8c2b0e35) (w 0x20cc1e085291061 0x335c56845298b86 0x284c354869d017e 0x20c676f87a0817f)) (q (w 0x29c65338d071545 0x21146638b551b81 0x34543768f030f6a 0x20244f2869d1596) (w 0x106405f4b2b9426 0x2e0205fc3931656 0x29c405f4b2b99a2 0x25a205fcad114ce))) (q (q (w 0x336c5338ce90576 0x1e205fc16b017e 0x299c56889e50342 0x299c05f8387017e) (w 0x25dc0c88a5a80f3 0x6463c18ebc817f 0xaee1b789db1499 0xdbe28b851516b5)) (q (w 0x1ffa14cc04f0531 0x20147918f150e22 0x224228aca23134a 0x1d2637987118e92) (w 0x2e4a402cbe70fed 0x20e23e7c7cf1fe6 0x109241cc16104ca 0x2852212c7af0fde)))) (q (q (q (w 0x4c50c475d8eba 0x2d745fe84ea9123 0x13ae50785790f0a 0x38cc27085451df5) (w 0x2f439549db93aa 0x25cc30a8e770a86 0x1e643bc84551676 0x410c71984e113b6)) (q (w 0x164428989c513aa 0x11ae39e846a88ab 0x284a270c8071db5 0xd8a22ac45509d6) (w 0x13dc2a844eb84b6 0x1cf622a875c8aa3 0x1d7622a8b211429 0x384a4b9c9db2085))) (q (q (w 0x10ec5c082c70e5a 0x34a40e349db8782 0x2c867328a2294e3 0x284a5adcd291445) (w 0x1ed44b9c73d12e6 0x28641f685f91396 0x1e0c504897d1882 0x1e8451181c70e5a)) (q (w 0x1ef422a8a151cca 0x115450a8e410ebe 0x183c5f188b492fb 0x17743da86271816) (w 0x38cc821897300a2 0x1e043c18a231432 0x284c4be89810eba 0x2b9483d460f8e7a))))) (q (q (q (q (w 0x1624694475d937a 0x1d74715497d8eca 0x1cf4509897d1446 0x2854507860f1442) (w 0xd5c416445588aa 0x27544b986c90f32 0x183c51087751c66 0x283c3538a1f08aa)) (q (w 0x3be222ac73d1426 0x4cc1e6460f8eca 0xffc0e2413387ee 0x1a044ea41c5998a) (w 0xffc3c48f448e7b 0x25ce3b18eec8ebb 0x2be0578e4d016d 0x1f40408cfb1169))) (q (q (w 0x82443e8361015e 0x2be4e286310286 0x82603e8107037d 0x16143b18c6316b5) (w 0x38d422a8a11141e 0x22d67578a0690fb 0x28442e188810026 0x29c4504488188aa)) (q (w 0x28442c287631102 0x298477d488188aa 0x31c37689fb100e 0x11545088bfd1426) (w 0x28544decb5b12fb 0x38d443e8a211102 0x283c2c2876312b2 0x11545088e1b1432)))) (q (q (q (w 0x22063b18d2890fb 0x11545088a0f0b0a 0x23742948a8e9757 0x283c2c285511d5e) (w 0x2ba547c4551422 0x8644d28a1309da 0x26045c2864519ea 0x4c2948b7111ba)) (q (w 0x2a3c4998eaf140e 0x28245108a150b86 0x288c0e38c6312fa 0x283c2c287631756) (w 0x11545088e1b1432 0xb0c62340af90fa 0x283c0578e2a8c8b 0x1d8c8248a12815f))) (q (q (w 0x410c3768a2290fb 0x284450785851cca 0x14aa4d2ca2108aa 0xafc5cb86cd1d82) (w 0x1f0c65e82d11232 0x1cbc8218a230432 0x1e8473289330e5a 0x23744c080cf1e42)) (q (w 0x2dc41e0883312b2 0x4c7a685830a52 0x1d8c05785f9138a 0x28842e18a0f0b0a) (w 0x1a3477a84551422 0x22d43308a09134a 0x288450785850f32 0x1d8c53884551422)))))) (q (q (q (q (q (w 0x11545088a0f0b0a 0x288c3768e2a85a3 0x197a45aca0f1756 0xafc00986d700c2) (w 0x32f428d82f30aae 0x288c0e38c6317ea 0x1dcc05785f9138a 0x34a4330868d1dea)) (q (w 0x1e6431d82d1116a 0x284450785850ec6 0x26f471a406188aa 0x284450785850ec6) (w 0x1860308a1508aa 0xaa2057c5950a75 0x165402e42a981ca 0x1860308e2c80bb))) (q (q (w 0x283a0bbc1771195 0x1154508887d00c2 0x410c4be8b2080c3 0x2844507858513aa) (w 0x279c4ea42d188aa 0x283c2c2876316b6 0x175c77d84551422 0x1841688a210bce)) (q (w 0x313c0208b4485a3 0x283c2bf83268a37 0xb4450a84551422 0x13143668514864f) (w 0x310c33c873f03e6 0x410c245845f0cf6 0x2e5c1a7852b0486 0x246c48c8661106e)))) (q (q (q (w 0x1cbc3c187c31432 0x1da44e287310e5a 0x283c2bf83c11cca 0xb4450a84551422) (w 0x1e82245c0610b72 0x122a28ac7690afe 0xc9c50485150efe 0x285450784551422)) (q (w 0x2244503432785a2 0x122e3d087870f06 0x283c2bf8769064e 0xb4450a84551422) (w 0x15fc3b1848a864f 0x284450782d1142a 0xfb46af448b88aa 0x17e427a8a95143e))) (q (q (w 0xbc4323864d112e 0x7fc07483bf0e72 0x282422a8a110afe 0x38aa0e3c7df038e) (w 0x177c2f98efb15ca 0x16e424581c71302 0x283c1688a1500c2 0xc9c5fe8a131442)) (q (w 0x2a52030c4551422 0x15fc69441c787f2 0x288c50782d1142a 0x1154508876300c2) (w 0xf943ec40619c66 0x2ff40e642d1901a 0x12aa193c521039b 0x234c43d4455801a))))) (q (q (q (q (w 0xd9415d81df0766 0xc54821448b842e 0x2c941b6826505fe 0x584594884b07da) (w 0x234c0358315857e 0x308436b87b319b6 0xaec2458e610fae 0xd9430d84e709ca)) (q (w 0x85c0ef87750666 0xdb640885e31b4a 0x1ecc66d88d30629 0xd9473087d70dae) (w 0x1dd42f183331022 0x234c41c431580d6 0x112468d82ff19b6 0xd9415d8315087a))) (q (q (w 0x1ac10b81df0666 0xc56540856685ff 0x136c26b82ff1da6 0xdb432984fb09ba) (w 0x178c6d282210732 0x1f5a17fc0cf1022 0x7443a885130916 0x1dd424d80cf05fe)) (q (w 0xbfe40885e31b4a 0x30da1b6c1df10f5 0xecc469836d0042 0x1d4428987d70576) (w 0x88410b82ff0a86 0xe643ba83651b4a 0x2e0215dc8110bc6 0x16441b28cdb0ae2)))) (q (q (q (w 0x135c18a42bb8576 0x164452086530a86 0x25a430d8ed30a26 0x1dd41cc82bb0042) (w 0x2cf215dc8110bc6 0x186c32982ff89f6 0x3694113896508f6 0x25b218ac2bb1022)) (q (w 0x14cc1d98461073e 0x22141218b8305e2 0x25e42028b451826 0x11b4353897515ca) (w 0x126c1b2811908aa 0x259c2c2847b0f0e 0x25ba178c95312ca 0xbc42b384770d36))) (q (q (w 0x186c48182ff117a 0x20444b2847b12ce 0xc542f585b90576 0xbfe1c9806085e3) (w 0xc4418acedf1701 0x3a1c3c382bb05e2 0xdb6389853685e3 0x314c0ec814d0325)) (q (w 0x2b741e88d1b0142 0x186c25288110896 0x13ec18e87228143 0x20443de8ac116b2) (w 0x1a8c3538ab913c2 0xdb41cb414d8576 0x1dcc40884fb0d92 0xbc42c6833883b3))))))) (q (q (q (q (q (q (w 0x1bbc687414d829a 0xdb68328c93160a 0x1a442068c710141 0x305c33083af181e) (w 0x76483990430f32 0x20441b689dd042e 0x7a480f86588143 0x27bc64485eb0442)) (q (w 0x8e455980a11362 0xc9c2c3861b06da 0x53455089dd17fa 0xd9415d82f102ba) (w 0x2c1445d40a19022 0x19fc7e7814d9926 0x2a8c289859100ce 0x25920ecc8110042))) (q (q (w 0x2ff455183111d3a 0x76605081d91542 0x111c604855b0cb1 0x41fc3ec867505ee) (w 0x20442f384510daa 0x1e64330877300d6 0x231c1a4824083d3 0x9040f489be8483)) (q (w 0x41cc3b986610f32 0x7a605083651926 0x21fc4a3885103e9 0x111c24a89951d9e) (w 0x20443eb83b307be 0x1a8c5b587b10bae 0x1ab4030832b1176 0x2cda0fac0a103b2)))) (q (q (q (w 0x3fac0c4899503c2 0x9840fa87411f2e 0x175c30a88c71666 0x1f248338b6b0406) (w 0x39435180a10f32 0x1ab4030832b1176 0x6260ec858503d2 0x62483287251d55)) (q (w 0x2840f4832b1176 0x76435680610d36 0x25d42af87c88313 0x786408896f12da) (w 0x34cc55d88bb0f91 0x7840f481890656 0x1a9c351869b0622 0x6260ec86ad00c2))) (q (q (w 0x1a6c0c483271a39 0xbe4568418983b2 0x46a0f0c02117a2 0x16440338a9d029a) (w 0x6240f083111b5e 0x1ab435186a700c2 0x2860ec80a11022 0x2a8208dc5851861)) (q (w 0xe3a0a6c11b082e 0x230c03041898142 0x78655086ad03b3 0x136c7a041e98142) (w 0x80e010816a83eb 0x80c14580211a11 0x1b3c61081d10ae2 0xf64730870517de))))) (q (q (q (q (w 0x2842f18bbf0ea2 0x230a130c1e91022 0x8406442bb8142 0x7a415d820285e3) (w 0x2d844ad84568407 0x36bc769859110c6 0x1d44130806b0406 0x7a42f18bbf0e8e)) (q (w 0x7a605083d91022 0x44411f823b06c5 0x1ab47e741118946 0x3c00a81108407) (w 0xaec71941118032 0xaec3568060847f 0x2acc20b888084c3 0x14842f581110472))) (q (q (w 0x98440883d90eee 0x7a40c480a1047e 0x1842f385d70406 0xc6c71941118576) (w 0x204415d81110fb2 0x7a419380a107b2 0x626010869e8223 0x6260c486a31685)) (q (w 0x2d1443383f5051d 0xccc00180bb05ce 0x203416d40bb8f0e 0x1a6c3538c3d147e) (w 0x2ff401089e10ee6 0x6260c486ad00c2 0x4ce3c881e50265 0x7a644a87271ffd)))) (q (q (q (w 0x5be2b2816f0add 0x2c945a78f93189d 0x4a2101c4030f1a 0x309a11cd05f0026) (w 0x8fe0ab827d0846 0x255c130c9cf1941 0x162462a428f8ee6 0x24ec4b287a30f02)) (q (w 0x16e44f68975101e 0x255c68d81e7051e 0xa3e01c896b0c16 0x1d3c0df82d30ced) (w 0x1dcc3ec87db088a 0x6cc16c42bb8dae 0x6cc21f83da8367 0x104c23d82bb0db2))) (q (q (w 0x3dac36b84411d66 0x10444ab8d1b0ee6 0x386437f81848367 0x11043ea87510366) (w 0x102c7fd82bb10aa 0x10544bc84111a36 0x3dac36b87730826 0x255c1c089670ee2)) (q (w 0x35820d9c47b0f3a 0x240c2e281e70b02 0x259c3b881b312a2 0xe44b5860b07da) (w 0x104c4a9841512f2 0x17c413041b38702 0xfb40d9828f12a2 0x254c20a89790822)))))) (q (q (q (q (q (w 0x6ce4ab87730826 0x9863a78f7b1f91 0x6d416e82511f91 0x110c40782610fb6) (w 0x1b5c3b984111a36 0x6d60d989571ed6 0xe44b58ba31a51 0x6d460189670ee2)) (q (w 0x1b5c1c0841512f2 0x25a20dac9571ed6 0xcc540808d030a 0x14e474b867d04a2) (w 0x1d443d885ed0a7a 0x1f543ec87470e9e 0xce03d86d70ee6 0x6d4019880f1941))) (q (q (w 0x346c7b583810366 0x330a019c41112ae 0x1a8c31c40298052 0xcc4b68be10e0a) (w 0x1de475682288067 0x70c5e6407b8cc2 0x417c094807b12ea 0x10544ab8f6b0822)) (q (w 0x534732897680f7 0x1ec20a89790066 0x4c0a68b808067 0x25b409485210f02) (w 0x4174259407ba0ba 0x384c6308909096e 0x225c5a78b2d19fa 0xb943748435112a)))) (q (q (q (w 0x1d7c4b880df0546 0x25b2046c3c10f4a 0x90c360866b1916 0x246c0cc83a08367) (w 0x183c0d98e1318ea 0xf043af8335157e 0x1b1c335819c8333 0x2cb421b8e1318c2)) (q (w 0x33f44938921113a 0x1acc43a84d511f2 0x1e943af89710332 0x66622983c112de) (w 0xa4c0308eef20bd 0x384c48d889d086a 0x6d61e087a50366 0x1cd421b86430ba1))) (q (q (w 0x33f44938921113a 0x124c24b84d511aa 0x6d455f86b310ea 0x1e943af89710332) (w 0x1b7c1e0896f12ce 0x1e045c08453011a 0x23a4777866c8333 0xc24163891900c2)) (q (w 0x23420e1c435104a 0x384c48484b709aa 0x2d3c596873519fa 0x117c0e18895112e) (w 0x37c4a885e50a82 0x259c3d2875f12e2 0x70e4b586df0782 0x17042e78c9b19f9))))) (q (q (q (q (w 0x79444a8b6d169e 0xf043d2875f0786 0x1cdc06781c284c3 0x9840da834f069a) (w 0xb0420e89530f9a 0x255c36f808d0332 0xf044b7875f12e2 0x1e045c0857108a6)) (q (w 0x257c03d89670472 0x3541f680df0066 0x16c41d181ba811b 0x139417d8e97085e) (w 0x141c041821f0e3a 0x7bc66789290cc6 0x6660ef895f0382 0x254c4388dfd12d1))) (q (q (w 0x25ac06789510332 0x16e4321834d033a 0x318418086c10366 0x2cb421a84371c26) (w 0x1f8c4938921113a 0xf042298571011a 0x3544b782391702 0xfb44ba807b12ce)) (q (w 0xcc4af875f0f7a 0xce3c087a50fbe 0x2f84269906d1f91 0xce3ef80330e0a) (w 0x18203dcc9d0f85 0x3534114408d8706 0xcc4bc812920be 0x2872019c9ed12ea)))) (q (q (q (w 0x1c9c4d641998ac2 0x1e1c44589270f42 0x6ce6f38a4a833b 0x6d63468f9f0d21) (w 0x1d8c396872f19fd 0x442338cf88387 0x14bc71d8e128453 0x21fc41b8beb1236)) (q (w 0x1cc4396872f06a2 0xf043b280e51702 0xa3e3528b4284c3 0x13c402f8d4f0ad9) (w 0x214446f816702c2 0x44401c8a4c80bf 0x1ebc40187d28547 0x16a40c58ce68577))) (q (q (w 0xbe40b542c7901a 0xb1e35b816b858e 0x1e545ab898305dd 0xb662428ad885a7) (w 0xf645b484c51b01 0x95403042db8eee 0xb9e31c8a4884ab 0x22da177c60b0755)) (q (w 0x251217cc8d90d46 0x7c44db899303c6 0x7c61c8806083c7 0x18217dc6ad155d) (w 0x1374053406d80da 0xab419288fb016e 0x2fe2037c06f0446 0x3bca111c5e90a02)))))))) (q (q (q (q (q (q (q (w 0x1dac5ea8b2d00f6 0x345426b872080f7 0x20244f586ed0b4a 0x131c3a788188613) (w 0x31ac355431b8c5a 0x106420a8d5d15ae 0x2d542e9432593d2 0x27a468a8cc7108a)) (q (w 0x1e4c19287f70f6a 0x2b82192c8090dda 0x1e1c193cbb316ba 0x2a4c25d87188693) (w 0x3abc57088010d9e 0xd24313862d0ba6 0x2b821a4c6ed13d2 0x1bb4459836d9d5e))) (q (q (w 0x313a1a4ca4f0692 0xc9a170c88b05c2 0xc9e52787870692 0x2ada1a4ca85158d) (w 0x32dc2c2888500f6 0xd245a689b7154a 0x1d443d1868d04ca 0x1bb44e587110e7e)) (q (w 0xf042b887870f26 0xe061928a6915c2 0xd221c9cead1ae9 0xe4c3a18397969a) (w 0xc9421583270ae2 0xe4c3aa83968727 0x293c19283810856 0x35d21c0c3270ae2)))) (q (q (q (w 0x2e6c1a443938cc2 0x3d540db89fd00fa 0x77c0f78993128a 0x3bd41328883141a) (w 0xfb44db83930d1a 0x1ffc21083a30752 0x1e4c4f48c73057e 0xf042b88a4f0f0e)) (q (w 0xe4c62b439794d2 0x1bb45708381072e 0xe0619383250f26 0x1bb41c088b31765) (w 0x2adc0f184328703 0x2fcc180832d1326 0xfb42e98cc717f6 0x326457286310c4e))) (q (q (w 0x1bb44f48bb31002 0x1d941928a690f26 0x9945e38d7483c7 0xc9453487871106) (w 0xcb403989d68727 0x7940f78993128a 0x174c1fb839303be 0x18c4313862d136e)) (q (w 0x78c570832514d2 0xc9c52783810692 0x163455241e38722 0x78c1c8c96b0703) (w 0x35346ba41e3864e 0x78e3308fbf03c6 0xc9e31786290ba5 0xe4e404840f0895))))) (q (q (q (q (w 0x2b221cbc595165d 0x1a9c3518ad102d6 0x2c601280b08733 0xe7e1c2838319c9) (w 0xf840408b390a9d 0x22c460c43a18562 0x4ec0a2801d139a 0xe0c04c8af2828b)) (q (w 0x1ae4312842703b6 0xcf41b2892b12f6 0x7dc0f587df03be 0x1cf44dd43a3873e) (w 0xe8c19e82bd0753 0xaf61c1839f03d6 0xaf41d1c3832079 0x1e9a15ec39f040a))) (q (q (w 0x1aec28385e517fa 0x247c28f890709c2 0x18ac00843af884e 0x189440384e11a26) (w 0x52c1d7838310b2 0xe8c3cb815502a2 0xe7c1008205057a 0xea21d7c42703be)) (q (w 0xe7c0f583af0706 0x38241c183308753 0x32bc40386510e02 0x25fc3cb82bf1a62) (w 0x64c5af43318c4a 0x2d442f085d51ebe 0x337421441938562 0x64c19842b1856e)))) (q (q (q (w 0x7421386250562 0x64e1c18bcc803b 0x52c00e86bb1336 0x24ac4bd815502a2) (w 0x7dc15e83a30752 0x10c41cf820503d6 0x7dc7e1401d83be 0x741c186250d7a)) (q (w 0xe0c31286bd1f92 0x17d46a542b1803a 0xd456085e50096 0x2ff447b807d1142) (w 0x64c03586251296 0xe0c19e80b508de 0x10c431286bd084e 0xac47e482011b7e))) (q (q (w 0x1af41c1851f00c2 0x109c05a81550296 0x77c19e81410c4a 0x39aa01ac01d0026) (w 0x26d42be8cab1a72 0xd400e801303d6 0x1322025c3851f92 0x12bc2f480890a02)) (q (w 0x1fd41f08e1914f2 0x34043a78be7083e 0x56c026804f0d2a 0x27ec40383851996) (w 0x1e5c0ef804b0dda 0x12e1c18035003a 0x3e4437c86210ffd 0x13613181bb0e7e)))))) (q (q (q (q (q (w 0x254a027c7110d19 0x6c45c81c91ea6 0x1bec02786170c42 0xdd41bb804d1692) (w 0x2f409d80c50706 0x10c419e804b0032 0x74009879703be 0x7944a9404b806a)) (q (w 0xf8c4a8404d83ee 0x12c1c2804f809a 0x1edc3ff404b806a 0x6dc5f681950df2) (w 0x26fa044c07d0412 0x1ed41ac880708ee 0x2d2437d87ff0ff6 0xe84044c3770112))) (q (q (w 0x332449480870066 0x7bc423890f125e 0x1e5c3ef81df03d6 0x53c30e863b003a) (w 0x524027804d02ae 0x222019c0350096 0x41c04383a117ce 0x254c4d189af02d2)) (q (w 0x53c0ab804f0066 0xd402581490c3a 0xce00e879703be 0x30cc4db81eb12d5) (w 0x12e1028fbe806b 0x7401983830026 0x74009838319d6 0x7cc4bd4033870a)))) (q (q (q (w 0x3fe44b5404d83fe 0x13c1588087a056 0x2fb439f8632809f 0x21412c81bf06c6) (w 0x2d2423781790a3e 0x8f435e81d71eee 0x2d47d18db30c4a 0x2163cb833d084e)) (q (w 0x2141c180132071 0x740f581df0066 0x33aa019c04f0472 0xe0c00980330096) (w 0x250200ec385003a 0x8e2019c94317fa 0x2ff460e404b870a 0x3072027c1511a0a))) (q (q (w 0x3994600408586e6 0x140c2ec81b88113 0x1f47048c2d09fa 0x2d4205ac099020e) (w 0x263a05ec9910042 0x3992062c87112e6 0x267c04388711416 0x41e1c281f7003a)) (q (w 0x1d7c0838f171321 0x740fb899f0f02 0x267406280bc820f 0x740fb899f020e) (w 0x33aa05ec385010e 0x2f402540c58026 0x17ac36882d0817b 0x29ec13f80fa820f))))) (q (q (q (q (w 0x2c244b98ac08277 0x41c09d804b0326 0xcf40ef801d017a 0x2cd44b983d6820f) (w 0x1b541af413b8066 0x314c13e89bf2042 0x4ec53d8a2519de 0x10740a885eb07ca)) (q (w 0xf5c5fe8dbe8277 0x18409d80fb0066 0x6ec0178d1881f7 0x1ddc2378b6317b2) (w 0x3dda017c5eb07ca 0x54407d861f047e 0x1202017c33d005e 0x6c00b84590c3e))) (q (q (w 0x1b3c3498011075a 0x20347c087510f62 0x41c01784a705a2 0xe1400e81df0862) (w 0x17ac02582010706 0x187c491402f817a 0x1ac052891f13ca 0xbc00c800f002a)) (q (w 0xbe0258201017a 0x296501897313c1 0x25403b8bed0411 0xf8465280b71b6e) (w 0x24f404085070652 0x25cc02540778c3e 0x29403b894f1282 0xe1400e81df0d7e)))) (q (q (q (w 0x12c10080bd0706 0x5e407a81ba80ef 0x13c04a81d2814b 0x65c0dd8a7b010a) (w 0x17f2027c0a50412 0x65c53d80850352 0x54447f8016810b 0x23843be854681eb)) (q (w 0x241c22b845b17fa 0x2140df808301ea 0x13c0be817b06c2 0x13e05282090a0e) (w 0xca40df80850379 0x294027841d0102 0x1d6a027c5070412 0x74c00d845b06f6))) (q (q (w 0x20c00b90690f76 0x2d43118619035e 0xc7c4d38099185a 0xd741f08b49083a) (w 0x2cfa042c507067a 0xbc042804f0bca 0x1dc0ef80bd0096 0x32444a6404f803a)) (q (w 0x740278943129e 0x1dc017804b0402 0x27fc64889e4809f 0x7403b804f1406) (w 0x410a00ec02f0096 0x40f200ec01d0706 0x81400e8fbf0026 0x339200ec3830096))))))) (q (q (q (q (q (w 0xe0c3f481eb018a 0x2a9200ec385003a 0x144c737872b1da6 0x12e2c68ab2805f) (w 0x35a2027c3ff05dd 0x843b640778f5e 0x20ec4854085949a 0x2d673288ee814b)) (q (w 0x23642c68ed711ce 0x2f66cf845d0a3e 0x8f428f8bc70149 0x115c42380bd08ae) (w 0x2f64038312814b 0xbe2062c6a311b1 0x1e0c07740a5814a 0x210c83340ef8f02))) (q (q (w 0xbe207ac8e7014a 0x29422e851f170e 0x6407a40fb91ce 0x41e3be8c8281eb) (w 0x341209dc61d1239 0x187c193414b82aa 0x56e3c38b4482a3 0x1512084c10908c9)) (q (w 0x1e4c51c41698936 0x5f63ca818682f7 0x22aa0c3c2150a99 0x1e1c68f41938b2a) (w 0x6a63b985a6832b 0x14120d7c8070fc9 0x1ac18141b78f2a 0x6ee3c3851a8373)))) (q (q (q (w 0x3d0a0dec7971009 0x2c03741c98d62 0x74e035859880df 0x113a0ebc6b10965) (w 0x1e4c0da42018f0e 0x82620782d2836b 0xc5a006c00d09f1 0x160425042158f4a)) (q (w 0x8f61b789f88473 0x32d2034c21900d1 0x1ddc1ab423f8f22 0x98e4008a3a84b3) (w 0x13a13ec7d10f9d 0xc8c030404f8f02 0xac6195806084ff 0x18215bc38700c1))) (q (q (w 0xc6403042bd865a 0xa6e14d806085a3 0x182039c07300c1 0xe2c030407180e2) (w 0x9ce139806085a7 0x18213ac27500c1 0x9e4030427b84f6 0x946128806084f3)) (q (w 0x18212bc25700c1 0xa7c030429d853a 0x9de13b8060853f 0xa12030c2a100c1) (w 0xa2c14342858516 0x97e145825e850f 0xe5203ac28b00e9 0x1634130428b8516))))) (q (q (q (w 0xa863588a2684c3 0x14fa177c97311c1 0x26242c8810f0216 0x16ec2ff410b8ef2) (w 0x1dec12a867a8607 0x42c17788ee8627 0x1ab4485831313d6 0x252448788d90d36)) (q (w 0x147c052845d1222 0x42e251845b08b2 0x242c177c9eb0169 0x116428f88d90d36) (w 0x162446c431781f6 0x42e4d7810b062e 0x369c2b2859502b1 0x152c3ca81af0276))) (q (w 0x19d416a825e862f 0xa2403042d58cf6 0x9442b2815902da 0x4ec6d382ad04fe) (w 0x27ac3ca854b062e 0x2b3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(3,2576175535806559587752570792615984),(4,3456776133339973017135667135255494038388785156),(6,4462669919949759019669971574923397),(8,119860593524869),(9,127008962437172),(11,119860593524871),(13,119860593524883),(14,100609676443681),(16,16980287575),(17,5679748155003158620277343967625221),(19,544758907139085345617897300116),(20,73752444958323253210849413),(21,1031448573777092741),(23,42041825389171130161534528821805187144),(25,117661972430864),(26,1008893188150665249),(28,139103321989303),(29,15436529718),(30,21104030021517404679707631406633361432),(31,287231407963689860433635999773),(34,1108012517093875847),(35,69823768085969034895949849),(37,139646433173529),(38,711654509541597217),(39,38386973855494324541980703),(40,1148550411634647175),(42,8389320729),(43,8052809885671217246535492279984153),(44,84628054328765230532993031),(45,66498890031626630177390724),(46,68010268698601747599532177),(47,4783682726141453056380052737443043981356376084),(48,792724804889280552),(50,77380144799411771630887057),(51,9445872500154771898583),(52,4381522934052627903213456376086673),(53,1966243),(54,84121834545192),(55,58337054081508224680427653),(56,84121834528808),(57,84122371432488),(58,648593671881523241),(59,9445881522748867059900),(60,1148535560240545856),(61,69290958723086510902068671892070785077),(66,139102583701558),(67,1008892088639037473),(68,1135024768069656664),(69,69824693051417),(70,12281348136),(71,1013416031312281672),(73,1148536116774953113),(75,11806208975238779346969),(77,8523620437),(78,1335449),(79,8301967165713808564359),(80,1139534413735321653),(82,108311694327940),(84,9445872513900143747292),(85,572010482681241625),(87,8302034750498168823961),(88,25388807397082652425232390),(90,9371603588666186768472),(93,51509735024642892240254338878251638803),(94,77077913344507014826090704),(95,9297978751853001449525),(96,571997517233665424539738456211),(97,1085494519158644788),(98,80273342496869),(99,1085494519158989007),(100,14362001449),(101,1144046254532984920),(104,16107405340),(106,10201391128),(111,548888),(112,263407354616386068016471487694240978560891386668924934),(113,8117540287063730528404),(118,207990550695162275771933974549),(119,10939719780),(120,7563894739682481840262),(122,89619191332988),(123,1080981019094589574),(124,117107988783156),(125,80273342496892),(126,86321931657268),(128,84122639835188),(130,117108257234996),(131,959370085729984564),(132,8043753310768690602117),(133,69218936002552628335640606),(134,117107988668468),(135,5756068780064155664437),(136,139103321989175),(137,130857387475110),(138,117659958935640),(139,9408924972109419520162),(141,116558433820745),(142,51513548157273642575244132079219400710),(143,139103657697473),(146,572005537026596895),(148,15436283928),(151,131954280833088),(153,3210026233041367851037),(154,4828255632155160073100154185134072239816556584),(157,1148541615004549206),(162,557128332012102706636218073116),(165,824246153117728854),(166,14228324441),(168,1004420928095117408),(169,69823657410009289765150852),(172,190835670192076596815125926960952986353620916043300904),(173,1396149973036736534),(175,76473634920157584555679894),(177,10330568524683177787400),(180,8892371100950639321293),(181,9335137994716412035158),(183,9076798001593970114713),(184,1139535514053419196),(186,7919542345),(187,1961687838644820449341805604379008460748215830276865253401),(189,9445881522747994726607),(190,1148544363515281623),(192,542282724718235084737572143251),(193,14227767337),(194,9076770979996205965462),(195,8302025743848468373649),(196,1139534415144869961),(197,17047404663),(198,4237311749177297981555786200275051154778791982),(199,77379554490087314971697305),(200,56631358824473),(201,9408852905719288570009),(202,1396146124611698710),(204,631414407583770546413858341030),(205,9371954918371362455710),(206,11474446831479062798391),(207,2654369087968549681109046117004306293529295216821600927750),(208,9408924972108614131874),(209,925803),(210,67102393467518591308046478),(211,14362222678),(212,9335137995816192155860),(213,68724376133657),(214,990910129816936500),(215,77077913344504263832076450),(217,9298113876332685008950),(218,9408879933364970504326),(219,9408875429215923265689),(220,72544072572557683256926340),(221,1396149973036736519),(222,77380661420844620061180066),(225,37783322674486047780020292),(226,38388006850631809420754975),(227,96718751479049958212427805),(228,33853944789819433645621292),(229,10200883224),(230,1013427578131193941),(231,11437553318590417379350),(232,76472970819351584565772492),(233,72543998803594133030092852),(235,277331515718263861816842534956),(236,12952436776),(238,65287861012938631364616325),(240,116561185243188),(241,9408924972110896169056),(244,11843381716801947181111),(248,10268082216),(250,1108012517094465743),(254,631419243840446821342454792354),(256,37781219506949420338094105),(257,15237582629110666403887),(260,633902377326455908614127583394),(262,869283245211238428),(264,12013690932),(266,38388006945207401125765145),(271,68010268680586249578455185),(273,633898146196749701958205677721),(274,77380144799410672119259281),(276,8892362087703264919685),(279,116561924366501),(280,1139534415213011092),(281,224307217989731),(282,216060880781411),(283,5111761502976050173704969630416949),(284,114860497212363179532328992),(286,539806240029297679310003036212),(287,37782141889190203077427231),(288,5132058769976014962597928430387253),(290,3457034754419874204058988976873740450589384729),(291,314474553042879622396837797929),(294,10773348923201055662084),(295,77078356160951919358484642),(296,125905692565544),(297,8117414155483744403489),(298,125905154768936),(299,125905155432488),(300,5132058767558347808823805551616052),(301,125905692565556),(302,125905155432500),(303,774709854475821097),(304,567026108563377230232213168153),(305,631425893670518148126872150178),(307,5192920848324896140774745310879897),(308,72238003618342918676676640),(309,255035295425001063863829135382),(310,4686022490505305563183),(312,10847144907794660253702),(313,100617059360808),(314,127005338427432),(315,100616522227752),(316,127005875298344),(317,127004801294376),(318,626470505813431943620986159156),(319,132503030833192),(320,7181353014),(321,1040455773166428295),(322,819750800901324841),(323,1035923583015108649),(324,1035927981531652230),(325,105565330513961),(326,8782575547291691768124030245576745),(327,125358688600105),(331,314458295933522079771380542223615937159221),(332,9076694405056833142919),(333,11879637032),(334,11208302632),(335,11074084904),(336,34894767858756870447681648983888226573354873077804),(337,1139534415145738326),(338,1148557009375518910),(339,51177630844841242232007917163149148166),(340,6287839156976330528628998995689493),(341,1806001728584532012),(343,1148550411231854765),(344,132504104607784),(345,77380144857956366622785709),(346,2211045119104011747347490360803356),(347,12953509928),(348,1148557008301646014),(349,9408979022453854183644),(350,132503030603816),(351,102266259734690),(355,1139543211977130070),(356,114859316629765052390809620),(357,17047617662),(360,132503030849576),(361,12282175528),(362,73752924623199415415775273),(364,15436873824),(365,1148557006959288372),(368,39553203948530946810815529063941601174741299109928),(369,64878971265049),(371,106110388863030),(372,14905469169393964777511),(373,945896811412502722554310058062),(374,77078282337941328869294242),(375,4888632711996511159048221924237400),(376,139102583955497),(379,76775866424604137023455430),(380,125354124558468),(381,16107044905),(382,131402243891334),(383,12953264168),(385,106390084249004992301891615),(388,77077913371533560258240674),(390,314471832996512338944708681748),(392,1139534415212847257),(393,1031448572635545640),(394,117661972217909),(397,9408924972110090723521),(398,9335137994714264248482),(400,125357211066432),(402,9408924972110694588512),(407,9335020892328060756020),(412,5906276407),(413,1396163717401862163),(414,12282388532),(415,12550823988),(416,309520072249205631669158510624),(419,74357940935334443680751763),(420,123159664394329),(421,72845344589573133771571336),(422,1387141674136010772),(426,9445872508951536042172),(429,15436669071),(432,1085469776657268881),(433,9002857882567748780084),(435,19647332212727234408218646),(438,1135030257842847799),(439,117112150016204),(440,14093884496544566468639),(441,963850593599782997),(444,72846562295392469364818062),(446,1148544913002586295),(448,123151745490969),(450,12282175540),(454,138551418126388),(455,12953264180),(456,123155503644761),(457,631422264937465707556729274528),(459,9408852905719422787737),(460,1139534415144861769),(461,1108020214481346726),(462,589390163516779758046256718972248668733462),(466,534855082711522775972787028022),(469,314472436869256960633098190880),(472,42373057336216956611718152084358668437),(481,11806208975238309601309),(483,314474553190408538990240464925),(484,114859316620756203868667949),(486,292173496603562474858977927190),(487,869298643609600157),(489,103916399468596),(490,139100906020916),(492,139101174472756),(494,71939609662750368669941926),(496,103915459944500),(498,139100905775156),(499,314474552821352054828417941533),(500,9076811516241478590662),(501,9298023808194401632309),(505,6912933941),(510,16107618358),(515,1035947775090065607),(516,311992928758686608703401328670),(523,10201276501),(530,631425893596650097140116676770),(534,5152281742740121750094793346826382),(540,11806488200064608370720),(550,1135039063399170237),(552,1099004218328096973),(553,93394205601230858849075253),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(563,1031444175261311109),(565,9039940546092263465166),(569,68916446482411162749247630),(570,8523359615945275932725),(572,9003002018649833971859),(575,562998337637621789),(577,9003096602489420095684),(579,8523653208),(588,631422266118210472104632524962),(590,923326993851793540),(591,633901773896662832674883518516),(593,932334193106534532),(596,986377388634980484),(600,127005874356265),(602,9076770979995400216723),(611,1148544913740849359),(613,1139536606987362356),(614,16107880534),(616,419247151880939454853230208444748456411142),(624,1148550411231813822),(625,77380661380305078804144288),(628,9076798001594171441305),(629,73752924452052736723288116),(631,106389051217824415813804064),(632,106389051190796770332639261),(633,1026920778518167606),(646,131953609744438),(647,131956428505161),(648,14757800630218742456338),(654,38388006954214600514904086),(655,131951194325124),(657,8523546677),(660,1032511208379303002761580781621),(662,38388006967725399397015572),(664,8523368657784918950023),(666,8707894651365021622478),(672,990910679573102740),(676,68010158000121807321170079),(680,106389051217824415411085329),(681,103367843577020005286076438),(682,16913318012),(684,1130525566757953671),(693,8449622214436684669076),(697,11806488200064943775769),(701,8302007727800557142149),(705,4612122914324849532953),(717,11437553313092724842521),(719,9002997515050206601364),(720,69219305180665321144688788),(721,14757823148216879308818),(722,9408924972111030304974),(725,139649050722388),(726,140200551833772),(727,4612235504314862706717),(729,7932987261437885997188),(730,628949711360505988119847649435),(734,15436791894),(739,1139528366354497600),(745,1008926177124515936),(763,9003024536647970824339),(765,125358687789142),(768,77078245444448234050519202),(769,38388006841624609830600733),(770,11363757329598631878681),(771,15436316700),(772,106389051190797869844267039),(775,11363487112521276694548),(777,2150173131189928875084353894891550),(794,131955757334601),(796,106115153920072),(798,125358352932996),(799,38388006895667805359087654),(802,93091568025197764837515309),(804,2576106208444534829790038247866390),(807,9076798003793396162695),(813,314474553264073912597447180310),(817,5111711971772292256281481385705525),(820,1022575349041176427739574845477),(823,8523395679382884892825),(824,8523413694331284504783),(825,287221736446443472858439221268),(828,129757741613220),(831,567044548113810799563835555912),(834,972894631259168916),(835,5071206587893929989214439466221718),(836,1335422),(839,16107864148),(857,33854018585804027250196524),(858,1387138925356941332),(859,15302574166),(863,1013428127953821748),(865,14020088513050473570349),(867,7708216907519667890909367100678188),(877,1135039063399170220),(878,77380550699847784177729733),(883,8449599695888791928980),(885,15503483006),(894,1080982120351064196),(897,17114833059),(900,11437553331234801066031),(903,8265100695865148883040),(904,1148548762098712766),(907,626470505961068951554993274952),(917,609133602681357510002217107588),(921,75566940564456010818404530),(924,106691282645704825136128029),(925,130568490055422470280331314),(932,9408924969911537230014),(942,314473646569839811512787795999),(947,38388006913682203868569632),(950,117661972742198),(955,16980549684),(957,16443547700),(958,16443416628),(964,11843381719552337100862),(980,1711436585125765173),(981,4685909879623765975069),(994,15385147566806989807669),(998,4686035998006323879967),(1006,131951999131678),(1008,139103254085719),(1011,1720444884026638398),(1021,1153061708313116862),(1022,113260906135695),(1037,4828284216538291188727425512424797253046304786),(1038,11806479192865823432752),(1039,11437553313091718209561),(1040,1769950938648330244),(1041,69823509822540955416862784),(1043,1751958533056086060),(1044,1823994134176776196),(1045,3318039),(1046,1139543212379906212),(1047,38387896201687066527186975),(1048,117661972217972),(1049,37782326460230225082359828),(1050,9408852905719489896601),(1051,3547445),(1054,9445872508951535780027),(1055,9002984002601856114836),(1056,3547409),(1058,9408924972109620846768),(1059,1335320),(1060,2352977409606350870395089460576276),(1063,3449113),(1064,3514649),(1065,3547417),(1067,1148557009375502524),(1069,633902378359595188228338614447),(1070,15033311328),(1072,3252517),(1074,3186983),(1077,1139534415615606868),(1078,14352044320389790793794),(1079,1783483730447679532),(1080,1013428127954034847),(1081,72846082639509208333557920),(1082,1842030525603495980),(1083,314474553190408538990576066592),(1091,40546099102825851546246362724536041504),(1093,3547447),(1094,125354929610782),(1095,106390158035981287140098077),(1097,8523368657785120546951),(1102,3547457),(1103,14647120165776485146642),(1105,8191327264457945718919),(1107,14942340130748496445506),(1108,3285353),(1110,1720444884026351671),(1111,126035018231867610875183154),(1112,1013427027301343385),(1115,1026900988382969956),(1117,1139543211977056432),(1119,74357940935341591244529842),(1120,73752998423698609201070244),(1122,77379554463065167250063519),(1124,3514711),(1129,14362026009),(1131,657599221734252569),(1132,80273342496840),(1133,9445881502405955821775),(1135,3514721),(1136,954843394345042004),(1138,38386002167939151762148302034351611929),(1143,1143994578694602878),(1146,9445872508950864920789),(1150,9076653868810755031187),(1154,16107421726),(1155,963850593599782998),(1156,14020088509750731038780),(1157,1035908187637710950),(1158,3137845),(1159,684627416702812184),(1160,1008886589873487968),(1162,9224371956382870790301),(1163,9335065932723589333078),(1170,80273342496809),(1174,77379554476576516424859807),(1176,1441187618040832017),(1178,9445746396066402181280),(1180,9408807852129016660127),(1188,1013428126947205273),(1194,103366404595866019574505497),(1200,9408974517204422500559),(1201,309520675531379683284700364822),(1209,8523522073),(1220,8449622213886928781460),(1221,1867817),(1228,8301994186211859808392),(1232,563003283292266521),(1238,14093884496544365289527),(1247,131956026753228),(1249,73752777022235678772707524),(1251,11363649242107862032389),(1252,5172618633494152180603390147264674),(1253,631425591586592153365460287678),(1256,117654254182453),(1257,103670074941846170930438166),(1259,72845344589573134576918664),(1260,9445881510652964200638),(1261,940931148534540550189592453152),(1263,5608467797629437927477),(1265,9445818447611515347106),(1267,1148557008704381135),(1269,1148550411634647238),(1270,10201473048),(1272,9335137992517187469517),(1273,4888650045273899197649841059971124),(1274,74357239927539943622254739),(1275,11806488200064943972400),(1277,1148550411634614491),(1278,4381475898375874837300598340198453),(1280,1153061708313092311),(1282,139103522553943),(1286,292173496529775498564542390301),(1291,38388006850631808145678353),(1293,8449631224934608576665),(1294,9408695262138332397718),(1298,66196547783641049131622548),(1300,4219253766397522424581977686638737),(1301,4686035992508094652447),(1302,139102583955528),(1303,1265559877963931670),(1304,8523368657784918974599),(1305,314474553264303625318252920892),(1306,8892402626147359760560),(1307,68725181440025),(1310,1144037465621373086),(1314,1148538315999994006),(1315,38388006882151508784439321),(1322,9076784491345179041942),(1323,96718677692073663508422681),(1327,1099008066954502340),(1328,9445818464106740195533),(1335,37781330218939061262123040),(1341,117108525670452),(1342,9445881522747256512685),(1343,138546787024920),(1345,5906292789),(1346,15033114711),(1348,14227808343),(1350,68725315805239),(1352,9076838540037863366854),(1355,5192928284428498061084938158391454),(1356,609136020754362200886062203014),(1357,68725986992183),(1359,1144014365272825887),(1366,1139532208202645532),(1383,14610298723676822274079),(1389,1143983582504452183),(1394,1148557009375387855),(1396,995412629462950021),(1405,8523409190731657134287),(1406,76473450461726245939486926),(1407,126458064961609),(1408,262474118076930293647676858374),(1409,77380144799408472895103136),(1414,11806208974138932191261),(1415,14227873881),(1416,7919566933),(1417,123159665344601),(1418,14093884498194169839678),(1419,15436791927),(1420,74357461270451130555687062),(1421,15302393920),(1422,1040457421293019302),(1423,9408879927867479834831),(1425,8389328983),(1426,3383607),(1427,117661971980313),(1429,117655663812661),(1430,3416445),(1432,130857387319462),(1433,17047519358),(1434,139652339761278),(1435,15302115358),(1437,9076811514592278274198),(1438,131951596478488),(1440,69219231389185426411004063),(1443,11437373174605322559519),(1445,9408852906269715611798),(1447,3383679),(1449,314474553190408551085539557407),(1451,77077913330993465621053602),(1452,8744711522236567945300),(1454,8389574744),(1456,990910679572701236),(1458,9408924972110761820336),(1459,7084410014100092149918),(1462,314474553190408538990575878175),(1463,123151745491029),(1464,562996687564873757),(1465,126458200227942),(1466,633902378027486230457500319903),(1467,977365238222061640),(1468,17047535735),(1469,314473646569853337156956200991),(1470,977365238222078024),(1471,968391031027605556),(1472,7919566901),(1473,3416405),(1474,871547570167862407739535269919),(1476,8389402711),(1477,84116934934568),(1478,35187996295192),(1479,9445881516149381390512),(1480,77379554463065167451390111),(1481,1139514621251829812),(1482,69826773704729),(1483,3449173),(1484,9076811512392851906713),(1485,8265109703064537825376),(1486,14093884498194169970750),(1487,9445881522748867313852),(1488,968361341596360756),(1489,116558433886297),(1490,1396164267157676070),(1491,3137857),(1492,9408852906269715611783),(1494,11843372710703680684092),(1495,1139536614974398628),(1496,7748474768760792842387),(1497,139103255052384),(1498,631424986791600399434116333730),(1499,17047535742),(1500,69219305198682468769243342),(1501,7919673432),(1502,1013431426489106504),(1504,6510272565),(1505,7785349175),(1506,9408924968811555397777),(1507,1148550411634647206),(1508,5906030645),(1509,14093884498192558989367),(1511,8523395679932775022742),(1512,139103523487844),(1513,66196547657539709675143308),(1514,3416373),(1515,1711437685778645052),(1519,217903139613466041255649902612),(1521,8449599695888791535749),(1522,77078097897519442973646900),(1523,1148522920622260386),(1524,1724914395571945504),(1525,3514709),(1527,9335137992516717682876),(1529,1148557009375371469),(1530,633902378470275654318923940002),(1531,631425893670518139329705582754),(1534,712789),(1535,2576153250165031459983562138394644),(1536,138552828133500),(1538,8301958157964865118341),(1539,314473646274561299195126587417),(1541,9224371956933029240979),(1542,564567156693471044645457993780),(1544,671075930386694168),(1546,9445872508951536099516),(1547,1040445326731427912),(1549,3121461),(1551,11400650854583918886972),(1553,2576175539735826751410799137669158),(1554,217895582757038166813528195080),(1555,7932955736241568268438),(1556,38385793119740276106379296),(1559,309521886338902304169849667620),(1562,287221736446438968159098896404),(1564,8302025742199402209332),(1565,38387896201690914952200230),(1566,139103657705574),(1567,9335065929424986906676),(1570,76171182104325592368906373),(1571,11363716799950899028004),(1572,9445746397715736666272),(1573,1139531116677685405),(1574,9445872502354264948909),(1575,11437512784544503603238),(1576,11437553318590417379366),(1580,74357940935341591244529847),(1581,1711437685778645084),(1582,68010194893611054184792209),(1583,77078245480472634096861318),(1584,14020097521899197399100),(1585,1148557009375502556),(1586,7932955736241568268423),(1587,287221736446443471758726299680),(1588,287221736446443471758726266900),(1590,1153054011731607725),(1591,1071983720075411639),(1593,1148555905367113890),(1594,309521886338974364513270726688),(1595,71333560125763489279221905),(1596,17047142519),(1597,138548733771828),(1598,1013430326977044532),(1599,16912449577),(1600,1148541614467260563),(1602,1135012671898640437),(1603,16913399932),(1605,1062976521022120100),(1606,1031448573777313925),(1607,16107995248),(1608,69827377684505),(1609,1966308),(1610,9408947493956786569375),(1611,138553901154377),(1615,1139542661952872654),(1616,16107372568),(1617,62870636653085369849487502),(1619,9445881510652964102334),(1620,8449599696438547423365),(1622,345767763420894166524650919855268951285766),(1623,9408947493956987871391),(1624,8523260544995784310824),(1625,1139528917520195737),(1628,999917329071923353),(1629,9076897086833086128283),(1631,287228385649131817761157406740),(1632,37783433354930146722947097),(1633,9002984003701568995476),(1635,1153054011731583152),(1638,314471831225602389870454767636),(1640,14362091609),(1641,77075441242078467832651828),(1642,702608275946250261),(1644,963886876409397334),(1645,14362787959),(1647,1867889),(1648,77380144799408473029337248),(1649,77379554476576516559077533),(1656,1884201),(1657,16913170549),(1658,7785422935),(1659,12214255657),(1665,4259615217133325877717608864581077478777798686),(1669,9445818459157326856356),(1670,1553778156534546436),(1672,12885426217),(1675,15302098972),(1680,954831846116876313),(1681,633902378211998707192077582498),(1682,9298194926832661831741),(1683,1134992872836702269),(1684,8523776088),(1685,1966121),(1687,15302311990),(1689,15302557780),(1692,16913301621),(1693,77380144799411771899838671),(1695,819741998432395327),(1698,16913301628),(1701,9408965504507206557855),(1703,14647012062339038109700),(1706,125358553612376),(1708,11437512784544503373843),(1720,64878971379785),(1722,15302656096),(1724,9445872506202152755387),(1725,14020088509750529458235),(1727,126457663250599),(1730,9408979023553701355727),(1731,126458870366281),(1734,9482446177196128600118),(1737,125359358738505),(1743,108312969494662),(1744,11806479192865621934111),(1750,115457101795695840645996606),(1751,1139534415213011140),(1757,77078097884006443927306402),(1758,1085494518957400239),(1761,9335151509363249086651),(1768,73752887684684622807072900),(1769,11806479192865823432736),(1771,38385793119740276307787798),(1772,1130538762374013126),(1773,77380661402830224773333190),(1774,122408425186410819356295234),(1775,1004420922859913246),(1776,1945624865395163198),(1785,69823657410009289765077124),(1786,8523409190731656716435),(1787,66498484090639526938181777),(1790,10201276503),(1794,130307430326404),(1795,11437445232199360462895),(1796,7674638256168252850309),(1797,626471413061253001856599474333),(1801,14020088513050138124341),(1802,131407076188294),(1803,14966907031),(1808,12986944728738130567197),(1812,76473782561672966145056988),(1816,1022438075987951764),(1822,9445818459157528420528),(1829,609136020532996765652402487430),(1834,1148548762367180998),(1835,1099008066954502308),(1836,9076770979996407218326),(1837,8781690634858308878470),(1841,252559716987521837668862312452),(1842,8523849816),(1843,981897982156128310),(1845,7785349207),(1846,7919542297),(1847,9076798002144061571207),(1848,1148550411634393254),(1851,9003002018649834406021),(1852,68725987008567),(1853,1031444175731146949),(1854,53331213344821),(1857,29319587441475446460792861),(1861,1396180210076278806),(1862,6510272597),(1863,1135026966690889852),(1865,68727396376661),(1866,549710667369995814319500083332),(1867,981897982155882520),(1868,59243416400319521383055493),(1870,5704704025),(1871,64877696294965),(1872,53332153114679),(1874,16108011593),(1875,7785340953),(1879,8389328951),(1885,64878971461657),(1892,9076838540038265684103),(1893,74357461301979076927676551),(1896,72846082459332233862955144),(1897,1139534415213011077),(1898,63778184683575),(1899,1139543212245663908),(1900,292173496529775496914805170198),(1903,14363033689),(1904,9445881521099398504670),(1909,9335178530960543547549),(1913,11363757332347545362452),(1914,1108016365720846471),(1925,116561924366485),(1932,8302003224201131188381),(1935,64878971363401),(1936,106389051208817216156344337),(1938,29233467219286267020100236437038163127508077264902),(1944,14905446628856040955950),(1948,8412399899736201928725),(1954,11806488200064943783967),(1960,64877025108021),(1968,11363577191111229612061),(1980,76775866424604137023193254),(1982,9076883578784056729766),(1991,648557933122297881),(2000,4828269243116819972885765104543256983550181382),(2003,9445872513899338244253),(2005,9335137994716412084388),(2006,596756921153919078720158818454),(2008,117661570228367),(2011,77078356138431724748464290),(2022,106107704246296),(2023,119860593524808),(2026,5192923329041194566371423450169506),(2029,12885745728),(2030,15436611648),(2031,12885827648),(2032,16107700288),(2037,9039904516195933970589),(2042,38386863053417298511839264),(2051,1873533183275270192),(2056,1148544913941913775),(2058,314471831225602389870454898708),(2060,9445818447612588982447),(2064,1130507972356915350),(2065,9335151509363719110844),(2075,125354929102878),(2077,126458870366249),(2086,15033172009),(2091,274853518764904977228000968708),(2095,15302066200),(2097,1884261),(2098,1884388),(2105,1966310),(2134,5838905369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac0b6c69b1215 0x18dc18bc51f08b2 0x70425184a90e56 0xc5c47743198216) (w 0xc642c988e10136 0x1e5405a409b8c76 0x26e2c480fb0136 0x5b407d82ef0a3d)) (q (w 0x243c2c680b588b2 0x306c62d416d91b2 0x16e447782430d6a 0x56433d86c1019e) (w 0x1de429a89890a7e 0x16141d288e106ca 0x26c48880b50b2a 0x116c22c80fb0a3e))) (q (q (w 0x5b425184a9093a 0x2494189810b0382 0x26e46c845d014a 0x1de433d40b585f2) (w 0x15e405a89068217 0x26c541890682b3 0x42c46c823b02b2 0x56617c845d014a)) (q (w 0x2c8a0b6c2f30509 0x128c5bf8907047a 0x211c07d84a9093a 0x3ee052815902ba) (w 0xdca0acc31305f1 0x27407d88e1016a 0x161c0778b80813b 0x27448786650136)))) (q (q (q (w 0x116434540b585f2 0x117428f86ed0dd6 0x235c48740ef91de 0x8ec04d40fb813a) (w 0x29406288b70216 0x26e05a88e108ba 0x277a05ac76b1a51 0x26e04d8907013a)) (q (w 0x562062c79301dd 0x26c22e80a50d5a 0x23ba085c8d9014b 0xb8c4bb40c5818a) (w 0x1e04009876505a6 0x15543568bc71616 0x5665588c871a8a 0x16da0e0c77d06c5))) (q (q (w 0x9e40ac423b8f72 0x59c21d8295047b 0x21fc5ea8851112e 0x1cc43c1860f15ee) (w 0x3741df81f71702 0xa5615e834a850b 0xb8e77086ed1bb1 0xb4613f82d1057d)) (q (w 0x4dc42f80010499 0xed41de882b104e 0x9bc1a883531e62 0x1e3c1b482a906d6) (w 0x1dc441b888b0666 0xaa61e08ef2826f 0xbbe36584630cf1 0x2b42179c5131385))))) (q (q (q (q (w 0x1a6c3538acb0b4a 0x1de4179849b1546 0x2ca17cc5e108c6 0x2ac2021c0b70086) (w 0x2de51581250af2 0x4964bb802112cd 0xb4a18bcdfd0a45 0x2dc52483198d52)) (q (w 0x1a9c4d88aa10042 0x2a8205bc31717fa 0x30408543178042 0x12b45508fcf188a) (w 0x2cb43df818d0b96 0x313c41788850c1a 0x3bd4345826508ee 0x1b8c37087070d1a))) (q (q (w 0x29dc382806b0dbe 0x101455887a51556 0x13420c6c6610f32 0xf240968cad0776) (w 0x2cb40ad8c4f0376 0x249c490888b106e 0x1a84330818d173a 0x2aa43cc8d2b1926)) (q (w 0x1d9419984050d32 0x29dc38287810fbe 0x63655887a51556 0x207418fc2b714c5) (w 0x1c146958bd70e1a 0x2ac41e0831e8647 0x2e745d38322864f 0xffc18f43238f02)))) (q (q (q (w 0x1c146958323063f 0x2d3c18f8b9c8647 0x1b7c19383231226 0x324c13c86610d1a) (w 0x2ac438287811a56 0x15c40c68a490f3a 0x636551870520e6 0xc7e2ea85e11d2d)) (q (w 0x63605b86a70319 0x263a191c0b7034d 0x27b2193c98d0b0a 0xc6638283fd0632) (w 0xb7c18680eb1cc5 0x9941538f79195a 0x56c62781bb025a 0x225444b8b2517aa))) (q (q (w 0x1c143c087df0eca 0x206c6f040eb87fe 0x42c12185f90172 0x3f3c6028baf0372) (w 0x11dc23e82df0dbe 0x1f7c3488f790d1a 0x1dcc1b286610482 0xa9e6598aa10f32)) (q (w 0x1b545d782511c15 0x2a4432a43298ee6 0x3f3c30d8c170657 0x17ac15382750652) (w 0x1984120806b043a 0xa9e3cc877306ca 0x3ac08c815f1541 0x26341df8b0d1db2)))))) (q (q (q (q (q (w 0x1e643308aa5054e 0x324c34c86a70d42 0x1c143c08d2b20e6 0xccc1ff80df0ae2) (w 0x6341918fdf0632 0x2de0d189ed016e 0x25ac050803912b9 0x3ac188885c81d7)) (q (w 0x2de191818d016e 0x39dc2a180f30215 0x28c43308671193e 0x1eac531811f1926) (w 0x1dd42898cb3131a 0x2dc2c48b0f12ca 0xc8c0c685710e0a 0x19fc37e8240816f))) (q (q (w 0x1e6457d866102be 0x144c3ba90731926 0x16340a68aa51da6 0xc8c05b815d0b16) (w 0x2de3828571031a 0xd4a023c04714d9 0xe02075c0d3066e 0x4e4085411f8b16)) (q (w 0x5fc5d84139827e 0x272c7f58b6682ff 0x1ed42cf83250292 0x5f42ee8a450c4e) (w 0x63607f80931966 0x174c0d1cb1f1b0d 0x6362898aa5031a 0x2b1c28981a31549)))) (q (q (q (w 0x1bb41cd41a3956e 0x68c2e9817d0b3e 0x2b1c07f8795031a 0x1c720c6cab712d6) (w 0x28c4077817f05a2 0x5fe3ca87df0dda 0x68e41f87791b25 0x3fc2898aa5031a)) (q (w 0x143c55b896b158e 0x2a142b88aa50b0a 0xfdc339418d8702 0x17bc2318540854f) (w 0x8dc3aa86768633 0x1e541a442378a86 0xca65b78ab68647 0x26dc19480930691))) (q (q (w 0x1c3c5188d86865b 0x7941e643318a26 0xfdc3c3818d1326 0x6140d185d2831b) (w 0x7c40c68119148a 0x144c1698a4f0662 0x2a941918a85158e 0xca4196904d0ae2)) (q (w 0x29a419282d8830b 0x392c72c4185830a 0x68e42e8ade831b 0x95c6464185830a) (w 0x6141c843238cc2 0xc962348cc2830b 0x3a5451e819b00b5 0x6142b889e91736))))) (q (q (q (q (w 0x40ea02dc70f0a26 0x19ea0cdcd750026 0x28c402d432d88ce 0x1a6c56c8323018e) (w 0xd2428985710d5a 0x2b8c05b8adf154a 0x7c202dc9b7030a 0x2a9402d80b78d5a)) (q (w 0x29540b4815080b7 0x2b643cc832302a6 0x1ab4353869b15be 0x15c44f48aa500b6) (w 0x2dfa02dc3290692 0xc8c56c415188d2 0x1614356869b156e 0xd2402d8b9b154a))) (q (q (w 0xa2c080405b9aea 0x90c030410182e6 0x2fa43f1428b84ca 0x636289818c8653) (w 0xa202dc05b0721 0x1f845704029805a 0x1e1402d87a0805b 0x152c5d98ae10ebe)) (q (w 0xcde02d8b808663 0x3321a4c05b1a51 0xd22066c5170b6a 0xb8479243498ebe) (w 0x6ec21a833b1c0e 0x1e141fa8333051a 0xb8641b888b113a 0x1ba19dcbc9149d)))) (q (q (q (w 0x9e4346406f80fe 0x93e3ca824e80ff 0x1f4c5c984bb10b5 0x1ddc3d786cf00ee) (w 0x98c3768fdc80ef 0x215c3648795049e 0x3c00a80f4849f 0x45c5008e8e81eb)) (q (w 0x1c8208bc0f50dda 0xd521a5c6f311b6 0xc743648fd50352 0xd4e13a8f7c863b) (w 0x4400b801b0215 0x6e2f385d7002f 0x19d476b88bb045d 0x2a41d3874f05a2))) (q (q (w 0x1b243de80f506aa 0x186c69d40a98ee6 0xf7417a80a2845f 0x165403288a31292) (w 0x19630d847706f2 0x444051c0391491 0x44401c8a4a85eb 0x12f46bc403994ca)) (q (w 0x19c3298011152e 0xc440dc8b99015e 0x2fd43a182b90b2a 0x3d43ca817b0036) (w 0x3b5a008c61d0f7a 0x95413e80af982a 0x97a088c7bd01ea 0x27ca0bdcc4d006e))))))) (q (q (q (q (q (q (w 0x1c8a12fc6c90026 0x99a15cc6cd04fe 0x95433c426789f6 0x18745d48a9886ab) (w 0x1b2c1aa43578f2a 0x31b417643599cf6 0x1ba176c6ed16ca 0x142c4ec82090836)) (q (w 0x20d40c981b9137e 0x187403583970b2a 0x331c27d801680d7 0x1bb44fd82b1108a) (w 0x18743c982e280df 0x1404369871e8327 0x64c23b80170413 0x63e2cb818e8327))) (q (q (w 0xb8e00780150135 0x43e1a2810f0d09 0x5a171c01905c5 0x175400b435d9606) (w 0x63c581865709f6 0x5a0c7c597044e 0x85c462892d19c2 0x24d41ae42178b22)) (q (w 0x5a1afc59119c2 0x5a1b4c92d0c46 0x89c6708ce30446 0x9443668c8a8447) (w 0x1b5c128867686e7 0x1c404d43758ee6 0x2c3c0c2437780da 0xdee1988ac686f3)))) (q (q (q (w 0x1d442ac8e150ac9 0xe063ca87f90ff6 0xe0e126886111e5 0x2f0c1c3c2d30075) (w 0x5a1c5c76306f2 0x1e54572817d00ee 0xe463de80f51002 0x1ce471085f91a45)) (q (w 0x12ec30382b913c6 0x215c57280171f4e 0x41943d7880118c6 0xe563ca87df0d12) (w 0x160c74f878312dd 0x16f40be8394872f 0x5f61cb855517fa 0x2341caceaf0075))) (q (q (w 0x16740be83910aaa 0x2c5c588417d86f2 0x41cc1bc838b02fa 0xe2e57f8aa082fb) (w 0x5f616c8fdd02fa 0xa164bb82851339 0x15540548d850035 0x5f4839880720ca)) (q (w 0x2c5c41843978f2a 0xe7e3b183970737 0x99c10e8c49002d 0x18744038595036e) (w 0xe0e1c186c68743 0x294c1d08e9d12dd 0xabc34d8607035e 0xb8c839817d16e2))))) (q (q (q (q (w 0x31a21d1c39f0f7a 0x263466a83ed03f6 0x2f141d08381127e 0xccc74e896516fa) (w 0x1d8c5fe88070c76 0xabc0d743818c3a 0x41cc1d183811492 0xf043de82e302fa)) (q (w 0xb8e3b1839b073e 0x2f425f831320c9 0xd5c00b87550a02 0x201c2ca81b704ce) (w 0x5f430e82e320e6 0x2e3a05ec3970f7a 0x954685801709f6 0x6bc01d41b7900e))) (q (q (w 0x5f43ef82af0d12 0x54085417da0e6 0x5f2007c019001e 0xe5c05e814d1d5e) (w 0x2fd200ac7630736 0x541c540198036 0xe2452440159fba 0x1a6c1c48a52817b)) (q (w 0xde45e48015017a 0x294a05ec015071e 0xe420bec69b056e 0x1e1c34d8af71702) (w 0x93c83241af82fa 0x10c407a81af1562 0xde45e4817c81eb 0x5f600a81d9002a)))) (q (q (q (w 0x3d40be8a9b05cd 0x2f42ce870506f2 0x2f616c801520e6 0x41cc007861d0931) (w 0x2f61c58015017a 0x2f476f8b171701 0x61200ac01503b2 0x133c0bb40bd8b02)) (q (w 0x5de67987a081eb 0x5f63c1878714a5 0xbf20d7cbc907f9 0x1ff4346869108fa) (w 0x99e1bc81ae849f 0x99c157c2d31941 0x27243ac819885c7 0x19843b983750b5a))) (q (q (w 0x66613c8b1d2022 0x540cc8583190d 0x3f8464981a3001e 0x11d2171c26705c6) (w 0x5742c18bfd0c6a 0xb8c7f082af0346 0xcb20d1c01504ce 0x99e5a58a450e86)) (q (w 0x2b2008c8030021 0x24fc40e807d0602 0x2c940ef81ef112a 0x3b640ad8963064e) (w 0x50c4d88d3f049e 0x95c26382670232 0x15c400a87930cc2 0xccc3c38c8106ee)))))) (q (q (q (q (q (w 0x2ac464983c11492 0x105c2c281b90022 0x6bc30e80150ae2 0x16145e440118346) (w 0x445318a4300fb 0x3b7c66d8b808023 0x16b447e40118022 0x95c12886fd014a)) (q (w 0x1e4c3538b0704c2 0x2b613c86610506 0x1d141f686fd06fd 0x19e433a881d04ae) (w 0x384c22f86c10e1a 0x2fac44b891b0a5e 0xd4443f8bd5106e 0x2e04398872d0e5e))) (q (q (w 0x2b45578ab10782 0x6640a682af01ca 0x1e4c007866105a6 0x4400a82790ec6) (w 0x2ff42668fe11926 0x2b65e4895c8023 0x318a05fc0bf15c1 0x2f2452d415b8352)) (q (w 0x1d140c04199817a 0x3a6433d8519014a 0x275c121845f002e 0xaf410c834f0a56) (w 0x24dc41b8b9700e6 0x33c790891b1232 0x1cbc41988dd0f86 0x6cc29487310e5a)))) (q (q (q (w 0x292452789851d3e 0x2f241e0847f0ec6 0x31c02880bd0332 0x56c5e382790cc2) (w 0x2572052c0150022 0x56c05289771d5e 0x4400a8bc704f2 0x2f2469740a5817a)) (q (w 0x417c05e82d30303 0x3a7452740a5814a 0x56c13c80bf0b06 0x2fe0ae8015178e) (w 0x20047db8263173d 0x1d046a286ed0f26 0x1e4c69782790d1a 0x1fa0ccce9d0dda))) (q (q (w 0x160c74e8d2f03c6 0x3c05280bf0332 0x5400886ed0f26 0x2f1c5e48cb0814b) (w 0xc8400a8011017f 0x29605e80a514c6 0x2ff4600815b0d6d 0x9e466d4199802a)) (q (w 0x3ce20d1cbc71d3e 0x34bc16989650d46 0x160c2e188330346 0x2f240cc80bd002a) (w 0x29405e801106f6 0x1a8c05f8a6a814b 0x4405e80a514c6 0x140400b40a5802a))))) (q (q (q (q (w 0x3b843a782ed098e 0x2fe4fd88070c3a 0x6f409d827f0411 0x9e4346874f0fea) (w 0x66640386ed0f26 0x336c00780bf0629 0x29405f8bfd0332 0x4600780150022)) (q (w 0x2f2400882b707f9 0xc6c00b40a5817a 0x66637688091402 0x6640d083091a5d) (w 0x1bb4404800f198e 0x4400a80a50562 0x1aa052c0bd1792 0xff2035c80b00de))) (q (q (w 0x29415b880b00de 0x2f22037c0150022 0x734035806f029a 0x4600a8011014a) (w 0x541fe80131925 0x70c3d0406b8022 0x19dc33d86c108be 0x1d8c33082550ef6)) (q (w 0x1dc500801680df 0x296a03bcae51002 0x1bc69740a5847a 0x2940468a4f0366) (w 0x3c03586ed00ee 0x2f400880150f26 0x1e1c05e8b1080df 0x376a037c06f014b)))) (q (q (q (w 0x1d3c6a541a38f26 0x4520d9c79306a6 0x2f40088763011a 0x331c0cc406f80de) (w 0x45615888090dda 0x200c3bb89e70031 0x1bc643861d0f26 0x6600780150022)) (q (w 0x1ac0f8814d1d5d 0x17ea00cc0110032 0xaec5fa813b0daa 0x200c3bb89e7122e) (w 0x4400a8793001e 0x1ae0378bfd15a2 0x4400a80130d6d 0x28dc4b4419997fa))) (q (q (w 0x6643b6801103e2 0x645fe806b1802 0x2f1c14d81b68033 0x2fc35b806b93f6) (w 0x4400a800f0032 0x1a3c008c06f17fa 0x1be5e48a4a8033 0x6413c8bc71a65)) (q (w 0x440378011002a 0x1be0088ab7161e 0x2dd40d182d10565 0x1bb43c98625195e) (w 0xc520ccc80713f6 0x6405f8ab50f0a 0x4400a800f00de 0x1e1c03b817680df)))))))) (q (q (q (q (q (q (q (w 0x64376808d1496 0x3c00a879300de 0x2fc55b8b0f0022 0x5400c8011001e) (w 0x640ad8d3280ef 0x3b520d1c011002a 0x1dc55a81a319e6 0x2adc037808d1496)) (q (w 0x1ac6aa41a38022 0x1dc55a87850346 0x4400a806f0032 0x1aa4008c0771dbe) (w 0x6610c8df6802b 0x5600a82fb0021 0x13aa035cbe5057d 0x22fa037c77b07c2))) (q (q (w 0x50c0ee4077867e 0x33c41528ab08347 0xfb400886ad002a 0x2e045d6843a836f) (w 0x1d8c0f985c3037b 0x6dc008904d0782 0xf040de41c3817a 0xd842288a34837b)) (q (w 0x5c4c5893f0e7e 0x32544e58caf0e22 0x1ab43ca800f0c62 0x26c400a86ed0022) (w 0x1ab45248cf106fa 0x70c21887bd07da 0x442e181bd040e 0x6f63b180bd036e)))) (q (q (q (w 0x6f43568cf51545 0x420dec0110ec6 0x25ba0dec1bd209a 0x44258869d070a) (w 0x10ec5d687a08387 0xc0c07a864c839b 0x226c4718239170a 0x21444298b83165a)) (q (w 0xf145678057109a 0x70c2588a8b039a 0x7cc34e86ad1492 0x1d8c00a870507e2) (w 0x152c14085c30022 0x1240d2806e80af 0x24e416f828719a6 0x3494204863102aa))) (q (q (w 0x262c1e283b91376 0xcf400e81cd0962 0x15c34e86ad1492 0x3c3ef854b0502) (w 0x1ef405e83ed0ec6 0x6dc2e181bd0022 0x2b2c0098ac8803b 0x33d4526869d0d4a)) (q (w 0x6f4008801d0ec6 0x740cd8a4e803b 0x298a00ec011037a 0xe3c4ae40498342) (w 0x12453640579486 0x1a743568a490c72 0x543828011001e 0x76052801d0093))))) (q (q (q (q (w 0x3c037c0bf19e1 0x2a8c00a8011014b 0x3d65fe80110d5a 0x1440b6401d803a) (w 0xf04803416d978e 0x66e258898b0a52 0x2ac20d0ccf10021 0x1ab400a898b02b6)) (q (w 0x2a940cd815b8022 0x1ab400e8a490342 0x2f0c02480bd0022 0x7607a8763017a) (w 0x5a07ac3bb1af5 0x66e39f87b50906 0x30ba0adc15b0341 0x1cb425881a58782))) (q (q (w 0x12452487a10e62 0x1ab40d080bd0ec6 0x170c008801d0526 0x2f40ad8eaf02b6) (w 0x12600886ad154a 0x201c37689fb0325 0x1240528014817b 0x2d945b940a58022)) (q (w 0x29401985070d3a 0xc0400a8011061e 0x2d5a019c049003a 0x3c688861d017a) (w 0x1e4008801d0602 0x2ff400a87050066 0x560088cf10092 0x20dc44583c10489)))) (q (q (q (w 0xa3200ec3f507de 0x298400b40338782 0x126376880713f6 0x4600a81830021) (w 0x2fdc00ac5db002d 0x1e63ca8bf315ca 0x1e2052c17d1701 0x41cc2aa80110e06)) (q (w 0x261205ec17d16ba 0x25920adca4f1342 0x16c2c5858903e2 0x6862c589648327) (w 0x6e40d041b78b12 0x2f242b8805b0b12 0x6861fe8c930646 0x41ca0dcc5930371))) (q (q (w 0x26a0d0c0110342 0xbe419189bf0182 0x16445d48afb1926 0x41cc289854b0342) (w 0x42a0d0c00f0022 0x15bc50e847d068a 0x6f613c87950dfa 0x42c3f883450d0d)) (q (w 0x1bf40de82830d1a 0x324c19187790cc2 0x144c3ca81a104f2 0x2ac20d0c01120e6) (w 0x3b220deca491d5e 0x84407781c384f6 0x19ec73d87b50e66 0xc8c12a8661098e)))))) (q (q (q (q (q (w 0x41cc0d0877d1926 0x4428987950fbe 0x4640f9896281df 0x73604182948343) (w 0x6820cacd4f0329 0x15a40d0c9b11a7e 0x3f7405285710b12 0x5f428987950076)) (q (w 0xb6407780790aaa 0x31da0bec00f0022 0x4a44d08607079e 0xbbc3798a1b0a12) (w 0x94415c871b0cee 0x155483287790d9a 0xac400882d900f2 0x1e546dd82ad1012))) (q (q (w 0x5f40eec00f01de 0x5f40c9839482fb 0x4407780790aaa 0x6dc052417d801e) (w 0x440be809305b2 0x2940c980bc814b 0x296c73e8ab0814b 0x3c00880ef00f2)) (q (w 0x2741918180817b 0x164c5188569027a 0x5f600885130f2a 0x272c3da8e7b0335) (w 0x1cc4396888707da 0x1de433080c71702 0x3bc08a80791a5e 0x2f240078011014a)))) (q (q (q (w 0x29405e817d006a 0x15a40d08a4882fb 0x5f42b885890f3e 0x2f400885130f2a) (w 0x5f62c48b80817b 0x290c0c0ce7d14c5 0x2940778115017a 0x6141b68a4e817b)) (q (w 0x440778079017a 0x6dc5e440bd801e 0xafc1b98d2f0126 0x6cc3768795195e) (w 0x4405280ef017a 0xafc1b98d75001e 0x1e5405e81b3195e 0x4405280ef0dda))) (q (q (w 0x9d40354093801e 0x3c5e386610186 0x2f608f8eae80d7 0x1df403581f120be) (w 0x64e3ca80110a26 0x1df40358d451a5e 0x144c3ca80a50126 0x3c00880ef00f2)) (q (w 0xd0c6bf8c268127 0x3c3008bb50de6 0x40841398c72814b 0x35fa052c00f014a) (w 0x1d5c3888c270de6 0x29436682510cee 0x2ba2052c7950ade 0x95c5f18c8d0e92))))) (q (q (q (q (w 0x53c42480cf0136 0x144c052811902ae 0x2cb41c140a58ef2 0xb0444b8025029f) (w 0x2f9c52b8c6718d2 0x1cc439680a507da 0xf041028b810c0e 0x4a40db8fdd1342)) (q (w 0xb64831906503ba 0x3bc03c87050aaa 0x1d9404980111972 0x19ac1c140a5801e) (w 0x319c6348c75004a 0x2cb43d087310e5a 0x78c1608a57112e 0x47c30083ed006a))) (q (q (w 0x1d3c38889390782 0x2cc40ac8b1b20be 0x45413c8bc70d1a 0x1e543b280a50dda) (w 0x32e407780790e0a 0x23400780110126 0xb441a540938126 0xd5c37987f50f6e)) (q (w 0x29400780be814b 0x3bc04988070b22 0x3c00885130f2a 0x2963bc83248127) (w 0xca05fcd2b0125 0x31fc049401d803a 0x3c00880bf00f2 0x1e635680928067)))) (q (q (q (w 0x26c08180a51315 0x164c2b48e6f027a 0x144c3ca807912ca 0x292204dc0930022) (w 0x47c03c80ef9792 0x1774605409b8136 0x395c29a8d9f0f6a 0x1444e486cd14be)) (q (w 0xdf480887790cc2 0x24c00885131316 0x26844c68cf1001e 0x32e405f807912ca) (w 0xcc04980110136 0x2fe03c8aa48137 0x6dc757409b8136 0x42c0a8898a82af))) (q (q (w 0x164c2b48e6f027a 0x24c00885130f2a 0x26c03c8a4902ae 0x12c467840338066) (w 0x2fc04d80330126 0x24c0378d2a8067 0x2b2019c00f0066 0x1be00885710b26)) (q (w 0x4452d8bf30a19 0xcc3168627002e 0x14fc2318c9280f3 0x443ba8bf30bda) (w 0x24c73e8ae08127 0x1874008851300f2 0xcc3168627002e 0x276081809c8137))))))) (q (q (q (q (q (q (w 0x1e2037c06f0135 0x1874037811f1792 0x1fac53e406f8066 0x1d5c1a18c6f03fa) (w 0x10942ad855d184e 0x18b431380170bda 0x309a04dc00f0eea 0x224c07b86fd021e)) (q (w 0x9e404d85431cee 0x17b421282d320e6 0x44289877517e6 0xcc3168627002e) (w 0xb4c037409b801e 0x2fe73d86e6815b 0x1d0408484790189 0x39c4346855b08fa))) (q (q (w 0x17bc64b82790dda 0x1a9c58380ad050a 0x189c00b87950022 0x2b842c487df0c5a) (w 0xcc30e806f0136 0x2c1c08a8554815b 0x26c0568a730d4e 0x2fc649406f80de)) (q (w 0xfdc5178161019e 0x5c2f68bf30246 0x187408f862d0c4e 0x1f7404dc0110066) (w 0x2fcc318861d006a 0xcc3168627002e 0x1e459e812f0022 0x2fcc16d85ed035a)))) (q (q (q (w 0xcc3168627002e 0xd646a240358022 0x4401a86a7160e 0xcc3168627002e) (w 0xd6037808d00de 0x18741fe8e7d0a1d 0x5a401d406f8066 0x61475740799a5e)) (q (w 0x18b400b80791cfa 0x44019861d0c4e 0x2722037c03500de 0x198473d867b04a2) (w 0x4464990110ef2 0x144c83980ad801e 0xcc037862d0c4e 0x5a482f40bf8022))) (q (q (w 0x5c00882d30252 0x1bc019862d0c4e 0x1b2c29a40c5817e 0x5c008828320ca) (w 0x3de019862d0c4e 0x1fbc20f82d1198d 0x3dc3ab8c650fe6 0xcc3168627002e)) (q (w 0x38207bc00f04ee 0x59c0b280d30242 0x276c36340d383da 0x21344288b2d1136) (w 0x123c43680d311e2 0xd04351864b0c12 0x7b43af85890782 0x384c1fd81c881a7))))) (q (q (q (q (w 0x2cb452b8da113b6 0x7b447188dd113a 0x2a2c0b48a8681c3 0x1cb407080d2821f) (w 0x34e35185891702 0x43c06988231fb9 0x5c256869b0d46 0x5a44dd40d38e0a)) (q (w 0x314069869b166e 0x5c31885f90022 0xd4019862d0c4e 0x152c03783650502) (w 0x5a456b40c5817e 0x4406282d90d46 0x18b431380170c3a 0x1bc15b80bf0066))) (q (q (w 0x164c082883e80df 0x143205fc77d0a26 0x1bc01a808d1d5e 0x64c83240c58b12) (w 0x5c1ac861d1a5e 0x44019862d0c4e 0x1bc062803501a7 0x293a062c06f011a)) (q (w 0x3140c28eaf011a 0xcc03780350c3a 0x1cfc42d83ce806b 0x150441f80270982) (w 0x3c40480ff0436 0x9e2f780ff01c6 0x2ac2037c6ad0069 0x24c55840c59966)))) (q (q (q (w 0x189c00b80110a26 0x24e03780330c5a 0xa9a070c2af035d 0x1de41fe883f019e) (w 0x324c83980ad0782 0x1d9400b801114c6 0x144c07085710126 0xcc31686270022)) (q (w 0xcc3ef8ddf00de 0x158c72a409380de 0x1d0425c84c102fe 0x42407f883f0a82) (w 0x189c00b85130bde 0x3c37685930c5a 0x38e1f98aa881c3 0x5c1698eaf00f1))) (q (q (w 0x44019862d0c4e 0x3ec07b8078821f 0x95c06780f3054e 0x144c3bc82ef107e) (w 0x1bc53183c10eca 0x189c00b8593021e 0x3ee00880330c5a 0x29bc44b866b0f89)) (q (w 0x345c1998dd30b92 0xb4c07080791a7e 0x298c3189065154e 0x18b4313801700de) (w 0x377a03cc0110066 0xcc3ef807901f6 0x2fcc558896500de 0x189c00b80110126)))))) (q (q (q (q (q (w 0x1e603780330c5a 0x1e603c806f1f99 0x24e67881691315 0x5c00880e19a56) (w 0x3ee019862d0c4e 0x45c2aa407980f2 0x43e40480330c5a 0x1344c381e71355)) (q (w 0x377c0f98a62809b 0x26340138d2a822f 0x1e543ef8ddf03ce 0x5c2c9806f0a26) (w 0x44019862d0c4e 0x1e408b8fcd12ca 0x9e03780330fbe 0x4401380bf12c9))) (q (q (w 0xcc3168627002e 0x26c0de402780de 0x144c83980ad1492 0x187408f86270c5a) (w 0xcc3ef8ddf0022 0x9e4738407980de 0x2fcc0de80e30137 0x189c00b855b00f2)) (q (w 0x4430e811f0c5a 0x2fe0378033004e 0x396c085874108f1 0x1bb413c85ef0212) (w 0x268407180f7131a 0x1e45f98ab1037a 0x189c00b8a63017e 0x187408f806f0c5a)))) (q (q (q (w 0x3ec01380110066 0x41cc05680ee817f 0x1bc313862d0a26 0xcc30e8027023e) (w 0xec471840ad8022 0x94425d83930eae 0x38f44c683cf0a6a 0x1bd473d86cb05de)) (q (w 0x43c66390651342 0x2fcc40482b1022a 0x189c00b8011015a 0x9c03780330c5a) (w 0x2b607d800f017e 0x2fe3ef81ed1bbd 0x1e45f9808d0379 0x47c3168627002e))) (q (q (w 0x9c05f80ad0c3a 0x1e603780110066 0x41cc64982551181 0x18e406940e38efa) (w 0xb6c55880e30e0a 0x189c00b807914c6 0x9c05f80ad0c5a 0x384008803300de)) (q (w 0x18b431380170022 0x18740378aa50066 0x93407540278066 0x297416989788067) (w 0x1e6694806f804e 0x1be03787811d3d 0x2b63c08b0f1701 0x1b241ba83531c15))))) (q (q (q (q (w 0x1e6433081a90ee6 0x34bc1fe803b14b6 0xdd470540bf801e 0x36f40d487730d92) (w 0xb2c5998b0b0cc2 0x2fc4b9800f176e 0x2fe03780270b06 0x34e0138c791701)) (q (w 0xadc53a40e1961e 0x3ae04580e3804e 0x2fc070897301c5 0x1d9403c406f80de) (w 0x1cc43978e8280f3 0x25cc4cf8b81077e 0xc7203cc02700f2 0x3c5218a5b1b1a))) (q (q (w 0x1bc03c8b8c817f 0x1a9c05f40e1961e 0x34bc1fe803b02b6 0x1e407080eb1492) (w 0x1be587863b00de 0x1dcc36490231dad 0x1ba03cd0650aaa 0x2b12037cb0f1792)) (q (w 0x2c3c03780270a46 0x2fe19a8c3480df 0x3332070c2e50d65 0x38e1df81c703d2) (w 0x2d02075c07b1241 0x95c03040ef8c5e 0x3ee3c4843681ef 0x2fbc40681b106bd)))) (q (q (q (w 0x2d3c5ce41098462 0x4560228074821f 0x5a08bc0730399 0x20344f88067045e) (w 0x3b2c191810a8243 0x3b2a091c5130f32 0x186c5dc412f8f32 0x13940b741578c2a)) (q (w 0x5663cc84770d16 0x88a0adc81306bd 0x3bca0b0c5951026 0x5a0b3c76b183e) (w 0xafa0b4c5ef0bba 0x3c5c9416f801e 0x616007849e82ff 0x3a520c9c00f1be5))) (q (q (w 0x3c7d6419b801e 0x6be00785b28343 0x3020a9c00f02a5 0x3c1d240c1801e) (w 0x6ce00783608363 0x3c2034c00f00d1 0x3c14b40f1801e 0x726007827c837b)) (q (w 0xba0a2c00f0289 0x3c168402f801e 0x77600782ec839b 0x6620f1c00f0639) (w 0x55c090400f801e 0x2a20ccc5910bc6 0x79e2f58109101a 0x22052c1030149))))))))) (q (q (q (q (q (q (q (q (w 0x2619980d701ce 0x1922032c6ef00c9 0x10458040e78c16 0x11dc30d832a83d3) (w 0x4c41b541ed8f32 0x318448d888b1f42 0xf041fb83330f1a 0x55c2f080168263)) (q (w 0x101407341f38c36 0x2e44462840681cf 0x32e20fec2131292 0xefc0e3420783e6) (w 0x1fe330807e8413 0x2cc414c874f18bd 0xb5c1f542198d1a 0x24545e98a250f72))) (q (q (w 0x318415a87c08437 0x9e40d042238f4a 0x20a417487e68343 0x35c02087ad169e) (w 0x3ec44a824b0492 0xfc0718ff5079a 0xccc0ff83bf0412 0x27201fc76f07f2)) (q (w 0x25604a809d81e6 0x27f206bc4ff1451 0xaf40398ed1012a 0x29a04ac2130b2e) (w 0xb340408ca30086 0x10e0df8663190a 0x150a040c1e50389 0x1a42a140a786de)))) (q (q (q (w 0x343bc81450bee 0x126c25284e708e6 0x87c290821d032e 0x1a607f88b10b2e) (w 0x38e21a8ba71739 0x16a079c1fb07cd 0x31b42d641458aee 0x3aa0dfc4e10de6)) (q (w 0x3ae5e583c10f4a 0x17a0e2c58900b5 0x17e1b2800503f2 0x144378b010329) (w 0x6ec580419586ca 0x87e61e8af683f3 0x8be4ce80211321 0x90422881f5002d))) (q (q (w 0x299a0fac7730cc2 0xe456142398546 0x8e611c8ad28073 0x16343b280270195) (w 0x39ac56840cb8d4e 0x1a9c2c687650196 0x3b4c0d7815e8197 0x32820afc79d1b5e)) (q (w 0x1bc55a40cb8196 0x9c52e41af956e 0x9c565423d949a 0x1ecc0e6424595f2) (w 0x381431e8e290e46 0x36bc2f18ed30332 0x7361cc8775101a 0x164430f8df50245))))) (q (q (q (q (w 0x20340d480a88493 0x92e30a80168153 0x93659985ab1059 0x3b842d284df13d5) (w 0x9c3d788011592 0xd4569424d849a 0x1bc57140359616 0x9342908011166a)) (q (w 0x2b4a01ac6a3006a 0x2cca126cb0b004e 0xe640e680270152 0x34a41228035049a) (w 0x2a0c2c680cb0eca 0xbaa01ac6ad0b1a 0x93644f85a3092e 0x11c409820d06bd))) (q (q (w 0x52c0d0420d8c76 0x3d20a5c3730646 0x3d63b287a9056a 0x270212bc58d0a45) (w 0x299a131c9b5004e 0x8f2133ca75004e 0x99c2c682b71792 0x2f22133c2570d5a)) (q (w 0x9c59942738b1a 0x26c213821884ef 0x52c13b8ad50dda 0x9cc11e879b04f2) (w 0x26e1228583035e 0x52e563802715c5 0x944130409b8136 0x55456281a11666)))) (q (q (q (w 0x2b54139823d10e2 0x26e122809b001e 0x8f4351807f1591 0x2b5475787930dda) (w 0x316473d407f8b1a 0xdcc3bc867b02de 0xd4c0638ac50b56 0x2f7a0aac7990cc2)) (q (w 0x1cc43978c25091a 0x39413087a10486 0x3abc599823d02aa 0x98c0f5807f004e) (w 0x9142c687650136 0x1e1c00e407f8782 0x1ab403f401d8eca 0x95c01a80cb04ce))) (q (q (w 0x10e0418042806b 0xd62c68a830069 0x1fe2c885e30241 0x26e409822106bd) (w 0x29ca042c08514b5 0x1a6c01a41558b8e 0x377427788a6806b 0x25e20d0c4f1111e)) (q (w 0xd44b480270a46 0x39ec65d823a835f 0x1de4179815702de 0x714289831f06e6) (w 0x19841a981af0236 0x1e64065905f018e 0xd601a896f12d2 0xef43b2864513ed)))))) (q (q (q (q (q (w 0xd43c28f508197 0x31c57e40358d36 0x297c00d817a8237 0x198441686c90ee6) (w 0x520bdc80d018e 0x6fc0b640158bda 0x201c2d284fb194e 0xd6356803482db)) (q (w 0x2ada0d7c239158d 0x7e462840398072 0x28405141bf87f2 0x6bc01c80471562) (w 0x162c02d8587006a 0x298c15b8a488073 0x2b440138b088143 0x19841208e7a8147))) (q (q (w 0x6be3ba8daf0f32 0x22ec30f82bd0455 0x203403f810906be 0x1fe2898c9303a2) (w 0x2bec03f815f035d 0x10c42b8814d0a26 0x16c01c8aa91562 0x2acc01a85230b16)) (q (w 0xd45518035004e 0x5ec6954039a15a 0x1e842c5805b1316 0xe455487870eca) (w 0x57c4c54109806a 0x16c01a814d1492 0x42401c85230b16 0x2ac401380351566)))) (q (q (q (w 0x11d410f4039806a 0x64401cc0350072 0x2a8c5fe8aa08213 0x298c17a8aa48323) (w 0x1fe0cc807e835f 0x15c402d8aaf1542 0x6bc21887831702 0xe434c80350212)) (q (w 0x1fe2c8807e835f 0x263455381e7155d 0x6be4b981ae83a3 0x2f44856816b15a1) (w 0x1a5c34c81af1766 0x2a9a084c0390212 0x57e5508a4902be 0x4220d7c3171545))) (q (q (w 0x2aca084c0390d3a 0x39b40d781e7804e 0xe43c180350212 0xe401a8ab08073) (w 0x162c084c0b50073 0x79e0f38aa283f3 0x7e60fc8219806a 0x7e2110c0111589)) (q (w 0x79a0fcc0391712 0x652084c0350212 0x2a9a0cac0010006 0x2a8c55089b10492) (w 0x7e402d8aa90d42 0x424115c0350b0e 0x1444001811c8473 0x22a411a88650e76))))) (q (q (q (q (w 0xe35788ed11d6 0x1cec48081950499 0x199c43a886f0556 0x340c20080030d8a) (w 0x17045928b4f0406 0x59c43c8837096e 0x1d941e586051982 0xccc3d2878114ee)) (q (w 0x2a8c1068aa08007 0x7e402d8587006a 0x47400180a0823b 0x4242c38239155e) (w 0xd40fc81e70072 0x4741158aae8007 0xd400180dd0212 0x2a8404d898c8007))) (q (q (w 0x204c10b409b94c6 0x4265318aa11362 0x47602d8aa30b0e 0x2abc08e80b503cd) (w 0xe401a80030d32 0x23c524400383f2 0x47655280b594c6 0xd455590ad0005)) (q (w 0x227c00080328007 0x21bc1198861115e 0xdc407a86a110ea 0x2cb449386c312e6) (w 0x222c306861117aa 0x166c5238201110a 0x1e043b28333080a 0x7e401c80a10f4a)))) (q (q (q (w 0x601a8a770006 0x25cc02d809b1545 0x1d9420282010f42 0x455780a10f02) (w 0xc0fc8039006a 0xce3c083368003 0x101410089730135 0x2865578aa3016a)) (q (w 0xd400086990066 0x86400181f90072 0x685680351556 0x2cb430686110445) (w 0xffc44b86b101f6 0x1d940f58573042a 0x1e0406e80e50782 0x305c00b40038f4a))) (q (q (w 0xfa4107821b0af6 0x187c2c881530f32 0x2aa44d8898d1542 0xce06780351546) (w 0x29dc019800303cd 0x7e401c87bd006a 0x39485680010862 0x13ec235403381ba)) (q (w 0x144c32b8543102a 0x164478c820f0bca 0x26c44c68aa10c3e 0x1ef43ef80031546) (w 0x421881f90072 0xcc34080dd019e 0xd485680e514ee 0xce856803503ce))))))) (q (q (q (q (q (q (w 0xcc02d8e650295 0xce85681f90072 0x161c5968a770445 0x225c358860d0c22) (w 0x15cc10a8bff0a46 0x3e3a05ac3c10eca 0x292440a8ccd0a0e 0x187c43885e50cae)) (q (w 0x2a842c88f19041e 0x2d455189b1131a 0xf0421887bd0eca 0xa8206ec08b0fbe) (w 0x2cb41a682c90cd6 0x2fc3068b4f17aa 0x2db444a8897096e 0x15cc10a83ff17fe))) (q (q (w 0x1e943c083c10eca 0x21c452440bf83ee 0x2fc55189b11542 0x29dc06e81f7199a) (w 0xf040fc80350eca 0x485680330116 0xe40fc83490072 0x601a90ad03ce)) (q (w 0x242426a80970445 0x246c4938b9d112e 0x741fc807b01d6 0x14843d287810eca) (w 0x2fc05a401d8782 0x292443889b10006 0x1a945538779003a 0x16445558a770c76)))) (q (q (q (w 0x34aa001caa30a26 0x28200ec5210212 0xc551801d0d52 0x601a80390002) (w 0x4001c9731541 0x47c7324001806a 0xe464880390002 0x1d94753803503ce)) (q (w 0x2cb416481d68003 0x16fc293861117aa 0x2db407d8897096e 0x1e043b28f4518ea) (w 0x259200ec3ff0f4a 0x492000c0350002 0xb4c000403397fa 0xdec1638ad2806b))) (q (q (w 0x271c498809a8073 0x20dc0dd882104e2 0x30ec493889d1116 0x66c49f85f9162a) (w 0x1c403980b9027a 0xccc0ae80df06ee 0x101400085950f0e 0x233443288cf0f4a)) (q (w 0x26e15e8ed08117 0x2c6a050c1ef0ecd 0x24fc05080b585fe 0x2a9c64980010136) (w 0x22c2c787a08143 0x150c3a0824f0142 0x5743b28aa7177a 0x2bec29087871926))))) (q (q (q (q (w 0x2ccc3cc8b99166e 0x351401a8d2f004e 0x144c518809d0462 0x22e35b80010b2a) (w 0xf0468b816114d5 0x28664980010796 0x2cb40dd83c909a1 0x249c490888b106e)) (q (w 0x4f40cd85f9162a 0x1d941bb80710172 0xccc000815d01be 0x345a038c7a50f0e) (w 0x5cc4cc81df07ce 0xb0c0a740b98002 0x4640e78dd7110a 0xaa41a780250172))) (q (q (w 0x1e94199876508a6 0xbfc53540b995ce 0x1a8c05080710172 0x8c42028d450116) (w 0x2bec5cc809d166e 0xd469785131462 0x16540138b330f32 0x244a045c6b70002)) (q (w 0x3643e181310cd2 0x3abc1a785250a4e 0xfe422983c10552 0x5840de8b1b166e) (w 0x1e942d78d17043a 0x40ae80df0eca 0x34bc3c383331926 0x9a2050c0271666)))) (q (q (q (w 0x24fc38c830103de 0x140436788bb0bf2 0x6c00b8717044a 0x42ca880d00ce) (w 0xc040ef82688173 0x22ec2fc865d0e32 0x5c09085010d9e 0x19c1fc80650036)) (q (w 0x3514188880d1636 0x16540458d330142 0xd46978c930002 0x35d435b80271666) (w 0x2ec0cf4065a0ca 0x80c0658c510376 0x246c489889d1116 0x90c64586c117ae))) (q (q (w 0xf04229834f06a2 0x57406f876507f2 0x1e9419986650002 0x28617f80008117) (w 0x13ec05fc1dd1dc1 0x169440382f90276 0x284533808b15aa 0x336c01c8831159a)) (q (w 0x1d941bd8ad1149a 0xd1a01cc03500ca 0x28c404e810b0ad6 0xc8c1b9851302de) (w 0xd4c06385950ef2 0x34a06ec7990cc2 0x34e5258a490b0a 0x84c6fa837702e5)))))) (q (q (q (q (q (w 0x39600085950286 0xf04000806d00e1 0x3b432d407187f2 0x26cc4a080f303de) (w 0x3ae000815d157a 0x149c06c81311361 0x1c404d80eb0b0a 0x311c06780e5049e)) (q (w 0xfe42298eaf06a2 0x57406f87650782 0xccc00085950f32 0x299403e8a6280e3) (w 0x9c17f8c7900e2 0x1f456240718002 0x374069807103ce 0x19843328001018e))) (q (q (w 0x18540f94071804e 0x2b02069c3230372 0x296455780d300fa 0x1c6000807101cb) (w 0x1c4075c05b0675 0x1c601a803900ca 0x296c558807d1585 0x39400080dd0152)) (q (w 0xe403880eb0002 0x3c9201cc065006a 0x221406581bb0176 0x114c03d8351112e) (w 0x37c3b283f90782 0x1e94199800102ba 0x29b4113815a80e3 0x19943bc851300e2)))) (q (q (q (w 0x1c6000859515e2 0x2aa4038807d1575 0x2aec2c2852280e3 0x2aa40388af70332) (w 0x9145658af514a6 0xd4032803915b2 0x1c2c45681be8073 0x40545928b4f060e)) (q (w 0x3a41df8879061a 0xe2032c7651ec2 0x3640984071834e 0x1d942968eaf0a4e) (w 0x1ee000815d01be 0x2ebc078829f02e5 0xbdc00b847d1c2e 0x7d4556865503da))) (q (q (w 0x1ec55887730482 0x34410e81bd120a 0x1984350843100ca 0x2aac01382cb0f32) (w 0x2a940698aa107fa 0x19635380010e0a 0x1c403282ff14c5 0x1a9c5be803519be)) (q (w 0x1c1483980010072 0x188405f40398072 0xb4c697406589f6 0xb8409a40718002) (w 0x2aac3358e131236 0x3abc6238579154e 0x1d943d283c108a6 0x401c815d01be))))) (q (q (q (q (w 0xe40108d4507f2 0x21cc1b4818e80f7 0x2cdc03ec2271026 0x28ac00085971636) (w 0xcc403d80a114e6 0x323c01c802100e2 0x337c01c8bfd1a66 0x3e0078b3280f7)) (q (w 0x201c4b081df06b9 0x2cdc599823f13f6 0x165c010800f1a8a 0x1c40008bfd0442) (w 0x324c01c833100f6 0x1ee14e81b4801f 0x3e00780b50001 0x1e143b28d711491))) (q (q (w 0x22c5468aaa8153 0x2d46b88ab0816b 0x1e143b280350152 0x2a600780390042) (w 0x1d940508d7114c5 0x2a605480390f0a 0x12640380650091 0x1963c2876515b6)) (q (w 0x2a403282d307f9 0x401c800f0662 0x1d946b88aae816b 0x76a05dc0650f0a) (w 0x1a4432b8fb10fda 0x27c13d8ef5177a 0x84c2cb80ff013a 0x1ea05fc6250f26)))) (q (q (q (w 0x2acc05f817300da 0x2ea036c2130b2e 0xcc400780a90d4e 0x4e4036407b8072) (w 0x311c121823680db 0x77c0678bd50bca 0x8fc65f8885131a 0x1b44d88b470266)) (q (w 0x152c3b283c100f6 0xc8c3bc80210cc2 0x2a403284310b2e 0xe40008331001e) (w 0x840328c87016a 0x2a401c8331001e 0x1240508a7480cb 0x2a403282ff1fc2))) (q (q (w 0x3c01c80010662 0x19654487a0801f 0x3c032406d8eca 0x3e01c87850eca) (w 0x1e143b28d711551 0x2caa007c039001e 0xd411e40658f02 0x30441f8e66806b)) (q (w 0x28c416981b1013a 0x1942c985130ce2 0x1de41918661006a 0x1a04007800100e2) (w 0x1a04007876519ea 0x1a045e0800e806b 0x1940be81e680cb 0xd43c38681001e)))))))) (q (q (q (q (q (w 0xd3c058835080cb 0x1c6000815d0eca 0x1ee2c98513179d 0x1ea054cbc90069) (w 0xfc1e685f90232 0x2aac659898d03fe 0x16246688ab1154e 0x40ae80df0152)) (q (w 0xfe43c38681001e 0x28ca01fc03500ca 0x2a9c3b3866b0c82 0x114c1a78b810b12) (w 0x3c3b2803f0782 0xfe43c383330d02 0x150a01fc03500ca 0x19c4558809d002a))) (q (q (w 0x2aac289808b1462 0x2a42b8858919a2 0x401f87790cc2 0x19401a8681001e) (w 0x1045928008806b 0xf346148ccd112a 0x7fc1df87ab0412 0x40ae80df0eca)) (q (w 0x261fc87870666 0xd43408181001d 0x401a8b8b0142 0x440c58b80806b) (w 0x1a04007863b1626 0x3c01a806f006a 0x138c7e740358d02 0x165c109892d1606)))) (q (q (q (w 0x138c73d403f900e 0x77c06788b10b3e 0x4cc11f8cbf131a 0x1de4403803f1362) (w 0x2ac41e0906520e6 0x2f242bc8a631566 0x44e8837b0b2e 0x28401080350eca)) (q (w 0x91434d81e6807f 0x201fc035007e 0xfe01f8035070e 0x32a41bb813902e5) (w 0x165c07f85e50bee 0x19600082130ef2 0x4fc04c828901ed 0x25404d82bd0272))) (q (q (w 0x2634079893f00e6 0x1a6c55589b100ca 0x4515906520e6 0xec0078fdb006a) (w 0xfc01a8b8906f6 0xbfc01080350aaa 0x3e00082d30002 0x3c01fc0350b79)) (q (w 0x1ee34189ac801f 0x3c01a8b1700d9 0x6941458c22801f 0xf0419987a50eca) (w 0x3e007803e80db 0x181a01fc06703f9 0xd4000806f018a 0x152c004869b001e))))) (q (q (q (q (w 0x32cc0374067801e 0x240338af7132e 0x3c2a580350002 0x2ac40e88aa480cf) (w 0xe434c869b0d2e 0x1be007854b00ce 0x3a40128d0d0b1d 0x319c137812d199a)) (q (w 0x148c5068ed903ca 0x37c3b2806f077e 0x9c5bc800102ba 0x1a6c1fc8333006a) (w 0x3c2a580670072 0x26c4406803e804b 0x945589073154a 0x19c01c869b16fa))) (q (q (w 0x3c2a580350002 0xd47ee80350076 0x2e744868070804b 0xf0413786830a3a) (w 0x2aa201fc3f90666 0x2401f8b810b12 0x5743b2803d0c7e 0x9c5bc854b0002)) (q (w 0xf60128035001e 0xfe28980ff0b41 0x16e462e824b00b9 0x1cc283811700da) (w 0xc0400e81ef127e 0xfc55080071792 0x181c8398aa5043a 0xd40ae80df20ca)))) (q (q (q (w 0x2df434c86970782 0x3c2a580390d36 0x1a0c08740078002 0x1c1e18a0d112a) (w 0xf0401a802716f2 0x3c2a5803907f2 0x172c2df8d02800f 0xddc09b806d124e)) (q (w 0x37c03281791542 0xfe40138b7902ba 0x754555854b0072 0x84c01a894906b6) (w 0x26c40a18aa50c3e 0x24fa01fc00f0002 0x16bc0798aa1012a 0xd6c216803f0c0e))) (q (q (w 0x25240a182130c3e 0x41cc5528aab1362 0x1a6c136800720ca 0x401e80390d2e) (w 0x3c013854b006a 0xd401d80250f4a 0xd45db80351fba 0x417f800f004e)) (w 0x3c00105a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,116556755959833),(2,1491011),(3,434216),(4,38386973828460081723121693),(6,4462669919949759019669971574923397),(8,2089172),(9,127008962437172),(10,139103053717710),(11,14631420108),(12,66498484090637877402304657),(13,139103322218702),(14,1416267479901375441047456287040064905141288991),(16,16980287575),(17,5679748155003158620277343967625221),(19,2089175),(20,9002984003701568512133),(21,1031448573777092741),(22,123153624596567),(23,5132058763326553974796694338666568),(25,83571205922840),(29,15436529718),(33,2810193378061855516080963661631723765637455925),(34,1108012517093875847),(35,68010010412646866776227865),(36,1148550411634647265),(37,139646433173529),(38,864778000343506977),(39,38386973855494324541980703),(40,1148550411634647175),(42,8389320729),(43,819690320177823768),(44,84628054328765230532993031),(45,15033172057),(47,71282427402458385473192517928743018516),(48,792724804889280552),(52,4564086918821886085068492597567633),(53,5172623589183871732795129205260328),(58,648593671881523241),(59,74357940935341591244529716),(60,8892366592401195958396),(61,115457101795687592161108007),(62,72846082639509207527973017),(63,626470505961037424706790293544),(64,38388006850631809420746781),(66,117659959001142),(67,1008892088639037473),(68,1135024768069656664),(70,12281348136),(71,1013416031312281672),(73,1085487371259584553),(75,11806208975238779346969),(78,117108257235078),(79,8301967165713808564359),(81,131949851967574),(82,8449581681490282094725),(83,73752592536779443186270356),(85,572010482681241625),(86,116556756164661),(87,9445872508951535780004),(91,10268254260),(92,344405802881437282918490396258014721384479),(94,123153691369497),(96,69823915677937673894011027),(97,1085494519158644788),(99,1085494519158989007),(100,14362001449),(102,42208100642531451327933982405200871571),(106,10201391128),(107,4888573283318027548572236979077265),(111,548888),(112,33854018585804027250221100),(113,314474553264276580078841200688),(115,314466089824173472353328816150),(119,8449613206687674048671),(120,923324245542609030),(124,117107988783156),(125,314473646569839811512922243104),(126,86321931657268),(128,4381475898375874837300597534793769),(130,117108257234996),(131,959370085729984564),(133,9798992004),(134,117107988668468),(136,5192923329040936266926642786893864),(137,130857387475110),(138,74357461319954437875204137),(141,76473450461726245939503317),(142,504455939655991350),(143,15033114649),(145,571997517344341384279232757800),(148,15436283928),(151,8523395679382683246727),(162,123151275712537),(166,14228324441),(168,8449577176787116400692),(169,8523395679932774604932),(170,963875881695739968),(171,8449622218285445210325),(172,8523413693781193121945),(175,76472860093787365702172726),(176,8892344071654615523481),(177,10330568524683177787400),(180,121510330744989),(181,9335137994716412035158),(182,77077913371533560996610089),(183,12483674284),(184,1139535514053419196),(186,7919542345),(187,138552693145688),(189,626470506182461410584700559401),(191,139100905914420),(193,14227767337),(194,77380587633869974691758132),(195,8302025743848468373649),(196,1139534415144869961),(197,17047404663),(198,74357424381469331945603206),(200,14363033672),(201,8523395679932774531204),(204,9335137994716412043477),(206,11474446831479062798391),(208,67299307009260661545515546560117866525),(209,65289927075298133866061957),(212,9335137995816192155860),(213,68724376133657),(214,990910129816936500),(215,139102582898760),(217,132503634845841),(219,10201342041),(224,7859159749997756579892),(225,9076838540038265430056),(226,15033114697),(227,96718751479049958212427805),(228,76473450416678704055296052),(229,10200883224),(230,76473450434695843222724648),(233,72543998803594133030092852),(236,12952436776),(240,116561185243188),(241,77380587593332083373277377),(243,8456421448),(244,262474118076930293647676858391),(248,10268082216),(259,69219305189673620112597145),(264,12013690932),(271,126458199507046),(272,14228111444),(276,8892362087703264919685),(279,963887428715642908),(280,1139534415213011092),(286,100064014549046),(291,314474553042879622396837797929),(295,74357461319993475168714895),(297,8117414155483744403489),(298,125905154768936),(300,5132058767558347808823805551616052),(301,125905692565556),(302,125905155432500),(303,626470506440724837014913581108),(309,255035295425001063863829135382),(312,10847144907794660253702),(314,127005338427432),(317,127004801294376),(321,1040455773166428295),(327,125358688600105),(355,1139543211977130070),(362,73752924623199415415775273),(364,15436873824),(376,139102583955497),(393,1031448572635545640),(394,117661972217909),(396,8449581680390233628820),(401,1040457422299242536),(403,116558702256156),(404,314473646569911869106960072736),(407,9335020892328060756020),(408,15033172055),(412,5906276407),(415,12550823988),(420,123153826160736),(425,9076883578784056729640),(426,1062975419294580776),(433,9002857882567748780084),(435,19647332212727234408218646),(445,15034138720),(450,12282175540),(454,138551418126388),(455,12953264180),(462,589390163516779758046256718972248668733462),(469,314472436869256960633098190880),(483,314474553190408538990240464925),(489,103916399468596),(490,139100906020916),(492,139101174472756),(498,139100905775156),(510,16107618358),(540,11806488200064608370720),(550,1135039063399170237),(563,1031444175261311109),(577,9003096602489420095684),(579,8523653208),(602,9076770979995400216723),(613,1139536606987362356),(628,9076798001594171441305),(633,1026920778518167606),(657,8523546677),(664,8523368657784918950023),(666,8707894651365021622478),(676,68010158000121807321170079),(680,106389051217824415411085329),(681,103367843577020005286076438),(682,16913318012),(693,8449622214436684669076),(719,9002997515050206601364),(727,4612235504314862706717),(763,9003024536647970824339),(769,38388006841624609830600733),(771,15436316700),(777,2150173131189928875084353894891550),(794,131955757334601),(807,9076798003793396162695),(823,8523395679382884892825),(831,567044548113810799563835555912),(839,16107864148),(859,15302574166),(863,1013428127953821748),(877,1135039063399170220),(878,77380550699847784177729733),(900,11437553331234801066031),(921,75566940564456010818404530),(942,314473646569839811512787795999),(957,16443547700),(958,16443416628),(981,4685909879623765975069),(998,4686035998006323879967),(1039,11437553313091718209561),(1046,1139543212379906212),(1054,9445872508951535780027),(1056,3547409),(1063,3449113),(1065,3547417),(1077,1139534415615606868),(1083,314474553190408538990576066592),(1093,3547447),(1094,125354929610782),(1102,3547457),(1112,1013427027301343385),(1124,3514711),(1129,14362026009),(1135,3514721),(1138,38386002167939151762148302034351611929),(1146,9445872508950864920789),(1170,80273342496809),(1174,77379554476576516424859807),(1194,103366404595866019574505497),(1209,8523522073),(1221,1867817),(1228,8301994186211859808392),(1238,14093884496544365289527),(1257,103670074941846170930438166),(1269,1148550411634647238),(1273,4888650045273899197649841059971124),(1274,74357239927539943622254739),(1282,139103522553943),(1291,38388006850631808145678353),(1301,4686035992508094652447),(1302,139102583955528),(1303,1265559877963931670),(1304,8523368657784918974599),(1322,9076784491345179041942),(1341,117108525670452),(1343,138546787024920),(1350,68725315805239),(1357,68725986992183),(1359,1144014365272825887),(1405,8523409190731657134287),(1415,14227873881),(1416,7919566933),(1417,123159665344601),(1420,74357461270451130555687062),(1421,15302393920),(1426,3383607),(1427,117661971980313),(1433,17047519358),(1434,139652339761278),(1437,9076811514592278274198),(1447,3383679),(1449,314474553190408551085539557407),(1452,8744711522236567945300),(1456,990910679572701236),(1467,977365238222061640),(1469,314473646569853337156956200991),(1471,968391031027605556),(1476,8389402711),(1482,69826773704729),(1484,9076811512392851906713),(1488,968361341596360756),(1489,116558433886297),(1490,1396164267157676070),(1501,7919673432),(1502,1013431426489106504),(1505,7785349175),(1512,139103523487844),(1534,712789),(1538,8301958157964865118341),(1539,314473646274561299195126587417),(1542,564567156693471044645457993780),(1544,671075930386694168),(1564,8302025742199402209332),(1567,9335065929424986906676),(1573,1139531116677685405),(1594,309521886338974364513270726688),(1596,17047142519),(1597,138548733771828),(1598,1013430326977044532),(1599,16912449577),(1603,16913399932),(1605,1062976521022120100),(1606,1031448573777313925),(1609,1966308),(1616,16107372568),(1620,8449599696438547423365),(1625,1139528917520195737),(1640,14362091609),(1644,963886876409397334),(1645,14362787959),(1647,1867889),(1656,1884201),(1659,12214255657),(1672,12885426217),(1675,15302098972),(1680,954831846116876313),(1683,1134992872836702269),(1684,8523776088),(1685,1966121),(1687,15302311990),(1692,16913301621),(1706,125358553612376),(1708,11437512784544503373843),(1743,108312969494662),(1750,115457101795695840645996606),(1761,9335151509363249086651),(1768,73752887684684622807072900),(1790,10201276503),(1796,7674638256168252850309),(1835,1099008066954502308),(1841,252559716987521837668862312452),(1842,8523849816),(1847,9076798002144061571207),(1852,68725987008567),(1853,1031444175731146949),(1861,1396180210076278806),(1862,6510272597),(1865,68727396376661),(1872,53332153114679),(1874,16108011593),(1875,7785340953),(1879,8389328951),(1885,64878971461657),(1896,72846082459332233862955144),(1899,1139543212245663908),(1909,9335178530960543547549),(1914,1108016365720846471),(1925,116561924366485),(1935,64878971363401),(1982,9076883578784056729766),(2005,9335137994716412084388),(2030,15436611648),(2060,9445818447612588982447),(2075,125354929102878),(2091,274853518764904977228000968708),(2095,15302066200),(2098,1884388),(2105,1966310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728311 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x79405c801d1561 0x57406f83ff0a46 0x1a007c3bf0002 0x5242ca817300ea) (w 0x14c4678401d8002 0x40a380070a26 0xd65878d28804b 0x26345588cb3161d)) (q (w 0x241238d290073 0x1d9455281e71492 0x1aa4356854b0002 0x2ac2004c0070d3a) (w 0x79c524817b048e 0x246958cf11316 0x1a7435486ad0a96 0x1f3401c4009800e))) (q (q (w 0x43b287ab1a52 0x7201cc54b03ce 0x30142f480f10086 0x1404007898d043a) (w 0x5ec10380171542 0x26c401c8aa51676 0x5243ce86a50d52 0x152c35681e70002)) (q (w 0x19841418d2b018e 0x240038cf11316 0x152c05681e6801f 0x120a00ec0070d5a) (w 0x2e640c9874308ce 0x24c00e8aa50c3e 0x31c0078a55002e 0x1ab46958cf11316)))) (q (q (q (w 0x240a4879d000e 0x34a40f340098002 0x152c3b280090ae2 0x1ab453180070d5a) (w 0x23d429a4009800e 0x203c36481e30b26 0x39ea007c0c70cc2 0x1de408582d50182)) (q (w 0x42c98025014a 0x34ac4c580c70cc2 0x2a9200ec00719e2 0x16bc4c681611536) (w 0x262c0078ab10f4a 0x40048d2b19e2 0x74550854b03ce 0x472012c0070d5a))) (q (q (w 0x7455080251d26 0x79c3c0800f1562 0x1aa46958cf11316 0x152c00484310d5a) (w 0x1f2004c0070002 0x3fc18c400f8b2e 0x1de42cf8e7a803b 0x179427e8068804b)) (q (w 0x2bbc6458af88073 0x1ab400481ae807b 0x2a8a01fc521000e 0x10e00386ad0012) (w 0x1ab401f8b891561 0x26c202ec043000e 0x91c5158a63001e 0x34ac678816d1566))))) (q (q (q (q (w 0xfc558869d0d52 0xdec02180070d5a 0x262c000800900ba 0x74053400f800e) (w 0x26342dc803901fe 0x285c0408b53127e 0xf045bb80430eca 0x3c524808f14c6)) (q (w 0xfc55885210d52 0x34ac0b68ab30ef2 0x2402e837b19e2 0x7600080070d5a) (w 0x9400681870229 0x22c42f289990b3e 0x1de42908b7701fe 0x504678879b0cc2))) (q (q (w 0x26c4109800f1492 0xdec00386ad003a 0x36000800900ba 0xac08583450199) (w 0x2ddc01f8173008a 0x34ac0b687790a42 0x504678879b0cc2 0x26c4109800f1492)) (q (w 0xdec00386ad003a 0x96000800900ba 0x39ec2a487151259 0x27416a809f1dea) (w 0x84c00680250206 0x19843cd801d1362 0xdec3bc8d2b19e2 0x148402e8b770012)))) (q (q (q (w 0x1ab4000800f1492 0x6003898b000e 0x4008818b0629 0x1e0f880018012) (w 0x28c423b84b50215 0x33c400340098f32 0x31ec0d680150012 0x42c9851302a2)) (q (w 0x41f28eea801b 0x148405b81ae801f 0x36000800d18f6 0x5bc00ec00100ed) (w 0x31c1a983131cf6 0x1dec3cc86610186 0x2b4c2aa80258002 0xae6438ab10d5a))) (q (q (w 0x4ac4e985531785 0x4c2aa40398b16 0x25dc01c803f810a 0x4015854b001a) (w 0x1ac28b88e48087 0x27ac3c9877b0646 0x87c356800100a2 0x25dc31d84310d36)) (q (w 0x2c2c015854b001a 0x87a021cab10086 0x21400980518d36 0xac2a58ab10086) (w 0x8ba021cc870002 0x7dc0b781c107a6 0x59413a874d019e 0x1224089868b02c6)))))) (q (q (q (q (q (w 0x232436f895508e2 0x1ca47458889033a 0x87c33080c3172a 0x9542a58ab10d36) (w 0x4ac2be83f9145e 0x400689770056 0x124028405d990e 0x152c0218ae11562)) (q (w 0x10e02e8b0b0056 0x74c13d804500c1 0x1b6c22682cf020e 0x322c3c983130982) (w 0x2c1c34c821f0cc2 0x95402e8b0b0086 0x31fc000802b0a96 0x4015854b007e))) (q (q (w 0xfe00081d88057 0x4015838d14e5 0x25a401281288057 0x340158ca10042) (w 0x17629e81c08087 0x1ea030c00100f2 0x2d3c3d08ba50e4e 0xecc0e38895164a)) (q (w 0x1863c383f900c2 0x263403081d914c5 0x2aa43a78757001e 0x3b5c08f8aa506aa) (w 0x9540cc86c9004a 0xac01081e70086 0x1e6483940618002 0x41c3e3873280cb)))) (q (q (q (w 0x3bc09180678422 0x1e643308c8b0cf6 0x2a9405589b120e6 0x79c28982550ef6) (w 0xba034c0010042 0x164407c815700ca 0x1a431d82310bc6 0x10c01580610002)) (q (w 0x402e87da805f 0x21a402c827080bb 0x213c46f81a1174a 0xb6434d84cb164a) (w 0x225444c889b0c0e 0x141fc8087086e 0x3f74000858d06ca 0xecc00780250332))) (q (q (w 0x1741ec817f05be 0xd5476b874f0eae 0x43bd82550d92 0x3c34d803c801f) (w 0x9c12a86650d92 0x4033400f8002 0xf40e181d2807b 0x3a943cc86611916)) (q (w 0x3c000851304aa 0x10c015800d005e 0x3e000808c801b 0xff2017c0250076) (w 0x36006802f001e 0x142017c02b145a 0xac0068255105a 0xbc31a8001005e))))) (q (q (q (q (w 0x36006802b0042 0x1e6408d82591059 0x34ac67880010d92 0x32017c00d0056) (w 0x36015802f05e2 0x3eaa015c7991631 0x20f2017c00104aa 0x25a201ec00107aa)) (q (w 0x4a2021c00103e2 0x32840218025000e 0x37f47574051800e 0x1460288007001a) (w 0x42c06080091cf5 0x2dfc2c985131462 0x324678800102a2 0x2e24006400980a2))) (q (q (w 0x30e43a58ef480b3 0x17dc2f28ca9124a 0x33c433085970ef6 0x35c49f405d8002) (w 0x21dc1e381fb0602 0x84c31186550b72 0x263469380811362 0x33c437780c300ba)) (q (w 0x5c3de84fb0d5a 0x165c082856b18fa 0x34ac000800d0ebe 0x2468880590662) (w 0x2602881cb00a2 0x24000838f0395 0x1ab40f3400980a2 0x24003805900a3)))) (q (q (q (w 0x34ac0b68cf080b3 0x2a34028854b1566 0x3402880590662 0x323202cc0070012) (w 0x259202ec00104ba 0x9c4b4800d151a 0x2602c800912f2 0x16600480bd0019)) (q (w 0x22543098b25103d 0x1b942e085cf0d06 0x301c43b809701f6 0x2aa44c68d2703ee) (w 0x9435f87a507f2 0x1ef455181e71556 0x343af8365000a 0x96000863b0f0e))) (q (q (w 0x94030c03f14c5 0x2402c81ab155e 0x15f47574025801a 0x24006802500cb) (w 0x31d43838c06804b 0x1ef41fc8d2703ee 0x1844c687a50ebe 0x3455181e70d7e)) (q (w 0x11c53340618002 0x1943538060808f 0x240068059004a 0x2d843278924804b) (w 0x1e645de867f02ae 0x47c4698513018e 0x198402e85710b1a 0x346788eaf0002))))))) (q (q (q (q (q (q (w 0x1afc55140599a56 0x176000898d154a 0x2600480590049 0x3c012c00712b9) (w 0x29241c2896480b3 0x18602c86ad0002 0x182033c0010709 0x163473240618012)) (q (w 0x8f400680611492 0x343af8ea70012 0x33c4007400980c2 0x2600080090026) (w 0xce2006c60b0eb9 0x7c44ae89671746 0x2c42030c0010012 0x5ba034c01118f2))) (q (q (w 0x31e40bb406b9b86 0x24587806d8022 0x1dec72b8cf080df 0x1aa038c0010d92) (w 0x6a412f86f102fe 0x1b24038825b19e2 0x4004877b00de 0x2c4c66c406b80c2)) (q (w 0x18ec004806b19b6 0x1ac695806080d7 0x24356819080d7 0x18603580610a96) (w 0x2e943938683180d 0x263c44a8b250f42 0x8141d983e5086e 0x2b146908ac307f2)))) (q (q (q (w 0x3c2a035c0010022 0x1d5c035836302e2 0x20b476b83551576 0x19946908ac316b2) (w 0x95438280090ef6 0x1ae2c58b110002 0x1ac52589730479 0x184004801118f2)) (q (w 0x4401c8ac480d7 0x3a34525406f9d42 0x60c035406f80de 0x2c44030800900de) (w 0x240088c790b16 0x24347406b80c2 0x184035858b1622 0x1ae004801118f2))) (q (q (w 0x2994000800903c1 0x162c588806b0012 0x240088c7900c2 0x240f8896680c3) (w 0x6240c8406b8002 0x1bc412f82c700df 0x29fc406803d02de 0xf600080c30012)) (q (w 0x1c635680091541 0x1ae004818300d5 0xbc00d84fb0221 0x184003896b101a) (w 0x41b140738002 0x1de0008a7a80eb 0x43203cc00101f1 0x43be407b8002))))) (q (q (q (q (w 0x206000877a80fb 0xf4a042c001067d 0x412e40878002 0x23600083e48117) (w 0x2e82047c00116fd 0x460640938002 0x25e0008184812b 0x1afa04cc0010359)) (q (w 0x4608409b8002 0x4e0008012813b 0xcba04fc00113e5 0x453f40a18002) (w 0x29e00080c2814b 0x3f2054c001187d 0x408240ad8002 0x2d600081c88163))) (q (q (w 0xe3a05bc00104a9 0x40f040b98002 0x2f600081108177 0x352000c00100ad) (w 0x1a202bc69d000e 0x1ac030800900b6 0x1cc01e8cf080d3 0xecc129403d814a)) (q (w 0x12fc2618327013a 0x180c07183290906 0x743568291002e 0x3df436f816f1cca) (w 0x2404082650d1a 0x29c33083f90f4a 0x5a039c799018e 0x114041810b13ea)))) (q (q (q (w 0x165476880b31c12 0x20e283821d0f32 0x93c30f81a302a5 0xc04187893f0106) (w 0x27605687990b2a 0x2cec04f86cb002d 0xd9c19481190dbe 0xfe4004801118f2)) (q (w 0x6204fc799018e 0x21c00b8483097e 0x24fc04181b3003a 0x20412789b103de) (w 0x2b43cc80c70cc2 0x54c04582288033 0x16540a1861f14aa 0x27a00ec799018e))) (q (q (w 0x19842ca809d0032 0x21da00cc01d018e 0x349c4c685cd03ca 0x1ab400e89b10032) (w 0x1ef43d28cf100e6 0x440038c790ed2 0x1ac034803d0012 0x1ac5fe800700a2)) (q (w 0x298c35680068033 0x10a00cc0b90032 0x1ac5fe80190192 0x5343b487a08033) (w 0x644b7804918f2 0x15c0358009007a 0x3c7c557401980d2 0x640088c790ec6)))))) (q (q (q (q (q (w 0x2b8a00cc00900d6 0x2adc00c801112e6 0x2f200ec0610012 0x2034017886b09f6) (w 0x2d201ec0091586 0xbc057801b09f6 0x1b200dc0b7101a 0x6401e85870012)) (q (w 0x348200dc01d0036 0x6c00c800912e6 0x440258eae805f 0x6c00c802f0012) (w 0x1444b980708037 0x6e00c801b0a96 0x224004806f02d5 0x240088b27166a))) (q (q (w 0x6e00d8019003a 0x6c56089730031 0x6c2a580a30012 0x645fe8ad08033) (w 0x66004801b1582 0x25cc00c8cf7004a 0x6e00480191496 0x6400d801114b9)) (q (w 0x1c65040198012 0xa00dc0190e0a 0x6400d86a70012 0xc35480188007) (w 0x8845fe81e70007 0x5d200cc0090006 0x24110801118f2 0x3c001c0030032)))) (q (q (q (w 0x662c0805a8013 0xc0098cf10011 0x1d427f80b48007 0x634080874d045a) (w 0xa404780370016 0x144c04c80151ba2 0x26001807d0162 0x1a0427680e70075)) (q (w 0xc04135803a8017 0x406404b40138d02 0xb7437b816e8037 0x2d400d87cb0e3a) (w 0x1d43a980850026 0x1f7c54f800b016a 0x2408c888d0b72 0x546e880370062))) (q (q (w 0x2c404c808f000e 0x1a04289804d00fa 0x71455440098006 0x5428981588017) (w 0x2d403a40138132 0x2c403e80130eae 0x23c25a8a311b3e 0x13642b885130f32)) (q (w 0x26400a84770cde 0x13a426c86dc8027 0x33c43cc86ef08ee 0x1f7c2f88169102e) (w 0xc04c8007011e 0x1a040048fdc8037 0x13c4dd40098b26 0x13404c85b90016))))) (q (q (q (q (w 0x16e4009804e8017 0x16241d540138132 0x4c4d489b107f2 0x1e6423b84e90bf2) (w 0x1342dc87810016 0x298a005c099002a 0x101430583ab038a 0x2400580011356)) (q (w 0x13404c85b90f02 0x342c48d268003 0x1e0481b87a516f6 0x40528b1b0006) (w 0x1c2dc801b009a 0x34a2000c0030132 0x44b68761036e 0x71455740018006))) (q (q (w 0x457587611a52 0x334469440018006 0xc0008ac90ec2 0x2b5c02d8bba8003) (w 0xc3c080010013 0x2adc3b080348003 0x600180011572 0xc055848714a1)) (q (w 0x2c5dd89b88017 0x43c08003023e 0x600187810012 0x1c4b681b71775) (w 0xc3c0898b0006 0x3669c87a08017 0x4e0018d391d75 0x5c423e804500a5)))) (q (q (q (w 0x8c00b810b0122 0x994731802b003e 0x35645d28119024e 0x222c4298841073a) (w 0x2eec57387bd07f2 0xc18583050f32 0x1d5c6cf8074802b 0x17e436f868b025e)) (q (w 0x12442a889ad08e2 0x1f445288e3124e 0x1e6427b845f0a26 0x227400a8438802f) (w 0x1a6c27b8063002e 0x2a9c4a3872720ca 0x2541058bbb0f42 0x17c40468c4b0142))) (q (q (w 0x262c0cb80770126 0x560018513040a 0x1c245d281e91d15 0x36b4070401787f2) (w 0x5c445819d124e 0x10e421b82c5076e 0x2eec57383f9040a 0x5e00187a10e4e)) (q (w 0x26b406d804120ad 0x17c6ac8ba51d16 0x225444d8b25169e 0x2b9c5538727002e) (w 0x345c3408bbb0f42 0xfe4009801520ca 0x47c27980031316 0x2c3c08003000a)))))))) (q (q (q (q (q (w 0x162c6aa40018002 0xc00587810002 0x1608f8bba8003 0x2c3c080011592) (w 0x1453540018006 0xc3c0800b0002 0x600187810012 0x16001898b001d)) (q (w 0x2603c807b0215 0x337a000c0050001 0x34a2000c0010006 0x600087630032) (w 0x1600180b920bd 0x262a000c03f0001 0x292000c0010006 0x2e0018a051cf2))) (q (q (w 0x1e2c2a58b131775 0x2c05280210002 0x39e4000400b8002 0xe40aa400b8016) (w 0x2c0328bfd0a96 0x2bb2005c0590002 0x2812009c0031776 0xc3c580131776)) (q (w 0x56000800b028a 0x400581451cc9 0x84052400b802a 0x1e2c00940158002) (w 0x54009c1450042 0x2c2a5828f0002 0x2005c0030002 0x2e0058e650aea)))) (q (q (q (w 0x2c05c80130065 0x15400240138002 0x1600580130002 0x40058bfd0175) (w 0x2f445764005800a 0xb4000400b8006 0x60028349000a 0x16001858d154d)) (q (w 0x2a455c8585154d 0xc000800512da 0x2a9c35681cc8027 0x4c6aa80030002) (w 0xc5648aeb0f1a 0x14033896c8027 0x1ab40af40158006 0xc5288521001e))) (q (q (w 0x400a87811aaa 0x2bb4564801314a2 0x152c00540138006 0x262c003400b8026) (w 0x3992009c00312da 0x16009800b000a 0x1e003800320bd 0x532005c0050d4a)) (q (w 0x2eec3518ab100fe 0x2c0ae80050002 0x1435284310f02 0x564b9800a8027) (w 0x17e42a18e6f0011 0x1e6457d80fb177a 0x1748328d2703ee 0x1f428985910136))))) (q (q (q (w 0x1e9435180151a42 0x18ec1fc80130f7a 0x1e0400580050002 0x3c69740098006) (w 0xc00280090d4a 0xfc0238a648013 0x1a5c35289730002 0x1adc004800b000a)) (q (w 0x2e540018c930006 0x60028761000e 0x337c00086a50009 0x60018b330006) (w 0xc00080270d6d 0x842be800c800b 0x9c66d8007000a 0x3c00180010022))) (w 0x31316 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h92 h100 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728311 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z4015,Z794,Z794⟩,Z1566,Z2387⟩,⟨⟨Z287,Z3570,Z287,Z287⟩,⟨Z981,Z4084,Z981,Z981⟩,(R Z1814 u100 100),Z2594⟩,⟨⟨Z499,Z3825,Z499,Z499⟩,⟨Z1182,Z4159,Z1182,Z1182⟩,Z2051,Z2855⟩,⟨⟨Z651,Z3943,Z651,Z651⟩,(R u92 Z1421 92),(R u60 Z2235 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z819,Z4032,Z819,Z819⟩,Z1595,Z2416⟩,⟨⟨Z346,Z3651,Z346,Z346⟩,⟨(R Z1038 u116 116),(R Z4103 u100 100),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1892 101),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z517,Z3882,Z517,Z517⟩,Z1219,Z2117,(R Z2910 u116 116)⟩,⟨⟨Z690,Z3961,Z690,Z690⟩,Z1470,(R u37 Z2281 37),(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4049,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u92 Z1639 92),Z2442⟩,⟨⟨(R u65 Z440 65),Z3715,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1076,Z4120,Z1076,Z1076⟩,(R u101 Z1937 101),Z2753⟩,⟨⟨Z544,Z3907,Z544,Z544⟩,(R u121 Z1271 121),Z2165,(R u121 Z2932 121)⟩,⟨⟨Z724,Z3980,Z724,Z724⟩,Z1513,Z2339,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z158,Z3491,Z158,Z158⟩,⟨Z931,Z4066,Z931,Z931⟩,Z1726,(R u121 Z2516 121)⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,⟨(R u21 Z1130 21),Z4139,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1996 101),Z2814⟩,⟨⟨(R Z588 u28 28),Z3926,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1331,Z2211,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z778,Z3996,Z778,Z778⟩,Z1543,Z2366,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3299,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z804,Z4019,Z804,Z804⟩,Z1579,Z2391⟩,⟨⟨Z293,Z3578,Z293,Z293⟩,⟨Z988,Z4088,Z988,Z988⟩,(R u52 Z1828 52),Z2639⟩,⟨⟨Z503,Z3841,Z503,Z503⟩,⟨Z1193,Z4164,Z1193,Z1193⟩,(R Z2059 u100 100),Z2863⟩,⟨⟨Z660,Z3947,Z660,Z660⟩,(R u92 Z1426 92),(R u60 Z2240 60),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,Z4036,Z823,Z823⟩,Z1599,Z2421⟩,⟨⟨Z363,Z3663,Z363,Z363⟩,⟨(R u21 Z1052 21),(R Z4107 u100 100),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1898 101),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z521,Z3895,Z521,Z521⟩,Z1224,Z2135,(R u57 Z2917 57)⟩,⟨⟨Z702,Z3965,Z702,Z702⟩,(R u85 Z1487 85),(R u101 Z2310 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z901,(R Z4053 u100 100),Z901,Z901⟩,Z1646,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3722,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1083 21),Z4125,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1957,Z2790⟩,⟨⟨Z548,Z3913,Z548,Z548⟩,Z1282,Z2169,(R u121 Z2936 121)⟩,⟨⟨Z751,Z3984,Z751,Z751⟩,Z1518,Z2345,Z3197⟩⟩,⟨⟨⟨Z172,Z3505,Z172,Z172⟩,⟨Z944,Z4070,Z944,Z944⟩,Z1758,(R u52 Z2545 52)⟩,⟨⟨Z478,Z3778,Z478,Z478⟩,⟨(R u21 Z1142 21),Z4143,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z2000 101),Z2826⟩,⟨⟨Z592,Z3930,Z592,Z592⟩,(R Z1363 u28 28),Z2219,(R u57 Z2952 57)⟩,⟨⟨Z782,Z4000,Z782,Z782⟩,Z1547,Z2370,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,Z4023,Z808,Z808⟩,Z1584,Z2402⟩,⟨⟨Z300,Z3610,Z300,Z300⟩,⟨(R u52 Z996 52),Z4092,(R u52 Z996 52),(R u52 Z996 52)⟩,Z1840,(R Z2644 u116 116)⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,Z1200,Z2086,Z2887⟩,⟨⟨(R Z668 u69 69),Z3951,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1434 92),Z2250,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z830,Z4040,Z830,Z830⟩,Z1606,Z2427⟩,⟨⟨Z402,Z3670,Z402,Z402⟩,⟨(R u85 Z1062 85),(R Z4112 u100 100),(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z529,Z3899,Z529,Z529⟩,Z1230,Z2142,(R u57 Z2922 57)⟩,⟨⟨Z709,(R Z3969 u100 100),Z709,Z709⟩,Z1496,(R u101 Z2317 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,Z4057,Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),Z2475⟩,⟨⟨Z460,Z3742,Z460,Z460⟩,⟨(R u85 Z1107 85),Z4129,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1961 37),Z2794⟩,⟨⟨Z555,Z3918,Z555,Z555⟩,(R Z1311 u28 28),Z2192,(R u121 Z2940 121)⟩,⟨⟨Z758,Z3988,Z758,Z758⟩,Z1530,Z2351,Z3204⟩⟩,⟨⟨⟨Z181,Z3522,Z181,Z181⟩,⟨Z959,Z4075,Z959,Z959⟩,Z1765,Z2577⟩,⟨⟨Z486,Z3810,Z486,Z486⟩,⟨(R u85 Z1159 85),Z4148,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z2022,Z2839⟩,⟨⟨(R u92 Z603 92),Z3934,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1369 92),Z2223,(R u57 Z2956 57)⟩,⟨⟨Z786,Z4004,Z786,Z786⟩,Z1556,Z2374,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3315 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z814,Z4027,Z814,Z814⟩,Z1588,Z2412⟩,⟨⟨Z334,Z3616,Z334,Z334⟩,⟨(R u92 Z1017 92),Z4099,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u37 (R Z1888 u5 5) 37),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,Z1215,(R u121 Z2102 121),(R Z2906 u116 116)⟩,⟨⟨Z672,Z3956,Z672,Z672⟩,(R (R u92 Z1445 92) u124 124),(R (R Z2273 u100 100) u124 124),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z87,Z3341,Z87,Z87⟩,⟨(R u21 (R u1 Z849 1) 21),Z4044,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1631 u28 28) u64 64),Z2434⟩,⟨⟨Z406,Z3707,Z406,Z406⟩,⟨(R u85 Z1068 85),Z4116,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z539,Z3903,Z539,Z539⟩,(R u57 Z1248 57),Z2156,(R u57 Z2928 57)⟩,⟨⟨Z719,Z3973,Z719,Z719⟩,Z1504,Z2329,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z150,Z3460,Z150,Z150⟩,⟨Z926,Z4061,Z926,Z926⟩,(R u101 (R u65 Z1698 65) 101),Z2485⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,⟨(R u85 Z1111 85),Z4134,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1986 101),Z2802⟩,⟨⟨Z559,Z3922,Z559,Z559⟩,(R u92 Z1325 92),Z2196,(R u121 Z2944 121)⟩,⟨⟨Z774,Z3992,Z774,Z774⟩,Z1539,Z2359,Z3208⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3563,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z971,(R Z4080 u100 100),Z971,Z971⟩,Z1809,(R Z2590 u116 116)⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,⟨(R u85 Z1169 85),Z4153,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2034,Z2849⟩,⟨⟨Z645,Z3939,Z645,Z645⟩,(R u92 Z1376 92),(R u60 Z2231 60),(R u121 Z2980 121)⟩,⟨⟨Z790,Z4009,Z790,Z790⟩,Z1560,Z2382,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3293,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z795,Z4016,Z795,Z795⟩,Z1571,Z2388⟩,⟨⟨Z288,Z3572,Z288,Z288⟩,⟨Z982,Z4085,Z982,Z982⟩,(R Z1815 u100 100),(R u52 Z2601 52)⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,⟨Z1187,Z4160,Z1187,Z1187⟩,Z2052,Z2856⟩,⟨⟨Z654,Z3944,Z654,Z654⟩,(R u92 Z1422 92),Z2236,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z820,Z4033,Z820,Z820⟩,Z1596,Z2417⟩,⟨⟨(R Z347 u69 69),Z3656,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u21 Z1044 21),(R Z4104 u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1894 101),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z518,Z3883,Z518,Z518⟩,Z1221,Z2118,(R Z2911 u116 116)⟩,⟨⟨Z694,Z3962,Z694,Z694⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3105⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z4050,Z883,Z883⟩,Z1641,Z2448⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1077 21),Z4122,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1938 101),Z2768⟩,⟨⟨Z545,Z3908,Z545,Z545⟩,(R u121 Z1274 121),Z2166,(R u121 Z2933 121)⟩,⟨⟨Z747,Z3981,Z747,Z747⟩,Z1514,Z2341,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨Z932,(R Z4067 u100 100),Z932,Z932⟩,Z1755,Z2537⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,⟨(R u21 Z1132 21),Z4140,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u101 Z1997 101),Z2815⟩,⟨⟨(R Z589 u28 28),Z3927,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1339,Z2214,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z779,Z3997,Z779,Z779⟩,Z1544,Z2367,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z4020,Z805,Z805⟩,Z1580,Z2392⟩,⟨⟨(R Z296 u69 69),Z3579,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,Z4089,Z989,Z989⟩,(R u52 Z1830 52),(R Z2641 u116 116)⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨Z1196,Z4167,Z1196,Z1196⟩,(R Z2060 u100 100),(R u52 Z2866 52)⟩,⟨⟨Z663,Z3948,Z663,Z663⟩,(R u92 Z1428 92),(R u60 Z2242 60),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z824,Z4037,Z824,Z824⟩,Z1600,Z2424⟩,⟨⟨Z375,Z3665,Z375,Z375⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4108 u100 100),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u52 Z2666 52)⟩,⟨⟨Z522,Z3896,Z522,Z522⟩,Z1226,Z2138,(R u57 Z2918 57)⟩,⟨⟨Z703,Z3966,Z703,Z703⟩,(R u85 Z1488 85),(R u101 Z2311 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z903,Z4054,Z903,Z903⟩,Z1656,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z450 65),Z3724,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1103 85),Z4126,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1958,Z2791⟩,⟨⟨Z550,Z3914,Z550,Z550⟩,Z1288,Z2170,(R u121 Z2937 121)⟩,⟨⟨Z752,Z3985,Z752,Z752⟩,Z1519,Z2346,Z3198⟩⟩,⟨⟨⟨Z173,Z3517,Z173,Z173⟩,⟨Z945,Z4071,Z945,Z945⟩,(R Z1759 u100 100),(R u52 Z2554 52)⟩,⟨⟨Z479,Z3793,Z479,Z479⟩,⟨(R u21 Z1144 21),Z4144,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2009,Z2829⟩,⟨⟨Z596,Z3931,Z596,Z596⟩,(R Z1364 u28 28),Z2220,(R u57 Z2953 57)⟩,⟨⟨Z783,Z4001,Z783,Z783⟩,Z1548,Z2371,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4024,Z810,Z810⟩,Z1585,Z2404⟩,⟨⟨(R Z323 u5 5),Z3613,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u52 Z1002 52),Z4093,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u37 Z1873 37),(R Z2645 u116 116)⟩,⟨⟨Z508,Z3873,Z508,Z508⟩,Z1205,(R u121 Z2093 121),Z2888⟩,⟨⟨(R Z669 u69 69),Z3952,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1437 92),Z2253,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4041,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1627 u28 28),Z2428⟩,⟨⟨Z403,Z3689,Z403,Z403⟩,⟨(R u85 Z1064 85),(R Z4113 u100 100),(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z531,Z3900,Z531,Z531⟩,(R u57 Z1239 57),Z2143,(R u57 Z2924 57)⟩,⟨⟨Z712,Z3970,Z712,Z712⟩,Z1500,(R u101 Z2320 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z139,Z3439,Z139,Z139⟩,⟨Z923,Z4058,Z923,Z923⟩,(R u37 (R u1 Z1677 1) 37),Z2482⟩,⟨⟨Z462,Z3746,Z462,Z462⟩,⟨(R u85 Z1108 85),Z4131,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1970 37),Z2795⟩,⟨⟨Z556,Z3919,Z556,Z556⟩,(R Z1312 u28 28),Z2193,(R u121 Z2941 121)⟩,⟨⟨Z771,Z3989,Z771,Z771⟩,Z1532,Z2354,Z3205⟩⟩,⟨⟨⟨Z184,Z3524,Z184,Z184⟩,⟨Z967,Z4077,Z967,Z967⟩,Z1774,Z2586⟩,⟨⟨Z489,Z3813,Z489,Z489⟩,⟨(R u85 Z1166 85),Z4149,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2026,Z2840⟩,⟨⟨Z613,Z3935,Z613,Z613⟩,(R u92 Z1372 92),(R u60 Z2226 60),(R u121 Z2977 121)⟩,⟨⟨Z787,Z4006,Z787,Z787⟩,Z1557,Z2375,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3316 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z815,Z4028,Z815,Z815⟩,Z1589,Z2413⟩,⟨⟨Z335,Z3618,Z335,Z335⟩,⟨(R u92 Z1020 92),Z4100,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u101 Z1889 101),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z513,Z3879,Z513,Z513⟩,Z1216,(R u121 Z2106 121),(R Z2907 u116 116)⟩,⟨⟨Z678,Z3957,Z678,Z678⟩,(R (R u92 Z1446 92) u124 124),(R (R Z2274 u100 100) u124 124),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4045,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1632 u28 28) u64 64),Z2435⟩,⟨⟨(R u1 Z408 1),Z3708,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1069 85),Z4117,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z541,Z3904,Z541,Z541⟩,(R u57 Z1251 57),Z2158,(R u57 Z2929 57)⟩,⟨⟨Z720,Z3974,Z720,Z720⟩,Z1507,Z2332,Z3155⟩⟩,⟨⟨⟨Z152,Z3465,Z152,Z152⟩,⟨Z927,Z4063,Z927,Z927⟩,(R u101 (R u65 Z1703 65) 101),Z2486⟩,⟨⟨Z470,Z3758,Z470,Z470⟩,⟨(R u85 Z1112 85),Z4135,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1987 101),Z2803⟩,⟨⟨Z560,Z3923,Z560,Z560⟩,(R u92 Z1326 92),Z2201,(R u121 Z2945 121)⟩,⟨⟨Z775,(R Z3993 u100 100),Z775,Z775⟩,Z1540,Z2361,Z3209⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3564,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z972,Z4081,Z972,Z972⟩,Z1810,(R Z2591 u116 116)⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,⟨(R u85 Z1170 85),Z4154,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2045,Z2850⟩,⟨⟨Z647,Z3940,Z647,Z647⟩,(R u92 Z1377 92),Z2232,(R u121 Z2981 121)⟩,⟨⟨Z791,Z4010,Z791,Z791⟩,Z1561,Z2383,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3294,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,Z4017,Z796,Z796⟩,Z1572,Z2389⟩,⟨⟨Z290,Z3574,Z290,Z290⟩,⟨Z983,Z4086,Z983,Z983⟩,(R u52 Z1824 52),Z2613⟩,⟨⟨Z501,Z3833,Z501,Z501⟩,⟨Z1190,Z4161,Z1190,Z1190⟩,Z2053,Z2859⟩,⟨⟨Z656,Z3945,Z656,Z656⟩,(R u92 Z1423 92),(R u60 Z2237 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z821,Z4034,Z821,Z821⟩,Z1597,Z2418⟩,⟨⟨(R Z349 u69 69),Z3660,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1045 21),(R Z4105 u100 100),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u101 Z1895 101),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z519,Z3885,Z519,Z519⟩,Z1222,Z2121,(R u57 Z2914 57)⟩,⟨⟨Z698,Z3963,Z698,Z698⟩,(R u85 Z1481 85),(R u101 Z2304 101),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,Z4051,Z894,Z894⟩,Z1642,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3719,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1078 21),Z4123,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1939 101),Z2771⟩,⟨⟨Z546,Z3909,Z546,Z546⟩,(R u121 Z1277 121),Z2167,(R u121 Z2934 121)⟩,⟨⟨Z748,Z3982,Z748,Z748⟩,Z1515,Z2342,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z161,Z3498,Z161,Z161⟩,⟨Z936,Z4068,Z936,Z936⟩,Z1756,Z2541⟩,⟨⟨Z475,Z3767,Z475,Z475⟩,⟨(R u21 Z1133 21),Z4141,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1998 101),Z2823⟩,⟨⟨(R Z590 u28 28),(R Z3928 u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1341,Z2217,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z780,Z3998,Z780,Z780⟩,Z1545,Z2368,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z4021,Z806,Z806⟩,Z1582,Z2398⟩,⟨⟨(R Z297 u69 69),Z3596,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z990,Z4090,Z990,Z990⟩,(R u52 Z1834 52),(R Z2642 u116 116)⟩,⟨⟨Z505,Z3861,Z505,Z505⟩,Z1197,(R u57 Z2076 57),(R u52 Z2872 52)⟩,⟨⟨(R Z665 u69 69),(R Z3949 u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1431 92),(R u60 Z2243 60),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z827,(R Z4038 u100 100),Z827,Z827⟩,Z1601,Z2425⟩,⟨⟨Z400,Z3666,Z400,Z400⟩,⟨(R u85 Z1060 85),(R Z4109 u100 100),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1905,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z524,Z3897,Z524,Z524⟩,Z1227,Z2140,(R u57 Z2919 57)⟩,⟨⟨Z704,Z3967,Z704,Z704⟩,(R u85 Z1490 85),(R u101 Z2313 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4055,Z906,Z906⟩,Z1659,(R Z2461 u64 64)⟩,⟨⟨Z455,Z3725,Z455,Z455⟩,⟨(R u85 Z1104 85),Z4127,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1959 37),Z2792⟩,⟨⟨Z551,Z3916,Z551,Z551⟩,(R Z1309 u28 28),Z2177,(R u121 Z2938 121)⟩,⟨⟨Z753,Z3986,Z753,Z753⟩,Z1525,Z2348,Z3199⟩⟩,⟨⟨⟨Z175,Z3519,Z175,Z175⟩,⟨Z954,Z4072,Z954,Z954⟩,(R Z1760 u100 100),Z2566⟩,⟨⟨Z481,Z3794,Z481,Z481⟩,⟨(R u85 Z1156 85),Z4146,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2011,Z2837⟩,⟨⟨Z600,Z3932,Z600,Z600⟩,(R Z1365 u28 28),Z2221,(R u57 Z2954 57)⟩,⟨⟨Z784,Z4002,Z784,Z784⟩,Z1553,Z2372,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3312 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z4025,Z812,Z812⟩,Z1586,Z2409⟩,⟨⟨Z331,Z3614,Z331,Z331⟩,⟨(R u52 Z1008 52),Z4095,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u37 Z1878 37),Z2646⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,Z1213,(R u121 Z2096 121),Z2893⟩,⟨⟨(R Z670 u69 69),Z3953,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R u92 Z1442 92) u124 124),Z2256,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4042,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1628 u28 28) u64 64),Z2430⟩,⟨⟨Z404,Z3701,Z404,Z404⟩,⟨(R u85 Z1065 85),Z4114,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z532,Z3901,Z532,Z532⟩,(R u57 Z1242 57),Z2152,(R u57 Z2925 57)⟩,⟨⟨Z715,Z3971,Z715,Z715⟩,Z1501,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z141,Z3449,Z141,Z141⟩,⟨Z924,Z4059,Z924,Z924⟩,(R u37 (R u1 Z1678 1) 37),Z2483⟩,⟨⟨Z463,Z3749,Z463,Z463⟩,⟨(R u85 Z1109 85),Z4132,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1972 37),Z2796⟩,⟨⟨Z557,Z3920,Z557,Z557⟩,(R Z1314 u28 28),Z2194,(R u121 Z2942 121)⟩,⟨⟨Z772,Z3990,Z772,Z772⟩,Z1533,Z2356,Z3206⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3525,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z969,Z4078,Z969,Z969⟩,Z1788,(R Z2588 u116 116)⟩,⟨⟨Z491,Z3814,Z491,Z491⟩,⟨(R u85 Z1167 85),Z4150,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2028,Z2841⟩,⟨⟨Z618,Z3936,Z618,Z618⟩,(R u92 Z1373 92),(R u60 Z2229 60),(R u121 Z2978 121)⟩,⟨⟨Z788,Z4007,Z788,Z788⟩,Z1558,Z2377,Z3258⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z816,Z4029,Z816,Z816⟩,Z1591,Z2414⟩,⟨⟨Z343,Z3619,Z343,Z343⟩,⟨(R u92 Z1023 92),Z4101,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1890 101),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z515,Z3880,Z515,Z515⟩,Z1217,(R u121 Z2109 121),(R Z2908 u116 116)⟩,⟨⟨Z684,Z3959,Z684,Z684⟩,(R u21 Z1449 21),(R (R Z2275 u100 100) u124 124),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4046,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1635,Z2436⟩,⟨⟨(R u65 Z434 65),Z3710,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1073 85),Z4118,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z542,Z3905,Z542,Z542⟩,(R u121 Z1265 121),Z2161,(R u121 Z2930 121)⟩,⟨⟨Z721,Z3976,Z721,Z721⟩,Z1511,Z2333,Z3158⟩⟩,⟨⟨⟨Z155,Z3467,Z155,Z155⟩,⟨Z929,Z4064,Z929,Z929⟩,(R u101 (R u65 Z1704 65) 101),Z2487⟩,⟨⟨Z471,Z3759,Z471,Z471⟩,⟨Z1128,Z4136,Z1128,Z1128⟩,(R u101 Z1988 101),Z2804⟩,⟨⟨Z565,Z3924,Z565,Z565⟩,(R u92 Z1327 92),Z2203,Z2946⟩,⟨⟨Z776,(R Z3994 u100 100),Z776,Z776⟩,Z1541,Z2362,Z3210⟩⟩,⟨⟨⟨Z284,Z3566,Z284,Z284⟩,⟨Z979,Z4082,Z979,Z979⟩,Z1811,Z2592⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,⟨(R u85 Z1171 85),Z4155,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2046,Z2851⟩,⟨⟨Z648,Z3941,Z648,Z648⟩,Z1384,(R u60 Z2233 60),(R u121 Z2982 121)⟩,⟨⟨Z792,Z4013,Z792,Z792⟩,Z1562,Z2385,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z797,Z4018,Z797,Z797⟩,Z1573,Z2390⟩,⟨⟨Z291,Z3575,Z291,Z291⟩,⟨Z985,Z4087,Z985,Z985⟩,Z1825,Z2632⟩,⟨⟨Z502,Z3835,Z502,Z502⟩,⟨Z1191,Z4163,Z1191,Z1191⟩,Z2057,(R u52 Z2860 52)⟩,⟨⟨Z657,Z3946,Z657,Z657⟩,(R u92 Z1425 92),(R u60 Z2239 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,Z4035,Z822,Z822⟩,Z1598,Z2420⟩,⟨⟨(R Z352 u69 69),Z3661,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1046 21),(R Z4106 u100 100),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1896 101),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨Z520,Z3886,Z520,Z520⟩,Z1223,Z2130,(R u57 Z2915 57)⟩,⟨⟨Z700,Z3964,Z700,Z700⟩,(R u85 Z1482 85),(R u101 Z2307 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z898,Z4052,Z898,Z898⟩,(R u92 Z1644 92),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3721,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u21 Z1080 21),Z4124,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1941 101),Z2776⟩,⟨⟨Z547,Z3910,Z547,Z547⟩,(R u121 Z1280 121),Z2168,(R u121 Z2935 121)⟩,⟨⟨Z749,Z3983,Z749,Z749⟩,Z1516,Z2344,Z3193⟩⟩,⟨⟨⟨Z164,Z3500,Z164,Z164⟩,⟨Z941,Z4069,Z941,Z941⟩,Z1757,(R u52 Z2542 52)⟩,⟨⟨Z476,Z3774,Z476,Z476⟩,⟨(R u21 Z1140 21),Z4142,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1999 101),Z2824⟩,⟨⟨(R Z591 u28 28),Z3929,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1362 u28 28),Z2218,(R u57 Z2951 57)⟩,⟨⟨Z781,Z3999,Z781,Z781⟩,Z1546,Z2369,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,(R Z4022 u100 100),Z807,Z807⟩,Z1583,Z2401⟩,⟨⟨(R Z298 u69 69),Z3602,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u52 Z993 52),Z4091,(R u52 Z993 52),(R u52 Z993 52)⟩,(R u52 Z1837 52),(R Z2643 u116 116)⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,Z1199,(R u57 Z2080 57),(R u52 Z2878 52)⟩,⟨⟨(R Z666 u69 69),Z3950,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1432 92),Z2245,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z829,Z4039,Z829,Z829⟩,Z1603,Z2426⟩,⟨⟨Z401,Z3668,Z401,Z401⟩,⟨(R u85 Z1061 85),(R Z4110 u100 100),(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1906 37),(R u52 Z2670 52)⟩,⟨⟨Z528,Z3898,Z528,Z528⟩,Z1229,Z2141,(R u57 Z2921 57)⟩,⟨⟨Z705,Z3968,Z705,Z705⟩,(R u85 Z1493 85),(R u101 Z2316 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,Z4056,Z920,Z920⟩,(R u37 (R u1 Z1666 1) 37),Z2474⟩,⟨⟨Z459,Z3726,Z459,Z459⟩,⟨(R u85 Z1106 85),Z4128,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1960 37),Z2793⟩,⟨⟨Z554,Z3917,Z554,Z554⟩,(R Z1310 u28 28),Z2191,(R u121 Z2939 121)⟩,⟨⟨Z754,Z3987,Z754,Z754⟩,Z1529,Z2349,Z3200⟩⟩,⟨⟨⟨Z178,Z3521,Z178,Z178⟩,⟨Z956,Z4074,Z956,Z956⟩,(R Z1761 u100 100),Z2573⟩,⟨⟨Z484,Z3797,Z484,Z484⟩,⟨(R u85 Z1157 85),Z4147,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2016,Z2838⟩,⟨⟨(R u92 Z601 92),Z3933,(R u92 Z601 92),(R u92 Z601 92)⟩,(R Z1366 u28 28),Z2222,(R u57 Z2955 57)⟩,⟨⟨Z785,Z4003,Z785,Z785⟩,Z1554,Z2373,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3313 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z813,Z4026,Z813,Z813⟩,Z1587,Z2411⟩,⟨⟨Z333,Z3615,Z333,Z333⟩,⟨Z1016,Z4096,Z1016,Z1016⟩,(R u37 Z1879 37),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z511,Z3875,Z511,Z511⟩,Z1214,(R u121 Z2100 121),Z2901⟩,⟨⟨Z671,Z3954,Z671,Z671⟩,(R (R u92 Z1444 92) u124 124),Z2262,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4043,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R Z1629 u28 28) u64 64),Z2432⟩,⟨⟨Z405,Z3703,Z405,Z405⟩,⟨(R u85 Z1066 85),Z4115,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z534,Z3902,Z534,Z534⟩,(R u57 Z1245 57),Z2154,(R u57 Z2927 57)⟩,⟨⟨Z718,Z3972,Z718,Z718⟩,Z1503,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z149,Z3456,Z149,Z149⟩,⟨Z925,Z4060,Z925,Z925⟩,(R u101 (R u65 Z1692 65) 101),Z2484⟩,⟨⟨Z465,Z3752,Z465,Z465⟩,⟨(R u85 Z1110 85),Z4133,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1985 101),Z2797⟩,⟨⟨Z558,Z3921,Z558,Z558⟩,Z1319,Z2195,(R u121 Z2943 121)⟩,⟨⟨Z773,Z3991,Z773,Z773⟩,Z1536,Z2358,Z3207⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3550,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z970,(R Z4079 u100 100),Z970,Z970⟩,Z1808,(R Z2589 u116 116)⟩,⟨⟨Z492,Z3816,Z492,Z492⟩,⟨(R u85 Z1168 85),Z4152,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2029,Z2842⟩,⟨⟨(R Z643 u5 5),Z3938,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1375 92),Z2230,(R u121 Z2979 121)⟩,⟨⟨Z789,Z4008,Z789,Z789⟩,Z1559,Z2380,Z3259⟩⟩⟩,⟨⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z818,Z4030,Z818,Z818⟩,Z1592,Z2415⟩,⟨⟨Z344,Z3620,Z344,Z344⟩,⟨(R u92 Z1029 92),Z4102,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1891 101),(R u52 Z2657 52)⟩,⟨⟨Z516,Z3881,Z516,Z516⟩,Z1218,Z2112,Z2909⟩,⟨⟨Z687,Z3960,Z687,Z687⟩,(R u21 Z1452 21),(R u37 Z2278 37),(R u60 (R u52 Z3060 52) 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4048,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u92 Z1638 92),Z2439⟩,⟨⟨(R u65 Z437 65),Z3713,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4119,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z543,(R Z3906 u100 100),Z543,Z543⟩,(R u121 Z1268 121),Z2164,(R u121 Z2931 121)⟩,⟨⟨Z723,Z3977,Z723,Z723⟩,Z1512,Z2335,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z156,Z3488,Z156,Z156⟩,⟨Z930,Z4065,Z930,Z930⟩,Z1712,Z2511⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨Z1129,Z4137,Z1129,Z1129⟩,(R u101 Z1995 101),Z2806⟩,⟨⟨Z566,Z3925,Z566,Z566⟩,(R u92 Z1328 92),Z2205,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z777,Z3995,Z777,Z777⟩,Z1542,Z2365,Z3211⟩⟩,⟨⟨⟨Z285,Z3569,Z285,Z285⟩,⟨Z980,Z4083,Z980,Z980⟩,(R Z1813 u100 100),(R Z2593 u116 116)⟩,⟨⟨Z498,Z3823,Z498,Z498⟩,⟨Z1180,Z4158,Z1180,Z1180⟩,Z2047,Z2852⟩,⟨⟨Z650,Z3942,Z650,Z650⟩,Z1393,Z2234,Z2999⟩,⟨⟨Z793,Z4014,Z793,Z793⟩,Z1563,Z2386,Z3263⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
