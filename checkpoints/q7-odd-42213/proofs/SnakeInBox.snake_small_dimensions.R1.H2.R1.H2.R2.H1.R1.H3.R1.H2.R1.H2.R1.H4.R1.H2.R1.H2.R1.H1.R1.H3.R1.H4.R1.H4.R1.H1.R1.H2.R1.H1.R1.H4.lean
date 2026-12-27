import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s1885736 : Store4 := (node (node (node (node (node (lf 57349) (lf 468418346611163204) (lf 68726792429645) (lf 116560312827956)) (node (lf 118209782210711) (lf 132506252353737) (lf 16443547861) (lf 118209782210711)) (node (lf 4094042157) (lf 68725987057755) (lf 141303419248833) (lf 4094042157)) (node (lf 139101174472861) (lf 53332488618016) (lf 126453501706256) (lf 139101174472861))) (node (node (lf 40134925950981) (lf 1794255) (lf 69826438291535) (lf 123158187999296)) (node (lf 120407194837147) (lf 121510599237843) (lf 16577781975) (lf 120407194837147)) (node (lf 3557187603) (lf 139103053766869) (lf 3293463) (lf 3557187603)) (node (lf 140200686117023) (lf 134156258181349) (lf 98966515908636) (lf 140200686117023))) (node (node (lf 29138736029715) (lf 1695823) (lf 132507192107217) (lf 138552827412566)) (node (lf 53328528793625) (lf 119311441649815) (lf 563017031416119356) (lf 53328528793625)) (node (lf 16510337207) (lf 53332690034719) (lf 3227973) (lf 16510337207)) (node (lf 55530236715013) (lf 1908841) (lf 117658348077086) (lf 55530236715013))) (node (node (lf 116558702772373) (lf 16040845519) (lf 2056437) (lf 139654889193596)) (node (lf 123708011454621) (lf 123709622395033) (lf 572022031244836926) (lf 123708011454621)) (node (lf 335897) (lf 140202833862875) (lf 3228003) (lf 335897)) (node (lf 56630151028807) (lf 128108608659657) (lf 1884262) (lf 56630151028807)))) (node (node (node (lf 1409359877) (lf 114912455614661) (lf 139104396091621) (lf 131953475846196)) (node (lf 1253401) (lf 5704933395) (lf 974951) (lf 1253401)) (node (lf 3288719399) (lf 53332555767885) (lf 3195139) (lf 3288719399)) (node (lf 1564735) (lf 9445746397716005126304) (lf 1245208) (lf 1564735))) (node (node (lf 110512261177481) (lf 6241787981) (lf 13503584176538181550126) (lf 138551351017536)) (node (lf 6936696433977169445004) (lf 9003002018649834406036) (lf 8523849851) (lf 6936696433977169445004)) (node (lf 33538661720085) (lf 123709890928797) (lf 3211559) (lf 33538661720085)) (node (lf 139650796011678) (lf 1892455) (lf 116558702215196) (lf 139650796011678))) (node (node (lf 46731190542357) (lf 6375989319) (lf 1007733) (lf 131956428636256)) (node (lf 53328528777233) (lf 9076770979996205891734) (lf 9445872513900345131228) (lf 53328528777233)) (node (lf 3691421721) (lf 69825498701903) (lf 3162443) (lf 3691421721)) (node (lf 11953940561512800755716) (lf 7584161895) (lf 131951999451166) (lf 11953940561512800755716))) (node (node (lf 47830433718279) (lf 53331750412361) (lf 2056403) (lf 47830433718279)) (node (lf 10773132750418941878276) (lf 6376104027) (lf 9445881521099197104318) (lf 10773132750418941878276)) (node (lf 68723839311931) (lf 140202833862863) (lf 3211631) (lf 68723839311931)) (node (lf 56630687883271) (lf 128108608430249) (lf 98967321215016) (lf 56630687883271)))) (node (node (node (lf 1543577607) (lf 8560262142083443769480) (lf 131957302001868) (lf 109963377180726)) (node (lf 88520954929301) (lf 14698586323) (lf 8523800663) (lf 88520954929301)) (node (lf 7449600047) (lf 68725987057693) (lf 3318163) (lf 7449600047)) (node (lf 69823216705591) (lf 194620404039779) (lf 123155503644696) (lf 69823216705591))) (node (node (lf 113810124972175) (lf 14027432133) (lf 131957436235982) (lf 125357748158536)) (node (lf 34636831121431) (lf 1761367) (lf 8523833403) (lf 34636831121431)) (node (lf 134153036538004) (lf 139103053717661) (lf 3309867) (lf 134153036538004)) (node (lf 1153027620231151776) (lf 4353900032388126785574) (lf 131951865233436) (lf 1153027620231151776))) (node (node (lf 46731190509573) (lf 7449731087) (lf 974899) (lf 131956697071716)) (node (lf 88521357631641) (lf 119311441764553) (lf 9445872510601273245884) (lf 88521357631641)) (node (lf 3691323417) (lf 52232909938719) (lf 3293515) (lf 3691323417)) (node (lf 125908377215173) (lf 62129454227529) (lf 1474612) (lf 125908377215173))) (node (node (lf 30238650327047) (lf 53331750363153) (lf 958549) (lf 30238650327047)) (node (lf 26940786663433) (lf 4501428942933745877018) (lf 141304359002337) (lf 26940786663433)) (node (lf 35738221912093) (lf 140202699579551) (lf 3252619) (lf 35738221912093)) (node (lf 127008023060679) (lf 132506789159081) (lf 125355600674856) (lf 127008023060679)))) (node (node (node (lf 1122313) (lf 745551) (lf 69826572574823) (lf 131953610063926)) (node (lf 972861642219094152) (lf 522468140014780484) (lf 7986667575) (lf 972861642219094152)) (node (lf 62126769446957) (lf 105180088500219139439820828) (lf 3326229) (lf 62126769446957)) (node (lf 69823216607263) (lf 4280131071041755430980) (lf 138548666662936) (lf 69823216607263))) (node (node (lf 1543675923) (lf 15906480325) (lf 508967238281003088) (lf 139651399532616)) (node (lf 8191210140627843072142) (lf 423386199232135190) (lf 139654890217690) (lf 8191210140627843072142)) (node (lf 34638307680279) (lf 9298167940976408625308) (lf 3211583) (lf 34638307680279)) (node (lf 46734412161093) (lf 135255904026855) (lf 98966650126366) (lf 46734412161093))) (node (node (lf 99516339658901) (lf 16040730831) (lf 811091) (lf 138553901154406)) (node (lf 123705863954585) (lf 119311441666201) (lf 572024230805094494) (lf 123705863954585)) (node (lf 434217) (lf 69825364353055) (lf 3178845) (lf 434217)) (node (lf 125358554284229) (lf 7584161833) (lf 1736788) (lf 125358554284229))) (node (node (lf 84022336846697872777953286) (lf 123709085573321) (lf 7852433461) (lf 84022336846697872777953286)) (node (lf 127555161366664) (lf 14967070875) (lf 141304358772929) (lf 127555161366664)) (node (lf 68723570810909) (lf 53332690051105) (lf 86871082516496) (lf 68723570810909)) (node (lf 126458200129735) (lf 62129722662957) (lf 139649252048936) (lf 126458200129735))))) (node (node (node (node (lf 155653) (lf 468414498119122952) (lf 68726792429613) (lf 123157382692916)) (node (lf 100066162573463) (lf 1728595) (lf 16443547829) (lf 100066162573463)) (node (lf 7315267629) (lf 68725718605909) (lf 1157563658807279808) (lf 7315267629)) (node (lf 139100905971869) (lf 9445746397716005191888) (lf 131951059927056) (lf 139100905971869))) (node (node (lf 40134926016521) (lf 14631420108) (lf 69826438291503) (lf 125357211287616)) (node (lf 14631026843) (lf 134705007239381) (lf 16577781943) (lf 14631026843)) (node (lf 3959873587) (lf 121510733455517) (lf 3326231) (lf 3959873587)) (node (lf 140200551833759) (lf 129757943210180) (lf 100066027552796) (lf 140200551833759))) (node (node (lf 46730922074131) (lf 5436465223) (lf 9445818464107209818288) (lf 139652339056726)) (node (lf 53328528793617) (lf 9076798002144061571270) (lf 563017031415988284) (lf 53328528793617)) (node (lf 135252682399894) (lf 53332690001999) (lf 3342661) (lf 135252682399894)) (node (lf 55531042086981) (lf 62129454243941) (lf 123155906297886) (lf 55531042086981))) (node (node (lf 1237015) (lf 16040714383) (lf 2007251) (lf 1237015)) (node (lf 106113677861009) (lf 1008925627905638600) (lf 9445881521099734106334) (lf 106113677861009)) (node (lf 4228358203) (lf 123710025162959) (lf 3309923) (lf 4228358203)) (node (lf 56630687899719) (lf 128108608659625) (lf 1966192) (lf 56630687899719)))) (node (node (node (lf 4630585349) (lf 8560262142083443769540) (lf 132507057823949) (lf 138550545711156)) (node (lf 18143619768341) (lf 6107619411) (lf 974935) (lf 18143619768341)) (node (lf 7449485359) (lf 68725987057749) (lf 3227907) (lf 7449485359)) (node (lf 69823350956091) (lf 9445746397715736690848) (lf 98966247473176) (lf 69823350956091))) (node (node (lf 110512261243017) (lf 6241755205) (lf 140203907735783) (lf 139650862661696)) (node (lf 8117414157133615939724) (lf 9002984002601856041108) (lf 8389615707) (lf 8117414157133615939724)) (node (lf 134702859460757) (lf 139103322218701) (lf 3227943) (lf 134702859460757)) (node (lf 1581121) (lf 61029808365639) (lf 123155772080156) (lf 1581121))) (node (node (lf 29138736029701) (lf 7449731143) (lf 958547) (lf 138553498501216)) (node (lf 53330676293661) (lf 9076798002144061472918) (lf 9445872513900345000124) (lf 53330676293661)) (node (lf 450613) (lf 53332689936415) (lf 3195211) (lf 450613)) (node (lf 11953940565911115702276) (lf 7047274569) (lf 138549069316126) (lf 11953940565911115702276))) (node (node (lf 47832447000599) (lf 62127843434569) (lf 137455464251602) (lf 47832447000599)) (node (lf 56628540137479) (lf 8255152219) (lf 9445881518900173848766) (lf 56628540137479)) (node (lf 68723570860085) (lf 140202833862815) (lf 3260783) (lf 68723570860085)) (node (lf 12027736546106405347334) (lf 132506789388489) (lf 100066832859176) (lf 12027736546106405347334)))) (node (node (node (lf 4764803079) (lf 8560262142083443753096) (lf 138554573168844) (lf 123157516910646)) (node (lf 119307280507029) (lf 14698602707) (lf 8523800631) (lf 119307280507029)) (node (lf 1450033) (lf 68725718556749) (lf 3326211) (lf 1450033)) (node (lf 69823216705567) (lf 1876069) (lf 125354526933016) (lf 69823216705567))) (node (node (lf 13825720463) (lf 14832771277) (lf 139654084813006) (lf 126457259802696)) (node (lf 34636696870935) (lf 52232641470535) (lf 17114833147) (lf 34636696870935)) (node (lf 16376045716) (lf 9298167940976811344076) (lf 3326251) (lf 16376045716)) (node (lf 1153027620231053472) (lf 4353927054535982366758) (lf 138548935098396) (lf 1153027620231053472))) (node (node (lf 46732801187861) (lf 4058707078566841466894) (lf 1007715) (lf 138553766936676)) (node (lf 106113677910173) (lf 119311441764505) (lf 2089087) (lf 106113677910173)) (node (lf 450601) (lf 69825364418639) (lf 3342667) (lf 450601)) (node (lf 125908377247941) (lf 7047258185) (lf 1490998) (lf 125908377247941))) (node (node (lf 47830836371463) (lf 62127843385361) (lf 8389566565) (lf 47830836371463)) (node (lf 11812544648) (lf 14967087323) (lf 141304359002305) (lf 11812544648)) (node (lf 68723839311917) (lf 9371950412022486253726) (lf 3187075) (lf 68723839311917)) (node (lf 127008023109831) (lf 1941613) (lf 126455112319016) (lf 127008023109831)))) (node (node (node (lf 40133852209159) (lf 181425459019852) (lf 62129856897103) (lf 138550679928886)) (node (lf 972865490711134344) (lf 522468140014780436) (lf 17114783975) (lf 972865490711134344)) (node (lf 106114751733905) (lf 105181121531399715726917660) (lf 3211543) (lf 106114751733905)) (node (lf 96111964126363120197550110) (lf 4280131071041755430948) (lf 139648178307096) (lf 96111964126363120197550110))) (node (node (lf 3422724115) (lf 13758931085) (lf 508967238281003056) (lf 131955623329876)) (node (lf 1318945) (lf 531476438915366934) (lf 2072701) (lf 1318945)) (node (lf 34638307581975) (lf 1826911) (lf 3244351) (lf 34638307581975)) (node (lf 55530505183301) (lf 130857454854342) (lf 100066161770526) (lf 55530505183301))) (node (node (lf 117108525703317) (lf 14966972615) (lf 679987) (lf 139653412798566)) (node (lf 123708011454623) (lf 123709622493385) (lf 572024230805094462) (lf 123708011454623)) (node (lf 434201) (lf 105785658228184424664121374) (lf 3277149) (lf 434201)) (node (lf 125358554316997) (lf 62129453998121) (lf 1753174) (lf 125358554316997))) (node (node (lf 100615985504407) (lf 132506252353743) (lf 16980549861) (lf 100615985504407)) (node (lf 483375) (lf 9224371956933029675162) (lf 141304224686305) (lf 483375)) (node (lf 68723570745373) (lf 53332622934096) (lf 1179664) (lf 68723570745373)) (node (lf 126458200178887) (lf 68727060930637) (lf 100067638165556) (lf 126458200178887))))) (node (node (node (node (lf 155655) (lf 468418346611163144) (lf 13429734148748914294828) (lf 125356405981236)) (node (lf 117658348617879) (lf 5839167571) (lf 16443416757) (lf 117658348617879)) (node (lf 4094009381) (lf 51133398294557) (lf 3162371) (lf 4094009381)) (node (lf 105565801316508) (lf 8302034753247350751392) (lf 85772107743256) (lf 105565801316508))) (node (node (lf 40134926082057) (lf 1679437) (lf 13503521126143398363182) (lf 126456722931776)) (node (lf 1286173) (lf 9003002018649834406084) (lf 16577650871) (lf 1286173)) (node (lf 11289668611578937106450) (lf 123709890928845) (lf 3326235) (lf 11289668611578937106450)) (node (lf 105565935550622) (lf 134155989721284) (lf 105563585773596) (lf 105565935550622))) (node (node (lf 46731190509587) (lf 6376005711) (lf 9445818464106941382832) (lf 125359358771296)) (node (lf 53330676293663) (lf 8191327264458147414166) (lf 563017030879117372) (lf 53330676293663)) (node (lf 16510279830) (lf 69825498701911) (lf 3211591) (lf 16510279830)) (node (lf 55531042021381) (lf 7047274597) (lf 125354929586206) (lf 55531042021381))) (node (node (lf 47830433718291) (lf 8781650092566125265038) (lf 2056439) (lf 47830433718291)) (node (lf 123705863905425) (lf 1008925627905638552) (lf 9445881521099734106302) (lf 123705863905425)) (node (lf 4228341811) (lf 140202833862871) (lf 3342691) (lf 4228341811)) (node (lf 47833655336967) (lf 132506789404873) (lf 2064508) (lf 47833655336967)))) (node (node (node (lf 2483200005) (lf 7969930299079227113608) (lf 139104396091597) (lf 139650057355316)) (node (lf 18143619751945) (lf 5839151123) (lf 974903) (lf 18143619751945)) (node (lf 4228243495) (lf 53332555767837) (lf 3252619) (lf 4228243495)) (node (lf 69823350956079) (lf 9445746396616225063072) (lf 100065759117336) (lf 69823350956079))) (node (node (lf 112710479126669) (lf 7315497029) (lf 140203907735759) (lf 116561655005256)) (node (lf 8117414157133615890572) (lf 9003002017000365523092) (lf 8389615675) (lf 8117414157133615890572)) (node (lf 12617949332) (lf 139103322218653) (lf 3309863) (lf 12617949332)) (node (lf 292768064666468384) (lf 4353927054535982596166) (lf 125354795368476) (lf 292768064666468384))) (node (node (lf 46730922074117) (lf 5302181903) (lf 1007735) (lf 139653010145376)) (node (lf 53328528744465) (lf 9076798001593970114710) (lf 9445872513899808129212) (lf 53328528744465)) (node (lf 4362526745) (lf 69825498701855) (lf 3244363) (lf 4362526745)) (node (lf 117111747322053) (lf 7047274537) (lf 139648580960286) (lf 117111747322053))) (node (node (lf 47830836371475) (lf 62127843418185) (lf 1024117) (lf 47830836371475)) (node (lf 10846928735012546469894) (lf 6376087635) (lf 9408965512754617893054) (lf 10846928735012546469894)) (node (lf 68723570860061) (lf 140202699612375) (lf 3285391) (lf 68723570860061)) (node (lf 12027736550504854511622) (lf 132506789388457) (lf 105564391079976) (lf 12027736550504854511622)))) (node (node (node (lf 2617434119) (lf 647245) (lf 138554371768524) (lf 125356540198966)) (node (lf 720660063086346376) (lf 1744981) (lf 7986798679) (lf 720660063086346376)) (node (lf 62125695688745) (lf 51132995575837) (lf 3350935) (lf 62125695688745)) (node (lf 69823216672815) (lf 59930162520133) (lf 126454038577176) (lf 69823216672815))) (node (node (lf 44533509398543) (lf 15906513101) (lf 1974385) (lf 131954818023496)) (node (lf 3468267126628559306766) (lf 52232641372183) (lf 16980599003) (lf 3468267126628559306766)) (node (lf 134153036538004) (lf 9298167940976811344028) (lf 3195187) (lf 134153036538004)) (node (lf 1153027620096835744) (lf 131407277777095) (lf 139648446742556) (lf 1153027620096835744))) (node (node (lf 46732801122309) (lf 14027448519) (lf 1007699) (lf 139653278580836)) (node (lf 88521357598865) (lf 123709622509769) (lf 69827243663423) (lf 88521357598865)) (node (lf 450585) (lf 52232641437727) (lf 3178833) (lf 450585)) (node (lf 116561924391109) (lf 7047258153) (lf 1572928) (lf 116561924391109))) (node (node (lf 47832447049751) (lf 62128917192721) (lf 8389566549) (lf 47832447049751)) (node (lf 15570698409) (lf 16846135515) (lf 141304358904033) (lf 15570698409)) (node (lf 68723839311901) (lf 1843297) (lf 3219847) (lf 68723839311901)) (node (lf 117661570236615) (lf 68727060930661) (lf 131952670539816) (lf 117661570236615)))) (node (node (node (lf 40134925950983) (lf 1695949) (lf 69826572574799) (lf 139650191573046)) (node (lf 972865490711117960) (lf 522464291522641940) (lf 17114783959) (lf 972865490711117960)) (node (lf 132504104607913) (lf 123709890978005) (lf 3227927) (lf 132504104607913)) (node (lf 106115691372703) (lf 4280113054993776934948) (lf 86871887822876) (lf 106115691372703))) (node (node (lf 3422740499) (lf 15906611405) (lf 508967238012370992) (lf 139652204838996)) (node (lf 35736342749213) (lf 531472590289027094) (lf 68727732019293) (lf 35736342749213)) (node (lf 4353710854812276670486) (lf 53332690034775) (lf 3309887) (lf 4353710854812276670486)) (node (lf 55531042054213) (lf 135255501365446) (lf 105563719991326) (lf 55531042054213))) (node (node (lf 117110136316053) (lf 16040714439) (lf 4501537042519412064306) (lf 138554572243056)) (node (lf 106113677893785) (lf 123709622493337) (lf 572024230804963390) (lf 106113677893785)) (node (lf 532521) (lf 105785658223678075989245982) (lf 3211615) (lf 532521)) (node (lf 1630279) (lf 7047028777) (lf 1835104) (lf 1630279))) (node (node (lf 118208171548823) (lf 123709085556937) (lf 16980549845) (lf 118208171548823)) (node (lf 163831125229612) (lf 1810525) (lf 141304224686273) (lf 163831125229612)) (node (lf 106115557138589) (lf 53332622934048) (lf 98965710602256) (lf 106115557138589)) (node (lf 1646665) (lf 68727060930605) (lf 105565196386356) (lf 1646665))))) (node (node (node (node (lf 141838207991812) (lf 468418346611146760) (lf 13429788191944442740780) (lf 126455917625396)) (node (lf 117659959230615) (lf 6107603027) (lf 1040503) (lf 117659959230615)) (node (lf 7315365933) (lf 68725718605853) (lf 3187075) (lf 7315365933)) (node (lf 138551351550108) (lf 9445746397716005191840) (lf 86871619387416) (lf 138551351550108))) (node (node (lf 92919001391241) (lf 5436448837) (lf 13503584177088541343790) (lf 131954281152576)) (node (lf 103914654638229) (lf 8117540287063797563540) (lf 2056315) (lf 103914654638229)) (node (lf 1482805) (lf 139103322218709) (lf 3227941) (lf 1482805)) (node (lf 139650863194270) (lf 134156258156740) (lf 109961632350236) (lf 139650863194270))) (node (node (lf 46732801122323) (lf 7449747535) (lf 9445818463007429755056) (lf 126458870415456)) (node (lf 53328528777241) (lf 9076798002144061571222) (lf 563013732344234044) (lf 53328528777241)) (node (lf 4362526773) (lf 53332690001951) (lf 3227975) (lf 4362526773)) (node (lf 11953868503918762827780) (lf 57731273498697) (lf 126454441230366) (lf 11953868503918762827780))) (node (node (lf 47830836387863) (lf 1712209) (lf 2023635) (lf 47830836387863)) (node (lf 123708011454617) (lf 1008925627771322520) (lf 9445881521099733975230) (lf 123708011454617)) (node (lf 1548349) (lf 123710025162911) (lf 3309933) (lf 1548349)) (node (lf 56630687948871) (lf 132506789404841) (lf 2080894) (lf 56630687948871)))) (node (node (node (lf 4630683653) (lf 8560262138234951729288) (lf 139104127590605) (lf 105565330604086)) (node (lf 2214797333) (lf 14430150867) (lf 8523800679) (lf 2214797333)) (node (lf 7449468967) (lf 68725987057741) (lf 3293443) (lf 7449468967)) (node (lf 69823350956063) (lf 6913040483) (lf 105563317338136) (lf 69823350956063))) (node (node (lf 13691388045) (lf 7315628109) (lf 140203773452495) (lf 123158724870216)) (node (lf 1302559) (lf 9003002018649834291348) (lf 8523833435) (lf 1302559)) (node (lf 16376103093) (lf 139103053717709) (lf 3244331) (lf 16376103093)) (node (lf 869299194305052832) (lf 4353927054535982596134) (lf 126454307012636) (lf 869299194305052832))) (node (node (lf 46732801155093) (lf 7449862223) (lf 974931) (lf 126459138850916)) (node (lf 53330676293649) (lf 123709622509781) (lf 9335178535360133824700) (lf 53330676293649)) (node (lf 532535) (lf 69825364451415) (lf 3260747) (lf 532535)) (node (lf 125907840344261) (lf 7584161893) (lf 1376296) (lf 125907840344261))) (node (node (lf 47832446984211) (lf 62128917192777) (lf 958565) (lf 47832446984211)) (node (lf 1384489) (lf 8255168603) (lf 141304359002353) (lf 1384489)) (node (lf 68723839311925) (lf 140202699612319) (lf 3342703) (lf 68723839311925)) (node (lf 118211393167559) (lf 128108474212521) (lf 109962437656616) (lf 118211393167559)))) (node (node (node (lf 4764917767) (lf 745549) (lf 1957999) (lf 126456051843126)) (node (lf 972865490711134356) (lf 51132995510293) (lf 7986798647) (lf 972865490711134356)) (node (lf 35737416605713) (lf 68725718556701) (lf 3178773) (lf 35737416605713)) (node (lf 69823216672799) (lf 59930162274341) (lf 131951596797976) (lf 69823216672799))) (node (node (lf 7674638256168252850312) (lf 14832738501) (lf 62129856946257) (lf 138551887888456)) (node (lf 105014166282383) (lf 531476438915366982) (lf 17114816731) (lf 105014166282383)) (node (lf 1499191) (lf 9298154428528259072156) (lf 3309875) (lf 1499191)) (node (lf 1613893) (lf 1108016365787996358) (lf 1294366) (lf 1613893))) (node (node (lf 83417800140907063963435012) (lf 14966989007) (lf 1007667) (lf 131956831289446)) (node (lf 106113677910169) (lf 123709622509721) (lf 69826438225983) (lf 106113677910169)) (node (lf 532533) (lf 69825364418591) (lf 3211601) (lf 532533)) (node (lf 125358017413317) (lf 7584161865) (lf 1638472) (lf 125358017413317))) (node (node (lf 47832446984199) (lf 101553901283135817486237712) (lf 7852564565) (lf 47832446984199)) (node (lf 15570641032) (lf 14832853147) (lf 141304358904001) (lf 15570641032)) (node (lf 68723570810925) (lf 53332690051153) (lf 85771570872336) (lf 68723570810925)) (node (lf 126457663258823) (lf 62129722662989) (lf 138549740404776) (lf 126457663258823)))) (node (node (node (lf 40133852209157) (lf 1794253) (lf 69826572574767) (lf 109964048269376)) (node (lf 10404369013426366930962) (lf 522468140014665748) (lf 17114783927) (lf 10404369013426366930962)) (node (lf 132504104607889) (lf 139103322218715) (lf 3277079) (lf 132504104607889)) (node (lf 140200686117047) (lf 4280131071041755185188) (lf 1277980) (lf 140200686117047))) (node (node (lf 1220629) (lf 15906480269) (lf 508966138500743216) (lf 131955757547606)) (node (lf 53328528793629) (lf 531476438915268630) (lf 563017031416119388) (lf 53328528793629)) (node (lf 12752183446) (lf 69825498701915) (lf 3350935) (lf 12752183446)) (node (lf 46734143692805) (lf 135255904018630) (lf 109961766567966) (lf 46734143692805))) (node (node (lf 117110136348821) (lf 13893165199) (lf 2023669) (lf 139654083887216)) (node (lf 123705863938201) (lf 119311307448473) (lf 572024230268092478) (lf 123705863938201)) (node (lf 532505) (lf 123710025195735) (lf 3318163) (lf 532505)) (node (lf 47834058006599) (lf 132506789404901) (lf 1867876) (lf 47834058006599))) (node (node (lf 118209782161559) (lf 132506252353741) (lf 16980549813) (lf 118209782161559)) (node (lf 3288703013) (lf 53332555817045) (lf 141304224555201) (lf 3288703013)) (node (lf 139101174472885) (lf 53332622835744) (lf 109960827043856) (lf 139101174472885)) (node (lf 44535120453701) (lf 62129722466349) (lf 109963242962996) (lf 44535120453701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada331c1e3056d 0x1372332c1e70686 0x124c0cb86678952 0x19a614282ba8927) (w 0x19ae25f84550531 0x19b6227845509b9 0xae2337c4f90719 0x76a15cc2bf089e)) (q (w 0x133215fc483090a 0x4c2227c4d108c2 0x78c15c44cd82fa 0x19c61a6849289a3) (w 0x692339c41909b5 0x69627184e9093e 0x19d6233846909c5 0x1324152840903ad))) (q (q (w 0x19de148847d096a 0xa9e1578463054d 0xabe23e84b30991 0xb1a33cc2850535) (w 0x19f603e867b893a 0xb2a33fc4a90985 0x4c2162c2c508ce 0x119426442cb88be)) (q (w 0x18a406d85ca8d03 0x36404d46838c96 0x1a1e1c783ac8d0b 0x1a2625984f30995) (w 0x152a345c05d0551 0x35c2e1468d8aea 0x12cc265468f81ce 0x5fc23f86888d23)))) (q (q (q (w 0x1a561e4843c8d27 0xef234bc1a3027d 0x1a6e0f886998942 0x1a7631586970c1d) (w 0x136234fc4a909b1 0x1a8e15b86a188aa 0x188214fc471053d 0x1a2a352c61f05c2)) (q (w 0x13c4348468b890a 0x1aa61e286448d4f 0x1672355c48709b5 0x146c03c46ad81ba) (w 0x168402e85a88d5f 0x1ac608e81b48b53 0x16aa359c2810719 0x17fa35ac5a705c2))) (q (q (w 0x113a316c62d00ba 0x144429046b78812 0x183402e863c8a23 0x18f624384dc8a43) (w 0x18ee304805d0c75 0x86c298855f0aa1 0x94435146b981fa 0x6840d9424d849a)) (q (w 0x1454299425181ae 0xa3c154453381fa 0x1af624f81428d77 0x132a35fc2850539) (w 0x19f2360c18308fe 0x15c428e467d86e2 0x16402d86008a3b 0x145429145a98b52))))) (q (q (q (q (w 0x165c1e785928a47 0x1b0e0c181308c03 0x1b1630180e70bf9 0xe7207cc11d01f1) (w 0x37431046c7871e 0x3442e146c981be 0x11c435f46cb81be 0x1b3623381448d7f)) (q (w 0x1b3e07b83f10bc5 0x512368c32b0705 0x14c407e46d3893e 0x1b5620c84e08a63) (w 0x88a360c32d0d81 0xe3412d82f3046e 0x10641d642f38716 0x4740d946d7871e))) (q (q (w 0x176c03e85b68db3 0x174c25281448db7 0x1b7e23f86c28dbb 0x6d207cc3f101f1) (w 0x131a370c0dd0302 0x7441d246e387ea 0x86c34685688dcb 0x6dc10046e7884a)) (q (w 0x1bae25984e28dd3 0x14bc376c5710a15 0x1bb42a646ef800e 0x1532376c21b000e) (w 0x114c1cd46f18ae2 0x12441a282b68de7 0x1bde05d80b88deb 0xe62289c5150a25)))) (q (q (q (w 0x12fa28ac29908b2 0x12d423546f98952 0xc34029829a8df7 0x6f430f46fd88f2) (w 0x6f414c46ff8c46 0x1c0e06981b08e03 0x142e286850b000d 0x14362ff81bd0c09)) (q (w 0x1c1630a81bd0c21 0xa7a383c22d097d 0xf6c1024709807e 0x1bbc07e43db84de) (w 0x3f629780fc8ddf 0x14be14d8455097d 0x86a385c4530731 0x1154261454d8a9a))) (q (q (w 0x802387c2990e1b 0xbea388c1bd07a2 0x28625b836f0142 0x1a17dc45709b9) (w 0x6ba1b7c5070a0a 0xc341be41af833a 0x141e1fa84be8a0b 0x68c276471388e6)) (q (w 0x1c5e19882a88e2b 0xd7410d868d0ab9 0x1c66015809c8d1b 0x1b8a38dc0630579) (w 0x8e41d0471d88e6 0x63c26e471f874a 0xd5c15c472186ae 0x11641d6472383c6)))))) (q (q (q (q (q (w 0x106426c4725857a 0x1ca618b829a8e4f 0xeba34ec69d0b79 0xc5c261472b871e) (w 0x1cbe23a872d8952 0x1cc603180670d39 0x1ae2399c25d0865 0xec239ac4210846)) (q (w 0xd5c249473788b2 0x9f613e838c8e73 0x1b7239dc3670715 0xfd4260473d80fe) (w 0x19841ab85ca8e7f 0x78c1d847418c82 0x11b433f4743871e 0x1cde39b82bc8cff))) (q (q (w 0x199a3a2c2fd0cfd 0x1d1e1ab8667890e 0x127c3a4c19f0281 0x1d3601f812c8e97) (w 0xc5c142846d0535 0xf741e686328e9f 0x1b5624386d48ea3 0x18fe31f81e30c69)) (q (w 0xaf23a9c7290b39 0xd5c3a9475583c6 0x1d4e23882850cce 0x19a23abc4710e51) (w 0x17415547598916 0x1d7620c869e8eb7 0x1d6a3afc4a1077d 0x1a3adc485051e)))) (q (q (q (w 0x126c1dc45138a26 0x1a661ef86988ec3 0x1d8e1ec83d50ca1 0x1fc3a087590c81) (w 0x1c82320c06300f6 0x62409f47658922 0x10ea3b4c4e10ecf 0x59c096443b8832)) (q (w 0x1db60f186248ed7 0x133a3b7c38f0761 0x1c823b8c3f3094e 0x1d0a390c4910952) (w 0x67c35e4743892a 0x1cf609b873c8ee7 0xfc02e874f0bb1 0x1cbc2ec47758266))) (q (q (w 0x17942cf8775090a 0x179c0b3817f02fa 0x1dd639e85db0e96 0x17640c4807b0ea5) (w 0x1640a281410bca 0x117c23f8485007e 0x179c3ba812f025a 0x1d4e39e85db0e96)) (q (w 0x1d4c3bac1530ba5 0x5842c447538baa 0xaa23a9c15d0ea6 0x14c39442a9864e) (w 0x67409f447988f2 0x1d4c0ac85d08e53 0x86c37885408ea7 0x1ec34b41c98392))))) (q (q (q (q (w 0x13a423284ea8d2f 0x13ae169875a89d3 0x1b92266c0590999 0xf1c3a146e58902) (w 0x1d0e24a86628de3 0x1992339c48f0ce5 0x19c3914665892a 0x1cc603587308e47)) (q (w 0x1d52126c3530499 0x143c0034755892a 0x1e28480068a1f 0x492284c5350249) (w 0x152410d41258a6e 0x14de2a5821a8a6b 0x86a2a4c54f0435 0x154c10d454b8aa2))) (q (q (w 0x153e2b083908437 0xe422a8c5650721 0x15cc29a43918ac6 0x1e2ba80068a6b) (w 0x14da284c5750a11 0x15c429345378aea 0x14ae2b8852a8a4f 0x151a2a0c5710a81)) (q (w 0x15c42a745478ae2 0x154e2b6856a8a9f 0x143a2a4c56d0a91 0x157c2a5450f8abe) (w 0x149629f85248a97 0x19da28cc53f0a31 0x1244126453f843e 0x131c1f983a6849b)))) (q (q (q (w 0x1586239873e8abf 0x1da22b1c4a30779 0xfc410845658832 0x55c2fd42118502) (w 0x794285456b829e 0x15b615d82b9051a 0x15c632a81bd0c71 0x15ce30a83cf0c31)) (q (w 0x15d61e283cf0cad 0x16860b781750b41 0xe0a33bc4110991 0xee239fc36904f6) (w 0x6dc156475b8856 0xe6c22984be8ed3 0xa1c376477788e6 0x1d3414f47798512))) (q (q (w 0x1dee25984e68e9b 0x101e2a58567080d 0x50a3bec22d053d 0x12940408143833a) (w 0x1dfe1ca845c8103 0xdf23c0c2ff0531 0x1dea3c1c2ff067e 0x6842dd4785893a)) (q (w 0x67c2e647878c3a 0x1e123c3c787033a 0xdc627983710342 0x1dc621c877109b1) (w 0x10e23c2c4f30ef5 0x93c21c478987e6 0x1e361fa83988f17 0x1dda3c7c4a90ac1))))))) (q (q (q (q (q (q (w 0x75a3c8c3f50616 0x2b415687938476 0x11723cac48500be 0x12b426141238246) (w 0x15520b6c16d0f2f 0x150a2aac2770a6a 0x1e6600781c70a26 0x11723bdc1a30ef5)) (q (w 0x70c28a479b871e 0x5a43cb479d8802 0x1e5e00b83b082d3 0x1e7e0bf817d0b65) (w 0x11123cbc0150f2d 0x5fc09744458856 0x18f23d1c47f0f43 0x189a3d2c18b0962))) (q (q (w 0x197a3d3c4ef09e6 0x1e9e3d3862b09fa 0x19823ccc2970f31 0x1e9c32e862909ee) (w 0x8be11783988f4f 0xeda3d4c42b09d1 0x1eae21583e503e2 0x1e5e244838f0f2d)) (q (w 0x13023b7c4890edd 0x13023d6c4030202 0x1bcc3d6470b8e16 0x5fc2f246f38806) (w 0xa3c02f82ac8f5b 0x1ec621686ea8f5f 0x13be23f84ef0d21 0x137a348c1730ddd)))) (q (q (q (w 0x80a226c4e1089a 0xd341be44df8382 0x1e06143878089c3 0x167a3d9c2fd06f9) (w 0x15140f647b582fa 0x1d340b3870e8f6f 0xc2c1fa85148f73 0x17c2cf451588ee)) (q (w 0x1ef60be812c8f77 0x1efe2cf817d025d 0x88a3e0c4ab097d 0xcbc15746fb8df6) (w 0x10041cc432f881a 0x75a200c4730376 0x90c1d647c38472 0x15a42134247848e))) (q (q (w 0x1ee623987b88f8b 0x1eaa1b6c36d0585 0xf9c3ad47ab893a 0x714026829e8eb7) (w 0xed412e81f68f8f 0xce410f8334876b 0xce60658504866b 0x4fa282c4550e85)) (q (w 0x9e41c547c980c6 0x1d76247875c8f97 0x13223e6c25b03f5 0x1f4620487cf89f6) (w 0x1ee23e9c327054d 0x11cc38547b9837a 0x1f5603187668e17 0x7da3ebc1bd0405))))) (q (q (q (q (w 0x1f6616382c906c6 0x17d23edc3f30745 0xdfa3eec5f1079e 0x1b3416447df84de) (w 0x1643de407f80fe 0x1b3602c81328593 0x1f860c7834d0da9 0x17be2f783cb0be5)) (q (w 0x12142f9c05d0265 0x1f9624582ba8fc7 0x1f9e238803f0cf1 0x4fa3f4c3c90875) (w 0x1f5426847eb80f6 0xd1c1bf47ed8cce 0x11dc38047ef818a 0x1fc614182ba8e03))) (q (q (w 0x1a22334c4950cd1 0xa6a3f9c1810662 0x1a428947f5809e 0x93412947f780ca) (w 0x1c9a126c41d03be 0x11cc3c64253891e 0x1c9e14782a4883b 0x111a3c6c2cf0d75)) (q (w 0x6f414f44478502 0x1aae25486aa8ff3 0xb543fdc2810715 0xba4176829a8ffb) (w 0x1ffe03582bc85db 0x1a2a19cc3450671 0xb4c33e480185ba 0x99c1c24803851e)))) (q (q (q (w 0x113e0c0844e870b 0x942370c11d0dc1 0x7441554805823a 0x4741f880f48557) (w 0x11f419884ce900f 0xaa623e82a89013 0x35606a80270129 0xaaa405c4090741)) (q (w 0x16c38b42ab8902 0x38c01b471788fa 0x13fc0738386806f 0x203620c86aa81c7) (w 0xe0a407c36b0711 0x11f43f9481186ca 0xa9423484c88fe7 0x204e23e8231046a))) (q (q (w 0xa6240ac0d906e5 0xb4c35d48178616 0x74439346bb80ba 0x206614082128e4f) (w 0x109a35bc4fb0d6d 0x11f4152481b821e 0x13c4157481d864e 0x120c099481f864e)) (q (w 0x208e015809a9043 0xda43d8482585c2 0x1c5624f87148f63 0xaf2413c4a30281) (w 0x126c1db4829850a 0x6440ca86b8876f 0x20b60c185a49057 0xeb41d8810f01d9)))))) (q (q (q (q (q (w 0x11c02a8512905f 0x20ce185870e9063 0x20d61e583d70cad 0xdb2393c4810e4d) (w 0x130a1b6c49d0526 0xb7c04e483782ee 0x19c15d409d8056 0x158a41cc2850916)) (q (w 0x1243a7483b87c6 0x19e62388678907b 0x6c2350c6a10575 0xb44155483f81ae) (w 0x9740fa42ab851e 0x74415648418772 0x21042b148438902 0x211e0ee883a908b))) (q (q (w 0x1042359c2e10d65 0xb8438c4411847e 0x25401582e28e33 0x95c1c64849812e) (w 0x212e1a2837c84af 0x1dba426c4af08b9 0xb44393476f878a 0x1aee24286ba8e4f)) (q (w 0x1eba39fc4f50e7d 0xf143cb47af890a 0x1d6e24d875a8f2f 0x14fa409c2331025) (w 0xf0c36b43218642 0x1fe252807e8787 0x4ba29fc4990ffd 0x11d438746d788be)))) (q (q (q (w 0x1e7623a879c8e1f 0x4ba386c44b0e19 0x125439247ff88fe 0x10761e7841c8e4b) (w 0x1bca414c48b1051 0xd4c12646f381fe 0x1a8624886a0849b 0xf0a0aec15d0b9d)) (q (w 0xc4c3ce43c3891e 0x1bce23986f28f3b 0x86a126c26b0499 0x1b0a427c2ff0612) (w 0x17ba361c47d00be 0x104405645ef8ea2 0x1bae27886ea8823 0x78c14680650579))) (q (q (w 0x127c3bd4751892a 0x21460f183ac8ef7 0xa0c3b44853871e 0x11aa3b4c2b70402) (w 0xb6c1c14855893e 0x1a5c2e548578502 0x21662cc861b0cc2 0xadc03281e70dd9)) (q (w 0x15741ad40658cd2 0xfdc1cc46698a6e 0xe6622c844b0376 0x112e18987070531) (w 0xa64261800f0d21 0x145c02b46918536 0x3241c0451786de 0x190a383c31104e2))))) (q (q (q (q (w 0x1732321c34d068e 0x170632185c1068a 0x10f212bc257070d 0x101a084c109021e) (w 0x40e21c843d0206 0x1ae20b9c1730985 0xe741cd822d07f2 0x12bc1a784d8880f)) (q (w 0x19c1ab86a0887b 0x19c1a882ba8c87 0x2176278877a90b7 0x217e1bf822906f9) (w 0x1ae217dc45105f5 0xdfc42f8555022e 0x15561f183b888a3 0x3b2430c02701e5))) (q (q (w 0xe3207ec0fd0a56 0xc62431c0e705ae 0xada432c5350ab2 0x219e243835303be) (w 0x78c0f288310aa1 0x1abe00386ae8aa3 0x1532434c0390a2d 0x1bb2435c343067a)) (q (w 0x128c0a2486d8372 0x21c6251855490df 0x7aa439c3df0771 0x1ae243ac54d0a8e) (w 0x1d4c2e7487787fa 0x59c39687ac90f3 0x21ee19483888e5b 0xac170807b0d09)))) (q (q (q (w 0x414083839a90fb 0x7a403b8736820f 0x1960e280648e6f 0x20be417850f0a59) (w 0xfe61fc83f70d71 0x1ee243fc3ed10f1 0xd143f648818616 0xd2421084d88fdb)) (q (w 0x22160f4876e9107 0x12fa1cec00d0739 0x19e2255c4ab05d2 0x1302443c7590116) (w 0x1afa0b5c4ad02d6 0x1ac3ac46bf836e 0x91412482009113 0x6340c585309117))) (q (q (w 0x223e0ce81b2911b 0x113a225c2850895 0x2122227c4ff065a 0x1dc285489180b2) (w 0x1cde075873680ef 0x4360868111075d 0x21a2449c2d91045 0xdac42e4895802e)) (q (w 0x144c0f482bc90bb 0x8bc14c48978fee 0x156c18d422f8386 0x86418d45498a92) (w 0x10f41fa85488637 0xf0c20c843b03ce 0xbfc2a6443b8916 0xadc42f837d0486)))))))) (q (q (q (q (q (q (q (w 0x156e142848b06fe 0x1692416c17f1059 0x22662da85a30ee6 0x13bc26787890c4d) (w 0x133e23f862b0966 0x50a277c1650249 0x186c31485cb0946 0x5f416541438cb2)) (q (w 0xb2e3a581410b6a 0x4b40be80851131 0x226e0b085ce8cb3 0x130244ec48b0879) (w 0x3842e1489f895a 0x89c1c048a181a6 0x406080843e844f 0x199c0b181110335))) (q (q (w 0x492451c67f0d3e 0x112c10d48a58a1e 0x229e1a783530952 0xf43cdc79b03d5) (w 0x86c2a685130a8e 0x5c34f84a90496 0x22ae34b85c29153 0x22b630886970b7d)) (q (w 0x1b7a457c7a30bc9 0x22ac30948b180b2 0x6fc0ef86ec9157 0x22d645885a49167) (w 0x133e314882d099d 0x724291800300f1 0xe17f822b109e 0x1b52416c8b10b39)))) (q (q (q (w 0xc5437648b78ece 0x1b0218ac051060a 0x12cc30985a309e2 0x22e60dc821a8d83) (w 0x137412584af0435 0x92c2a448bb889a 0x18f631e844d095e 0x6e445985511099)) (q (w 0x15460238285037a 0xb8414083eb0415 0x18642328144909b 0x177c23d86b70996) (w 0x21342d844cb89fe 0xcb426546b78b4e 0x132e2ef86b70302 0x1364277824b0a95))) (q (q (w 0xdfa17dc45705f6 0x2c645d82430162 0x58e258816309b9 0x2c618480b1109d) (w 0xe421dbc42b076d 0x12c60ef81e30a96 0x13be2d181810c1d 0x175235bc2e1012d)) (q (w 0xc0c2a648bd833e 0x22f435e48bf8626 0x188c426861e8d7b 0x188e310858f0c4e) (w 0xa6210ac2150635 0x13e4407431b9172 0xadc0078894901f 0x122c23887590532))))) (q (q (q (q (w 0x314357484d850a 0x22e63d6812c912b 0x22ce0dc81e51165 0x16723fdc2e10ff5) (w 0x67c3c248c181b2 0x1cc15e48c3893e 0x183c38a85bc80e7 0x16f238ac4b309e6)) (q (w 0x21ca3bdc60f0ef6 0x139a439c49b0856 0x131a273c49f033e 0x1cc1ad48c58252) (w 0x14dc0e4855d03ca 0x22ac2c840738002 0x1ade06c86b686b7 0x81a18ac0450629))) (q (q (w 0x86a455c2290012 0x145c28980cb044e 0x11c440b4227801e 0x231e01c86ae8a2f) (w 0x179c2f188730bc1 0x45421f48738bbe 0x25208ac4390852 0x1eb40d848c98d1e)) (q (w 0x48a3d6c4f90342 0xe402b4123895a 0x86c0e485190eaa 0x36c2c344ad801e) (w 0x16aa347c68f0b22 0x19e2465c0dd01ce 0xd6c32648cd8616 0x233e03d872886b7)))) (q (q (q (w 0x1332468c5a30b3a 0x1a5c2da48d38906 0x1ae246ac5a30b3a 0x11c40b481730896) (w 0x23663a585d291af 0x1dac26348db8bce 0x10ac30c48dd87ea 0x12f625e877e91bf)) (q (w 0x19823bfc17d0361 0x238632585cb0f5a 0x1ada471c3150539 0x192c3a086370c82) (w 0xe1a35bc5990c36 0x4cc36980910126 0x86a049c47f09e2 0xa6402181c3112e))) (q (q (w 0x11c414287c70536 0xf9c1db47418916 0x189c3a58618876f 0x8321dbc5e1076e) (w 0xa631985810052 0x187a105c3e90415 0xa410586110e96 0xedc1c0826704ea)) (q (w 0x4140744029811e 0x23e1fa8791098e 0x1fdc15e81dd0051 0x1d040db81c30436) (w 0x1f1c14d87010532 0xd0c2458471050a 0xb9443c8589067a 0xa614a82b106ea)))))) (q (q (q (q (q (w 0x67401f80490595 0x18742e0862b119a 0xac4014859b0cc2 0x3a60aa85888053) (w 0x22843bf40298052 0x177434e84f90f0e 0x41602480631132 0x1e1c3a588df09d1)) (q (w 0x8360d188268417 0xaf2165c68311c1 0x70c3348249020a 0x11c4142829b0532) (w 0x3ec07641058916 0x7a428788a50a5a 0xb961c78687075e 0x3ec08788851149))) (q (q (w 0x225c2b782e5084e 0x11743e3829b0076 0x1d4c2458471050a 0xb9422e40fb871e) (w 0x49c07d42e5871e 0x13e4283864a81f7 0x18a21d7c78709d2 0xb9420b83af0a0e)) (q (w 0x11743e3829b0076 0x1d4c2458471050a 0x3ee09380fb071e 0x183a105c4f90415) (w 0x178410585bd041a 0xb2c314420b8bba 0xbbc07d820b0a0e 0xcec23881050432)))) (q (q (q (w 0xa601485890bce 0x3ee27c84f70c91 0x142a014c0e90051 0xaf4028804503d2) (w 0xa143ce829b0a9a 0x1ac2082c48b08e2 0x1dca105c17d01c2 0x1ef42d1420d810a)) (q (w 0x83433c803f0092 0x17542c480af0562 0x836014858902aa 0x19e401f80490cb1) (w 0x8342cd862b02aa 0xa61588029015e 0x554106c14b0b15 0x13c3a585fa8433))) (q (q (w 0x8642c486790597 0x1fd42c742198052 0x166a172c4710bfa 0x864238860d0fea) (w 0xa6142802905ca 0x16fc07cc02b01f1 0x178c27b811d04a2 0x201432e42199102)) (q (w 0x86610c85cb0f4e 0x21ac293808f0bc9 0x86414c81c50386 0x21e40938471050a) (w 0x16da10cc0290ea6 0x3ec2f1811d04a2 0x172c3d6864a85cb 0x1a3c2e782e511ba))))) (q (q (q (q (w 0x11c410c87e70112 0x186210cc0290ea6 0x25403d82e58296 0x6f406b86350056) (w 0x13dc28b86090b92 0xebe01f82850f4e 0x3740d9814b0f0d 0x9442dc80530b3a)) (q (w 0x6ce1d785e3023a 0xfd43c888c5011d 0x1ec0a5861a811f 0x18dc06b802b012a) (w 0x149c047860b0b96 0xa640e281c310d6 0xa1443c81b30e02 0x864014875308e2))) (q (q (w 0x16fa047c679007e 0x9442e187190e02 0x1a3c07d85e3023a 0x1e2a07dc03f0112) (w 0xfd42558669048a 0x192c38c86368367 0xa640e181b30433 0x173c07d84710e02)) (q (w 0x23c3478753050a 0x19e401f80290112 0x1c64380861e811f 0x23c2ea40fb850a) (w 0x39c2ee408f8bce 0x1c6438085d68367 0xa140d981c38bba 0xd1c33c803f10f2)))) (q (q (q (w 0x20620d9c029011e 0x6dc128c02b07e2 0x1c0414c861f0d4a 0x77438d43af8c42) (w 0xb8401582110132 0x23741d78626876f 0x18a42f68471050a 0x3ea1d7c7e70ea6)) (q (w 0xfc02985a50d92 0x19e431087530bda 0xd1c0d983af0bfa 0x1672014c029011e) (w 0x23e45085ab01b6 0x157a07dc8210bbd 0xfc07d41b3836e 0x1b1402988ca875f))) (q (q (w 0x141e0a585d2884f 0xebc287c5d10e96 0x59c2af40298052 0x179a1d7c483025a) (w 0x2082014c6790052 0x52c3074517807e 0xa601485d48a4f 0x1e1c2dd84ef0e05)) (q (w 0x139c0aa852d8b46 0x162402484f30966 0xcec01483470cf2 0x139c36082ca8abf) (w 0x55402484f30966 0x157c14d833b0b12 0x179c0148471050a 0x14c0a5852c8597))))))) (q (q (q (q (q (q (w 0x12cc27387a30ba2 0xd1c19d802909e6 0x109c0e144e78cf2 0x21e414d803f0f46) (w 0xb2c238828509ce 0x35c35641c38052 0x6040d0883e8597 0x109e279859f0b6e)) (q (w 0x11ec0c0832d0d11 0x14c2ee85df0b3e 0x139c3d1829b0ba2 0xa423882850386) (w 0x18743c387ea8053 0xa601485e68387 0x1752196c1550c1d 0x13c2dc40298052))) (q (q (w 0x68c0a044e78b0e 0x1b3a279c49f0347 0x1a5c2dc452d8056 0x16322c0c1570abf) (w 0x16222c3c15f029e 0x17b6014858d82be 0xa432cc14f0ba5 0x186c1d786148cbb)) (q (w 0x237429688ac875f 0x208442c85c50e02 0x22432e81370d2e 0xd1c14288790bda) (w 0x18562388679007e 0x139a32ec0290ad6 0x160424f86790346 0xa41a386150cba)))) (q (q (q (w 0x68c0a7861c8347 0x1e5c11344e78052 0x196c2da8045020a 0x1954424886f01a2) (w 0x166c2e0882100f6 0x49c42c81a30bf2 0xdd43a982b1052a 0xa6433c803f068e)) (q (w 0xcf40af8471050a 0x139c09b80290686 0x68c0ab860c81a3 0xa2068c02901a2) (w 0xedc30c41a38b0e 0xebc1c988dd0e0a 0xfc3a985eb0c26 0x122c14c81b70cf2))) (q (q (w 0xa40a78471050a 0x53c30d422781a2 0x68e01481a3044e 0x15aa113c3e30749) (w 0x195a0d1c0290346 0x37c1f485b1020a 0xac38c83b7041e 0xa640db848b05c2)) (q (w 0x17742eb8471050a 0x3440ee8249056a 0xa1438085ed10f2 0x11c433c803f11ba) (w 0xaf403186d2820b 0x122c0d18285020a 0x18e41db865e820b 0x1c0446e81050c9a))))) (q (q (q (q (w 0x19e401f80d1050a 0x17b443c848b08e2 0x41633c803f01f6 0x1a5c45687b90b89) (w 0xd6c06f87190ae2 0x1634044887911aa 0x59c0ba81310906 0x4141a882ef0986)) (q (w 0xfc0d1813701a2 0xa1401482990cf2 0x55c2c5410588e2 0x41401482b582be) (w 0x18242d086e285df 0x143438c83b701be 0x122c23882850c06 0xcf62e781570726))) (q (q (w 0x12b415e88470c0d 0x1cc28580450072 0x3c24582850a9a 0x37c2d040738c0a) (w 0x8b42ff84c70e32 0xd541a880730372 0x22430686030abe 0xa1414c8105067a)) (q (w 0x34433c803f08e2 0xbbc43c87530052 0x1ce01481570346 0x346170802b0421) (w 0xe8a039c0730bc9 0x1c62082c3ed0812 0x68e2ce85a701b2 0x4ca108c2e104a1)))) (q (q (q (w 0x1cc3f3825188fe 0x1b2c46085aa80e7 0xcf61f8844685df 0xa40ab80730ba1) (w 0x186c0aa85988053 0x183c0aa858e80e7 0xbf403986930b0e 0x168a039c0290616)) (q (w 0x22d21a8c8b1029e 0x17941a883558d26 0xc3418582fd00e6 0x13cc2e540738052) (w 0x1dec20b871486a3 0x4ba1adc693099e 0x16120c1c47f0306 0xd441ad818302be))) (q (q (w 0xc2c1a382fd0676 0x4dc0148377061a 0x2354458885886b7 0x1cc09b835b0112) (w 0xa41a3830b061a 0xd6e07485d280e7 0x16aa10cc2190bed 0x1a4c2ea41a38346)) (q (w 0x120c11343778bca 0x1752113c1b70dfe 0xd6c2e9814f0592 0xd6e01483170b3e) (w 0xdda1d7c6930bc9 0xbf41ad85d3029e 0x1cc2ee435b8052 0x20a4031814486ef)))))) (q (q (q (q (q (w 0xc4c17486690492 0x5121dbc49f0052 0xedc0578145810a 0xd6c24f80730562) (w 0x17843ad85e280e7 0x18c385875507ea 0x4b436981bd02ce 0x37c38c80fb0bae)) (q (w 0x1cc2cf828500b2 0xd6c014831710f2 0x57c314407386ee 0x127c42e8144876f) (w 0x111c1d783b6888f 0x2621dbc2b10b12 0x1792223c02b05c2 0xddc03983b70126))) (q (q (w 0xd6c19d802905fa 0x1ce0af85fc8053 0x1b22014c0290ba1 0x23642ea409382ae) (w 0x39c06f85a486b7 0xede41d862486ef 0x12b635288230c3d 0x52c014815706b5)) (q (w 0x120c09740298052 0xa601485e6899f 0x186a273c83b0cb5 0x1cc21a8c83906a2) (w 0x1d64279c0630ee6 0x2252286c5890ba6 0xdf40078017110e 0x19e401c8299056e)))) (q (q (q (w 0x11c4142850d0eb2 0x60c2d2450d8916 0xc2c17e83510d26 0x1d2c2fe4351861a) (w 0x14342c483510bf6 0x16640c1858486a3 0xc341a8815f0b16 0xd46014850d0616)) (q (w 0x1fd2286c04f0b11 0xa142c4855f88e2 0x16060ad85888ae3 0x154463435186a2) (w 0x163e44485888b0b 0xa6c1be80cb1099 0xd422ccc471050a 0x21221a8c0290b1e))) (q (q (w 0x19e401f837d0176 0x18c1ba82b1052a 0x52c305437d8eb2 0x109c16585b31122) (w 0xa543ac806300ea 0xc3418583750562 0xd441ad887906fa 0xdf41a842cb8052)) (q (w 0x17f2213c8790052 0xc2c31483550296 0x109c1ad82fd061a 0x1662165c2cb06a2) (w 0x60c2e8435582ae 0xc3418585e50b3e 0xd4404482cb06aa 0x3142ad41838052))))) (q (q (q (q (w 0xe402a85850a16 0xa1424582b7002e 0xb2c0ab818286a3 0x180c41086448307) (w 0x109e01487588597 0x109c2e984f30b11 0x175a213c0290b1e 0xa6401580fb037a)) (q (w 0xa1433c803f1192 0x89c3b644f388e2 0x11c41428299056e 0x36425681fd0916) (w 0x1d427986210b7a 0x167a03ac75900c6 0xbf416483af062e 0xd6c43c80750baa))) (q (q (w 0x17440148183084e 0x60e36985d280eb 0xa6014875900c6 0x1d6014814f00e9) (w 0x15ea113c0590b3d 0xb84342435b804e 0x77c45988e2875f 0xc161828471050a)) (q (w 0xa2213c14b0c25 0x1782014c0750296 0x12b62ef80759076 0xdf2279c8250c6d) (w 0xa42f345998616 0x1fdc121821a8053 0x1341bf878310be 0x1d642c483450116)))) (q (q (q (w 0xa1401486f5068a 0x50c03286528117 0x19c3d1848b050a 0x18c3cf84cf0b12) (w 0x1bd400b85d50eb2 0x8ac46683450eb2 0xa6c18682ff053a 0x11c401482850116)) (q (w 0x19c39485b880cb 0x1942fe858b0bf6 0xa41a2875900c6 0x19601483450b1e) (w 0x22e2f083e90ac5 0x16742d7819d104d 0x229c44b85d30f7a 0x134021803f050a))) (q (q (w 0x122c2388589107a 0x3a42ea802906ae 0x10ec41385e08087 0x177c089811d0bc6) (w 0x16dc267819d035e 0x112c43c817d0ba6 0xd5c04784710952 0xa1414d859f0052)) (q (w 0x10c3a7806508e2 0x22bc2e885d501d2 0x228a021c5d10baa 0x134285853b117e) (w 0x1d6400b80390b12 0xadc25484d90496 0x136142848b0052 0x1d6402680670b11))))))))) (q (q (q (q (q (q (q (q (w 0xfc45c404d8b1e 0xe42026c043009a 0x59425e845d0756 0x12a426c8163113e) (w 0x11741d5887480cb 0x1b417d808f9166 0x44400b84710336 0x1364125854b0a7a)) (q (w 0x50e142848b056e 0x50c0378139011d 0x5c125854b00ca 0xc0c14e82b709b2) (w 0x199c33c87590626 0x122c23882850952 0x10c02688af0052 0x16da021c5d10baa))) (q (q (w 0x1404105404d80f6 0x4b439687b4811f 0xc6a09cc02908e2 0x4e20a1c3150a26) (w 0x12c422e4165807e 0x1d3c1138138835f 0x10e02188af02ca 0x11602880450285)) (q (w 0x10e2e880430ba9 0x49209cc1bf10d9 0x1be41ca845d0076 0x3c14b81c902d2) (w 0x4962a584a908e2 0x10a045c08b0bad 0x107c26d41438b1a 0x6f4446840502cb)))) (q (q (q (w 0x4940b988d70df2 0x159c2458285052e 0x12a4238844b0a96 0x184c38c8610824b) (w 0xb2c38c863082d3 0x1401d879a82e7 0x3436381ea800b 0x5cc00280570002)) (q (w 0x21ba002c0891042 0x1d542e985e1009a 0x151425482bd000a 0xbbc1a783530a6e) (w 0x15a002c34506ae 0x1401c80790002 0xa140928299062e 0xd4c1a7835710f2))) (q (q (w 0x148c28c84a90896 0x10c0a18089114e 0x6238848b0052 0x175a002c1bd01f5) (w 0x16fa01dc849088e 0xec03d85c30e32 0xac414a800502d2 0x414e874f05de)) (q (w 0xd5c1a28471050a 0x60a188790052 0xee320807b1059 0xec2d186df0c35) (w 0xee1038019012a 0xec10c88b10345 0x1d4c17785490452 0x80a01dc02909a6))))) (q (q (q (q (w 0x460f282bd0022 0x44026c2510d6d 0xac414b803b062a 0xd1424584d3050a) (w 0xa41a9834f06ae 0x40a1808910f2 0x4400282988023 0xac40268471050a)) (q (w 0x224014834509a6 0x132008c0010286 0x4008829d000a 0x11c426982850562) (w 0x50c0448029068a 0x463a7859e8003 0x2144026c4530ce5 0x178c3f584190312))) (q (q (w 0x21bc2f085df020a 0x15e2db85e500f6 0xa740db81bd0ba6 0x11c42458285007e) (w 0x192c06c84f2820b 0x5ce01583ae824b 0x16dc03d85d70bba 0x4408285d30347)) (q (w 0xd14000803f00b2 0x50c43c802906ae 0x18c422386448003 0x169c35a88228287) (w 0x53c00041c985de 0x22fc34840018086 0x199c03c818d0a3a 0x5c3d287210952)))) (q (q (q (w 0x122c2388285056e 0xe7a0f2c0290eb2 0x4441c88425086e 0xbac21e845d1176) (w 0x81c2848553042e 0x148c28882990076 0x24006851b0a3e 0x1abc03c81bf00a2)) (q (w 0x78c00b87a510f2 0x1d6401c81e5056e 0x122c238828510ce 0x10c00080890052) (w 0x21a4455863c801b 0x12bc09c80450532 0x5c0068765031e 0x1d6401c81e5056e))) (q (q (w 0x122c238828510ce 0x10c00080890052 0xdfc138835a801b 0xb8c42480990176) (w 0xac414a800d06ea 0x21e4000875900c6 0xc0c0d7400d83fa 0x122c23882850952)) (q (w 0x1b4182863c8077 0xa72022c721031e 0x11c4142800d000a 0x1640088104800b) (w 0x5c0228029007e 0xa741158759056e 0x19e4238848b050a 0x168a006c029007e)))))) (q (q (q (q (q (w 0xce42cc87ef00ae 0x6dc0de81ff001a 0x1401f8059053a 0x10c1428001056e) (w 0x21e424584710052 0x8640f381e4800b 0xbbc0b486df0116 0x1d4c35780510392)) (q (w 0xadc00b81dd00c6 0xe4044848b050a 0x20840a1400d8eb2 0x144c007839c8023) (w 0x92c008822f0436 0x63c22984af089a 0x18c43c800d0eca 0x11c414282b7002e))) (q (q (w 0x1d6401c80050916 0x3601480430002 0xd4007c76b0359 0x63c04f8277016a) (w 0x1e429285570fc2 0x1474427853710ea 0x2ec1bf855b0486 0xd5418482ff1092)) (q (w 0xe400683750672 0x18c3d282b1052a 0x122c14282b7002e 0xa402180010eb2) (w 0x3600288790112 0xd623883031151 0xe612881250b95 0x63c03685131175)))) (q (q (q (w 0x440e280350072 0x122c15b801700c6 0x6b2008c22b050a 0x108c39a8451020e) (w 0x1caa01ac38f089a 0xe60c684d501da 0x117401c86d50069 0x1e4001803d071e)) (q (w 0x3a001c2ff0456 0x63c226842308a2 0x14ac43a80030fc2 0xdfc2ad82430a3a) (w 0xdd417f88490176 0x19e414e822b0022 0x1d4c1588295001a 0xadc00b80630f4a))) (q (q (w 0x1d642458471050a 0x22401480430002 0x1842001c00510f2 0x16ec06c800d904a) (w 0x1f42007c1a30c26 0x13cc31f863108fe 0x160a008c09b05c2 0x44072857f01a2)) (q (w 0x45c2ee835b03ba 0x1b5439a8171035a 0x2f42898875038a 0x113431e88bb0496) (w 0x63c03684a7095e 0xac400787210eca 0xadc00b80630f4a 0xa43ac848b050a))))) (q (q (q (q (w 0x167a007c22b05fa 0x19e414e800f0672 0x14001803f00b2 0x10c142800110f2) (w 0x10c2c684710052 0x62e88043029e 0x1552001c1dd0ac5 0x16251883b0e66)) (q (w 0x1782007c417077d 0xd60f1801190de 0x11c4142850d0539 0x9ec1c440398002) (w 0x140436c403d89f6 0x1ca42ea4043833a 0x11603d800102ae 0x16da028c8250bad))) (q (q (w 0x114014805786ae 0x22cc090803a808b 0x1142e9403b837a 0x16240ad8000808b) (w 0x4022858080db 0x15428588be808b 0x1e614e8299008e 0x232c09f800d0c25)) (q (w 0x130420186230b12 0x66c3ae817700ce 0x1940f581570a62 0x152c01d85470a72) (w 0xc0c45f830b0a6e 0x12a422580630312 0x6dc08881dd08f2 0x5c34f824b00f2)))) (q (q (q (w 0xa14238848b056e 0x11c02a86ee801b 0x19fc14d883702c6 0x1a7c00b8111001a) (w 0x12a43338759056e 0xa42458471050a 0x132a006c0450002 0x7ac279861f0832)) (q (w 0x8a411781d5040e 0x137445d8453044a 0x25400c8767089a 0x156410a815706ee) (w 0x1c1b785130a8a 0x1540ee8017088e 0xadc01f804700a6 0xa543ac8063053a))) (q (q (w 0xa42458471050a 0xdd400680450002 0x19604985aa8077 0x212435785130162) (w 0x11c0298055002e 0x18c14e82b7007e 0xa1415882950eb2 0x4014848b08e2)) (q (w 0xee01d8089008a 0x113c056823f005d 0x55c013860f09de 0x168c06f82fd012a) (w 0x18c14e803f00a6 0x423882850eb2 0x3401d861b008a 0x183c06e8848805f))))))) (q (q (q (q (q (q (w 0x18c14e8351007e 0x184c18687590b46 0xa54044803b005e 0x423882850562) (w 0xd2017c039008a 0x1594312403580c6 0x187c068886f0c4e 0x55c01a805101ce)) (q (w 0x1d6403182b703ba 0x4014848b050a 0x1ca42db4035808a 0xd601a806c8073) (w 0xbc0de81e30959 0xa1424582b703ba 0x13f4370402f808a 0x187c31b86350b4e))) (q (q (w 0x1bf42ee403b8a5a 0x4201dc2850076 0xbc0ab803b116e 0x4014875900c6) (w 0x160401a800d008a 0x1532006c5d30002 0xbc2017c0ed0a56 0x4e445d84570166)) (q (w 0xa640dc88670aa2 0xadc00b8831008e 0xa14238829b0916 0x169c06f8050806b) (w 0xadc00b8585006a 0xa43ac8063088e 0xfc245855f008a 0xa14238829b00a6)))) (q (q (q (w 0x212200bc001001a 0x18c01f805300ca 0xa543ac867906fa 0x11400b80010562) (w 0x342b84017801a 0x3643c80170002 0x6006814b0001 0x1752006c8410779)) (q (w 0xfb41d040178f7e 0x87c1b940298812 0xa041c181db04b6 0xd627d821101a2) (w 0x84401a832b03b5 0xee285886a806b 0x8d41c688150705 0x19dc264821d043e))) (q (q (w 0x11e1fd8876808b 0x1baa028c8af0ba9 0xe8a029c42f0936 0xf0a02ac40b039e) (w 0x6dc3ed406583c6 0x1e60c786d480db 0x178a045c4910cc5 0x9541c440938052)) (q (w 0x18c45b409584b6 0x214204fc4910576 0xf7c1d040b1892a 0x2d623d84090167) (w 0x173a05ec47b0749 0x11ec40540e582b2 0x173c1ea85df020b 0x1d8c3ee41078782))))) (q (q (q (q (w 0x45e08e80f48223 0xf04090c02b01ed 0x42c480e50bae 0x3dc01585d6824b) (w 0x173c1ec887281ef 0x41e08380008287 0x4bc30483d90bd1 0x4083811108f6)) (q (w 0x5fc2e84107824a 0x1622083c125020e 0xf04083811181ee 0x2d42f841078002) (w 0xa2092c5ef0bea 0xf0408b402988f6 0xf4c09285e302c7 0x41c0fe83dd07ae))) (q (q (w 0x4442e741078002 0x5a607b85ce824b 0xe920b8c19d0281 0x17420bbc47b0d7e) (w 0x41e083819b82b6 0x68e32883c90c9d 0x41c0bf87ff020d 0x8d433b41078baa)) (q (w 0xbe4051417f8992 0x6b603d85d28147 0x1e6202ac3eb00a9 0x13c43d841af8456) (w 0x7261e88398837f 0x1be20e7c4870d3d 0xa2c42d41db88da 0x7ae24a885283cb)))) (q (q (q (w 0x4820ffc48f1105 0x11d4419412187d2 0x82e24c87368407 0x225a108c46d0985) (w 0x11bc46e4215892a 0xd61708034842f 0x7aa049c47b0125 0xce42d741eb878e)) (q (w 0xd5c03c42198c8e 0x12d418f804480f3 0x1624024859e808b 0x82411881d4844f) (w 0x8a60ae81068413 0x41c117c1570ba1 0x8fe3548646846b 0x128c37a81dd0779))) (q (q (w 0x9463ad85e68497 0x9de2f083c50bbd 0x10ac3b0425184a2 0x412882288503) (w 0x164c1e2859484a3 0xf04142824a852f 0x92e12885dd0002 0x161c0a786cd0b45)) (q (w 0x8d423f85dd0672 0x92e125810704a2 0x22c410c83c50b59 0x41c19c815f052e) (w 0x94411a8001047e 0x10d411480930496 0xf0400188288433 0xe43780630002)))))) (q (q (q (q (q (w 0x4001815f052d 0xf4c2eb4003820e 0x8fe03d85df006a 0x92e1e983c50c65) (w 0x92c31883cb0c9d 0x92c0b980348497 0x134c001823f10de 0x414a82b104a2)) (q (w 0x179a001c2190452 0x161c08340358502 0xf4c07b40038006 0xc0b9c3c10bbe) (w 0x10d404982290002 0x15d40d140038452 0x41c0af86008347 0x8a2001c0010006))) (q (q (w 0xe001800102e6 0x41e2f183cf0bbd 0x400183c102ed 0xe00182350a2e) (w 0x5de31a83c90c65 0x211210cc3e10dc9 0x56c2fe42298946 0x7242a64235856a)) (q (w 0x8fe15d856d0516 0x512128c23103ad 0xac4251823502e2 0x5140ad85fa828b) (w 0x1a840ee800e828b 0x3e1ab84a30572 0x5540a2c1450b11 0xefa0a2c145041a)))) (q (q (q (w 0xf5c21c417184b2 0x98412d83be841b 0x8d623284b506e6 0x21c40ee84170d45) (w 0x88a12dc4911076 0xd5c2de426183a6 0xa0619d80e30c56 0xe3411a800502fd)) (q (w 0x2442ea84ff01c6 0x1ec16e832708fa 0x143f882a8800b 0x18c03d81570502) (w 0xc9c16e887910de 0x1624581450562 0x18c03d800f0b85 0x514002864d10de))) (q (q (w 0x1ec00785b8800b 0x14306886f00c6 0x141c2e84005828a 0x88a002c005001f) (w 0xe3412b832104fe 0x13ec16e83270d66 0x39c0ab85d4846b 0x160028145046a)) (q (w 0x176213fc5d10bba 0xaa613f829d8006 0x173a15ac1350ba1 0x1e8c2e842e382a6) (w 0x88c148846a85d7 0x19dc11c82a685df 0xabe259847d055e 0x180a178c0e70469))))) (q (q (q (q (w 0x56c03942f982ae 0x1740eb87d280e7 0x7e413242fb85ba 0x126c0d2803d016e) (w 0x6fc216836909d2 0xc9c15885e70966 0x1cfc2f3403d84f6 0xf6193803d05b6)) (q (w 0x2de16e80e70cdd 0xc9c16e805d055d 0x38c1b08222834b 0x207c207832705ba) (w 0x200438b8184837f 0x11f419386a70522 0x204c11141f985ba 0xb74073838d008a))) (q (q (w 0x95a022c32708fa 0x612132c2dd01ce 0x37c12c86751002 0xda416e82570706) (w 0x2dc0df817e81bf 0x6fe259832708fa 0x1c9212bc15511b1 0x20d40bb4259882e)) (q (w 0xc9c349850e82ef 0x17540a385d084f7 0xe340488183034a 0x12cc0bf82dd055e) (w 0x112048c32708fa 0x612022c32704ca 0xc9c23e86a7014e 0x14e1b48052814f)))) (q (q (q (w 0x5742ea80e505d5 0x60e23e85f2828f 0x49c0c2c2eb0ba9 0x1624063859e85ff) (w 0x94c22a809e8607 0x94c22a808a813f 0x4be09785d08117 0x1c5c15682df0f25)) (q (w 0x1044056880908d2 0xcc423e805b01ba 0x1742e842538302 0x106c0f38686855b) (w 0xc1614682bc83cf 0x15a407883b10229 0x741168007087e 0xacc1ed82010042))) (q (q (w 0xd0c1a28459051a 0x3e607c85d681e3 0x15ec08ac11b01e5 0x178c2eb82750056) (w 0x1ee03d80d48237 0x1672116c1df047d 0x1ee2d1857700f6 0x174206ac1ad01a9)) (q (w 0x96c2d7423f8fc6 0x16943a585b50116 0xedc307425b8b46 0xace273861c84eb) (w 0x1d430b83e30775 0x20ec46785c680eb 0xac1f782128627 0x8fa109c1d105be)))))))) (q (q (q (q (q (q (q (w 0x21842bd43158296 0x178c138831b823a 0x51c3ef837f0baa 0x11f42f985d084e3) (w 0x1752138c27102ae 0x9c406181470636 0x2fc129859e8187 0x30e13880c30baa)) (q (w 0x4742e9888f0b6d 0x2ec0a385d509fa 0xc6e061831504e2 0x233c2bc80270229) (w 0x51c18a81158ba6 0x175413880c90186 0x175412988d0863f 0xc54061831b063e))) (q (q (w 0x16e406a857c8187 0x55c2d4807b0d86 0x31403dc0cb019e 0xc13883150186) (w 0x1f7c04940c3828e 0x2082065c0c3028e 0x30a067c6090c76 0x1d206ac1470126)) (q (w 0x6041598771082e 0x7740f182750fe6 0x96c198805b0ed2 0x31405f80d504de) (w 0xc540a3848b08fa 0x45203ac0c30196 0xc4c2e940c58192 0x16c3b481dd03c6)))) (q (q (q (w 0xdec17e80c504b6 0x11f42ea809304de 0x32c18a81470916 0x1d403d80750186) (w 0x51c00180cb062a 0x1ee3f185fe80eb 0x1d40a380f90235 0x175a061c5d506fe)) (q (w 0x18c3f240c580ea 0x17434580990506 0x31416f802b045e 0x2663d980c3028e) (w 0x52c03d82ad0139 0x2fc2db407b8176 0x26c02d81ad0b3e 0x2ec16f802b013a))) (q (q (w 0x1d404c807b0bae 0x1bc03b405b828e 0x14dc08787c480df 0x72a03ac1eb0de2) (w 0x2e10282010016 0x1de2dd88c30b79 0x1dc46c86970c1d 0x17040e1862a80ef)) (q (w 0xd1419d82b100ee 0xc540ab805b068e 0x17cc34b85fa80ef 0xc5403b85b708fa) (w 0xd142f3805b068e 0x1504435405b80b6 0xe04100822b0016 0x142c03783048017))))) (q (q (q (q (w 0x8040e081bb10d6 0x2c037c1e30416 0x162203bc1e30916 0x17440ad805b80b6) (w 0x2660af85d480f7 0x16c0af82ff00f5 0x1ee1f786e480b7 0x17f204dc7bb0261)) (q (w 0xf5c088409d8a4e 0x1e140d085b68187 0x51c0b1805a818b 0x32417286088193) (w 0x16c1e081470186 0x2762b5819b013a 0x30e01487e30b25 0x10d40a380930bbd))) (q (q (w 0x442064c05b078a 0xf040a380c307a6 0x174a061c09d00b6 0x30e06180cb82aa) (w 0x1ee0d1807b02ed 0x3560aa87e30b11 0x8642f183d70bad 0x3542b9407b80f6)) (q (w 0x27402d814700f6 0xf242cb407b8186 0x3242f0409d8b2a 0x83c12a81fa8187) (w 0x74416f802b0426 0x68c0bb809d0057 0x1440a2409d8782 0x30c02d84bb02e6)))) (q (q (q (w 0x10d40a38093028e 0x16c0b9858c8187 0x10d404981470186 0x74405e4093828e) (w 0x16c1e081a302ee 0x41c02d40bd8126 0x8640fa405b8126 0x16c438883b04ba)) (q (w 0xac40a3807b017a 0x1d941ab850480b7 0x6dc141881c80f7 0x99c19d82010e86) (w 0x39c16e838d070e 0xe32049c1e3064e 0xabc0d2817f014e 0xc9c23e84b309e2))) (q (q (w 0x28614880a0814f 0x177205ec5210b35 0xbc42ea40c380b6 0x35606185890193) (w 0x13fc13281bf0089 0xac42ea8045864e 0x3562c480d50186 0x56c087c7a10ba1)) (q (w 0x3562ea847d01aa 0x4560f584d709a1 0x46e30880650c31 0x10e408483f7005d) (w 0x4260a780d4805f 0x164423e85f305f1 0x16fa098c05b01aa 0x58e2e485cd00ca)))))) (q (q (q (q (q (w 0x12cc197849f05dd 0x11f401e85d30bce 0x1f34068403d89f6 0x1f2408a417790ae) (w 0x16ec2e281770b7e 0x4561588189031e 0x103406882fb0bfd 0x129c15b87cf03ba)) (q (w 0x1ec3b2866d02ae 0xc9c245847d06ae 0x36406a81470b6e 0x3540a38115046a) (w 0x8d406c84fb064e 0x13ec193817680f7 0xf403d858881a3 0x42409880d50356))) (q (q (w 0xb7405385e6807b 0xf409880d50356 0x1fac08d407b8b12 0x1fa2053c4d302c6) (w 0xfe420380fd01fe 0x79c395889d03d2 0x122c30c84190786 0x16da07fc38f08de)) (q (w 0x29c07f811590fa 0x6240c5818d031e 0x1e42f140a781de 0xcec1c2802e80f3) (w 0x364395889d03d2 0x10641e186d503ce 0xbe24586190b76 0x4542eb80650bc5)))) (q (q (q (w 0x3bc0538079005e 0x16242ef832705ba 0x51c084803d00f6 0xa5a017c13101aa) (w 0xbc0d1824b01a2 0x57c0a382b10262 0x7c26f402f81aa 0x78c3a8882e807b)) (q (w 0x179c13d85d480cb 0xaa03dc0c300f3 0x55c03d402b87de 0x37c0fc822280f7) (w 0xc9c23e86a709e2 0xeca053c81f081e 0x34620c87250276 0xd5c03187290b85))) (q (q (w 0x192420c808b0e4a 0x16c31781e30052 0x18842c8802b084e 0xbc0a3805b0562) (w 0x3442f140d980f6 0xac401585d703c6 0x51c01780290916 0x24a068c07b0b12)) (q (w 0x1fac140409389fe 0x24c313860f013e 0x175c16e832709a6 0xbc01482b10056) (w 0x6240688589028e 0x18d204fc0d900f6 0x175a049c6270126 0x106426d84530162))))) (q (q (q (q (w 0xac4015848b0126 0x16240a3802f0052 0x55c03d80d9013e 0x14dc1ff87e880f7) (w 0x3b407e85290232 0x93439283b3002a 0x106444e848b03c6 0x27200ac18d0316)) (q (w 0x13405840938052 0x180c02e82ca809b 0x24c03d83930b22 0xac402d8147005e) (w 0xcec07185d480bb 0x1e42f185d70116 0x17416e8029064e 0xac40a3802f0056))) (q (q (w 0x2f4099860c80f3 0x1064026409d88fa 0x17fc3168132809b 0x33c00a804c813f) (w 0x29c04e809f029e 0xc01580790356 0x24c03d80ef08fa 0xbc02e80290562)) (q (w 0x175200ac589028e 0x540ad847d021e 0x562f0801502be 0xae2015c4f10121) (w 0xac002402f845a 0xac406480450bfa 0x30c00a814500b6 0xcbc1908222800b)))) (q (q (q (w 0x5401584f100a6 0x16c15480c305ba 0x1160d58015028a 0x5426980350055) (w 0x1141f482a90186 0x21e400a814500b6 0x16240c180050356 0xae11485d2800b)) (q (w 0x1606a815f0009 0x16c0a280a704fd 0x9fc13d8005002a 0x116061801500b6) (w 0xac42c481550055 0x21e4022818307c6 0x1410c8015000a 0x6f428a4005802a))) (q (q (w 0xbdc199401587a2 0xd9416a82c28057 0xa3c16782c2808b 0x14e23182c2809b) (w 0x91c1228459056d 0x1760af832c80b7 0xa7203cc45f0281 0x7bc161407b800a)) (q (w 0x12ec028819a8123 0x24e2c481ab00a3 0x2461b182d50121 0x27616a83630f95) (w 0x176a04fc73d0bb5 0x29e049873d053a 0x24c0538005013d 0x27e12a81f68127))))))) (q (q (q (q (q (q (w 0x1742053c45f0d01 0x24c00740b18296 0x117c029400f8f46 0x131422484c680a7) (w 0x28619180a08127 0x2f6242805f0f19 0xc442ec87af0b3d 0x22a061c2fd0616)) (q (w 0x36c021408b868a 0x32634d85da8087 0x176c067c73d0cb1 0x80403685de81a3) (w 0x1b613780150872 0x33c00684a30cb1 0x8fa006c5e10baa 0x42ec80d582ae))) (q (q (w 0xf042ea85db01b3 0x362ea80cf001a 0xe2c1c382330445 0x37e25b82ee819f) (w 0xfcc1d3826103a6 0x3b607b815c81c7 0x572077c1f10ebd 0x7f407685e107d2)) (q (w 0xa9c17e809281ef 0x175407b800c81fb 0x3de00085d8801b 0x35407683ef02e6) (w 0x3562ea81fd02ba 0x3542eb83cb01b1 0x362c4800d0baa 0x3560db839701f9)))) (q (q (q (w 0xf041e586e50bad 0xf2c1e6816881b3 0xa4c11140ed8782 0x175c02a85e281fb) (w 0xea41e583c904ee 0x175400680d080ab 0x43435c400d8b12 0x812068c459050e)) (q (w 0x6f42ef40ff8796 0xea406c82768213 0x4361f586e481b3 0xf2c08ac3cd0249) (w 0x13208cc0010782 0xf0408a404d83ee 0x88c17a84e2822b 0x9e4111411b8862))) (q (q (w 0xe1c1c5831d064a 0x88c192827c824b 0x13e4092836906c2 0x4c63a385b6824b) (w 0xe209dc1ad0312 0x1d741ab85b7035a 0x179407280f90bc6 0x1cf42ed81fd00f6)) (q (w 0x162446c85e70ba6 0x1f543924039801a 0x4c20a2c419101a 0x1342098c189033a) (w 0x4fc03181ad00ae 0x179401c85d70262 0x179c39e85db00f6 0x16240a585d311b2))))) (q (q (q (q (w 0x59c3a24057801a 0x39c28081b1070e 0x177419d85e305ae 0x6a43388493101a) (w 0x1b6c0cb84d300fa 0x4642ed873d0ba6 0x162400687e30bb2 0x39c41282e280fb)) (q (w 0x4642ed873d0ba6 0x162400687e30bb2 0x35c44982e28263 0x4c42ee86710b6e) (w 0x176c39e85d300fa 0x343f185d90232 0x4ba098c5d10b12 0x19fc2ef81670906))) (q (q (w 0x4fe2e8830b1102 0x1cb414186d70fb1 0xfc02c859f0eae 0x177416b80e7012e) (w 0x1f409885d7027e 0x4642ed84710752 0x342e887e30bb2 0x133419b407d8b12)) (q (w 0x8cc04f836d00a6 0x13e41b2838b070e 0x343f182d701ce 0x59c38640978b12) (w 0xfc097829b0263 0x177c07d8483027f 0x25c2ee830b1102 0x1f8c2ec847103fa)))) (q (q (q (w 0x25e2f285d10b12 0x11c42e8813f0265 0x54c07c85ce81f7 0x174c09582170bc6) (w 0xc2c08c85db0e7a 0x1f8c2ec84830bbe 0x4f2095c589001a 0x3ac038817b01a2)) (q (w 0x1de422d870d02da 0x1640e2829b0b3e 0x4ac096874d007e 0x19f42ef85b70f3a) (w 0xc2c07d84630906 0xb6439e85d308e2 0x1f42f380970bae 0xea424480ed0bca))) (q (q (w 0x1f8c2ec81190bb6 0x1662c480570ba2 0xe1c038c2330235 0xd941c587fd013a) (w 0x1642ee80e709f2 0x127404b85d705b2 0xea42f2807d0bce 0x1f8c2ec81190bb6)) (q (w 0x15c2e88589001a 0x15e006805705d6 0x179201cc14b0071 0x3401c82eb00fa) (w 0x91c1bd40398bae 0x177c2db838f0696 0x3ec23184830cfa 0xc2c08c85db05b2)))))) (q (q (q (q (w 0xbac3f185e50bb2 0x125c2eb80570ba2 0x162401c85e711b2 0x31202cc115001a) (w 0x16203ec33b0696 0xe42f388d90296 0x106c34a4059801a 0x3cc089811d0bc6)) (q (w 0x9a407f801901ca 0x3402b805903c2 0x25c08c85da813b 0xbac3f185d90752) (w 0x342c4809d0ba2 0x114c0ff409780b2 0x1640f083cb075a 0x25c2f38421091e))) (q (q (w 0x1b6c162405980ae 0xcec1a983590bb6 0xe1c038838a812f 0x176c24e83650ff6) (w 0x13e409285d90232 0x175c17080390bce 0x39c02b82410752 0x162400680590bba)) (q (w 0xd941b680ce8073 0xc542ec407185ae 0x13e403885db0232 0x1642ee80e711b2) (w 0x7f40fb8589001a 0xea402b82410072 0x2760e785e480e3 0x272062c07b06a6)))) (q (q (q (w 0x176c16b800f012e 0x1c42f38421018a 0x177401c81fd03ee 0xea4006858900b2) (w 0x32a01cc0570482 0x3202bc15f117a 0x104a02cc1ab02be 0x1bea038c3a10e3e)) (q (w 0x25e1df81f301fa 0x50204ec7bb0265 0x1e241d340c5894a 0x178404585e6819f) (w 0x1642ea88270e96 0x1622045c0c50bb6 0x176c3ef80c10e7a 0x62433385e500f6))) (w 0x16dc45e85e7069a 0x1642ea808b033a 0x8b8ba6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,16979255381),(2,16980287575),(3,216055242866692),(5,17281992426353354334483322461628186656),(6,1572888),(7,2072769),(8,12282151014),(10,4612194980717128228937),(11,134152565817372),(20,139104396026025),(21,9298167940976408625307),(23,292188005152419547238335954948),(26,132506722295934),(27,62871263855890825760325768),(28,843800),(29,29319956398883712532529156),(30,3837377671030823395333),(33,8892344059559316627615),(34,77078097811945002739769542),(35,37783101318059662709833774),(38,609136020865069686926285062344),(40,16979066905),(41,1103503968993730758),(42,13758177383),(43,17114325017),(44,65),(45,35667149065317488052002886),(46,12886392857),(50,160630559239959010381712596869343283822596),(54,4705828547213222039661670631546950),(55,19608222563472465947885090767528075319),(56,1135041262623981797),(57,12886376473),(58,2555860939762476901350322098241609),(59,17282053273582165289494594303381921824),(60,16443228343),(61,2072663),(62,77078356160925524636196943),(63,972895730301067417),(64,118210453495967),(69,62128917127222),(71,8892344059559182409885),(72,9076811512392852299977),(73,68726725247036),(74,9445746396615621009568),(75,76473634987718726865576140),(76,1572889),(77,1098995419684708380),(78,134154714259484),(79,126457864585415),(80,1148538315798208669),(81,14966571163),(83,1153060609405583580),(88,1474615),(89,1099010816069132517),(90,139104396042469),(91,77077323026174809155838105),(94,8302025743299115393181),(97,7932982756736263528541),(98,14429962423),(100,127558852616278),(101,1490969),(103,73752924488045795386130512),(106,534854477731978009061391564837),(108,14295048295),(111,77078097897515594884432076),(113,77078097897521092442570861),(114,1376309),(116,1245239),(119,130857387614409),(120,160632054641734204554010992005388685615145),(123,14227931223),(124,1085473624411021384),(125,1098947034729848884),(128,4169450606598088532013),(129,2515298598550983041090666382344268),(130,139104396050661),(131,16107995241),(132,125350030417989),(134,132506520821961),(135,139104597057588),(136,127554690809880),(139,132506721984681),(144,127007083274393),(145,37783285817029995511898167),(146,77077323008160410176594080),(151,16376102964),(152,103912238186579),(156,27203967239142594794635270),(157,57731853270398469325643830),(161,756674013678059620),(162,453124442385416927456174727238),(178,4686022498755535159343),(181,563013732343963701),(184,1108012515953598662),(194,16979066932),(205,1474585),(215,3431418694817707868166),(217,73752924168291869902020668),(228,508962288800735305),(237,69827377856604),(242,531474789647507481),(257,563003285440069692),(260,116562259927237),(262,508967238280806473),(264,68727664771132),(266,123616465476733266517180420),(267,6678387956154769383516),(268,127008962683081),(269,224306412503116),(275,85772108210197),(276,1044962121505898679),(287,14295441460),(296,125358352957637),(299,17114341401),(300,8818012098225100079126),(304,1031444175731146949),(335,50583239688212),(339,990910679573102740),(341,1031442526463664276),(346,134153036267572),(348,51682885550102),(351,134703866224821),(356,106115020071065),(369,1376311),(373,16980123700),(374,522469789684899860),(377,77379554463061318557016224),(385,85772108308513),(394,14295441463),(410,1135030266232471708),(414,77380144848953015792959657),(440,1148557007630377119),(450,8302034753247350358097),(474,131407277523143),(512,4612154448320548937801),(526,563012082607079492),(546,77380661380308928101482672),(597,563013732344258651),(615,15369470133),(616,463922444504735766),(624,572010485164277791),(629,968391031027835033),(643,1490997),(663,4612208495363965493268),(665,224854020571180),(666,213861052039244),(667,216060075294796),(671,391858252256043033),(672,3252549),(675,3252551),(678,217709342736460),(679,218259904036963),(688,563017031214735420),(704,1245237),(801,572017631654305817),(818,463924093772251215),(819,69827377741886),(821,4612208495363965493316),(829,9408839395470833500310),(835,4353927054535982620742),(836,9408979022452780179644),(838,38084668604606074516504606),(839,869283245211238424),(844,1085494519158988998),(853,69827377872958),(856,9445818439364976648352),(860,3320765255823988736044),(861,990910129817165977),(862,140200014692416),(872,77380587521269540660576461),(875,16577429685),(876,9445818439365110866080),(877,84122773667870),(878,14429634614),(883,33854018585810625662386222),(884,887266306565939270),(886,3320765255821304053764),(889,563007134804353069),(891,8191210140077483212833),(896,454914145604223049),(899,563003284634443793),(900,81919790981188),(901,4612172464368527114300),(903,563000536661000252),(904,4169419070955336572998),(905,563017031214735452),(910,563012082607030332),(913,4685936913317500280857),(915,1031445275377049801),(919,572025877857533981),(924,572025877991710751),(925,77379554463065167451390111),(926,14429905049),(931,572025877991768095),(932,140204242903223),(933,17114341559),(936,463918595274121235),(942,572025879736934494),(943,130857387614406),(951,56631627399206),(952,344406301240456781604946178421155097722960),(954,1490985),(955,4612172464368527310884),(958,490942942623146004),(960,522470889196527684),(967,572025879736918076),(970,4624934147632914851794182187778205),(980,9445881516150925017278),(981,1148550411634532553),(987,14462706768234515324934),(989,117110136283164),(992,563013732344234075),(993,130307430351045),(1003,3837377677628094857224),(1007,508960090515644448),(1009,14295670937),(1010,51682885648406),(1014,55313042283370591749333065),(1019,1842020078028251140),(1020,454914145604149268),(1025,1148536116774953113),(1027,132504641609897),(1030,572025879736934462),(1031,77077323026172059369865375),(1032,77380661308244735987212496),(1035,4612208489316181753924),(1037,13503584177088541343783),(1043,15503704247),(1045,38386715538020300621275180),(1057,8449599694789079015572),(1061,572010485164728352),(1066,1148555360309231799),(1073,77379554481079565961142425),(1074,29017651170518961356374044),(1077,1783478785128718412),(1081,69276749578340),(1084,168),(1085,77379554490085665703985309),(1087,16175145189),(1088,6678284360168126455881),(1093,468426593351049284),(1101,1376281),(1129,1031430429687914649),(1132,17114341430),(1133,12953042998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885736,get4 s1885736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbe0458499005d 0x70403d841d0bc9 0x126415d802f08b2 0xf8c171402f8116) (w 0x12ec26885e100e2 0x1764240808b086a 0xbc2ef83d70002 0xbc03d85e4805f)) (q (w 0x34616480b0805f 0x167a075c8d30161 0x17941bd831101a2 0xbc035858900f6) (w 0x22c02c85d504de 0xbf435d80b0805f 0x1764045826f06f6 0x22a068c02f0bb6))) (q (q (w 0x344076c58902aa 0x77437483a681fb 0x25c3af840f01ff 0x105c2f084a1012f) (w 0x179c3b881138832 0x167c23d81810d12 0xbf4185830d0bca 0x175413780fd06f6)) (q (w 0xf5c01785db00b2 0x178207ec08b091a 0x1dc420c84170ebe 0x2c208ac6890bce) (w 0x167c0c0811508fe 0x1c4418685e503ba 0x176c02c85d5002a 0x177c1bd82fd005e)))) (q (q (q (w 0x22c24683d701fa 0x5f43ca401584de 0x344181814b0ba2 0xbf400a85d9051e) (w 0x3f43ef80bb06f6 0x1642ea826f03fa 0x5601785db0116 0x14dc253830f0e25)) (q (w 0x68424d856909da 0x1bc2db85e10852 0x22c02c85d5068e 0x105c23984ab0676) (w 0x10e40858015049e 0xfd413783d1087e 0xb4c074402f89a6 0x1234017806f8bb6))) (q (q (w 0xd1403740b18116 0x22c00a80b10bce 0x5ac3ca85d080df 0xa3c2cf86b901a6) (w 0xbf4188830f02ce 0x76c2db85610bb6 0x12ac1a684a9068a 0x2c62ef83f508e6)) (q (w 0x5ac04184eb0ba1 0x6ec34686b9015e 0xb0c0ee8201036e 0x176c147867b093a) (w 0x1bc05885e7005e 0x10e4379824f0216 0xfd424684ab087e 0x7f42ef83d108e6))))) (q (q (q (q (w 0x4dc02c85d504de 0x179400a833b0116 0x1be04d85d0805f 0xc4418786b902d6) (w 0x26e26084bf02ce 0xb0c16682d30105 0x6dc057820103ba 0xfcc1fd83a70d1a)) (q (w 0x176c14784810676 0x1304080809a815f 0x5409b826f015e 0x129c21a80710782) (w 0x12042ed828f08d6 0x1794045846d005e 0x93c13080ce8137 0x3a2058c4810482))) (q (q (w 0x33e1a085b71006 0x22c05884d30136 0x1274147846b096e 0x120403883c10bb6) (w 0x9bc00a802f086a 0x10fc08584388137 0x2c404d80cf015e 0x54045813704de)) (q (w 0x10d403883c10bca 0xa3c23584b709a6 0xbc24085db093a 0x97c37b800a8137) (w 0xcec0fe81dd03ea 0x2e1a385b70562 0xc4057c261074d 0x2e425f857b07e6)))) (q (q (q (w 0xcec05d8379019a 0xfcc05740318902 0x10e2057c439085e 0xefc131841701c6) (w 0xcec137800b0172 0x16dc2408393052a 0x87c06f400b868e 0x105c05740b18442)) (q (w 0x3c401d40af8902 0xaf4010801d051a 0x2bc1df81dd040a 0x173c00580630162) (w 0x35c01c85e107c6 0xf0413780ed0112 0x10d4017848100e2 0x541a385b70342))) (q (q (w 0x26c24c80590baa 0x284018400b8116 0x14fc181808708aa 0xe40f180770112) (w 0x11b4005849b0bc2 0x179414a813704de 0xbc24080710782 0x68404582b1086a)) (q (w 0x5404d83470b6e 0x832005c0590baa 0x1aac0c88195008e 0x179c2f285e10832) (w 0x104c07f83be8043 0x12e4110821f0866 0xa3c01084a108d6 0xcfc1a283490bb6)))))) (q (q (q (q (q (w 0x1c41e0800b0bce 0x9bc21a802f0902 0x43a005c0150116 0x1642ea808b0296) (w 0x1bb2005c00b08fa 0x1fe414481c90012 0x222c23b87810e02 0x81c3888013002a)) (q (w 0x17642ef81bd07a2 0xe2010c26f0016 0x15342a381ed02aa 0x81c00980210612) (w 0x43c087111116 0x177c1e88477037a 0x176400a808b04de 0x44c08140218016))) (q (q (w 0x1a242f3834907ae 0x604001847b0bb6 0xc34185859f0bca 0x9bc17e82e90612) (w 0x176400a80590baa 0xbe01083930016 0xd72018c47b012d 0x178401c84190182)) (q (w 0x14dc20b855d0062 0xe4c00a826f0206 0xc62f285db0042 0x2400380390f6d) (w 0xa7c0098289011a 0xc40dc82010532 0x9bc01783810002 0x2c2ec83d708e2)))) (q (q (q (w 0xd2403e85e6800f 0x179c1b885b68013 0x1a009c33f0682 0x176c2f280130012) (w 0x2c2ec83d70002 0x1e02c85d5002a 0x23421c877d0205 0x179c01c83490832)) (q (w 0x1c250849d0bc2 0x1642ea85e50026 0xe040108393002a 0x42ed826f005e) (w 0x1e00585d907ae 0x76c0c88195008d 0x179c406833f0692 0x26250849d0bc2))) (q (q (w 0xa2400e81390401 0xefc09185cf03ba 0x105c02383b907c6 0x136c0b285e10a9e) (w 0xfec2a6882b101a 0xe4c0ed84a907fa 0x7624683d708e2 0x2fc2c480eb0b3d)) (q (w 0x19aa018c3810182 0x1a3201dc1b907f6 0xf5c01d8001003a 0x1b6c173401d88e2) (w 0xed4161803b859a 0xe9c230846309da 0x179c0db83f30342 0xd24445843900da))))) (q (q (q (q (w 0x7f41ba824f0492 0xcec02c85d504de 0x42ed8021002a 0x16dc00585d907ae) (w 0x13b41da82cc80c7 0x162423084630db6 0x2340d083a70746 0xbb42f383f3036e)) (q (w 0x7419f84ab0f02 0x2401885b700c6 0x11c41c085db000e 0x9bc0fe83d70002) (w 0xcec04580590baa 0x8400585d9002a 0xf5c0004007805e 0x1a3200ec00b0bb2))) (q (q (w 0x14a017c1db0956 0xfcc1d384630076 0xc2c0048031005e 0x1642ea81fd06ea) (w 0x742ed80210676 0x81c0dc81b708e2 0x1764102824903ba 0xf5c003808b0016)) (q (w 0x43a004c01504de 0x1d7c2f080390292 0x11ec0098103082e 0x77412480090bca) (w 0xf5c10382050372 0x22c02c85d504de 0xe4c00585d9002a 0x742ed80070042)))) (q (q (q (w 0x260af8050800f 0x1fc3ba400b8072 0x173c004858905b2 0x178406481f107d2) (w 0x175c03d85db0016 0x3dc064400b800e 0x85a009c3e10432 0x17443f185d90616)) (q (w 0xf6400985df01ca 0xe42f081210b9e 0x179400385d70b12 0x176200ac03f0016) (w 0x4b4242817d044e 0x264044803f0266 0x1f9200ec5d1002a 0x176c3fb802190d6))) (q (q (w 0x71c16885430a82 0xc3c0db8459054e 0x1ddc1cf839b05fa 0xbe2ec846d0bae) (w 0x176c2a080690041 0xc3c0d782d1038e 0x158404980d508aa 0x176401781290e16)) (q (w 0x74027804b0082 0x1c2eb83cf07ea 0x5401f800b0bca 0x86c18087c0803b) (w 0x210c1418665042a 0xfcc2098225047a 0x7442ed85e1074e 0x176415582190902))))))) (q (q (q (q (q (q (w 0x11b4027804b0082 0x1392010c03f0bca 0x119c0be80570a06 0x10c4421859f0bce) (w 0x8f418884a70952 0x104c04984c1043a 0xdd40e883a707e6 0x1c41f085e508da)) (q (w 0xbe241813502ce 0x176418581b30e1d 0x120c09a8167005e 0x742ef80210ba2) (w 0x175c21a803f002a 0x2c2f2846d000e 0x1c41f7889a802b 0x1c2eb84350906))) (q (q (w 0x11b4297401d8016 0x177c00e819a8043 0x4c1ec85ce803b 0x162401c85e10242) (w 0x1c2eb85df003a 0x17641858020803b 0x48407285d10fc6 0x862c480390bc2)) (q (w 0x5400e83f502be 0x1c2eb800b0bca 0x17642428016805f 0x179c0ed830b0622) (w 0x5540ad88d90ba2 0x5400e83f50042 0x1c2eb800b0bca 0x1cea003c02f0baa)))) (q (q (q (w 0xb0c041809f01b6 0x17c0c3400b858e 0x562e8812f0266 0x59c0b7817500dd) (w 0x6ac004800c802f 0x41a00ec127030a 0x3ea010c3c100e2 0x167c2ec8317024e)) (q (w 0x10ca017c01d0bca 0x24407781f1008a 0x177a018c46308be 0xc5c01784830e3a) (w 0x742f2859f0bb2 0xf8c44d402f82ce 0x16242b085df00e2 0x179410882fd0d76))) (q (q (w 0x129c21a801d02ce 0xa3c24284a108d6 0x123446d403b805e 0xd7c0264041890e) (w 0x1d2c00540458442 0x11425c84f906ca 0x158417e85df0e4e 0xb3c23284a70422)) (q (w 0x22414780070bba 0x2e2f285e10072 0x9240db82010bad 0x11c1528727048a) (w 0x64417e83070bbe 0x8442b084c1032a 0x179c254880d0eba 0x167c252849d0ba6))))) (q (q (q (q (w 0x178414782cf02ce 0x11b400385dd0076 0xbc24280210bca 0x11aa022c435003a) (w 0xa3c01d80450016 0x61c0b3802f090a 0x78c0a2400b803a 0x174c46c85e10bce)) (q (w 0x175c43c815507c6 0xfcc03883a703a2 0x59c2b084c10bbe 0x2c2ed87e30b12) (w 0x121401085e508da 0xbe00e8187086a 0xbc25482570bcd 0x61c2f287e30b12))) (q (q (w 0x120c010402f803a 0xbc097403b820e 0x49c00085d9090a 0xbe21a801d0076) (w 0x4bc096848500c1 0x176c0058089024e 0x4242eb4045805e 0xc42418317053e)) (q (w 0x178409785d9007e 0x162401c87e3025a 0x49c00385dd008a 0x10d400e85e50b3e) (w 0x2e01785db0016 0x120c2f3878f0bbd 0x49c0aa812f11b2 0x57c2ea800b02fa)))) (q (q (q (w 0x740b384ce803b 0x175c1c28710805f 0xefc01881dd0582 0xbf419d84170bc2) (w 0x1c4c33384db101a 0x179c03c84a90312 0x174c36e804101c2 0x4bc36b85d511b2)) (q (w 0xbc2ef815f02aa 0x177421a801d02ce 0x17640058127000e 0x2600485e4803b) (w 0xb24006401d803a 0xca405e402f8b12 0xbc00385dd003a 0x121404e401d8016))) (q (q (w 0xec00085d90063 0x29400e85db00f6 0x32005c4350016 0x209a00ec00b00e6) (w 0x174c2f080110276 0x56c0a585890072 0x17442f3807b0bca 0xb6c09240118016)) (q (w 0x17440ad80388077 0x2540fa40418016 0x120405880ae808b 0x12e21c83f50bbe) (w 0x105c03d85e507ae 0x13e41948045077e 0x1042f0849b0562 0x74070803b0bae)))))) (q (q (q (q (q (w 0x13600880070bba 0xaec43281310155 0x162403381e5005a 0x28c16e85b70446) (w 0x15ec19d836b06c2 0x9ac139887b071a 0x10bc026826704da 0x178424d8045077e)) (q (w 0xca401d85d70082 0x122c15880a501c2 0x4427c807b0bca 0xa5400385dd003a) (w 0xe3416e8580805b 0x1360738580808b 0x146192831d0445 0x11627c804d0089))) (q (q (w 0x8608384810041 0xa8c15084a708d5 0x1441b4838b0422 0x5e427c804505fa) (w 0x116026807b0bca 0x12a028c25502e1 0x1440fa83bf082e 0x178424d804504ce)) (q (w 0x84026803b0082 0x177421a802d0b3e 0xac400585d1000e 0x4400e807b0bca) (w 0x23640aa8110800f 0xf241eb83cf0286 0x1c2ec80010782 0x1e00e801109a6)))) (q (q (q (w 0x1624008c73d0a0d 0x1c2ed800b0ba2 0x1e00585d102b6 0x14cc023817b0981) (w 0x6c24a80648017 0x13dc3d4401b803e 0x7e11d81d4803b 0x178a010c24300b5)) (q (w 0xb62f28007016a 0x173a01dc0070bc5 0x47c01b404181ea 0x6401182670af6) (w 0xcc0de87d70402 0x7740f985d70b9e 0x1d7c3d583c107ce 0x178443980350856))) (q (q (w 0x178c26985890072 0x201c2e74019800e 0x175c00385e302a2 0x6840aa80188047) (w 0x162200cc19f0ba6 0x174c2ec8155062a 0xf2c0114033833e 0xf0401a85e10072)) (q (w 0xcc00c85db0002 0x174c00385e309a6 0x12142e84019833e 0x5e00b816f0047) (w 0x12243b7881b0d0d 0xde04c800c8067 0xea022c00710e5 0x43401d4035806a))))) (q (q (q (q (w 0x13607c803a8097 0x82028c1170075 0x9400d4021892a 0x9602885d48037) (w 0x16443c80010782 0x2c18c81da8003 0x86c254846d008e 0x1112005c5350ab2)) (q (w 0x1204059404789ee 0x15e03382b880a7 0x11e08e83e7008d 0x1b4202cc6d910f1) (w 0x201c43c405b89f6 0xf94064405f8076 0x18e021887880c3 0x2a2032c05f0bad))) (q (q (w 0xa1440b402b8056 0x1a60be85d080cf 0x1742036c2bf0ba1 0x1eec2e8406f8906) (w 0x1ce44085d080e3 0x174203bc08f0ba1 0xc42e840798186 0xbe01785d08063)) (q (w 0xcf202fc05f006d 0x179203dc501023a 0x2c37340038006 0x6640c9805703be) (w 0x794391864306ae 0xaa005c48b0e8e 0xae19a801f046e 0x2b202bc7090569)))) (q (q (q (w 0x1cbc2cf402b8056 0x1ac403b816700fb 0x1f203bc03b0a02 0x21e2034c16700d2) (w 0x176400785e500ee 0xe42f0407781ce 0xd9400c801d00fb 0x179a00cc03b0112)) (q (w 0x8fc2ee801900ee 0x1cf42e940198bb6 0x13200ec5db05c6 0x474079404d83fa) (w 0x2240174077803a 0x175c383857a805f 0x64026802f0b3e 0x179400e8077004e))) (q (q (w 0xa00cc03b05d6 0x400c400380ce 0x6411f85d88033 0xe401a85e08033) (w 0x600085d8803b 0x9644d815f0049 0x14a013c06d0741 0xee417982090882)) (q (w 0x140407384a10d32 0x1624006807d05ae 0xec43f803b004a 0x174c0c480c4805f) (w 0xd942f381550cce 0x218c1c185890676 0xc94167803b0a02 0xe627a8810806b)))))))) (q (q (q (q (q (q (w 0x7640eb8035006d 0xd602f802f04a2 0xd9c0d3814100b9 0x29c007805b001a) (w 0xe401a85e509f6 0x9443e182cf064a 0x17c01781d903ae 0x14041c6402f8076)) (q (w 0x1624006868f05ba 0x174c39c80cb06ea 0x142f28231046e 0xd601d802f0bb6) (w 0x2c2db80430131 0x45a005c29506ea 0xe6006807d07ce 0x89401a88790016))) (q (q (w 0x7342eb80050bca 0x2e01d802f0bb6 0x110c1e381e304b1 0x1ac023811d0bc2) (w 0x176c01d84f510f2 0x36c4074035805e 0xd42e986bd010a 0xdc0d580b70b12)) (q (w 0x175c2ef800b0bce 0x734118823903a6 0x142005c02f046e 0x2c0fe81d707da) (w 0x1ea01ac03b10f2 0xd42eb804b082a 0x3c005803b10f2 0xbc2ed8001006e)))) (q (q (q (w 0x2e1f880248003 0x18403e81610b9e 0xa017c1d90076 0x11dc00085dd036e) (w 0xbe01785df0bb2 0x12943a584b908d5 0x56c2e98023002a 0x87c00ac28f02aa)) (q (w 0x2c25d802f03ae 0xec00481610b9e 0x4411f400b8bb6 0xbc2ed800b0b12) (w 0xe4072823e8017 0xbc01d80118b12 0xc4442585e6806b 0x56c01888d9018e))) (q (q (w 0xd400085dd02aa 0xbc00580050bca 0xe2002c0350132 0xec1ee85cf004a) (w 0xf04002804b0bae 0x175c00180608017 0x11d41e683dd0bc2 0xa7c027806e8007)) (q (w 0xe40ed83f30742 0x176418580030b9e 0x42ee81b70016 0x141e081050bca) (w 0x13c01340038076 0xc2c335829f07e6 0x36423680550bb2 0x179400085dd036e))))) (q (q (q (q (w 0xe4c022803b020a 0xf04001801d000a 0x80c0b380568007 0x2cc03e400b8616) (w 0x2c14f83f3009e 0x2e238830b0cd6 0xb4014889b00f9 0x1401d801d8bca)) (q (w 0x4c00f802a804b 0x167c2c4807d01ba 0x5e401f804f0baa 0x80c14f816702de) (w 0x12ec185800b00de 0x6dc01d85d9004a 0x1400180010bba 0x2e18880308007))) (q (q (w 0x17541f980170125 0x12041f681170742 0xec0ad800b1136 0x42ee80050006) (w 0x74001803b0022 0x32000c0050076 0xe2f2800f0012 0x162002c0710bb1)) (q (w 0x403c40098a02 0x3e1e280328017 0x173a008c11d0b9d 0xf9c2e7401387da) (w 0x7603783a4802f 0x7e0af80650ba9 0x22403e80170081 0xec044800d0022)))) (q (q (q (w 0x64006402582b2 0x72006c089004a 0x342c040138026 0xa9417a80148033) (w 0x8c14782cf08d6 0x129400184bb0002 0x342c481550ba6 0xc5c14f40158032)) (q (w 0xc070859f0092 0x17640de815f0baa 0x4c2ef801f002a 0x64006858902c2) (w 0x179a00ec03b0002 0x240da819f00d2 0x4400a85d9003a 0x57c2e985d50a02))) (q (q (w 0xec001815502c2 0x2600c800d0b12 0x2042e9800d01d1 0x4600685890132) (w 0x59c0ba80050569 0x6400185d90046 0x179c42a84a70422 0x2c0a684e10ba6)) (q (w 0xa3c00c80230006 0x442db80c10bb2 0x242ee800d0b12 0x13843a485e6800b) (w 0x17540aa85d3094a 0x442db80c1000a 0x177400180190016 0x1600685890012)))))) (q (q (q (w 0x58400980730bbd 0x401d8003003e 0x177400c800d0b12 0x8a4002c0050012) (w 0x15ba004c03b002e 0x1d4007828b042a 0x16da005c75103c6 0x1fb439185dd00c6)) (q (w 0x81401e80210016 0xc003801b0802 0x57c2ea83d30076 0x17840f185df071e) (w 0x5542e981fd0012 0x342c4801f02c2 0x4a001c0050bb6 0x400c800302c2))) (w 0x685890076 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h81 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885736 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1839 u44 44) u164 164),Z2770,Z4039⟩,⟨Z557,Z2054,(R u121 Z2980 121),Z557⟩,⟨(R u21 Z1078 21),Z2332,Z3310,(R u21 Z1078 21)⟩,⟨Z1542,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911,Z1542⟩⟩,⟨⟨Z157,(R u101 Z1895 101),Z2823,Z4070⟩,⟨Z648,Z2144,(R u121 Z3039 121),Z648⟩,⟨(R u57 Z1245 57),Z2361,Z3428,(R u57 Z1245 57)⟩,⟨Z1589,(R (R Z2589 u82 82) u113 113),Z3944,Z1589⟩⟩,⟨⟨Z462,Z1958,Z2888,Z4131⟩,⟨Z784,Z2205,(R (R Z3180 u64 64) u190 190),Z784⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z2386,Z3635,(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨Z1728,Z2647,Z3971,Z1728⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u101 Z1998 101),(R u121 Z2931 121),Z4167⟩,⟨Z819,Z2267,(R (R Z3236 u64 64) u191 191),Z819⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2411,Z3769,(R u60 (R u28 Z1414 28) 60)⟩,⟨Z1771,Z2676,(R u81 Z4004 81),Z1771⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1845,Z2790,Z4046⟩,⟨Z565,(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60),Z565⟩,⟨(R u21 Z1130 21),Z2340,Z3319,(R u21 Z1130 21)⟩,⟨Z1553,Z2485,(R u81 Z3921 81),Z1553⟩⟩,⟨⟨Z186,(R u37 Z1907 37),(R Z2832 u53 53),Z4077⟩,⟨Z718,Z2166,(R u57 Z3106 57),Z718⟩,⟨Z1305,Z2368,Z3500,Z1305⟩,⟨(R (R Z1605 u87 87) u93 93),Z2594,Z3950,(R (R Z1605 u87 87) u93 93)⟩⟩,⟨⟨Z472,(R u37 Z1969 37),(R u57 Z2915 57),Z4137⟩,⟨Z792,Z2220,Z3205,Z792⟩,⟨(R u28 Z1397 28),Z2390,Z3661,(R u28 Z1397 28)⟩,⟨(R Z1735 u33 33),(R u60 Z2652 60),Z3977,(R Z1735 u33 33)⟩⟩,⟨⟨Z521,Z2016,(R u121 Z2940 121),Z521⟩,⟨(R Z904 u17 17),(R u37 Z2278 37),Z3261,(R Z904 u17 17)⟩,⟨Z1504,Z2416,Z3820,Z1504⟩,⟨Z1785,Z2683,Z4017,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1869,(R (R Z2802 u86 86) u117 117),Z4053⟩,⟨Z592,(R u121 Z2096 121),(R u57 Z3011 57),Z592⟩,⟨(R u21 Z1144 21),Z2345,Z3326,(R u21 Z1144 21)⟩,⟨Z1566,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3931,Z1566⟩⟩,⟨⟨Z335,(R u101 Z1932 101),(R (R Z2855 u87 87) u117 117),Z4106⟩,⟨Z730,Z2170,(R u57 Z3118 57),Z730⟩,⟨(R (R Z1337 u89 89) u92 92),Z2374,Z3524,(R (R Z1337 u89 89) u92 92)⟩,⟨(R Z1655 u92 92),(R Z2618 u179 179),Z3957,(R Z1655 u92 92)⟩⟩,⟨⟨Z477,(R u37 Z1974 37),(R u57 Z2922 57),Z4144⟩,⟨Z804,Z2251,Z3210,Z804⟩,⟨(R u28 Z1402 28),Z2395,Z3668,(R u28 Z1402 28)⟩,⟨Z1752,Z2659,(R u81 Z3984 81),Z1752⟩⟩,⟨⟨Z529,Z2029,(R u60 (R u57 Z2949 57) 60),Z529⟩,⟨Z995,(R Z2299 u173 173),Z3293,Z995⟩,⟨Z1514,Z2427,Z3854,Z1514⟩,⟨Z1799,Z2692,Z4026,Z1799⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1879 37),Z2811,Z4061⟩,⟨(R Z615 u92 92),(R (R Z2138 u44 44) u170 170),(R u57 Z3015 57),(R Z615 u92 92)⟩,⟨Z1197,Z2351,Z3420,Z1197⟩,⟨Z1573,(R Z2562 u178 178),Z3938,Z1573⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184),Z4113⟩,⟨Z775,(R (R Z2192 u44 44) u171 171),(R (R Z3155 u93 93) u117 117),Z775⟩,⟨Z1353,Z2381,Z3608,Z1353⟩,⟨Z1723,(R (R Z2642 u83 83) u113 113),Z3964,Z1723⟩⟩,⟨⟨Z497,(R u101 Z1987 101),(R u57 Z2926 57),Z4152⟩,⟨Z810,Z2258,(R (R Z3232 u64 64) u191 191),Z810⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2402,Z3742,(R u60 (R u28 Z1409 28) 60)⟩,⟨(R (R Z1762 u66 66) u97 97),(R u60 Z2665 60),(R u81 Z3996 81),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨Z533,Z2042,(R u57 Z2956 57),Z533⟩,⟨(R (R Z1041 u82 82) u92 92),(R u101 Z2317 101),Z3300,(R (R Z1041 u82 82) u92 92)⟩,⟨Z1519,Z2439,Z3897,Z1519⟩,⟨(R (R Z1815 u67 67) u97 97),Z2766,Z4033,(R (R Z1815 u67 67) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1842 u44 44) u164 164),Z2771,Z4041⟩,⟨(R (R Z559 u67 67) u73 73),Z2064,(R u121 Z2981 121),(R (R Z559 u67 67) u73 73)⟩,⟨(R u21 Z1080 21),Z2335,(R Z3316 u124 124),(R u21 Z1080 21)⟩,⟨Z1545,Z2482,Z3914,Z1545⟩⟩,⟨⟨Z160,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z4071⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z2155,(R u121 Z3040 121),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R u57 Z1248 57),Z2362,Z3430,(R u57 Z1248 57)⟩,⟨Z1598,(R (R Z2590 u82 82) u113 113),Z3945,Z1598⟩⟩,⟨⟨Z463,(R u37 Z1959 37),Z2909,Z4132⟩,⟨Z786,Z2217,(R (R Z3181 u64 64) u190 190),Z786⟩,⟨(R (R Z1390 u89 89) u92 92),Z2387,Z3641,(R (R Z1390 u89 89) u92 92)⟩,⟨Z1729,Z2648,Z3972,Z1729⟩⟩,⟨⟨Z512,(R u101 Z2000 101),(R u121 Z2933 121),Z512⟩,⟨Z820,(R Z2270 u124 124),Z3258,Z820⟩,⟨(R u21 Z1449 21),Z2413,Z3773,(R u21 Z1449 21)⟩,⟨Z1773,Z2677,(R u81 Z4010 81),Z1773⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1865,Z2791,Z4048⟩,⟨Z566,(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60),Z566⟩,⟨(R u21 Z1133 21),Z2341,Z3321,(R u21 Z1133 21)⟩,⟨Z1557,Z2486,Z3923,Z1557⟩⟩,⟨⟨Z187,(R u37 Z1910 37),Z2837,Z4078⟩,⟨Z721,Z2167,(R u57 Z3111 57),Z721⟩,⟨Z1333,Z2369,Z3501,Z1333⟩,⟨Z1606,Z2606,Z3952,Z1606⟩⟩,⟨⟨Z473,(R u37 Z1970 37),(R u57 Z2917 57),Z4139⟩,⟨Z793,Z2221,Z3207,Z793⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2391,Z3663,(R u60 (R u28 Z1398 28) 60)⟩,⟨(R Z1737 u33 33),(R u60 Z2655 60),Z3979,(R Z1737 u33 33)⟩⟩,⟨⟨Z522,Z2017,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z522⟩,⟨Z956,(R u37 Z2284 37),Z3262,Z956⟩,⟨Z1507,Z2418,Z3822,Z1507⟩,⟨(R Z1788 u33 33),Z2685,Z4018,(R Z1788 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1870,(R (R Z2803 u86 86) u117 117),Z4056⟩,⟨Z595,(R u121 Z2102 121),(R u57 Z3012 57),Z595⟩,⟨Z1182,Z2346,Z3327,Z1182⟩,⟨Z1569,Z2541,Z3932,Z1569⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R u101 Z1933 101),(R (R Z2856 u87 87) u117 117),Z4107⟩,⟨Z736,Z2181,(R u121 Z3132 121),Z736⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2376,Z3525,(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R Z1657 u92 92),(R Z2619 u179 179),Z3959,(R Z1657 u92 92)⟩⟩,⟨⟨Z478,(R Z1983 u167 167),(R u57 Z2923 57),Z4146⟩,⟨Z806,Z2253,Z3211,Z806⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2399,Z3670,(R u60 (R u28 Z1403 28) 60)⟩,⟨Z1755,(R u60 Z2661 60),(R u81 Z3986 81),Z1755⟩⟩,⟨⟨Z530,Z2030,(R u57 Z2951 57),Z530⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u101 Z2304 101),Z3294,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1515,Z2434,Z3866,Z1515⟩,⟨Z1808,Z2753,Z4027,Z1808⟩⟩⟩,⟨⟨⟨Z150,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2812,Z4063⟩,⟨(R Z616 u92 92),(R (R Z2140 u44 44) u170 170),(R u121 Z3036 121),(R Z616 u92 92)⟩,⟨Z1225,Z2353,Z3424,Z1225⟩,⟨Z1574,(R Z2563 u178 178),Z3939,Z1574⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184),Z4120⟩,⟨Z777,(R (R Z2193 u44 44) u171 171),Z3158,Z777⟩,⟨Z1358,Z2382,Z3609,Z1358⟩,⟨Z1724,(R (R Z2643 u83 83) u113 113),Z3965,Z1724⟩⟩,⟨⟨Z498,(R u101 Z1995 101),(R u57 Z2928 57),Z4153⟩,⟨Z813,Z2260,(R (R Z3233 u64 64) u191 191),Z813⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2406,Z3746,(R u60 (R u28 Z1410 28) 60)⟩,⟨(R (R Z1763 u66 66) u97 97),Z2666,(R u81 Z3998 81),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨Z544,Z2045,(R u121 Z2977 121),Z544⟩,⟨(R u21 Z1050 21),Z2325,Z3304,(R u21 Z1050 21)⟩,⟨Z1520,(R (R (R Z2456 u44 44) u64 64) u176 176),(R u81 Z3899 81),Z1520⟩,⟨(R (R Z1817 u67 67) u97 97),Z2767,Z4034,(R (R Z1817 u67 67) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1843 u44 44) u164 164),(R Z2776 u53 53),Z4042⟩,⟨(R (R Z560 u67 67) u73 73),(R u57 Z2067 57),(R u121 Z2982 121),(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 Z1081 21),Z2336,Z3317,(R u21 Z1081 21)⟩,⟨(R (R Z1547 u86 86) u93 93),Z2483,Z3918,(R (R Z1547 u86 86) u93 93)⟩⟩,⟨⟨Z161,Z1905,(R Z2829 u53 53),Z4072⟩,⟨Z671,Z2164,(R u121 Z3041 121),Z671⟩,⟨(R Z1256 u17 17),Z2366,Z3449,(R Z1256 u17 17)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z2591 u82 82) u113 113),Z3946,(R (R Z1600 u87 87) u93 93)⟩⟩,⟨⟨Z466,(R u37 Z1960 37),Z2910,Z4133⟩,⟨Z787,Z2218,(R (R Z3182 u64 64) u190 190),Z787⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2388,Z3644,(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨Z1732,(R u60 Z2649 60),Z3973,Z1732⟩⟩,⟨⟨Z516,Z2009,(R u121 Z2935 121),Z516⟩,⟨Z821,(R Z2272 u124 124),Z3259,Z821⟩,⟨(R u21 Z1458 21),Z2414,Z3774,(R u21 Z1458 21)⟩,⟨Z1774,Z2679,(R u81 Z4014 81),Z1774⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1866,Z2793,Z4049⟩,⟨Z576,(R u57 Z2080 57),(R u60 (R u57 Z3003 57) 60),Z576⟩,⟨(R u21 Z1140 21),Z2342,Z3322,(R u21 Z1140 21)⟩,⟨Z1562,Z2487,Z3924,Z1562⟩⟩,⟨⟨Z288,(R u37 Z1911 37),Z2840,Z4103⟩,⟨Z723,Z2168,(R u57 Z3112 57),Z723⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2371,Z3505,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R (R Z1630 u64 64) u160 160),(R Z2615 u179 179),Z3953,(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨Z474,(R u37 Z1971 37),(R u57 Z2919 57),Z4140⟩,⟨Z795,Z2222,Z3208,Z795⟩,⟨(R u28 Z1400 28),Z2392,Z3665,(R u28 Z1400 28)⟩,⟨Z1749,(R u60 Z2656 60),Z3980,Z1749⟩⟩,⟨⟨Z525,Z2023,(R u60 (R u57 Z2947 57) 60),Z525⟩,⟨(R Z957 u17 17),(R u37 Z2287 37),Z3263,(R Z957 u17 17)⟩,⟨Z1510,Z2420,Z3823,Z1510⟩,⟨(R Z1791 u33 33),Z2686,Z4019,(R Z1791 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u37 Z1873 37),(R (R Z2804 u86 86) u117 117),Z4057⟩,⟨(R Z612 u92 92),Z2117,(R u57 Z3013 57),(R Z612 u92 92)⟩,⟨Z1189,Z2347,Z3328,Z1189⟩,⟨Z1571,Z2547,Z3933,Z1571⟩⟩,⟨⟨Z363,(R u101 Z1934 101),Z2859,Z4110⟩,⟨(R Z748 u143 143),Z2188,(R u121 Z3137 121),(R Z748 u143 143)⟩,⟨(R (R Z1339 u82 82) u89 89),Z2378,Z3555,(R (R Z1339 u82 82) u89 89)⟩,⟨(R Z1658 u92 92),Z2626,Z3960,(R Z1658 u92 92)⟩⟩,⟨⟨Z479,(R u101 Z1985 101),(R u57 Z2924 57),Z4147⟩,⟨Z808,Z2254,Z3226,Z808⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2400,Z3689,(R u60 (R u28 Z1404 28) 60)⟩,⟨(R (R Z1760 u66 66) u97 97),(R u60 Z2662 60),(R u81 Z3988 81),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨Z531,Z2031,(R u57 Z2952 57),Z531⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u101 Z2310 101),Z3298,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1516,Z2435,Z3868,Z1516⟩,⟨(R (R Z1813 u67 67) u97 97),Z2764,Z4030,(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z151,(R u101 Z1889 101),Z2814,Z4064⟩,⟨(R Z617 u92 92),(R (R Z2141 u44 44) u170 170),(R u121 Z3037 121),(R Z617 u92 92)⟩,⟨Z1226,Z2356,Z3425,Z1226⟩,⟨Z1585,(R Z2565 u178 178),Z3940,Z1585⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1939 101),(R (R Z2884 u64 64) u184 184),Z4123⟩,⟨Z780,(R (R Z2194 u44 44) u171 171),Z3166,Z780⟩,⟨(R Z1367 u155 155),Z2383,Z3611,(R Z1367 u155 155)⟩,⟨Z1726,(R (R Z2644 u83 83) u113 113),Z3966,Z1726⟩⟩,⟨⟨Z501,(R u101 Z1996 101),(R (R u57 Z2929 57) u185 185),Z4163⟩,⟨Z815,Z2262,(R (R Z3234 u64 64) u191 191),Z815⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2408,Z3752,(R u60 (R u28 Z1412 28) 60)⟩,⟨Z1765,(R u60 Z2667 60),(R u81 Z4000 81),Z1765⟩⟩,⟨⟨Z545,Z2048,(R u121 Z2978 121),Z545⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2329,Z3305,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1538,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901,Z1538⟩,⟨Z1818,Z2768,Z4035,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1844 u44 44) u164 164),(R Z2778 u53 53),Z4043⟩,⟨(R (R Z562 u67 67) u73 73),(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60),(R (R Z562 u67 67) u73 73)⟩,⟨(R u21 Z1085 21),Z2339,Z3318,(R u21 Z1085 21)⟩,⟨(R (R Z1550 u86 86) u93 93),Z2484,Z3919,(R (R Z1550 u86 86) u93 93)⟩⟩,⟨⟨Z184,(R u37 Z1906 37),(R Z2830 u53 53),Z4075⟩,⟨Z709,Z2165,Z3105,Z709⟩,⟨Z1288,Z2367,Z3491,Z1288⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z2592 u82 82) u113 113),Z3949,(R (R Z1603 u87 87) u93 93)⟩⟩,⟨⟨Z469,(R u37 Z1961 37),Z2911,Z4134⟩,⟨Z790,Z2219,(R (R Z3184 u64 64) u190 190),Z790⟩,⟨(R u28 Z1395 28),Z2389,Z3645,(R u28 Z1395 28)⟩,⟨(R Z1734 u33 33),Z2650,Z3974,(R Z1734 u33 33)⟩⟩,⟨⟨Z519,Z2011,(R u121 Z2937 121),Z519⟩,⟨Z822,(R Z2275 u124 124),Z3260,Z822⟩,⟨Z1500,Z2415,Z3816,Z1500⟩,⟨Z1782,Z2680,(R u81 Z4016 81),Z1782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1868,Z2796,Z4050⟩,⟨(R u28 Z577 28),(R u121 Z2093 121),(R u57 Z3010 57),(R u28 Z577 28)⟩,⟨(R u21 Z1142 21),Z2343,Z3325,(R u21 Z1142 21)⟩,⟨Z1563,(R u57 Z2490 57),Z3925,Z1563⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u37 Z1913 37),Z2849,Z4105⟩,⟨Z724,Z2169,(R u57 Z3117 57),Z724⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2372,Z3521,(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R Z1653 u92 92),(R Z2616 u179 179),Z3954,(R Z1653 u92 92)⟩⟩,⟨⟨Z475,(R u37 Z1972 37),(R u57 Z2921 57),Z4141⟩,⟨Z797,Z2250,Z3209,Z797⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2394,Z3666,(R u60 (R u28 Z1401 28) 60)⟩,⟨Z1750,(R u60 Z2658 60),(R u81 Z3982 81),Z1750⟩⟩,⟨⟨Z528,Z2028,(R u60 (R u57 Z2948 57) 60),Z528⟩,⟨Z989,(R u37 Z2290 37),Z3292,Z989⟩,⟨Z1513,Z2424,Z3825,Z1513⟩,⟨Z1796,Z2689,Z4022,Z1796⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u37 Z1875 37),Z2806,Z4058⟩,⟨(R Z614 u92 92),Z2135,(R u57 Z3014 57),(R Z614 u92 92)⟩,⟨Z1196,Z2348,Z3412,Z1196⟩,⟨Z1572,Z2560,Z3936,Z1572⟩⟩,⟨⟨Z404,(R u101 Z1936 101),Z2862,Z4112⟩,⟨Z758,(R (R Z2191 u44 44) u171 171),(R u121 Z3143 121),Z758⟩,⟨Z1341,Z2380,Z3560,Z1341⟩,⟨Z1712,(R Z2641 u113 113),(R u81 Z3962 81),Z1712⟩⟩,⟨⟨Z480,(R u101 Z1986 101),(R u57 Z2925 57),Z4150⟩,⟨Z809,Z2256,Z3231,Z809⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2401,Z3690,(R u60 (R u28 Z1407 28) 60)⟩,⟨(R (R Z1761 u66 66) u97 97),(R u60 Z2664 60),(R u81 Z3994 81),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨Z532,Z2034,(R u57 Z2954 57),Z532⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u101 Z2311 101),Z3299,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1518,Z2437,Z3896,Z1518⟩,⟨(R (R Z1814 u67 67) u97 97),Z2765,Z4032,(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z156,(R u101 Z1891 101),Z2815,Z4067⟩,⟨(R Z643 u5 5),(R (R Z2143 u44 44) u170 170),(R u121 Z3038 121),(R Z643 u5 5)⟩,⟨Z1228,Z2358,Z3427,Z1228⟩,⟨Z1586,(R Z2567 u178 178),(R u81 Z3942 81),Z1586⟩⟩,⟨⟨Z459,(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184),Z4129⟩,⟨Z781,(R (R Z2195 u44 44) u171 171),(R (R Z3179 u64 64) u190 190),Z781⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z2385,Z3613,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨Z1727,(R (R Z2646 u83 83) u113 113),Z3969,Z1727⟩⟩,⟨⟨Z504,(R u101 Z1997 101),(R u121 Z2930 121),Z4164⟩,⟨Z816,Z2264,(R (R Z3235 u64 64) u191 191),Z816⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2409,Z3756,(R u60 (R u28 Z1413 28) 60)⟩,⟨Z1770,Z2674,(R u81 Z4002 81),Z1770⟩⟩,⟨⟨Z548,Z2051,(R u121 Z2979 121),Z548⟩,⟨(R u21 Z1077 21),Z2330,Z3306,(R u21 Z1077 21)⟩,⟨Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3906,Z1539⟩,⟨Z1819,Z2769,Z4038,Z1819⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
