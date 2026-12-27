import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1969105 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046896664) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 97926090784102505085681668) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 1925302) (lf 95118293049477) (lf 95118293049477)) (lf 483375) (lf 100344827939109294114897932) (lf 8892402629997261095088)) (node (node (lf 117108525670533) (lf 17047519332) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 121510599237781) (lf 3178765)) (node (lf 51131384569869) (lf 139100906021045) (lf 121510330736797) (lf 3293515))) (node (node (node (lf 11074183301) (lf 116558836432926) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 1468216364308684866) (lf 1080992019110461608)) (node (node (lf 113811198713999) (lf 17047224384) (lf 113811198713999) (lf 113811198713999)) (lf 12684992677) (lf 14027448519) (lf 16980549845)) (node (lf 118208171548823) (lf 9002839869819446395028) (lf 999917878962077846) (lf 3522845)) (node (lf 34636696870935) (lf 1432179870104240174) (lf 140202833862863) (lf 3514795))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 1324083581831888902) (lf 1477224663142154308) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 14362935368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 101553901283135817486237712) (lf 1139548161054703804)) (node (lf 10330320810210796666888) (lf 101717107974297) (lf 1558297154291458074) (lf 3211569)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 6510321745) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 14362771508) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 12175328519692063703106) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 1884374) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849681) (lf 8855378520966094717072) (lf 8389533761)) (node (lf 32437673615379) (lf 16845873339) (lf 68725718556749) (lf 3178821)) (node (lf 35736342732825) (lf 869299194305118384) (lf 1876069) (lf 17046831120)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 125908377215173) (lf 1071984270166769830)) (node (node (lf 918828891648401540) (lf 12885450816) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925293) (lf 14027432077) (lf 2056437)) (node (node (lf 7822122132367603810436) (lf 16107044971) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328347742228) (lf 9003002018649834406084) (lf 3244303)) (node (lf 121506840682651) (lf 139101174472885) (lf 8265136760400524181660) (lf 3244369))) (node (node (node (lf 4764852231) (lf 15771877406) (lf 4764852231) (lf 4764852231)) (lf 125906229469349) (lf 127008023060679) (lf 1941739)) (node (node (lf 927828394321764486) (lf 1753283) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906349229) (lf 14966972615) (lf 16443416757)) (node (lf 100615985488019) (lf 105015777091735) (lf 119311441764505) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 122610245099679) (lf 3506533))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 114912455614661) (lf 130307497500845)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 132506252353743) (lf 1139544861982818492)) (node (lf 88520954929289) (lf 106115288703145) (lf 14967070875) (lf 3473717)) (node (lf 1318945) (lf 9371810785588751483038) (lf 123710025212065) (lf 85771570872336))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 1333091880732491784) (lf 1925325) (lf 8855513644349823500462)) (node (node (lf 46732801155093) (lf 16913186940) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 14698602707) (lf 794689)) (node (lf 102815008792731) (lf 16845856923) (lf 139103322218715) (lf 3342661)) (node (lf 53330676293661) (lf 869298094524989600) (lf 195719848296484) (lf 98966247473176)))) (node (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 125907840311429) (lf 128108608659625)) (node (node (lf 43432789811215) (lf 14362869824) (lf 43432789811215) (lf 43432789811215)) (lf 3288703013) (lf 15906611405) (lf 2056419)) (node (node (lf 7822230220957885309060) (lf 2080875) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447589) (lf 9003002017000365523092) (lf 3375385)) (node (lf 121506840682637) (lf 103915996946589) (lf 53332690034719) (lf 3539285))) (node (node (node (lf 79187223900077411688054791) (lf 1490979) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 125905692565637) (lf 118211393151111) (lf 1941613)) (node (node (lf 44533509398543) (lf 1884227) (lf 44533509398543) (lf 44533509398543)) (lf 3288719399) (lf 14966972559) (lf 17114816731)) (node (lf 118208171532423) (lf 105015642742935) (lf 123709622493385) (lf 3506473)) (node (lf 105014166282395) (lf 140200686117047) (lf 140202699514015) (lf 3244397))) (node (node (node (lf 40134926082057) (lf 15436415016) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 7969930299079227113608) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 114912724066449) (lf 140204511707326)) (node (lf 119307280490633) (lf 864792845495992488) (lf 1810525) (lf 3522875)) (node (lf 53328528793629) (lf 106115691421857) (lf 123709890896033) (lf 105562780467216))) (node (node (node (lf 7379454317793767399556) (lf 1597622) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 7584194609)) (node (node (lf 99516339626131) (lf 15772418144) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 1744981) (lf 3227907)) (node (lf 120409073901723) (lf 35738221977629) (lf 139103053766813) (lf 3408201)) (node (lf 53330676293649) (lf 1630403) (lf 130307497435301) (lf 109961363914776)))) (node (node (node (node (lf 13221568645) (lf 17046929436) (lf 13221568645) (lf 13221568645)) (lf 319523) (lf 8412634141899923931268) (lf 132506789388489)) (node (node (lf 87420906365063) (lf 12885778496) (lf 87420906365063) (lf 87420906365063)) (lf 11879686309) (lf 1695823) (lf 1859763)) (node (node (lf 100615582834835) (lf 17047715964) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 122609976533143) (lf 3490073)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 140202833862875) (lf 3211615))) (node (node (node (lf 10134610055) (lf 15301640227) (lf 10134610055) (lf 10134610055)) (lf 1026915284316102788) (lf 8486430125394151096454) (lf 139104396091621)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 53331750412361) (lf 2072701)) (node (lf 7895918115861830975622) (lf 855785096552431766) (lf 977398781112287384) (lf 3260715)) (node (lf 122608365609119) (lf 105015911309471) (lf 1843297) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 12215287860) (lf 110512261111943) (lf 110512261111943)) (lf 1035923583082487942) (lf 8560262142083443753096) (lf 140203907735759)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 132506252353737) (lf 1148555359906676926)) (node (lf 7969822190145161576596) (lf 1414164371881811994) (lf 53332555767885) (lf 3244351)) (node (lf 35736342749201) (lf 106115557171361) (lf 1013431976446263456) (lf 123154966773776))) (node (node (node (lf 86321394720901) (lf 15033876576) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 5436448781) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 15436906596) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 186922681532436) (lf 3326211)) (node (lf 981886983952629915) (lf 106115557187765) (lf 139103322218701) (lf 3162443)) (node (lf 106113677910169) (lf 55530505183301) (lf 9003074083391570215076) (lf 15436283928))))) (node (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 117111747322053) (lf 1071984270166999238)) (node (node (lf 112711552835717) (lf 16107618416) (lf 112711552835717) (lf 112711552835717)) (lf 10994736881380318609442) (lf 14027432133) (lf 1085498367919390896)) (node (node (lf 117110136348821) (lf 16108011632) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 119311307415701) (lf 3244301)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 13221666949) (lf 14362591262) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 1468216364241534982) (lf 1049465172316979368)) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (lf 11611185293) (lf 14966989007) (lf 16980549813)) (node (lf 100615582834823) (lf 9002857884217955877012) (lf 999917328870719638) (lf 3359007)) (node (lf 52228882915351) (lf 1432179870104240158) (lf 123710025097375) (lf 3539297))) (node (node (node (lf 13356032135) (lf 2080803) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 1477220814650114056) (lf 132507057627309)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 101553901350691461298487312) (lf 1139548161054572732)) (node (lf 1261025489527685140) (lf 106115288719529) (lf 14967087323) (lf 3244337)) (node (lf 8191210140627843104910) (lf 140200551833759) (lf 6510321697) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 123157382692916) (lf 110511187370117) (lf 110511187370117)) (lf 1333091880732508196) (lf 1695949) (lf 131407143362735)) (node (node (lf 29139004497941) (lf 1753195) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 14430150867) (lf 8389402689)) (node (lf 50031738740763) (lf 12819325083) (lf 68725718556701) (lf 3195205)) (node (lf 53328528777241) (lf 869299194305118368) (lf 59930162274341) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 106113677861009) (lf 117111478853765) (lf 1071983720075411622)) (node (node (lf 918828892453732493) (lf 13087801408) (lf 918828892453732493) (lf 918828892453732493)) (lf 1532079) (lf 14832738501) (lf 2007267)) (node (node (lf 7822230220957885309074) (lf 16108052592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387141674136010772) (lf 8117540287063797563540) (lf 3260687)) (node (lf 103914386186389) (lf 106115557073053) (lf 9298167940976811344028) (lf 3391829))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 125905424130181) (lf 118210990497927) (lf 1958123)) (node (node (lf 927837190414786694) (lf 15033983072) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218125) (lf 16040714439) (lf 17114833147)) (node (lf 118208171532435) (lf 101717107859607) (lf 123709622509769) (lf 3309863)) (node (lf 86441664369572614550798350) (lf 140200686117051) (lf 140202699612319) (lf 3539301))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 114912455614601) (lf 139104127393965)) (node (node (lf 10403094675) (lf 17047289928) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 123709085573265) (lf 140204578824383)) (node (lf 119307817394327) (lf 106115288703129) (lf 14698569883) (lf 3506485)) (node (lf 18144022470681) (lf 1581121) (lf 123710025179297) (lf 86871082516496))) (node (node (node (lf 110512261243017) (lf 17047126068) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 1695939) (lf 9372026984762365821102)) (node (node (lf 46732801187861) (lf 2080982) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 14430134419) (lf 3162371)) (node (lf 120407194837147) (lf 9224227824150620029082) (lf 123709890977949) (lf 3211591)) (node (lf 35736342700049) (lf 565315) (lf 1603340847750348836) (lf 12215058456)))) (node (node (node (node (lf 9463472261) (lf 15436316700) (lf 9463472261) (lf 9463472261)) (lf 7084274890716363292816) (lf 125908377182341) (lf 132506789404873)) (node (node (lf 25840603750407) (lf 123158187999296) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 14832738445) (lf 2056403)) (node (node (lf 1237015) (lf 2081003) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 9003002018649834291348) (lf 3408153)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 53332689936415) (lf 3539291))) (node (node (node (lf 10134560903) (lf 12885426211) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 127007486173319) (lf 68727060930661)) (node (node (lf 82209907356971112272592904) (lf 1884355) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228259887) (lf 16040714383) (lf 17114816699)) (node (lf 118209782210711) (lf 855785096552530086) (lf 123709622493337) (lf 3522857)) (node (lf 122606352326811) (lf 106115691307167) (lf 8265145767599913156766) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 131952670539816) (lf 110510650499207) (lf 110510650499207)) (lf 127005875298439) (lf 8560226109437932765320) (lf 140203907735783)) (node (node (lf 14161207443) (lf 15436775508) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 132506252353741) (lf 140204511576254)) (node (lf 119307817394313) (lf 864792845495894168) (lf 53332555817045) (lf 3244349)) (node (lf 18144022437905) (lf 106115691389089) (lf 1013431976714764496) (lf 13087408144))) (node (node (node (lf 9887652997286160605188) (lf 13423263816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8560118009301034123428) (lf 1679437) (lf 132507192107241)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 132503030800529) (lf 51132995510293) (lf 3252619)) (node (lf 120409073868947) (lf 68723570810909) (lf 123709890928845) (lf 3457353)) (node (lf 88521357631633) (lf 1728707) (lf 9003074085041039229124) (lf 14362542104)))) (node (node (node (node (lf 10000375941) (lf 12215107614) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 8412670170696942895236) (lf 132506789388457)) (node (node (lf 113809185431687) (lf 15772155968) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 5436465223) (lf 1728691)) (node (lf 118207768879251) (lf 6936804533563976614036) (lf 999917878962176198) (lf 3522841)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 123710025162959) (lf 3318163))) (node (node (node (lf 11208351879) (lf 1884195) (lf 11208351879) (lf 11208351879)) (lf 1026919682362613892) (lf 8486466154191170060422) (lf 132507057823949)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 53331750412305) (lf 139105067180253)) (node (lf 1253401) (lf 855784546461073558) (lf 1008925627771322520) (lf 3309867)) (node (lf 87421577519247) (lf 140200551866551) (lf 6510338141) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 105565196386356) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531652230) (lf 647245) (lf 140203907735727)) (node (node (lf 1220629) (lf 17047388244) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 123709085524113) (lf 1024113)) (node (lf 7969822186296669536392) (lf 12819341499) (lf 68725987057749) (lf 3277119)) (node (lf 53328528793617) (lf 106115557105825) (lf 1013430876934635680) (lf 125353990062096))) (node (node (node (lf 95117487743109) (lf 15302312036) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034107016) (lf 6241755205) (lf 132507057660081)) (node (node (lf 99516071190661) (lf 15772450916) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 1531274456545656852) (lf 3350935)) (node (lf 981886983818403986) (lf 106115557187741) (lf 123709890863261) (lf 3195211)) (node (lf 123705863954585) (lf 55531042054213) (lf 131407277777095) (lf 15771828248))))) (node (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 125907840344261) (lf 1071984270166999206)) (node (node (lf 112711552966797) (lf 16912924796) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 14832771277) (lf 1085498367650955440)) (node (node (lf 117110136283269) (lf 16913318012) (lf 117110136283269) (lf 117110136283269)) (lf 169328817643556) (lf 134705007206597) (lf 3326221)) (node (lf 88521223397525) (lf 106115557138605) (lf 139103053652125) (lf 3457357))) (node (node (node (lf 13221798021) (lf 123155906297886) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 118211393167559) (lf 1080992018976014504)) (node (node (lf 113811198828687) (lf 14228676692) (lf 113811198828687) (lf 113811198828687)) (lf 15906218149) (lf 16040730831) (lf 16443547861)) (node (lf 118207768879239) (lf 9002857885867424645268) (lf 123709622509781) (lf 3522847)) (node (lf 52231030431767) (lf 1432179870104141854) (lf 140202833862815) (lf 3391845))) (node (node (node (lf 1122313) (lf 12215189544) (lf 1122313) (lf 1122313)) (lf 96218610196615) (lf 1477224663142154248) (lf 139104127590605)) (node (node (lf 1812111379) (lf 15436677192) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 123709085573321) (lf 1139548160517701820)) (node (lf 1261025489527685128) (lf 106115288719513) (lf 16846135515) (lf 3309873)) (node (lf 8191210140627843072142) (lf 140200551768223) (lf 12986944728738600452128) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 15436513332) (lf 110512261111941) (lf 110512261111941)) (lf 1333088032240467976) (lf 1679555) (lf 140203773255855)) (node (node (lf 46731190542357) (lf 1925334) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 14698586323) (lf 925793)) (node (lf 10404369013426366930962) (lf 16845889723) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 35736342732817) (lf 869299194305052832) (lf 195720318328900) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 125907571875973) (lf 132506789404901)) (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (lf 128655344124076) (lf 15906480325) (lf 2007251)) (node (node (lf 7822230218758660702340) (lf 16912449643) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 9003002018649834406036) (lf 3457297)) (node (lf 103914654638229) (lf 139101174472877) (lf 9298154428528259072156) (lf 3473749))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 127007083520135) (lf 1925347)) (node (node (lf 927837191354310790) (lf 15301640259) (lf 927837191354310790) (lf 927837191354310790)) (lf 8707709976289488437388) (lf 13893165199) (lf 16980599003)) (node (lf 118209782145171) (lf 105015642841239) (lf 123709622509721) (lf 3408169)) (node (lf 86441664369572614550765582) (lf 106115691372719) (lf 140202699579599) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 14362673192) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774343) (lf 128106595131529) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 14363033684) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 123709085556937) (lf 140203773386943)) (node (lf 119309428007063) (lf 101716973658265) (lf 16846119067) (lf 3522869)) (node (lf 18144022470673) (lf 106115691421881) (lf 123710025113761) (lf 92368640737296))) (node (node (node (lf 7379454313395251101828) (lf 12886392896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521160357) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833297) (lf 14698569875) (lf 3187075)) (node (lf 120407060603027) (lf 1548349) (lf 139103053766869) (lf 3227975)) (node (lf 53328528744465) (lf 581699) (lf 130307497681093) (lf 105563317338136)))) (node (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 8412670172896167502018) (lf 132506789404841)) (node (node (lf 43432789794823) (lf 125357211287616) (lf 43432789794823) (lf 43432789794823)) (lf 3288702989) (lf 15906480269) (lf 2056371)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 101716973625493) (lf 122610110881943) (lf 3424537)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1576312102422429726) (lf 3244381))) (node (node (node (lf 11208302727) (lf 1753123) (lf 11208302727) (lf 11208302727)) (lf 810742502202318980) (lf 127008023044231) (lf 68726792429645)) (node (node (lf 82209907429036952849055752) (lf 16107044931) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719375) (lf 8781650092566125265038) (lf 16846119099)) (node (lf 118209782145159) (lf 855785096552530070) (lf 119311307448473) (lf 3162411)) (node (lf 88521357582479) (lf 140200686117039) (lf 9371954918371161129118) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 138549740404776) (lf 92919001325703) (lf 92919001325703)) (lf 819750800968704134) (lf 8560262138234951729288) (lf 132507192058063)) (node (node (lf 12013756563) (lf 15772319828) (lf 12013756563) (lf 12013756563)) (lf 91882494649641645491191824) (lf 123709085556881) (lf 1148555359906676926)) (node (lf 6789122479188201341064) (lf 864792845361676440) (lf 53332555816989) (lf 3326269)) (node (lf 35736342749209) (lf 106115691323553) (lf 1013431976714764448) (lf 109960827043856))) (node (node (node (lf 9887797121270329483268) (lf 14228570196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 5436448837) (lf 132507192107217)) (node (node (lf 117110136283283) (lf 138553498501216) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607889) (lf 186923151433796) (lf 3285391)) (node (lf 837756402579759250) (lf 95509714830349899919687724) (lf 139103322218709) (lf 3490121)) (node (lf 106113677910173) (lf 1859779) (lf 9003074085041039229092) (lf 123155503644696)))) (node (node (node (node (lf 11074117765) (lf 105563719991326) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 8412670172895966150788) (lf 132506789159081)) (node (node (lf 96217938927759) (lf 131954281152576) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 5436465167) (lf 1126034062429536434)) (node (lf 87421443301511) (lf 9002857885867424759972) (lf 999917878962176150) (lf 3244315)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 140202833862871) (lf 3408225))) (node (node (node (lf 13355835527) (lf 1925155) (lf 13355835527) (lf 13355835527)) (lf 1026919682631049348) (lf 1646665) (lf 132507057823917)) (node (node (lf 7674638256168252850316) (lf 2080835) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 53331750363153) (lf 139105067180221)) (node (lf 13745439023113) (lf 106115288719541) (lf 6241869851) (lf 3326251)) (node (lf 105014031999119) (lf 140200551866527) (lf 6510338129) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 745549) (lf 132507191861423)) (node (node (lf 15944596496403) (lf 15034138720) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 132505178546321) (lf 1024097)) (node (lf 7969822190145161576584) (lf 12685107379) (lf 53332555767837) (lf 3350935)) (node (lf 53330676293663) (lf 106115288670369) (lf 15504023779) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 1884342) (lf 95118293082253) (lf 95118293082253)) (lf 385069) (lf 7315497029) (lf 1085498367919587536)) (node (node (lf 117110136316053) (lf 131956697071716) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 117112149942421) (lf 3547567)) (node (lf 981886983952621714) (lf 139101174472891) (lf 139103322218653) (lf 3244363)) (node (lf 123708011454623) (lf 55531042086981) (lf 131407277777063) (lf 131951596797976))))) (node (node (node (node (node (lf 1597573) (lf 12215091228) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 112713432342661) (lf 1044962122311188646)) (node (node (lf 918820095555379332) (lf 2080950) (lf 918820095555379332) (lf 918820095555379332)) (lf 1532077) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 6641530511650192507012) (lf 2080998) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328817643540) (lf 121510330671253) (lf 3162383)) (node (lf 103914654638235) (lf 106115557138589) (lf 9298167940976811344076) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 15436333086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063557) (lf 127007486189767) (lf 893035)) (node (node (lf 783713206245908614) (lf 1753155) (lf 783713206245908614) (lf 783713206245908614)) (lf 12684992653) (lf 14027448463) (lf 16443547829)) (node (lf 118209782161559) (lf 105015777091751) (lf 119311441764553) (lf 3162407)) (node (lf 86441664234464075638292494) (lf 106115691405495) (lf 140202699612375) (lf 3457381))) (node (node (node (lf 22541666164743) (lf 105564391079976) (lf 22541666164743) (lf 22541666164743)) (lf 127005338443943) (lf 1477224663142137864) (lf 139104127590573)) (node (node (lf 1234000593027235859) (lf 131954818023496) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040452239) (lf 132505178595529) (lf 9335178535360133824700)) (node (lf 1261025489527668744) (lf 101717107875993) (lf 14832853147) (lf 3391797)) (node (lf 8191210140077751713934) (lf 7084410014100092207262) (lf 123710025212113) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 131953475846196) (lf 92919001391241) (lf 92919001391241)) (lf 1333091880732508168) (lf 1794253) (lf 9372026984762366017742)) (node (node (lf 46730922074117) (lf 16107880560) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 14295916691) (lf 925761)) (node (lf 87421711769747) (lf 12550824091) (lf 123709890978005) (lf 3293509)) (node (lf 53328528777233) (lf 869299194036617376) (lf 195720318328868) (lf 92369177608216)))) (node (node (node (node (lf 106662426886276) (lf 14362574876) (lf 106662426886276) (lf 106662426886276)) (lf 123708011454617) (lf 125908377247941) (lf 128108608659657)) (node (node (lf 17043571204103) (lf 116561118134336) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 13758931085) (lf 2007219)) (node (node (lf 7822230220957683957892) (lf 16913358972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995749) (lf 9002984002601856041108) (lf 3391763)) (node (lf 121506840682645) (lf 139101174472861) (lf 1826911) (lf 3490133))) (node (node (node (lf 4765048839) (lf 17046945822) (lf 4765048839) (lf 4765048839)) (lf 125906229502117) (lf 127008023109831) (lf 2056427)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 16040845519) (lf 16980598971)) (node (lf 100615985488007) (lf 100617327796375) (lf 119311441666201) (lf 3457321)) (node (lf 88521357615255) (lf 106115691372703) (lf 140202699579551) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360903) (lf 8560262142083443769540) (lf 9298240007368015970476)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 26941055115281) (lf 132505178579145) (lf 140204511707358)) (node (lf 119307817394325) (lf 106115288604825) (lf 9224371956933029675162) (lf 3506491)) (node (lf 35736342749213) (lf 106115691421873) (lf 123709890961569) (lf 12214992912))) (node (node (node (lf 7379454317793767399558) (lf 1491011) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128105521160329) (lf 1794243) (lf 1974385)) (node (node (lf 117108257235091) (lf 15436873824) (lf 117108257235091) (lf 117108257235091)) (lf 106114751733905) (lf 8043744303020015894674) (lf 3195139)) (node (lf 120409073885339) (lf 68723570860085) (lf 121510733455517) (lf 3342663)) (node (lf 53330676293657) (lf 1614019) (lf 128108474179749) (lf 13087473688)))) (node (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 303139) (lf 7822338331541218279556) (lf 128108608430249)) (node (node (lf 9961593105863934074886) (lf 15436611648) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315267629) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 17044108140551) (lf 17047617648) (lf 17044108140551) (lf 17044108140551)) (lf 134702591025317) (lf 119311441649815) (lf 3473689)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 123710025195735) (lf 3277149))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 1026919682631073957) (lf 7896134315035445444742) (lf 110016824881924623630434348)) (node (node (lf 97317584773257) (lf 16107724912) (lf 97317584773257) (lf 97317584773257)) (lf 11879702695) (lf 1712209) (lf 9372081034554964132026)) (node (lf 6715326495144419672198) (lf 828762948696850582) (lf 123709622395033) (lf 3244331)) (node (lf 122606352326807) (lf 140200686117023) (lf 9371950412022486253726) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 17047027752) (lf 110511187370119) (lf 110511187370119)) (lf 1035927981531660455) (lf 8560262142083443769480) (lf 132507192058031)) (node (node (lf 14161240211) (lf 131955623329876) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 132505178579089) (lf 140203706269886)) (node (lf 7969714099905612644488) (lf 4228341787) (lf 68725718605909) (lf 3162431)) (node (lf 53328528793625) (lf 106115557171377) (lf 1013431976714698912) (lf 14362476560))) (node (node (node (lf 9887797121271134789636) (lf 1753270) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118005452542083208) (lf 7315529805) (lf 132507192107185)) (node (node (lf 86321931657349) (lf 17047486560) (lf 86321931657349) (lf 86321931657349)) (lf 8855234388183685070992) (lf 186923151433748) (lf 3293443)) (node (lf 981871590655615122) (lf 95509714830349899516968988) (lf 123709890928797) (lf 3539273)) (node (lf 123705863954589) (lf 1613893) (lf 9003056068993060733092) (lf 125354526933016)))) (node (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 1630279) (lf 1080992019110461640)) (node (node (lf 113810124972175) (lf 138551351017536) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 5302181903) (lf 16980549861)) (node (lf 100615985504407) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3391773)) (node (lf 1302559) (lf 1564735) (lf 123710025162911) (lf 3440993))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 44535120437257) (lf 139104396091597)) (node (node (lf 7674638256168252850312) (lf 2080963) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 62127843385361) (lf 1139548161054703836)) (node (lf 10330320810210796666888) (lf 101717107974313) (lf 6376087579) (lf 3178801)) (node (lf 8191075032088930599054) (lf 105015642808479) (lf 6510338081) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663461) (lf 745551) (lf 140203773452495)) (node (node (lf 46730922074131) (lf 15302574180) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 132506252353681) (lf 1024065)) (node (lf 7969822190145161560200) (lf 12685107355) (lf 53332555702301) (lf 3547567)) (node (lf 18143888220177) (lf 7121298999747529801888) (lf 1053968771944571074) (lf 138548129792016))) (node (node (node (lf 112710479126669) (lf 1491051) (lf 112710479126669) (lf 112710479126669)) (lf 483373) (lf 7315628109) (lf 1085498367919587504)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 121510599237829) (lf 3358983)) (node (lf 1286173) (lf 103916399665309) (lf 139103053717709) (lf 3260747)) (node (lf 88521223381137) (lf 55531042021381) (lf 128108608413863) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc6e18d868f0649 0x246e07f822d0722 0xc6a48ec2f90669 0x64a48fc0ff044e) (w 0xa32490c2a10546 0x1e92491c3ab076a 0x1a2436247a58f86 0x16b428d46c58d92)) (q (w 0x1b44160833a8d93 0xe0c1cb828d0782 0xb1c05549258d8a 0x24a634c8604924f) (w 0x11c4046809b0175 0x26e34986ce811b 0x143431c80230831 0x1a8435686bf0a12))) (q (q (w 0x32c0ba492b89ca 0x1a342854185830a 0x1aac35f450b8a26 0x3c40c945138d42) (w 0x1094290492d82ce 0x102c287492f8b36 0x38c1834931820a 0xea41d9828c9267)) (q (w 0x21a4289886a8753 0x1f0c38f493590be 0x24de35586c28e3f 0x24da49cc7c10ef5) (w 0x1b4249dc3890d46 0x24f635583b10ca6 0x209c416882f1056 0xf0c19a493f9036)))) (q (q (q (w 0x1e2e3e1878a9283 0x250e423834710d9 0x25161a2834f1089 0xd0c3f649439286) (w 0x250e4a187eb0fce 0x14724a3c4290a3d 0x100c28449498b3e 0x253635586c09297)) (q (w 0x1c2a4a7c42b0a41 0x16744a746f58dea 0x14fc29e85c48e17 0x253e171828c8a7f) (w 0x142a4a8c63f0a25 0x1a8c4a649538806 0x255e26c85da92ab 0x1b024acc6390d89))) (q (q (w 0x1b124adc68f0d2a 0x217a49ac9350712 0x1e0242fc6a30d42 0xa0c230873b0f36) (w 0x257612483368e77 0x257e07a82fd063d 0xc6a4b0c2f107c1 0xe2436149638442)) (q (w 0x1bec39e49658d46 0x1a3428f473d8506 0x25a6271850c92cf 0x25ae1ca86a30d85) (w 0xeec1e086410519 0x25be357828c92db 0x25c62c186a10a19 0x1d1a4b9c2990519))))) (q (q (q (q (w 0x18fc36249758f86 0x1d2a4bcc58512ef 0x25f63c7897b8f42 0x260627c897f8612) (w 0x260e3d387b90f19 0x160c4c2c6ab12d5 0x26261258608930f 0xce24c5c395063d)) (q (w 0xeec146498d8486 0x1e3e3d0878e931f 0x264646e820f1121 0x19f24c9c59f0a41) (w 0x1a6c19b49958c72 0x2666356854e932f 0x25aa4cdc5790ba5 0x12ac336499d8afa))) (q (q (w 0x268634786be933f 0x5b42a74925924a 0x1b9c3fe416d89da 0xb8c110827a9347) (w 0x207e40f800e934b 0x262e17c86a31315 0x269e100838f07d1 0x26a63a387c30e59)) (q (w 0x17da07bc0f702bd 0x1ad434e49ab8812 0x26be0ee87e4935b 0x1f1a4d8c6ab0d9d) (w 0x1eec37849b3809e 0x17dc152864e936b 0xe4c14649b78be6 0x26d43be49b98702)))) (q (q (q (w 0x9ea4dac4610002 0x15c42a749bb80ba 0x19142f949bd82d6 0xe0c1cb828c937f) (w 0x1be637d86f88707 0xa3237dc2fd01b1 0xc8418f83b90542 0x1a724e0c2f9123a)) (q (w 0x87413149c385fe 0x271e17f828c938b 0x13da4e4c6ad0d39 0x17a24e5c55d01d6) (w 0xe9c1f149cd843a 0x22541fd888c939f 0x1284321847093a3 0x274e1f886850cfe))) (q (q (w 0x2756342829f0cf9 0x1dd24ebc6b30519 0x1bf438d47758f42 0x13d24ecc1470e37) (w 0x39440249db87f6 0x1bcc3788000900b 0x1bce38981468de3 0x277615e82b707c1)) (q (w 0x277e15e82b707c9 0x26b24f0c1690381 0x14422149ad89d2 0x21ec1fd887293c7) (w 0x9444e3833493cb 0x27a617c831c93cf 0xa32399c6fd0e65 0x1bf43a649eb848e)))))) (q (q (q (q (q (w 0x1d3611789e88dfb 0x51a39bc7370505 0x1df423049ed8392 0x27be1bc828c8efb) (w 0x27c61c8837f0519 0x11024f9c89b1012 0x1f0c38949f587f6 0x1e943b847478e8e)) (q (w 0x27e6150831e93ef 0x1c5c3b9c7b90ee5 0x2016074880493f7 0x1f324fdc9fb028d) (w 0x17d23e6c051009a 0x1e2c38949fd8c8e 0x1bb4375800093ff 0x1bb63dc872e8dd7))) (q (q (w 0xec4368472f8e2e 0x275e31789d69403 0x280e27b89ff0285 0x1c52502c9ff09ed) (w 0xbfc1b547158f7a 0x281e35586d08f7b 0xe6a504c4130bed 0x9921cdc2a906c2)) (q (w 0x1f405e4a0b843a 0x1c644bd8306817b 0x2836209850a92f7 0x211a507c0db0a21) (w 0x1472508c86d0496 0xd9c34e4a1389c6 0x24e43cc4a1586d2 0x2e22cac59508c2)))) (q (q (q (w 0xafc0554799857e 0x27be1c289ee9273 0x143a50bc73304c5 0x121c33f4a1989c6) (w 0xafc0564a1b8d0a 0x287e14c8238943b 0x1b041f186471245 0xc72510c6ab0712)) (q (w 0xa7c36086950532 0x158e2b184f69447 0x19ce17586730559 0x289600280030271) (w 0x146a513c59b0a35 0x147a514c4e90b2e 0xc6a515c12d09d6 0x1a1a516c3e90532))) (q (q (w 0x1b4a2fec6830bfa 0x147a517c3b10b3a 0x1f52518c5230b96 0x27ba3eac0510096) (w 0xa32519c389121e 0x1b4a1bdc37b0716 0x28140a04a358b4a 0x28de4e884f8940b)) (q (w 0xc723b1c7c10ec5 0x28e614382fb0472 0x28ee0208043066d 0x181251ec4ab0cd5) (w 0xaf412c4a3f8bba 0x290e01a815c9483 0xcdc19a8a3b1481 0xf9a520c1270a3e))))) (q (q (q (q (w 0xdcc1854a4585be 0xdea523c0eb0617 0x29261f383e9075a 0xb7c146837b139d) (w 0x176a4e7ca4905d6 0xea2525c579099a 0x29361f183e905d6 0x1762527c59f0bb1)) (q (w 0x1752528c4c90b36 0x182a529c5970ad6 0x1d245234a55883e 0x8fc0898336948f) (w 0x1e9e3dc87a694af 0x29660ae801502b1 0xc7a52dc2b707cd 0x154406d86c30d2a))) (q (q (w 0xa3252ec4f509f2 0xfa41d383ad05d6 0x9441994a5f87c6 0x298e1d3828c94c3) (w 0xcca532c16906d5 0xec44004a678762 0x29ae2e7851c94d3 0xc6a536c5251425)) (q (w 0x1ff2537c015002e 0xfc12a4a718db6 0x29d615e833114e7 0x243a53bc6390d81) (w 0xa3431786290d82 0x28cc4f483e90532 0x29ee296815c94f3 0xfa44b9c2b912e5)))) (q (q (q (w 0xc9618f832505f6 0x1b4253ec0fd0a1d 0xc7253fc60b0d22 0x1b52540c68b0d32) (w 0x138c53e46d58d22 0x121c2ed4a7d8d52 0x186426c86849507 0x1be637c8000950b)) (q (w 0x181a543c59d0a41 0x27ba544c5dd0c1a 0xe9c4b94a8b85be 0x28063448a00951b) (w 0x27ba547c253066d 0x2a461f483e7075a 0x2a4e48b82d30fc1 0xf2254ac09d0389))) (q (q (w 0xf044c74a9786b6 0x1a9c1198320931f 0x2a6e16083329533 0x2a7635583c10da2) (w 0xbe448e82bd066d 0x2a86357828d153f 0x2a5e48e8a9f152d 0x14724fcc9f90641)) (q (w 0xd8434e4aa38b3a 0x2a9e15b8338954b 0x2a5a554c98f1239 0xbe418f8a9f1382) (w 0x2a5e15286c49383 0x26e2555c3b11239 0x1b4254ec2f9153a 0xea41f34aad93ae))))))) (q (q (q (q (q (q (w 0x15d42864aaf83fa 0x18ec20285f29563 0xe341be828c9567 0x158e0758562956b) (w 0x2ade142828b0739 0x2ae655a82bb140d 0x180a55dc6950da1 0x2a9c1f34abd8bba)) (q (w 0x1d7c3924aa7875a 0x1b4c32d89d68e4b 0x1b9c48b4abf8dae 0x1b7c37389149583) (w 0xbe408f89409587 0x2a445458a5e958b 0xe1417583e89517 0x2b1e34885f89523))) (q (q (w 0xef43694ac98d7e 0x1b02565c9d7051a 0xc7c19286950c52 0x2462192c38907c6) (w 0xfec47f4acd8db6 0xa8c11c4acf9192 0x12cc4934ad1803a 0x287601d8a1c924f)) (q (w 0x1ada49cc03b1271 0x18ac33646b78c5e 0x199e31586668cdb 0x10e2334c62b0cd1) (w 0xfd42ef443987e2 0x10de1f884368bbf 0x13ba20ac3ef0829 0xfbc20e44ef87e6)))) (q (q (q (w 0x105e1f78416883b 0x106a20cc3ef0831 0x14ac497441b87de 0x10ee1f8843a925f) (w 0x1932335c62b0cd5 0x18a4327464d8c52 0x18a631486508c9f 0xe6a328c62b133d)) (q (w 0xcf4555439b8d7a 0x2aae1a08ac4933f 0x28f253ec52914f9 0x189c31b4a3d8c56) (w 0x86610c82408c6f 0x1082120c3ed0845 0xfac20043ed87da 0x1086295870a8803))) (q (q (w 0x26aa211c3491349 0x1a7c4fe470b8d4a 0x26ae3528a08934b 0x288a4fec69f1591) (w 0xa244e94a098726 0x24ae237892a8513 0x288249ac6b91269 0x1aac49249d38d3e)) (q (w 0x236005808c924b 0x2510c6a314b9 0x1bbc00046f78dee 0xc637f80308003) (w 0xa0a063c70f018d 0x1ce414146ef8e6a 0x1bfe3a783588507 0x11821acc75106b1))))) (q (q (q (q (w 0x1dec230470f8ef2 0x1ce63bf84608e6b 0x11823a7c78108c1 0x1e1424044618f06) (w 0x15063c985408903 0xc2391c7c50e45 0x1f0c06340318f8a 0x1c363dc870c818f)) (q (w 0x1c62240c7b90901 0x1d7c39047198f42 0xd663af83588e43 0x1c1a3a8c7bf0ead) (w 0x1efc39347078f7e 0x1bbe3df86ee8e4f 0x1eba387c7bf0e1d 0x1f0400047578f82))) (q (q (w 0x1cd63e087348003 0x1db23afc7bb0ec9 0x1edc14147658f76 0x1ce63db87388507) (w 0x1bda3b3c79b0ecd 0x1e6c3a746f78f36 0x1d563ae87548e9f 0x3a382c75d0e09)) (q (w 0xfcc007446b88d6 0xfbe1f7800e87e7 0x3a1f8c3f1001d 0x119400743f587ea) (w 0x11be237800e88cb 0x3a3aec849001d 0x228c007476d915e 0x1dee452800e8ef3)))) (q (q (q (w 0x3a3bfc88b001d 0x22fc00747819176 0x1e1645b800e8f07 0x3a3c9c8a9001d) (w 0x22cc007479b90e2 0x1ebe3f7800e8f43 0x3a3dbc8ab001d 0x1f4c00747b990ba)) (q (w 0x3e405800e8f77 0x11c2006c00d08e1 0x2c2384007800e 0x11c63518a088017) (w 0x24aa3dfc9e70671 0xf3c55c47c188ce 0x236001808c8f87 0x11623e2c21d0611))) (q (q (w 0x1f4e30c84d9081a 0x1fbe091811907dd 0x19f2405c24b0c0d 0x2a424c63b09a6) (w 0x1b0a42ec5990b42 0xcd2438c64d0552 0x194c33f488b931e 0xb141e348a38c2a)) (q (w 0x229635589b10da6 0x22a648083fb1195 0xbe4455c2270641 0x1b7c48c48af8d46) (w 0x265c12483f29167 0x21c643886be916f 0x181245dc4c90ba5 0x179a45fc6530496)))))) (q (q (q (q (q (w 0xf9a3a4c7490f4e 0x1f0e55a87c3076a 0xf8c16e82e914c5 0xeb41f3492b87d2) (w 0x24ac55a82dd13cf 0x1f0e3e183e29257 0xbec504c0210639 0xae41468a239472)) (q (w 0xc941f483e308e2 0xc6c568819c9473 0x27ee4fd844694bb 0x51c531c9ff09f5) (w 0x1244152864c9573 0x1b0c14f896e958b 0x1aac369496f8d8a 0xe243518a389593))) (q (q (w 0x8415282389473 0x1b0c34a831d063e 0x8fc1314ad38d8a 0xbe44f483330436) (w 0xbec511831e95ab 0xba416e828c9447 0x2b5e349851e85bb 0x26f2532c2fb14c9)) (q (w 0x26f635685a909d2 0x2b663e78205100d 0xcd256dc33d15a9 0xbe419e8133075e) (w 0x98c52b814295bb 0x2b7e318894c94af 0xfac45688bd0bca 0xe8c14083a4915b)))) (q (q (q (w 0x221c1db881a8747 0xebc1d8882e874b 0x8143f043a5874a 0xcf44f4481b9032) (w 0x2b8e35786c295c3 0x2b962d783b71591 0x2b9e21580f507dd 0x17942f3821f0801)) (q (w 0x86c06d8a5695d3 0xbe419e89e9063e 0xc8c012841894af 0x144434a8527091a) (w 0x40c36186c50a1a 0x2bae27186a30b06 0x1b0a576c1050efd 0x10943644aef8922))) (q (q (w 0x2bce2bf894a95e3 0x1c005800d0efd 0x1441fd844695eb 0x1c005878295ef) (w 0xcf419a4af99226 0x11c08b814495f7 0x85c2f3883895fb 0x20e6099881c842f)) (q (w 0x3d457fc1350f05 0xc7418f851d0042 0x232c17c833d0a4e 0x64a580c4e3110e) (w 0x149c28641bb8376 0x2234582c1031607 0x2c1e27186a91012 0x13d2498c6a91261))))) (q (q (q (q (w 0x19044a64b0987d6 0x2c3608b89b49617 0x253432089231591 0x2c4606d8146961f) (w 0xc6c19182f906a5 0x514015826486a7 0xae399871b008e 0x2b22589c6411245)) (q (w 0x2b744164b158786 0x18dc3ab8740962f 0xa5c23b8b1985aa 0x1c3c3d686369637) (w 0x189c14b8477163b 0x2c860248264963f 0xa5c58ec6271639 0xb54377873e9647))) (q (q (w 0x2c9e14b8636964b 0x4420086f90ed1 0xcf418f43eb87d6 0x149c28e4b2985f2) (w 0x194c4d84b2b89c6 0x220c43e8887165b 0x2cac58a88da965f 0x440a34b318266)) (q (w 0x220458788828023 0x194c2ef4b33910e 0x1aac4d882f90d3a 0x226c43688a109c6) (w 0x2cd6351888f113a 0xec41f08385157d 0x4b43c04b37867a 0x2cac59cc931026a)))) (q (q (q (w 0x165259dc4e30a4e 0x16bc4504595961a 0x2cbc4424b0d903a 0x2cf656e893e965f) (w 0x227c40e8b151141 0x163c59fcb2f167a 0x12407381469683 0x58408a80c69687)) (q (w 0x2c943a0800101be 0x2cdc43f4b4585aa 0x21fe44c89091222 0x13dc1fe80df1369) (w 0x1c42484cb0909ea 0x2bf41f682b10062 0x1dac16a80470126 0x1cd42ca87450df2))) (q (q (w 0xffc06f874f08c2 0x13d427b83fb07fa 0x17a423e85948127 0x50c13081150bce) (w 0x28cc18d4745828e 0x27cc4aa474f867a 0x86c3a7889f1142 0xabc24085e90c62)) (q (w 0x118416a807307fa 0x1bac37c87410e02 0x36c07280df0002 0x1e9c5a18afd0e8a) (w 0x24c3c8878d0e36 0x163c59782cb10fe 0x222459b88bc80e7 0xb2c5978073116a)))))))) (q (q (q (q (q (q (q (w 0x2d0c48440738b1e 0x1ea438d802b0f1e 0xa5c14885e70f56 0x163c165887f00e6) (w 0x1a8c1c48b0e8057 0x210c41f883300e7 0x2ba2049c83d1082 0x1ed41208b27088a)) (q (w 0x87c37c87690ede 0x124008448184c2 0x51406186f88023 0x1d16130821f028e) (w 0x205a3b5cb35113d 0x2ca23d4c389070e 0x246241ec6a30712 0x146a484c915166e))) (q (q (w 0x14043c18af90862 0x138c07a857f0ada 0xec415288db126a 0xc741f080210472) (w 0x24243518389107a 0xc0c59782f9067a 0x22f459b886e9213 0x24243b5486f916a)) (q (w 0xac165825d1213 0x16fc5a085910b26 0x1b742c780930b7a 0x13d2015c6e50dd2) (w 0xff41bb83590f22 0x1bc42ca87530e6e 0x69408a81a301ca 0x2bf40a281471686)))) (q (q (q (w 0x23c01841a38096 0x1d94378825f07da 0x2c743be85950bce 0x13dc1fe83ff01be) (w 0x1e943b98af709ea 0x1c4c38887170f16 0xb34167804b0346 0x69643788888347)) (q (w 0x21fc0d281a31211 0x24c165825d0606 0x16442c98b410b1e 0x16fc2de802b1682) (w 0xae36e86e90dca 0xf0c049c5af0da5 0x2074450886d0d56 0x16bc44341a3913e))) (q (q (w 0x68c59f8b3d127e 0xd663298a06834b 0x10021f6c5af1059 0x11dc59343fd88ea) (w 0xfb61f6891887ff 0x241c30984290c0d 0x1a122c7c9171196 0x1ba40d245918ca6)) (q (w 0x1bc43d845938dba 0x1bac3a28b208b2b 0xc8a2dec7ad0f6a 0x227c44d86a31372) (w 0x22dfc2f90e9e 0x1d3e0a28737822a 0x11f42f48261043e 0xb543a08757164e))))) (q (q (q (q (w 0x2bf43ce87a5052e 0x1d023abc7a30e36 0x87c16a81450e6e 0x1d5c2f3829104c2) (w 0x1c6c57e879d0f4a 0xe2445647378f46 0x1d5e45c88890d46 0x221c35183891299)) (q (w 0x36c2df888510da 0x17a410d8261028e 0x1c6c3188b2708fa 0x11f63ce87a50f46) (w 0x194c4a68b13140d 0x220c43e86a30712 0x221443688871102 0x21be58885be8ecb))) (q (q (w 0x11f42f3821b04c2 0xad40d681150b7a 0x1cdc15782b30562 0x1e743d287250e66) (w 0x11f63d1871b15fa 0x85c351838915bd 0x11f442088431066 0x85e3ce87a50eae)) (q (w 0x6b223ecafd0e9d 0x58425c83a1012e 0x1e2c27b80c707fa 0x69c25c80968b7b) (w 0x16f406f80c507fa 0x1d8c0eb8001022a 0x1a8c1c489e88973 0x58c2a045bd867a)))) (q (q (q (w 0xb5439f8b250e1e 0x24342de88988e6f 0x126c24e80308e9f 0x12e408b874f0e6e) (w 0x1c4c388871b0e46 0x1cfc3a8870708fa 0x87c23a82d50e82 0x86c148826104be)) (q (w 0x75c58d85e70bca 0x12e657e87448063 0x6b408a81170de1 0x87c25c87110e46) (w 0x100225cc7b10f6a 0x5140a1805101be 0x2bf400886eb022a 0x45c02486f08e6f))) (q (q (w 0x1bb40d68265022a 0x1cdc38887170e46 0x1ec43b384b90bd2 0x11dc1ff87ad0f66) (w 0x16f44cf891888ef 0x20244f98aea8973 0x60c25c889f111e 0x1d4c27b807506ea)) (q (w 0x16fc37880db0e06 0x6b40898115022e 0x1c4438f878b0e46 0x87c23a886f0e26) (w 0x179c2f2821b04c2 0xacc15882b508ee 0xc4157828104fa 0x85c2e283030eae)))))) (q (q (q (q (q (w 0x1d0416a403183ae 0x87c437847d055e 0xabe10d829104c2 0x6b423ac49d012d) (w 0x1d0c16a827f0742 0xe8223ec7590e12 0x1cfc3ad82d504fe 0x127404b87070dea)) (q (w 0x1bc406281a9034e 0x5140a1804908fa 0x117426040c595fa 0x11d40d5445d88be) (w 0x4f40c1845d02ca 0xa4c13283a100a2 0xb5410c827f052a 0x1c743a187890e56))) (q (q (w 0x1bc437b87590e12 0x261c4044293822a 0xcf444f88a1111e 0x51c11f80e1066e) (w 0xa4c0248b4304ca 0x1d9417c80c50226 0x11e403a40c595fa 0xdd422e81650306)) (q (w 0x1c0c38e87530f12 0x12409e81150de2 0x9940d681ab00a2 0x9f415982b1056a) (w 0xc0c15780c50502 0x22c203acafd0eca 0x22d444488bd127a 0x1c8403a40c59172)))) (q (q (q (w 0x1eac38d87330e4a 0x75c10b85c50062 0x20ea018c765018a 0x210c41f8833127a) (w 0xc63b280311082 0x228432d83c1140d 0x16fc25c889f113a 0x86437b872a80eb)) (q (w 0x86c2f482650022 0x45406d876500ea 0x5140a387570226 0x1c6c39987a515fa) (w 0x1e6a062c7a30f3a 0x16b4003800b001a 0x253459985430922 0x22043518389126e))) (q (q (w 0x386442886d110e 0x226c450896d1299 0xc4418b889f113a 0xbe419d8337067a) (w 0x11dc0d08540827b 0x179c3ab8183963e 0x99439687330f4a 0x1d410d813d047e)) (q (w 0x5140a3811301b6 0x1d6c1d041a181c2 0x6b40d383570506 0x1d8427b83fc834f) (w 0x1d437585e501b6 0x44c08a81170306 0x97c10f874f034e 0x1bba0c1c0e10436))))) (q (q (q (q (w 0x2c7c3d6854102c6 0x60c2f3862707fe 0x1e2c3d287230eae 0x68438987110e36) (w 0x171425e80b10976 0xb3c02581d7018a 0xf82018c031059a 0xe2419e80b18762)) (q (w 0xc442088431066 0xac2c982cb01c2 0xae37286e90dba 0xc623d847f0bd5) (w 0x1e5c06f80dd0ac9 0x3163be87390de2 0x2c620b1c07d0519 0x138c5814183852e))) (q (q (w 0x100412084448343 0x85e34a86c28357 0x1cf43da425f8646 0x2442140c627164e) (w 0xa0e48688991276 0x6aa149c4f307d5 0x1df43b4876f0aa6 0xaa0d5c6f10df2)) (q (w 0x2c1c44742958b86 0xcf43d4831a855f 0x31c06d82af059b 0x2cc1d1808f0902) (w 0x1c141bb80770dfe 0x155429e87510eaa 0x111c3d687b50aa6 0x2c9c1408b230306)))) (q (q (q (w 0x86c2a883030bc6 0x38410f82610522 0x58406342818f4a 0xb54059808f0356) (w 0x1cec380873f00ee 0x15742a984f30e1e 0x25c014844480ef 0x1cfc3b187070802)) (q (w 0x1cea014c2d50e82 0x225a04bc53f02c2 0x227c44e88a106b2 0xe7c06d80dd059a) (w 0x120404b81a9018e 0x1dc0d38029011e 0x1e7c14085e5034a 0x1e94391870d0ee6))) (q (q (w 0x1c4438b87150e32 0x154414181450e26 0x87c13082910436 0xc4c54e402981c2) (w 0x228435186ab0d86 0x1d425c889f1136 0xad40d6407581c2 0x11fc2f240778566)) (q (w 0x69403b802908f6 0x1c4c38887a50e46 0x154403a8113028a 0xa62e082610436) (w 0x11143a0876315d1 0x127c0c182d5168a 0x1dc0d380950122 0x1c8c3b985c1034a))))))) (q (q (q (q (q (q (w 0x1c4c38887170f4a 0xa0c03a8113028a 0x97a048c45b0aa2 0x194c36b40958d46) (w 0x87c0488028812f 0xa610d829104c2 0x2ca4048c6a911b1 0x2ce15787a9107a)) (q (w 0x31e2a885530aaa 0x3142ac855f0165 0x12402380db018e 0x15440a2814300a2) (w 0x23c10c82648167 0x69c0c187270096 0xa5c59380770f5a 0x1bb401885e7034a))) (q (q (w 0x1c4438b87a50e46 0x23e2a882830e26 0x3160d1883d162d 0x3743af87950ac9) (w 0x37627982930802 0x9fc1d081650351 0x1d6438e874305aa 0x1dc2ae80df0de2)) (q (w 0x58635481a080ef 0x22320b2c8c911b2 0x1a8c41e888f0342 0x1eac392807702ca) (w 0x117c06280dd0bd2 0x11c02580db08b6 0x50c05980510092 0x1544141808f028a)))) (q (q (q (w 0x440d5404781c2 0xc457e85c10bd2 0x30c3d28775018a 0x51c396873101b6) (w 0x1de2a8828304ca 0xbe40d183a515f5 0x267c40d83e8811f 0xabc3d483150167)) (q (w 0x15442a98555018e 0x1ea419e80b28187 0x11842ac855f055e 0x12402586f90186) (w 0x1544141807700a2 0x44c0478afd022a 0x442ca8b2680ef 0x1cb43d285e90bce))) (q (q (w 0x2ce26e80ba8023 0x30e44e87d1111a 0x245c46580b30fc1 0x14402580c3133e) (w 0x28740088265008a 0x2bf403b849908b6 0x1d409e823f0596 0x23c08a819f0aa2)) (q (w 0x2c9a008c0e10226 0x12437885e70f62 0x1e94376803104ca 0x4408b87130e2e) (w 0x4f411f808f022a 0x11c089807515a2 0xa42a8825d01c2 0x1b9401582950b76))))) (q (q (q (q (w 0x210c49d88328023 0x24ec45e40299082 0xa400888b91112 0x1a02008c02b0aa2) (w 0x2324329861309ba 0x245448c87df120a 0xae21486028053 0x1442018c6530c26)) (q (w 0x1374229404789c6 0x241c3f086130852 0x4203bc9171196 0x14422240118dd2) (w 0x1aa42718b04811f 0x30e17c8afa8167 0x21ca063c02507dd 0x111a06ec87502c2))) (q (q (w 0x1b74008413d897a 0x586128833a8023 0xaa42ef89b9131e 0x1aac35f869d0d86) (w 0x1db20c1c2f90d46 0x68e003800d0016 0x281c56484af0b4e 0x253431f86411246)) (q (w 0x23fc48086a30712 0x22540d3c8fb0dba 0x1b9400888fd0dd2 0x236459d88c88023) (w 0x149c4a341a987da 0x16bc59841ab89c6 0x6b64158917118e 0x201c43a810301b9)))) (q (q (q (w 0x236c05988ca84bf 0x1a8c04840b39032 0x44c38c81428123 0x2ca4061873101b6) (w 0x97c3d4833d15aa 0x147a12fc091055e 0x24c4286850915ce 0x223c44684e30a4e)) (q (w 0x1904356808c84c3 0x2bcc36286c30f36 0x149c1c4810501ea 0x37417a84dd09c6) (w 0x1f3c43a888510e6 0x98406188811106 0x102c023408d8122 0x20f43bf888f111a))) (q (q (w 0x3740b28135025a 0x2bb444740dd8122 0x2364082878084ff 0x1bb41c48ada8503) (w 0x38409a827f0502 0x36c06481430e2e 0x12c046811301ba 0x236048804500a2)) (q (w 0x4d4096827f01b9 0x376048886d04c2 0x226c0c1c1831141 0x143428a876a84c3) (w 0x98409a812d04fe 0x24444f888f09c6 0x1c5c376826684c3 0xa060a2827f847e)))))) (q (q (q (q (q (w 0x30c19e81130666 0x2ca130c2f904c2 0x2ce157825f0762 0x223c404839515d5) (w 0x1cbc134425f913e 0x36c10d8283828e 0xa4e59489e90523 0x14412f87a9067a)) (q (w 0x2baa059c0910166 0x201c43a88850f52 0x27a2059c0b310da 0x1d44508329153a) (w 0x227c2a882690436 0x60a03ac0511136 0x1cc438c81450226 0x138c028826100ea))) (q (q (w 0x227c44d888f01ba 0x1d636e80910aa2 0xa6415289350051 0x2ca44f480210472) (w 0x12c04683ad1466 0x24412e830300a2 0x28cc1494029867a 0xcf40148261075a)) (q (w 0x1b74048855100ea 0x1b74059817f01c2 0x1ba42a880110dca 0x236329860880eb) (w 0x23641c4893711b5 0x227c4c288a081bb 0x15742ad85511012 0xf94161828c8307)))) (q (q (q (w 0xbd43578641017e 0x2b644b586c509ba 0x221440388730f9e 0x97e3d488811106) (w 0x3041d683a702c5 0x81426e82f507be 0x243c40b88c90fbe 0x2a5c11c4163922a)) (q (w 0x58c41e85bd0042 0x144025825f067a 0x97e3d4825d008a 0x1ea416680951109) (w 0x1cb43d285e88527 0x13cc149821b04d2 0x154412f814701b6 0x28841fb80768527))) (q (q (w 0x12c0b186a3126e 0x1de19e87a9008a 0x8fc5408a670b1d 0x1dc13482670436) (w 0x38457b82f9067a 0x1e2c37687730b82 0x1ea414987130e2e 0x154400886e50306)) (q (w 0x1d42ae855b0dd2 0x1de0fa817c80eb 0x1d20b1c2df0519 0x10c29140758b86) (w 0x24dc45041838676 0x2bd2149c6dd113e 0x254444742959136 0x26c42d685a7052a))))) (q (q (q (q (w 0x227c45089b90cb6 0x227444d82930dba 0x242149c6e50dd2 0xa4e14982978dba) (w 0x2ce1e586dd0165 0x149c1c489371195 0x596271850d02ca 0x1b741e5802901c1)) (q (w 0x16f453389188053 0x8fc07082f9067a 0x1bb413482670436 0x36c01481470e2e) (w 0x5fc1e586dd02ca 0xa436e80dc8053 0x37659480e08053 0x5961e5814701b6))) (q (q (w 0x9a410d8ae10ec9 0xf2c0b287170dda 0x248c130876482cb 0xe241c2890f1232) (w 0x1441e586dd02ca 0x4414980b30052 0x21b2014c2970dca 0x196c50380b3931e)) (q (w 0x1aac36183931372 0x227444d889f1142 0x59637286e90dba 0x98637486dd113d) (w 0x295a0b2c1650d46 0x1e4454f87331466 0xcf40a184f70226 0xf2c12f876501ca)))) (q (q (q (w 0x3943d480dc84bf 0xf2c12f814701b6 0x3943d48b2881bb 0x1e2c27b876501b6) (w 0x3761e580dd0e26 0xf2c089899f01c1 0x24143298a0084bf 0x1a8c48a89190eca)) (q (w 0x4437286dd01ba 0x5941e5802900ea 0x1f8417a89168053 0x37636e81a480eb) (w 0x1b9401481ef03ae 0x26c432c82948053 0x2c34450857f0ada 0x1ba4130888f113a))) (q (q (w 0xe2417a83e082cb 0x2b740d481ad0f96 0x69607083a5067a 0xe24081821514bd) (w 0x31405788211052 0xcf456e81a9035a 0x4ec0b280e1034a 0x2be36e86e90b72)) (q (w 0x15b42938af10529 0x228444684e30afe 0x3163748261111e 0x2aa427185271671) (w 0x2364464890f1232 0x59619e8389070a 0x3d434184af15f1 0x13742bf856d1602))))))))) (q (q (q (q (q (q (q (q (w 0x232c48c88db122e 0xf840c783b1042a 0xa1414c82a514f2 0x2ca451180210472) (w 0x38419e816515c2 0x2bc0cf80c50122 0x1ba412e85b90276 0x19644d840af8dba)) (q (w 0x15b414a80c58b5a 0x223c44e88a10afe 0x299a0b2c6e904c2 0xcf417c825f0502) (w 0x16f4148883c834b 0x3840d2c1a51232 0x1b74057805102ca 0xa400886e50dd2))) (q (q (w 0x1a8c1c98b0a815f 0x6a6248894c82cb 0x16b432d82951372 0x226c55f8a070a86) (w 0x59405981650d46 0x98444e889b1142 0x2ce01486e50dd2 0x81459b85430b15)) (q (w 0x24643ef8a8b05ea 0x6b619e8915121e 0x2405d84630159 0x1ab408484dd0b12) (w 0x63c46589170fc2 0xa9453c894d0d82 0x8411c828508e2 0x16f441e8a2315a2)))) (q (q (q (w 0x12c0d686a30712 0x2b740d2804500a2 0x97409d80e1067a 0x13c405986dd0796) (w 0x4437285b9015e 0x1b9406e40118052 0x4600881d703de 0x2252014c00d07e1)) (q (w 0x23f40d380110dd2 0x148a008c6e50022 0x1812057c6d914ea 0x94430240b38ca6) (w 0x1ba444840dd8cae 0xbac55f40e18022 0x1e4a0d2c3b1166e 0x239400680070016))) (q (q (w 0x6b619e8876834f 0x1ca12fc923157d 0x1964368407391ca 0x12440398543034e) (w 0x1aac0b2894d1246 0x23a435183891276 0x1ce47288e70dba 0xa0619e83ad07c1)) (q (w 0xa4619e83af07c1 0x1b94070807311d5 0x1a5c30140118022 0x184c21486530a46) (w 0x180c53a86d480e7 0x10a4329808d00e6 0x10ac09a851e80e7 0x1c5c3b9844681c3))))) (q (q (q (q (w 0xb7c4918aac8527 0x184c039429785d6 0x184c3298a1a80e7 0x115a157c653052e) (w 0xad630982b38852 0x1434287848b0831 0xb3600280f50587 0x2b2a167c6af0d81)) (q (w 0x59456489b1058a 0x26e432086c085ab 0x2c0634313851a 0xd5e0038418862f) (w 0xdd6489800d15f1 0x99c1bbc72f0289 0x58e1758162873f 0x18ac31786cf1225))) (q (q (w 0xe8e0b289228743 0x1b5a1efc6950641 0x10d428f43eb8cc2 0xffe3d285e487fb) (w 0xa2200c2f507d1 0x64a014c4250856 0x1e12215c32315a2 0x1116485800d0016)) (q (w 0x1162223c0f507e1 0xb0412a4453880e 0x177a22cc6070c06 0x64227445b8c5a) (w 0x1074227445d88ae 0x1186504831e88bf 0x26c423ac2c50cd1 0x134422844779592)))) (q (q (q (w 0xfca203c05f080e 0x1fc0ce447989d6 0x11f632d86d088f7 0x11fe31f857f0a25) (w 0x120608189f1063d 0x90224cc5070645 0x13409e42418ede 0xfe431a85e4827b)) (q (w 0x1276246841887f3 0x22fa24fc2430665 0x12ac21c44b98c2a 0x146421b44bb8bf6) (w 0x5f225ec0410952 0x34c27744c181a2 0x13ce26285d889a3 0x12c625880390159))) (q (q (w 0x14f649183851459 0x1b0a192c6a30649 0x18e435f453f8b92 0x43c004806c8a83) (w 0x29640ac855382ba 0x15661d887c28aab 0xdf455a816313cd 0x49c0ac455b94be)) (q (w 0xa5e32982968abf 0x25222b2c3fb0885 0x14722c5c52d0242 0x19dc4a64593824e) (w 0x281c32d8ab507c2 0xb0430082588b2b 0x265c28f45bb8086 0x17ec33445bf824e)))))) (q (q (q (q (q (w 0x170e25484388b83 0x1716548892307c5 0x177e0ac803302bd 0x17d22f1c9f90471) (w 0x17d22f5c63d045e 0xb1454d46278bba 0x18d6271851e8c5b 0x12c409c80330175)) (q (w 0x12c60db8515042a 0x9621d1c3a30b29 0x138c2844595807e 0x1bae36d88548dab) (w 0x1bb629884090a11 0x27a2377c2b704b1 0x15d436246f5951a 0x1bfe26c86868def))) (q (q (w 0x1d32380c2111255 0x4d431a47038722 0x166c26285d28e0b 0x14ac26c85d88e0f) (w 0xf8c1b189728e13 0x177434e470f87d2 0x1424011850c8e23 0x1c7653181428e2b)) (q (w 0x31a07bc06101ed 0x1c7e18d831f05fa 0xc1a390c0e30285 0x196c36b472392fa) (w 0x136429585d28e4b 0x1cae26f85d68e4f 0x197c213c4270c05 0x1cce32986ce8e5f)))) (q (q (q (w 0x196439bc5a10dad 0x1c3e387831a8e73 0xc1a279c59b09e5 0xe3c362473b81d6) (w 0x1cfe32f860a8e7b 0x1b5a3a0c38f0d85 0x149c22a47438b4a 0x117e22e845e88ab)) (q (w 0x1a7c355838d0d81 0x1aac4ce47458c8e 0x1d3e3508ab08e9b 0x17623a8ca170f55) (w 0x1bf43d547538996 0x1474254851e8eab 0x147c25485b48eaf 0x1434245850e8eb3))) (q (q (w 0x146c020851c8eb7 0x10c621885208ebf 0x10623b0c6390be9 0x1b4a3b1c6390c7e) (w 0x2bca23ac6cf08ea 0x1d9627185270d42 0x15021d1c6a30745 0x2a0c36247678d3e)) (q (w 0x1dae10785d48ed3 0x15023b7c2f10d0d 0x18e416745418d56 0x1e2615c86828eeb) (w 0x26623cac1250861 0x83c19247978b2e 0x1a7c53b479d8696 0x1e8e39184f88f3f))))) (q (q (q (q (w 0x1afa3d2c75f07e1 0x121c28487a98d26 0x193a3d6c6a10906 0x13ac4a347b38552) (w 0x1f0e355879e8f6b 0x131c30c8409089d 0x197433f47df884a 0x208612e86229037)) (q (w 0x9da414c4390a35 0x14a44b4486f849a 0x102436a487f81fa 0x2226274851c8dab) (w 0x57244cc6ab145d 0x22b6091805780ae 0x1502458c59d1361 0xec419c45418d3e))) (q (q (w 0x15d435085089173 0x144e2ba8512917b 0xc8245fc24b066d 0x1b12484c0fd0d52) (w 0xdc2df490d86b6 0x119c2da45bf806a 0x24ae07e883c921f 0x24c617c86a70641)) (q (w 0xcea49ac06b02b9 0x123420e493f8786 0x1dea4a4c44f08ba 0x23540058007001a) (w 0xef61de8a6491ab 0x148428e843508f1 0x15ec03f819488f3 0x253e16b894e80ff)))) (q (q (q (w 0x107601185070839 0x3a4404896b10b5 0x9411a450781ca 0x25562ee880a92a3) (w 0x25a60f881dd0f95 0x1eba4b6c1ef135d 0x1fec003800b001a 0x139c07a86fa8ff7)) (q (w 0x15a4274879692fb 0x5ee1b1817a8f2f 0x281a4c2c6931469 0xd6c1464987931e) (w 0x265e36186bf0552 0x3a440a858311ad 0x1c222499981c6 0x72c39044459216))) (q (q (w 0x7400982708e43 0x1b5635286d48027 0x14820bdc17b037d 0x25520dfc1270a5a) (w 0xe3c360490b8c22 0x252a4aac68b0d22 0x12cc334494b8ae6 0x49c28f49af858e)) (q (w 0x257609a895c936b 0x6fa4f9c6dd106d 0x1b6c41f41bf8b3a 0x89c00a82769413) (w 0x28b6022827a942f 0x28ce12480d10271 0x2fa51fc251147d 0x51a52bc4df041a))))))) (q (q (q (q (q (q (w 0x16fc0ae4a5f8096 0x1a8c2ba887e8b7f 0x29962ce8ac894c7 0x2692190c69b0641) (w 0x123420b4a77845e 0x2a0e0ef814694f3 0x2a444f789231489 0x88c13d45c58b8a)) (q (w 0x2a3617f8332948b 0x1ba4419893d1085 0x255e29b8956927b 0x2a4624a82ab0c99) (w 0x14424c1c98313b5 0x196c55a4a978d26 0x128e25185da9537 0x2ab626c85310bb5))) (q (q (w 0x1932565c3b1140d 0xeb419c4ad5853e 0x1ed608d87b495b3 0x19fc34384a50cd9) (w 0x20c449e883a95b7 0x24f641b86e5107e 0x20ca56ec025082d 0x1b943738837145e)) (q (w 0x134c3434837906a 0x194c41d4adf8c7e 0x20c441b883f1077 0x1aac41a859d0d9e) (w 0x251a41bc93d1086 0x15e43b4483f8a5e 0x1d2c3c789ca8ed3 0x83426f85d88e97)))) (q (q (q (w 0x1a842928ab08f1f 0xe3c4bc493d89c6 0x20de41b88409397 0xd144e748418dbe) (w 0x20ee41d86d69563 0x167441d83b11061 0x210c4208833106a 0x20dc504883713e6)) (q (w 0x1076245841c9063 0x21fa36ac5270da9 0x14bc3da48338d52 0x20d619f88ae8f6b) (w 0x1bb2381c6a70e05 0x12143d646ed8d4a 0x1dd634f87748f5b 0x1f7a03fc20700fd))) (q (q (w 0x15b43e047df8a4e 0xb3635482cc8f83 0x2a2a41bc52b0e0d 0x1aa4240483b867a) (w 0x21063518ad28903 0x12c2189c6a30625 0xc03844b18b96 0x14088406f80de)) (q (w 0x139c16640718216 0x44623482ae8217 0x662157c14b0961 0x16f2166c48b091e) (w 0x3418b44698442 0x1f544d987f0862f 0x1f5641c886c8963 0x1b1441cca910339))))) (q (q (q (q (w 0x197c2d086ce9087 0xbb4343487f8d12 0x7dc0be48af8c82 0x8e40cd819d000a) (w 0x15c44b549b395a2 0x123436249f38d5a 0x2a2e2458adc9413 0xc2618487550bd1)) (q (w 0x68a3aacacd122d 0x1aac34e41a391f6 0x19041c986c491f7 0x136429885d28727) (w 0x154124827695a7 0x2ba636e891895cf 0x2bae092811b0f05 0x111a576c6e5122d))) (q (q (w 0x13a42914447820a 0x46c076815895e7 0x1aa42f1890895eb 0x244c1d445e381fa) (w 0x1b9448a43a9876e 0x1b6c47949098dba 0x1f2c0f38802922b 0x7440ed87c883cf)) (q (w 0x128c2ea41d183ce 0x79e2ce852283b7 0x128e269857b0bad 0x2be61d783430671) (w 0x148257dc5251179 0x11e257ec033006e 0x2c06002859f0256 0x1a581c4291451)))) (q (q (q (w 0x1afa582c4d50996 0x1442583c8710c8e 0x2584c68b0d2e 0x20c437c40019062) (w 0x1bc641886f08df3 0x16ca418c8311649 0x8744264b0d8a86 0x5f40cd4b0f91be)) (q (w 0x2c460028021003a 0x34003800b0f6d 0x8141f24b1391e2 0x13ac096851c962f) (w 0x2c6e31c86869633 0x1622504c48b1411 0x2c7636086c50d5a 0x9ca54dca9b140d))) (q (q (w 0x268258fc279002e 0x38c40649a18d2a 0x176a590c0e9101b 0x2a7a591c20f0a5a) (w 0xd1419a4b258682 0x284a593c69b024e 0x10e42904a13824e 0x1ec05c4b2f88f2)) (q (w 0xf92598c05b05ba 0xe62599c2a9053e 0x27a259ac2850516 0x90c4e34b37867e) (w 0x2a624e3c3391116 0x227a59cc0fb0682 0x114259dc6e70db6 0x2cf6205850b002a)))))) (q (q (q (q (q (w 0x2cfe35481050a21 0x220644083b11225 0x9a25a0c60d0c09 0x49c19b4b43843a) (w 0x2d1e3728b12968b 0xcd25a4c68d0a45 0x179a2cac3330b2a 0x1b4448945e78ea2)) (q (w 0x18ae317862b1102 0x18be2fa89510be5 0x157a3a8c03f1485 0x32c1f8455f868a) (w 0x1ba444d48818046 0x1674489462b8c56 0xe8631588f10742 0x178e17c83410bc5))) (q (q (w 0x2bea1d0c3a111c9 0x138c38a462b89c6 0xcca44dc5750d42 0x1d7c41448e585f2) (w 0x244e089833a91e3 0x1c124a8c1270671 0x95e12c82570086 0x1792382c0430871)) (q (w 0x27dc2204a438f4e 0xdb418349f78bca 0xfec2ab84f495f7 0x68635081a089eb) (w 0x10e25a5c33f1239 0xd0c1f34b4d917e 0x175426d8538969f 0xebc5a74b518bae)))) (q (q (q (w 0x2d4e2be873c969f 0x182a080c1011419 0x14bc49a4a0d8a32 0x2d365a68522926b) (w 0x96258ac5a51629 0xf0c0e2803b057e 0x200a5aac1f7127e 0x2d5e4038819127e)) (q (w 0x2054560874d1585 0x16945aa4b5991e6 0x2d663738b5896ab 0x23cc4418b151055) (w 0x2d6e3738ac11586 0xa525aec3c30dad 0x4225afc56b0af6 0x2d8641e85bd0042))) (q (q (w 0x21025b1c04b04d1 0x186458d4b658712 0x2d9e372889c9637 0xf944b789df0675) (w 0x1ffa4efc3a10d3e 0x1fd440087e30e9a 0x2aac412474d8fd2 0xe841a08aa896d3)) (q (w 0x184c26c844e96d7 0x2dbe1c88a5c96db 0x262e07c83411315 0xcda5b4cb6910f1) (w 0xd1445c4b718682 0x2dce1c483e89173 0xcd25bac6e910b5 0x22125bbc3450762))))) (q (q (q (q (w 0x2a825bcc919133e 0x94c3034aa18742 0xe9c1d6828c96f7 0x22125bec3a1066a) (w 0x2dc25bfc7ff0682 0x1e7443c4b8185f2 0x2dca3cec83d0fd6 0x85a5b9c34b041e)) (q (w 0x2af210bc9df0d3e 0x21b24efc60d0ca6 0x5625c1c807071e 0xe844c34b85868a) (w 0x263e1d0898e930f 0x155e2b085570ef9 0x221a2b0c98f0675 0x2ac23bec86b107a))) (q (q (w 0x206444389170402 0xc6a558c3a11002 0xec12c4b878696 0x71425986d89713) (w 0x2e361d88ac89717 0x2d025c7c87b112a 0x1b4a5a0c5dd0ca6 0x2da43fa4b918762)) (q (w 0x2e4e34885f296d3 0x26e45cac6611361 0x2e6630685f2972f 0x24ec49b8b97112d) (w 0x11125cbc3a10d46 0x2e6e4d886530cbe 0x248a5ccc5dd1731 0xe8414649238742)))) (q (q (q (w 0x24961d08924851b 0xe0a3dfc3a10f7d 0xe844f843838742 0x26de1d089b693e3) (w 0xdea4f7c3a113dd 0xe844e9437b8742 0x29261d08a4893a7 0x20ea526c3a11499)) (q (w 0xe844b9483b8742 0x2abe1d08aae92e7 0x26e255ac3a11569 0xe844e049b98742) (w 0x2a761d08a9c9383 0x222a554c3a11551 0xe84003488b8742 0x28e61d08a38800f))) (q (q (w 0xb724b7c3a112dd 0xe8400542dd8742 0x361d0800c8017 0xb5242ec3a110b9) (w 0xe8418942d58742 0x97e1d0825e8627 0x12021abc3a106ad 0xe8429e44818742)) (q (w 0xe8e1d083a28a7b 0x17120b1c3a102c5 0xe8414b45c58742 0x156e1d0855a852f) (w 0x273a2acc3a10ab1 0xe8401449cf8742 0x1c3e1d0870e8053 0x1bd2380c3a10e01)))))))) (q (q (q (q (q (q (q (w 0xe844cb46f58742 0x253e1d0894e932f 0xc5a582c3a11609 0xe8459843178742) (w 0x27ae1d089ea9663 0x271a54dc3a11535 0x83c40843a18742 0x2da447b49c78402)) (q (w 0x1c3dc4b6990c6 0x2b4438781928f73 0x343cd470f8636 0x263c3694b9d800e) (w 0x2e860068780973f 0x1e825d1c65f1361 0x2e96003800d0016 0x2e9e2b485791736))) (q (q (w 0xdea046c6150119 0x2c3dc4ba985ae 0xb8c49147b9801a 0x271a5d5c3e307d2) (w 0x263c55f49c781d6 0x2eb61be894e957f 0x1d76003800d0eb9 0xdf4491894f07cd)) (q (w 0x2ebe1078bab071a 0xfa41f183a7129d 0x2ad44a789e69763 0x1c924f3cbb106fa) (w 0xbec4524725878a 0x26c433a88429767 0x1aac36186c50d3e 0x5ec0e24bb58bae)))) (q (q (q (w 0x28ca051c11d0146 0xbfc1b58333035e 0x9a08ec3a1051a 0x2c5d0417b80f2) (w 0x3a443143a1800e 0x7ac3e44a338fea 0x1ff407488669743 0x1f8c07587e8976f)) (q (w 0xe0c3624bb9900a 0x2ed61c18bb49777 0x2dba5dec6df0fd9 0x27c44b147038e06) (w 0x1f1a4b1c3c1131e 0x9245b84b6f83b2 0xb6c173828c96e3 0x83c1018808977f))) (q (q (w 0x1a9c1148b369783 0xefc1dc828c966f 0x2f0e36f88a08773 0x4725a7cbad169d) (w 0xec41f082d705c6 0x2eb625586ce823b 0x2eee33a865b1775 0x1c006800b001d)) (q (w 0x2f1e15086c4978b 0x1b0a5e4c661140d 0x1eba5e5c6a31372 0x2f363f180f101fe) (w 0x22fa5b8c2f916e1 0x2e545da4bcf8602 0x2c3ae4bb58afa 0x2e760058b9c8ebb))))) (q (q (q (q (w 0x22fa5e8c3a70519 0x2f3c3c14bd385f2 0x22fc34c880a97ab 0x2d3e5a78bb097af) (w 0x2d3a5ecc36b0519 0xeb45e84b4f83fa 0x22b629b88ac97a3 0x1be606f80e70df1)) (q (w 0xa325edc4c90bad 0x2f5a4f0c3b913c2 0x1a7c5c94bd78c2a 0x2e4e3b3861b0c72) (w 0xf925eec4c70cd9 0x2ea45244bdf82c6 0x7ec0ac4a499762 0xa6c4c74ba9823e))) (q (q (w 0x20025d8c33304e2 0x4225f0c81901ca 0x42606480030246 0x26920e1c9af0385) (w 0x195c3024225844a 0xa344eb83bc935f 0x2f8e26f85da877b 0xa325f2c5a317b5)) (q (w 0x122c20b4be78c8e 0x21be30b886e97d3 0x2fae07c89f10635 0x17dc2fa802314f1) (w 0x21be02c886e94f3 0x7f455782a107d1 0x15ac2bd800c955f 0xa4e149814497db)))) (q (q (q (w 0x29225f7c2c50705 0x15444c14a498412 0x2fc62a185889307 0xfc25f9c7470285) (w 0xefc19d4bf59476 0x2fde26985da877f 0x29225fcc4cf0d0d 0x46419b4a498686)) (q (w 0x8041bd8baa97f7 0xed416b83e69757 0xa3216bc2011756 0xf825d5c2e505b2) (w 0xd0c178864117a2 0x279c355811c97fb 0x3ac40c411d8686 0x25be15c896e97ff))) (q (q (w 0x25fe10e897f09ed 0x1b4c3a2c7451245 0x1b442578ac89803 0x173c4204c038d56) (w 0x297a602c3891472 0x27742ca4c0783da 0xa7c4914c098666 0x8044d3894d07c6)) (q (w 0x19044914c0b871e 0xd64320898e981b 0xd64606894c981f 0x304632a8684981b) (w 0x304e20682330bed 0xf9260ac03f0c0d 0x131c3434c17956a 0x1ab40b18405062e)))))) (q (q (q (q (q (w 0x2ad260cc5f50be6 0x1a7c3b04c1b8cae 0x30764a782788ec3 0x1e7c3ba86911831) (w 0x181260cc6390d3e 0xaec3344c1f8cc2 0x7e408f8aa69843 0x5a435787bc9847)) (q (w 0xe344918bc882d3 0x186460c4bc9956a 0x2d3e1a18b4e9833 0x2c6a612c46917a1) (w 0xea45ef4b1b89b2 0x1c0058778984f 0x1d1c1864c29801a 0x306e60d867e9857))) (q (q (w 0xa523bac77502c5 0x307a616c5690af2 0x26fa4f5c28d13d6 0x131c60849bf880a) (w 0x307e31f86869823 0x30be329865506e9 0x109a618c6410519 0x18fc1ba44278caa)) (q (w 0xe5c32d89869867 0x7844084c358706 0x18c420f89f6986f 0x37414649f7896e) (w 0x30ee34886af1873 0xe0a313c60d0c4d 0xe5e1cb89870cc2 0x1afa4c3c6af17cd)))) (q (q (q (w 0x21c25f3c6450b0a 0x261c3624c3d890e 0x1afa4c3c3830d86 0x9441df4c3d987a) (w 0x191c5e389a4877f 0x261e2be8986978f 0x5f261fc661147d 0x152c2774c418a92)) (q (w 0x270c1b580d781ae 0x14ac581454b85fe 0x2bce2d38af29607 0x2ce2509c5291425) (w 0x149444d4b3985f2 0x2f4e19f8bd29137 0x2d62573c34715cd 0x1ba45ad4b598dd2))) (q (q (w 0x304e3538c1296b7 0x2f9a213c613084d 0x16bc16a4be78d3e 0x1bd61e786f485ab) (w 0x273a1dec9f10779 0xd3c16b4c438412 0x279e1a189e685af 0x2eca4c3c69f130d)) (q (w 0x240514bb385f2 0x258e19f89628147 0x156237ac33d0de9 0x82c5984c45868a) (w 0x28e23680a29663 0x2102623c3fb09f1 0x1b02624c3950afa 0x1abc6184c4b854a))))) (q (q (q (q (w 0x51a618c6c30d8a 0xfa2626c1eb009a 0x2bea56ac6c115aa 0x1a5419d4c4f92ea) (w 0xee454a89e098a3 0x13342628006952b 0x2bbe577894c98a7 0x156a62ac16b0381)) (q (w 0x1fbc0ae4c57868a 0x26942fc844d081a 0x25cc32386c10d22 0xfa41f183a717a2) (w 0x1f8a206c69f068a 0x26ca226c1e903de 0x1b1404a86af054a 0x3ac403409593e6))) (q (q (w 0x2544b547ef90b2 0x28e204ac3950afa 0x1a4d2c20f0696 0x263c1ac49b38c96) (w 0x109c1ba4c5982ca 0x120c20b4c5b8d5a 0xa843174c5d8892 0x27aa62fc5dd0c4e)) (q (w 0xa325dfcbbf0512 0x2b8e35189b915c6 0xfd2630c00d103d 0x318e005800d000e) (w 0x3196348868b0d85 0xccc34c82ff13d5 0x23ca4f5c24b131e 0x1f12633c6e70dd2)))) (q (q (q (w 0x1ab44384c6992ea 0x18e462f895898d7 0x139c4b84c5f8c1a 0xec460140f381e6) (w 0x1bce63486f292e3 0x24da636c5830e79 0x842854c6f9792 0x31c6128828c8a17)) (q (w 0x168c04fc09f0389 0x15a42bc88d498e7 0x1774307870a98eb 0xf8c4b783e88e17) (w 0x31de15c828c92df 0x31e61788bfd0d0d 0x31ee1fa83f11015 0xcea63ec4830831))) (q (q (w 0x81c3954c7f85fe 0x268433c89289903 0x2c00683ee9253 0x1442641c413081e) (w 0x1c1ab800d07e6 0x8244b743578016 0xc043c14c85871e 0x30d661a8978990f)) (q (w 0x16ce23184670b65 0x2f3e1a38119179d 0x341f983ef1179 0x1f04269800b000e) (w 0x15d44ab85db03b6 0x2f443df49578a66 0x1abc3208c269913 0x22f2613c6c30d8a))))))) (q (q (q (q (q (q (w 0x26a41864c8b8832 0x26a634f8626861b 0x14222f3c21d0bcd 0x3236350856d09ca) (w 0x10da606cbc91819 0xd3c1f04c8f8952 0x7e462b4c9185e2 0x160c0fa8c269927)) (q (w 0x1ba44504c278d42 0x8540348278992b 0xd241f040698486 0x88418e4c9785e2) (w 0x12642fc4c998692 0xe344918a9a8933 0x326e002849c9537 0x2c1f981070a21))) (q (q (w 0x1914641800d000e 0xf144cb4c9d8d42 0x1d1c3e243c58d56 0x1f12390c0e30e42) (w 0x2fce07181e317e6 0x38c615cc2b028d 0x1d021b8c371193f 0x1f3a3a0c6a10b06)) (q (w 0x1ab46414ca1809a 0xdd25c9c7671726 0x340834ca38afe 0x329e1078956994b) (w 0x134c1ab80071949 0x2ab42ed81db0f82 0x15d4350838f07b2 0x1a4c2844357994e)))) (q (q (q (w 0x32962578682955b 0x8e2653c5990e65 0xbe42de833d08c2 0x2ad46184ca98712) (w 0xbc440d8ab49863 0xe0e1c182129037 0x15d435087151915 0x2b0656088a09917)) (q (w 0x2a724d1c9a30fd9 0x3240834a9d867e 0x326432686f69957 0x15d443886950712) (w 0x13342e948718d42 0xcf45b24c998a62 0x1de03b819a995b 0x18fc657c6931915))) (q (q (w 0x1a841ab86f70d86 0xf642ed43578aea 0x32ce3618c3d1963 0x14243d68cb11411) (w 0xd5c65986931916 0x1a0a1abc5750d42 0x1ea445e4cb18cda 0x15d43508c83193a)) (q (w 0x2f9c00583f28f53 0x22f407981010d26 0x3ce2ba8c830f52 0x315a058c3430161) (w 0x16845d14101841e 0xbc454d80b08f53 0xe246128c96917b 0xe4e1c98ae29747))))) (q (q (q (q (w 0x2ad2571c34f175d 0xe3c6134baf85be 0x30463098c1097cf 0x1a441c683890c5d) (w 0x309631c876712b2 0x1932170c2e10519 0x263c6014b339666 0x308e1a28c22984f)) (q (w 0x1b0a62bc2530665 0x1e12556c6a1155a 0x16f202cc05900ca 0xfd42f94c9d8452) (w 0x3464180070016 0x19fc3e087ad094a 0x18e435082f10ede 0x32d606581069967))) (q (q (w 0x307660e83a71519 0x261200ec01d0469 0x4bc19d43c5878a 0x2ad41e8849e930b) (w 0xb4c5b1449f8d36 0x1ef61d387bc96c7 0xe4a4c2c2531309 0xcfc4724cb78516)) (q (w 0x104c2fc48e58496 0x12ac3344cb98466 0x314429182c10c02 0x32ee36986d70d26) (w 0x9c2654c6a31951 0x89c5f582d90f32 0xd3403381ff00f2 0xb66093883e83ff)))) (q (q (q (w 0x1e662ce852b0a35 0x37430182890519 0x1b4434886b10d66 0x20fe1d88653052e) (w 0x32f651786930f31 0x32fe21486170c0d 0xc2610e83fb0611 0x330627185250a35)) (q (w 0x146a55ec6551579 0xdac0b14cc38d1a 0x49c19d4cc587c2 0x180c0218254998f) (w 0x1c8c2b14cc98c0a 0xaf452d456381d6 0xd7c0c381748e47 0x9a52dc1af01a2))) (q (q (w 0xa1c15582a5030a 0x1934224844b07e2 0x1b1434f851b0ebe 0x3440d78a5b0d86) (w 0x11b43e084e08893 0x1bb461e4ccb88ce 0x15a43568ccb09b2 0x1b9c46b46ed89ca)) (q (w 0x1bb635086ec987b 0x23aa665c6e711cd 0x332c4484ccd946a 0x6c44448ccc999f) (w 0x1ab42b485d5035e 0x153c1e288ea99a3 0x15a43568cd10f2e 0x6c428e8ccc878b)))))) (q (q (q (q (q (w 0xf14346854f035e 0x6c62b485d50d5a 0x1e5c1e2c4490a39 0x1364356846709d2) (w 0x332c2b485d50ba6 0x11262b485d309b2 0x1ab443b8b9111d5 0xf142ea4cd19122)) (q (w 0x13a43cb85d309b2 0x1ab4233844919a2 0x1d7c21c43c58ad2 0x222409388868893) (w 0x138427488f10e66 0x11b42e985d5041a 0xf1423385690d5a 0x23ac39988e099a3))) (q (q (w 0x11b410684e119a2 0x17542e986ad08ce 0x334e1e28cd18ad2 0x1d7c09b8c390871) (w 0x190433c88890a36 0x5bc0c38c650d8a 0x175423684e90f2e 0x1ab40b681b10ba6)) (q (w 0x2eec4d84c398ad2 0x17541098c3911d6 0x137c66983c50362 0x1dc25ddc5690ba6) (w 0x2ff422087e718d2 0x296c09b841f0d8a 0x222428d875f01a2 0x1fa4274879707f6)))) (q (q (q (w 0x12dc3f887f30fee 0x1d9c1e281b10ba6 0x82435689651772 0x334c2b485d51776) (w 0xf8419586048883 0xe9c33d86790cea 0x4dc0ba8c650d8a 0x22243af80d114b6)) (q (w 0x11b4274879711e2 0x175410481b10ba6 0xfec4fd46758ad2 0x1f5c46f88c1009a) (w 0x8245dc84410cea 0x1d9c26f8bbb12ca 0x12dc2ea81c90d5a 0xf1466985690ba6))) (q (q (w 0xa1c34f864c8883 0x296c0ba86c30d8a 0x333c3cb888901a2 0x11042708211040e) (w 0x1ab4233846d078a 0x6c42b485d50ba6 0x137c33a8212878b 0x1b14143869f0c9a)) (q (w 0x34452d81750d86 0x175435684671112 0x1e5c0d885690ba6 0x81c61c84e08883) (w 0x1754233846d0882 0x236a220c5690ba6 0x23c437684e10e66 0x11b42748441041a))))) (q (q (q (q (w 0x17542e986ad08ce 0x2332220c3c50ad2 0xe040c246758dda 0x13943a788610a9e) (w 0x1b0c46685690d5a 0x17540d886ad10be 0x6161e284410ad2 0x1d3c38a8cb50a9d)) (q (w 0xc0c46686a109ca 0x334433a8207030a 0x15a42ea85d30d5a 0x236a0c2c441078a) (w 0x153c52d88cd1546 0x136c37684418baa 0x1b0c2e98185078a 0x233233ac6ad0ad2))) (q (q (w 0x136c376867509d2 0xf142b485d3030a 0x19e644488cc8ceb 0x19d4356868d0881) (w 0x174c0c284db0dda 0x19e2220c3c50ad2 0x223a33cc17501a2 0xa1c33c82090dce)) (q (w 0x153c22086c50c9a 0x235c33a868d0d3e 0x61426c84db0dda 0x17542e981b1078a) (w 0x6162b486ad08ce 0x11b4270852b1199 0x234a0d8c18508ce 0x6c41e2c8db0e66)))) (q (q (q (w 0xf0456441b18d5a 0x1106146887511b6 0x1b1422086411879 0x175c1048187111e) (w 0x6c60b785690362 0x6c60d887971199 0x62c46d8bb508ed 0x19d605680b88883)) (q (w 0xaac0868003002a 0x19344218285053e 0x110436186c50d3e 0x81c5a88c810f2e) (w 0x5b4233846d0362 0x6c6356856912d6 0x6c60d889bd1199 0x62c4758bb511c1))) (q (q (w 0x1494361854f030e 0x1ab40d886a109ca 0x26320c3c1850ad2 0x17b434e418b8686) (w 0x3540658511093a 0xd7c35f8175000a 0x3332065c6a10d86 0xa341cc80cb0766)) (q (w 0x1afc2a7835f0552 0x1a8429884e50d86 0x6142b486ad119a 0x1c9447540cb830e) (w 0x1b0c4dc86e711ce 0x332a0d8c6ad0ad2 0x3d4288849d0ece 0x153c0d88175000a)))))))))) (q (q (q (q (q (w 0xe04466853109ca 0x24444886c30d7e 0x1ab435c80cb12ca 0x2460c381850ad2) (w 0x32e37383c511ad 0x223c46d8a2f10e9 0x1ab404885250196 0x14b44664091830a)) (q (w 0x2460c280910a66 0x1b0c362869f1665 0x7ac0ea87ca8197 0x20740e987d0830f) (w 0x296c4c641b1830e 0x2d32103c3d1156a 0x1934143817501a2 0x2ff4347869f12ba))) (q (q (w 0xd0c10386c30d8a 0xe66021833a840f 0x9c23781350305 0x1b0c34f8415046e) (w 0xd8c1af83670116 0x1ab42338175050e 0x584146402789d2 0x12fc4fa408b97a2)) (q (w 0x245c48087e10ee6 0x232c3e681470e2e 0x19040488bb91002 0x1b14361869f083e) (w 0x148c21c808b071a 0x24068817301aa 0x1c4103806f004e 0x7240fe82110412)))) (q (q (q (w 0x15a44b2846708da 0x13a43568a2f0f2e 0x61429585250a5a 0xe3436240918b2e) (w 0x22c0c1c64102c3 0x5cc06a85230872 0x1bc013800901a2 0x13a4233846d09c2)) (q (w 0x9e356896500e2 0xc9c31286050871 0x31941f2869f0012 0xba4583866b02ea) (w 0x1be1428287071a 0x5cc06a808b0871 0x2cca06ac46d0012 0x5d41af86c5042e))) (q (q (w 0x145c0378bd101aa 0x1ab4517846708da 0x279c013872b0e02 0x14b4292852b0bae) (w 0x165c2b48797030a 0x5d41af80ca80df 0x1bc291812d0652 0x119c01387010e56)) (q (w 0x14b427487970d5a 0x175c0c2852b0a4a 0x9e4f385970ad2 0x1be04e82dd182d) (w 0x24e449389290675 0xf421c806f09c2 0xebc09981c50a46 0x13a4233846d02e2))))) (q (q (q (w 0x19045e883e4807b 0xc33a40cb82c6 0xb740868015075a 0x20e4599864d00fa) (w 0x1b0c34f80cb09c2 0x5b41c78b5302de 0x119c236803d004e 0x14b43cb86ad12ca)) (q (w 0x175c0c2852b0a4a 0x9e04885970ad2 0xf6346849f0d85 0x23aa048c5991721) (w 0x9e3568091004e 0x32e4f3833d1471 0xe241178bd107c5 0xf8206ac5bd067a))) (q (q (w 0x11a45be4171929e 0xcca0b9c2f9067a 0xf843ba82f713ba 0xbe41c4822f17a2) (w 0x81e19e87010b7a 0x23341afcb1916c1 0x2d9460285750b92 0xcf410380cb1892)) (w 0x197 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,1026920227352682521),(9,6789194545579405975685),(14,810742502202318989),(19,1139534415481282743),(20,8043748802220925706372),(21,8781695141208057897161),(24,9408924972110828986569),(30,5132068666242220781495709611663521),(35,9003002018100078477460),(43,65289410679057909309161607),(44,8855342471824217809008),(52,2587191369430899255883743288975474436217208984),(55,626455997559799330468558676111),(56,954862087519273109),(57,77077913371529712034717864),(58,1144020420103372816),(59,36558191927280464109599749622318907532),(63,8301958157414907936913),(69,69822587363727434677846166),(70,9408924972108949561510),(71,12101424440460527869977),(72,9408965501208470495415),(73,1148555358362910879),(74,76472970819332340091953300),(75,1148550411634589886),(77,140203706269907),(79,67103020796430335752716433),(81,67103020661321796974485639),(87,5172633490890096238072543470485671),(88,9408708775686329204905),(89,9408924972660920434854),(94,62870636653085369849487502),(97,869299193969549462),(98,1148557009375387855),(99,108312969494662),(101,626465669077023212690807652436),(106,9335083931726855446688),(107,117661972979867),(110,8892375605650314944687),(112,7969961829224622252167),(121,5132016674271986428058218142269592),(123,65288783422205409042309253),(128,9335137992515241042073),(132,7822243731756700311687),(133,8412688192242479177875),(136,9408924972109419585729),(142,631425892489710327135999434904),(158,12101501001654058819601),(176,1139540462862344365),(177,132504104681649),(178,1148557009375109293),(180,76471568700152851494854813),(182,9224371956933029240979),(184,7121298999747664085161),(185,9334921796642577653910),(189,59243416400319521383055493),(193,1139543211641413805),(194,1139534415682822360),(195,711647910324084761),(197,7121298996998146695318),(208,9335043411426850447508),(209,1026940575633997924),(210,9408924967160811806901),(211,119861130412236),(212,9408979022452847386812),(213,1040449725718405270),(214,117660697698485),(216,864777999537676313),(221,465513817670859332133254717580),(223,9408852905718818726041),(225,594283460661206683532781674650),(232,711654512695975969),(237,1013430876934627488),(243,9408852905719624155286),(255,6678482549341814923397),(259,76473007712827085587652776),(267,5132016672759906699228910445658262),(268,161631296610310),(274,9335097462319832473769),(288,224305607139334),(299,69521204589672049623236775),(303,1148550411030372524),(304,16913006689),(319,1265603307733590024),(320,7121289989799294664879),(321,14508622630536774728974344),(324,72846562326915467196104877),(326,12483674284),(328,7121289989799294664863),(329,24181209923189713613799432),(330,981897982156210240),(331,1148550411634352305),(343,37056632180424777868648959363538632844),(345,70126220906306276918108296),(346,72846304000439192561197192),(353,604183655912936430039030988932),(358,7564052382712339865754),(359,1139544861982556347),(362,9408979020803177095327),(363,1148524019194241177),(364,8523364151435908800665),(366,106115355779217),(368,1085469776657350801),(388,3726625148993387438100),(389,11363757328497979400212),(390,1337602078234935316),(393,9335178533707510620334),(395,981897982156251301),(397,846777897163456660),(400,9002961468658854166676),(402,9334921797192333394068),(425,604172774547398091968487817364),(427,5132014198391834056803426925748404),(428,1148557009375518910),(431,42041338596485059707794362244107829400),(440,19647000085756718019190792),(442,139652608147660),(443,1337586683192983560),(445,106115557081245),(449,626455695291396896018006212752),(457,1139543211641315502),(459,9408979015303874142365),(460,7342659925882862485639),(461,1130533811484336284),(463,14508622639543973983731720),(464,1135026966690889852),(465,9408979020801700724917),(466,12953575454),(468,106115691282591),(476,105015642783903),(478,9408654724793481027741),(479,8523220018653901873302),(495,9261364504478491115668),(501,1148544913472209071),(502,1135029716073283614),(503,108311694327940),(504,109411205955716),(505,116008275722372),(506,124804368744580),(508,1603350193599258697),(510,8523368657784918950023),(511,229255422976068),(512,8892199941622528737425),(515,7969916788280344584325),(518,5132016671551276041030259505889433),(523,954875284611965060),(524,1026932878649892996),(525,1026937276696404100),(526,125359158239381),(528,9408852905719019782279),(529,8560158544446727987336),(531,1085494518957596873),(533,40546078726349731936860903593536077972),(536,8191327264457945694343),(539,963883583378350214),(540,1035941177416278150),(541,1035945575462789254),(546,1080983771162443888),(547,959376134184804486),(548,569519521424225367597751271623),(550,702645111263600673),(553,70125667467949770584162437),(554,70125630596977422077821064),(556,70126220951332925597876358),(557,15436906723),(558,8560262142083443769477),(559,574473094970082798742581878982),(560,9002857885867424759941),(562,112709740839044),(564,9334921796642577686697),(565,113809252466820),(567,120406322233476),(568,1139511872942645421),(570,9408965509455546138830),(571,9408979020254428250318),(572,8523395679932774531204),(573,66498484090639526938181777),(574,1148555360107741359),(575,1148557009375371469),(576,7859141737249454276765),(588,40546241087151246373718810008516706468),(590,1067478469435760772),(591,626461437836681584736734617761),(593,8892344075503711551645),(600,900803498021822473),(604,9408924972110828724393),(605,1076488417469587590),(606,122608969900183),(608,981886983952621719),(616,981902380739747991),(631,981902380739747986),(633,8302007728900203421856),(634,12544348975607361216585),(643,626473225859560463716573192213),(645,8117540287062857785477),(649,1148557009039925461),(670,77076142303933757819977876),(671,76473782561664169179316385),(672,1148557009375502556),(677,5071206583964293841118646878298295),(681,19732636255214703073706296736872616951727806087300),(682,294039193618516669775639425767550124998800),(683,119688268305299409180672066),(684,9408978994412817670304),(685,9335137974922451017888),(687,65289927228437014676447380),(688,9408663734191759081622),(689,562996686692458525),(690,12101519022649973981192),(709,1013428127752511641),(711,9371963921168878927944),(712,9408924972660920287408),(713,8191327264458147291289),(714,69520245219352135872135336),(729,1008928926440464542),(733,131404995559591),(734,1139516820879220900),(735,534855083523314630902685024391),(736,8855513643798457016494),(737,1035950523265114246),(738,9408924951217289207968),(751,7969822190145161560199),(753,68916630855267512113897604),(755,3984951612623907266598),(757,73753367372096930460377261),(766,8892393620047616409767),(787,9003096605238333579428),(788,1135037413527748780),(789,1139534415213011140),(790,1076461478293684399),(791,604186074354943536044875022504),(794,972895731307823254),(795,13429788193594314162220),(807,1135039063399170220),(808,1144045712428294318),(819,1144046262788341966),(820,1080995317645164718),(821,1144046262788145326),(822,1144045712428351662),(825,596759340850327303037004316812),(859,1144052860663316666),(866,139104060407996),(868,9408812373322977894598),(874,1031445275377049801),(885,138549740314664),(887,1035925232349929606),(888,1787965337157812228),(889,30527332484806378459922440),(890,9002880407713986551985),(891,1139540463198052540),(892,15089819494548301324294),(893,7748447747163028619411),(894,3547445),(895,8892393620598513279152),(896,9335065917328413089937),(897,4462585730052859261148631011664020),(898,1035941177416278183),(899,8302025743849005637833),(900,8892344075504382976160),(901,1040457422299799716),(902,3481873),(903,4624867291314047752396682950844564),(904,9224471042172816867506),(906,9003002018649834406021),(908,3514649),(909,3547417),(910,27808430103891370167156756),(911,73751743860435318383739014),(912,30527332484805828972584982),(913,869295894897680544),(915,8892344075504718635209),(919,9408884439714182586569),(921,1148555360108077278),(922,14499618272979467206722),(923,1148548761964372158),(924,1148550411231813822),(925,1387155418501259293),(926,1139540462862344349),(927,9408879933364501004454),(928,1139548158973976733),(929,1148548761964232863),(930,1148557008569901247),(931,2531609),(932,169881795076132),(933,1391665616876118045),(934,5608368697541545656344),(935,9335065929974743187604),(936,7969822193993922060423),(937,8302034751047723122833),(938,17047716080),(939,972895731106570390),(940,5152286703870782334873201594843286),(941,9002984002601856114836),(942,981897982156013608),(943,999917878962176135),(944,9335137996365948010660),(945,9335137999112780685444),(946,1139528917520589001),(947,1139548160853319900),(948,9335065929974206136480),(949,8302034753247350628505),(950,1026900988382969956),(951,8892393620597372362921),(953,3481929),(954,9335137994714264338609),(956,900800198816596040),(957,954843394345042004),(958,1144053406526242868),(959,864771401797632064),(960,1134987379439861884),(961,139647775719556),(962,1080944183911415920),(964,8892402629995650343087),(965,3416405),(967,8892344075504449691793),(969,117657543164036),(970,8191327264457945718919),(971,1139534415481462938),(972,9408852905719624179910),(973,100065357119620),(974,9334921795540850835480),(975,1139548160853319868),(976,126453636186244),(977,382843355748802580),(978,67103352950441143683924100),(979,3481957),(980,1148557008704381135),(982,1139529467276435661),(983,684627416702812184),(985,1135039063399170237),(986,1040449724912705683),(987,1008886589873487968),(988,981897982156111924),(989,657604719426961424),(990,9224241334949502181530),(991,8523251547150365327510),(992,9335137989218249908424),(993,1148557009375502524),(994,1387164214124421140),(1001,72846230253995843654844549),(1002,968379483134885918),(1007,8892362086054467592393),(1015,819754098697609237),(1021,981897982155882520),(1026,810733700538114069),(1029,8560329705973257527465),(1030,7822122094977765023765),(1037,626470506366942352223598256297),(1039,711649014467035166),(1040,1049465172316979241),(1044,569519521424225367597751271558),(1048,277330607695589446404865884176),(1049,990910129817165977),(1050,9334876759545986842757),(1051,1013430876867518665),(1053,1085473625350774944),(1054,1139516820879220884),(1055,9408924972660920164535),(1056,76472970796818191319736488),(1057,626470203840285489743847989396),(1060,8892402627798036652237),(1070,1148541615004549255),(1079,8523301086745326813319),(1080,5132043909859803312036522180911273),(1087,1148552610657870031),(1088,896324638145159302),(1092,999919528296767638),(1093,9408668240540568223894),(1100,9408979012007084171447),(1101,1139534415213011077),(1105,9408924974859943280809),(1106,77078356052838589796892830),(1108,1144039663100141637),(1109,73751264213560905203613829),(1110,68009493773203469805756551),(1111,9335137996364538290321),(1112,1148557009174143191),(1113,17047715905),(1115,63777626210742464689619076),(1116,9408708772936409096342),(1117,8892344075504718643407),(1118,9408979020801700716713),(1119,8523224525002509721750),(1130,981901280825409620),(1138,1040435979809628329),(1149,9408979022453182972082),(1156,16913399905),(1157,1040457421293019305),(1158,1139540462862327995),(1159,9371954918370355814558),(1161,855784546461073431),(1162,131956428742752),(1165,828761848849604741),(1166,855785096552554646),(1167,6936804533563372576901),(1168,6383316631413488566420),(1169,140200686117036),(1170,77078356115904377541337238),(1173,9335011874132817518745),(1174,56826191963905616159858828),(1175,1013428127551529110),(1176,8449437548707872800916),(1177,1387141674135953433),(1178,64987179224159200287596694),(1179,1148557009576755388),(1181,1148557007965921461),(1182,1139534415213011092),(1183,9408663734191356371094),(1184,9408668240540568117398),(1185,101709120864280),(1186,106115288473640),(1187,8523368657784919367830),(1188,586853704731496090487578239174),(1189,73752777004220180550230217),(1190,1148557009576886460),(1191,106115355779241),(1192,7932955736791659626649),(1193,8117540287063462060180),(1194,1139540463332106397),(1195,9335137992516583030937),(1196,1139543212245614780),(1197,139104060145843),(1198,7932928714643804070023),(1199,9002970478057333629075),(1200,8892199942722308997289),(1201,77076068480927015890034836),(1202,1139548159443738805),(1203,1103500670391599254),(1204,711647912471830561),(1206,711652310518341665),(1207,76473561092631299072917664),(1208,1148557007093506231),(1209,105015844151461),(1210,3416373),(1211,1139543211641512124),(1212,1139543210634739869),(1213,154485410668564),(1214,959366236768223379),(1215,3726656680787848798228),(1216,382843355278901268),(1217,1607906569784827977),(1218,8523251546600273862791),(1219,1139536614907035805),(1220,8781695141206178586793),(1221,1139511323186667673),(1222,7010591510958125162646),(1223,140200551833772),(1224,963858841211764800),(1225,8302007728899599098006),(1226,9335137999664684245200),(1227,9335178535359059845294),(1228,76473413523137769741950997),(1229,9335065933273479381197),(1230,1139548159779184797),(1231,1148524020133961878),(1232,139104060407987),(1233,131954281480216),(1234,76472970819338938034225305),(1235,9334921797191997825177),(1236,9335137998565105508516),(1237,8560320698775009263749),(1238,9003029041897000100018),(1239,8892375605650314879142),(1240,140204713033950),(1241,9335119974269313196165),(1242,7969961829224420925593),(1243,623995533130310267332200071364),(1244,139100905971886),(1245,70124486732194071404748933),(1247,76473561146694288360972489),(1248,628947291516348159281778049172),(1249,9224471039422762541239),(1250,10920927384338698674214),(1251,58336611337101117405700117),(1252,9335151503865624019122),(1253,1139543210634780829),(1254,1603336997244936233),(1255,8892199939423438373021),(1256,8412616123095850721344),(1257,77078356084364336810074272),(1258,1085498367650955437),(1259,140204578291884),(1260,1950076232515354632),(1261,1531279404817883209),(1262,869298094524981415),(1263,1148550411634647238),(1264,549700692219197856098387468438),(1265,12101392913613734617113),(1266,1026930678417760325),(1267,1139516820879122592),(1268,9002857885867559002276),(1269,77077581330115492394139817),(1270,1261096408027660296),(1271,106115557138606),(1272,103915996954781),(1273,139102919237789),(1275,8744698052668633456708),(1276,9002839869819446468756),(1278,9335115476717939490980),(1279,2793753),(1280,1148552611127369911),(1281,3394583733124747935764),(1282,27808429941757935089778696),(1283,140204713033918),(1284,139101979844796),(1285,10920927384338228887560),(1286,71939609680768615469858967),(1287,9003002017000365522965),(1288,1040437078246555688),(1289,999917329071923353),(1290,1099002567986733211),(1291,70124486754712069675851909),(1292,9002984003701568995476),(1293,1085498367650930864),(1294,113260906135695),(1295,1026918033095172228),(1296,102768029566522674045952068),(1297,73752887558569537844977832),(1298,963857191877664901),(1299,8302007728900404797638),(1300,1013430327178879174),(1301,972895730301067411),(1302,8560118009301034106889),(1303,9408965501208202059959),(1304,8302003222551192674454),(1305,8264952076524132671509),(1306,1148555359033999519),(1307,102767107283366575700705300),(1308,76472970675218802156044448),(1309,896317493198864519),(1310,1144046262788087982),(1311,8781695141208258961583),(1312,4665489063924366747346849066451097),(1313,233653469487172),(1314,70124486732196270763475077),(1315,15643401971191922327581),(1316,1013416031312748701),(1317,9335065929974206242976),(1318,8892199941622528737439),(1319,8302007728900270194847),(1320,8892344072205848141984),(1321,8302021240249377882269),(1322,1071983720075149383),(1323,72846082459332233862955144),(1324,7969822190145161576581),(1326,4624934140076169162931527503552660),(1327,10330361346455935025169),(1328,8523251547150365376687),(1329,9335065929424987136153),(1330,1148557008301646014),(1331,9408708773487305965734),(1332,869299743725125656),(1333,68010268703105347361185942),(1334,1013431976379195542),(1335,846777897163235461),(1336,131951596904472),(1337,819750800968704151),(1338,105014636109975),(1339,9335097462319832539309),(1340,604184865318429938479321612437),(1341,68010010282024888819695752),(1342,968391031027835033),(1343,9408911461310067622054),(1344,1022420481855627428),(1345,10330307299411780313096),(1346,8892402626148500578480),(1347,9408852906269715513494),(1348,1085494519158849702),(1349,995412079304810661),(1350,855786745887121574),(1351,8523224525002509566087),(1352,131957302001805),(1353,1144046256411516969),(1354,549700692145356836058130727057),(1355,9261364524271848161428),(1356,8449437547608159715461),(1357,1148557009375207613),(1358,9408978992213727289513),(1359,828762948898250902),(1360,76473819184913246393303190),(1361,9408852906269715611798),(1362,9003029036947452944562),(1363,7121271975400382398614),(1364,9408668240540769550486),(1365,1148518522441425049),(1366,9335043411976606220476),(1367,8301904129064263000223),(1368,1144020415740608536),(1369,73753367372096930460573897),(1370,139101174472878),(1371,1135011022027219100),(1372,27808430103891370167140360),(1373,140203706007731),(1374,8892375605650516467910),(1375,1148550411030290604),(1376,17047617728),(1377,16913399873),(1378,1080994217999442085),(1379,9261364533069014925476),(1380,140204712902846),(1381,1148557009173881015),(1382,17047715953),(1383,9298185943824139460677),(1384,125355601207437),(1385,8892344075504718618825),(1386,42041906573286160531265475046471565472),(1387,1130522268155822230),(1388,7121271975400382447766),(1389,76775681939149551442460846),(1390,954875284611965093),(1391,9335137996365679403184),(1392,9002880406064719110308),(1393,9408979012005607579801),(1394,1148557007630377119),(1395,8560113501852780404871),(1396,17047715937),(1397,1144032513120985220),(1398,17047617633),(1399,9408979025752925774012),(1400,9408812373322977894601),(1401,1148538315932745878),(1402,65289927187903518518485139),(1403,99135643833552435346219033),(1404,7121267464103569645718),(1405,169337474686996),(1406,999917878961578119),(1407,9371914363979785453700),(1408,8523409190731656716435),(1409,1040455223679312073),(1410,1013429776952729733),(1412,1022438075987951764),(1413,9408979022454189424813),(1414,8265145769249180598430),(1415,1026938374059368485),(1416,544759510679549850211432243333),(1417,1008926177124515936),(1418,1148557008301383839),(1419,7121298999746992775313),(1420,999917878961954963),(1421,9335137994716411928752),(1422,626471413061271037147977580700),(1423,8560118009301034123397),(1424,954848886466486293),(1425,8302025743298779947161),(1426,824258249356419222),(1427,7933050317332106633369),(1428,9002880406064719110292),(1429,999917329072070806),(1430,1148557009375518942),(1431,549710667369995835210221011076),(1432,58337533764408135539343493),(1434,864795044384989340),(1435,1031427681043259561),(1436,1031424932129742981),(1437,16913006705),(1438,66498890031625530464845957),(1439,8117526774614708363397),(1440,1148550411634647206),(1441,10920927384338698674184),(1442,7932928714643804045465),(1443,1008926177124515953),(1444,1103503968926482582),(1445,855784546662424726),(1447,9335065917328345866399),(1448,557140121178941014935233298577),(1449,1139540463197888669),(1450,5172583969358076896419974768468118),(1451,6567788573550717419548),(1452,131953542570012),(1453,16106659870),(1454,1148548761762848927),(1455,8302030241949530955840),(1456,626461740068109465145184551058),(1457,10920981420936351916049),(1459,131954281029696),(1460,1008859096579031064),(1461,9408663735841026416790),(1462,72846304040972138493558980),(1463,5608458752490387791896),(1464,6752323575429251383431),(1465,9335065917328211706009),(1466,105565196656692),(1467,9408708772937214402710),(1468,1135013221117378684),(1469,8560329705973257527431),(1470,7121271975400583823510),(1471,1135008823070654488),(1472,824258248752439446),(1473,1139514621787897884),(1474,65289115526649130328965268),(1475,7121289988698641997972),(1476,1035923583082487951),(1477,631424986090556572836222460054),(1478,1148557008100139191),(1479,9408979013656820613184),(1480,1148555358832697527),(1481,76473450452714098546819241),(1482,1148557008704356527),(1483,9408979010358152175680),(1484,9003096605238333579460),(1485,77078356093387481265307760),(1486,119860593524918),(1487,1148555358832615596),(1488,5756032705080064180249),(1489,9335137974922383892649),(1490,126458468614348),(1491,77078356066365883702427760),(1492,68010047175525681025196180),(1493,102266461036689),(1494,1148555358832812231),(1495,1139543209829441713),(1496,5172482445883365844188034225176712),(1497,77078356052838589461323934),(1499,8855247886883912065045),(1500,810733705034899477),(1502,105563317837848),(1503,42374031015688258422173376107834196137),(1504,1013398437112578076),(1505,17047224445),(1506,981897982155915292),(1507,9335097462319832858797),(1508,1148557008704118973),(1509,1139548159443640494),(1510,6678405983748827086872),(1511,1040432130579177619),(1512,106115691372716),(1513,1040432131384615062),(1514,628943362212281995259318157444),(1515,72846303919357355160314006),(1516,75564874335436931207626906),(1517,8892344075504718569632),(1518,76775681952659249403863214),(1519,8892199942722309013664),(1520,1144000077460316181),(1521,8892344074404938121361),(1522,8892344074404334141599),(1523,9335137985918171078813),(1524,995412079304810628),(1525,6789217066326187810969),(1526,1013431426018943123),(1527,1139542110183596189),(1528,8265145769249046364316),(1529,30528955852333008499712022),(1530,7342632904285098229892),(1531,8892344074404938490016),(1532,8892393620597171101872),(1533,6789226075724599992467),(1534,76473450488728050480898217),(1535,1144000072963760149),(1536,9408979025751919280321),(1537,140204712779966),(1538,626466576952132673365574328488),(1539,10330613552982870097937),(1540,569510755752680858218204119208),(1541,77078356151918331220435097),(1542,9408979022454189777089),(1543,9408979020804653899959),(1544,1085494517682479280),(1545,8560320698774204096645),(1546,8560329705973257265287),(1548,9335137994714801250492),(1549,626470506366942365417737789616),(1550,70124818809623892112752776),(1551,9335137996364538552496),(1552,1080995317645164721),(1553,869295345141801113),(1554,626471413245774516029014679720),(1555,1148557007093424300),(1556,981897982156275784),(1557,18135842811238431282331656),(1558,9335065932723052347456),(1559,1085498917339742412),(1560,9335151512112028197038),(1561,9372085532657234690254),(1562,9408979020802506023069),(1563,8264843959344669401113),(1565,76473819441645366543835308),(1567,9408884439714383716527),(1568,1004404982089474194),(1569,8892344059559383851165),(1570,9408978994412750373017),(1571,1531279404348022804),(1573,9335178535356912214181),(1574,10330505479785952739345),(1575,229260858400788),(1576,1130507972356915350),(1577,1013429776953188485),(1578,67103463518288104782012566),(1579,8523251547150365376647),(1580,9408979020804250853557),(1581,628950013776414824465207754953),(1582,954878033323925636),(1583,626471413245770012429387202728),(1584,65894058146376852752597022),(1585,124809201172684),(1586,139103456428220),(1587,16107962433),(1588,1878056573507805204),(1589,76473561182722535221584076),(1590,1139540462392582301),(1591,9408979022453518598337),(1592,1040433780786299047),(1593,68009715161141307633746065),(1594,9335065932723455115348),(1595,105015844151468),(1596,626470506219260305545947963561),(1597,70126220757662196286144644),(1598,1026935627428962436),(1599,855786745819873430),(1600,8892344075504718160017),(1601,1031444175731146949),(1602,76473561115164140952289437),(1603,1144014922679632004),(1604,8523265057949247438998),(1605,626466576952128180762808254664),(1606,1139531116745236676),(1607,1004420378071195782),(1608,8892199942722308874393),(1609,9335137974922383712409),(1610,17047224417),(1611,8892199942722308972713),(1612,8302034753247149400265),(1613,1067478469435760787),(1614,9335083931726855446697),(1615,18135842811238431550808072),(1616,819734301917782025),(1617,9372085521660843303118),(1618,8892393615649570152624),(1619,9408965510005369086171),(1620,76472970675218252400263336),(1621,6641530511650326749316),(1622,76472970796820940031697064),(1623,626473528386311963368935227592),(1624,628946386445504106124769886382),(1625,5132046386948955289880037984575657),(1627,1139543211641364661),(1628,73753182891143744342892677),(1629,77077876437505318000713878),(1630,77077323003650213278130359),(1631,8523413693780588830886),(1632,1013431976379195590),(1633,1103503968993730758),(1634,619042864544620918604867977370),(1635,7932955736241568268441),(1636,71939646596776408078729384),(1637,16107880513),(1639,16107880640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969105,get4 s1969105 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969105 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac37b81ab0939 0xe341d8825911b6 0x2df419a8337050a 0xc040048005025a) (w 0x8fc56c8c3086c7 0x2d8c132811311ce 0x31a4389872d027e 0x203c09fc0e303be)) (q (w 0x2c3c2ba804b190a 0x1fcc42687d711be 0x32c1b18861119a 0x28bc46d43638e02) (w 0xd9e34486a1119a 0x109428d436386c6 0x233444c88da8767 0x226c083874e878b))) (q (q (w 0x4fa20ac4e30a4a 0x237c4078b0f0096 0x21843f9884d0fae 0xf142ba8c85082a) (w 0x32c380836306ce 0xa451583ee827f 0x226c1ab876501c2 0x9c27185250c56)) (q (w 0x23ac63788e086af 0x15d4350835706c7 0xd9e2cd8bda86af 0x32c09f83570789) (w 0x27f41c6801c827f 0x101432284970d8a 0x2c643d2401d899a 0x226c079859b1982)))) (q (q (q (w 0xd8a079c4e30a4a 0x15d401380f30d3e 0x32e065813f078a 0x4fe2ba86a106c5) (w 0x32c0138c9d01e6 0x2e8c504887081e7 0x282400643578712 0x2c6419a859b07a2)) (q (w 0x279c20a8301025a 0x149431583571492 0xd0c01380f3027e 0x4b45be40cb8196) (w 0x3ce17c846916c2 0x3ca065c0cb0789 0xe9c0bc40f38686 0x13ac096833501b2))) (q (q (w 0x26cc362413f8602 0x147428f85c907e2 0x13e21abc52b125e 0x1c4c1e2c78b1152) (w 0x28b2220c147082b 0x2ff430f8441054a 0x14742e786c50c8e 0xd5c51887050b36)) (q (w 0x7241a18899004e 0xd5e524880513ce 0x187c13d80450881 0x191c5fe8007125e) (w 0xf436082230af2 0xd5c349868d116e 0x2df419b83d107aa 0x22644ae88bf066a))))) (q (q (q (q (w 0x4fc40289e70392 0x9c1a18a49169e 0xf444c68ab4807b 0x29ac36143578686) (w 0x1a3c34d83570a7e 0xf64f3803d0d2a 0xd0c17f832d02e1 0xf841b5894e82e3)) (q (w 0x9c40228a04865b 0x2f441ea8331054a 0x1b043618551065a 0x5dc4f381c90686) (w 0x44c0138b4f1492 0x4c156444182e2 0x4e28d83f10446 0x1a4c2e485cf0d76))) (q (q (w 0x105620a814088d3 0x1141ba846b00ca 0x14ce32582a504e2 0xcc423486c50c8e) (w 0x1abc4a783e117a2 0xd0c44c80270882 0x292440289e70392 0x14ca220c1350226)) (q (w 0x7241a18899004e 0x1a7c524880513ce 0x17242e7801288d3 0xf5419884690d8a) (w 0x1a24346832d17a2 0x5dc4f381710882 0x2d3c5248343027e 0xf409a8113004e)))) (q (q (q (w 0x12b425582c88027 0x173c28d83f1000e 0x1a0b8c5790b92 0x146c2e984a1090e) (w 0x1f8402688ca865b 0x199c65f841507ab 0x1c164863f0c8a 0xcb6196859b0152)) (q (w 0xcb4235846506e9 0xcb60b888050392 0x1c4c4ba830710d5 0xcb429583d50282) (w 0xccc34c81711342 0xf6c55a849f0486 0x4d4009836d07a2 0x201409f803d0226))) (q (q (w 0x1c040e480f300e2 0x9c5248b4f13ce 0xd0c44c80cb09e2 0x4c44c88008027) (w 0x2d8406481728027 0x474475403d907a 0x25ec0a140f38026 0xd5c09fc113023b)) (q (w 0xf443080f306da 0x279c40781c901ca 0x13c400987f31492 0x20f443040138196) (w 0x23aa01ec0db01d2 0x81c65482a5129a 0x4c35185bd0712 0x154434f8c6e81e7)))))) (q (q (q (q (q (w 0x13dc47588e111be 0x1c4c3c589750f8a 0x18ba0a0c861109a 0x23820b8c5f50546) (w 0x5c634f81710bba 0x5ce1eb82cf05b9 0x3040b8860f11c1 0x136c34f821102e6)) (q (w 0x69c4b888ea82e3 0x9c0b8864502e7 0x1444608701008a 0x5040a3804b0fae) (w 0x21343f9803d01e6 0x1f120b8c0cb0026 0x15e40b942cf8e92 0x28042db4173804e))) (q (q (w 0x28403782c706c6 0x2ad41e683d7017e 0x5cc3628b5106fa 0x237c58782cf0c62) (w 0x84438084db02e2 0x12c02887d71182 0x9c0a08147008a 0xf4009884d09e2)) (q (w 0x32c07988610fe6 0x208c58a88ea80df 0x1fcc5a9880f0396 0x2c3c167406f80de) (w 0x25c40d3864511be 0x4c426802711d6 0x3cc43087f3007a 0xf603786310196)))) (q (q (q (w 0x1be2cd852b0765 0x1e4437e87c510d5 0xd7a05fc80509f6 0x32c278833d180a) (w 0x2fa079c03d0026 0x215c48080bf9152 0x32c2cd80f31002 0x154401e88990026)) (q (w 0x2d8405f40f38afa 0x1d743fd81a3001a 0x15442bc857d01e6 0xf444c84f1004e) (w 0x232a05fc0130196 0x2264079c86b0612 0x32b40658bb9007a 0x22644808013017e))) (q (q (w 0x1e2c27c4141807a 0x22640a0885682e3 0x24020a0c013007a 0x215c079803d1132) (w 0x32b4065803d1132 0x1ee2079c013017e 0x12541b387fb01d2 0x3cc06d819d1086)) (q (w 0x5041c78b530412 0x32c01380bf195a 0x130205fc03d0026 0x43410b81970266) (w 0x9c006800717a2 0x4c103803d09e2 0x191c32282090196 0xe3c36186af16a6))))) (q (q (q (q (w 0x6c04440f38d3e 0x4cc2608199032e 0x175c26584a10a46 0x1a4c35780f30b36) (w 0x82436186450c8e 0xf4013838f16a6 0xcac4b740898d3e 0x1a4c29189070c16)) (q (w 0x182a079cc650d86 0x241c0a0c5dd18e2 0x1284079837d071a 0x1a7c44c85d7094a) (w 0x3ce01e859b017e 0xc1c27b81810169 0x1c5c4ba878b0e1a 0x12c425f81470e26))) (q (q (w 0x232c48b8a930fc2 0x317c40088571032 0x3cc0e48211120e 0x2245dc803d1132) (w 0x4c05f869f040e 0x313c38940b58196 0x12c432281470d8a 0x3ce400885706ea)) (q (w 0x200440c81df0fc1 0x22a079cbb901e6 0x175c1be838d0a2a 0x135436289a10bb6) (w 0x9c48383750c8a 0x3cc108803d1132 0xf444c8027016a 0x4c05f82070112)))) (q (q (q (w 0x224038877d0196 0x81c01e889909e2 0x1c60658013017e 0x226396878b09ed) (w 0x77c4178c730fc1 0x14438d81470396 0x206446583750f22 0x72c417408b89ee)) (q (w 0x44c0998a031032 0x1440e589d8816b 0x2064465882f0f22 0x22c1d780f389ee) (w 0x22640138857016a 0x2ee42bc8551007a 0x2fc10380710afa 0x3ca045c0cb0026))) (q (q (w 0x2004045885703fa 0x1c42a8857d1772 0x226400980bf040e 0x72038c0cb007a) (w 0x44c501401d8af2 0x1c1c49785510117 0x7405ac3750a56 0x4c01382071772)) (q (w 0x32c038803d1132 0x201200ec2090392 0x240205fc0db107a 0x51c389886b18d2) (w 0x32b442b87e10096 0x7405f80b50af2 0x9c0e482110412 0xf403888990026))))))) (q (q (q (q (q (q (w 0x14ac27940138196 0x2d65258375003b 0x14ac44c80270026 0x2db2009c03d00e2) (w 0x11145d283ef0052 0x14ac005800d000e 0x2264009880080e3 0x49c4754013807a)) (q (w 0xd142068ab5154e 0x4c29b820f188a 0x2964006810e807b 0x83c093801d170a) (w 0x23aa05fc537068a 0x15f405f80cb988a 0x15d401385371496 0xd14107803d1472))) (q (q (w 0x4c10789e70026 0xfcc4da81a6807b 0x76c006800707e2 0x14dc4568a4b007a) (w 0x4c1a2820f004e 0x2a9c09385b6807b 0x13843b48ab51846 0x9c2ea81db0bb6)) (q (w 0x40401e820f188a 0x9e00983450e02 0x9c05fc52d11d5 0x9e009820f188a) (w 0x32e009820f0195 0x83c4f380d51349 0x29642a940d58026 0x32c2968127170a)))) (q (q (q (w 0x15f44f3870101aa 0xd1401e80270aea 0x57a009c013041e 0x29ca013c10f00da) (w 0x1a5c305403d8e46 0x26c4483406d8a36 0x1284252803d00da 0x9c003859b0bb2)) (q (w 0x4c2aa81250236 0x15f42bc852d041e 0x2c21c40278ad2 0x15e41ba403d8942) (w 0x4c44340cb8ad2 0x1a34585866881ab 0x248c1da83cd094a 0x35456489b10a36))) (q (q (w 0x14b410785d9007a 0x9e01385690af2 0x9c2cd859d0195 0x15e40098b9c804f) (w 0x224133403d8ad2 0x220c3f7804f05a6 0x236c43988450f9e 0x1764252806d047e)) (q (w 0x29442cd842f0f52 0x15442be8027007a 0x9e296820f0026 0x35201ec01310e9) (w 0x83c29685d50b3a 0x146a013c0270197 0x34079c3f107e6 0x132c2e38b050016))))) (q (q (q (q (w 0x4062b485790a5a 0x4c2ec859b1739 0x15a42bc852d041e 0x13c40808026821f) (w 0x32e065810f0196 0x31d42cd8753004d 0x32c296820f0aea 0x341f7862a804f)) (q (w 0x135458288d50016 0x255c3d684e08203 0x76c2cb8101007a 0x32c0138b230baa) (w 0x1d4a013c52d041e 0x15a417b8b9d0b36 0xf8c3b4896f0572 0xd2c1c484710eea))) (q (q (w 0x9c3518b73134a 0x9e296820f0026 0x9e0138ae301a9 0x2e72065c5970309) (w 0x32c0138a4b003a 0x9e009820f0a5a 0x40656b89670d7d 0x197c087c42f0c05)) (q (w 0x4d409683ee82e7 0x6661c683a88303 0x76e4ef80431681 0x58a0efc5730a11) (w 0x16541f3820785fe 0xae617f82dc842f 0x9dc573806118f5 0x9de5e783470496)))) (q (q (q (w 0x1762169c6391351 0x170c28f42dd8a5a 0x14a427181271426 0xc1e32285f885ef) (w 0x1964196c4390a45 0xd7e36986d70d26 0xb721b1c4a10871 0x3a418442dd8b3a)) (q (w 0xdf62ce8a6c86cf 0x4dc1b181fd149d 0x299a0fec51d0a36 0x159c2ea4363867a) (w 0x7ac52f43b38b2e 0x12ac1d886d6879b 0x7f62ce843903fa 0x264a1eac1331529))) (q (q (w 0x23ea1ebc52d0242 0x1422206c2f90d46 0x16745a344158d52 0x1e0c232846f08d6) (w 0x2b945c681368883 0x2c4c3c0852d08d3 0x146c29186e50db6 0x1b9c14a87830882)) (q (w 0x119423583f108de 0x11ac0d3844187e6 0x311a238c46f08ca 0x92c312449f93fe) (w 0x28a256c60b0c06 0x1d7a051c5a303f6 0x165c3af44b18b36 0x1acc5df86028997)))))) (q (q (q (q (q (w 0x194c30a86910d62 0x153400644d58e66 0x136e2ee842f0d3a 0x28521cdc39b0bf1) (w 0x299a279c97d09ce 0xbe419e899f007e 0x3b407d879289ef 0x14ce0918b7089f3)) (q (w 0x14de08c81230f25 0x9a229fc3730ac5 0x10bc55e426986ee 0xa641528ada8aa7) (w 0x17bc11d4555850a 0x7841b84563804a 0x160c371891886e3 0x142a1b8c3711032))) (q (q (w 0x30bc33f450b804a 0x168e15282990aaa 0x1e0a2dbc63b0be5 0xa32095c12b0262) (w 0xdd2098cb7d05fe 0x138c4a5856700de 0xff448345c38a4e 0x320c0ef83748b8f)) (q (w 0x1a94271859b0b2e 0x1f7c6468ca283bf 0x149c36e8aed1232 0x170c47b86d50812) (w 0x102646d86a50daa 0x72c1f183a9105d 0x2f4444343a98392 0xa0c16583e10b87)))) (q (q (q (w 0x15d447b43a98752 0x2b0464a88b312b2 0x1441d485cf9142 0xc5418c88571032) (w 0x236c114822f0206 0x102446580db0436 0x41c58c88868207 0xc6628081df0aee)) (q (w 0x160c1ba8cab0ead 0x2bb448c87c10afe 0x140418c88f70dba 0x256448c43a989c6) (w 0x2cba2f6c6dd15da 0x32ac3aa80090992 0x17c410486f7020e 0x77c28485d50ba6))) (q (q (w 0xea42f688f70a4a 0x8435284e30b9e 0x14842508b2e8753 0x6340838cab0012) (w 0x14940ef85d50ba6 0x2e4c30d881a83bf 0x1b7457689190c72 0x77e0ef88f7192a)) (q (w 0x2bb448c861b1965 0xc6447b8c950dba 0xa8411a81df0a02 0x200408180210752) (w 0x171a081c40911b6 0x2bac3c184e30a52 0x236c010810301de 0x150c2548c828207))))) (q (q (q (q (w 0x77e27184790a3e 0x940c0c181110d 0x1a9408184e30a1e 0x77c483431991b6) (w 0x143c28680250632 0x40c46d86a509c6 0x309440d8b928207 0x1a9464a8aed0bda)) (q (w 0x17c427f86dd1232 0x236c081852511ee 0x23dc31c8ae883bf 0xc6646d81030a4a) (w 0x77c18c8b99120d 0x23dc57688db0d4a 0x77e46d81030a4a 0x77c483860d15d9))) (q (q (w 0x236c081852511ee 0x77e0968afe8207 0x282a18ccc1508b1 0x232a1bbc05106ee) (w 0x75c435837708aa 0x200441780170022 0x4b409981df018e 0xc6411f8253024e)) (q (w 0x44c42b89010c0e 0x16042b785a28633 0xea65f9881915da 0x8dc01280211612) (w 0x2404008886b0476 0x84287440990ae 0x20042948aeb004a 0x44c271868b0812)))) (q (q (q (w 0x11563508ae88813 0x9401084598a1e 0x15be27184ff95d6 0x8ec11b83a90a15) (w 0x15bc400801110d6 0x240420483190a2e 0x116218cc11310ae 0x102601083a989c6)) (q (w 0x2e440c81bb105d 0x6ee0e481e303ae 0xdbc40c85831231 0xdc41828bf31062) (w 0x514158871312ea 0x1f840dd837704d2 0x51602881131222 0x1b7440c8c6d1231))) (q (q (w 0x9a416888a117e6 0x14420ddc05103da 0x19bc0dd814508aa 0x102429388cb0c4a) (w 0xa3c14c82a50542 0x8dc2b180170042 0x86c008886b0476 0x2b4442b890109c6)) (q (w 0x13fa0a2c3190226 0x138c0a288010a52 0x6ee2178a26828b 0x142c2b98567000d) (w 0x7b40ef888683db 0x51447b85250376 0x221a0a2c90709c6 0x8ec00888010bc6)))))))) (q (q (q (q (q (q (q (w 0x9a646d810310ae 0xa3e0088a7d1001 0x331c48b85fd04ad 0x7e445083510dc2) (w 0xdd42da84850372 0x147448c85430952 0x143c34786a10a3e 0x14a40ab815b0a16)) (q (w 0x84012801709c6 0x8401283a882af 0x38c0f186f28373 0x1b7448c85831032) (w 0x232c0288455008e 0x55c40081b90a4e 0x8dc1428299054a 0x94010828f10d6))) (q (q (w 0x215c48085b904d2 0x55e46d8103028a 0x138c0f6859b0a39 0x166c21841b98a4a) (w 0x159c07a83750f06 0x1aa420a850f0ae6 0x149427181b90476 0x3d42e387828373)) (q (w 0x9411d852509c6 0x5140ab88f70372 0xc5a0f6c8db0206 0xb0c2b38237925e) (w 0x1aa40f6850d0eb6 0x14940dc80250476 0x138c0a2815711ee 0x14720a2c10311b6)))) (q (q (q (w 0x2f0a0abc4e30b2e 0x3640bc819d0412 0xa8415185c70f06 0x147411e859f050e) (w 0x9434786a90a0a 0x55c271874f1232 0x1d6c11b82c281b3 0x94271815701b2)) (q (w 0x138c4a3890681b3 0x55c22a82c282af 0x9427180d911ee 0x325206cc0250302) (w 0x55e483824b15f2 0x22fc19d83430791 0x10d43c183010373 0x8f42918285050e))) (q (q (w 0x55c1258bd30b6a 0x119c0c08887120e 0x149420c88f708c6 0x9427180d90a4e) (w 0x221c12581b881b3 0x33411e8285050e 0x147c21a8783088e 0x364281802509c6)) (q (w 0x236c0818145120e 0x2bb430a876e82af 0x2c0420c88f70906 0x1e0c64a89070356) (w 0x12742cf843511ee 0x241c0d584790a3e 0x140c01284e302ae 0x236c081814501b2))))) (q (q (q (q (w 0x23da06cc0250302 0x40e3aa862b15da 0x93428f803304f1 0x2fda0abc615086a) (w 0x1d5c1ba41818ae6 0x1424010857f03be 0x138c3508c8d0a1e 0x7b645988a08373)) (q (w 0x77c5ea41b98372 0xbc41a18157163e 0x241c30a824b0372 0x3642718103110e) (w 0x321a06cc8db028a 0x2bb45eb88bf086a 0x3222081c887120e 0x32541a181030446))) (q (q (w 0x2bb2081c887120e 0xccc34c880b0c2a 0x88c64a834317a2 0x92c081851703be) (w 0x149447b8887120e 0x36646d814501b2 0x40e06480d10325 0x5f20a2c0e30615)) (q (w 0x36447541578a8e 0x6e61a285be81b3 0x2db211bc5971111 0x167c597423d8852) (w 0x95e3218bf8849b 0xa60148425000d 0x2f8a134c2c70159 0xa428f420d841a)))) (q (q (q (w 0x138c3b28b2b0b52 0x135c60f428f8266 0xa8e10284008543 0x87e10f80e70505) (w 0xa0e25f81d30525 0xf82149c2ef1375 0xf92152c6d11842 0x8c20d42b186f6)) (q (w 0x81e10383e08587 0x31fa182c6dd10c5 0x2ad43ba430b874e 0x1b94431431785be) (w 0xd4609985228633 0x146a134c4b304d1 0x1b621b7c4e30a52 0x26c36441c38386))) (q (q (w 0xea625284a106e3 0x300a1e4cab51831 0x167423b44018e8a 0x10560938b768813) (w 0x2c5a20cc463121d 0x16b44d8441b85ea 0x115630685528863 0x1166291814b0a35)) (q (w 0xcda0f9c1f307a9 0x153a1eac301025a 0x11d223bc5091102 0x104c02344a58d62) (w 0xb144d840478d4a 0x104e35586d3132e 0x892259c2c50cd5 0x31da112c5dd0c22)))))) (q (q (q (q (q (w 0x9c425fc35b0536 0x45408b86f089ff 0x10b62168b7a8a07 0xc9c4c784b30c09) (w 0x141617c854b063e 0xbe418f832b0df5 0x28fc162833a8a17 0x2acc282451d84a2)) (q (w 0x12ac1ad800d086e 0xbe42ee86070676 0x1a4c14380090d4e 0x34c06784eb09ce) (w 0xc9c18f450589da 0x321adc2f906b6 0x105c2a7c64f084e 0xc442fb85f5091a))) (q (q (w 0x17742a5891d0702 0x1a4c14380050d4e 0x13b406984eb09ce 0xd6c28286048623) (w 0x1a9c2ee80cf0622 0x3455984368623 0xcec2558a3d025a 0x1ad400486070c0a)) (q (w 0xc4434e89d706ca 0xa2c35385dd05f2 0x12342a7435b850e 0xc5453c85f70bea) (w 0x142c07a80c9123a 0xd8435a836506b6 0xc4434e8a150d5e 0x1a9c17c85dd050e)))) (q (q (q (w 0x11b439786b68623 0x34358875486b7 0x33c53c869d06b6 0xaa431e832301ea) (w 0x29dc2fb85f5091a 0x1774128828d045e 0xd6e18886a705f2 0x1b2c2fa863d0965)) (q (w 0xcdc34e828d062a 0x324067851d0676 0x12ac18886a705f2 0x17741ad86050c0e) (w 0x17d41548322862b 0x32259c6a7045e 0x1a743aa89bf0d5a 0x147409680d3086e))) (q (q (w 0x12cc1468c3f135e 0x181c30284ab062a 0x1774004831106b6 0x2a92069c6a705f2) (w 0x11b4191828d09de 0x17d421b8a790c7a 0x1a9c00182331826 0x1b0c5f485f28623)) (q (w 0x19ac4dc86391876 0x181402084330a3a 0xbe421682530c0e 0x1e4c2ee8a770d4e) (w 0x1ba43db431581a6 0x198c21b860686b7 0xc8c4dc8251147e 0xc1198c1314f2))))) (q (q (q (q (w 0x1a9c17c85dd062a 0x193c1c0828c862b 0x29e420884b30646 0x304c18885f70bea) (w 0x28fc12983f10466 0xbe42ee86050c06 0x2f62188c0d30d4e 0x19844c780d71372)) (q (w 0x29dc18a88fb0d56 0xc4435382f90bba 0x31c216841681af 0x193c4db85f50466) (w 0x275c34e84ef08ce 0x34c35382f90bba 0x35e188865301ae 0x8c53c842d07dd))) (q (q (w 0x177411784b30bee 0xc5606986a705f2 0x35e18a80d711d5 0x1041f88c13086d) (w 0x944331851d0c0e 0x34c17c85dd01ae 0x1a9c2f540d78622 0x320c2db800a8623)) (q (w 0xcec1b2869d09ca 0xbe430084370082 0x374188828d0d4e 0xc4632a80d70bba) (w 0x105e2fb89ab07dd 0x105c32984f101b1 0x34c188860704a6 0xc4606b85dd0d4e)))) (q (q (q (w 0x94c1f88233082d 0x1a9c2ee86050c06 0x1e12273c0d701a6 0x105c119847188e2) (w 0x13f42fb44ed8d4e 0x263c34e822f0966 0x147419d8a3d0d96 0x13b412986070082)) (q (w 0x34c35382f90bba 0x1c2a259c4e701ae 0x12cc188865301b2 0x35e06b84f109ce) (w 0x11942378c2f0c05 0x105c276823307e2 0xc4635385dd01a6 0x193a20bc43516f5))) (q (q (w 0x17d400383810caa 0x8c06384110646 0x31e35385dd07de 0x11042328c2f0f09) (w 0x26b406385f70466 0x180c1288315051a 0x34c35382f90c0e 0x177406b84170622)) (q (w 0x26bc35e864e818f 0x13a4146869d04a2 0x10441918007135a 0x8cc2fb85f514f2) (w 0x1a9c17c831507e2 0x177420b831101a6 0x35c063842f0852 0x19144c786b6818f))))))) (q (q (q (q (q (q (w 0x34e23383650c92 0x2b0c06bc8fb1581 0xf54275833d113a 0x1a9c17c85dd07e2) (w 0x31c30684350bfe 0x31c3068ac28623 0xc541b1889c862b 0x31c2ff860d05f2)) (q (w 0xc56063860d0eaa 0xc1a1b1c4e91391 0xd8c183c0070822 0x17741888233062a) (w 0xc4621786a705f2 0xc1e3538233060d 0xf54275833d01ad 0x17741b183070882))) (q (q (w 0x17fc30686a705f2 0xc442178435018e 0xc1e36d88c881af 0xbe4199833d1675) (w 0xc4406b80c70bfe 0xc4406b8b3a862b 0x192404182ac86cb 0xf545fa89ef045e)) (q (w 0xcf41d68bd10dea 0xc541b286a705f2 0x17e2041c0c70bfe 0x2a6423080230f66) (w 0x17741ea8bf50466 0x17fc30686a705f2 0x2cec1884315818e 0x35c0418315067a)))) (q (q (q (w 0x10fc4f685d68107 0xebc09c40d7896e 0xcf41998a3b066e 0x2fec5fa431185f2) (w 0xc5617c8b390682 0x27e45e8898f1581 0x8c1cd436585f2 0xfc411980ff08c2)) (q (w 0x1a741b280c90622 0xcdc21b846d09a2 0xbe42ee83331476 0x17fc18a860f0d4e) (w 0x8e04180c70c1a 0xcf404186e71121 0x183404188e70046 0x4a41f84023818e))) (q (q (w 0x8bc1dc833b0082 0x27ba041c2f90466 0xc444af8333075a 0x239a188c2f9067a) (w 0x224437380c70c1a 0x17fc18a86a70622 0x1a188c023018e 0x11c65c85450922)) (q (w 0x20c0bc40478d4e 0x34c28885f90b02 0xcec26d854d081e 0xfc4096897d09e6) (w 0x138c223869d008e 0x8c1888435085e 0x1a9c17c85dd0bfe 0x18b40a04023818e))))) (q (q (q (q (w 0x27e41bc89ef008f 0x1a9c17c833d1652 0x8bc57040838046 0x34e3538bd113de) (w 0x2a3a0a0c1d51005 0x2b0c44e41798246 0x18b406943119676 0x182c17c833d18ae)) (q (w 0xc5601185dd04a6 0x30b45328661132d 0x1b9444987a91162 0x104a1b2c6ab0dce) (w 0x319c3d4859d174e 0x333c5608365113a 0x11c40648c888703 0x16f418a8233045e))) (q (q (w 0x1a9c1c0833d107a 0x34a117c0c70c1a 0x34e19e891d153e 0xde44f78385008d) (w 0x34c064847108c2 0xbe419e8083062a 0x8c063860d0d4e 0x183411783108047)) (q (w 0x2702011c023018e 0x11e17c89f91116 0x20e07880ff08e1 0x31e3528c830be5) (w 0x34e12984330e7d 0xce413c82ff12e5 0x9dc1a3806b117e 0x2a0a117c24b0c2e)))) (q (q (q (w 0x192c0b0427781c6 0x2e6454582d282c3 0x135442343158c72 0x1a943884381913a) (w 0xee609385368737 0x612207c6a912bd 0xeb40c544338b32 0x10de1438b308317)) (q (w 0x252a21fc5731931 0x83c16e44418a62 0x246358809085bb 0x8f2223c4e90995) (w 0x16b41d4423d8a56 0x48e09181b88753 0x316a0dcc5ad06e1 0x1a9c24c43718d22))) (q (q (w 0xa0e02682828933 0x10ea024c049043d 0x38c08e41fd83fa 0x10ee0748170843f) (w 0x1ffa259c4d90b21 0x3a443444cb94e2 0x5bc3de44d18ffe 0x33220b7c6b506f6)) (q (w 0xdee3408605056e 0x2a3226dc6b1194d 0xa5c2c844e7931e 0x275c15b860489db) (w 0x132425a44ef8d22 0x13f6003847089e7 0x1154581840500e1 0x1e6a202c66f047a)))))) (q (q (q (q (q (w 0x14161f883f3136a 0x142e26984c90345 0xcb228ec643092d 0x672196c009025a) (w 0xcca29bc57d072a 0x24ca2a2c33d17a2 0x3ec5c3454b86e6 0x154e2ce875e8a9f)) (q (w 0x8cc1148c5d06f5 0x2e6431385dd0c06 0x932114c6a70c1a 0x7ec52c815d006e) (w 0x48609083d70a5a 0x225c0fdc01310f9 0xdee24f8c4c849b 0x127e2ea84850bb1))) (q (q (w 0x330a2b1c4291209 0x122c22f44498892 0xcfc455444f889e 0x49c442456f85f2) (w 0x29122d4c8e90b47 0x8ac13d45b780ca 0x9ee55b89dc8457 0x5ae358816b0385)) (q (w 0x70e35885ab0da5 0xbe407d80ed17e9 0xf7e34483de8b7f 0x15a190c68d0641) (w 0xcda02bc1250a5e 0x16fc02345c785f2 0x2a1c346888516fe 0x14b445985a91546)))) (q (q (q (w 0x4ec44f826111ea 0x23a42d18b7911d2 0x10f409d85388b47 0x178438745a989e2) (w 0x237410481ad070e 0x36c2f0825d0022 0x39440780e910c2 0x2f8c66541ad9122)) (q (w 0x7843eb880f0afa 0x16a40a383cd0392 0x218400888dd00a2 0x23a438d85e106ce) (w 0x25440743cd8dbe 0x23a41e680db01ca 0x4446e825d0dbe 0xf362f0836710c2))) (q (q (w 0x203c008809511b9 0x36c07480e510c2 0x21da04ac5e104ba 0x173e46e85a98026) (w 0x23a41b388610022 0x1e4462345e38bc2 0x178c44885eb879a 0x21da04ac8e9012a)) (q (w 0x18cc2f245e39076 0x51c0e485e311ce 0x1e443c6871b0f4e 0xfec2f58891188e) (w 0xd9c430809500a2 0x1bc42ab89da8bd7 0x2bdc4f1849b005a 0x6b41e687770f22))))) (q (q (q (q (w 0x238c45380df01ce 0x902016c09507f6 0xb441cf40df8df2 0x179431984c303d6) (w 0xbc1fc87350f0e 0x278c27a849b01be 0x1ddc3c887ab15ee 0x6b401683cd0022)) (q (w 0xd9c43080950bd6 0x178447188a700a2 0x92c60e402d87f6 0xaac24a8628805f) (w 0x21a40098318812b 0x37c373885a81bf 0x165206fc6db10b2 0xbb417040e78c5a))) (q (q (w 0x90634486ce835b 0x114a155c68d0891 0x11b42c342e180ca 0x2eac138431988c6) (w 0xf36306883e873f 0xfe614689d71385 0x21a436b859d0609 0x219a182c65306b2)) (q (w 0x2184435830501be 0x37c1d88b7481bf 0x2cb4434430590d6 0x167437386df10ce) (w 0x216c182886310c2 0x219443580df0762 0x8ae032822a81bf 0x58c133823f0615)))) (q (q (q (w 0x37c42c43058596 0xbc430a859081bf 0x112623684a48617 0x1a8c18b8a2302c5) (w 0x2102229c2f10712 0xd2c2e2449592b2 0x23742d488e88937 0x239c66786e50db6)) (q (w 0x130e2d08bda894b 0x18fc36284bf0d05 0x69c269857909eb 0xd6426d86530f52) (w 0x37a2abc4a511c2 0x12f4305449b8936 0x275c43b82510676 0x248c36886910d2a))) (q (q (w 0xa5c08886830c86 0x238426985d70ca6 0x23a436f8891094a 0x136c47044bd8aae) (w 0x129425e84c3034e 0x130e1d88876897b 0x69c2d086590dae 0x17862bd856b0b53)) (q (w 0x17862f0853f101d 0x23342b985670b51 0x1b7c44884bd0bc2 0x12f6252855711d2) (w 0x129425e85e301bd 0x155c47486df1122 0x25c5428c8e897b 0x194c14b89df03b6))))))))) (q (q (q (q (q (q (q (q (w 0x155e4f780de83b7 0x16a6261835911c1 0x1ba436e889111d2 0x129625284bd11ba) (w 0x12f63508a970e81 0x23aa252c4a511d5 0x1b942e745a98b52 0x13b22d4c5a911ce)) (q (w 0x23aa276c4d90c26 0x142446644c38986 0x69c426848d005a 0x1a24349830b0d06) (w 0x17242e585a11182 0x13b436888df0b9a 0x194c14b81db012e 0x1fcc26188e109b6))) (q (q (w 0x23ac46e899111ce 0x16a447486dd0db6 0x13d20edc4a50796 0x1ccc0d385cd0b92) (w 0xd6426d86530f52 0x23a446e88e10d56 0x333c36f86e911d6 0x130e25281db1122)) (q (w 0x2a27ac38901bd 0xeca258c4470962 0x1ac436943b38a4a 0x17263298b5c8a13) (w 0xd9659d83651581 0xfa21fec12507f9 0x11222e5c38908a6 0x1d1c13b45cd8b4e)))) (q (q (q (w 0x2f7433f42778a96 0x1244222454b8d0e 0x26640d088d68b9f 0x11122f0c0db01d2) (w 0x15dc2ea45e38b4e 0x15cc4a945778412 0x17b648488f28bd7 0x17be4848ae515d9)) (q (w 0x17c6354871f1431 0x274c355849115a9 0x1a8c1c48937129a 0x173a2fac90915da) (w 0x30044a684010a86 0xdaa2e7c9370d56 0xdae146892313ae 0x253449d8ac50635))) (q (q (w 0x2ddc57645f78712 0x37c17c81270bf3 0x8c48145fd91ce 0x27bc1ed80688bff) (w 0x239a034c33d070e 0x108c2a2460f87aa 0xbe419e860f00b2 0x247c149821480b3)) (q (w 0x267c48b4293844e 0xa4c23888e7025a 0x67c03480590492 0x16f44844059867a) (w 0xcf4307826b00d3 0x37c11380688527 0x245a034c88311e6 0x11c2211c0df09ee))))) (q (q (q (q (w 0xa4c441842300d2 0x23cc06f85fd00b2 0x214a02cc8c71106 0x1ff42ff80590022) (w 0x23cc44180df0bfa 0x1a634f85ce80b3 0x25d4149c7c511fa 0x1f74603871315da)) (q (w 0x816429838f040a 0x1d2c4298afb0525 0x169c222876511ae 0x20545768971171a) (w 0x242447385e1040a 0x1ff402c8883118e 0x16ec28f420591e6 0xec450388b9164e))) (q (q (w 0x239c093852f15da 0x220c46382051212 0x2b2c576420591e6 0x23cc3ab86691212) (w 0x49c117818b0a5e 0x62c34d85f88317 0x62e47388f3024e 0x8be1c582e307c1)) (q (w 0x309c152861713d5 0x1aac1c78343045e 0x8be4848aed0762 0x7241ab8113043d) (w 0x2c4576421f86da 0x8541778909043e 0x1ff40cf822f102a 0x220c02c82050316)))) (q (q (q (w 0x1cf202cc8f3118e 0x8742c282cf0c62 0x169c47e8853088a 0x25c45c680690686) (w 0x2bb41c788e70ab2 0x231c47385e11106 0x86413e86368163 0xb3c13187b10e52)) (q (w 0x87404485030002 0x1a416588fd0092 0x1ae445a8ab507ca 0x11cc1d889e710a6) (w 0x239c5c685a7088a 0x45c08a888312e2 0x433089028003 0x280c44183b1140e))) (q (q (w 0x2c440a855d122e 0x231c47385e103ae 0x25c42f18b8c8003 0x446b876515da) (w 0x220c46385ed11ce 0x2902000c05911e6 0x11c418087b509d6 0x14bc02b893514b2)) (q (w 0x1ff41a288e7024e 0x16444188c70002 0x37c19e85f48003 0x23cc44180590002) (w 0x1262f788e68003 0x20aa02bc527051d 0x647980010092 0x1142024c33d01bd)))))) (q (q (q (q (q (w 0x1d5202cc043006a 0x4c4818429197a 0x4d4096847080d3 0x220c03488e68163) (w 0x18a2000c8c70002 0x1bfc11582e10b6e 0x4c1a182f10c3a 0x167455f406989b2)) (q (w 0xce413d8130822b 0x165208bcbd10186 0x62e55b839d06ba 0x241a102c2071811) (w 0x136428c845d0c26 0x310c08b81150a56 0x124431441178026 0x39c17c818a840f))) (q (q (w 0xf6c37f86830c26 0x117210cc4d90026 0x163210fc6130852 0x8ae2cd88371982) (w 0x19b4328846308da 0x8141d88906845f 0x14ac03484d9043e 0xaa4117868284c7)) (q (w 0x4c5e883ad079e 0xf6c10b427b89b2 0xa14117421785be 0x136400986830432) (w 0x45c393421987ce 0x45e00982a9040e 0x310c13d82170431 0x1b5c34a80e6840f)))) (q (q (q (w 0x39e1d8859d145e 0x8cc3e980151261 0x81c15481170316 0x39c6218013040a) (w 0x14ac03484d9043e 0x45c13d8262822f 0x87c0348c4301ce 0x1a034c4d90a56)) (q (w 0x294c52885db0af6 0x109411540e78412 0x241a08bc46308da 0x62e26c852b043e) (w 0x1c4c4ba81451025 0x37c402880c828b 0x1fe406f81450286 0x19cc089821b120a))) (q (q (w 0x95c21f84931546 0x1a4c17581c907b2 0x45438485d3000e 0x16740488a2f0dae) (w 0x39c08b818b0762 0x87c034833d068a 0x1a626c80130a56 0x130a073c2eb04ad)) (q (w 0x37a034c00100d2 0x16743c141179076 0x51629580f381e6 0x4b451582370051) (w 0x24bc005418b8a56 0x81e2958135088e 0x130c103818b0289 0xf74341414580d2))))) (q (q (q (q (w 0x19b4245848d0bb6 0xcec19a824f00b2 0x4d4210846309b2 0x16629580e10d36) (w 0xeb40b186431961 0x164070c3a717a2 0x118c26c81350842 0x38623180e080b3)) (q (w 0x11942758aa3120d 0x166295861300b2 0x1640738115120d 0xfbc01a833a8317) (w 0x8f415a8a2b0d36 0x2f440c58429128e 0x14ac26c805901ce 0x62e096846480b3))) (q (q (w 0x17aa02cc059026a 0x69406f42078a62 0x51402c84c2842f 0x232a02cc00100d2) (w 0x25c46240698762 0x230446583b10b3a 0x232202cc0590002 0x324410241458dba)) (q (w 0x86618980de840b 0x1a446583591189 0x2e8c1c4849480d3 0x326c03b421f867a) (w 0x1a4c2a683690a22 0x258203bc19b0d12 0x1a40a2419b8686 0x1a602c88c30002)))) (q (q (q (w 0x153a0a2c5a30ffd 0xa5c377422b845a 0x1eda117c3e1192e 0x2ec2d9805f025a) (w 0x1a0c30c80950c52 0x237211bc4dd0d0a 0xafc11b8215024e 0xe144f783db0cb6)) (q (w 0x299c0db822f070e 0x17140d2899f09ee 0xbe419e88f70762 0x98e36e85a2846f) (w 0x2ec2d9805f0315 0x1a0c30c80950c52 0x98c10a84dd0d0a 0x17140d2899f036e))) (q (q (w 0x58c1c28387067a 0xb0415f824f06f2 0x25611b8ae913de 0xcf404a8a6715d1) (w 0x8da04ac23705f2 0x402c806915d2 0x13dc1178a668317 0x404a818b0762)) (q (w 0xbe419e806900b2 0x184c070409581be 0x3861d884cf04ae 0x184c029846b0cd9) (w 0x137434188af08a2 0x103c280821517ea 0x19040708b1d1256 0x63c20e82390762))))))) (q (q (q (q (q (q (w 0x30641f082810522 0x172c229821f08c2 0x2e8c1c485bd107a 0xcf417c80950d46) (w 0x1a402c800101be 0x149c512833680a7 0xc28782590a6a 0x8611d8021004a)) (q (w 0x854287814b066d 0x102c03d801b04b2 0xf540ed401b8006 0x76a04ac25908d6) (w 0x2cac0ed418b826a 0x19b425780950316 0x6c04384dd0d06 0xebc3098021055a))) (q (q (w 0x58c5e880e1075a 0x6e34a8693074e 0x16d40d38a130429 0x6c34384c709ba) (w 0xeb41e483af0ab6 0x1ab41d3816301c2 0x190436285830d82 0x149c28f401b97a2)) (q (w 0xf4c19484a50052 0xe9c0b180e10036 0x190436086ad0d26 0x131c652401b97a2) (w 0xa429140218b6a 0x21e1e98329094a 0x8ec0038c11120d 0x21c2ad8191055a)))) (q (q (q (w 0x1ab400d8b1d0042 0xf241d786c10d26 0xe9c0b180e1075a 0x6e5e886410d8a) (w 0xcc461785430a45 0x163c309802b0852 0x1a2c346890711d6 0x14c18180590036)) (q (w 0x1a41d3816301c2 0x45e886410d8a 0x181c4aa82148037 0xbc125806b0896) (w 0x279c63c854b09ba 0x190400d83430c3a 0x1a402c8bd102c6 0xeb41d783a70002))) (q (q (w 0x2f7a00dc3ad156a 0x16a2010c1f502d2 0xf8417587bf024e 0x19dc301402f868a) (w 0x62421486c518ca 0x315c0d782150272 0x1efc17f87bd01a2 0xf8417a82eb02c6)) (q (w 0x16a2043c6130ab6 0xae30986770056 0x2c3c46680e9059d 0x2563f9884d11be) (w 0x148c2a481b30b69 0x25421486070656 0x18c4213802b07ca 0x1b14632868d0d42))))) (q (q (q (q (w 0x184c60c819b1862 0x1f6a015c02f010e 0xb2c18289c50096 0x12e074808910ae) (w 0x12c3f385e70fed 0x179c468404b8596 0x8fc195804b1096 0xf9416586770c12)) (q (w 0x30642c4841b0312 0xbc04386130336 0x18c421485470aa2 0x3440bb404b8c7e) (w 0x6ac2c18057012b 0x2244e240578a8e 0x236c5dc88571202 0x840d983e50596))) (q (q (w 0x8fc19585230b6a 0x1a2c34684270c0e 0x10a402b804b0d82 0x184c0cd8c190606) (w 0x151c2a8802f010e 0x863de802b0b52 0x151c0e381330985 0xae2c48bf1042a)) (q (w 0x15c415680070475 0x10b4055802b0322 0x1a1c34586a109ba 0x190407386c50d82) (w 0x58c5ef828d1822 0x3064181802f0042 0xdc2010c6130336 0x184c0108c3b01ce)))) (q (q (q (w 0x6c0298059120e 0x2a2010c00100d2 0xcec0da803909ba 0x304434c82c90d0a) (w 0x184c06e865704a2 0xb7c1458bdf120e 0x4034801b0042 0x182421485a88037)) (q (w 0x241c309865704a2 0x400d8069156a 0x862d58c548037 0x1422015c411000d) (w 0x10bc0dc402f8b32 0x5c438940398cbe 0xd9c446404b828e 0x2ae2029c895111e))) (q (q (w 0x1a6072805783c2 0x2982043c3c114c1 0xd9c47f40a9875a 0x3860ab81928157) (w 0x1a029c0530fd9 0x2732072c57b0ad6 0x39e10e8a470f4e 0x5a632a842f0c11)) (q (w 0x3d617e80f50645 0x1cda0b8c12508e1 0x5c423c41898cbe 0x62e2f880de82e3) (w 0x46e0b8811b08f1 0x13941cd830f0d8d 0x11720b8c6ad0ada 0x2c27e418f98a6)))))) (q (q (q (q (q (w 0x15ec5f6856b0323 0x64600681908337 0x6420d2c65f0861 0x6420d9c5710b0a) (w 0x6d6637856d0afe 0xaaa0dbc4cd0321 0x6e63448cc3175a 0x174c2ec82030b19)) (q (w 0x2e820e3c46d08c6 0x11dc28641db83c2 0x7d6356856d0d42 0x11d210fc46718d5) (w 0x1a343448af10b3a 0x87e2b6821e846f 0x16b436484ab1361 0x1a0c31e86228473))) (q (q (w 0x93e250842f0512 0x214212bc2690171 0x1b74429885506b2 0x98e42283b10dca) (w 0x2e2a13dc46101bd 0x16c404f427d8b62 0x1a24349850e813f 0x98e13188568503)) (q (w 0x98c42780130dd5 0x25c428428b908a 0x21342ce88450762 0x213c145885310ae) (w 0x2ebc1f1426384c6 0x184c259428b87ce 0xa46269899a851f 0x2142149c263108d)))) (q (q (q (w 0x211c37388530ca6 0x98e42b82631162 0x2132152c6df0525 0x98e152885504c6) (w 0x98c42786e90525 0x196c3c486d084c7 0x3e607c80de8527 0x37a152c689158d)) (q (w 0xea416e42a98696 0xb061c880de856b 0x37a116c22d01bd 0xc7406f42218442) (w 0xb8648d80de8593 0x37a171c31f01bd 0xe1406f42ef86f2 0x3f607e80de85eb))) (q (q (w 0x37a17ec32301bd 0x24b406f43018636 0x41e1818106860b 0x37a086c3030219) (w 0x3c406f40ff81fe 0x3b607680de81e3 0x37a07dc0fb01bd 0x1a8c06f4105820a)) (q (w 0xc4e35480de861f 0x37a18dc34901bd 0x89c06f431d869a 0xc7e19f80de844f) (w 0x37a191c34101bd 0xbec06f42f985f2 0xcf61bf80de85f7 0xd52119c23301bd))))) (q (q (q (q (w 0xc0c11a433f8606 0x8ee181823a846b 0x37a1a0c39501bd 0x27c406f434993d2) (w 0xd364cf80de8697 0x37a1aaca6f01bd 0x288406f43579556 0xda64dc80de86bb)) (q (w 0x37a1bccaa901bd 0x2a0406f437f953e 0xe1e41a80de870b 0x37a192c32501bd) (w 0x59406f40c38186 0xb5616a80de82cb 0x37a1a9c35301bd 0x42c06f43899652))) (q (q (w 0xe4649d80de8217 0x37a008c01101bd 0x14f406f43958902 0xe761d180de8737) (w 0x37a1d1ca5d01bd 0x259406f43a78856 0xeb637a80de8753 0x37a1d7ca6301bd)) (q (w 0x20cc06f43c9942e 0xf4e4f980de879f 0x37a1eccaf501bd 0x2c9406f43db967e) (w 0x102e1818b3487bb 0x37a207c79d01bd 0x2d2c06f441b96b2 0x10865cb80de883b)))) (q (q (q (w 0x37a211caa101bd 0x2dac06f44259316 0x10ae4ce80de884f 0x28ca216cb8101bd) (w 0x247406f44318606 0x11165d980de887f 0x37a223c3031771 0x2f4c06f444b979a)) (q (w 0xef61de80de88a7 0x37a22ec303176d 0x1c0c06f4461966e 0x11d64b180de88e7) (w 0x37a23bcbeb01bd 0x126406f447998b2 0x123647280de8903 0x37a24cca9d01bd))) (q (q (w 0xe4c06f44a1996e 0x7fe0ff80de8727 0x32aa252cbcb01bd 0x2e1c06f44af8606) (w 0x131e29980de8967 0x37a267c4f701bd 0xc0c268440d881a 0x11e02380de8607)) (q (w 0x37a041c08301bd 0x151406f40238046 0x8a611480de89a3 0x37a26ec53701bd) (w 0x168c06f44e58b8e 0xf7e1ef80de89ef 0x37a190c32101bd 0x16fc06f44fd8ade)))))))) (q (q (q (q (q (q (w 0x5160a280de8a07 0x37a27cc4f901bd 0x8ac06f40f581ea 0x8be11780de8457) (w 0x37a24ac49501bd 0x5c406f450d8bee 0x5f4620844881bf 0x11261b6879e82e3)) (q (w 0x1a4434b80af0c11 0x16b40b9865f1312 0x286c63140af885e 0x1c630450f8c0a) (w 0x13140db45118016 0x131623a848c836f 0x32fc21486970f31 0xace29582b28a63))) (q (q (w 0x149e271852715e1 0x2b4a299c59715a5 0x1a2438a45358b3a 0x2cf451481b68a6f) (w 0x14143d7453d8a56 0x1c433781908a87 0x151636d890280e3 0x28a40fa89050a66)) (q (w 0x165c271852b0962 0x14d411b41f59606 0x138c2958441120e 0x20dc0fa8070846f) (w 0x11c20fac23700e3 0x14f406484510066 0x7d411e81ab0852 0x1c42668403040e)))) (q (q (q (w 0x149c48340718a56 0x340d5c52b0376 0x138c03885730ace 0x6000889c83eb) (w 0xdd20d5c4e30355 0x2c00383f10f32 0x159c2b981f50356 0xa2038c4e300e2)) (q (w 0x128a014c5690af2 0xc7418041ab83ee 0x169c36741f581f6 0x1d8c31541f78d62) (w 0x81e03886f71136 0x7452581850321 0x394109401d8a56 0x1a0c2e985d9035a))) (q (q (w 0x10bc14a864309a6 0xa1c348860b0a2e 0x45439986d714ea 0x167432984db09aa) (w 0x4b409a877f0266 0x1a7c029830e830b 0x8de44e83650622 0x8dc2958cc306c9)) (q (w 0x228444e859d1982 0x100e0118010863b 0x10a411b889b0621 0x211c5b38893063a) (w 0x8de43681270162 0xa0c3e8805d073d 0xca444789d10446 0x1a8434f8b9f0776))))) (q (q (q (q (w 0xd94188868914ca 0x2844298888d0702 0x21b405887d504ba 0xa0e450859d09aa) (w 0x2e7c2838225146d 0xc7635587a9185a 0x14b408d8bc101ed 0x135412e87ed1286)) (q (w 0x3de40488a10b3a 0x22842ce84d50621 0x28dc07580f6873f 0x9745088531063a) (w 0x1ea46168b95094a 0x16743558b9f044a 0x3de1cf886d1142 0xdb41cb873b1011))) (q (q (w 0x1e9c2f286310d8a 0x3dc3c8878d0dfa 0x1294112889513a2 0x1ea45ca8c2d173e) (w 0x14c4436839f0d56 0x228412e859d1422 0x44c14187ec81ef 0x3dc4478a6d1426)) (q (w 0x3de450886d0b3a 0xa52112c59d1141 0x21b2141c5730ace 0x8dc450831d830a) (w 0x4ec1128a6d01ee 0x3dc18e8236872f 0x2a3c485833e846f 0x1a6c27583f3146e)))) (q (q (q (w 0x2a1a18ec0b10a46 0x2234214852b046e 0x8da1cfc8a10276 0x108211bc8a10276) (w 0x18940578b3b185a 0x8941cb813b00a6 0x22741cf843d1142 0x19242f9442184ba)) (q (w 0xae14a802b1116 0x2bcc18e868d0d36 0x10f4450822503ce 0x3a42ee8237073e) (w 0x8c19f8397111e 0xc7612e813b0842 0x110644e868f06c9 0x1804228c8b11675))) (q (q (w 0x1e2c18e8441066e 0xcfc11b88a1113a 0x108412e813b0046 0xc4461680d6863b) (w 0x1c4c3b88443011e 0xe7c0288225063a 0x223c210802301d2 0xac1f940d7872e)) (q (w 0x2bcc346869b09d6 0x105c06b841f03ce 0xcfc2ee82371142 0x97409d84210046) (w 0x79c34683648057 0x35e11b88a1113a 0x227406b85fb08a1 0x2bc01540d79142)))))) (q (q (q (q (q (w 0x211a015c8a101ae 0x672015c02b01ee 0x12143b540af81c2 0xd3206bc59d05ba) (w 0xb7c1f040e18772 0xa2c0cc8a4c81ef 0x281c25f867e8333 0x8161a28204844b)) (q (w 0x258211bcae911ed 0x263c368428b9246 0xcfe0208398863b 0x11ea1b2c22d05f9) (w 0x6dc2e943998b02 0x1e407f819c836f 0x105e2968592873f 0x22c45328bef0d89))) (q (q (w 0xd0436244218afa 0x167421981b68883 0x15e44bb41b78a56 0x14ac06580b48867) (w 0x16744918ac8816b 0x1e2c1fd835c8887 0x1b0c5048cae86bb 0x11463508575155a)) (q (w 0x53628d814d0a45 0x286223dc4ff0665 0x29a45de44b1802a 0x10040d98bf089ab) (w 0x22745768c0118de 0xe0227fc69f11e6 0x16221c0c8930b3a 0x18d2236c46308da)))) (q (q (q (w 0x4940ad8037806e 0x141e29480fd0552 0x1436187839d0a19 0xaa40ad812710f1) (w 0x52428f415b81f6 0x198415d843907ce 0x23dc49186d10cca 0xc841ef82f50aae)) (q (w 0x56c00b835500c6 0x2452031c0fb0552 0x21e20adc4f70936 0x56c0a5c14b0186) (w 0xf8a0adc2f51246 0x52c11589230552 0x52e0ad822b1246 0x13d428682330965))) (q (q (w 0x52e07d82a90296 0x8dc07d813b081d 0x18e26180630296 0x221c2ce839b0da5) (w 0x157c0af801707be 0x3ec031820f0a5a 0x11c200bc4c30552 0xaa410783d90936)) (q (w 0x14b41ec87830a5a 0x21e2031c2a9041e 0x18c070c8f701c2 0xea200bc0170986) (w 0x148456b841917e2 0x13d40d4839080c7 0xc070414b861e 0x167444340e1802e))))) (q (q (q (q (w 0x4940ae812315fa 0x384154820f0a5a 0x1b7400bc4c3002e 0x48e17a822a81c3) (w 0x140c093814f00c5 0xaa418784f50712 0x49c06183ad07d2 0xc3c2dc84c30552)) (q (w 0x13c407084f709ea 0x2bb2031c887002e 0xaa403181f90332 0x18e00b80e109ee) (w 0x18c07c82010649 0x18e07084f70552 0x3f429485070315 0x13d446d80c38552))) (q (q (w 0x18c26180e109ee 0x48c0a7811a80c7 0x3004491850d15aa 0x6445f885cd1592) (w 0x1aac0a58c0b08da 0x30c031839d0722 0x38427b830f09ea 0x5c2dc84c30552)) (q (w 0x1a2434a82e2802f 0x20440e687d880c7 0x98a061c1d1104a 0x1b743db405580aa) (w 0x30425380ac81c3 0x82c14282e9086e 0x134c59140c180b6 0xc345a141238af6)))) (q (q (w 0x286c5894125843a 0x1a0a0a7c4550c1a 0x1a44399415b890a 0x121c58985ad02e6) (w 0xa5c451830b0c2a 0x182a0b9c65303ee 0xec4348852314e6 0x25c399809b076a)) (w 0x62e32985ad085e 0x25c0ccc3b110f1 0xf8405485568353 0x1cd8092)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131948912115776),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,1026874044844417049),(9,139103321989303),(11,12953264180),(13,9372085506265330876488),(14,76473413541212652264038560),(16,77077101530108795473338518),(17,127008962437172),(19,1139534415212847257),(20,9335065932723656401095),(21,594281042625068489440999505945),(22,7895661373844195975193),(23,140202833830078),(24,9408924972110828986569),(27,7969961830870466764935),(28,1148544913069760719),(30,1139534415011520596),(35,73751559374979630942552116),(36,106115288719412),(37,3136252754899148898312),(41,564564738362135384879714967593),(42,84121834545192),(43,227806659411226725396275953672),(44,1013416031312281672),(49,1130506872912248884),(52,27808430103909512377475080),(54,71939609662750368669941926),(55,1013428127752904905),(56,123709488275657),(57,77077913371529712034717864),(58,1144020420103372816),(59,2799066147986894791331911815439690567355891852),(63,8301958157414907936913),(65,1080950232232017972),(67,9408879910273146044591),(68,163283651436564),(69,5571331088157394542612),(70,9408924972108949561510),(71,12101424440460527869977),(72,1148541614736023735),(73,1148555358362910879),(74,981871590655615127),(75,1148550411634589886),(77,140203706269907),(79,77076658808251026444042385),(81,8301967165713808564359),(84,8523265057949247488175),(85,623990693146725068796143673369),(87,465521675725584822268471689356),(88,1080982120351064196),(89,9408924972660920434854),(90,9372085523859665133728),(94,62870636653085369849487502),(95,139653077999769),(96,477897147035715376582063341701),(97,1008893188419747873),(98,1148557009375387855),(99,71335183677961896652873934),(101,1139534415481471191),(105,9408879933364500881543),(106,139654957113537),(107,77077323008161509956657305),(108,17047003220),(110,8892375605650314944687),(111,5132053815798190667302705955119156),(112,1008886589873487997),(114,1013431426018943109),(115,37782658488103406317936669),(118,84122639949876),(120,86321663205428),(121,8302007728896109232260),(122,9002970478055991173172),(123,8892199942722308997295),(124,86321931657268),(125,84122639835188),(126,117108257234996),(127,86321663090740),(128,76473265944738765915865238),(129,6936696433976968110220),(130,117107988668468),(131,5756068780064155664437),(132,7822243731756700311687),(133,8412688192242478899252),(134,7822104116319625445429),(135,8781695141208057897167),(136,9408924972109419585729),(138,9408924968811555643564),(139,1085473625350602804),(141,72544072572557683256926340),(142,2213847997219260776468),(144,68010010381126072934850713),(145,72846082635001209854075033),(146,30527590793275403088855048),(149,1144032513523638404),(152,7121271975400315388054),(158,12101501001654058819601),(159,5571186955377132642324),(160,5829873724570430832665),(162,138546787024920),(165,1148557006959288372),(166,8191322758108935561369),(167,4888650043762668113638911085248608),(171,995397782834733202),(173,8892402629996522873008),(176,1139531665762689197),(177,132504104681649),(178,1148557009375043636),(180,8892375605649576943782),(181,5172608729671458909241187981582493),(182,9224371956933029240979),(183,8080543201829485658269),(184,77077876473518169953362066),(185,631422266339580408187126620256),(188,8523224525002509590663),(189,59243416400319521383055493),(192,8892344072205713907872),(193,1139543211641413805),(194,42374030998354981661544774667546583104),(195,711647910324084761),(196,1148544913673674942),(197,77077913371525863207084200),(199,70125999554385140944257157),(200,131956026753228),(204,1148541063235362912),(205,1080987620459790493),(208,9335043411426850447508),(209,1026940575633997924),(210,1148557008704299215),(211,119861130412236),(212,77077913371530812016042080),(213,8892344075503711543453),(214,132503634845841),(216,864777999537676313),(217,1139542661952815261),(218,631425893596726664382572511425),(219,77078356133921527313391817),(220,77078060940978702150983880),(221,8523409190731657134287),(223,9408852905718818726041),(225,140202430939295),(227,623989790068512244248981659801),(230,69822587381741833187360820),(237,702640711069343769),(239,1144032515134251140),(243,9408852905719624155286),(246,17047716032),(249,67103315912816914783772817),(250,6936736970222039244852),(251,140203706245335),(253,139103657795777),(254,347126234128313063458570337420229009883270),(255,6235706646177697013812),(258,72846267003354508474900633),(259,9335137992516717682876),(262,8892344074404938064017),(267,9408924967160811806772),(268,9335178533707510562868),(271,9335151511562809467093),(272,95119098552372),(274,77078356138432274840223933),(275,92919806599220),(276,596759038729724023150413791284),(278,95118829854772),(279,5172611194367792917330813988683828),(282,774711505958502453),(283,17047716064),(284,9408979007059281985743),(285,1026913085091250229),(286,8892371098751414640836),(288,140204176163038),(294,139103657795648),(295,40047821126313104297871049165358080168),(299,591788537418144567137638875270),(303,1148550411030372524),(304,16913006689),(305,1376296),(308,131402243891334),(315,4611924725152235003912),(317,9002857885867223064628),(318,77078245304819051872379030),(319,1265603307733590024),(320,1130522268021588116),(321,8302030245798761463872),(324,72846562326915467196104877),(325,77077913200374232416354473),(326,12483674284),(327,9408924972110761762992),(328,9335137992517187469517),(329,9408965510005704491183),(330,981897982156210240),(331,1148550411634352305),(336,9335137996364336988305),(337,8892199941622528712849),(338,1130533264211607716),(341,74055192953587822306640072),(343,37056632180424777868648959363538632844),(344,7121298993149788815517),(345,70126220946838673564442760),(346,77077323008161510090875033),(348,869295345410384017),(352,103915459944500),(353,1026937276696404117),(356,9002857885867223318580),(358,7564052382712339865754),(359,3984951612623437463572),(361,1139543212379906212),(362,9408979020803176914996),(363,1148524019194241177),(364,8523364151435908800665),(366,9408852905719489896601),(368,828757449729155124),(369,9002857885867223187508),(375,106115557187636),(378,106115557072948),(379,69521167687169556727668870),(380,12282388532),(381,12550823988),(382,9002857882567748780084),(384,846777896022474804),(385,9297843628468399939605),(386,56825417196149820548546612),(387,138551887798344),(388,3726625148993387438100),(391,16980549684),(392,16913400000),(393,16443416628),(394,626471413245770012429454573768),(395,1139543212245393585),(396,1135030266232471759),(397,106115288604724),(398,1148555359906357420),(399,101717107875892),(401,101717107744820),(406,569519521387309359252769267859),(414,103916399468596),(415,896320791733747847),(416,139100905775156),(420,9002857885867558862900),(421,103915527053364),(422,1148524020133707828),(424,8191322758108935544991),(425,604172774547339542973503406132),(427,1148518520964980788),(428,1148557009375518910),(429,1008886589873487937),(430,1032518464258902264138439401524),(431,5172611205551537461992838841680006),(433,9335151503865624060082),(434,73751411773999945809436724),(435,3726625148993387438105),(436,139100905914420),(437,77076142290419659933319322),(439,999917329072046233),(440,76776124728566262751920329),(442,139652608147660),(443,250085952787394322802864758806),(444,9408668240540165390388),(445,30528513220560425888940049),(446,1148541614467752086),(447,828762948495392820),(448,631419243434591389436049096744),(449,626455695291396896018006212752),(450,1022420481855488052),(451,9334876752947507666996),(457,1139543211641258036),(458,7859141735599918260276),(459,69823768085969034895949849),(460,64382863906313925882445969),(463,66497856775238581174181940),(464,1135026966690889852),(465,4624934140076169104380334099824692),(466,12953575454),(467,40546078726348824873525280700976234548),(471,9335065929424986906676),(473,1013430327111753888),(476,100615582834820),(478,9408623198495705374772),(479,8523220018653901873302),(482,15385728597136866189332),(484,70124486700667223738982452),(486,9408924972111030132919),(487,990910129816936500),(489,139102919041076),(490,968375087236694163),(491,1013428126947205273),(493,8117526774614707970100),(494,824254949345116212),(501,1148544913472209071),(502,1135029716073283614),(503,108311694327940),(504,109411205955716),(505,116008275722372),(506,124804368744580),(508,77078024029469556937703596),(510,8523368657784918974599),(511,229255422976068),(512,1148557008570015937),(513,8523219974115425591321),(514,8892371100951109099721),(515,7969916788280344584325),(516,77078356133924276428005582),(517,864795044049289269),(518,9408979012556504358964),(521,1148557009576771804),(522,9408807857626910441625),(523,8302034750498168823961),(525,131945757835292),(526,855784545856962612),(528,9408979018055069393053),(529,76473819184913245789143092),(530,1139511321576022068),(531,9408663730891948998708),(533,1139548159778988084),(534,824250001542791220),(536,8264825944947502260245),(537,1139543211977056444),(540,1035941177416278150),(541,1878047778421514265),(543,855785096552300596),(544,1139540462862049332),(545,9408979012007084171436),(546,77078356052838589326934068),(547,702645110458195989),(548,1139548160853319741),(549,5608481308422950846488),(550,702645111263600673),(551,574473095154568256077478568134),(552,76472970819351584565690556),(553,1040432130579152948),(554,1085494519158989007),(556,8191322758108935364761),(557,15436906723),(558,8855121764102300934165),(559,574473094970082798742581878982),(560,1031427681043161140),(562,112709740839044),(564,5172640913694370318367563439030406),(565,113809252466820),(566,1008927826794635420),(567,120406322233476),(568,131951194325124),(569,4462585730052564090721055274074164),(570,77076068480920418014887988),(571,6789185535630768283700),(572,9408979020804250853428),(573,467996952189886081485147242632),(574,1148555360107741359),(575,1148557009375371469),(576,4787215711312250152694669764755508),(582,1040435979809529908),(586,76473450412164107767971892),(588,9408978992213727191092),(590,1067478469435760772),(591,1013431976446238880),(592,1139543211641364532),(593,8892344075503711551645),(594,1139548159443583028),(598,594283158466672309414565298359),(599,5756068781163868618805),(600,73752444958323253210849413),(604,9408924972110828724393),(605,1076488417469587590),(606,76472675617392213225611412),(607,12819341489),(608,981886983952621719),(609,214),(610,77077544220446314779017268),(611,824251650810110004),(613,138554572472344),(615,1148524020133584948),(616,7121267469051774681140),(618,860288144343277592),(621,1148550411634614491),(622,76472859846120726573711412),(626,828762947891413044),(627,9408681751889541693606),(630,9408924972110761763009),(631,77078282337941882249027756),(633,72846562295392469364818062),(634,139101174472756),(636,963854442897129524),(638,9002835359620735737908),(639,42041906563379920170871870518035611712),(642,7969961797884849471620),(644,140202632503486),(645,8892357587952733921380),(647,596759038582150064513020723366),(648,981897982155931678),(649,1148557009039925461),(654,72845898136035275568423052),(659,1148536116775346377),(667,9261256435681768128645),(671,68725181423645),(672,1148557009375502556),(673,7969961794035753451544),(674,16108011645),(681,9408852906269715611783),(682,9372031484513433788581),(683,106115557081140),(685,9335137974922451017888),(688,9408663734191759081622),(689,1135025317087862908),(690,12101519022649973981192),(699,8302034751048126046365),(709,1013428127752511641),(712,9408924972660920287408),(724,16980295873),(736,8855513643798457016494),(737,139650930303148),(740,9408924972110560288927),(742,1148549861811642583),(751,7969822190145161560199),(789,1139534415213011140),(808,1144045712428294318),(822,1144045712428351662),(866,139104060407996),(889,30527332484806378459922440),(898,1035941177416278183),(900,8892344075504382976160),(908,3514649),(910,27808430103891370167156756),(912,30527332484805828972584982),(915,8892344075504718635209),(921,1148555360108077278),(924,1148550411231813822),(928,1139548158973976733),(929,1148548761964232863),(934,5608368697541545656344),(936,7969822193993922060423),(938,17047716080),(939,972895731106570390),(940,5152286703870782334873201594843286),(944,9335137996365948010660),(946,1139528917520589001),(947,1139548160853319900),(950,1026900988382969956),(953,3481929),(956,900800198816596040),(957,954843394345042004),(959,864771401797632064),(960,1134987379439861884),(961,139647775719556),(967,8892344075504449691793),(969,117657543164036),(970,8191327264457945718919),(971,1139534415481462938),(973,100065357119620),(975,1139548160853319868),(976,126453636186244),(977,382843355748802580),(980,1148557008704381135),(983,684627416702812184),(987,1008886589873487968),(989,657604719426961424),(990,9224241334949502181530),(992,9335137989218249908424),(993,1148557009375502524),(1021,981897982155882520),(1039,711649014467035166),(1040,1049465172316979241),(1044,569519521424225367597751271558),(1055,9408924972660920164535),(1057,626470203840285489743847989396),(1060,8892402627798036652237),(1070,1148541615004549255),(1079,8523301086745326813319),(1087,1148552610657870031),(1101,1139534415213011077),(1106,77078356052838589796892830),(1108,1144039663100141637),(1110,68009493773203469805756551),(1112,1148557009174143191),(1113,17047715905),(1115,63777626210742464689619076),(1117,8892344075504718643407),(1118,9408979020801700716713),(1156,16913399905),(1158,1139540462862327995),(1161,855784546461073431),(1168,6383316631413488566420),(1169,140200686117036),(1170,77078356115904377541337238),(1175,1013428127551529110),(1182,1139534415213011092),(1183,9408663734191356371094),(1184,9408668240540568117398),(1186,106115288473640),(1188,586853704731496090487578239174),(1190,1148557009576886460),(1192,7932955736791659626649),(1196,1139543212245614780),(1197,139104060145843),(1198,7932928714643804070023),(1204,711647912471830561),(1206,711652310518341665),(1209,105015844151461),(1212,1139543210634739869),(1215,3726656680787848798228),(1216,382843355278901268),(1217,1607906569784827977),(1218,8523251546600273862791),(1219,1139536614907035805),(1223,140200551833772),(1226,9335137999664684245200),(1232,139104060407987),(1233,131954281480216),(1235,9334921797191997825177),(1239,8892375605650314879142),(1250,10920927384338698674214),(1251,58336611337101117405700117),(1253,1139543210634780829),(1255,8892199939423438373021),(1256,8412616123095850721344),(1258,1085498367650955437),(1259,140204578291884),(1260,1950076232515354632),(1263,1148550411634647238),(1264,549700692219197856098387468438),(1266,1026930678417760325),(1275,8744698052668633456708),(1280,1148552611127369911),(1286,71939609680768615469858967),(1287,9003002017000365522965),(1288,1040437078246555688),(1289,999917329071923353),(1292,9002984003701568995476),(1293,1085498367650930864),(1294,113260906135695),(1295,1026918033095172228),(1301,972895730301067411),(1303,9408965501208202059959),(1306,1148555359033999519),(1313,233653469487172),(1320,8892344072205848141984),(1321,8302021240249377882269),(1322,1071983720075149383),(1323,72846082459332233862955144),(1330,1148557008301646014),(1331,9408708773487305965734),(1332,869299743725125656),(1341,68010010282024888819695752),(1343,9408911461310067622054),(1348,1085494519158849702),(1352,131957302001805),(1357,1148557009375207613),(1361,9408852906269715611798),(1367,8301904129064263000223),(1368,1144020415740608536),(1370,139101174472878),(1373,140203706007731),(1375,1148550411030290604),(1376,17047617728),(1380,140204712902846),(1382,17047715953),(1383,9298185943824139460677),(1384,125355601207437),(1390,954875284611965093),(1391,9335137996365679403184),(1394,1148557007630377119),(1397,1144032513120985220),(1399,9408979025752925774012),(1401,1148538315932745878),(1413,9408979022454189424813),(1414,8265145769249180598430),(1416,544759510679549850211432243333),(1417,1008926177124515936),(1418,1148557008301383839),(1420,999917878961954963),(1421,9335137994716411928752),(1422,626471413061271037147977580700),(1424,954848886466486293),(1437,16913006705),(1442,7932928714643804045465),(1444,1103503968926482582),(1450,5172583969358076896419974768468118),(1451,6567788573550717419548),(1453,16106659870),(1455,8302030241949530955840),(1460,1008859096579031064),(1463,5608458752490387791896),(1467,9408708772937214402710),(1470,7121271975400583823510),(1473,1139514621787897884),(1476,1035923583082487951),(1478,1148557008100139191),(1479,9408979013656820613184),(1480,1148555358832697527),(1484,9003096605238333579460),(1485,77078356093387481265307760),(1486,119860593524918),(1490,126458468614348),(1491,77078356066365883702427760),(1492,68010047175525681025196180),(1496,5172482445883365844188034225176712),(1506,981897982155915292),(1507,9335097462319832858797),(1508,1148557008704118973),(1512,106115691372716),(1517,8892344075504718569632),(1519,8892199942722309013664),(1520,1144000077460316181),(1522,8892344074404334141599),(1523,9335137985918171078813),(1526,1013431426018943123),(1528,8265145769249046364316),(1530,7342632904285098229892),(1532,8892393620597171101872),(1535,1144000072963760149),(1536,9408979025751919280321),(1537,140204712779966),(1542,9408979022454189777089),(1543,9408979020804653899959),(1548,9335137994714801250492),(1549,626470506366942365417737789616),(1556,981897982156275784),(1557,18135842811238431282331656),(1559,1085498917339742412),(1560,9335151512112028197038),(1561,9372085532657234690254),(1562,9408979020802506023069),(1563,8264843959344669401113),(1565,76473819441645366543835308),(1569,8892344059559383851165),(1570,9408978994412750373017),(1571,1531279404348022804),(1573,9335178535356912214181),(1574,10330505479785952739345),(1576,1130507972356915350),(1586,139103456428220),(1587,16107962433),(1590,1139540462392582301),(1591,9408979022453518598337),(1598,1026935627428962436),(1600,8892344075504718160017),(1601,1031444175731146949),(1604,8523265057949247438998),(1605,626466576952128180762808254664),(1609,9335137974922383712409),(1610,17047224417),(1615,18135842811238431550808072),(1616,819734301917782025),(1629,77077876437505318000713878),(1630,77077323003650213278130359),(1632,1013431976379195590),(1634,619042864544620918604867977370),(1635,7932955736241568268441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969105 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c19a81270429 0xd1464f87f483a3 0xe2c40880c303a2 0x2c4410a41d186da) (w 0xf8415683450476 0x1f6402781d107ca 0x1a0c242848909ae 0x23b4131821d0c86)) (q (w 0x944506833a83a3 0x1acc0e681d107f2 0x1a2434886930d2a 0xa5c0a786d110f2) (w 0x62c58981111186 0x16bc32981f702e6 0x19f20a7c1990352 0xd144a84173890a))) (q (q (w 0x233c0d981a08317 0x36c07184311022 0xc2413141998fea 0x6a609384268343) (w 0xab20e6c63f1625 0x248c1f241d185d6 0x80629682b483f3 0x2f4466281af0129)) (q (w 0x156c35d864116fa 0xda4121847a812b 0xc3c1c3827b002a 0x56113831f05f2) (w 0xbe419982430695 0xd5c41341af863e 0x26412c420b8ff2 0x16bc0f981c5050a)))) (q (q (q (w 0x1b7c0a240998786 0x7ce37487f5162a 0x73c115c6df0e99 0x7ce37481f30fca) (w 0xb0403e8103015d 0x49c53d40af850e 0xc8c408880f0207 0x209408188228467)) (q (w 0x88423b8233039e 0x19c19181c9050a 0x82e0e7820a8207 0x295a0ffc1ff101d) (w 0x1edc23582f3143a 0x82c0ff806708e2 0x6a41bc83330232 0x1ba417c8103131e))) (q (q (w 0x7cc263832306ae 0xcc40d7880e80cf 0x7d40aa8bb1024e 0xbe407d822700c2) (w 0x207a081c3230392 0x203a0d4c7bb03b2 0x30a0d7c41d08ea 0x56423a81af0a5a)) (q (w 0x6a408c841d01da 0xc8c1ab81c90206 0x73c3e540c3898e 0xd5c03380c303ca) (w 0x49c261406783e6 0x6fc40740c383e6 0x10c0aa80f91022 0xf742168259006a))))) (q (q (q (q (w 0xc8c033820b0186 0xd60e486e903e6 0x71420e809d1711 0x200c5ab85a50786) (w 0x7540e482f903b6 0x209a021c03503c2 0xd40ea82f916aa 0x3c440f40678086)) (q (w 0xde423a824905c2 0xc7c20e8941066e 0x75417c804300ce 0x26446e4043806a) (w 0x20941e1893f083a 0xbe402188110fb2 0x7540f781eb0392 0xd92021c03503c2))) (q (q (w 0x2372033c3bd0696 0x1a04cc8250266 0x169439c81ab0386 0x120c1ed8538813b) (w 0x39424f85d7099a 0x199403340c3800e 0x1d0c34486930186 0x19e07f85a5146a)) (q (w 0x19a016c02d1181 0x4ec2d2809d02d6 0x4a43c982f90392 0x10c04c8133025e) (w 0xf0c01a81ef03aa 0x65419e817080cf 0x3fc2ce839f1902 0x1b84415409d80f2)))) (q (q (q (w 0x20b404e80e50e72 0x1e405784dd131e 0x4b409a881f01fe 0x26403381871046) (w 0xd40f781d50086 0x4cc40740678392 0x78402180671006 0xc4201ac03503aa)) (q (w 0x10e58a85a50b92 0x106a033c0350796 0xa1c18e409982fe 0x2b440c980630982) (w 0x3e404384770696 0x27601182f90646 0x15ec04284d30a39 0xb04260885d059a))) (q (q (w 0x1a444c783bb0d9e 0xfc020860b14fe 0x194c26d809d0272 0x19c01a81c90132) (w 0x2fd41e484fc8083 0x12e404686150d16 0x216125831f05f2 0x34c366819b0ba9)) (q (w 0x21bc1c284ad0a72 0x20c07c822117ea 0x263c1a5839501fe 0x1234043808508ea) (w 0x72417c8041063e 0xc02020c0350046 0xf044c7834b1242 0x168436c40858652)))))) (q (q (q (q (q (w 0x65c3448bed0cbe 0x2dbc3f2408d874e 0x1684006807f0362 0xd2c33086d70b32) (w 0x3442628085011a 0xbe402080c90232 0xd401181c90796 0x73c3f2404180ce)) (q (w 0x5043f1407f83c2 0x73c407408580fe 0x10603388230082 0x55c32f86b30db1) (w 0x1e41cf819301ca 0x1e41f5834a80f3 0x112c3e384d500f3 0x7540ec87af0e9a))) (q (q (w 0x16742dc80350392 0x21403f8135025a 0x1fe0338041024e 0x3fc057898f00f1) (w 0x1fc3f2881f030e 0x16740968135010a 0x7240338041024e 0x7543fa4041806a)) (q (w 0x4cc033c96d104a 0x7bc46e4079824e 0x2da203fc04100f2 0x19c0cf807f0dd2) (w 0xeec0ab407f8082 0x2b4458681930da6 0x11dc03183a30632 0x21c262834b072a)))) (q (q (q (w 0xc8c08c842501f2 0x72417c807f06ae 0x10403c80350046 0x7a40ee880280c7) (w 0x2da40e7881080f3 0x4ec1ab807980f2 0x1fd203fc0630082 0x1fc043c44d186e)) (q (w 0x21a020c04100c6 0xd41e580850086 0x394344827c8087 0x204116819d05fa) (w 0xd2c041816708e2 0x16942e481c113c2 0xbe41e18985077e 0x79c127851080c7))) (q (q (w 0x1cc04d84a305da 0x136c329859d022a 0x7540c380991046 0xd4020806308a6) (w 0x5fc11540638392 0x18e02180630b72 0xbf43f986890125 0x1f418287af045a)) (q (w 0x1fd422581f10f8e 0x19c1de81c902fe 0x16bc01640738696 0x233c344805f0da6) (w 0xe6424582fd02f6 0x1edc07f839f045a 0x27c03e8b13060a 0x7ac0f787d911da))))) (q (q (q (q (w 0x841de834b00e6 0x19c1e18985077e 0x72417c804300c6 0x10422982630046) (w 0x7645b44021806a 0x121405e89690fb2 0xc642a38a1d0b0e 0x11dc23989731242)) (q (w 0x1e421280f9072a 0x4ec22981c905f2 0x10fc21683dd06ae 0x8421382870646) (w 0x2fb2016c0350082 0x24842b5817d10fe 0x3e423b8473008e 0xf74191835708a6))) (q (q (w 0x208a021c427050e 0x11e296880f039e 0x10c191835702b2 0xd40208021005a) (w 0x207a02fc3cb0392 0x3ec076800f039e 0xb4021805f00c7 0x841ab832302f2)) (q (w 0xf2c17c80350082 0x16c3e540218392 0xb6401881f03ca 0x764007805b0f91) (w 0x57c08c802d039e 0x3e0e481590bbe 0x18c084875109c9 0x724023800f01fa)))) (q (q (q (w 0x484261400f8646 0xc8c0e480a3115a 0x14b427c402d801e 0x47c191815502ba) (w 0x5442a184f8806b 0x10609d80fb01da 0xd402080bf1751 0x840e4800f005a)) (q (w 0x84459400f8646 0x23da007c00f084a 0x3e007802d8042 0x3c01083cb1929) (w 0x3c0108800801f 0x20040f08818806b 0xd42007c00f0042 0x3400583f10b3e))) (q (q (w 0x1ab431f8007034e 0x10ac2208be50d26 0x840e483cb1582 0x84459800f0afa) (w 0x3e01a81ef005a 0x3c01a81d5105d 0x2c4229400f8042 0x862018263002a)) (q (w 0x116c34e80cf116d 0xb8c13d84530846 0xd24110846105f2 0x77a016c31f061e) (w 0x4b41fa83f3081a 0x2574187827b005a 0x77a016c2f9063e 0xda41bf80150932))))))) (q (q (q (q (q (q (w 0x56261831f005a 0x241c38980230789 0x8e4658051028e 0x29942d380110399) (w 0x263c56487c3129a 0xb61878165018a 0xd61b1856918c9 0x10bc291832b0c15)) (q (w 0x8a020c59b0caa 0x15f43498be100de 0xc3c09d86c50d82 0x8c045892e8087) (w 0x4ec2a8857d17c2 0xd4c5888a1e808f 0x197406d8be10d0a 0x1a4c02086230046))) (q (q (w 0x125463287270726 0x18e402386c30942 0xdd4264859b0086 0x4ec00783cb11b6) (w 0xd41038263005a 0xc3c0cf80150986 0x3e443843305f2 0x249200ac6ab15dd)) (q (w 0xee45d28783181e 0x11bc23584710f36 0x2f142f4898308ca 0x1de40d083fb01d6) (w 0x11bc23587930a5e 0x98c3b6821d08ca 0x1412016c7930a0a 0x1e4c016877b0a52)))) (q (q (q (w 0xd62c184bc805b 0x11c43508c0d0f41 0xd6a020c7830f02 0x1dfc3c083ef0c56) (w 0x98a020c7930082 0xc43d040438c3a 0xfd42388c290f06 0x11ac232846f034e)) (q (w 0x22f40d0876c808f 0x147c54d81370f86 0x1ba43bf878315ca 0x69c1f983f108e2) (w 0x11ac232878108de 0x4ec29d877b01d2 0x16e4023843d0082 0xa2c2c48182808f))) (q (q (w 0x1f0c016834f05ae 0x1ba43bf87831536 0x11c42dc80470ff6 0x11943c0846f0082) (w 0x1ccc3d0402d88d6 0x11bc0d386ab0b3a 0x1edc238846b08ca 0xb63c18781005a)) (q (w 0x5a020c31301e9 0x1a8410f4047938e 0x17e29680d680b7 0x1102031c3b501ed) (w 0xed423e40678afa 0x1ce355837080df 0x300203cc69f0629 0xbe4268407d8d56))))) (q (q (q (q (w 0x206275832c80ff 0x30200ec7090039 0x248c28440838006 0x21e18780de810b) (w 0x98a03bc0770339 0xb9c131408b85ca 0x24e1118262811b 0x98a04cc22104c5)) (q (w 0x186c131409d85e2 0x28e30a8262813f 0x98a057c34304c5 0xbcc13140bd8636) (w 0x30616d8262817f 0x98a035c06b04c5 0x174131406180c2 0x30e1a3826280bb))) (q (q (w 0x98a064c26f04c5 0x90c13140cf84da 0x35e122826281a7 0x98a06fc24704c5) (w 0x19413140e58496 0x3b6135826280cb 0x98a078c24904c5 0x9c413140f584e6)) (q (w 0x3e613c826281ef 0x95207dc27504c5 0x97412c40fd84ba 0x40e12e823481ff) (w 0x1882084c25d0475 0x10343c1411984ba 0xb41f983f50f36 0x47e36e802d8f02)))) (q (q (q (w 0x1e0a090c6df0059 0x1e841f8847113be 0x4b604e80f88253 0x812097c0e50c0d) (w 0x2aec19941338762 0x4a6094876c826f 0x3843c9852d01e5 0xc411b40f3805a)) (q (w 0x11c41b38779047a 0xb435c83f507de 0x4a407987af0f42 0x39405180b28063) (w 0x11c43c1879b0f42 0xa02018c03107ea 0x2a8c3998577095e 0x3cc1f787830b3a))) (q (q (w 0xc43bd852509c6 0x47c3db81210efe 0x7f466040b388e2 0x149403884e30b3a) (w 0x4843bf80b30f06 0xc43bd811f0f6e 0x1dfa018c79301e6 0x1e0c2ce86df042e)) (q (w 0x1e6c0188471005a 0xb601680e10167 0xf5401640e18f26 0x4b2016c0c300c2) (w 0x45447a40f3815e 0xaca08fc1ed04c2 0x30c5a2412989b2 0x182c07e80a28187)))))) (q (q (q (q (q (w 0x1ccc32986910c06 0x4b605e83e081fb 0x23604680c10519 0x1ae035804308ad) (w 0x4e607280af14cd 0x50607881350671 0x6420a8c397112d 0x1d9402d88f70a4e)) (q (w 0x30e07280c280b7 0x39a0aac4850d89 0x12a438240e787f6 0x56610d80fa82af) (w 0xda00cc0190961 0x39401640338066 0x39405180f8806f 0x1ee03d808281f3))) (q (q (w 0x23dc449814f11dd 0x19f411281548107 0x194c2d38b130c7e 0x53e0d286ab0e66) (w 0x1f400a85a71625 0x1f65e481a50d3e 0x1aac2d38b9110f1 0x244c390415591ba)) (q (w 0x22440889c5047e 0x19c436285510366 0x66410e82cf0c62 0xec416c81390fea) (w 0x54346868f10f2 0x233c0aa8b130296 0x694572882500b6 0x237403e88ed1792)))) (q (q (q (w 0x23cc36d88f511ee 0x311202dcc671126 0xd9c18487f5008e 0x1a3c3508139119e) (w 0x169c589814b002a 0x23b45e481a5171a 0x230c43c88dd00fa 0x319c44988f700b6)) (q (w 0x23bc47986db11ea 0x115404380c6808f 0x256460c80790c1a 0x13d431c82d30bba) (w 0x23741e5808280b7 0x3b42aa407d808e 0x2fc421c8b488107 0x39417b846d163a))) (q (q (w 0x256c249833701e2 0x2f440c1864103a2 0x49c1a2809d07c2 0x2744a289a6810f) (w 0x133c1178332818f 0x3b61d8804905f2 0x139c098803f01fd 0x18c04e816305d6)) (q (w 0x1fa031c3b107c2 0x3c617a855701a6 0x23d4477847910f1 0xda4242829282ab) (w 0x1aac31f80150d7e 0x1ccc477415d861e 0x57e35588dd0b4e 0x184c47683091185))))) (q (q (q (q (w 0x3ac477814f0c1a 0x57c589847f119e 0x21e20b3c8dd018a 0x2c4c0b38811186a) (w 0x2374062815502be 0x28c0a7415591ea 0x23d446e815511de 0x1f444986df11ee)) (q (w 0x1ccc44b4047808e 0x2a6c03ec6ab0b4e 0x2e6444b414f8f86 0x18e40a782950916) (w 0x2a6c06285410d3e 0x18fc0b9414f8f86 0x194c05181f7052a 0x1b120aac0c5112e))) (q (q (w 0x7dc14a863f044a 0x225c06286530146 0x15744bf415582aa 0x30d45c1415f81d6) (w 0x223c0af880912f2 0x1f414a847f02ba 0x53c062889502aa 0x248c1ac881280fb)) (q (w 0x204a0aac10903a2 0x55404e86830ca6 0x124c242814b1396 0x18a0aac63f0d8a) (w 0x116429d4063815e 0xf841f486cd0372 0x2ec10a81f882cf 0x251406780c903a2)))) (q (q (q (w 0x194c02184bb02ce 0x32604e86830d0e 0xd640aa815f11f1 0x52c08481d11246) (w 0x21d431f86c50926 0xd6406880ff0ac2 0x4240e8892306d6 0x256c24284930192)) (q (w 0x272c0a580150d8a 0x13ac0a7847f0c7e 0x1bc0568a9b01c2 0x31403e8ae50d56) (w 0x1ccc5c8887c819f 0x1f4067800d0b4e 0x1f606286ab01c2 0x1a3424284930191))) (q (q (w 0x2a6c4e5894d0d8a 0x3ea064c63f08fe 0x10c12f809d0126 0x2b4064406580ca) (w 0x24e06286ab00de 0x24c43a815f100d 0x2b6572847f1396 0x11a40a6836f02cd)) (q (w 0x169c274843915e6 0x57c43a40c983ee 0x3242b6880700ca 0x60c1758b0b0ae2) (w 0x2b400385a704be 0x21ec0378a9b04b6 0x53c06286ab10da 0x1ba4261807d000a)))))))) (q (q (q (q (q (q (q (w 0x2e4444b4065808e 0x2082056c6ab0b4e 0x8541578519080e 0x58c5ef833b0d0e) (w 0x1ef407f84850926 0x24c0bb86c512b6 0x2a6c5c683b10266 0x30d444b8ae500de)) (q (w 0x19405680070c7e 0x140a780c50d56 0x11c37484c300fa 0xd8c12f8444800b) (w 0x5940ae80070b4e 0x116c00282d5061e 0x130c03e814f018a 0x143a002c0470dd2))) (q (q (w 0x57c0518a11011a 0x194c1dd8c351012 0x11fc447815d06b2 0x7dc062889510da) (w 0x56c36240658ca6 0x18fc0328a9b052e 0x194c0fb800700cb 0x53c062807d000a)) (q (w 0x1602386e90986 0x194c0fb80650015 0x18c43e4065818a 0x124c1b581d10212) (w 0x272c362895b02ee 0x53c233863f02ba 0x2a6c355806f15ca 0x2e44032887c80c7)))) (q (q (q (w 0x18c00585a70d56 0x1940018009018a 0x1ba4261814f000a 0x19444b4063808e) (w 0x130c0028063029e 0x2412002c0470dd2 0x94c53f40638dba 0x194c21a88850762)) (q (w 0x1b74474826100c6 0x502031c047000a 0xe82032c3b1015e 0x2414329811103ee) (w 0x1f646c88c90a4e 0x51c2428483141d 0x1cc432187190d06 0x1440eb826513ae))) (q (q (w 0x8743ff823f04a2 0xa5c1a68b7718a2 0x1a541e688ff1402 0x24e32983b10da2) (w 0x100c0eb823f06ed 0x49c28c87ff14fe 0xfb41d080930226 0xf3404b88ff0b5a)) (q (w 0x194c0fb84e30762 0x236403e8905110a 0x1413086dd0986 0x194c07f407d808e) (w 0x2ddc34a806f0da2 0x22141d8818b024e 0x2412037c8e90ffe 0x184c41f4093879a))))) (q (q (q (q (w 0x24c47f40ad920a 0x100c482409386ce 0x221405688c90126 0x98436e807d00de) (w 0x18e0318047000a 0x4da037c09901e9 0x241203ec65b01a6 0x2412049c6dd0146)) (q (w 0x18c0498885107e 0x11c36e800504c2 0x256460c8078800b 0xda031c6391836) (w 0x27444380f900aa 0x55c58c4037928a 0x54c01680e11456 0x21a016c05500c2))) (q (q (w 0x34c55a81310106 0x1560938945018e 0x1a3c5e883d11895 0xcdc0c580f70d2a) (w 0x49c21e802d00aa 0x251404e801b0ab6 0x221a016c037110e 0x18340314037800a)) (q (w 0x1864838055862e 0x18e278815f1202 0x14a450987c10eb1 0x10f403188db09c6) (w 0x6c64981271562 0x4ec00b802d006e 0x1ba445085a90dca 0xb60028237008e)))) (q (q (q (w 0x241c37982d31201 0x7c03b403780a2 0x160c01a8639093a 0x20643a0838f18da) (w 0x20ba00fc0db01c6 0x78c0eb881917ce 0x241c039801e806b 0x18e4480821d059e)) (q (w 0x1d044e58c6d0c62 0x200411b86e91142 0x7e0238005005a 0xdc00dc01b110d) (w 0x1b9400f881901c6 0x200446d803501b2 0x1ba44508237005a 0x120200fc047000a))) (q (q (w 0x18e44ac86910d2a 0x7c27a80110f3e 0x200411b86e91142 0x1446d80d9005a) (w 0xcc07b401f808e 0x1b0c10c80d70a02 0x41434a82fb01c2 0x2f402083010592)) (q (w 0x10604e86a109ea 0x1ce07b80af110d 0x1d5c039832f110d 0x33408385010032) (w 0xffc389401989c6 0x286408983f70286 0x1ce07184e30eae 0x221c48380a3025d)))))) (q (q (q (q (q (w 0x2bc64440778a2e 0x1dc041c887120e 0x1a6400c881900e6 0x661ba8801013a) (w 0x6444380af0129 0x18c4320863f0ada 0x1e7c36086c31202 0x20043a080350d42)) (q (w 0x236c00f8041005a 0x228411b85a901b2 0x6602386e9000a 0xdb41c6813f0105) (w 0x1d0440c80e30032 0x236c00f8041006a 0x228411b85a901b2 0x1401688010dd2))) (q (q (w 0x30bc0874019808e 0x195c618403586ea 0x1a8401a857f1436 0x1a4400f809d120e) (w 0x16a446d80190d5a 0x1411b86e91142 0x28c4834019808e 0x66002801f0032)) (q (w 0x7e05180df135d 0x241a01ac04317f1 0x1a44357828d003e 0xc3c27a86c0803f) (w 0x22a4224811c8083 0x44c04140438e3a 0x2f8400f80410086 0x1574016880103c6)))) (q (q (q (w 0x27401a89cb1032 0x228411b80190c7e 0x7e02380050dd2 0x1a1c34180a30cd9) (w 0x7c1428183090a 0x11c37488a1013a 0x1411b863f08c6 0x4402d8906803f)) (q (w 0x272c40c801f00c6 0x8dc37488a10b52 0x11c002802d1002 0xd9c00d401f8032) (w 0x228437289010022 0xb440082370dd2 0x18400c8047000a 0x8dc02386e91142))) (q (q (w 0xd600c84f1000a 0x170a020c005120d 0x1f841518b1d0c82 0xfec1ae8771027a) (w 0x13d405e812d0036 0x13c404e8801061e 0x1140e4804a8087 0x27405780f90ab6)) (q (w 0x3a445083fb110e 0x15448080430036 0x13c400f80350082 0x8dc01688010032) (w 0x1b9437480051142 0x5427f4005808e 0x22745e486ab0d3e 0x1f7415c83e08033))))) (q (q (q (q (w 0x1341d880af0272 0xfec1b3804b1106 0x45e4801911fa 0x2b9441581d709e2) (w 0x227448b89090b52 0x11c00286e50dd2 0x14372890301d2 0x2f41644019808e)) (q (w 0x248c008869b0132 0xc3c60184010472 0x84441401189ea 0x52c00881910b9a) (w 0x10f43fe853b0032 0x245c48485a90002 0x11c37286e9113a 0x220a008c4f1000a))) (q (q (w 0x220a00cc5a7171a 0x5600a868f082a 0x64400a8bc91205 0x245c48485a90032) (w 0x1ba4002889d0022 0x240a008c0470dca 0x22742d48011034a 0x1448b89090dd2)) (q (w 0x6d2008c0470dca 0x235c48186a1034a 0x227448485a90022 0x1ba43728005122e) (w 0x2e6c4814005808e 0x104c008c5690af2 0x130c48b859d0d3e 0x56200ac6e7000a)))) (q (q (q (w 0x22c29189810b82 0x51c3ee8113008a 0x754389837b0286 0x105c4d1845d0876) (w 0x220c5ad898f01ca 0x2e9c20984a50d1a 0x231c1fd8903034a 0xb14355859d0796)) (q (w 0x130c48b8a651162 0x1b9c00a88fd000a 0x6400881b68033 0x1b9c48b859d11ae) (w 0x1172008c0050986 0x12943468309082e 0x220c0d28ba70826 0xb14355859d1206))) (q (q (w 0x130c48b8a651162 0x5437388fd000a 0x117c5cd81188033 0xa42e885790ad2) (w 0x231c00e81b70a56 0x167400880150032 0x130c002891711ae 0x3405940118dce)) (q (w 0x15e42b480070016 0x68c2858496802b 0x1e5c3d183f707f6 0x111c0ba836d054e) (w 0x20432084210d8a 0x21f455f8b150776 0x196c1c9854114ca 0x104c155852d1162))))))) (q (q (q (q (q (q (w 0x5439386ab0e66 0x130c00280c50b3a 0x5439388d3118a 0x167435580c50e66) (w 0x6600884c3000a 0x17cc3b08adf15b9 0x1d9c1b08691011a 0x27c34f863912b2)) (q (w 0x6c03c89068037 0x6e0088019000a 0x63c035812b0425 0x19b43288987125e) (w 0x32c4ca80bf0182 0x13642028b1b016a 0x1404f801b0a56 0x6400883cb0986))) (q (q (w 0xda432b82288037 0x25643b38c3b0206 0x2e6403c8bc7004a 0x241c30685dd05a6) (w 0x1a7c00886390032 0x2dc109401b8036 0x115c0c7812b15d6 0x19b43288987125e)) (q (w 0x2d406589950576 0x136420286191636 0x130c002801b0a56 0x6e00c80110796) (w 0x221a00ec59b1175 0xdd431f89a10186 0x130c002852d0196 0x1e343188a42803f)))) (q (q (q (w 0x137c05f8c470d0e 0x10ec3898c4d0fc2 0x1a12010c00501d2 0x304304867f13ee) (w 0x9605180df0cae 0x2004296801d003d 0x28c01283930042 0x49200fc4c3000a)) (q (w 0x331c443402197fe 0x195c34184bf056e 0x268410180210726 0x134c31f836d0bb6) (w 0xdd402782d10866 0x14b410680cb0fc2 0x30ca010c0050986 0x221a014c06707a6))) (q (q (w 0x20645f081e10046 0x8440083670052 0x3a010c0051196 0x28441782130682) (w 0x20041b38393014a 0x2f6c25a85d30a5a 0x166c2648655085e 0x130c002801f0042)) (q (w 0x221a007c8cb0796 0x7e051816901ca 0xf5c03682bf014d 0x13cc296878f0f2a) (w 0x15a010c59b085e 0x844008be100a2 0x5440c8c2f003e 0x15442bc857d0ad2))))) (q (q (q (q (w 0x232c4548907001e 0x3e48084c3000a 0xe0a00fc019120d 0x40432b859f0292) (w 0x2dc362867d0522 0x2524343845f089e 0x7c30984290252 0x3c29584d9016a)) (q (w 0x4400c88db0036 0x3e26180050796 0x464d18a690fd5 0x66002800f0499) (w 0x243200dc03d111d 0x174c00388a5090e 0x46c2c584170196 0x1a34532852d004e))) (q (q (w 0x16740d280150826 0x9e015886c803f 0x3c00c801f0022 0xa600284c314ca) (w 0x21cc4f28ca10095 0x72401480130422 0x1674209869f0bae 0x129400f801101d2)) (q (w 0x6c00c81a5002a 0x299445882c5001e 0xa635580050986 0xe001805d04ad) (w 0xae0b6810d1085 0x12c13480450171 0x201c0ba81cb0012 0xa7c10880030056)))) (q (q (q (w 0x13841b387971522 0x21cc5ce89e50d8a 0xeac55a83a502c2 0x9c221801315ca) (w 0x7c00880e90052 0x104c252869f171e 0x6c00c81a5002a 0xb14355859d001e)) (q (w 0x142618a651162 0x543d4824c8007 0x130c0078003036e 0x1ccc1264003800a) (w 0x130c2ce86ab0006 0x2b02001c005001e 0x232004c00501aa 0x4633e86831042))) (q (q (w 0x354001800f1141 0x1022001c003000a 0x14942718ac10472 0x3e00284c30006) (w 0x84c07080330175 0x102c15d83af0216 0x1abc008866d058e 0x123c35f859f031a)) (q (w 0x31f423f82910302 0x746418c8b093a 0x138c350800f040e 0x226c0388575127a) (w 0xc29280cb0c56 0x482007c0050986 0x149427183fd01de 0x195c01b83928023)))))) (q (q (q (q (q (w 0x6b415086830146 0x36400882131002 0x322c06d84f11196 0x1afc35785130012) (w 0x6340e486a1093a 0x167c49e84510bb6 0x6ec6418c7d0ba6 0x1c406584e3001e)) (q (w 0x15d4292862b1136 0x2600284c30006 0xf3c1fe80ef0061 0x3c00481510fda) (w 0x14942ba893d09c6 0x1426180031136 0x3e00281fb0013 0x4c0078c6f110d))) (q (q (w 0xc35085750012 0x1b7c4824003800a 0x71a004c8970006 0x154c414400f8992) (w 0x21241d040118b3a 0x275a009c60d08aa 0x9404686030512 0x1acc34886530146)) (q (w 0xe8410184a2802b 0x3ac296800f102e 0xc2447488d90606 0xb0c17e400f91b2) (w 0x6614e829b092e 0x47c321868312e6 0x1a5412086d7110a 0x2b3c00a800f0d66)))) (q (q (q (w 0x194c00988ff0e66 0x232446c88e90b3a 0x1b7c0f6800909b6 0xc188800509a6) (w 0x15ec03488168037 0x514028801b0aa2 0x2b3c47f8015001e 0x167439986530026)) (q (w 0x1b7c46488d911d2 0x7b4004800509b6 0xf1a007c0030622 0x148c15e8331037a) (w 0xe84217860b09e6 0x1b5c34886b3001e 0x23a42ce87330136 0xc44329800509b6))) (q (q (w 0x1b7c00181ed0012 0x174c29284c2801f 0xe842b9801389a6 0x2436f800f09b6) (w 0xc002831103da 0x130c2928038802b 0x2400780150037 0x3e001800503da)) (q (w 0x3c00ac59d0985 0x3e001800503da 0x2754277831d1109 0x3c26c8613051e) (w 0xc4432980050dbe 0x3e00181ed0012 0x6200ec60d1091 0x2afc32186830532))))) (q (q (q (q (w 0x174c296805310da 0x90459d85b90702 0x22442ce87330d2a 0x194c00e84d3001e) (w 0xc188800903da 0x29542b24019800a 0x1e341338773047e 0x36c02784fb0112)) (q (w 0x25cc0d682fd0fa2 0x1a0c07382cb097e 0x15445af84911012 0x744e888950032) (w 0x227c26d829509a6 0x194c12086d7111e 0x223459d85b90702 0x1ccc35986950d22))) (q (q (w 0x1400788910b3a 0xc0f683110012 0xec0c280fc8033 0x182c2798523057a) (w 0x1a4400c842f0042 0x1674399809b0dae 0xc4432980051122 0x3c00181ed0012)) (q (w 0xa0c00982948033 0x2400c831109b6 0x3c002800303da 0x16444ea84ee8027) (w 0x6c009401d8ca6 0xc00481ed000a 0x140f680150032 0x167444840138006)))) (q (q (q (w 0x1364309801d0d9e 0x24329800f0026 0xc002831103da 0x151400189048013) (w 0xc1838000801f 0x1ffa009c0090796 0x23f200cc8d90156 0xc442401b86ce)) (q (w 0x7436d8882803b 0x2e4434a8138803b 0x130c2ce8009003a 0x3c00280030eaa) (w 0x2141db807a803f 0x46c0c884e1005e 0x80429682dd00be 0xc26540218b3a))) (q (q (w 0x8c420882a4804b 0x6c46b40278c92 0x9400180190db6 0x1242ab827a8033) (w 0x19841fc80270032 0x1a4c34a81910162 0x62436b86890d22 0xec45c880911976)) (q (w 0x3c00f8021003a 0x2400284c30b3a 0x4e00980030eaa 0x330436b84ab0021) (w 0x130c2ce84e30a4a 0x62401781908023 0x28bc29b80b08033 0x130c271852506fa))))))))) (q (q (q (q (q (w 0x3c1d880190ae6 0xc3aa8013003a 0x128a007c0050012 0x82415840138412) (w 0x2c00380e08033 0x5404b4007801a 0x14007887d0017 0x182c01f81e6801b)) (q (w 0x1a44329809b01fa 0x1a0a00ac59d0e66 0x10bc00384d30c86 0xed417584c3002a) (w 0x136c004800d1246 0x3c43e8653000a 0x134c16e84c2801b 0x2441d88739000e))) (q (q (w 0x3c0028009001a 0x1fe4590811c802b 0x1674032835f0226 0x3400783b1002a) (w 0x7241b68009000a 0xf841f380190986 0x3c1d880af00fa 0x560048005001a)) (q (w 0xc409a833f03cd 0x190c3438821004e 0x2043498695022a 0x1c269859d145e) (w 0x130c04883b10e72 0x14004800d002a 0x4542614015801e 0x24006801505d6)))) (q (q (q (w 0x208200ac005001e 0x196c50d86830c76 0xbbc078855702c6 0x4400a401b81da) (w 0x1ce400384d30036 0x2400680910762 0xec4005800f000a 0x3c0048005001a)) (q (w 0x1429684c28017 0x4600588ca801b 0x29441d98181000d 0x2c48340158a4a) (w 0x2c00189188037 0x294c0918006803b 0x206200fc20f14a2 0x3400f80218a7e))) (q (q (w 0x200400784c311b6 0x7400280090016 0x7e00a84c2801b 0x14400820f001a) (w 0x36005800f0012 0x30aa012c00b110d 0xdcc071882f0396 0x11440c821b155e)) (q (w 0x3940798c4301ea 0x28c04e8025015e 0x2c0078009000a 0x9e00e800d0036) (w 0x1f843bb81d313b1 0x107c25b84df011e 0xc9c31e8a890d0e 0x273c00c83a517a2))))) (q (q (q (q (w 0x18342ee80dd00a2 0x3a41b389010042 0x3c004800511b6 0x74006801b0016) (w 0x7c0128011004e 0x51a00cc00f000a 0x14540e9833b04fe 0x15ec2cf85db105e)) (q (w 0x5bc00384d30026 0x9dc40c400785fe 0xd9c4808455000e 0x1426188db01d2) (w 0x4401380510036 0x58c16f82cb001a 0x19bc00e800b00ea 0x3c00c82eb17a2))) (q (q (w 0x23aa003c009004a 0x3c0028007002a 0x9dc3f040078016 0x1c10482111032) (w 0x3400e802700a2 0x440058009000a 0x394037807e800f 0x28c04e80bd110e)) (q (w 0x24003801b001e 0x45c443400d8016 0x2c0048007001e 0x465f08022801f) (w 0x236c06c83130691 0xbe405485570022 0x72410488870092 0x5c400800d001e)))) (q (q (w 0x14005801b000e 0x16444340078012 0x158c65e400b959a 0x426186db110a) (w 0x1c21e83cb0006 0x21f2000c0050012 0x4337805909da 0x24003843d000a)) (q (w 0x2400180050016 0x7087a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h59 h60 h64 h81
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u59 Z3057 59) 60) 64)
  have u28 := (R u64 (R u60 (R u59 Z3059 59) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1969105 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3939 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z815,Z1734,Z2639⟩,⟨⟨Z290,(R Z4060 u27 27),Z290,Z290⟩,(R u21 Z1050 21),Z1931,Z2908⟩,⟨⟨Z503,(R Z4147 u63 63),Z503,Z503⟩,(R u121 Z1277 121),Z2156,Z3372⟩,⟨Z691,Z1533,Z2373,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3970,(R u65 Z69 65),(R u65 Z69 65)⟩,Z920,(R (R Z1786 u43 43) u51 51),(R Z2695 u124 124)⟩,⟨⟨Z336,(R Z4078 u63 63),Z336,Z336⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z2978 121)⟩,⟨Z545,Z1338,(R Z2221 u123 123),Z3458⟩,⟨Z736,(R (R Z1575 u27 27) u63 63),Z2416,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z962 u27 27) u51 51),(R (R Z1839 u44 44) u52 52),Z2794⟩,⟨⟨Z405,(R Z4104 u43 43),Z405,Z405⟩,(R u85 Z1168 85),Z2034,(R Z3206 u128 128)⟩,⟨(R Z587 u44 44),Z1423,(R (R Z2299 u41 41) u61 61),Z3546⟩,⟨Z773,Z1597,(R u64 Z2449 64),Z3868⟩⟩,⟨⟨⟨Z181,(R Z4040 u43 43),Z181,Z181⟩,Z1001,(R u37 (R Z1888 u5 5) 37),Z2850⟩,⟨⟨Z470,(R (R Z4126 u43 43) u51 51),Z470,Z470⟩,Z1218,Z2060,(R u64 Z3279 64)⟩,⟨Z630,(R u85 Z1482 85),Z2346,Z3632⟩,⟨Z789,(R Z1654 u128 128),Z2541,(R Z3917 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,Z1752,(R Z2645 u123 123)⟩,⟨⟨(R Z296 u69 69),Z4065,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R u121 Z2931 121)⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2164,Z3385⟩,⟨Z701,Z1539,Z2377,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,Z924,Z1799,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z348 u69 69),(R Z4084 u43 43),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u121 Z2982 121)⟩,⟨Z550,Z1373,Z2253,Z3500⟩,⟨Z747,Z1582,Z2421,Z3782⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,Z970,Z1845,Z2798⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,Z2045,(R Z3210 u128 128)⟩,⟨Z596,Z1431,(R u101 Z2317 101),Z3568⟩,⟨Z777,Z1603,Z2465,Z3896⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1892 101),Z2855⟩,⟨⟨Z475,(R Z4131 u43 43),Z475,Z475⟩,Z1222,(R u121 Z2102 121),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z647,(R u85 Z1493 85),Z2358,Z3641⟩,⟨Z793,(R Z1658 u128 128),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z823,Z1757,Z2677⟩,⟨⟨Z309,(R Z4069 u43 43),Z309,Z309⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z511,(R Z4160 u63 63),Z511,Z511⟩,Z1325,Z2168,Z3432⟩,⟨Z712,Z1543,Z2386,Z3715⟩⟩,⟨⟨⟨Z113,(R Z3985 u27 27),Z113,Z113⟩,Z928,Z1809,Z2753⟩,⟨⟨Z363,(R Z4089 u51 51),Z363,Z363⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u121 Z3143 121)⟩,⟨Z556,Z1384,Z2260,Z3514⟩,⟨Z753,Z1586,Z2428,Z3813⟩⟩,⟨⟨⟨Z161,(R Z4027 u51 51),Z161,Z161⟩,Z980,Z1866,Z2804⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,Z2050,(R (R Z3259 u123 123) u128 128)⟩,⟨Z606,(R Z1442 u124 124),Z2329,Z3596⟩,⟨Z781,Z1635,Z2476,Z3903⟩⟩,⟨⟨⟨Z193,(R Z4052 u27 27),Z193,Z193⟩,Z1036,(R u101 (R Z1904 u69 69) 101),(R u64 Z2874 64)⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,Z1226,Z2117,Z3321⟩,⟨Z660,Z1512,Z2365,Z3653⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2586,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3960 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z842 1) 21),Z1761,Z2685⟩,⟨⟨Z331,Z4073,Z331,Z331⟩,(R u85 Z1103 85),Z1958,(R u121 Z2943 121)⟩,⟨⟨Z541,(R Z4167 u63 63),Z541,Z541⟩,Z1331,Z2214,Z3437⟩,⟨Z721,Z1547,Z2411,Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4001,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z932 u81 81),Z1814,Z2790⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u85 Z1157 85),Z2016,Z3158⟩,⟨Z560,(R Z1392 u123 123),(R Z2273 u124 124),Z3522⟩,⟨Z760,Z1591,Z2435,Z3830⟩⟩,⟨⟨⟨Z177,(R Z4034 u27 27),Z177,Z177⟩,(R Z985 u81 81),Z1870,Z2840⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1214,Z2054,(R Z3263 u123 123)⟩,⟨Z614,(R (R Z1470 u25 25) u61 61),Z2340,Z3609⟩,⟨Z785,Z1644,(R Z2486 u128 128),Z3909⟩⟩,⟨⟨⟨Z284,(R Z4056 u27 27),Z284,Z284⟩,Z1040,(R u37 Z1909 37),Z2897⟩,⟨⟨Z497,(R Z4141 u51 51),Z497,Z497⟩,(R u121 Z1265 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3327⟩,⟨(R Z668 u69 69),Z1527,Z2369,Z3661⟩,⟨Z809,Z1724,Z2592,(R Z3933 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z816,Z1749,(R Z2641 u123 123)⟩,⟨⟨Z292,(R Z4061 u27 27),Z292,Z292⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R Z2909 u128 128)⟩,⟨⟨Z504,(R Z4150 u51 51),Z504,Z504⟩,Z1288,Z2158,Z3375⟩,⟨Z697,Z1536,Z2374,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3971 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R (R Z1791 u43 43) u51 51),(R Z2697 u124 124)⟩,⟨⟨Z344,Z4080,Z344,Z344⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨Z546,Z1339,(R Z2222 u123 123),Z3460⟩,⟨Z737,(R (R Z1576 u27 27) u63 63),Z2417,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4015 u63 63),(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,(R (R Z1842 u44 44) u52 52),Z2795⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),Z2035,(R Z3207 u128 128)⟩,⟨(R (R Z588 u28 28) u44 44),Z1425,(R u101 Z2304 101),Z3547⟩,⟨Z774,Z1598,(R u64 Z2451 64),Z3875⟩⟩,⟨⟨⟨Z182,Z4041,Z182,Z182⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1889 101),Z2851⟩,⟨⟨Z471,(R Z4127 u43 43),Z471,Z471⟩,Z1219,(R u121 Z2093 121),(R u64 Z3280 64)⟩,⟨Z634,(R u85 Z1487 85),Z2348,Z3633⟩,⟨Z790,(R Z1655 u128 128),Z2560,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,Z820,Z1753,(R Z2646 u123 123)⟩,⟨⟨(R Z297 u69 69),Z4066,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨⟨Z508,Z4155,Z508,Z508⟩,(R (R Z1313 u25 25) u58 58),Z2165,Z3386⟩,⟨Z703,Z1540,Z2378,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,Z925,Z1800,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4086,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨Z551,Z1375,Z2254,Z3505⟩,⟨Z748,Z1583,Z2424,Z3783⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,Z971,Z1851,Z2799⟩,⟨⟨(R u65 Z437 65),(R Z4113 u63 63),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2046,Z3252⟩,⟨Z598,Z1432,(R u101 Z2320 101),Z3569⟩,⟨Z778,Z1606,Z2468,Z3897⟩⟩,⟨⟨⟨Z187,(R Z4049 u63 63),Z187,Z187⟩,Z1019,(R u101 Z1894 101),Z2856⟩,⟨⟨Z478,(R (R Z4132 u43 43) u63 63),Z478,Z478⟩,Z1223,(R u121 Z2106 121),Z3317⟩,⟨Z648,Z1496,Z2359,Z3644⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u52 52) u58 58),(R Z3924 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3954 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,Z824,Z1758,Z2679⟩,⟨⟨Z317,Z4070,Z317,Z317⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨Z512,(R Z4161 u63 63),Z512,Z512⟩,Z1326,Z2169,Z3433⟩,⟨Z718,Z1544,Z2391,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3987,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,Z1810,Z2764⟩,⟨⟨Z375,(R Z4090 u51 51),Z375,Z375⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z3144 121)⟩,⟨Z557,(R Z1389 u123 123),Z2262,Z3515⟩,⟨Z754,Z1587,Z2430,Z3816⟩⟩,⟨⟨⟨Z174,Z4030,Z174,Z174⟩,Z982,Z1867,Z2837⟩,⟨⟨(R u65 Z447 65),(R Z4117 u51 51),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2051,(R (R Z3260 u123 123) u128 128)⟩,⟨Z609,(R Z1445 u124 124),Z2330,Z3601⟩,⟨Z782,Z1638,(R Z2482 u128 128),Z3905⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4053 u27 27),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1037,Z1905,Z2886⟩,⟨⟨Z492,Z4137,Z492,Z492⟩,Z1227,Z2135,Z3322⟩,⟨Z663,Z1519,Z2366,Z3656⟩,⟨Z805,(R u101 (R u65 Z1703 65) 101),Z2588,(R Z3930 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z3965 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,Z1762,Z2686⟩,⟨⟨Z333,Z4074,Z333,Z333⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨Z542,Z1335,(R Z2217 u123 123),Z3439⟩,⟨Z722,Z1550,Z2413,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4003 u51 51),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z933 u81 81),Z1815,Z2791⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,(R u85 Z1159 85),Z2020,Z3192⟩,⟨Z565,(R Z1393 u123 123),(R Z2275 u124 124),Z3524⟩,⟨Z761,Z1592,(R u64 Z2438 64),Z3854⟩⟩,⟨⟨⟨Z178,Z4035,Z178,Z178⟩,(R Z988 u81 81),(R u37 Z1873 37),Z2841⟩,⟨⟨Z459,(R Z4123 u63 63),Z459,Z459⟩,Z1215,Z2055,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z615,(R u85 Z1475 85),Z2341,Z3610⟩,⟨Z786,Z1646,(R Z2487 u128 128),Z3910⟩⟩,⟨⟨⟨Z285,(R Z4057 u27 27),Z285,Z285⟩,Z1041,(R u37 Z1910 37),Z2901⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨(R Z669 u69 69),Z1529,Z2370,Z3663⟩,⟨Z810,Z1726,Z2626,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z817,Z1750,(R Z2642 u123 123)⟩,⟨⟨Z293,(R Z4063 u27 27),Z293,Z293⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R Z2910 u128 128)⟩,⟨⟨Z505,(R Z4152 u51 51),Z505,Z505⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2160,Z3380⟩,⟨Z698,Z1537,Z2375,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1796,(R Z2699 u124 124)⟩,⟨⟨Z346,Z4082,Z346,Z346⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2980 121)⟩,⟨Z547,Z1340,Z2250,Z3467⟩,⟨Z743,(R (R Z1578 u27 27) u63 63),Z2418,Z3776⟩⟩,⟨⟨⟨Z141,(R Z4018 u27 27),Z141,Z141⟩,Z968,(R (R Z1843 u44 44) u52 52),Z2796⟩,⟨⟨(R u1 Z411 1),(R Z4107 u51 51),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1170 85),Z2042,(R Z3208 u128 128)⟩,⟨(R (R Z590 u28 28) u44 44),Z1426,(R u101 Z2310 101),Z3550⟩,⟨Z775,Z1599,(R Z2457 u44 44),Z3881⟩⟩,⟨⟨⟨Z183,(R Z4043 u51 51),Z183,Z183⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1890 101),Z2852⟩,⟨⟨Z472,(R Z4128 u43 43),Z472,Z472⟩,Z1220,(R u121 Z2096 121),(R u64 (R u60 Z3281 60) 64)⟩,⟨(R Z643 u5 5),(R u85 Z1488 85),Z2354,Z3635⟩,⟨Z791,(R Z1656 u128 128),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z821,Z1754,Z2674⟩,⟨⟨(R Z298 u69 69),Z4067,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u121 Z2933 121)⟩,⟨⟨Z509,Z4158,Z509,Z509⟩,(R (R Z1314 u28 28) u58 58),Z2166,Z3395⟩,⟨Z709,Z1541,Z2380,Z3712⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,Z1801,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4087,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1128,(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨Z554,Z1379,Z2256,Z3509⟩,⟨Z749,Z1584,Z2425,Z3810⟩⟩,⟨⟨⟨Z159,(R Z4024 u43 43),Z159,Z159⟩,Z972,Z1860,Z2802⟩,⟨⟨(R u65 Z440 65),(R Z4114 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,Z2048,Z3257⟩,⟨Z601,Z1434,(R u101 Z2322 101),Z3570⟩,⟨Z779,Z1633,Z2470,Z3900⟩⟩,⟨⟨⟨Z190,(R Z4050 u27 27),Z190,Z190⟩,Z1030,(R u101 Z1895 101),Z2858⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,Z1224,(R u121 Z2109 121),Z3318⟩,⟨Z651,Z1500,Z2361,Z3645⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2573,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3957,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,Z1759,Z2680⟩,⟨⟨Z318,Z4071,Z318,Z318⟩,(R u21 Z1079 21),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1328,Z2203,Z3434⟩,⟨Z719,Z1545,(R (R Z2408 u43 43) u63 63),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3997 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z930 u81 81),Z1811,Z2770⟩,⟨⟨Z379,Z4095,Z379,Z379⟩,(R u21 Z1132 21),Z2009,(R u121 Z3150 121)⟩,⟨Z558,(R Z1390 u123 123),Z2264,Z3517⟩,⟨Z755,Z1588,Z2432,Z3817⟩⟩,⟨⟨⟨Z175,Z4032,Z175,Z175⟩,(R Z983 u81 81),Z1868,Z2838⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1206,Z2052,(R Z3261 u128 128)⟩,⟨Z612,(R Z1446 u124 124),Z2333,Z3604⟩,⟨Z783,Z1640,(R Z2484 u128 128),Z3906⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4054 u27 27),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1038,(R u37 Z1906 37),Z2888⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,Z1228,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3324⟩,⟨(R Z665 u69 69),Z1522,Z2367,Z3658⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),Z2589,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3966,(R u65 Z67 65),(R u65 Z67 65)⟩,Z898,Z1763,Z2692⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,(R u85 Z1105 85),(R u37 Z1962 37),(R (R u121 Z2945 121) u123 123)⟩,⟨Z543,Z1336,(R Z2219 u123 123),Z3445⟩,⟨Z723,Z1551,Z2414,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z934 u81 81),Z1818,Z2792⟩,⟨⟨Z403,(R Z4101 u63 63),Z403,Z403⟩,(R u85 Z1166 85),Z2029,Z3193⟩,⟨Z567,Z1421,(R u37 Z2285 37),Z3525⟩,⟨Z767,Z1595,(R u64 Z2443 64),Z3861⟩⟩,⟨⟨⟨Z179,Z4037,Z179,Z179⟩,Z989,(R u37 Z1875 37),Z2842⟩,⟨⟨Z460,(R Z4124 u43 43),Z460,Z460⟩,Z1216,Z2056,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z616,(R u85 Z1478 85),Z2342,Z3613⟩,⟨Z787,Z1649,(R u121 Z2516 121),Z3914⟩⟩,⟨⟨⟨Z287,(R (R Z4058 u27 27) u51 51),Z287,Z287⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R Z2906 u128 128)⟩,⟨⟨Z501,Z4144,Z501,Z501⟩,(R u121 Z1271 121),Z2152,Z3339⟩,⟨(R Z670 u69 69),Z1530,Z2371,Z3665⟩,⟨Z813,Z1729,Z2627,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3945 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z818,Z1751,(R Z2644 u123 123)⟩,⟨⟨(R Z295 u69 69),(R (R Z4064 u27 27) u63 63),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R Z2911 u128 128)⟩,⟨⟨Z506,(R (R Z4153 u51 51) u63 63),Z506,Z506⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2161,Z3382⟩,⟨Z700,Z1538,Z2376,Z3690⟩⟩,⟨⟨⟨Z87,(R Z3974 u51 51),Z87,Z87⟩,Z923,Z1797,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z347 u69 69),(R Z4083 u43 43),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u121 Z2981 121)⟩,⟨Z548,Z1372,Z2251,Z3498⟩,⟨Z746,Z1580,Z2420,Z3780⟩⟩,⟨⟨⟨Z149,Z4019,Z149,Z149⟩,Z969,(R (R Z1844 u44 44) u52 52),Z2797⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4110,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1171 85),Z2043,Z3209⟩,⟨(R (R Z591 u28 28) u44 44),Z1428,(R u101 Z2311 101),Z3564⟩,⟨Z776,Z1600,Z2463,Z3895⟩⟩,⟨⟨⟨Z184,Z4046,Z184,Z184⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1891 101),Z2853⟩,⟨⟨Z474,(R Z4129 u43 43),Z474,Z474⟩,Z1221,(R u121 Z2100 121),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z645,(R u85 Z1490 85),Z2356,Z3639⟩,⟨Z792,(R Z1657 u128 128),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3951 u43 43),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z822,Z1755,Z2676⟩,⟨⟨Z305,Z4068,Z305,Z305⟩,Z1076,(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨⟨Z510,Z4159,Z510,Z510⟩,Z1319,Z2167,Z3403⟩,⟨Z710,Z1542,Z2382,Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3980 u63 63),(R u1 Z104 1),(R u1 Z104 1)⟩,Z927,Z1808,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,Z1129,(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨Z555,Z1381,Z2258,Z3512⟩,⟨Z751,Z1585,Z2427,Z3811⟩⟩,⟨⟨⟨Z160,Z4025,Z160,Z160⟩,Z979,Z1865,Z2803⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1194,Z2049,(R (R Z3258 u123 123) u128 128)⟩,⟨Z604,Z1437,Z2325,Z3595⟩,⟨Z780,Z1634,Z2474,(R Z3902 u27 27)⟩⟩,⟨⟨⟨Z192,(R Z4051 u27 27),Z192,Z192⟩,Z1035,(R u101 Z1898 101),Z2859⟩,⟨⟨Z489,(R Z4134 u51 51),Z489,Z489⟩,Z1225,Z2112,Z3319⟩,⟨Z654,Z1507,Z2362,Z3651⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),Z2583,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z836 1) 21),Z1760,Z2683⟩,⟨⟨(R Z323 u5 5),(R Z4072 u51 51),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1080 21),Z1957,(R u121 Z2942 121)⟩,⟨⟨Z517,(R Z4164 u63 63),Z517,Z517⟩,Z1329,Z2205,Z3436⟩,⟨Z720,Z1546,Z2409,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z931 u81 81),Z1813,Z2777⟩,⟨⟨Z396,Z4096,Z396,Z396⟩,(R u85 Z1156 85),Z2011,Z3155⟩,⟨Z559,(R Z1391 u123 123),Z2267,Z3521⟩,⟨Z757,Z1589,Z2434,Z3823⟩⟩,⟨⟨⟨Z176,(R Z4033 u63 63),Z176,Z176⟩,(R Z984 u81 81),Z1869,Z2839⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2053,(R (R Z3262 u123 123) u128 128)⟩,⟨Z613,(R u21 Z1461 21),Z2335,Z3606⟩,⟨Z784,Z1643,(R Z2485 u128 128),(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4055 u27 27) u43 43),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1039,(R u37 Z1908 37),Z2889⟩,⟨⟨Z496,(R Z4140 u63 63),Z496,Z496⟩,Z1231,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3325⟩,⟨(R Z666 u69 69),Z1526,Z2368,Z3660⟩,⟨Z807,Z1712,Z2591,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3968,(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,Z1765,(R Z2694 u124 124)⟩,⟨⟨Z335,Z4077,Z335,Z335⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R u121 Z2977 121)⟩,⟨Z544,Z1337,(R Z2220 u123 123),Z3452⟩,⟨Z724,Z1553,Z2415,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1831,Z2793⟩,⟨⟨Z404,(R Z4102 u63 63),Z404,Z404⟩,(R u85 Z1167 85),Z2030,(R Z3205 u128 128)⟩,⟨(R Z586 u28 28),Z1422,(R u37 Z2291 37),Z3545⟩,⟨Z772,Z1596,(R u64 Z2445 64),Z3866⟩⟩,⟨⟨⟨Z180,Z4039,Z180,Z180⟩,Z990,(R u37 Z1879 37),Z2849⟩,⟨⟨Z463,(R Z4125 u43 43),Z463,Z463⟩,Z1217,Z2057,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z617,(R u85 Z1481 85),Z2344,Z3620⟩,⟨Z788,Z1653,(R Z2537 u81 81),Z3916⟩⟩,⟨⟨⟨Z288,(R Z4059 u27 27),Z288,Z288⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R Z2907 u128 128)⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,(R u121 Z1274 121),Z2154,Z3340⟩,⟨Z671,Z1532,Z2372,Z3666⟩,⟨Z814,Z1732,Z2630,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
