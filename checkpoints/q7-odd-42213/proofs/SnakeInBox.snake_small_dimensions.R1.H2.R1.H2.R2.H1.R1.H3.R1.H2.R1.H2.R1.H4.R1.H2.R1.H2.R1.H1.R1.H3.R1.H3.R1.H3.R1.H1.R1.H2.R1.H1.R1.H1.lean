import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2722622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250817) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 126458199326806) (lf 12148121765) (lf 12148121765)) (lf 106115557105825) (lf 9003074085041039229124)) (node (node (lf 95117487743109) (lf 3522875) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 6241787981) (lf 139104396091621)) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (lf 1098981675319459988) (lf 1728595) (lf 1007699)) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472885) (lf 1826911) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3391749) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 136354877866086) (lf 11745419399) (lf 11745419399)) (lf 125358017413317) (lf 8781695141208057757862)) (node (node (lf 927837190414786694) (lf 3195211) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 1695823) (lf 69826572574799)) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220062870) (lf 122609976533143) (lf 2056403)) (node (node (lf 87421577519247) (lf 123155906297886) (lf 87421577519247) (lf 87421577519247)) (lf 69823350956091) (lf 123710025195679) (lf 14020088513050675216444))) (node (node (node (lf 10134560903) (lf 3522845) (lf 10134560903) (lf 10134560903)) (lf 1044931881714614408) (lf 127008023109831) (lf 13282196226605860028488)) (node (node (lf 14161191059) (lf 3211615) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 16040845519) (lf 1144046262788145326)) (node (node (lf 720660063086346376) (lf 83572547584016) (lf 720660063086346376) (lf 720660063086346376)) (lf 94905178124558541550665754) (lf 8120967193) (lf 16980549861)) (node (node (lf 53328528777233) (lf 136351656640566) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117051) (lf 9371954918371161129118) (lf 69826438225983))) (node (node (node (lf 10268778631) (lf 3260715) (lf 10268778631) (lf 10268778631)) (lf 7315234853) (lf 128106595147913) (lf 15638241481)) (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 132505178595529) (lf 141303419347121)) (node (node (lf 120409073885339) (lf 98966247473176) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311925) (lf 68725987057741) (lf 16712130775)) (node (node (lf 123705863938201) (lf 125357748158536) (lf 123705863938201) (lf 123705863938201)) (lf 9371806279240076607646) (lf 1153045214564843680) (lf 141304359002353)))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 125359358771296) (lf 15369412773) (lf 15369412773)) (lf 1153027620231151792) (lf 9003074085041038983332)) (node (node (lf 918828891648401540) (lf 3440961) (lf 918828891648401540) (lf 918828891648401540)) (lf 91277957943850287122137102) (lf 7315628109) (lf 139104396091565)) (node (node (lf 87421443301523) (lf 3539313) (lf 87421443301523) (lf 87421443301523)) (lf 93694038668630720082395158) (lf 14430134419) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 123155772080156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103915996946589) (lf 69825498701903) (lf 8523833435))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 138554572243056) (lf 15503515783) (lf 15503515783)) (lf 56630151028807) (lf 1908841)) (node (node (lf 114910844690577) (lf 3211601) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446957) (lf 6375989319) (lf 13503521126143398363182)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136309) (lf 1108007568553951382) (lf 1728691)) (node (node (lf 8191210140627843104918) (lf 136350046027806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356146207) (lf 140202833862863) (lf 139105067049149))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 1035941177416278150) (lf 15638257893)) (node (node (lf 7748434236364146507923) (lf 3342687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686353) (lf 62128917192783) (lf 62129856913457)) (node (node (lf 87971199107208) (lf 105562780467216) (lf 87971199107208) (lf 87971199107208)) (lf 12819325083) (lf 1794139) (lf 8523817079)) (node (node (lf 53330676293649) (lf 1572928) (lf 53330676293649) (lf 53330676293649)) (lf 106115691307167) (lf 6510338141) (lf 14093884496544365527102))) (node (node (node (lf 9731907717) (lf 3178801) (lf 9731907717) (lf 9731907717)) (lf 15906250925) (lf 1044945627757707400) (lf 16712016073)) (node (node (lf 810733705035423890) (lf 3539303) (lf 810733705035423890) (lf 810733705035423890)) (lf 33538661720085) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 1245208) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 12839366271999406604316) (lf 17114783927)) (node (node (lf 106113677861009) (lf 138551887888456) (lf 106113677861009) (lf 106113677861009)) (lf 35738356228145) (lf 194620404039779) (lf 141304358969569)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (lf 1153027620096835744) (lf 108203214782563847118798886)) (node (node (lf 43432789811215) (lf 3547567) (lf 43432789811215) (lf 43432789811215)) (lf 16040468655) (lf 14027432077) (lf 139104127393965)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730989123407757334) (lf 6376054807) (lf 2007267)) (node (node (lf 86441664369572614550798358) (lf 136349911810076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 69825364451359) (lf 16980598971))) (node (node (node (lf 7231862348606289805445) (lf 3178773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 139654889193596) (lf 11879637157) (lf 11879637157)) (lf 56630687883271) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 3359063) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460911) (lf 7449731087) (lf 140203907735759)) (node (node (lf 18143619768341) (lf 3539325) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 6510272585) (lf 8121131109)) (node (node (lf 35736342749213) (lf 105565330604086) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705591) (lf 122610245099679) (lf 139104127525053))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 4899528773) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 50029859676187) (lf 123154966773776) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 14967087323) (lf 8523800679)) (node (node (lf 123705863954589) (lf 126456722931776) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866551) (lf 12986944728738600452128) (lf 141304358756543))) (node (node (node (lf 13490004101) (lf 3506485) (lf 13490004101) (lf 13490004101)) (lf 15906218125) (lf 745549) (lf 62129722662989)) (node (node (lf 30238247673875) (lf 3309933) (lf 30238247673875) (lf 30238247673875)) (lf 93091568007182266614972436) (lf 123709085556881) (lf 974965)) (node (node (lf 51129237069845) (lf 126454038577176) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187765) (lf 139103322218701) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 1867876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238779568176) (lf 59930430971941) (lf 141304358772929)))) (node (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137479) (lf 136354743648356) (lf 56628540137479) (lf 56628540137479)) (lf 1459208065542299652) (lf 131407277777095)) (node (node (lf 96217938927759) (lf 3211591) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 15906611405) (lf 1957999)) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 52232641372183) (lf 2023651)) (node (node (lf 105014166282395) (lf 105563719991326) (lf 105014166282395) (lf 105014166282395)) (lf 9298023808193998979228) (lf 105784551419033653416149022) (lf 2072701))) (node (node (node (lf 4764852231) (lf 3490073) (lf 4764852231) (lf 4764852231)) (lf 15637717129) (lf 113812943986823) (lf 62129454227529)) (node (node (lf 1812111379) (lf 3227993) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 14027448463) (lf 140203773452463)) (node (node (lf 84626873552489231146975240) (lf 3441023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1531963) (lf 5839069209) (lf 7852564533)) (node (node (lf 53328528793617) (lf 123157516910646) (lf 53328528793617) (lf 53328528793617)) (lf 69823216607263) (lf 140202699579551) (lf 9445872513899808129212))) (node (node (node (lf 40133315338245) (lf 3309863) (lf 40133315338245) (lf 40133315338245)) (lf 4094042157) (lf 114912455614661) (lf 132506789388489)) (node (node (lf 86321931657363) (lf 3391845) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 102815008792731) (lf 136349106503696) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 1810525) (lf 7986798647)) (node (node (lf 123705863954577) (lf 139650862661696) (lf 123705863954577) (lf 123705863954577)) (lf 140200551833759) (lf 1153045214564942032) (lf 9445881521099197104318))) (node (node (node (lf 13490135177) (lf 3424567) (lf 13490135177) (lf 13490135177)) (lf 3288719375) (lf 1794255) (lf 68726792429645)) (node (node (lf 30238650327059) (lf 3244399) (lf 30238650327059) (lf 30238650327059)) (lf 1098981675319574692) (lf 132506252353681) (lf 1007735)) (node (node (lf 85837127663781805736280084) (lf 139648178307096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 1008927827197264028) (lf 140754200477940)) (node (node (lf 55528894341157) (lf 2064508) (lf 55528894341157) (lf 55528894341157)) (lf 11806208974138999439392) (lf 107598678076773038304034852) (lf 141304224686305))))) (node (node (node (node (node (lf 155653) (lf 141303956119745) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 131955757547606) (lf 11611185285) (lf 11611185285)) (lf 141300197728417) (lf 9003074085041039229092)) (node (node (lf 95118293082253) (lf 3211583) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 7315529805) (lf 132507057823949)) (node (node (lf 47832446984199) (lf 3441009) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 6107619411) (lf 1007667)) (node (node (lf 103914654638221) (lf 109961632350236) (lf 103914654638221) (lf 103914654638221)) (lf 106115557073053) (lf 69825498701915) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 138553901154406) (lf 15503581351) (lf 15503581351)) (lf 112163609419908) (lf 9076843046387410583718)) (node (node (lf 927837191354310790) (lf 3244363) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622097) (lf 5436465223) (lf 69826572574767)) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (lf 9076653868811560468630) (lf 135804653068439) (lf 2056371)) (node (node (lf 122606218076311) (lf 125354929586206) (lf 122606218076311) (lf 122606218076311)) (lf 35738356211759) (lf 123710025162959) (lf 14020088513050138345532))) (node (node (node (lf 11208302727) (lf 3359007) (lf 11208302727) (lf 11208302727)) (lf 127554490237064) (lf 118211393151111) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 16040714383) (lf 1144045712428351662)) (node (node (lf 720660063086346376) (lf 85771570872336) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819341499) (lf 8120770585) (lf 16980549813)) (node (node (lf 53330676293661) (lf 138550679928886) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 9371954918370892693662) (lf 14093884496544902529118))) (node (node (node (lf 110511187370119) (lf 3309867) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 1044949476249747652) (lf 136905372803273)) (node (node (lf 99516071190661) (lf 3408231) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 114912858284177) (lf 132507057660081)) (node (node (lf 120407194820755) (lf 100065759117336) (lf 120407194820755) (lf 120407194820755)) (lf 35738221912093) (lf 53332555702301) (lf 16712130743)) (node (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 1153045214430625952) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 9482770506746634698944) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 126458870415456) (lf 15369281669) (lf 15369281669)) (lf 1153027620231151776) (lf 1892455)) (node (node (lf 918828892453732493) (lf 3473729) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 14027432133) (lf 132507057627309)) (node (node (lf 100615582834835) (lf 3359091) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407855654) (lf 14698569875) (lf 111830139851395718072385586)) (node (node (lf 8117414155484147122316) (lf 125354795368476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 53332689936415) (lf 8523833403))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 139654083887216) (lf 127005875364007) (lf 127005875364007)) (lf 56630687899719) (lf 62129454243941)) (node (node (lf 6493974569610265067656) (lf 3342673) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672337) (lf 7449731143) (lf 140203907735783)) (node (node (lf 7895918115861830975622) (lf 3441021) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 1108003719927611542) (lf 9224480056518695862450)) (node (node (lf 8191210140627843072142) (lf 138549069316126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823350956079) (lf 123710025097375) (lf 141304224653501))) (node (node (node (lf 11208417415) (lf 3522847) (lf 11208417415) (lf 11208417415)) (lf 163831125229612) (lf 1035945575865442438) (lf 136905372803303)) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 62127843434513) (lf 62129722695729)) (node (node (lf 87971199090824) (lf 109960827043856) (lf 87971199090824) (lf 87971199090824)) (lf 16845889723) (lf 6376104027) (lf 8121147495)) (node (node (lf 88521357631641) (lf 117660629778496) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117039) (lf 53332690051153) (lf 14093884494345342271550))) (node (node (node (lf 110510650499205) (lf 3375413) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 1044949476249747592) (lf 9150666052579048063176)) (node (node (lf 810733704834072708) (lf 3178857) (lf 810733704834072708) (lf 810733704834072708)) (lf 93089501971846011145191444) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 117657945423896) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810925) (lf 139103322218715) (lf 16577781975)) (node (node (lf 123705863905425) (lf 139651399532616) (lf 123705863905425) (lf 123705863905425)) (lf 35738356162593) (lf 15504023779) (lf 141304358969537)))) (node (node (node (node (lf 4630585349) (lf 3227907) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 139653010145376) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1613893) (lf 108202919607636519910162470)) (node (node (lf 9961593105863934074886) (lf 3178821) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 14832738501) (lf 1080994217999302828)) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 5839052823) (lf 2007251)) (node (node (lf 86441664369572614550798350) (lf 138548935098396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9298023808194401697948) (lf 69825364418639) (lf 17114816731))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (lf 15637733541) (lf 12027664488512367419398) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 3424599) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 14027448519) (lf 140203907735727)) (node (node (lf 1677910037) (lf 3359103) (lf 1677910037) (lf 1677910037)) (lf 66524816023605) (lf 8120967255) (lf 8121131061)) (node (node (lf 53328528793629) (lf 109963377180726) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705567) (lf 140202699612319) (lf 9445872513900345131228))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (lf 12483674284) (lf 5436416071) (lf 16712016103)) (node (node (lf 29138736029701) (lf 3514795) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 53331750395921) (lf 13577312605488242360368)) (node (node (lf 32437673615379) (lf 125353990062096) (lf 32437673615379) (lf 32437673615379)) (lf 35738222026781) (lf 14967070931) (lf 8523800663)) (node (node (lf 88521357598865) (lf 131954281152576) (lf 88521357598865) (lf 88521357598865)) (lf 140200551866527) (lf 123710025212065) (lf 9445881521099734106334))) (node (node (node (lf 10268844169) (lf 3522869) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 181425459019852) (lf 62129722662957)) (node (node (lf 30238650343447) (lf 3342701) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025196665124454420) (lf 132506252353737) (lf 1007733)) (node (node (lf 51131384569883) (lf 131951596797976) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187741) (lf 123709890863261) (lf 13872496543863466164280)) (node (node (lf 8264866511433774596240) (lf 1884262) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238779568160) (lf 107598678076773038304280644) (lf 141304224751857)))) (node (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 1324087980348203014) (lf 138553766936676) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 125907840344261) (lf 128108608413863)) (node (node (lf 113810124972175) (lf 3227975) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 14832738445) (lf 69826572574823)) (node (node (lf 100615985488019) (lf 3473785) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161190) (lf 103367511432038389123694614) (lf 2023635)) (node (node (lf 105014166282391) (lf 109961766567966) (lf 105014166282391) (lf 105014166282391)) (lf 1564735) (lf 105785658223678075989245982) (lf 68726792364093))) (node (node (node (lf 2617434119) (lf 3522841) (lf 2617434119) (lf 2617434119)) (lf 15637815433) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 10134659219) (lf 3277145) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 14966972615) (lf 140203773255855)) (node (node (lf 88520954929301) (lf 3473791) (lf 88520954929301) (lf 88520954929301)) (lf 4228358203) (lf 8120885273) (lf 16980582645)) (node (node (lf 53330676293663) (lf 125356540198966) (lf 53330676293663) (lf 53330676293663)) (lf 96111964126363120197550110) (lf 140202699514015) (lf 9335178535360133824700))) (node (node (node (lf 84122371432583) (lf 3162411) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 110514274869385) (lf 16175145189)) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 62128917192721) (lf 141303419363537)) (node (node (lf 120407194837147) (lf 139647641436176) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 68725987057755) (lf 7986667575)) (node (node (lf 123708011454623) (lf 1638472) (lf 123708011454623) (lf 123708011454623)) (lf 140200551768223) (lf 1013431976714698912) (lf 9445881518900173848766))) (node (node (node (lf 7379382255801213173892) (lf 3506487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 14631420108) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 1098981675319574676) (lf 8265082710607389065360) (lf 974931)) (node (node (lf 85837127663781805736230924) (lf 86871887822876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100906021021) (lf 1135030266232520860) (lf 136905708437736)) (node (node (lf 55528894275589) (lf 2080894) (lf 55528894275589) (lf 55528894275589)) (lf 106115691421857) (lf 130307766132933) (lf 141304224686273))))) (node (node (node (node (node (lf 155655) (lf 141303419248833) (lf 155655) (lf 155655)) (node (lf 15369347237) (lf 136353804124246) (lf 15369347237) (lf 15369347237)) (lf 141300197630113) (lf 8707908163813707907236)) (node (node (lf 112710479126669) (lf 3375425) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 6241755205) (lf 132507057823917)) (node (node (lf 84023517438318590189256710) (lf 3457393) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772698647) (lf 1522266157846519826) (lf 811091)) (node (node (lf 6936696433977169445004) (lf 1277980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472877) (lf 69825498701911) (lf 8389615707))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 139653412798566) (lf 12282290311) (lf 12282290311)) (lf 125358017388676) (lf 9076870068535266164902)) (node (node (lf 82208726765350394861289480) (lf 3293515) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62126769446959) (lf 6376005711) (lf 69826438291535)) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 1108007568553951430) (lf 1859795)) (node (node (lf 7010483411371519295630) (lf 126454441230366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211743) (lf 140202833862871) (lf 14020088509751603462204))) (node (node (node (lf 13355786375) (lf 3408159) (lf 13355786375) (lf 13355786375)) (lf 127555161342088) (lf 127008023044231) (lf 136904835916005)) (node (node (lf 12013723795) (lf 3293535) (lf 12013723795) (lf 12013723795)) (lf 12953460881) (lf 8781650092566125265038) (lf 1974385)) (node (node (lf 87971199107220) (lf 86871082516496) (lf 87971199107220) (lf 87971199107220)) (lf 12685107355) (lf 1549291054145536024) (lf 16443547829)) (node (node (lf 35736342700049) (lf 139650191573046) (lf 35736342700049) (lf 35736342700049)) (lf 106115691372703) (lf 9371950412022486253726) (lf 14093884496544902529086))) (node (node (node (lf 13490004103) (lf 3326251) (lf 13490004103) (lf 13490004103)) (lf 11879686309) (lf 936859236700815496) (lf 16712081641)) (node (node (lf 99516339626117) (lf 3424615) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 132506252353743) (lf 9445818464107210014928)) (node (node (lf 120409073901723) (lf 105563317338136) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311917) (lf 68725987057693) (lf 17114783975)) (node (node (lf 123705863938193) (lf 131954818023496) (lf 123705863938193) (lf 123705863938193)) (lf 35738356260921) (lf 1859683) (lf 141304359002305)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 131956428636256) (lf 99517413499013) (lf 99517413499013)) (lf 9445602264933595480224) (lf 61029942616103)) (node (node (lf 918828892453707908) (lf 3506497) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 14832771277) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 3391859) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855638) (lf 1761367) (lf 2023669)) (node (node (lf 8117414157133615890572) (lf 126454307012636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 69825498701855) (lf 17114833147))) (node (node (node (lf 13221666949) (lf 3293455) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 138555109113976) (lf 127005875298439) (lf 127005875298439)) (lf 56630687948871) (lf 66527500755045)) (node (node (lf 7674566190327676371080) (lf 3227987) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 5302181903) (lf 132507192058063)) (node (node (lf 7896026205551422750854) (lf 3473789) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023607) (lf 1108007568553853078) (lf 2007157)) (node (node (lf 1318945) (lf 139648580960286) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 140202833862815) (lf 141304224522429))) (node (node (node (lf 13355901063) (lf 3178789) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 1646665) (lf 132506789404873)) (node (node (lf 29138736029715) (lf 3408225) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 53331750395977) (lf 13577312605488510992464)) (node (node (lf 1269787) (lf 1179664) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 6376087635) (lf 8121147479)) (node (node (lf 88521357631633) (lf 123158187999296) (lf 88521357631633) (lf 88521357631633)) (lf 140200686117023) (lf 6510321745) (lf 141304358887647))) (node (node (node (lf 10268778629) (lf 3391797) (lf 10268778629) (lf 10268778629)) (lf 15906218149) (lf 1044949476249731208) (lf 1941613)) (node (node (lf 810733705035423876) (lf 3260777) (lf 810733705035423876) (lf 810733705035423876)) (lf 93091568025198314593337380) (lf 114912724066449) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 123709890977949) (lf 16577781943)) (node (node (lf 123708011454617) (lf 1753174) (lf 123708011454617) (lf 123708011454617)) (lf 35738222010417) (lf 15436906723) (lf 141304358904033)))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 108203214755541699262988326)) (node (node (lf 9961593105864873598982) (lf 3293509) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 15906480325) (lf 1135039063399170220)) (node (node (lf 100615582834823) (lf 3408249) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 52232641470535) (lf 2007219)) (node (node (lf 86441664369572614550765582) (lf 139648446742556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298023808194401632412) (lf 69825364418591) (lf 17114816699))) (node (node (node (lf 1543626759) (lf 3293463) (lf 1543626759) (lf 1543626759)) (lf 15637815463) (lf 118211393167559) (lf 66527500755017)) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 14966989007) (lf 132507191861423)) (node (node (lf 1677910025) (lf 3383707) (lf 1677910025) (lf 1677910025)) (lf 66524279119897) (lf 6510272537) (lf 8389566565)) (node (node (lf 35736342749209) (lf 1490998) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 140202699579599) (lf 9445872513900345131196))) (node (node (node (lf 13745036271623) (lf 3211559) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 5436416069) (lf 15638257865)) (node (node (lf 29139004465157) (lf 3342691) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 10404369013426366930962) (lf 126453501706256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311931) (lf 14967070875) (lf 8523800631)) (node (node (lf 106113677910169) (lf 136352327729216) (lf 106113677910169) (lf 106113677910169)) (lf 105015642808479) (lf 141302345490641) (lf 9445881521099734106302))) (node (node (node (lf 110511187435657) (lf 3359031) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 1695949) (lf 68727060930637)) (node (node (lf 30238247673863) (lf 3162479) (lf 30238247673863) (lf 30238247673863)) (lf 93091568025198314593222676) (lf 123709085524113) (lf 958563)) (node (node (lf 51129505521685) (lf 136349643374616) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472891) (lf 139103322218653) (lf 1153058410315284712)) (node (node (lf 8265006124671624773776) (lf 1966192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208975238779502624) (lf 107598678076773038304280612) (lf 141304224751841)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3326211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1324114368627269638) (lf 139653278580836) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 112713432342661) (lf 9076870068535266394310)) (node (node (lf 783713206245908614) (lf 3293511) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040452239) (lf 15906480269) (lf 62129856897103)) (node (node (lf 118208171532435) (lf 3506553) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220161174) (lf 122609976631495) (lf 2023603)) (node (node (lf 122606352326807) (lf 1294366) (lf 122606352326807) (lf 122606352326807)) (lf 35738356244535) (lf 123710025195735) (lf 14020088513050675347548))) (node (node (node (lf 4764917767) (lf 3162395) (lf 4764917767) (lf 4764917767)) (lf 96768164659336) (lf 118210990497927) (lf 66528037642313)) (node (node (lf 10403094675) (lf 3342681) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 16040714439) (lf 1144046262788341966)) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (lf 4094124083) (lf 8120967241) (lf 16712114405)) (node (node (lf 35736342732825) (lf 126456051843126) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405495) (lf 8265145767599913156766) (lf 9445872510601273245884))) (node (node (node (lf 9731907719) (lf 3195179) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 128107132035271) (lf 136904835899593)) (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 101553310987325458780586000) (lf 141303419363505)) (node (node (lf 102814874558611) (lf 85772107743256) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 53332555816989) (lf 17114800375)) (node (node (lf 88521223381137) (lf 117661166649416) (lf 88521223381137) (lf 88521223381137)) (lf 7084410014100092207262) (lf 1153045214564941984) (lf 9408965512754617893054))) (node (node (node (lf 15944059559941) (lf 3522871) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 1679437) (lf 13429734148748914294828)) (node (node (lf 30238650327047) (lf 3342703) (lf 30238650327047) (lf 30238650327047)) (lf 1098977826827436180) (lf 8855378520966094717072) (lf 974899)) (node (node (lf 88521223397525) (lf 98966515908636) (lf 88521223397525) (lf 88521223397525)) (lf 106115557138605) (lf 1135028616763637916) (lf 140754200477928)) (node (node (lf 1315079681447600132) (lf 123159664394326) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 106115691323553) (lf 130307766132901) (lf 141304224555201))))) (node (node (node (node (node (lf 141838207991812) (lf 9482770506747171700960) (lf 141838207991812) (lf 141838207991812)) (node (lf 12148056197) (lf 138552827412566) (lf 12148056197) (lf 12148056197)) (lf 869299194305052832) (lf 9003056068993060733092)) (node (node (lf 112710479093893) (lf 3408193) (lf 112710479093893) (lf 112710479093893)) (lf 7449468943) (lf 7315497029) (lf 139104396091597)) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 14698602707) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 117658213859356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472861) (lf 53332690001951) (lf 8389615675))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 136355548954736) (lf 15503646887) (lf 15503646887)) (lf 1630279) (lf 9076870067985174806694)) (node (node (lf 114909770817679) (lf 3342667) (lf 114909770817679) (lf 114909770817679)) (lf 62125695688721) (lf 7449747535) (lf 69826438291503)) (node (node (lf 118209782145159) (lf 3391869) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 999917328870719638) (lf 1859763)) (node (node (lf 8191075032088930599054) (lf 131951999451166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823350956087) (lf 123710025162911) (lf 139105067180221))) (node (node (node (lf 11208351879) (lf 3440927) (lf 11208351879) (lf 11208351879)) (lf 127555161325704) (lf 963883583378350214) (lf 128108608659657)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (lf 16174817457) (lf 1712209) (lf 62129856946225)) (node (node (lf 84122707067016) (lf 100065222246416) (lf 84122707067016) (lf 84122707067016)) (lf 16845873339) (lf 1549304248285069336) (lf 2023543)) (node (node (lf 53330676293657) (lf 109964048269376) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117047) (lf 1843297) (lf 14093884496544902398014))) (node (node (node (lf 84122371432581) (lf 3457327) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 8560226109437932765320) (lf 16175145161)) (node (node (lf 702645114753925252) (lf 3457383) (lf 702645114753925252) (lf 702645114753925252)) (lf 31339638464533) (lf 123709085573265) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 109961363914776) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 68725718491165) (lf 17114783959)) (node (node (lf 123708011454621) (lf 136352864600136) (lf 123708011454621) (lf 123708011454621)) (lf 35738356260913) (lf 6913040483) (lf 141304358969585)))) (node (node (node (node (lf 9798992004) (lf 3187075) (lf 9798992004) (lf 9798992004)) (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620231053472) (lf 108203214782563847118798918)) (node (node (lf 25840603766799) (lf 3522881) (lf 25840603766799) (lf 25840603766799)) (lf 11879702671) (lf 15906513101) (lf 139104127590573)) (node (node (lf 87421443301511) (lf 3424627) (lf 87421443301511) (lf 87421443301511)) (lf 93696104703966975552176150) (lf 6376054855) (lf 2056437)) (node (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 69825364451415) (lf 16980599003))) (node (node (node (lf 13221798021) (lf 3522833) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 139654620758136) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56630151012359) (lf 57731273498697)) (node (node (lf 7674638247921714299016) (lf 3277139) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11216124826914795126800) (lf 7449862223) (lf 132507192058031)) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 9076798001593970114710) (lf 8389599349)) (node (node (lf 18144022470673) (lf 1474612) (lf 18144022470673) (lf 18144022470673)) (lf 34638576148511) (lf 140202699612375) (lf 139104664527037))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 44535120453701) (lf 16175145191)) (node (node (lf 29139004465171) (lf 3473761) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 62127843418185) (lf 13577312605488510992432)) (node (node (lf 32437673631771) (lf 117657408552976) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 6376087579) (lf 8121147447)) (node (node (lf 106113677910173) (lf 125357211287616) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 6510321697) (lf 141304358887615))) (node (node (node (lf 110511187370117) (lf 3424565) (lf 110511187370117) (lf 110511187370117)) (lf 15906349229) (lf 647245) (lf 68727060930661)) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 33537051025429) (lf 125354526933016) (lf 33537051025429) (lf 33537051025429)) (lf 68723570745373) (lf 139103053766813) (lf 16577650871)) (node (node (lf 123708011454609) (lf 1835104) (lf 123708011454609) (lf 123708011454609)) (lf 96716463925156082222497824) (lf 1876069) (lf 141304358904001)))) (node (node (node (node (lf 2483200005) (lf 3260675) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 131956697071716) (lf 56628540203047) (lf 56628540203047)) (lf 55530236715013) (lf 108203214782563847118569510)) (node (node (lf 87420906365063) (lf 3342661) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 13758931085) (lf 1135037413527748780)) (node (node (lf 118207768879239) (lf 3424633) (lf 118207768879239) (lf 118207768879239)) (lf 135802505322663) (lf 47834326425623) (lf 2056439)) (node (node (lf 88521357615255) (lf 100066161770526) (lf 88521357615255) (lf 88521357615255)) (lf 9298010295745849426076) (lf 69825364353055) (lf 16846119099))) (node (node (node (lf 2617368583) (lf 3375385) (lf 2617368583) (lf 2617368583)) (lf 15637733513) (lf 127007486189767) (lf 66528037642341)) (node (node (lf 1543675923) (lf 3211609) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 16040730831) (lf 140203773452495)) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (lf 66524816023577) (lf 8120885321) (lf 8389566517)) (node (node (lf 35736342749201) (lf 117659958689846) (lf 35736342749201) (lf 35736342749201)) (lf 69823216672799) (lf 122609976598687) (lf 9445872513900345000124))) (node (node (node (lf 13745036271621) (lf 3227943) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 7047094345) (lf 136905372803301)) (node (node (lf 10182728842672787832836) (lf 3375461) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691405331) (lf 53331750363153) (lf 132507192107241)) (node (node (lf 87421711769747) (lf 131951059927056) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 9224371956933029675162) (lf 7986798679)) (node (node (lf 123705863954585) (lf 138551351017536) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 141302345490593) (lf 9445881521099733975230))) (node (node (node (lf 13490069641) (lf 3408183) (lf 13490069641) (lf 13490069641)) (lf 4228259887) (lf 1794253) (lf 68727060930605)) (node (node (lf 47832447000599) (lf 3211631) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 132505178546321) (lf 958515)) (node (node (lf 51131384602653) (lf 138548666662936) (lf 51131384602653) (lf 51131384602653)) (lf 103916399665309) (lf 139103053652125) (lf 1153058410315284712)) (node (node (lf 1351717) (lf 2031736) (lf 1351717) (lf 1351717)) (lf 11806208975238511067168) (lf 107598678058756990325784612) (lf 141304224751809)))) (node (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 131956831289446) (lf 12282355879) (lf 12282355879)) (lf 125907571875973) (lf 9076870068535266394278)) (node (node (lf 927828394321764486) (lf 3162443) (lf 927828394321764486) (lf 927828394321764486)) (lf 8781505959783715618958) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 118209782145171) (lf 3539321) (lf 118209782145171) (lf 118209782145171)) (lf 1107986125593821334) (lf 118211661586583) (lf 2056419)) (node (node (lf 122608365609119) (lf 117658348077086) (lf 122608365609119) (lf 122608365609119)) (lf 35738356244511) (lf 140202833862875) (lf 14020088513050675347516))) (node (node (node (lf 4765048839) (lf 3244315) (lf 4765048839) (lf 4765048839)) (lf 127555161342116) (lf 127007083520135) (lf 13282196226605860044872)) (node (node (lf 12013707411) (lf 3178845) (lf 12013707411) (lf 12013707411)) (lf 16174686381) (lf 13893165199) (lf 1080995317645164718)) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (lf 8254890043) (lf 6510157849) (lf 16712114357)) (node (node (lf 35736342732817) (lf 131953610063926) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405471) (lf 9371954918371161194654) (lf 2089087))) (node (node (node (lf 110510650499207) (lf 3244331) (lf 110510650499207) (lf 110510650499207)) (lf 4094009381) (lf 114912455614601) (lf 16712016101)) (node (node (lf 86321931657349) (lf 3539301) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 123709085573321) (lf 132507057856721)) (node (node (lf 120407060603027) (lf 86871619387416) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977629) (lf 68725718605853) (lf 16712130791)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751483038) (lf 9445746397716005126304) (lf 141304359002361))) (node (node (node (lf 86321394720901) (lf 3391803) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 5436448837) (lf 13429788193594314162220)) (node (node (lf 47830836371463) (lf 3375473) (lf 47830836371463) (lf 47830836371463)) (lf 9002857884217955877012) (lf 8855446076609906966672) (lf 1007715)) (node (node (lf 103914654638235) (lf 100066027552796) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138589) (lf 1135030266232406172) (lf 140754200461544)) (node (node (lf 1315106069726666756) (lf 125358687682646) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 141300197744801) (lf 130307497435301) (lf 141303956250849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28ce0d883a507e5 0x27ba51ac53d13b5 0x28e64f68a378a66 0xc6618c871d0641) (w 0xbde17b87150601 0xc86072820d0712 0xbda51dc2d90639 0x1f1a51ec0e5040e)) (q (w 0x1d541db8a3f8f06 0xf041e582529483 0x1bec38087c68783 0x236649488d89487) (w 0x1d142124a459202 0x1ef438787b8948f 0x1d9c2da85248f73 0x22c649a88b08f7b))) (q (q (w 0x20dc524c93510e9 0x29362c68a409497 0x2334527c929124d 0x125c249818a94a3) (w 0x1814388860894a7 0x182642681fe8c0b 0x2956003880d101e 0x295e38e87270c3d)) (q (w 0x1f4a52cc69b0f89 0x59a52dc71b0e42 0xc320bec17d017a 0x297e3e38a5d8e06) (w 0x404530c2cf0619 0x29963c687b294c7 0x44c533c7670a51 0x14a43b5844894d3)))) (q (q (q (w 0x24d44994a6b8a4e 0x3a537c92514db 0x14b2538c109021e 0x10d4293c5270e36) (w 0x293c4804a738b46 0x29de366879d14eb 0x299253cc0d105dd 0x27c2532c73b0fbe)) (q (w 0x29ee4fa89f90d02 0x28b639f87431459 0x52253ec7170f65 0xf241294a7f83ae) (w 0x7540a443bf877e 0x2a062f3860e8793 0x2a0e49989351225 0x2a163c687e50f6d))) (q (q (w 0x1fd4334873b0efd 0x26a40ed89d4950f 0x24a44434a89941e 0x1dfc386877c9517) (w 0x2a3649188a08eff 0x2a3e0f681d51341 0x13cc2ec4a918292 0x2a563c687b69527)) (q (w 0x2a161c087431509 0x242e414890b0e15 0x1dfa54bc7f10bb9 0xf6c1294a998fbe) (w 0x2a7648c886e9537 0x273254fc6310da5 0x75c4cc4a919522 0x2a460a48a9103da))))) (q (q (q (q (w 0x21aa550c43d00a1 0x2a961858aa39492 0xc72553c6690efd 0x273a554c76907b2) (w 0x1802555c9c70cc2 0xca41784aad8cc2 0x20a446585d0955f 0x20a44354ab191c2)) (q (w 0x2ad621d86229567 0x21b2468c8d311a1 0x23442e84ab79516 0x10ec2954ab9927a) (w 0x2af63c187c29577 0x14a255fc73b0ef1 0x1e0c3e24ac18b4e 0x2b163c687b49587))) (q (q (w 0x1d9c2dc843d0a59 0x2b1e21e85268a5b 0x142564c3a70f8d 0x24d44424acb8452) (w 0x2b3e3f18a94959b 0x2492568c1df12f5 0x29244424ad3926a 0x2b5e331877e95ab)) (q (w 0x94a56cc71d05f5 0xf044fd4adb8576 0xa0c13f830a95bb 0x2b7e16384108507) (w 0x2aba570c4f30bc5 0xe6c1fb4aaf859e 0xbd437b82ea95c7 0xbd649a88fe85d7)))) (q (q (q (w 0x1d8c3bd4ae591c2 0x1ee2574c66915cf 0x206c41a4aeb8d02 0x20d639d89f69037) (w 0x26ba576ca7b0f71 0x1a6c54f4aef8e86 0x218c46388a495e3 0x1de2579c24b08e6)) (q (w 0x89418f4af58ec2 0x2be63b1877895ef 0x1dea57dc2dd05f5 0xb1c2044afd8cd2) (w 0x2c0621e800e95ff 0x1eda581c20105ed 0x2c1e3a18b058702 0x2c260ea83cd081d))) (q (q (w 0x2196125881f10c9 0x2a961948aa5155d 0x26144e481df0291 0x2c36389852a9617) (w 0x2c3e43689291229 0x2a96167874f1549 0xc62588c7690639 0xf042044b13844a)) (q (w 0xc7258ac3810402 0x1e441294b1785c2 0x29a62dc8a689633 0x261458dc0e1135d) (w 0x2c7e38a831e963b 0x2c86234848b08d5 0x21b2591c26504a5 0x1a1c3dc4b259252)))))) (q (q (q (q (q (w 0x14aa594c577164f 0xb840074b2b887a 0x89c3b68624965b 0x2cc61c682fa965f) (w 0x94a599c21f0631 0x2b3449943d187a2 0xfe259ac3f7159b 0x7b44e44b37956e)) (q (w 0x77c4e64b3993de 0x175c3db4b3b83c2 0x7840e589a0967b 0x2d0648c8916967f) (w 0x2d163b98b439112 0x16745634b4787ee 0x2d2e2d385269693 0x1f1a5a6c93511c1))) (q (q (w 0x1a043724b4f8f12 0x1c6c394831e96a3 0x2d563c7855696a7 0xc725abc0bd0349) (w 0x15c42ec4b5987fe 0x2d763b4831e96b7 0x1de2431c8630495 0x16b42f04b5f8eba)) (q (w 0xbd44994b6183ae 0x1a6c3e58a9f05eb 0x2d9617a87c496c7 0x2d9e32a82290489) (w 0x1bb25b4c4bd0d85 0x12543724b6b900a 0x10fc596831e96db 0x11ea5b7c2270eda)))) (q (q (q (w 0x178c25d85510926 0x57c2ab4b718bc2 0xafc377415f8a16 0x2dd638787d696e7) (w 0x21b4186882310ed 0x1ccc5578329059e 0x3840a54b778e9e 0x4340074b7983be)) (q (w 0x29c44ce4b7b822e 0x2dfe3b7831e96fb 0x2cc616c87431661 0x2e0608a810b001d) (w 0x199c5c1c2c70489 0x77c1c38410970b 0x2e2656a83f2970f 0x24aa5c5ca9d1255))) (q (q (w 0x15943d04b8d9232 0x2e4621d89ec971f 0x50a5c9c53f13b6 0x1d7c3bd4b9580ea) (w 0x2e660e085d0972f 0x1b525cdc0750291 0x29244924b9d9202 0xfcc2e787a0973f)) (q (w 0x21d449a8885124a 0x1e0c1d387550616 0x1e845cf830a9743 0x2e7e3c183a70eaa) (w 0x27d25d1c3a70615 0x27244f888010cde 0x1fac4fd4ba58f3e 0x2e241854ba79392))))) (q (q (q (q (w 0x249a5d4c755074e 0x2eae1f98a8b9516 0x284007839b16ad 0x1604039806d0f8e) (w 0x75453581450292 0x1d54526899d0226 0xd645794a6b8f06 0x1a842b0855b06d6)) (q (w 0x1b343ce879f0d46 0x24cc41488ff124a 0x1354337863914d6 0x27243c1880113ea) (w 0x1e7a535c9db174e 0x21d4493830b0df2 0x221444388291046 0x19bc0dd83a507e6))) (q (q (w 0x1f9c53489f5133a 0xd841928ba113f6 0x26d416789f114d6 0x27e44d782270446) (w 0x1cb439d873f0e7a 0x8544b4877b0e26 0x2e444f68441009e 0x29ae3af861b1726)) (q (w 0x27244fd83611741 0x29ac3bf4b57859e 0x2b541874a6b8c36 0x51c15080ef07f2) (w 0x7dc06585cf048e 0x249c17682ef0f4a 0x2e461b082cf10da 0x6b44a682ad07f1)))) (q (q (q (w 0x3bc4ce814903a6 0x221c185830f074a 0x1e45c8882310ee 0x2e9c4fa83610cde) (w 0x27c439687bf0fce 0x1cfc4d782cf0e7a 0x3bc06581469723 0x21bc18782ef1727)) (q (w 0x24ac414882510ea 0x20961678ba5124a 0x2ec437c0df001d 0x261458581df0296) (w 0x1e4412887586da 0x1cfc4d7873d0e5a 0x2d5c4fd878307c6 0x26d439682151722))) (q (q (w 0x2532412c73f135e 0xb1426385651732 0x37c123846d130a 0x29c40a5802b005a) (w 0x29344ce81d50792 0x20a44118933119a 0x20a603c8925124e 0x19bc41488750f3d)) (q (w 0x1e0c2c2807913ea 0xc944e48ba71002 0x276c4da875b104a 0x1cb429a89690a62) (w 0x1cf44f8873f135e 0x20a606f814a904b 0x29ac3bf82271049 0x1a52412c04f0c36))))))) (q (q (q (q (q (q (w 0x20943bd4875892a 0x20963af861b13f2 0x1d7c412873b0ef5 0x1cdc5d048258c36) (w 0x1e5c3954a6b86c2 0x2e46413893096af 0x23da5d0c1bb12bd 0x1aa45d2c473151a)) (q (w 0x22ce48c88b2975b 0x2ebe0dd83ad07ed 0x2e4643e8b910f3d 0x21e25d8c78d0fa5) (w 0xc2c43cc9391232 0x24444094bb38f8e 0x1a525dac00710be 0x2ede300860704da))) (q (q (w 0x2ee6134826d048d 0xe2c1294bbb8d2a 0x249c3d04bbd86f2 0xb3c1764bbf9046) (w 0x2f0e493879e9783 0xbf25e2c6ff0be9 0x15bc2ab4bc785b2 0x1a343004bc982b6)) (q (w 0x2f36167830a9797 0x2f463aa8bcf864a 0xdee1bd838f04a5 0x21d21c7c81f1039) (w 0x91c30382690dc2 0x94a40ec2090c06 0xbf417d83cf04d6 0x3a40fc2d91476)))) (q (q (q (w 0xbec43ac0e501ba 0xd9c4b0895d05b2 0x2bea5e9c34f06c2 0xb7c1294afb81ba) (w 0x2f5e0728b3097ab 0x2f425ecc7830f39 0x28ec4b04bd1874e 0x1e3c395496192c6)) (q (w 0x2f763c187a097b7 0x1d542c683b71765 0xef42054bdf8f06 0x2f8e5d587a097c3) (w 0xbbc5f2cab707e5 0x12cc345847a97cf 0x1b925f4c6ed0dce 0x298a5f5c6ed04d2))) (q (q (w 0x2fac34b4a638eb6 0x1e541294bed8dca 0x2fc6545879e97df 0x2f0a5f9c6770f3d) (w 0x209c41d4bc39046 0x103c1c183be9077 0x1dda5fac1cf0822 0x204c0034bf78e7e)) (q (w 0xa2c2044813902a 0x123c34b48158526 0x6a25fcc6e70dda 0x19bc4f2415982b2) (w 0x141c5ab4bfb93c2 0x2ffe243879c97fb 0xbe2600cbd50639 0x209c43e4c0385b2))))) (q (q (q (q (w 0x3016111825290fb 0x92a413c82710e5 0x83c6014873976a 0x217e42f824a976b) (w 0x17ca603c7070615 0x228c2394c098dfe 0x302e1b882529147 0xe261c4837704a5)) (q (w 0x2412606ca8b0f49 0x233e4678905920e 0x1e4c2d9815b0aad 0x9ae13582fa981f) (w 0xc42608c68f0c05 0x1f1a609c75501e6 0x20340034c158e06 0xedc609480d901e))) (q (q (w 0x1e4c2d987dc901f 0x305e3c687d49827 0xc2618886fd0611 0x1f72188c58d1339) (w 0x1c5418e4c1987b2 0xbbc38187a09837 0x208e411886d124e 0xc7241ec9211079)) (q (w 0x55c064486d859a 0x30761e987dc924f 0x52260fc2271361 0x72c0a24c2183a6) (w 0x2f605e81a69847 0xbb2612c3a5179d 0x19bc3ce4be597ca 0x19dc1b5879e984f)))) (q (q (q (w 0x11cc54688c09853 0x2aa2cdc59b1183 0x1e5460e4a8d852a 0x30ae03c814a983b) (w 0x2602616c2ad07e9 0x1cfc3bd4c2f86da 0x302e1be8c0a9863 0xe4e1c9824f0731)) (q (w 0xe663e182f50d9d 0xc22619caa305dd 0x1df261ac3f715aa 0x176a30dc61b0ebe) (w 0x6f41fc477d8b4e 0x72c6154c3786ce 0x27ec3f489ee9873 0x1f1a30dc8250c36))) (q (q (w 0xc7261dc595075a 0x123c3734c3d8222 0xa540514c3f8dda 0x2d965b286ce9883) (w 0x1c743da85fd05f1 0x1cfc3bf87790e2e 0x1c8c13282f89887 0x1f0a622c2690f6a)) (q (w 0x5445794c478d36 0xbd43694151829e 0x312e48c89389893 0x192c626c7ff0eed) (w 0x93c1ef4c4f8ebe 0x240954c51849a 0x1ae41294c538016 0x1cfc4018af498ab)))))) (q (q (q (q (q (w 0x31665c688da98af 0x168c2924c5b8f3e 0x141c2ce852498bb 0x3186284852a98bf) (w 0x3a631c76f023e 0x99417b4c65823e 0x16943eb4c678822 0x94a634c76f078e)) (q (w 0x1f5a635c3730706 0x2b4c4704c6d8b5a 0x19bc308879f11c3 0x1042569c7350bce) (w 0x13c18f4c6f83ce 0x15f42ec4c71809a 0x31d625e86c098e7 0x31de35286a715e5))) (q (q (w 0x1dea63cc5eb0c3d 0x24644814c7b8ca2 0x240e30888e50d9e 0x2b4a63ec0430291) (w 0x240a63fc7830d36 0x32062f3869b0cde 0x38c0a5802105f9 0x32162ca8a409907)) (q (w 0x103a643ca450d9d 0xf0c6354c898572 0x2f82645c40f0822 0xb0c15c825318d6) (w 0x1bfc3074be19916 0x15c427485e2991b 0x236e48c88da991f 0x2392499cab31265)))) (q (q (q (w 0x241c4734ab39896 0x312e2d385e091cf 0x324627285a30bc1 0x324e2ce856d0bb9) (w 0x54264ac06f1051 0x19bc3cf408f811e 0x16041cd8a3e992f 0x237648388dc9933)) (q (w 0x326e0a4801f0289 0x191464ec73d0ef5 0x192c3bf46458ebe 0xbda650c7ff193f) (w 0xa2c2074ca381c2 0x329e39182fa994b 0x245a654c22b0635 0x2e363d08917971a))) (q (q (w 0x1192655c3bd04a5 0xf1c18d4cad8826 0x8417b4caf8ed2 0x1fc46344cb1803e) (w 0x32ce39789f898d3 0x27ca65ac6810f69 0x2c8a65bc9f50d36 0x1143114b23851a)) (q (w 0xc0416d8b229973 0xbe2180c41105f6 0xbf265dc7110e4e 0x178a65ec7110e4e) (w 0x13cc3764cbf891e 0xe3c0034cc18cb2 0x330e2ce8526871f 0x102a662c5a50a4d))))) (q (q (q (q (w 0xc7a663c34f0736 0x2640d54cc9845a 0x33363a98c3a9997 0xf42667c34307bd) (w 0x9441ca43d187ae 0x1d1410882fc99a3 0x335614b831a99a7 0x1da43c683d70faa)) (q (w 0x28ec149831e99af 0x1e441298cd985b2 0x179c3084cdb8e2e 0x32a63b68ca899bb) (w 0x333a66fc76d1475 0x11aa670ca3b19b2 0x9ac17e4ce3887e 0x33962d28a6684d7))) (q (q (w 0x339e00580090259 0x33a610a839b0631 0x223a675c69b0d9d 0x24fc1fa888f9122) (w 0xc6414a81aa99db 0x136436a4cef87aa 0x33ce1e88a3a99e3 0x10ac67ac5e70c29)) (q (w 0x336440f8ce099ef 0x33ca40fc2d905f6 0x1d5c67b4ce18ed2 0x33de04d84c499e7) (w 0x335e16c8cd71779 0x11aa67ccbef0fa9 0x2aa67dc4f30c9a 0x279a67ec043008e)))) (q (q (q (w 0xefc2074cff8a72 0x24644724d0183b6 0x340e1488bee91cb 0x94a682c5810bb9) (w 0xc2683c38506ea 0x9441cb4d098826 0x17ac30e4397849a 0x19bc60683f49a17)) (q (w 0x1e0c6768c3a981b 0x212a686c753075a 0x1e0c61d484b9122 0x1f5c3598bee9877) (w 0xd9c4c64d0f8fb6 0xe6c3eb4d119446 0x344e3818781061a 0x345616c81111551))) (q (q (w 0x1aac60e8a9b1a1d 0xb0c2084d178eca 0xf4c3eb4d1986fa 0x102a68dcbef04a6) (w 0x1f6a180c3810602 0x28fa3ecc7d90e2e 0x11c62047db8b2a 0x310639f8c02808f)) (q (w 0x2f1a68ec7631475 0x1ffc56b4bc78e7e 0x2abe3998aae95af 0x2d9a296c1230a59) (w 0x1d046084b6780ca 0x30f63b18c3c9823 0x31ea60dc7631835 0x18bc6794c7b8ebe)))))))) (q (q (q (q (q (q (q (w 0x347e3a88a5899e7 0x2b22690c7490f8d 0x1ccc5524ac98eaa 0x2e8e3aa8ba2954b) (w 0x311261dc7531875 0x1d4c3ed4c458716 0x2bb63cc8aec8fb7 0x31fa640c62b1901)) (q (w 0x1d2c5b14c7f8c56 0x2ece3aa8bb296c7 0x344a606c7351819 0x1cfc40e4d138df2) (w 0x2b4e3158ad2903b 0x1a40cc819000d 0x205c00348119022 0x76410801c800f))) (q (q (w 0x92a40bc85b0495 0x2184125482190ba 0xa2643382888497 0xd0242dc87f0681) (w 0x227c23943419102 0x2186450847290bb 0x11ca433c8a508e5 0x22b42824473914e)) (q (w 0x1416457850490ff 0x1c2a2f4c8d50bd1 0x243c3854881921a 0x210e49a88428e17) (w 0x216a00ec9290039 0x24a4440485b9252 0xa2648382889103 0x20e2385c9190e15)))) (q (q (q (w 0x234c424483991a6 0x210644888409093 0xd02417c891105d 0x248447a43419122) (w 0x205e49088169123 0x213a42ec92110b9 0x248c408484f9246 0x208649188209023)) (q (w 0x2142430c92310c1 0x244442b48519222 0x226e488889a90af 0x21fa44fc9111171) (w 0x23ec476487f9222 0x1e47d80069143 0x20b2125c8fb0495 0x231c44a482d918e))) (q (q (w 0x2276463889c912b 0x2062452c8c71189 0x231c4334819918e 0x229e3a18c4490cf) (w 0x31fa456c7511901 0x197c40e48af8ea2 0x22e65a283f8903b 0xe945318ad507dd)) (q (w 0x23161d68b4687df 0x231e16982d110e5 0x1964279841f08d9 0xe94080830c91a7) (w 0x23b639a8c9691ab 0x89c47ac76d0c45 0x241e43e830c91f7 0xedc6428329127e))))) (q (q (q (q (w 0x24363a68101059e 0x243e349826f0f6d 0x1e72165c28d0595 0x293c0c888ed02e6) (w 0x321449f89371096 0x19bc3c18595076e 0x90c132821282e7 0x2446114865516ce)) (q (w 0x24661db832914c5 0x1e54135839505f5 0x2c3c17749218e46 0x248e19482cf0ee6) (w 0xfca494c3d11621 0xd7c45c49359686 0x24d43b94b438666 0x33c25b3c3ad126b))) (q (q (w 0x11aa622c2ad0cde 0x32062798c7f8cce 0x27c264bc53713b5 0xa6c1ee4cf18e62) (w 0x348e3c68bb10fae 0x34961d683a51389 0x28ca5a3c2ad168d 0x3a5a2c32d168a)) (q (w 0x81c17e4d27822a 0x18f44f04d2985b2 0x18ec4d94d2b8c6e 0x18ec4ed4d2d9376) (w 0x1c3c4904d2f93e2 0x27c431b89f49243 0x18b431b8a1e9a63 0xd841b3897c9a67)))) (q (q (q (w 0x34d6112800e92fb 0x243c3d94d3796a6 0x1cbc3988a1a921f 0x34ee27285d89a73) (w 0x6520b9c73502e5 0x6540488191011e 0xd7c19283ee811f 0x2794156894a8123)) (q (w 0x1f641338d0287df 0x103c20587d71297 0x340e3b385b9079a 0xbb269ec3cb081d) (w 0xb046554b37966e 0x32ae208840b056e 0xadc69fc3c3081d 0x2ca655ccab1a0e))) (q (q (w 0x2aa6a0c08509da 0xbe26a1c28d0532 0x224c20c4d458056 0x17d437f879c9a8f) (w 0x352639a88d9149e 0xbe424c826d0d25 0x1c5c38e87b50f6e 0x1edc1348b189a97)) (q (w 0x1e343eb4b198f72 0xb0415b82529a9b 0x353e0788812856f 0x11ca5a7c583169d) (w 0x1b326a8c4c909a2 0x1c842954d538ce2 0x1a642c087d29aab 0xedc0798a5e9aaf)))))) (q (q (q (q (q (w 0x16c42838bc89ab3 0x4740644bc98f1e 0x3740ab82dd0a12 0x357616b830c9ab7) (w 0xf1418e4d5f81e2 0x1dbc16c81251ac3 0x35963b38d4c9ac7 0x11ea6b3c4990d25)) (q (w 0x1e443db4d698b5e 0x16e41e68d649ad7 0x16343e54d6d8fca 0x12643db4d6f876e) (w 0x35ce21a87bc9ae3 0x179c34d87510c1d 0x35d6213843b1442 0x2ca6bbc7030615))) (q (q (w 0x183a6bcc07f00d6 0x2aa6bdc5e70d36 0x1f1a6bec0970106 0x3d46a74d7f8766) (w 0x360609289989a9f 0x2b1a6c1c0f30619 0x19bc2f94ac78246 0x361e3c188ec9b0b)) (q (w 0x2caa6c4c9f913e2 0x16dc2934b2b8246 0x36363c387a09b17 0x1d9c3ee4d8f86b6) (w 0x474091800e9b23 0x36560938c649b27 0x365e13b827b0f89 0x19fa6ccc7e51589)))) (q (q (q (w 0x365a477c85d11de 0x35de13b82751aee 0x366e3b5843b0a49 0x6420c838f112d) (w 0x367e16c82fa9b3b 0x36326d0c7e11761 0xf430a4da386aa 0x9ec13a8cdc807b)) (q (w 0x369e46e891a9b4b 0x36a63a183811b3d 0x106201ec03b0079 0x1aac3764dab88fe) (w 0x36be2f385f29b5b 0x300a6d8c1550325 0x17e26d9c7430702 0x34826dac4850912))) (q (q (w 0x18726dbc3a10f16 0x1aac3268db98876 0x1d2c2f3803c9b77 0x33d63a58cf49b7b) (w 0x1e7a6dfc3a107e5 0xbc0074dc19812 0x9e613c8db09b87 0x27e26d8c74b19b9)) (q (w 0x1dbc51d4dc58e86 0xc8e09283229b8f 0x14a26e4c5810a4d 0x109c6e44dcb8e52) (w 0x25604a80a49b93 0x1f12052c3a907ed 0x1ac45d84dcd8f16 0xe2c3448ac49b9f))))) (q (q (q (q (w 0x23c433e4dd18e86 0x23f4354486790ce 0x23f61aa8dbe91e3 0x36fe357822b0c3d) (w 0x6326e9c71f0fb9 0x49c295418d8926 0x1f226eac76f087a 0x2b343e4c7cb0df2)) (q (w 0x11ea6ebc3f70f97 0x26a26ecc5770ade 0x2acc3e44ddb824a 0xc343818ac89bbb) (w 0x343a6efca4914da 0x33e26f0c7ef0782 0x1fbc16182b90782 0x378e53687c699f3))) (q (q (w 0x1e746f2cc590be5 0x379e39a867908fe 0x3bc6f4c4270a4d 0x37b621d846a9bd7) (w 0x37be27084eb08f5 0xe9c5d5cbab17b9 0x2ec414d8d1a9be3 0x18726e8cdd11aca)) (q (w 0x23a26f9c7d30e3e 0xf6c68748e990fa 0x15941b38be29beb 0x2fc65f883f297c7) (w 0x160e2c485831145 0x26726fbc7550f89 0x1f226fcc9fb0b72 0x29b451f4dfb8d32)))) (q (q (q (w 0x37fe0928aa89bfb 0x94a700c66f0da9 0xbf2701c2c30572 0x78c2084e058e46) (w 0x14bc392862283c7 0x382621a847a9c0f 0x382e4428a490619 0x17426efc7551bbd)) (q (w 0x377a467c6d5119e 0x11b2706c3a50b1a 0x38462768e0f883a 0x11aa709c7850f39) (w 0x138c2354e1580be 0x2c8421284689c2f 0x377e1d38dde9c33 0x11aa035c06b1c21))) (q (q (w 0x13fa708c05f09ee 0x118a70dc46b1642 0x118a70ec46b0046 0x351417d4e1f884a) (w 0x388614d86be9a8b 0x149a6b2cd651762 0x3a711c43d024e 0xb646ff4e258a12)) (q (w 0x389e3f387749bff 0x292714c4b70d81 0x36941fb40a58546 0x105433c85f29c57) (w 0xe941864e2d8e6a 0xfc2194e2f81e6 0xe8c10b830a9c63 0x8641874e338eb2))))))) (q (q (q (q (q (q (w 0x217c40c8d4f1c6b 0x128c3074e3790c6 0x87c18d4e39894e 0x38f62d785249c77) (w 0xc226ddc7671b75 0x38da184c0f3074a 0x186c30f4e378eb2 0x38fe3ae87bf0c3a)) (q (w 0x1122720c3610f3d 0x391630c8e43897a 0x15ee2bf84770af5 0x198c2bfc8010efd) (w 0x392626f85e09c8f 0x1e0c53b4e4b8b56 0xa640504e4d8d36 0x11e42d081a9034e))) (q (q (w 0x393e44089368143 0x1d4434d87830731 0x2afe3fa8abe8733 0x5ca728c7e916bd) (w 0x1e0c5b241738202 0x38c0a54b658cde 0xdf46334e5380de 0xc02633c7f10782)) (q (w 0x3482180c7fd0e86 0x174c59e4e558b02 0x395e3b18abe967b 0x332272cc6810f65) (w 0x19bc6e04cc98eda 0x3976401877e9cb7 0x33e63b286ab19f1 0x14ac2d180450891)))) (q (q (q (w 0x44c5604e5f8a52 0x32e60218cb89cc3 0x2d7a731c6830ddd 0x10c0a34b5f8fd6) (w 0xd8472d4e65863e 0x37943d24e5b8e72 0x379639c83610cde 0x14a2733c66d0be5)) (q (w 0x2efc49b4e698232 0x15941b68a3f0f06 0x39ae3f28c16977f 0x1de2736c0670295) (w 0x1de2737c73b0fee 0x39ce39d8e718fe6 0x39d608c8b530a55 0x1afa73bc7e70efd))) (q (q (w 0x1b5230cc4bd0c32 0x18c0074e7989b6 0x39f632e8c9c9cf7 0x14ac29484bb0891) (w 0x3a063b085091cff 0x74c741c10f0291 0x10a43074e8580b6 0x1a6c3e444298d3a)) (q (w 0x3a261d6858d1d0f 0x102a745c0ef028d 0x3a3e68c8e8d8782 0x52a62ccc590f49) (w 0x180a748c1450082 0x1dda749c685041e 0x209430f4e958ebe 0x17ac3014e978c3a))))) (q (q (q (q (w 0x26414580aa9d33 0x3a763a98a3e9d37 0x1afa66ac29b19a9 0x9a42044e9f8982) (w 0x311e3a88c469d43 0x36162f387351b09 0x1b32751c43b08c5 0x1a6c62382f585ea)) (q (w 0x3a9e39f87789d4b 0x1f643eb8cd517dd 0x1fac3eb4ea987a2 0x3ab627986ee9d57) (w 0x1f12757c73d0ef1 0x7bc6554eb19566 0x179c31585f49957 0x6740d181869d67))) (q (q (w 0x67627985e0830f 0x104420583491645 0x3ad603688288347 0xbdc17d82dd1b85) (w 0x3ae619583f69d6f 0x1acc3ec4ebb874a 0x1dcc6d385f29d7b 0x3b0621b861c9d7f)) (q (w 0x1f4a761c7650d6e 0x36e2762c7650d56 0x16a43ec4ec78ed6 0x107c2324ec98d62) (w 0x369e6d385f69d97 0x14aa766c1d50289 0x24543b94ecf8ed6 0x3b4e1c387b89da3)))) (q (q (q (w 0x2aea76ac079028d 0x68c17b4abb8ed6 0x387e70e8e1e8347 0x3b5e75684f30d0e) (w 0x1d043c683850f69 0x369c3b94ed98d1e 0x3b6e27385e09b4f 0x3b7629484bb0a55)) (q (w 0xc325cac1d31729 0xb3c0798edf864e 0x3b8e39d8af49dc3 0x1cc0a04ee58fee) (w 0x3a52774c1d31dcf 0x382c1f94eeb8ca2 0x10ec3288b209ddb 0x3bc639f82fa9ddf))) (q (q (w 0x2b22779c6990c1d 0x1fa43bf4ef58f06 0x3be61cd840e9def 0x178277dc3b71dc1) (w 0x1342944efd83b2 0x110c2934eff8a4a 0xe940dd83f69e03 0x3c16424887a9e07)) (q (w 0x3132783c1230a5d 0x1c443bd4c4d8ec2 0x3c2e34086029e13 0x1b32786c04b0a55) (w 0x1772522c5f3148a 0x195c3bf4f0f83a2 0x1f4c71087d69e23 0x3bd2789c75d1c43)))))) (q (q (q (q (q (w 0xc941774f158b0a 0x91278bc2cf0e6e 0xd7c1774f1980c2 0x3c7621f84689e37) (w 0x3bfa72cc7411cb1 0xc3278fc7170e42 0x1ee2782c1911e0a 0x1bcc3b94f21997e)) (q (w 0x1d3c19683a71a3e 0x1ff40f685dc9e47 0x3c9e0de83f29e4b 0x2b1a794cb891dc1) (w 0xb3c1774f2b8b4e 0x3cbe27785da9e5b 0x1192798c4e90bb5 0xfca799c4e90836))) (q (q (w 0x3cde1d28f35836a 0x36c16e85090191 0x2d2423d4f39821a 0x16942ec4b4994e6) (w 0x3cf648987729e77 0x3c0279fc28d0dd5 0x3d062d18f01822e 0x2d227a1c06f11a5)) (q (w 0x18c08b843d1e66 0x3cce13886949693 0x176a7a2c5eb0c0d 0x16745aa4f478b56) (w 0x2c163fe8b0496ab 0xfc265ac7411969 0x12dc3ec4f49874e 0x1e42354f4b896a)))) (q (q (q (w 0x3d3e0878a7e9e9b 0x18927a8c3b70619 0x2fca7a9c76b0876 0x7442ed4bf386ca) (w 0xe9c1864f558ae6 0x3bf62d68efc9eaf 0x136615684d90da5 0x3bfa34ac26f0d29)) (q (w 0x19943bf4f598a0e 0x1dea7aec7ff1eb7 0x142455d4f5f8ca6 0x1e341c68cb49ec3) (w 0x3d9627086ec9ec7 0x8fa6e8c7e11ba1 0x7dc3024f67842a 0x3dae21b846a9ed3))) (q (q (w 0x11927b6c1c307e5 0x45c2938063096a 0x3dc622485249edf 0x3dce0ef80e10311) (w 0x14a27bac1bb07e5 0x1e346344f778a0e 0x3dee279846c9ef3 0x5227bec2270485)) (q (w 0x3e0608a8f7f80c6 0x39927c1c7631939 0x1fe45754e65822a 0x1a043f087b29f0b) (w 0x1de27c3c7410f1a 0x3e2e39d8f898fbe 0x3e3639d87f30eed 0xc7a7c7c3c70631))))) (q (q (q (q (w 0xb40a34f91844e 0xd0c3dc4f938046 0x10c0228e749f2b 0x11dc2e04f978ede) (w 0x3a867508ac49f33 0x39f27cdc64b1f19 0x1d1417e4f9d8ec6 0x1e40a44f9f85b2)) (q (w 0x373e2d48dce9f43 0x3e7a60cc7691831 0xd841f94f9f8412 0x387424a84249f47) (w 0x38c0074fa588c6 0x11147124fa781b6 0x38963b585270a52 0x2b2e22280971595))) (q (q (w 0x1b02437c0d910dd 0xb6c17c4fa98522 0xac456d4fab8412 0x3ebe3b6831a9f5b) (w 0x18727d8c02d0849 0x152c2394fb38eca 0xa0410d4fb58912 0x23ea7dbc60f0c2a)) (q (w 0x138c67b4fb98bd6 0x10a6319842899ef 0x3eee0e481bb1289 0xc325d0c1c71741) (w 0x340a7dec6f70de2 0x2f2681c7f103b6 0x141c5aa40bd8176 0x13a423d4b558ad6)))) (q (q (q (w 0x287a7e0c4df1f7f 0x94a7e1c6350c7a 0x1edc3d9826f0686 0x5c1c78fb49f8b) (w 0xbb43d082ef0f3e 0xac00f823c9f6b 0x231e46382ee9f8f 0x38f63b385071c79)) (q (w 0x2e3e3c1836d171d 0x3ee27e4c1190a4d 0x9843d24fb98c92 0xa7426186be9f97) (w 0xdac7e582ec9f9b 0x1aa27e5ca4f164a 0x1d8c7374fcf91ee 0x3f4e113831a9fa3))) (q (q (w 0x8f27eac0e319a5 0xf0c71d4fd784ce 0x3f660938af69c77 0x3f6e1b381b11269) (w 0x2d9a7eec5a51f91 0x1c4c0644fdf8362 0x3f8e0d883f29fc3 0x2c263cc22b18f1)) (q (w 0x5227f2c4f903d6 0x292479e4f979f2e 0x3f9e39482fc9e7b 0x3fa62b886930f69) (w 0x36e2565c05d1595 0x80411f4db98bd6 0x37766ee86109fd7 0x1f127f6c73f15e9))))))))) (q (q (q (q (q (q (q (q (w 0x19947134fef90f2 0x3fc624a84229c4f 0x311a7f9c7611861 0x7b42074ff58b02) (w 0x1d743f487769fef 0x1e0c2c287c29ff3 0x44c64d8e249ff7 0xdc47d54ffd83ae)) (q (w 0xf046444fff8e8a 0x32267478d191816 0x3a3e30f84bd088d 0x3d92800c64f0489) (w 0x1d743bd4f658d62 0x40161018246a007 0xc6a803c48f0c01 0x19a472e500985be))) (q (q (w 0x40363fa877ea017 0xfca807c4b50bc5 0x1db463c5011875a 0x404e134869298f3) (w 0x1aac3bb87111c7d 0x3d6a80ac7e70c96 0x16046e550179002 0x308e0898c229b97)) (q (w 0x52a80cc5a50bb9 0x4347b0501b80da 0x1bbc25b86c2a03b 0xbc211501f8dce) (w 0x1a1c27786eea043 0x3c862b88f20a047 0x40960f584f90bc1 0x1492813c7810fad)))) (q (q (q (w 0x2acc62350298b4a 0x5241ff8318a057 0x79427a8d78a05b 0x3cce24e8f329af3) (w 0x3b627d8c4931f61 0x1d747c54ed98fca 0x40563b290149f17 0x36c267ac62d19e9)) (q (w 0x18b46de4db18c5a 0x3a5e3af8e969b7b 0x2b02184c32b0611 0x1d747554ac18ec2) (w 0x2c163a18b049d57 0x3d8a7ecc76f1fb1 0x48c5654f638fc2 0x3dce1bf8f729597))) (q (q (w 0x35ba7d5c7451f55 0x18ac6bd4d6f8eaa 0x23563ad88d49af7 0x3112048c1b10121) (w 0x1e344904c458c72 0x39d63b78e749243 0x3a02717c32b1c5d 0x6dc0524e81801a)) (q (w 0x3cde1958f36814b 0x2c525c7c737171d 0x244884b158fca 0x248e3a789229223) (w 0x2f8a6a5c70d1a95 0x12046f34be38386 0x35de3aa8d769bcf 0x32226b2c7671ac9))))) (q (q (q (q (w 0x18c47914c898fde 0x32ae3fe8caa9e47 0x2d9a5a1c7331685 0x1d3c5a24b678e92) (w 0x23163a488c4968b 0x3aa26e0c7351b81 0x1fe476b4ea98ed2 0x3a400580ec9daf)) (q (w 0x16fc23c85c281d3 0x188438c862481db 0x170e3a88d7a8b7f 0x2442310c7531ff5) (w 0x1ccc491462580ca 0x248e39b8bbe9223 0x38625dfc7671ba1 0x3a6bdc469005a))) (q (q (w 0x2ec6304dd180ca 0x3fee1008db298c3 0x26c26eec7511bb9 0x17a44854d819b02) (w 0x40c60fd82f0a05f 0x1dda819c7e31761 0x17b439547778ec6 0x40de24a87b8a06b)) (q (w 0x180c81cc4932041 0x1c5c38c8e590c02 0x1dd434087f30e76 0x40ee3f9873b0cae) (w 0x18423bbc6650eed 0x301e13d8277180e 0x40f62f3842b0c1d 0x40fe3c687690e55)))) (q (q (q (w 0x4106344838b0f71 0x410e006800901d5 0x1d6c67988e9061d 0x1d9c283852ea08b) (w 0x39b60718e6ca08f 0x412608680db0289 0x2712825c2970479 0x2792826c7490e9e)) (q (w 0x413e6958a170c76 0x3aca5e2cbc511d9 0x14f44ee4c5998b2 0x7044bd50518a66) (w 0x6e44a141c1928a 0x3e420e0c1c10366 0x29aa829c7150e1a 0x403c2ee4a6b859e))) (q (q (w 0x9d414086d2a01f 0x31b61e68c6ca0ab 0xfc2282c54d0a09 0xe9c3aa82cf1c16) (w 0xc2c01d81049c17 0x13c2934105861a 0x11429350578096 0x2a0c3b950598082)) (q (w 0x1d241948a411507 0x169c08e8e24a0b7 0x31243e4505d8016 0x121c3398af29893) (w 0x317a82fc5f70bea 0x1f0a830c76b0876 0x69a831c7890b1e 0x164c57941a783b2)))))) (q (q (q (q (q (w 0x223c1f850658b1e 0x139c23d50679262 0x1a3c3d9506989e2 0x1d847c6506b921e) (w 0x3cd61d68f349f1b 0x39ca37ec6fd1829 0x197c50a4c158ec2 0x1d7c4de506d8ca6)) (q (w 0x288a837cae70ef6 0x41bc388873b1d2e 0x41ce39d89f8a0e3 0x2b9c4e187f3137d) (w 0x174283ac77f20e6 0x19944fa50778ac6 0x27d474489f2a0f3 0x2bcc20a85f2a0f7))) (q (q (w 0x1994329907aa0fb 0x41c434d9074a0f7 0x28fc3e4869920f6 0x27d283ac3ad0b1a) (w 0x41d283dc9f90fe6 0x6ec5f39075864a 0x16343e386f30dfa 0x1fcc3bb507f875a)) (q (w 0xccc83f89f6a103 0x1bf43e386f317ce 0x41fe1d681bb0b1a 0x1cc841c2c9048d) (w 0x206442c821ca10b 0x3f4140860d210f 0x16346ef8bd1016e 0x46451c50899492)))) (q (q (q (w 0x26d451a8079028e 0x1dcc84485c712d2 0x1f1c37987c913ee 0x221400b80cb0b1a) (w 0xb9c1f988891682 0x42260dd83ad20fe 0x4224845c54113ed 0x64c01a838ea113)) (q (w 0x3540b880cf0322 0x423e19989f6a11b 0x1bcc8448a9d05da 0xeb42c686fd0f8e) (w 0x222484783f2953b 0x2a761d681bb153a 0x36e2844c5510b81 0x2ba44da4db98c8e))) (q (q (w 0x27e439d89db211f 0x42461d6853f1dc2 0x1dec60a865f142d 0x40ea849c73b0ec2) (w 0x27fc50187f3154e 0x135c83b503ba126 0x22f404981550a8e 0xe3c415883f1146)) (q (w 0x228445d44d79026 0x228a45ec5470c82 0x13542688547113e 0x41b68369070a0ef) (w 0x642838c7f31eb5 0x20c205cc0b70172 0x55606b8155107a 0x7e401c851b2075))))) (q (q (q (q (w 0x217440b880d09a2 0x1f1c3c58b4f1486 0x12c414380b9002e 0xeb43e481bb032a) (w 0x7e4836483d8b1a 0x114c01b81510c2a 0x151c26b8457099a 0x12c414387710d32)) (q (w 0x228c2698092806f 0x146c01c88131056 0x174441e88b5006e 0xa1c258815502e2) (w 0x290c7068191032a 0x22c400b82e70dfe 0x27e40dd80b9169a 0x2d3c4218a492122))) (q (q (w 0x28fc3e3878b0f92 0x3eda01bc3ad0b1a 0x217c35481f90c82 0x18fc2f9403991f2) (w 0x92435386090127 0x354445184830072 0x23ac44984a71b56 0xa1e25881928073)) (q (w 0x17442b181711146 0x20641c788590072 0x14c428980ff1026 0x2d3c3e486fd11aa) (w 0x1f1c3c586ff0de6 0x2e441880d705ce 0x5c1d6858d0376 0x423414384728073)))) (q (q (q (w 0x41b2143c56302e2 0x1aa412488ef0be6 0x204c47b80fd007a 0x133422a88a310c2) (w 0x1744253907708ae 0x35c01c8547050e 0x1bcc34c8831116a 0x424400b87710dfe)) (q (w 0x1f2451f8b4f0f8e 0xeb42c681bb0172 0x1a9c04981fe8073 0x22f401e40938492) (w 0x24c42f86a903f2 0x22ec44f884f1142 0x133423f8547116e 0x129c83b885d0906))) (q (q (w 0x64c0aa81710ba2 0x224440680ff006a 0x1bfc37980370072 0x2e45a680170ee2) (w 0x210c52490910376 0x1f1c3c587c9169e 0x23441d6858d147e 0x2214443888d11b2)) (q (w 0xeb40dd82e707e6 0x2f9201aca9d20fe 0x1bf40dd803520ea 0xeb42c687c70de6) (w 0x194c5734035953a 0xe608c8037a0a6 0x17ac11386490c3d 0x3a5c388906e8127))))))) (q (q (q (q (q (q (w 0x1d544fb89f30ca6 0x1a6401a87510e92 0xd61d6858d0f92 0x91a05ccf091d2d) (w 0x8f207fc66900f2 0x64e10a815580e6 0x179c2e184510bed 0xc944da42878e72)) (q (w 0xd449f888f07e6 0xa1a173c1bb075a 0x24e4472893711b2 0x27d40fb862913e2) (w 0x25340c98cdc850f 0x41e4156869b13e2 0x23944f98751050e 0x199431482a11272))) (q (q (w 0x223c1fa865f0ca6 0x6ec1d68035127e 0xbcc0a98d9c8327 0x19c43c582d110b6) (w 0x21542fa85f71042 0xfc11e821b03ee 0x1a6c0398cdd042a 0x179c2e182a50552)) (q (w 0x27941f787510e72 0x209c0c989e313c2 0x24e4472893711b2 0x18a419283f50542) (w 0x19a432f86530cca 0xd449f888f07e6 0xcc44b481bb075a 0xd449f888f07e6)))) (q (q (q (w 0x41ca0a9c1bb075a 0x64e573872d17ba 0x223c1f9833112d1 0x6ec01a83ad127e) (w 0x2da424a86e8850f 0x89c10f802f084a 0x11b4235873b1016 0x3fc57e877f048a)) (q (w 0xfbe3b18f9d00f2 0x4647ec90531cfd 0x1c4c4ed853113da 0x5342ab44538e2a) (w 0x3bc08c819101da 0x89423d886f028e 0xfbc12284e109d6 0x15944c2845300f2))) (q (q (w 0x1c4c39d90731016 0xa1c573877f0e1e 0x1d8c0a981930ab2 0x63c3df83e305ce) (w 0x293c425858d0b8e 0x223c1fa82a1126e 0x6ec1d68035127e 0x223c1f9833313ee)) (q (w 0x6ec1d68035127e 0x9b413286e8806b 0x1a6c3158ddc81db 0x20fc13c41538bce) (w 0x64e40c881310c6 0x77413cc0730291 0x217c42b821a850f 0xfbe39d908085cf))))) (q (q (q (q (w 0x1b4a22bc4d51891 0x197c7c144a789aa 0x13362c287c88963 0x134e34384eb0dc9) (w 0x31ba26bc38f08e5 0x3fbc5e6454798d6 0x185610b86a7076a 0x14243b7811f0a51)) (q (w 0x190624990368c7f 0x20ae1228021047d 0x289241ec54313ed 0x261241fc7490e96) (w 0x7b42f1484381a2 0x45c82c814290b3 0x415c82c8aa0911b 0x46418e4891822e))) (q (q (w 0x15a2449c7290e36 0x149a2b4c85d117e 0x295244fce250892 0x228617682ef002e) (w 0x19c15b80810155 0x1f0c25286cc8157 0x24144898a6d0d42 0x9441c848b59236)) (q (w 0x111431148bb849a 0x1aa245ec76b0452 0x87c5ea46a984f6 0x1d8c18c831d117f) (w 0xc6445f892891d7 0x23be1e887dc917f 0x28ca045c2710115 0x23de1d2830d15aa)))) (q (q (q (w 0x52a47ccc9713d9 0x29562118023005a 0xd3254ec76d1f21 0xc321a6c71f0e4e) (w 0xb3c3ad832701ee 0x24e3b680929893 0x3c1a637c045088d 0x46418f4d51888a)) (q (w 0xb3c79e830c9b3b 0x2ec0a54ddd8652 0x1e0c52c4e0d8292 0x2d9634d8b6494b3) (w 0x1dca73fc59118ed 0x39f25c6c783171a 0x37a430b4f078ec2 0x3cf633b8af29bd3))) (q (q (w 0x1f527c8c65d0efd 0x51281bc7eb0eba 0x194472e503b821a 0x241e0778906a0a7) (w 0x231263ec04b18f9 0x4640a4506d8362 0x41de0da88c4a0eb 0x21f453686fd0615)) (q (w 0x14a2185c91f1226 0x44453f507996a6 0xc62840c07920ff 0x134225508d8222) (w 0x3d261968f48a123 0x17d2849c2d90635 0xc6212fc25f04c6 0x2adc1f842638232)))))) (q (q (q (q (q (w 0x2d963158b64956f 0x3dc284ac7150635 0x71c1fb4f719dfe 0x42663988772a12f) (w 0x426e0fe885110bd 0xbe284ec1130a4d 0x2eca84fc70d0e3a 0xc2c3b986f70de6)) (q (w 0x2ece0278f0c8617 0x2bca786c04f0891 0x2e2462450a18d3e 0x428e3c1879e9713) (w 0x299a852c27d15e5 0x1c4c38a8b110fa2 0xc3405b88a0a14f 0x86419282cf05de))) (q (q (w 0xd845e88bf311da 0x209c43e87830e6e 0x296449b8a4f127e 0xf9c68f50a9874e) (w 0x23fc49d88ed0d9e 0x238c5a688e7149e 0x42ae3c1869b0cde 0x42b6339867115e5)) (q (w 0x23b2854c7512151 0x1242245067a0ce 0x42be0668e368093 0x1f0a858c2d105d9) (w 0x20622c4c5890d4a 0xe846e647c39b7a 0x42ce27a85da9b7b 0x1e7285ac7410f75)))) (q (q (q (w 0x1e7a85bc7850a96 0x2bca85cc78706b2 0x1e0c62350bb84b2 0x1d245418a3ea17b) (w 0xaa41f850bf8e5e 0x3e8e0e38fa2a183 0xfca861c82110a9 0x120436650c58736)) (q (w 0x245452786750f3a 0x872863c91b120a 0xe8443150c3a186 0xf1420750c98756) (w 0x43366468d1ea197 0x3b4e3fe85751da5 0x116e230845b0c09 0x311c230c6ff0c21))) (q (q (w 0xa1430850cf8d36 0x1c419428584fa 0x1d3c84c4007820a 0x20ce1708926820b) (w 0x1b4a493c7410c05 0x2d1a252c4af094a 0x1f8c6a650d1838a 0x435633d879ea1a7)) (q (w 0x36a46d9802b01cd 0x36ce3c3879e9b53 0x435e1ae81f905d5 0x2b8286ac36521a9) (w 0x13cc23150d98ff2 0x196437750db8c9a 0x38459850dd8d02 0x37ee6fd85be9663))))) (q (q (q (q (w 0x104286fc3551b65 0xc72870c3810ffa 0x8b431150e3878e 0xef41e18252a1cb) (w 0x2d72874c31d21cf 0x12ac36650eb85b2 0x1e2c6bf44a38946 0x12ac3c484729aff)) (q (w 0x1f22876c7c90f8e 0x1da487150ef8d46 0x43c60f08ae0a1c7 0x43c2858c3592161) (w 0x75c4bd50f18aea 0x1fe43fd89cca1e7 0x1da41e387d6a1eb 0x43e638f8600a1ef))) (q (q (w 0x43ee4dc87f9137d 0x357287ec6430c01 0x319c20540fb81f6 0x17ac87e4c6783da) (w 0x43f609083189abb 0x118a87fc3a310c5 0x346468051018caa 0xf02680c805058e)) (q (w 0x3466207841106fa 0xac415d8c0b1d19 0x199c7bd4d199a32 0xaec1e04e8d80f2) (w 0x180a881c40b0822 0x441632d82050d0a 0xbec58a82db1f59 0x2c563a1838105ee)))) (q (q (q (w 0x103a883c3751f59 0xdd4884c3c11f5a 0x442e3f29103070a 0x3fa2568c1d515a1) (w 0x3eb458c8fff0f22 0x438456f82b1114e 0x3eb27f4c7430702 0x4386208840b077a)) (q (w 0xdd46838fad1a7d 0x179c2fa4d3fa1c2 0x1c7416d8d22a21b 0x2b663868ad8a21f) (w 0x1e92888c07f0061 0x19247a2511386c2 0xd441ae88629e8b 0x85467a8a22a22b))) (q (q (w 0x446603c8c80a22f 0x6aa2fbc5e70bed 0x43cc4c4511b9f9a 0x74c4a14b3f967e) (w 0x7744a250f38396 0x52a879d0f312f6 0x19bc2fc511d80e6 0xf441c48b028bf3)) (q (w 0x30c0c44b0387ae 0x2d761128b5c8313 0x440c1b983832211 0x45458943738fe2) (w 0xad415f82528707 0x1d141048c029627 0xf541e78252a213 0x432e88390caa23f)))))))) (q (q (q (q (q (q (q (w 0x12ec883c4bd0fa5 0xf4445f51218896 0x448e3338468917f 0x1ed437782911779) (w 0x1d0c34384eb09a6 0x449e43a895ca24b 0x1bb25aec2d916b9 0x13fa894c4f30cce)) (q (w 0x44ae23484650cce 0x44b61ae81f905d9 0x250a897c2e11539 0x2b2898c1e103d6) (w 0x1c9c47d40998132 0x2d0a899c655153a 0x9f410e5135855a 0x7dc33685f4a26f))) (q (q (w 0x3fa63fe8fe8a273 0x438287ec22521f9 0x329c58350cba196 0x432a653c7430702) (w 0x91a865c7fd03b6 0x8247ff86611f5a 0x1840878140a277 0xefe15d83be821f)) (q (w 0x8f4122865b0425 0x46c090800ea27b 0x450635187c4a27f 0xbb28a1c3d51665) (w 0x1aa41f8514584c2 0x20145f046a98f8a 0x447c0ac825297c3 0x451e35186ce82b3)))) (q (q (q (w 0x45264158213047d 0x1b0a5b7cb6f2265 0xac4635513389c2 0x43868708c8b2297) (w 0x5128a6c2390295 0x188a8a7c11103ae 0x187a747c6531d1e 0x3ccc018515198ea)) (q (w 0x99c1e84f338c0a 0x454e3b4831b047a 0x4556274841d08c9 0xb6413590e9103d) (w 0x79c40190e0a2af 0x38ee71d8c0aa2b3 0x3f5e1008fd7213d 0x185a3bbc7ff0eed))) (q (q (w 0x45407346179566 0x38ea073c0bb0012 0x1fa45534e3b85b2 0x2a563ef8a94a2b7) (w 0x3a528aec0111031 0x8146084e958ca6 0x29d653a88eca2bf 0x33728b0c6af0c3d)) (q (w 0x3f8417d51639566 0x55e16e80dd02ae 0x1baa050c1630141 0x1746be4fe18d6a) (w 0x35f63fc8e5880bb 0x328a646c69b1919 0x1a3c1294ca3871a 0x304660882528d1f))))) (q (q (q (q (w 0x35ea8b2c1ed1fd1 0x30428b3c655087e 0xa2c5de8fab1976 0x1984608c243048e) (w 0x3a7d5c20900f2 0x1847a751698212 0x30266048c269e9f 0x45ae070838905ed)) (q (w 0x11d4259842508d9 0x223c484516d9c32 0x13628b8c3f522df 0x1eac301517391fe) (w 0x30461048c10a2eb 0x3d7a8bbcd97228d 0x95c3674f5f8ebe 0x180c0168ff0a2f3))) (q (q (w 0x1c7417e8ff18c0e 0x7dc7b3517b8e32 0x393c6e64f678542 0x1f12727c78b05aa) (w 0x804129517d8e06 0xe2417d82f705b6 0x17615e805ca2ff 0x4606301841b0d29)) (q (w 0x2b5c38c909f0c0e 0x824334873f15fa 0x1a7c10b8610a307 0x3cf633a8f3c8d3f) (w 0x46162b6857308f5 0x1f128c3d16f07ed 0x1aec3ee51898502 0x108e1058422a317)))) (q (q (q (w 0x346a787c5751e1d 0x79c8704d1b9bea 0x8248bd8bf69beb 0x339c7c950e18cbe) (w 0x1adc3b29032a31b 0x1a0c20d8604a31f 0x464e2a88578a323 0x427a870c73f21c1)) (q (w 0x1d7471351958412 0x94c60291609c4f 0x11ea8cbc71f0f22 0x451a8ccc56b0ae2) (w 0x12cc2255147854a 0x170a8cdc46908da 0x1adc223519d8856 0x82c20f8604a33f))) (q (q (w 0x3a3a8d1c6612343 0x447c4754e8f844e 0x1c3438c860691d7 0x469e105841f234b) (w 0x3aca758ceb119b9 0x31c400751a983ee 0x12cc7c9846ca357 0x8ba8d6c44b22da)) (q (w 0x46be12382430516 0x3a328d8c65f1939 0x4466279911916e2 0x46ce5ee8a6f1e29) (w 0x11ea8dac4eb0ddd 0x1d8c74751b78b3e 0x46e6329877e9d1f 0x440a1b9c1e706e5)))))) (q (q (q (q (q (w 0x31ac20851bb98d6 0x77c8dd51bd83be 0xf2c158840ea377 0x3a7c75551bba376) (w 0xaec15883c1206e 0x3aae55389e09d3f 0x3aac81bc65f0efd 0x46ee0ef91ba9d57)) (q (w 0x1b4a8dfc21910e5 0x315452b51c189b6 0xfda52bcfaf05be 0x375a62ac1c9055a) (w 0xc947ab42a38546 0x19547be4f57859e 0x39e61568e78a387 0x2b3a87fc39d21fd))) (q (q (w 0x3a1a567c57506f6 0x19848d351c5875a 0x106c87c87b2a34f 0x102287cc7410d1a) (w 0x471e163868921ce 0x2c621dfc3bf0815 0x3b641e051c9851a 0x1f542608d4c9db3)) (q (w 0xa5c18c51cb8f1a 0x473e32e8774a39b 0x2b1420582690781 0x9a61c381df170e) (w 0x1eda233c42508cd 0x18e451351d18f1e 0x8443034a279432 0x1d0478551d3883e)))) (q (q (q (w 0x47567d682449e17 0x475e50686371411 0x457c7d68c05047d 0x3ffe2f58fff0412) (w 0x3d1620f820b1e89 0x475603c8c0523a9 0x1afa8ecc4271c31 0x29b486751db8522)) (q (w 0xa4463c51dd969a 0x31e68a886228523 0x1ea86ec4f321b9 0x87c8a451518082) (w 0x285c3188a14a293 0x3cb61948f2c942f 0x1bba5e5c41b1795 0x459a8efc4eb0d0e))) (q (q (w 0x5842ab516780ca 0x3b028f0c7130e1e 0xa2c3734ec18d5a 0x1ad635a86e4a3c7) (w 0x1bf28f1c29723c5 0x15bc3dd46fd959a 0xf4c54d51e58f1e 0x2a6e0d690c487a7)) (q (w 0x305a74cc6431d31 0x32fc4874c178d7e 0x321c7594cbf8f66 0x43160888148990f) (w 0x1a3a8f3c8192229 0x34944cb468f8f22 0x47ae43c8e86a3d3 0x178a487c48f121d))))) (q (q (q (q (w 0x1a3c3dc51ed83c2 0x305a347c37b0f6e 0xd0c1c84c17a396 0x243e48787b28723) (w 0x1a3a8f7c2a52229 0x1a74850468f8aea 0x44488d8c18a143 0x21424f4c1987b2)) (q (w 0x1a3420d857709da 0x446e8db85dc8aef 0xbba37ec6fd17cd 0x2ade16783a7156e) (w 0x411a045c49d0115 0x1d8455f449d8b5e 0x36e63b58db8a08f 0x46427eac2d91fa9))) (q (q (w 0x1f8c6e751918cb2 0x418e3a990629b9f 0x408a636c7f118d9 0x1d2455e50238ff2) (w 0x2f663978bd8a3e3 0x3ea878c7f921e1 0x7ac85940fb8eb6 0x473e39e91cea3e7)) (q (w 0x474a7abc7551ead 0x1fe486e51d38e8a 0x3cb63998f2ca1bb 0x3b026dfc76d1b7d) (w 0x16e45df4ec18c9a 0x40c639c9030977f 0x33aa81ec7572079 0xc945354ceb8c62)))) (q (q (q (w 0x2d963a88b6494d7 0x2962855c62b2155 0x1da44774a598ea2 0x381e3b58e0691df) (w 0x30a283cc76f20f1 0x1d442c44c298e6e 0x44b639c912c8b13 0x2f822fcc7350bf1)) (q (w 0x1cdc7204be183ce 0x444e39b91129c83 0x282613c735184d 0x2a1c8c140a1801a) (w 0x1a7e3ac869ea307 0x1a3a8eac65523a9 0x1cdc7e5468f8e82 0x382e1928e0a9f97))) (q (q (w 0x3ff230ac7550c29 0xcc47d14ffd8b4e 0x319e3f88c669f47 0x9a2887c2d9221d) (w 0x1c348bd42698fca 0x471e3fd91c6a2f7 0x3ffa74fc2c71d3d 0x1d448ee4fff8c92)) (q (w 0x3b5e86e8ed6a3bb 0x301a82dc73320b5 0xc9c5c44c07842e 0x433e3a890ce9713) (w 0x393a868c33721a1 0x18ac6434e4f8762 0x2ade1928ab6990f 0x3ed2047c1af011d))))))) (q (q (q (q (q (q (w 0xe3457d41af8e6e 0x18bc81e4fb58e86 0x1760e6805ca07b 0x3402055c1e90155) (w 0x1d646034d0183b6 0x393e3aa8e4e980f 0x3e6a229c70d08a5 0x1fd47754f9b8ebe)) (q (w 0x223c57150dd8e76 0x34160d68d0495c7 0x47128fac1d71c95 0x298c43c91f78b2a) (w 0x1ed48098410a3f3 0xe9c19291f8a027 0x447c6658158a3f3 0x35c66b88ac49997))) (q (q (w 0x6a28fdc49508d9 0x3ec423251fd82b6 0x403c88d51ff8296 0x46642d48e48a237) (w 0x1bf41f9511ba236 0x3d5c28985c28dfb 0x24fc49c887d11ca 0x183c4748f56a403)) (q (w 0x4804743850f0a22 0xe9c2f3869b0c56 0x16ec1ed918aa403 0xa342a887d887b7) (w 0x196489286e70af2 0x1acc7b18e590d02 0x1f843c68cb5177a 0x3d8e03381428b77)))) (q (q (q (w 0x22ec60b834307b9 0x462e43e8f56a24b 0x13cc5de86b30dc9 0x1e343f085bb196a) (w 0x16842ee45bb8d02 0x137c7a352038ad6 0x5960b285569e8f 0x48164b7862d12e1)) (q (w 0x1d0c5de8d6b04a5 0x18ec31689e29ad7 0x278431a8a14a40f 0x34cc50b5207a40e) (w 0x1c7c38887b6942f 0x48260778f569a67 0x482e4f2863113c5 0x43764fb90dd13dd))) (q (q (w 0x21b2906c4e70bb5 0x284a436c2ef0736 0xfda907c7f90fc2 0x43248f7c3f323de) (w 0x68483480aca423 0x26c0d541a182b6 0x472420852138b56 0x13447d51c98816)) (q (w 0x84a747c6531d1e 0x485611f882b04da 0x1b3290bc28d04a5 0x471c37744cf899e) (w 0x3a563fb8e94a433 0x261290dc2a92191 0x7440d0521d8aea 0x486c1fc41a180fe))))) (q (q (q (q (w 0x19c4267521b87e6 0x218a267d06308e6 0x445290fc35706d2 0x926908921b0492) (w 0x1bf2908c53712cd 0xb44177521b875a 0xbac12b83f8a443 0x6d45c4522386ba)) (q (w 0x14ec4fb5225874a 0x14ec86e89daa44f 0x2ada86ec5390a6a 0x25a2914c35d0552) (w 0x14ec67f50dda1ba 0x1ff40f391c899ff 0x11dc2de4387870e 0x8c05645bd88ea))) (q (q (w 0x20c406b40238052 0x42c89740d7901a 0x1462618050901b 0x2b2165cc510595) (w 0x1ff48e44831812e 0x122c25b847aa25f 0x48ae277847aa393 0x2062478c86511e1)) (q (w 0x48b690f80cf01aa 0x11ea917c7411d31 0x3c8490e9231a01e 0x2612919c34f06be) (w 0xa4c683523583c2 0x40c291bc40f0822 0x1a0490a523981aa 0x30163278c050dce)))) (q (q (q (w 0x48ee126824f07c1 0x48f6126824f07b9 0x277a65ac71f1969 0x380c7f0523f8a6e) (w 0x3b127f0c3751a0e 0x138490c52418b3e 0x11aa90cc2c70cce 0x344796524389c2)) (q (w 0x314c8a8913ca48b 0x452410f8b330cce 0xb1c8658cab21ce 0x14ec9084cab849a) (w 0x45261c09194a197 0x17627e1cfc32415 0x30cc624515189be 0x463e2d4918e9867))) (q (q (w 0x9126b5d0411ad5 0x121c20c50418592 0x44660f69118890f 0x43fa8cac533247d) (w 0x482e1fc83f30552 0x484634e842d1501 0x244291fc64708d9 0x341a923c17702ea)) (q (w 0x2c4208840f0532 0xa66162807303d2 0x2442924c39d1041 0x138c7b5524b819e) (w 0x30463308c1089c7 0x145638285150c1d 0x122e247848b0c01 0x3dae4e8862d139d)))))) (q (q (q (q (q (w 0x49364c68631131d 0x493e4c1863d131d 0x49464e9863113a1 0x3f8a929c0f71ead) (w 0x4046ef4fe386be 0x79485952558b2a 0x495e1508f48a167 0x35aa92cc0d11221)) (q (w 0x1db4849525b84a2 0x2dc06b5093844e 0x497e030800ea4bb 0x4986507853113cd) (w 0xabe157881710d1 0x21a60e181c91285 0x35403e80590039 0xbb200ec1fb082e))) (q (q (w 0x21540fd882106a2 0x44b439c821d210e 0x2f3c07d830d0206 0xc94167887d104e) (w 0x1f625e86be80b3 0x45ac1598a8d0479 0x1cc0ee807f040e 0x87608c8aba8207)) (q (w 0x1dbc63487212051 0x105e1b08bf08567 0x2a363b78b0d15cd 0x438c5e7c71516bd) (w 0x49963898e50a4c7 0x1afa48bc9170ee5 0xf5c25e8e450cc6 0x149477f87d70fa6)))) (q (q (q (w 0x3944932877f0e1e 0x39162d2876f0fd2 0x41e41cd85810f91 0x142472f52658632) (w 0x342e3568d0aa4cf 0x105a934c7130a49 0x3a20bc1b5075a 0x49418e526b9c3a)) (q (w 0x49be328861ca4db 0x49c6331857f1391 0x11d427586c301d9 0x162c2e840ed849a) (w 0x228c2af80d68b17 0x1b1c72052739026 0x29b449887c524eb 0xbbc55b886b104e))) (q (q (w 0x1d543c18737059e 0x48362d5920c956f 0x447c16c8fd7063d 0x3f5e1c182252086) (w 0xfbc4f78b8f13f1 0xfd415689f51eba 0xd7c0df8885124a 0x49e62298ae6a4ef)) (q (w 0x1c3c389855708f5 0x3b48b6819f0332 0x2bf403c80370406 0x49e407f8f9d1f42) (w 0xfbc33282bf0af6 0x27bc0b687630f7e 0x1b4a07fc11111d6 0x2b9c01b8629196e))))) (q (q (q (q (w 0x2e3c4fc873b13ea 0x221c4458a4f120a 0x27d415684db07ea 0x267408881c301fe) (w 0x3fe1af89ef006a 0x1e40308e81001d 0x16dc224419980da 0x45ca0cfc5290a56)) (q (w 0x33744e4894d169a 0x32dc4f883c903a6 0x197c11b8c9b13ea 0x3c4ed86290cca) (w 0x1c541708afd15ce 0x423418e8383042a 0xdc4f987510ec6 0xe6c07f48eb8222))) (q (q (w 0xf244e48a7f11d6 0x26bc4c281d3129a 0x72c0a38fd71f4e 0x27b207fc111218a) (w 0x1ca453488eb8a62 0x44453f89ef1552 0x1c5457e89da9faf 0x3fc4fd8aa91fae)) (q (w 0x27ba07fc1110ec6 0x3d743d08e9d0b92 0x239c4fa8a4f1276 0x1e0c1b088af11c6) (w 0x1cec4f889f919e6 0x2b9c7c189af0e5a 0xe6c10a82371862 0x30f418f89c913f6)))) (q (q (q (w 0x27b41708d611552 0x1840cc800f13b6 0x27cc07f806d00f2 0x3fe3b18111006e) (w 0x2e9c3f38c4513e9 0x23fc49d87db13f6 0x27e46798b4d11ce 0x1dfc7c1873b13e2)) (q (w 0x85411b839b15ce 0x27cc18f831d13da 0x2034170810b1d02 0x18400789db129a) (w 0x1d8c036807900e6 0x39da0ccc0ff133a 0x2b9462247db8cca 0x7ac4f6894d19e6))) (q (q (w 0x27c422989ef1c8a 0x114e4ed89f30e7a 0x5e4309869d02a1 0x24c44928841169a) (w 0x37943d2841508a2 0x30342f3866f054a 0x27bc32f856513e2 0x1cdc2298e5115ce)) (q (w 0x3e9c4c2897d135e 0x854112839b10de 0x26743b1831f063a 0x32c0a481ad01fe) (w 0x22fc12a8199028e 0x3e2c4fc92631392 0x276c3ed89f50c66 0x372c20ac03713e6)))))))))) (q (q (q (q (q (q (q (w 0x1de408c85d11016 0x27dc4f688d10ec6 0x1e9429e8531125e 0xf8c36281c30aca) (w 0x171c33787350f32 0x45c2229c9db09aa 0xe0c1568c450736 0x51c143886f129a)) (q (w 0x78429889ee850f 0x4544f6886f0296 0x27c40cc82870232 0x30ec5378d88850f) (w 0xa840aa43838f32 0x85422a81f70daa 0x2d346798daf1d66 0x1cd449588db124a))) (q (q (w 0x31144a686390cde 0x14e44b4892d120a 0xed410b8eb082ab 0x1d5477d46138eaa) (w 0xa4e1498ca48ef3 0x59a406c7e31ac9 0x65c061834502fe 0x9b40be8030981b)) (q (w 0x117c007824f04e2 0x149477f869308b2 0x1edc3dc870d0e82 0x9c60618197181a) (w 0x1b4222cc83d13cd 0x3e444874c3da2de 0x27b2652c73b09e6 0x329427e86df1f1a)))) (q (q (q (w 0x1cec3d9847708f2 0x25a2652c78f0ad6 0x35964ed8d618a72 0xab434d8c3d07e9) (w 0x27cc4fa89fb074e 0x1d8c4da89c9129a 0x13cc789890f239e 0x19b46528d651dd6)) (q (w 0x1cec3db87b3069e 0x6b43c7847913ee 0x75c0ed85d9098e 0x30f62b585dd03b2) (w 0x25a2652c53b12d1 0x1dc46b2c9db107a 0x17740eb8c3d1b97 0x474c4d74e458ad6))) (q (q (w 0x11745a1890f1d63 0x1d2c318870d0e32 0x3c4f98f770a4e 0x41841568163032e) (w 0x27b44fa8b551e56 0x1e3c4c289c9129a 0x75c0ec8c3d194a 0x17740d681d103b6)) (q (w 0x15ac2ec8e4509e6 0xd140be8146832f 0x149c386845f0f6e 0x141c5aa82710a52) (w 0x13cc0cb878f08ee 0x9c62b585dd0bb2 0x59c293800d0891 0x112222ec345181a))))) (q (q (q (q (w 0x1c347b8445f9dfe 0x94a22ec45d0f6e 0x3bfc09484491b7e 0x1a2436f8f770a4a) (w 0x34cc3db87b90e1a 0x141c5aa816102fe 0x65c2ec85dd08f2 0x57e2b5878f02be)) (q (w 0x1ee41de86e30811 0x30c606812902ce 0x11743b58f771dfe 0x1e3c23c850716aa) (w 0x17740f381970bb2 0x1a4c27c81f10ad6 0x1edc3dc824f0e82 0x3ddc0618c0d02ce))) (q (q (w 0x11dc23c845d0ed6 0x15ac2ec85dd0f1e 0x5865aa8507032e 0x5840f2815f09f9) (w 0x17642ee847708f2 0x3d74502415f8ad6 0x1a261af8b6682c3 0x20d4577832d1a5e)) (q (w 0x4643db89b50e5a 0x35f47bb89fb181a 0x3b144ce89851392 0x7ac22e84fd0ed6) (w 0x2d540af8f2503c2 0x1e3c23b84790a0e 0x15ac2ee81ad0bb2 0x117647c815f832e)))) (q (q (q (w 0x243a0bec34502f9 0x17643ba86df0cbe 0x290c28d46df8f66 0x211c42488b3127a) (w 0x1654080842b0322 0x26d44f9814d076e 0x1d8c3af855713f6 0x1b7c38d87470eba)) (q (w 0x26744f689db13ee 0x1e3c0af845d106a 0x65c2b585dd035a 0x243c7c889f6829b) (w 0x57e279878f0ad6 0x26d222eced503e1 0x14ec48889ed0c7e 0x43744f646df81a2))) (q (q (w 0x1b7c31889f320c2 0x2c1c7928969135e 0x26140b3815f08ba 0x30341a2817f02fa) (w 0x27d40cb85dd0aae 0x17640a684f309ea 0x1e3c2b587b7069e 0x38a404989f282bf)) (q (w 0x2446a68631136a 0x26bc45d83911686 0x3eac4c2874d13ea 0x3c940f08b39055a) (w 0x473c4f689f7194a 0x41ac0af871b0a0e 0x1e3c23b87b7121e 0x25342ee81ad0b8e)))))) (q (q (q (q (q (w 0x13d44fa8197133a 0x15ac2ec814d09e6 0x329489a8b388123 0x3ddc4c289ed0e9a) (w 0x6b42e38c0d02fe 0x1c344fa894d0bba 0x1e3c389855715de 0x20d427987411a62)) (q (w 0x17640a684f50122 0x1d345a1415f8ad6 0x9c44c282ad13da 0x6b42e381e11672) (w 0x2bbc4fa894d0bba 0x20d427987411a62 0x17640a684f50122 0x3ddc4f6417d8ad6))) (q (q (w 0x59e0b3853b0186 0x27ec4848ae30fad 0x272415688c50daa 0x25a419a816703ce) (w 0x19b4349824f02fa 0x155c698815f0f72 0x1cb43a0883515de 0x27d4048870d0e26)) (q (w 0x13cc27a894d133a 0x6b42638197029a 0x1e3c23b85dd0bb2 0x6d44a240918ad6) (w 0x1674048414d838a 0x27da0b3c7fd02bf 0x1c3484a417d91f2 0x8f42fe821282ff)))) (q (q (q (w 0x35f46554197848a 0x19404f829f0d7a 0x87c5998c53032e 0xe141fd84011a0e) (w 0x1da43b687b70f66 0x15ac58384790e1a 0x76c0b387fd0f1e 0x4aa04fc1ed03de)) (q (w 0x314c170819700ca 0x341c10f8b330636 0x1ecc1c283fb0802 0x27b2095cb070f6e) (w 0x48543dc41978a76 0x89c7d783fb07fa 0x9c63a087150caa 0x20d414fc19712d1))) (q (q (w 0x15ac09581ed02ce 0x76c0b387fd0f1e 0x43da04fc09f03da 0x1cec57c412b8b3e) (w 0x25ac4ee8543140a 0x59e0f687fd02ce 0x20d44b48af919fd 0x32940b381ed0ffa)) (q (w 0x27e04f81ed02ce 0x27c0b3c7fd1a7d 0x25a472b9226813f 0x117621a8524868b) (w 0x277236fc5a322a1 0x23646d746e38a86 0x1ed448a866d121f 0x27cc39087130ee6))))) (q (q (q (q (w 0xbc69891c30a4a 0x168c90c8071086a 0x190423d8421084a 0x1dbc04f87fd0826) (w 0x27dc7bc89fb0e92 0x3a210c9f1208e 0x10d42328e2300e2 0x290e2d1863f09be)) (q (w 0x27ca571c54313b5 0x2c64482827119d6 0x1dcc15082b11236 0x34c44fa90e70812) (w 0x1ee433691c70d22 0x2b8c521847b2332 0x1ff469f809f0842 0xcd47bc89fb0e92))) (q (q (w 0x411c4fb89af0e66 0x466434687b884e3 0x18fc007442188f6 0x2b8c521841f1c46) (w 0x27c13884210b46 0x27e3fe904713ee 0x20ac59286291da1 0x47c166800f05de)) (q (w 0x87c599831b024e 0xd3c1fd84011a0e 0xcd439980d1013e 0x37d44c2876f135e) (w 0x27ec3a487fd1a7e 0x27e82389f71ef2 0x3fec6d4811f21d1 0x1dbc6fa809f05b2)))) (q (q (q (w 0x1ff41a289ed12d2 0x9c62d1845c813f 0x10d4711863f24d5 0x45021a2c5a309be) (w 0x168c72444218772 0x27c0f6816688bb 0x59e3928626813f 0x1492313c76b0a4a)) (q (w 0x1d0430391a50e4a 0x2c663b390329487 0x2a7a5aac4b308f5 0x3b6a606c91b120a) (w 0x3f1c0464c3d8b46 0xa6491b8d4309e2 0x2e1c0a583851a0e 0xb140398411081e))) (q (q (w 0x11ea14cc1ed0ffa 0x410c09e84491986 0x9347f4913d180a 0xa6c5c3829304a2) (w 0x7b43fe82b1081e 0x21642b5847a84a3 0x1ff414c825109fa 0xa663868a7c84a3)) (q (w 0x26bc53ec91113ed 0x1c7c30f8629136a 0xd3c1498fe9013e 0xac4207829b0822) (w 0x2bba602c1ed0ffa 0x187c31489b514fa 0x397c60287b30e22 0x43470685090532))))))) (q (q (w 0x15c442c848f01d6 0x3b8c04f80cb04a2 0xd3c5c382931fd2 0xac4207829b0822) (w 0x512128c1ed0ffa 0x9460f6825116f6 0xa4c1288fc72035 0x9460f687fd0562)) (q (w 0x7b43fe8d071e41 0x1ff40af825108f6 0x18a4521904e84a3 0x290c6ee89b49487) (w 0x149c077904d0e66 0xa438736 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3456776133339891872641972057149234950594150404),(14,126034243265919892595023877),(17,7674732831760427630725),(26,4685909879624235917343),(27,136904701304982),(28,1121523315238166681),(30,108203214755541699262603271),(35,113260906135695),(36,1035941177416278159),(40,72240955565824604694970503),(44,71946858848762099119217665269201018926),(46,779210157246783623),(53,1044947826981871749),(62,1080995317645107374),(69,130302598054029),(71,5801001902343641559859117187842065),(72,1153060607929073883),(73,130857387729079),(74,370272078236985594391291418254612587675654),(76,62870599701049876713406600),(79,139103321989303),(80,68010157747890537482051728),(82,11806208971939372064785),(85,58337533764408135539343493),(92,9187586565073144701025),(94,8191075032088595030158),(107,1033125766064871882756),(115,824244503850426503),(116,98966516727957),(118,628946386297930151885490462885),(125,11437373172956122243091),(127,136901479882905),(129,815237854485684357),(130,13872496536165877743671),(135,720663361822556295),(149,77380661420837475651690679),(166,711647910324084761),(168,23576857594774246954082331),(169,38387564200851427920691238),(170,943348093036750813585996324929),(171,6936791010669057196179),(172,549700692219197856098387468438),(175,1153060607929049303),(176,1085491219616694358),(178,75566055071195379099197599),(179,9076870067984168173734),(185,2576175538829464527169595507990557),(190,16644751560),(191,134702926586022),(195,67405731727066671241920652),(196,66497856775238581576958099),(198,61964717119179488180207756),(201,26125390024826175387184786943403835493996145197060),(203,14362288153),(204,136901479833737),(206,9445818456959444656288),(207,609136020496080754006604038278),(208,557121078272726585324201902213),(209,77378373745324965554774164),(211,68010268423848631332905102),(215,4237560836368527116421913098799508570543112198),(224,711654512695975969),(241,9445602263833278390417),(270,8523364151435908800665),(292,1000352270494138369670474276896),(293,220455974060076),(296,76472860093845647604064409),(303,107598678058756990325727277),(305,968378385771577497),(308,9408979022450967945369),(309,1098977826827509908),(312,9076811512392852299977),(316,87971199107217),(321,93696104703966975552249871),(322,108203214755541699262930991),(323,338959124163204296598514959716812189040672),(324,128452426897000134244352014),(328,8560329707621518287023),(329,1153027619224346784),(332,1153060609405583580),(335,14362542201),(337,2576138394884560044429112944885777),(343,4132331908230449299472),(345,9408852905718818807991),(347,106115355779217),(357,76775644847480476873769104),(371,2140065532221906542598),(373,11363464596172608667668),(378,14130714927699797540944),(379,103366241058964),(384,9335065917328211574932),(388,11437274089914821238809),(389,2576165636820418230639172333789222),(392,86869942214751),(396,104465886920854),(400,99517413433477),(401,74356870862035935812698271),(416,130870721258093759498174490),(418,8560302678328783478967),(422,1022421581635739802),(441,140202833617053),(445,139100905914525),(449,564539045921101142848696713247),(451,9335151503315935174813),(452,103915996954781),(455,224851335888900),(456,7084410015749225414812),(457,1135012671898681500),(459,1135011022027219100),(460,314474553079800153585719427120),(479,9445602263833345523871),(480,140200686117036),(484,869282149525799048),(488,140200551833772),(489,140200551743647),(493,9408965512752537133215),(503,139104932995255),(522,77078208379801859978895510),(523,21104030036378428360342026496738844697),(528,115457101795695841719476255),(529,1031436478277263525),(532,108203214796074095909396553),(553,332148824526790368140454508011092009517085),(555,2576145827361938038853907807453232),(556,136352864600089),(557,8707894637619850805385),(558,9445746393866841956512),(559,609136020754357694537387278535),(560,108203399286036679835312166),(563,574473094674898860917516206212),(569,224306412503116),(579,1459226207484157956),(581,9003056068993060839629),(590,1148538315932745878),(593,13577312604388730724423),(594,13577312602189103489072),(595,111225344864159682557190192),(600,16711983287),(614,14093884489946423287870),(615,555404300916011507175164874957569668005961),(617,77380587593335931865243849),(619,3320765255821304053764),(620,111225344864159680946511889),(625,8560329695528098078856),(642,1801492083522560018),(650,886400735498763035596999549011),(659,122060220711062),(662,1148536115969646727),(675,9445746381770133455005),(692,3542193746400837730332),(699,9335083938325132976273),(701,138553499295900),(703,136905372795073),(705,1783495277937418316),(708,14093884496543895789647),(709,106389051208812818512216095),(717,38084668604606074516504606),(733,77078356138428975835324597),(734,1008928926440464542),(735,1071984270166769830),(737,13208440776058035019846),(756,224307217989731),(763,107598678058758090038738980),(764,107599010140684363212816420),(770,1062977070777794724),(772,1747451633954234372),(777,314473646274736963223181254703),(778,38387896242220013063675951),(779,115759001155155279460483110),(780,1080995317846433966),(781,1121523314164293758),(784,14093884498193632993367),(786,1040456871738507399),(787,8781690632659889864870),(799,122060220588179),(800,1153060606586691772),(802,16711999717),(836,21103948891881104918316399135075590173),(839,9445872502354197463197),(842,1135039063399170237),(847,108203030288100962167349295),(852,34897433063229171904128354538608574977789959569464),(858,77380144848956864553672879),(879,9445746396616157946057),(881,963880279540940825),(894,21103847425351937794003856275733217300),(901,127243944051482240049889330),(955,1121530463808921783),(956,11437553313092724842521),(958,8302025743298779676831),(959,17181909224),(988,1153060608667254972),(990,1148536116574019782),(993,1002839635146589524105638330372),(996,1720444884026638398),(997,1445725306757038142),(1004,1153061708313116862),(1005,17114800369),(1030,631425893449107672498691563726),(1031,93696436745360301518741529),(1032,216055242866692),(1033,218254266122244),(1034,1153027620096827559),(1035,213858904293420),(1036,222652312633348),(1037,3318039),(1038,77682782190775290553606280),(1039,628947897897755379059177734292),(1040,216057927548972),(1041,1032479775975929095683020595220),(1042,1121523314164293729),(1043,3547445),(1044,720662262310830213),(1045,127555161342085),(1046,3318031),(1047,3547409),(1048,62870046294216368882516103),(1049,63475357754257671850197139),(1050,16980549752),(1052,3514649),(1053,3547417),(1054,16643596313),(1055,139653412757623),(1056,3547421),(1057,85765463941141),(1060,3514655),(1061,3547423),(1063,3219749),(1064,3252517),(1067,3252519),(1068,9445746396615688069273),(1069,126035017979635242799349786),(1070,213861052039244),(1071,217707194990636),(1072,216060075294796),(1073,222105241501740),(1074,224854020571180),(1075,33853944789827131569438764),(1076,702640713217089569),(1078,51180267763613152794333976917988253716),(1079,86321931657350),(1081,2140029502323630850052),(1082,99516339626118),(1084,3137847),(1086,3547447),(1087,1787978535861379090),(1088,126035018231867610875183154),(1094,8191322730618124664967),(1095,3547457),(1096,8191322753158112985223),(1097,968389931113570457),(1098,3318085),(1101,3252551),(1102,3318087),(1103,67103316016415098771914884),(1104,51177630844839428511210078645851930630),(1105,217709342736460),(1106,3318111),(1107,1153060604975915181),(1110,38388006967746293204910118),(1111,38388006967746293205008422),(1112,3383639),(1113,3449175),(1114,933445177517486532621052477519),(1116,2454463750953809455401036138545184),(1117,864795044384989340),(1118,1044962122311327879),(1119,140200014872726),(1120,192970331111500),(1122,2576165636215955190224169480749087),(1123,51177630745803016331848049084952788996),(1127,2292179711696774801765023678332960),(1128,3514721),(1129,8892362091551219843205),(1130,93694961046367352297766943),(1132,3416421),(1133,3449189),(1134,3481957),(1136,3121511),(1138,3449191),(1139,3481959),(1140,2941239),(1141,14362091593),(1142,14020088513050473963580),(1143,9408965508355497320620),(1144,33854018585804027250196524),(1146,8560329705973257527462),(1147,2393485283571957786742675004956694),(1148,14362935417),(1149,1044962122311188663),(1150,96718751605150747711701024),(1153,2393604140929220610521119093817382),(1154,3481969),(1155,130871791421452713095258162),(1157,124826092412252981700476978),(1158,38388007003766291043885087),(1159,126034796825896133352792132),(1160,4464580473187998277652),(1163,14056963984600561680440),(1164,93696437038111870624899103),(1168,9408969986663605567636),(1169,314474553264218049226603929629),(1171,9335115478367811158180),(1172,1148518522240204950),(1177,3137845),(1178,2454463750953809455402135918673952),(1189,77380661425339424065429681),(1200,74355948353677314230747160),(1214,810733703222796349),(1291,1080990369707925609),(1299,9150666049822886010953),(1302,134702322122872),(1305,96716463916146683877253149),(1306,13422764129),(1307,15033376855),(1308,15034138745),(1309,1107989974220185750),(1310,103366241001605),(1311,14093884498194169839678),(1312,14093884498192558907423),(1313,23204159863603660632508157977928534882441059311669),(1314,2353039321721917269672125079879748),(1315,1103494072113733764),(1316,3383607),(1317,2547993),(1318,14093884498192760234015),(1319,3416445),(1320,3121505),(1321,7564052382712138514580),(1322,918844288368115865),(1323,77077581330118790929023142),(1324,14093884498193834369086),(1325,1153061708313116883),(1326,93696289450634738238152726),(1327,7748648029807043665456612791214102),(1328,93696104730989123407880214),(1329,93694961032856553415680031),(1330,1148557009912430812),(1331,1148539965200285846),(1332,1148536116573626521),(1333,38388006895667805359087654),(1334,3383679),(1335,3137917),(1336,87421443301508),(1337,1013428127551529110),(1338,13614260143428863828028),(1339,2535603292889062664220725840937040),(1340,762606125262424593148619759641),(1341,130300450308196),(1343,1013397337601654920),(1344,108203214782563847118823494),(1345,14130750960895399886904),(1346,1148557007965921461),(1347,139104932864201),(1348,9150310206077084893214),(1349,3121473),(1350,9187523502031695700118),(1351,869283249036984350),(1352,5645379301272462032926),(1353,9445818456959444811977),(1354,9408979025203170083004),(1355,9408852909568585900192),(1356,140204713124072),(1357,11806776483217989402680),(1358,127005875388566),(1359,111225640025578959729721392),(1360,64987179143083960426365063),(1361,2548021),(1362,36572293687334791633207316),(1363,17181909193),(1364,1148518522240098454),(1365,1049444273005068352),(1366,9003074083391570256068),(1367,11363739315200122454036),(1368,13245199145770534174752),(1369,3137895),(1370,74357498236005668642955430),(1371,21104030014080092151882122247295901716),(1372,14130642861308592652320),(1373,1040449725517078678),(1374,14093884498194169970782),(1375,139104933036257),(1376,9187491976835109216406),(1377,14093884498194169970750),(1378,9445881522748867313852),(1379,999917328266420359),(1380,14093884496543291547703),(1381,1040449722094067847),(1382,3137857),(1383,9408979022453115568285),(1384,869283249036443676),(1385,2535603293493525574025291447631910),(1386,2629943),(1387,136905372737737),(1388,135802303979668),(1389,106115355779246),(1390,106115691282558),(1391,1153054008711544992),(1392,9445818456959310438560),(1393,13422764057),(1394,3023207),(1395,136905574121655),(1396,136905573867703),(1397,9445872508951536042172),(1398,9445872497403911602276),(1399,16980549684),(1400,111225861422538290530746416),(1401,3320765255823988736044),(1402,140754200461527),(1403,1107986125593690247),(1404,140754200461495),(1405,1098981675319402643),(1406,136905708437705),(1407,1153054008711561404),(1408,968384434159108228),(1409,9408699765738161021076),(1410,9335178524913699397813),(1411,9445872513898734166197),(1412,9445881489758954447001),(1413,689133215487098908),(1414,1108020212937572502),(1415,3088693),(1416,1148522370866495638),(1417,16174760113),(1418,1148557006153883796),(1419,1107989974219931795),(1420,9408979019154581078231),(1421,86321931657268),(1422,84122639171612),(1423,1108020210789826710),(1424,1044947826982305928),(1425,105015844151461),(1426,3416373),(1427,9445872508950931939516),(1428,9445872508949925167261),(1429,9076766473647195152519),(1430,100617327526020),(1431,1071984270166769847),(1432,1139511323186667673),(1433,104465886994582),(1434,14130498728525914570784),(1435,2352920464364654436887582388551712),(1436,88520954478656),(1437,725165861937872960),(1438,76473782561664169179316385),(1439,725163659088871452),(1440,3449209),(1441,299617156655956188533887336477),(1442,299616552193046385068060434461),(1443,20106967047816328580607980009158869009),(1444,8449622213886123122823),(1445,1013428126947205270),(1446,3383655),(1447,14093884494344469831742),(1448,77380587593335931865440464),(1449,116010759012502),(1450,119860794851527),(1451,74357940935341590908985522),(1452,77682560577619534917410966),(1453,9445872500154973159629),(1454,1148518522441351303),(1455,140204444647617),(1456,9445881507353287975065),(1457,314473344153958015459305963568),(1458,38388006967746293205024816),(1459,2576165636215955190226369040875551),(1460,1144045712428294318),(1461,72846562326919316090921136),(1462,77380144857964063808397509),(1463,1040442027123327108),(1464,9445746390018014355616),(1465,9445818463007429755053),(1466,9445881518900643610814),(1467,36572293687334791498874900),(1468,869294244422164616),(1469,118207768879236),(1470,84122774044702),(1471,968374537145335958),(1472,100615582834820),(1473,1085495066498482312),(1474,1085478024068251784),(1476,215421214167891416914290016281),(1477,3121461),(1478,2576175541247943486328691237552184),(1479,14020097521897922011165),(1480,11474437830878757224508),(1481,84121766518805),(1482,7416307274094698725521),(1483,136905574121703),(1484,106389051217826614903808017),(1485,905311496300576913),(1486,15348200035464847687728),(1487,21104030021515892747557267085877198886),(1488,711652310518341665),(1489,93696436785893249061896230),(1490,201766424133708),(1491,141303955308608),(1492,314456417236916848212670988320),(1493,2576175539735826751411898984890400),(1494,33854018585810625662386222),(1495,96718751479049957943935007),(1496,9445881522749001547998),(1497,1108003719927357575),(1498,9003042535651304448173),(1499,623995533130310267332200071364),(1500,130307698565256),(1501,9298240007367881752712),(1502,139100905971886),(1503,9408979020803177095327),(1504,93091568025198314727579684),(1505,15385147574505182167100),(1506,63145550647122476797166260155119534116),(1507,1121496924677243028),(1508,1139531116677685405),(1509,76473561146694288360972489),(1510,93696104730989123407880230),(1511,140204444229811),(1512,11437553318590417379366),(1513,604170053135926692917126078488),(1514,100617327853740),(1515,1139511323186667653),(1516,14020097521899533074524),(1517,76473634987712128990462130),(1518,14020097521899197399100),(1519,314474552489270129104798400543),(1520,1085491218207924381),(1521,309521886338924824917369618461),(1522,2352920464969264934159934936088608),(1523,2352920464969264934159934936055828),(1524,633898146676441616215547707565),(1525,9445818464106941382829),(1526,633901471333153050184327495884),(1527,140204578291884),(1528,2535603292888877994092713793224736),(1529,114852565098911132782436397),(1530,1153027619291390109),(1531,1153058410315186357),(1532,633901471333153050184327233708),(1533,8855464086055177527368),(1534,74357940935341591244529842),(1535,114852565098911131373248581),(1536,9076653868811292082326),(1537,1098981675453816996),(1539,886458763716739079472035536943),(1540,63145550647122476797166260155119796292),(1541,106115557138606),(1542,113945723119711875372810288),(1543,9408830389920510238877),(1544,1139536613296480392),(1545,9408947493956786569375),(1546,139104932995287),(1547,633902378470275652120437309614),(1548,5172633491494854327295388845072537),(1549,1121531010141839510),(1550,9408947493956987871391),(1551,1040437078246555702),(1552,716156463458951304),(1553,968361341596410004),(1554,93696104744499372399837215),(1555,14020088513050473963612),(1556,14020088513050473570349),(1557,110511657263252),(1558,96718234826099057001496593),(1559,7084252354570109820981),(1560,136905708339381),(1561,19275570662039498677396522685427818516),(1562,160950945523586523114898718742),(1563,96718677547953526690521113),(1564,905310946813223060),(1565,14093884498192089227295),(1566,9445746393866841620625),(1567,9445818464106941358256),(1568,1121499673590669476),(1569,9445872513349582291125),(1570,111225787599526599590420497),(1571,14093884496544566927454),(1572,11437373172956055117849),(1573,9445746393866908729503),(1574,9187577559523157352663),(1575,1121530463808970977),(1576,1144019871287582878),(1578,96718234970215894479208465),(1579,1121520016703365301),(1580,2535588436701712375976671587041316),(1581,13171538285660035973180),(1582,9076811512392852299974),(1583,1108009218089869510),(1584,1108003719121903763),(1585,118210789040275),(1586,968374535333134468),(1587,77077322904563873509220500),(1588,9408965501208202059959),(1589,106115557081245),(1590,9408965512753745240223),(1591,963883583378350217),(1592,1107994922022486151),(1593,633901470742785174533660311708),(1594,1144046262788087982),(1595,38387490413869084560539692),(1596,628947897750361596845895303334),(1597,136905574113481),(1598,91819959591047),(1599,1085481872896082056),(1600,1085491218744918152),(1601,9002826357370088792197),(1602,14093884498192089145375),(1603,287236245327382478658266857508),(1604,1148550409084117152),(1605,9445602261084499345565),(1606,886403456061535570322036416582),(1607,9445872500153832251552),(1608,9445818456958974943392),(1609,9445746396066401747101),(1610,905311496569036933),(1611,13422764119),(1612,14094316880042885357686),(1613,87971199107205),(1614,136905708339429),(1615,140754200436967),(1616,136905372786913),(1617,1139510222534189209),(1618,10201538647),(1619,9445872497404247711892),(1620,1040435979809603759),(1622,936859236700323909),(1623,1148524020133937318),(1624,103366240837765),(1625,16912425077),(1626,9445872508951536099516),(1627,131956831412335),(1628,9076843046387410083975),(1629,124807187701924),(1630,124806717800596),(1631,5192923331761572848961158962184352),(1632,77380144857962415681773744),(1634,1148541614467629206),(1635,1153027618216861757),(1636,1040432131183132807),(1637,549700692145356836058130727057),(1638,14093884496542821785631),(1639,9371810785588952809630),(1640,9298023808193663434908),(1641,1031423832416747653),(1642,1108016912255041711),(1643,9445881522745175892149),(1644,1107986125795221654),(1645,9335183005420965167254),(1646,108203214782563847118823462),(1647,1040435979809628310),(1648,1148518522441531542),(1649,8560329696077853819015),(1650,1148541614467727510),(1651,963870386419851397),(1652,100615380787239),(1653,111225861422538290866479152),(1654,14130498728526183006240),(1655,8191178623676855869590),(1656,15301812341),(1657,13208332683068834390054),(1658,13208413748962578186278),(1659,71939277553794800009076881),(1660,1148550411634352305),(1661,8892371098750475092104),(1662,6494006103054195196039),(1663,136352864329753),(1664,1085491218207907999),(1665,1148541614467588255),(1666,1153045214429700129),(1667,139101174472878),(1668,6051198665896525602885),(1669,74357830281905344760897734),(1670,314474552120375782775898505247),(1671,77380661402831873436532908),(1672,9298194926832661831741),(1673,6288180879510229744508012237086742),(1674,1148518522441425049),(1675,77380661380308377741394079),(1676,1153061705292882080),(1677,77380661402831873436385439),(1678,1121500773102297238),(1679,14093884496544566927422),(1680,14093884496545103724606),(1681,5192928284428498061084938158391454),(1682,1144014365272825887),(1683,824242854582960260),(1684,1098978926540259461),(1685,1026930674324349033),(1686,8412616117600708796470),(1687,125357748330601),(1688,131956697145449),(1690,100616522317956),(1691,950360136756641924),(1692,138553766912117),(1693,9445818456959444811983),(1694,9445881489758954578080),(1696,61964864639088882328150152),(1698,1098981675319574661),(1699,1747438441694011396),(1700,126035128867289459990429732),(1701,77380587620358628872519861),(1703,1787959290313760772),(1704,74357461301979076927676551),(1705,111225344864159682825683021),(1706,1130538760830238870),(1707,9445881521099733065823),(1708,7748648029807043665453314189025305),(1709,968373436358566035),(1710,9003096605238333579460),(1711,93696104730989123407650835),(1712,10201260105),(1713,968380035039142047),(1714,16644636824),(1715,1080994217999442092),(1716,1148540514956067020),(1717,9445872508950931742894),(1718,1148557007630377119),(1719,14093884489946423025695),(1720,77380661434362020106969276),(1721,1148536116574019785),(1722,59487983381331663684235822655876169829),(1723,115463853326510728799461423),(1724,8301940153461960220805),(1725,8560316181430479790216),(1727,14093884494344268242975),(1728,7932964725840985636894),(1729,767558489956262898957153460249),(1730,107599010140684363347304516),(1731,14020097521898996146236),(1732,14020660528478205911100),(1733,968387732626989206),(1734,14020088509750529458235),(1735,14020088509750529450013),(1736,9408965508355497582782),(1737,118208171532420),(1738,118209782145156),(1739,14093884496544902029359),(1740,9408979022453853921468),(1741,1040453574143393993),(1742,9076766458802244731033),(1743,1098981675453816980),(1744,9408979023553701462238),(1745,14020088509750529499195),(1746,108203214755541699464142895),(1747,2454463750953809617551514250182692),(1749,1459210814321369092),(1750,77380661380308928101482672),(1751,107598678076773038438522948),(1752,13208413752811003355174),(1753,14020088509751603200059),(1754,107598678058756989990314020),(1755,14093884495993535733819),(1756,1071983720276877513),(1757,9408924972110828986569),(1758,14093884494345342033979),(1760,940942028867007175288410374204),(1761,108312969494662),(1762,16443154556),(1763,968378385771700374),(1764,118207567093831),(1765,13423018105),(1766,14093884494345342009403),(1767,9408979023553701355727),(1768,110510717608068),(1769,9408947493957323702462),(1770,968389382095954055),(1771,314470018906806646048475709472),(1772,139103053660317),(1773,9150553435095270621214),(1775,124826276771579287373799446),(1776,9408947495606255362220),(1777,15237582629114894598206),(1778,2535581006341135292622127065735221),(1779,37783433336941040001228877),(1780,7261652348470038079608838326902822),(1781,122060219670551),(1782,8560329699926614810760),(1783,132505782591689),(1784,2576175539735826751410799204818976),(1785,633902378211985201893505482950),(1786,1153045212618481821),(1787,14093884496544365264951),(1788,122609975935006),(1789,945856316234855744563084771390),(1790,15237582630764162039870),(1791,1148536114761867423),(1792,111225787599528250737033264),(1793,132504104681649),(1794,1130537659036631188),(1795,70126220933327874010955926),(1796,981902929958609095),(1797,38385793119740276307787798),(1798,87971199082632),(1799,8560226111637156855941),(1800,8892375589155761168519),(1801,14020088509751603462235),(1802,8560226109437932347527),(1803,8560221605838304977032),(1804,8560316181430479683716),(1805,594281344819589377503037358216),(1806,1044949476249747589),(1807,8560316185279173566662),(1808,633902378359595187678180262094),(1809,999917328266616967),(1810,1040453574142902404),(1811,140204444647665),(1812,1144046262788169902),(1813,487337520944197132207103449395312938311712),(1814,107599010100150317097787465),(1815,93696104744499372198453273),(1816,12027664488512367419431),(1817,93695551342177711003418671),(1818,767558491468895913001336619015),(1819,421967249968927848407219898209318868238340),(1820,108203214755541699263078479),(1821,1107991623890297013),(1822,140202431144134),(1823,9408961004756541432034),(1824,14020088513050138124341),(1825,1076486768202145926),(1827,136905372541121),(1829,9445746389468392456351),(1830,2576175539736601708340871393149008),(1831,38387674912839417496821815),(1832,140204444647649),(1833,905323041642455173),(1834,14094316844858177691710),(1835,139104932864183),(1836,9445872513900143747292),(1837,7708197100478707247403394881036341),(1838,136904768757953),(1840,9076811512392851906713),(1841,77380144830940816776732848),(1842,9076622340863711936647),(1843,107603142224867673034735684),(1844,9076798001593969991833),(1845,9408979023553499766974),(1846,815239503753126021),(1847,139104933036225),(1848,1139547611433173233),(1849,139104933036273),(1850,968382783818088601),(1851,140204444623080),(1852,111225344855152483302383633),(1853,905307647540011140),(1854,136905708314825),(1855,314470321470438058718078009375),(1856,9187514494832574906515),(1857,720663361822457991),(1858,87421443252359),(1859,14093884491596093440062),(1860,115457101755155197662339103),(1861,84122572750871),(1862,1085491218744901785),(1863,75264155684703896891482263),(1864,87971199090823),(1865,73753367372096930460377261),(1866,1139547611298848961),(1867,9187550532977523703905),(1868,9003096605238333579428),(1869,52896666541324006669254792),(1870,14093884498192559169598),(1871,9408965514403348226225),(1872,633902378470266619079974944941),(1873,8560329699926614810820),(1874,314473646385435442613838397520),(1875,140754200477877),(1876,9445881505702342967468),(1877,140754199281736),(1878,77380144848956865694474416),(1879,140754200477925),(1880,8560320698774203703348),(1881,107598678099293235598630948),(1882,87971467567237),(1883,9002898420463094104198),(1884,96716463925153332906426393),(1885,96716463893624286150385689),(1886,9445881516150320775343),(1887,2454463750953957205016554089513016),(1888,9076883578784056991945),(1889,9408884439714182586569),(1890,9445881521099398504670),(1891,8781695141208057897161),(1892,9445881516150522241214),(1893,8449545644995674964101),(1894,869282149525799060),(1895,1040449725517054102),(1897,1139540463197888669),(1898,110511187476628),(1899,76473450466227645402628272),(1900,1148557008569901247),(1902,1108003719927685270),(1903,767558489956258394258014412822),(1904,93696104730988573517668377),(1905,140754468937943),(1906,139104932782273),(1907,720660063086346385),(1908,716156463458975889),(1910,2393485284176568275008928950255638),(1911,9187518998432538239112),(1912,1121499673456427156),(1913,108207678930658481849253958),(1914,14093884498192558989367),(1915,140204444549345),(1916,1153027619291398207),(1918,9445881507353287975057),(1919,1108007568553951367),(1920,999917328669024391),(1921,96717644530285399425548319),(1922,19608019637851744244579809760379093014),(1923,136904567349449),(1924,136905708339427),(1925,9335137996365948010660),(1926,1035941177416278183),(1927,9445872500154972758173),(1928,140754200436965),(1929,633902378359608698477062373582),(1930,115457101809195093984813111),(1931,93091900089111838659616788),(1932,1044931881714524295),(1933,762606125446892033885715275796),(1934,8560329692229227577479),(1935,138003609215111),(1936,9445872500153832145056),(1937,945899833727092297571810943031),(1938,9335065933273747693721),(1939,96716463925156082222342169),(1940,19607431447974447308873147609761701913),(1941,1013428127148531847),(1942,11363739317949035880468),(1943,8892344075504718553248),(1944,8302034753246612496544),(1945,5111761501465224958596606862622853),(1946,96718751334932021088870425),(1947,11806208974138932191257),(1948,968373436022988947),(1949,9445881507354093740240),(1950,37783101318059662709833774),(1951,77380144857966262831538351),(1952,1013428127551135879),(1953,8892362091551219982469),(1954,1099005318040985733),(1955,8302025738900263403679),(1956,96718751587136349269319728),(1957,1153061706366836926),(1958,1044949476249747609),(1959,123705729687687),(1960,767561212105392368128266330134),(1961,8781695141207319584934),(1962,8302034746649542385821),(1963,11437553318590417379350),(1964,1108007568822427783),(1965,17181909233),(1966,16712081633),(1967,16712106215),(1968,1040449724912681107),(1969,5903647236803349586053),(1970,77380661380308926490812592),(1971,127546637475877),(1972,1062977070777794597),(1973,8486529200182671515712),(1974,96717644530288698296041501),(1975,64987400661665223802036359),(1977,8117436686676624883865),(1978,96717644530288698296041503),(1979,1108007568822427798),(1981,8892375602350102446216),(1982,1044962119425228936),(1983,905311496300576903),(1984,905324141154082951),(1985,136904768790711),(1986,9335137994716412084412),(1987,1148557009375502556),(1988,1148557009912512756),(1989,17114833145),(1990,1139547611097530583),(1991,1148524020133838998),(1992,140754200338633),(1993,108312164221061),(1994,9445872506202152755387),(1995,7932924198398115102855),(1996,9371954918370355814558),(1997,139104932995303),(1998,136904567234743),(1999,125906363785364),(2000,110511657263254),(2001,96718677692073663508422681),(2002,8744801651410163278022),(2003,99516071190662),(2004,1144046262788145329),(2006,12953534641),(2007,1040435979809603750),(2008,125359158239381),(2009,9408911461862038323398),(2010,139100368904339),(2011,7261830582517546880698291272990726),(2012,127008962560183),(2013,711647912471830561),(2014,11437508280944943357974),(2015,1013429776953229513),(2016,123709689569481),(2017,1080990367828877417),(2018,77380587633871626241040558),(2020,999917328065290393),(2021,126035128795205474451865645),(2022,131957436235919),(2023,14462751817976295047214),(2024,139104932602039),(2025,1108012514678333618),(2026,1031424932129742981),(2028,118209782366343),(2029,20771641897890264323577387452530417693),(2030,9408852905718818726041),(2031,21103948896836493291803338118088876061),(2032,633901773564598933446817489085),(2033,96716463925153882997776413),(2034,72846082459332233862955144),(2035,1098994319703179412),(2036,1139534413736353952),(2037,1044934631164846246),(2038,140754200223925),(2039,11474446838078146199614),(2040,73753035317191153793925269),(2041,136904768676021),(2042,14094316844858177626215),(2043,9445746381771072995481),(2044,1148554810553598177),(2046,1040455223410417817),(2047,1139537714687254709),(2048,1085494515601817736),(2049,140204444647656),(2050,1044931882184147077),(2051,73753035317191154398240964),(2052,1107989974488637606),(2053,136904298799297),(2054,139104932921569),(2055,1153045214430617760),(2056,96718751334932021088878623),(2057,42540427933790804778689802671530410144),(2058,140204444623079),(2059,16712081601),(2060,9445881507354093740192),(2061,87971199090821),(2062,1040449724912705683),(2063,633902075796053850299794063534),(2064,112163609419941),(2065,9335137996365679403184),(2066,9445818456959444263057),(2067,9445881518899099844731),(2068,9408947486809692717254),(2069,13245334269153927553118),(2070,77680605177702377904586888),(2071,8377645362256788207715756328763442),(2072,93091014604860055328292869),(2074,75566940623003356736667826),(2075,17181909221),(2076,121509458256037),(2077,968361891083747475),(2078,13208364209366677250121),(2079,77078356151936474907336882),(2080,1085495064686370952),(2081,98966516703367),(2082,2089338279360887753966861708214294),(2083,139104932864215),(2084,968373436425642131),(2085,1076457079710187656),(2086,139650191532151),(2087,1080989268317249641),(2088,117661166936161),(2089,1121523315909402817),(2090,13577312602188096593959),(2091,122060220457095),(2092,122060220211335),(2093,314474553374930038865783070751),(2094,1040455223410417811),(2095,484581366593525060521805575663115454234660),(2096,1040455223679312073),(2097,1720444884026613847),(2098,38386900045993434027507756),(2099,2535603291981925374964709978472496),(2100,123709689569425),(2102,2576165636215955190224169480740893),(2103,1121530463203934262),(2104,16980582641),(2105,16712114300),(2106,968374535937269896),(2107,2576165636215955190224169480740889),(2108,999917327058518166),(2109,141303955292272),(2110,3969690554303389798429058855267370635557716012),(2111,1013410532143865992),(2112,1013420429359177881),(2113,1085495064552153224),(2114,1085495064552218769),(2115,3763342978061292322820),(2116,9371954918371362455710),(2117,16643792921),(2119,136905573867574),(2120,1035945575865442455),(2121,127006345191605),(2123,96717644530288698027540505),(2124,13872496543862660833336),(2125,2140056525022651785220),(2126,999917328065093785),(2127,135802303979684),(2128,34156250045217882449068076),(2129,14020097521899197530172),(2130,27203708975712865310048295),(2131,9482775006496293314710),(2132,38388006967746290789048373),(2133,108505778346419773397311553),(2134,34156176249234388490338350),(2135,3456755711745456934152852248078421375251030020),(2136,93091900318794869966807076),(2137,8302034753246343700625),(2138,9335178530961617551548),(2139,14020088509751603486811),(2140,14020088509751603191861),(2141,27203708975711765798461486),(2142,14093884498193834369118),(2143,38388007003775639510040632),(2144,96718234826099057001693229),(2145,3763397025106856566790),(2147,933444573054567718107344601165),(2148,1819524072808636460),(2149,109961364316247),(2150,63477898215840277688793395428265082942),(2151,945894393560867997995703713830),(2152,2454463750954141672437497559457809),(2153,9408979023552627589310),(2154,114852565098911131977130029),(2155,93091014645394101443600404),(2156,9335137992517053128864),(2157,8892371098750475092164),(2158,139103724306519),(2159,14020088509751603241019),(2160,1153058409174073525),(2161,1148524020133937302),(2162,74357498236005667501957255),(2163,106115691372716),(2164,9076667379610442629270),(2165,1148518522441482390),(2166,1010274529158647972564272996414),(2167,14093884491595489198127),(2168,9335137992515777699993),(2169,725163654659670032),(2170,1157564208629153856),(2172,77380587552798586611278025),(2173,9482765964655509372982),(2174,104465886863495),(2175,1819489987813892140),(2176,1040445876622377156),(2177,1153061705292939424),(2178,1099010815599329453),(2179,77380661420849020725223623),(2180,125906699346101),(2181,140204712665248),(2182,107598678076773038438522916),(2183,633902378470167539337812926622),(2184,59243416400319521383055493),(2185,14020088505352482988085),(2186,1819489987679658030),(2187,886441238941222441687785971782),(2188,9445818456958035304601),(2189,77380661434348273527234720),(2190,87971199090833),(2191,105015642783903),(2192,633902378359595182179548192902),(2193,1085478024404041864),(2194,2854842515468004553090506548517137812328530076),(2195,6678405983748827086872),(2196,9445818464106471563440),(2197,554659404806737431020709216392),(2198,93091014645394101443641389),(2199,76473561115164140952322208),(2200,1013398437112283152),(2201,76775681952659249403863214),(2203,1324114369768120326),(2204,107603142445550652047007842),(2205,1031434828539928712),(2207,100615985488004),(2208,115457101795695841719599151),(2209,100617059295382),(2210,762606127070223528420134240301),(2211,111225861386506744799698991),(2212,1139546510780276917),(2213,106115557105821),(2214,1049429433625288852),(2215,1013410532143866004),(2217,77075994693949071583117448),(2218,8301958181607116439685),(2219,76775866442592144233513108),(2220,1121520015226888349),(2221,140204444491977),(2222,222660030251014),(2223,1139538264443338925),(2224,74357830281905344559308966),(2225,115759001155155279460737062),(2226,1139534413736353945),(2227,1040456871738253447),(2228,716156463525970052),(2229,815247201072816281),(2230,8560316184729215893636),(2231,3023169),(2233,124523528879920601868279825),(2234,636377653753832155586510692516),(2235,7748791630851748451635522859499567),(2236,111225344864161882049978405),(2237,9113736533433573089444),(2238,14093884494345342009395),(2239,1098977826558943380),(2240,41875631369449486008200255760758186148),(2241,1121522216397775029),(2242,123709890871453),(2243,13613989894462047125536),(2244,115457101795695838296924199),(2245,15975452360722967076886),(2246,7896093772740442660997),(2247,1148557008704381135),(2248,1085493418036633764),(2249,1008928926910218396),(2250,123158725075031),(2251,76473819464168312550514860),(2252,139103322218702),(2253,70126184003803232857030790),(2254,108203546837467422882717769),(2255,77077839584549018143350918),(2256,1062977070777835653),(2257,129757741654149),(2258,1112516666678870180),(2259,135805055606917),(2260,107600485893726007131431013),(2261,9076694401208206639236),(2262,38552277396536743060378118710566649990),(2263,8560325178182092259462),(2264,16712122597),(2265,2576175539736011340463570250334263),(2266,77380144848956864352297136),(2267,1148541615004565708),(2268,17181909223),(2269,1153061705292685465),(2270,9445602257236074406041),(2271,255033179546521786635035754500),(2272,111225344864159682556985361),(2274,115457101755155197461012511),(2276,131406270963909),(2277,9445881522749001294014),(2278,1076464776828543126),(2279,1153058410315161801),(2280,9445872510600199495868),(2281,8560320698774204096645),(2282,8523301091694270054553),(2283,8855464099249048592480),(2284,8560316181426318901319),(2285,1080995317645164721),(2286,124826276857169123925016614),(2287,77380587593332631518388400),(2288,9039904516195933970589),(2289,9445818463007429484711),(2290,9335151509363181977757),(2291,19647295310230786880356356),(2292,9371765731442414837814),(2293,11474446833129337110590),(2294,9445746396615687774361),(2295,1000352269977413361175225606176),(2296,14093884498194371297374),(2297,8302034753246343667857),(2298,9445746389468392448153),(2299,115457101755155196991250463),(2300,314470925933311831188131192863),(2301,8744801640414845673608),(2302,67103463518288104782012566),(2303,564567458740417980666567925896),(2304,2576158207668988381890030942478389),(2305,9445872500154771439775),(2306,8486529178192438960152),(2307,1035953272043544681),(2308,11437661439067005837365),(2309,1000352269977413360075713994784),(2310,8302025738897511932049),(2311,1157564208629399648),(2312,886400735609443500039659511887),(2313,68009715161141307633746065),(2315,105015844151468),(2317,21103847425351937720198863931708792852),(2318,139103322218524),(2319,1819487788119474205),(2320,93091568025199964062130196),(2321,792374714829082662683344633876),(2322,26296534923593984560586777),(2324,314471832996512338944708681748),(2325,1085491219885859022),(2326,2250741493063529701382),(2327,9335137998565105508516),(2328,9445746396616359248032),(2329,633901772974222031897009561653),(2330,123705863905308),(2332,93091014604860055328366597),(2333,1144019320927789214),(2334,864796144030818462),(2335,8523427200731180466312),(2336,77380661420846272550281435),(2337,8892375592454497812616),(2338,93091752492638501932867609),(2339,36573843384974869593858077),(2340,14499433610549794291756),(2341,36573843236356081890598931),(2342,8855473069064907989020),(2343,8855337961076086874140),(2344,8855473088856117289024),(2345,93696436884977388666396697),(2346,124826276740054089982205983),(2347,96720596288596104649867319),(2348,36573843236356081890598937),(2349,9445872508950931792053),(2350,1033125767164584837124),(2351,84122438541444),(2352,1117015866312949847),(2353,1148554807130644630),(2354,115460348697398782632910958),(2355,609136020865038153478327918729),(2356,1108020213407473862),(2357,8560226109437932355718),(2358,9076766462650871070879),(2359,75264709141078651300290758),(2360,136905372540992),(2361,2535531480880623379406947543465988),(2362,940872213290266487855325290545),(2363,8356969306157094347175238459170833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722622,get4 s2722622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27da53ec70d24d1 0x3b8c04f89af1486 0x12dc58c8a551fd2 0x12cc64884750816) (w 0x9442d181ed0bc2 0x3c80d802b0ffa 0x149c08681171a0e 0x7b43fe85e10966)) (q (w 0x8f2521c2510b46 0x406c01582b10526 0x4340078a4300da 0x17842598527022e) (w 0x1ff40f682510b46 0xa4e647847a84a3 0x7b4128845d02be 0x1d9c81442518ffa))) (q (q (w 0x1ff40af847a9487 0x26bc92c921c94ab 0x27c4fb89b512d2 0x2e1e3da8381069e) (w 0x11ac21285fb0c52 0x3c7c82c876108ca 0x1b7c2d1827114fa 0x38240078fc108f6)) (q (w 0x30163fe815f04a2 0x17ec314865d170d 0x4164232846b084a 0x3f0423d86df0b46) (w 0x30143908713001e 0x1ff40af82511c12 0x1004109823c970f 0x190420d83850702)))) (q (q (q (w 0x13a4020804b08ca 0x190621e87fd191e 0x1eca602c7171aa9 0x2c366028299161a) (w 0x2c3424a806508c9 0x13a42b8843d0c82 0x19065c3800f0ffa 0x19045c3c0090251)) (q (w 0x1e8c37987a498a7 0x14ac2a985c08f47 0x11047d945538a4e 0xdb49224cab8d6e) (w 0x19dc33788a09987 0xd941aa90648cef 0x34fe19b90769a67 0x350e3b385a521a5))) (q (q (w 0x1c843c08e550a51 0x193c8cb4d4d8e2e 0x1c7439485249aab 0xe9c3c190669afb) (w 0x36fe2d080909b53 0xbea6a9c4d11aa5 0xb941a78367163a 0xf44119831a9bbb)) (q (w 0xbf43b1826b1862 0x3a722c2d90e7e 0x39148ab810b040e 0x1cfc16c82fd1cca) (w 0x39c57b4e458ec6 0x1d8c72280e11f4e 0x378c4424af785b2 0x39161af80349bc7))))) (q (q (q (q (w 0x3c01586531ef9 0xdc08a810b027a 0x38fc3e78fd2827b 0x1dec3bf87110e2a) (w 0x38fe4fd87630ca6 0x3a5c66a8c7511f5 0x1d8c7af87110e2a 0x38fc36286530f7e)) (q (w 0x2c7e4128b1e98eb 0xd841c1803913d9 0x27e432289c9133a 0x27bc72b8e5d229e) (w 0x4f457b89af18ea 0x267201cc6531c7e 0xd8401a813d81fe 0x26bc329857f1392))) (q (q (w 0x38fc7cd89f915ee 0xe44fa8ca113de 0x31d61b080348073 0x1f6c4fd4e3f9392) (w 0xfbe1f789f89c93 0x267272acf5d13dd 0x3fc2bf89fb1c7e 0x3d744f786650fb6)) (q (w 0x3fe57b89af07de 0x105411291ad1af5 0x1c4c38a8a67063e 0x3e0c5738c1b0fa2) (w 0x51c01c87630efe 0x114c4c243ef8332 0x276c20a82870e2a 0xfbc32f866913e2)))) (q (q (q (w 0x26bc1b0803513f6 0x6b407f89f515ee 0x2532143c1990292 0x115c4c282ad03ba) (w 0x32dc2c683ad1c8a 0x2bf44fd862913b6 0x27e439d8f8b15ce 0x2bdc4d78763050e)) (q (w 0x52407f89f50072 0x29bc62342878332 0x27e43c1858d171e 0x2c2c9318e6f13f6) (w 0x26bc3b182871392 0x27d401c89f315ee 0x49da143c19901fe 0x32dc1d687c514da))) (q (q (w 0x2bdc4d787510f06 0xfbe07f803913e6 0x39448ad87150829 0x26144a683ef13f6) (w 0x395c0f081eb13f2 0x52414389ef1672 0x23aa09ec13d0332 0x2a9a143c13d0232)) (q (w 0x10564ed83ef974e 0x105465b91630c41 0x39bc4f889f90c56 0x1d8c14389db1f3a) (w 0x27b43ab80ff13ea 0xe44f9813d0232 0x103a143c2151392 0x2ce44018e5d046a)))))) (q (q (q (q (q (w 0x4f418a828713de 0x80c11e42359392 0x16541cc82a10332 0x27c487389fb0cde) (w 0x1c5439e817f195e 0x39744fc8af90c52 0x3fc4fa8e571006 0x4540078111133a)) (q (w 0x4f408c89ed0216 0x8d44e4803913e6 0xa1e7e889c88333 0x261415081df1915) (w 0x27ec33789230732 0x5fc65789f10736 0x2be431487150e7a 0x27d457b89af0efe))) (q (q (w 0xe44f9875701fe 0x27bc2c382351392 0x267408c89ed0332 0xa1c4fc813d0222) (w 0x14c464a89da846b 0x293c5c7898503be 0x2e9c65b8621126e 0x27bc14389f9046a)) (q (w 0x2bdc4d789c90332 0x4644f680ff0072 0x4f40858115001e 0x8d639d8afc8333) (w 0x173446c82a11739 0xbc6f28daf048e 0x19bc334919b0826 0x18ac39c823513f2)))) (q (q (q (w 0x3e7403789f10bce 0x26bc3b1853113b6 0x27d401c89f315ee 0x3c08c89ed01fe) (w 0x66409e810b022a 0xe0c8ad89fa850f 0x40f220ac3611cfa 0x22c45a6851b1aae)) (q (w 0x1b32229c42b0eae 0x17d422a81f92142 0x235c47f8e2d1cb6 0x1e04380878508a6) (w 0x27ec4768db30fd2 0xe0c2f3866f02aa 0x18cc1b0873713e2 0x27e420a89db0962))) (q (q (w 0x66414389ef1cae 0x46408889ed133a 0x3fc4fa813d01de 0x2bdc4d7803913e6) (w 0x31ac20540398ec6 0xe46b040ff83ce 0x5561678c32827b 0x497a0ccc06d001d)) (q (w 0x16d46b4428780da 0x40745d9926a8707 0xfc220ac43b0ed6 0x1a04917457f86c2) (w 0x22c62788f548fa3 0x1e0c3a48a830f89 0x12242b448eb8e5e 0x2306460859895ef))))) (q (q (q (q (w 0x230257cc5a51631 0x15cc7984b198d4a 0x2ece2598448973b 0x30ce3f885a50bc1) (w 0x3732253d187094d 0xca45304c8b8762 0x1844718860e94c3 0x35862ad8e129aaf)) (q (w 0x312a6b4c39b14b1 0x12342ee4db383b6 0x1e0c53a86ce9c27 0x29d6337862b0d36) (w 0x38c615681c507f1 0x332a71fc4f50ef9 0x1d842924ccb824a 0x2d2e0898b4a9caf))) (q (q (w 0x396e318869b11d5 0xd847764e5f865a 0x1d0c81f4e65859e 0x113c2f9474385b2) (w 0x3b6e2148af29da3 0x188c30e82970d81 0x3b7e1678ede9dc7 0x102e2058b230821)) (q (w 0x2bca775c5a51cad 0x157c1ad836f22ee 0x168c77f4efb8ace 0x3bfe2ce8efe9e63) (w 0xe5254bc1ed152d 0x3d561a1824d0796 0x2eda7b8c7e30121 0x3de62318bb7a00e)))) (q (q (q (w 0x2f6445a8efb11d9 0x2454527866f0f06 0x246c482891314da 0x2d7608a8b5c9df7) (w 0x38ae2f382851c55 0x1e8a02fc05f1061 0x387a7bec887149e 0x2bca21bc651086e)) (q (w 0xd6c1b7855f0ace 0xdbe2208d0a86b7 0x934132826d203d 0x3e0e2d88f769a17) (w 0x3e6e39b836117c9 0x24b4176870311d9 0x3acc46f88dd104e 0x43a246fc7370cde))) (q (q (w 0x13042924bd597aa 0x149a30ec76b0c3a 0x31727cec4bd0982 0x369a62ec76b0882) (w 0xe6c76f4da78bce 0x3ece2f588f49f57 0xfe27e3c0730165 0x3c427e8c367037e)) (q (w 0x108c6ae4f118ffe 0x3dda211c7410fa2 0x1ffc2ec4fd38b3a 0x10ec86d4fd789ca) (w 0x11b42748bba9ff7 0x3e325ddc41f2346 0x2fc0074f8d8cc6 0x48fc22540bf8056))))))) (q (q (q (q (q (q (w 0x2f9a803c00900de 0xb3c19281bd01a2 0x3bd425787c4a03f 0x33c01d8a6d24e6) (w 0x3bb42b38885002e 0x37c41f98f9b17ce 0x1e0c16783251752 0x1cdc1d3901f0eaa)) (q (w 0x169c44f502986ce 0xe941928a62a067 0x419e3f68dac94c7 0x1bba835c68b2369) (w 0x423634190778cb6 0x13fa84ac10d0a55 0x12dc21b44b5896a 0x10de9378ee308ea))) (q (q (w 0x331e53a8cc716c9 0x1e7c862ca6f14b1 0x1044207834f0736 0x1cd43378cc70542) (w 0x37c0a14cc78f06 0xa7614e80a2a1a7 0x2eaa7becf7d1fa1 0xd0c1f04bab875a)) (q (w 0x29045378c2687c3 0x42ac2e150db8f06 0x44d61d38152a1ef 0x178289ec29b04a5) (w 0x1e2462351518336 0x226444d88610b06 0x377e6ef8884a2b7 0x38928b1c11d001d)))) (q (q (q (w 0x13949154d939b26 0x461e0f285e2a2e3 0x38828b8c59d22e1 0x29f438784350876) (w 0x1d843f485a51ff2 0x1bb4137913ca32f 0x3aca89ec3430dde 0x1cc43398ceb04ae)) (q (w 0x236c7688a80a347 0x179c492892b169a 0x46b63158dae9da3 0x470e3ea91db0811) (w 0x34f60ef8d3d2379 0x1c843ba86190a49 0x18663ae87d70e1e 0x327a05cc75f0171))) (q (q (w 0x456c6ab51bd9002 0x471e5a68a6d22b7 0x1f5a8edc8032371 0x13ac73152158e42) (w 0x48660db88c49cc7 0x322676cced147d 0x1dac1b7522785c6 0x48be3418d5c86df)) (q (w 0x3d6671e8f590891 0x48de092876f0a5d 0x39a214ec4c30539 0x107c8cd4e698ede) (w 0x296e52d87bca337 0x37da91fc4b70966 0x44c7bb4df7874e 0x7ac13c52458ec2))))) (q (q (q (q (w 0x2d3453690cc84f3 0x1d245c650cd8d36 0x136c5cc4b8d8e5e 0x38d601e8e349733) (w 0x3b663b38ed92395 0x3b621e4c1130791 0xc4c29752598fca 0x109c30743138e52)) (q (w 0x1404382852524c7 0x191c14b86228e0b 0x1b043b5843b0bd6 0x29746fb46bd8d7a) (w 0x49a601f82e694bb 0x11a277ec4f51df9 0x169440652739b86 0x39ee0378e7a901b))) (q (q (w 0x3e6267bcf9d19ed 0x1d9c6d04f9988ea 0x49de150906c9b43 0x368635885b51b41) (w 0x332a1b7c64306dd 0x165486d4ccb839a 0x37863b38de0a1b7 0xc7a767c4451d9d)) (q (w 0x49e63b782e1023e 0x3114337890f1201 0x1b32487c7350c5e 0x168c23d4ae595ca) (w 0x33a4867527b8b3a 0x1cbc8514ce99d0e 0x433e3c98e20a147 0x1f5c7e2829b1761)))) (q (q (q (w 0x126c2ed4fc58f1a 0x77404644918922 0x370293ec0af0162 0x1b026e0c8d9149e) (w 0xe9c75c46c18536 0x17ac324915e9d73 0x10ec32a8e18a2bf 0x2acc2e1527f80f2)) (q (w 0x2b341f95281a38a 0x7c020800ea507 0x10ec93952858176 0x38d433b5273a03a) (w 0x2d343d087a50dfe 0x33c43e8827149e 0x244448f89151226 0x1d3c39786310ee6))) (q (q (w 0x1e961b68329059e 0x485e1a18267242d 0x14240945287847a 0x16942928cc52513) (w 0x13b402f528b8ece 0x41060399040a51b 0x2a726b0c7351ac1 0x4c20c4a9d824a)) (q (w 0xea41cf88168027 0x1db421f90e4873f 0x142e2858b568753 0x337a5abc3431b3d) (w 0x1d140608b57018e 0x367c05d8cde818f 0x31c39583470696 0x1d1416c85eb0eda)))))) (q (q (q (q (q (w 0xd2e1b38984818f 0x9bc6014b579392 0x8ac129820f0c06 0x8ae06387450bd6) (w 0x8ac16c80bb063d 0x9bc17f4cdf8eda 0x83e3a2820f0c06 0x337c1078cd504a5)) (q (w 0x1db4063822b0c3e 0x334a063c2d90bd6 0x1d1410891d31fe2 0x8b463888f4841f) (w 0x3c16c85eb0eda 0xb642f5820f018e 0x83e3a28e92818f 0x8463b6844521c9))) (q (q (w 0x69a115c50717b5 0x1b8a0d3c15b0b42 0x9be67f8a052196 0x1d148738c0b1769) (w 0x23d608a8cc88dc7 0x207a5dac1271991 0x207e16c826b1252 0x2682063c649018d)) (q (w 0x129a5edc951036e 0x20f44ba4cc98376 0x12245d6483d93ce 0x12bc2a5827b0d92) (w 0xfc43b98bdd1c82 0x24544988d210f8a 0x2c944138a6d110e 0x1e0c397874910d6)))) (q (q (q (w 0x2eb266fc3610666 0x9ec36384af0a96 0x1d241f88d210f8a 0x244c536891f111e) (w 0x2f743c18e410912 0x2454527872f06c2 0x91416f8b22975b 0x367e275846c9a43)) (q (w 0x1f42749c1ef1879 0x35763408d5d2072 0x1e7c35484891749 0x1e0c3a4872f171a) (w 0x223c3c187a10a96 0x29b448a8a4f123e 0x1cbc3a487731226 0x1aa647590bf095e))) (q (q (w 0xc3a5d2c13107e5 0x14aa81cc30d226e 0x3bcc3ee50cb8892 0x1e7a779c7810dfe) (w 0x9761b283f104ba 0xd9c1f88a8b17b9 0x1cec74a4a8b874e 0x43968ca92609d2b)) (q (w 0x49127b8c59f1ee1 0xf0c59951378b62 0x9be097826ea32b 0x2f2a055c24f0155) (w 0x7649094bcb8e82 0x43e0ea810ea3a7 0x30ca909c8052231 0x1e4c0954c3383da))))) (q (q (q (q (w 0x42e639b90b88257 0x49ba546c1191519 0x141c77f52458ebe 0x38fe0ec8e3e9dff) (w 0x4252731c6591cc5 0x1d5464550958a12 0x48fe2da923e9917 0x4102191c76f0645)) (q (w 0xf0c37150418cca 0xe1e2ba83868dc7 0x1452908c7572421 0x1c5c6aa45158df6) (w 0x1876220861c9aab 0x3e5a89ed2172279 0x16d452d4f97822a 0x16ee32c85ba94b7))) (q (q (w 0x5527f0c7fb1fc1 0x1a042114155864e 0x43363a890cc8847 0x3df2768c62f1da1) (w 0x1d6471a4f7d86ce 0x1c1637d87049c6b 0x48025d6c3331759 0x1cdc20b52018eae)) (q (w 0x3bee31b8efa882f 0x10da1c9d1250725 0x1cdc33b44378ebe 0x1663ad80588cef) (w 0x28a267c639099d 0x2b605980ad051e 0x268a147c41b08d9 0x286a892c9a50c5a)))) (q (q (q (w 0x3faa50dca230c5a 0x424c1de90e71f5a 0x18c451143bd844e 0x269431889a69fd7) (w 0x498635f87dca127 0x6727f5cfeb1451 0x48ba937c80503da 0x1e4c920522f8836)) (q (w 0x154457052418fda 0x343a2a8c1ed24de 0xf44804528f87a2 0x4a3e3b4928ea013) (w 0x419a5b6cb6d17d9 0xa2c30f4bed99f2 0x33e63b2871f17de 0x11ea262c4e50989))) (q (q (w 0x9845e0529182b6 0x209c397836b2146 0x4a4e48a8a4f123e 0xdbc830841b08f5) (w 0x93466852959ff6 0x4a5e3f68b6099a3 0x4a663b0873f15f9 0x4a6e332880117ed)) (q (w 0x4a763c2854b0f41 0x4a7e8308fc11b65 0x16943f18a7d1f89 0x4a8e272847aa543) (w 0xc6a6efcddf2021 0x1e0c61352a5a1ce 0x1cdc1b68a78a54f 0x191c20f860694f3)))))))) (q (q (q (q (q (q (q (w 0x4aae08b800ea553 0x4ab619e833b0619 0x1dac2f586471569 0x4abe07182f6956b) (w 0x37da946c0852519 0x4a0e0de83a72506 0x312a958c6571899 0x40ca709c5a71c26)) (q (w 0x75c64d8149008a 0x26ea819c1131696 0x270c4e289b121ee 0x4ad62a189e2a567) (w 0x3c7c29284e90891 0x1c8438b84750bb2 0x12a425591f0a56f 0x16cc0e591fc8957))) (q (q (w 0x4ae691f85e0a3fb 0x4aee2ee848d0bc1 0x8fa22fc45f14f9 0x1b3c0fb92bd8542) (w 0x24fa82fd0ad20be 0x14046fb852b120e 0x241e1d387090e02 0x2f9a856c1eb2239)) (q (w 0x313288ec2cf064a 0xab475c4c4d8cca 0x1bc8694eb9838a 0x118c2498e1ea1a7) (w 0x2aa63918aa88927 0x3bf295fcb711ef5 0x2e747044efd8fd2 0x56c2b68556a583)))) (q (q (q (w 0x4016038900482b7 0x2052961c20b048d 0x14c44f44815872e 0x4b1e1a78934a58b) (w 0x1ccc5e0922d155d 0x1fbc6d6522d8652 0x38c06d91aa9b5b 0x6b445c52c985b2)) (q (w 0x38163878e04a597 0x3dfa7f3c7131fcd 0xb645bf4f7f822e 0x297e1db8a5e96ff) (w 0x4b36086850919c9 0x3afa21cc43908d5 0x3afe398862d0bce 0x3162967c3b71b05))) (q (q (w 0xbec17e834f03ee 0xe147504c598cde 0x3a862799296870b 0x2e6a7e8c2ad1fa1) (w 0x21746a34b9b83d2 0x385621f8e1490bb 0x3a751c6511d45 0x52464a8e0d009a)) (q (w 0x218c44a8daaa5a3 0xd5416a8eec9b57 0x1fa45ba8ff8a5a7 0x1cf49584b758b5a) (w 0x117e389845ea563 0x4b5620f807108d9 0x37bc707c0711c1d 0xac10952d788f6))))) (q (q (q (q (w 0x2094122824304ca 0x3f2296cc6691af6 0x1fc409552db8b46 0x3a3620d8e8c8257) (w 0x1eea7b1c0df1ec5 0x224c73452dd8e2a 0x4b8603892c2a5bf 0x8ba971c3a3102d)) (q (w 0x13bc84652e58086 0xe940db8b46a11b 0x11e486752e78e9e 0x12625f8048a19f) (w 0x12fe16e80db1de1 0x1ed25a8c7f916a1 0x323c88d4fe19fc2 0x322664489aea5d3))) (q (q (w 0x26ba975c36d1e59 0x12a430752ed9816 0x13cc3268beca5df 0x38d407c881897db) (w 0x214c40b82d5061a 0x95c00d81fd109a 0x23645a685f50be6 0x247c48a891310fa)) (q (w 0xe044d748538bce 0x2ffe2428bfea5e3 0x3cc677f8f3108f5 0x83e2f58643041d) (w 0x4bce3b287930fad 0x1e2c16a83b110b5 0xec63fc8b5a85ab 0x216e389871b103d)))) (q (q (q (w 0x5c07c80fd01ad 0x51297aceed16b7 0x7241f952f7835a 0x4bee1a38252a5f3) (w 0x12bc579914110cd 0x3a433ca3f0f8a 0x32346234ecf9d9e 0x248649089ae991b)) (q (w 0x91297ed01713c9 0x52c21b8405104a 0x391c63d92d90e22 0x18c74144058cd2) (w 0x4bf472389f4904b 0x4bf641291689d07 0xe043fb8c431a95 0x16bc86743819cde))) (q (q (w 0x160e6a785829887 0x1b9a6a7cf5d13e9 0x3a373c6ef2266 0x16840ad51339e56) (w 0x85c603828882b7 0x301e1da82830d4e 0x1a9c10b8d770511 0x2902141c3b50506)) (q (w 0x46fa144c77910f2 0x1d3c530830f04fa 0x3dda6bbc2cf0652 0x3a97fc7670b5e) (w 0x394c82493019efe 0x4c16748800ea607 0x81c766810f22d1 0x754981410f85ee)))))) (q (q (q (q (q (w 0x291c24b818ca2d3 0x63617b802f1d6e 0x291e06d810d1da9 0x3e8275bc0792275) (w 0xef450b53078232 0x10c23243bd8c52 0x87c0bf5309809e 0x383c8028696a617)) (q (w 0xb1c3338ead25c2 0x383e2798805013e 0x2f52802c5a5251d 0x1dbc6e38319102a) (w 0x245c8514815a1ce 0x193421d8e1c9b8f 0x11e42be86dea5c3 0x245c5ec530d88ea))) (q (q (w 0x1ccc1b68dc6922f 0x4c3e42189ae97b3 0x4c463a6874b1401 0x26ba161c2c320d5) (w 0x383c4fa506b9962 0x15442be8ae09c1f 0x201404f81ed17c2 0x10418c4be1853e)) (q (w 0x1a6447553138086 0x2f865f089f4a62b 0x365498bcfd308f5 0x382298cc76f068a) (w 0x1dbc08f8c631fa6 0x4c763339318a637 0x2f8298fc59d1525 0x2f8670789f5263a)))) (q (q (q (w 0x37d41618d951029 0x2056402809f0cce 0x4c7602580411709 0x4c74007810b053d) (w 0xb0c45f86c2a63b 0x199c5b791952252 0x4c7423a8805058e 0x27d47078be1102a)) (q (w 0x42e4579481593b6 0x98613082ea96df 0x2bca5f0c36b2146 0x3b521dcc3b30772) (w 0x3e642124e0f9f4e 0xc7c7078e232612 0x465616c876f0232 0x154a106c20d255d))) (q (q (w 0x383c8ca843d09c2 0x1b8c106876f0232 0x336451d8bd51816 0x1efc3b781191ac6) (w 0x383e29989ec9ac7 0x27d44d789691ac6 0x26126b1c81513b6 0x15046b151958aca)) (q (w 0x302a6b1c81513de 0x32bc4fd4c0b843e 0x2bfa605c2d91816 0x302c4fd83c70fde) (w 0x2bfe4d789f51ac6 0x1022605c54112d1 0x220c1dd42b98572 0x357472c43bb9042))))) (q (q (q (q (w 0x11ea441d15f1aaa 0xe44b4450b8a16 0x10ec20f8f789aab 0x1c0c7204d638bd6) (w 0x457e3c184169ef3 0x1dfa5c5cb8b1c81 0x187c25e86c10f9e 0x1d7c388817f11f6)) (q (w 0x276a3e7c2270ca6 0x1f3c573413d827a 0x3d7a3e7c9b50ca6 0x110452d53098e76) (w 0x13c42f1531d8d6e 0x4c8e17a8620a643 0xbba992c36510c9 0x1cdc38487011716))) (q (q (w 0x3de41774b8b86c2 0x3b3e6ca8ece9ef3 0x1f34328843b086d 0x2e43888a7d0efe) (w 0x10de3288c7b0876 0x3b3c007822d16a5 0xe161e38384845b 0x3a440858067001d)) (q (w 0x2f12767c1450296 0x19bc39a88d9149e 0x4c9e3888ae6978b 0x1d7c6184e8f9d1e) (w 0x27b2994c9af0c96 0x13cc95f413d827a 0x4cae39a89f0a57f 0x32864f78ca10f9d)))) (q (q (q (w 0x1f3a90dc1b52435 0x31d44ce4c9f993e 0xda997c9fb265b 0x1f3c4da864b1d1e) (w 0x1b74415800e9d1f 0x1f3c3258e970422 0x26d493c8c9f1942 0x307c74793270dbb)) (q (w 0x20044da864b089a 0x3a8a60fc7cf193e 0x11ec36d800f083a 0x141c74b82111d82) (w 0x3284325875f0e4a 0x10ec63187cf193e 0x1b6c05c4e8f936a 0x3a3c6ea800f1c3a))) (q (q (w 0x3284325843b18c6 0x37563e78c9f136a 0x37544e585351941 0x327c4008c1f138e) (w 0x2c7c5464c1f8f9e 0x259258fcae70232 0x20044da8c1f0072 0x2c7a60fc7cf193e)) (q (w 0x32843e7864b0ebe 0x1c9c36e4b1f936a 0x30c44d746dd953a 0x375699487ce953b) (w 0x2672747c13d1369 0x375463a8e8f0dba 0x307c4da8ca1044e 0x20ae150882a8dbb))))))) (q (q (q (q (q (q (w 0x281c58f853f12ed 0x1fcc65086dd13d2 0x4b1436ec7cf193e 0x32843e78c9f0fe6) (w 0x328429886dc8fe7 0x259c0888036940f 0x31d4503899b136a 0x14d465087f3183e)) (q (w 0x1d7c54e86dd1942 0x261201bc7cf0c96 0x192c5cb46dd90ea 0x14d46aa47f38f9e) (w 0x2aea58fc9ed140f 0x35544da4b979b2a 0x2aec9708d94983f 0x1c4c74b86db163e))) (q (q (w 0x192c01b87f30e22 0x1f3c64f89b51942 0x1f3c64f87e713f6 0x1f3e39f8f5e806f) (w 0x30223f3c575230d 0x19bc39a88d9149e 0x2c7e1ce92d28fe7 0x46e2604ca510f45)) (q (w 0x47242354c9f8fd6 0x37da650c4690b7e 0x854536861f0d32 0x1e0c5ee8b9f124a) (w 0xab4856894c9bab 0x202c55b8da90196 0xc943cc83e313ea 0x27c401b83a70f7e)))) (q (q (q (w 0x36a61b089690c8a 0x46544ce886f1845 0x36a43ff89ef18ea 0x3d7c38888bd1baa) (w 0xdc19282cf13da 0x1d7c1b089690e6e 0x4be44a64c238ca6 0x85449f9041111e)) (q (w 0x1ffc4f78a6b1e2a 0x36a41d38361064a 0x1dfc4b480371846 0xab47be4c238ca6) (w 0x74c4c29195129a 0x3bb41d2899d1872 0x51c61580ef035a 0x14c44ed807925b2))) (q (q (w 0xc9416782e50eb6 0x46e43f489ef006e 0x25a432289f10cde 0x27ec80a89f506c2) (w 0x20ac0074c399846 0x186c31c83a51992 0x14944ed899d021a 0x10dc45e8a6914ce)) (q (w 0x1a643e68c3913da 0x2e4388871313e2 0x1fa44f78f5f0c8a 0x27ec80a89f52372) (w 0x1d7c19289691846 0x26ba30dc653006e 0x186e30d87cd8f9e 0x186e30d930913f1))))) (q (q (q (q (w 0x1012415cc2916dd 0x14c44ed877f00f2 0x272472e89ef0bde 0x327c32289f10ca6) (w 0x25a430d89c913da 0x3c437903a880b 0x3d7c75a8711117a 0x3c6400748bd8ca6)) (q (w 0x2bec51e82230562 0x1cfc070837f22fe 0x194c0ef88bd080a 0x101630d89c912d2) (w 0x29b431086990171 0x1f3c4d78b8f124a 0x26144f68c9f13f6 0x27bc74a89f9080a))) (q (q (w 0x194c30d89c91cba 0x135431c8a768f9f 0x27d43c1866f13b6 0x2e9c4f884370d32) (w 0x191405c91bd0e5a 0x46543e78f5f0efe 0x39744fc89ef080a 0x186c32989c91d2a)) (q (w 0x10161d28eec8173 0x2f4407782151c0d 0x45bc622461b9eae 0x97c83e47cf9fa2) (w 0x2dbe9558e24917b 0x2dbe5b7810d1c49 0x4c12611c1131b15 0x3841bf90491962)))) (q (q (q (w 0x338a61cc1df16f2 0x107c8034c9f9972 0x332677889ae9963 0x4c12671c53113b5) (w 0x38682480e11cda 0x26ba6c5c7df1f89 0x3872070c1dd01c2 0x1b042df4da99f82)) (q (w 0x381e1b392828d83 0x32e621f8cb908d1 0x3286020804b1941 0x1e0c4c38e071395) (w 0x1f6435c86189c0f 0x3a3e0f293208c33 0x3a3c6498c3d08f5 0x1f3c4c24c3d83ca))) (q (q (w 0x3a3e3c488c08f9f 0x37da74ac53f13b5 0x1c041868e9790f2 0x1c261d387550e12) (w 0x3a8e35b85b51761 0x1e0c476835b254d 0x3b0629a89ec86b7 0x407a350c6a11e79)) (q (w 0xa042534ef186be 0xd4486144a784ea 0x3df61a88be69e2b 0x2f9c07880d3210d) (w 0xc9c16783a71dda 0x178a803c7550e72 0x3a4c834901fa332 0x21f43bc41ef83de)))))) (q (q (q (q (q (w 0x9cc63c4e93927e 0x40ee30582152186 0x142a820c1db1c25 0x3b0405c42e385c6) (w 0x1b6c70f450b93de 0x142a36dc651248a 0x109465c507d8876 0x1b6c27f4cb98012)) (q (w 0x387c25b80770efe 0x13fe3288645248a 0x2aec29285b10251 0x2c23d850b0db7) (w 0x387c25b84ff1c32 0x4bc01b8303248a 0x31ec65c87130172 0x41f43af86510c8a))) (q (q (w 0x32e629a89ee89ff 0x19443af8f0909fd 0x40548b185c089ff 0x3bbc21b8a7d00e2) (w 0x1c4c2858abb0876 0x1f341728f5f0c4a 0x13fc23b84750c8a 0x1e0c74b8f56886f)) (q (w 0x10de21b89ee89ff 0xa844fa87ff2251 0x3dc27f8e0b0d32 0x4c244fc83610172) (w 0x10dc4f680370f9a 0x27ec80a89f48a17 0x2dd44fd450b8a16 0xdc3af839b074e)))) (q (q (q (w 0x1e0c93a84fe8c4b 0x25342bf8efd13f6 0x29240e28a4f110a 0x18946248b8910ee) (w 0xc9c07b9225133a 0xd8432880b9006e 0x4c2421b89f90f9a 0x142e4e4850b13da)) (q (w 0x3b8a312ca4f1b0d 0x1c4c30e8eeb1eba 0x142c21d8c7b0e22 0x414c21b86510ebe) (w 0x2e474a8437886e 0x27d447689f08a17 0x169480a873d1a26 0x3d5c4fd8ff90fd2))) (q (q (w 0x27b432991db1392 0x1f34193875f13de 0x4d498489f9006e 0x21ac524836d0172) (w 0x27e453c88271262 0xc9c16793090a16 0x4d605c80370f9a 0x1d543c18d87205d)) (q (w 0x313c4fa8e5113f6 0x443898501071e 0x26742d38d931582 0x3bc07980f101ea) (w 0xdc16780b90c16 0x2722078c7cd0e6e 0x3c409c81bd23b6 0x24c409a89ef13da))))) (q (q (q (q (w 0x21ac43888271072 0x142c4fc8a7906da 0x4c2401b8327059e 0x3c63e680b901a2) (w 0x2ca09ac2c503c5 0x476c4f741e38542 0x15640d685dc871f 0xd841d38dd51cca)) (q (w 0x27243aa8737059e 0x1876193852901de 0x16042d382891339 0x1ffc38887130c3a) (w 0xdc3af864b189e 0x462a30ec7cd0172 0x36245f889310262 0x27c44fa866f156e))) (q (q (w 0x18744e48361074e 0x2e401b83270f06 0x1f3498489f90e6e 0x24146224131871e) (w 0x276c4f889f5129a 0x27241b083f31116 0x177461e839b035a 0x4c7480a91850c32)) (q (w 0x4c44fd87e90b4a 0x2e401b87cd064e 0x27e41c78985086e 0x142c32289ef2612) (w 0x3e8a01bc9ed01e2 0x1e0c1d38df7159a 0x4c61d28e6481e3 0x3bb414080f5200d)))) (q (q (q (w 0xd840788a6b074e 0x1d5419382cf038e 0x2e429c803681e3 0xdc21b89da806f) (w 0x13fc3638b90806f 0x3dc1b08e0b24a6 0x1e7a05cc7830e6e 0xa0639b836b228a)) (q (w 0xe3e77b866913b5 0x2be491f91511f39 0x117a21bc5a5101a 0x142e3878a7d220e) (w 0x142a30cc3251cc9 0x12dc639461d8b4a 0x433c71087d308ea 0x192e00d885c8c8b))) (q (q (w 0x18ac908861306b5 0x26d2328c7830d36 0xd9c6c346538962 0x3622363c9b11376) (w 0x1d8c61889af06da 0x1b1e4fd86690d8e 0x256c3afc3311c61 0x11b403c807712f2)) (q (w 0x17544d791ad0826 0x30c41b387350cde 0x276450e8763154e 0x19a401b8a25138a) (w 0x1d7c4aa47cda016 0x1d7e03c807712e2 0x236c3e690bd13e5 0x2494495888f14da))))))))) (q (q (q (q (q (q (q (q (w 0x194c80586c71262 0xe3c2c089f913b6 0x361a363c9f5006e 0x20e685e87cd94de) (w 0x26543b18c3112fa 0x263c4c0898d1316 0xdc32986c712fe 0x402c3348581071e)) (q (w 0x27ca363c9f913b6 0x26bc01b8871a152 0x222e4fc900b1392 0x293c4728e3906b5) (w 0x24dc49c86131d4a 0x42f431585e70cde 0x27444c089cf0d36 0x4a0a1adc7830eaa))) (q (q (w 0x45b4848497d8656 0x1e47298f4d1f42 0x4a648c18669006e 0x2574328896a956f) (w 0x1dc4a64ac192de 0x1c2428d842708d6 0xcac75c8e0701ee 0x223c3aa869b1582)) (q (w 0x22cc49b8a4f127e 0x1e0c564893911ca 0x34446c38a148e13 0x24dc5278ab70e12) (w 0x17542eb835b1592 0x222c55391832532 0x19a42c080370f06 0x1b1c4fc89db2016)))) (q (q (q (w 0xbba1adc38f13f6 0xc948148bdd02ea 0x5d61b38737059e 0x25ca384c32b1e4d) (w 0x175c38485d5156e 0x293c0ba89af154e 0x24fc49b888f104e 0x263c1d38ef506ce)) (q (w 0x1b1c1ad89d31456 0x16041c789db2016 0x17547a6435b93f2 0x12c46c446c7a5a2) (w 0x27d449b8a4f136a 0x11ac946844a9117 0x38c43af847b12aa 0x223c2d385ab0b42))) (q (q (w 0x361c20b8931134a 0x26f42588a150cde 0xdc198888b188e 0x19a44fa835b0b02) (w 0x1e0c55385d70baa 0x20e44dd441793f2 0x1cfc8c18ae920de 0x27e42c08417135e)) (q (w 0xb9a20bc66913ea 0x27ea3afc03f04ea 0x278220bc38f082e 0x42f425889370c4a) (w 0xdc4f189eb1366 0x3d32312c581071e 0x25e2445c07925a2 0x25c4258896f1072))))) (q (q (q (q (w 0x17542eb888b12c6 0x18943348417154e 0x27e42c0838f006e 0x258a20bc9f506b6) (w 0x4aca312c96715d2 0x41bc2ea846b084e 0x2a9c8c1806515d2 0x44322eac73f0cd2)) (q (w 0x18a40fb88d90e6a 0x310449b89e117f6 0x26cc85e84b115ce 0xdc2ea89e313d6) (w 0x3c1f18581071e 0xd3c51e873f15f6 0x105c1b089af06b6 0x271a20bc9f513f2))) (q (q (w 0xe622eac9b322b2 0x170c66e83998ebe 0x19bc3158c292172 0x273c52788e5135e) (w 0x12c449b89391862 0x1d4434d90bd0ec6 0x27444ec89b10f06 0x105c2ea86692016)) (q (w 0x27e42c0838f006e 0x36aa20bc9f506b6 0x3a948d690b903f6 0x1a6c3378eb30c26) (w 0x1e0c614873711b2 0x175685e8937149e 0x3aac03c8b3b0d8d 0x402c33485c712ca)))) (q (q (q (w 0x11b4032844a8d8f 0x3f0423d841b08c6 0x26642d385ab0b42 0xd6c4e786c70ef2) (w 0x24fc43e8669082e 0x27441c789d9217a 0x16044fc900b006e 0x18ac2ea435b93ea)) (q (w 0x27e42c0835b0b57 0xdc4e8841713ea 0xd6e1c7900b13b2 0x3acc1a781f7213d) (w 0x273c39a866f1072 0x26bc39f91830ef6 0x42f449b88d906b6 0xe3c01b89d113b2))) (q (q (w 0x19a44fa89f90b02 0x3d9c5b2435ba016 0x1cd433791351d66 0x42f449b88d9074e) (w 0x19a42c089fb0bab 0x26bc8c189f113e6 0x4282363c38f006e 0x120636786d50902)) (q (w 0x21c43afc38f13f5 0x27e401b835b0d8e 0xd6e4ed841713ea 0x105e1d391eb24a5) (w 0xd6c3fa8aa713b5 0x2fc41d391e886b7 0x3d741ad46c78f06 0x227412b90c886b7)))))) (q (q (q (q (q (w 0x355c52c8eb30d9e 0x38e453688db120a 0x29dc492892b125a 0x42ac2f38751254e) (w 0x1e0c315866f0d36 0x17840f0857c90e3 0x222e23c84750bb2 0x331a4ccd0a913f1)) (q (w 0x2912515c80303da 0x3d3423484c70826 0x393c82f4ab780f2 0x179c2ea85150b1e) (w 0x1d4466e82150e6a 0x42ac31592110c26 0x24ec482893711b2 0x14563c1869b1bee))) (q (q (w 0x460c94c896f12d6 0x25c433490a9135e 0x29b46b445d5806e 0x23b410a892502fe) (w 0x26bc4b78361115e 0x18944b1873f0e7a 0x1e0c01b89710baa 0x276c334900d13f2)) (q (w 0x43dc2138ab682ff 0x1a6c2f3866f0c56 0x175432989f08bab 0x184e4fc86690e6e) (w 0x460c99585d513e1 0x19a430985d5935e 0x42a42ea461393f2 0x27e44ed86690c26)))) (q (q (q (w 0xdc806817f13e6 0x27220bfc9db0cd2 0x5fc2eac9db2016 0x18ac6f2417f9a9e) (w 0x5fc4fd46138bce 0x1fd4048417f871e 0x29d410a92bc871f 0x2b3452c4625915e)) (q (w 0x14a2329c3ad1e6a 0x296255bc509023a 0x1de41db887d127e 0x27d428a89f89583) (w 0x3d7454389f1136a 0x19a439f918315d2 0xdc4f9900b1392 0x237c0fb86248a2b))) (q (q (w 0x19a454389f906c2 0x26bc01b89f30c4b 0x2b2680589c90a2a 0x2614379835f02a9) (w 0x24fc78787c5261e 0x27e443e899d0fea 0xe9c05c925323f2 0x2b244f884b1136a)) (q (w 0x402c4e48cb713ea 0x26bc01b89f30ea2 0xe9c73240b98a2a 0x2e656b80b882ab) (w 0x145639d87f50ee9 0x26d4258862513e1 0x2a9c3ff89f52152 0x4a644d7851513f2))))) (q (q (q (q (w 0x27cc05c89ed0ec2 0x19a41ad80371392 0x1d7c0bf89db2016 0xb3c1d38be68173) (w 0x11ec7e0843886b7 0x26bc39f908e8873 0x2e44e4832b0662 0x2e64ed900b02fe)) (q (w 0x18964d783271369 0x1d7e3d592710d29 0x4694301909f0836 0x1cf433486250412) (w 0x39f438c8aa70962 0x391c03c89648c4b 0x106c3d58695103a 0x8248d28603213e))) (q (q (w 0x1c64553873d0cd2 0x6e42e8481d9cfa 0x1b444a682f30f36 0x90c15082c503ee) (w 0x11ac63e84c71e32 0x30ac96880cb10de 0x261458581df16fa 0x293c48288d1171e)) (q (w 0x24dc49d893d104e 0x18841678585127e 0x26d44f689ef00f2 0x27e439b8969196e) (w 0x27243fb8e831002 0x469c312881d135e 0xdc5538f071cfa 0x6e625886690172)))) (q (q (q (w 0x2c2c0778f5116f9 0x14d44b442f380f2 0x21f45278b8f05e6 0x1884167893f126e) (w 0x32dc4da89ed13de 0x1fdc3a391a713f2 0x391c81b8f071cfa 0x6e425880b9006e)) (q (w 0x180a0dcc9c9135e 0x427c38c841b0ebe 0x2a9c1048e7d234a 0x6e6334873d0372) (w 0x29dc49284d1238d 0x1a6c337862b184e 0xbce3c185e70ea2 0x15842e58ae522b5))) (q (q (w 0x1d4485e858905e6 0x19bc3c1862b0bce 0x128c6d2882a85e7 0x35842e18d530d9e) (w 0x24ec52788e5120a 0x26bc17989371272 0x2e44f789ed2532 0xdc4f9862b0ea2)) (q (w 0x192a251c66f0f06 0x293c8d68eb31ac2 0x24dc26884c911b2 0x19bc25186212646) (w 0x27bc4fc862b2656 0x2e401b89f3196e 0x1fdc7238e830372 0x6e44f889c9154e))))))) (q (q (q (q (q (q (w 0xbce34d82f28373 0xaa433981f9190d 0x38242db8cf68947 0x16261ce92e289a3) (w 0x32b22e5c76118bd 0x1d9c8674621884e 0x141c2d881648c4b 0xdfe1bf89ae82cb)) (q (w 0xdc3ae859f219d 0x35cc2d28e208b63 0x3612325c7130e1e 0x29bc95346d18c56) (w 0x35ba179c73505e6 0x12f45d8473d9d26 0x1d1e3b385b50f7a 0x26ba3afc1131d99))) (q (q (w 0x10d4611479b9a8a 0x20763268f528f7b 0x20ae7708aa31985 0x3dba4b2c0cb25d5) (w 0x41846d44aa3886a 0x19cc8bc85f49593 0x21f45368a5c8ce7 0x1d541d3891f1226)) (q (w 0x1acc79f87d494bb 0x2b9e2dc8d1a95cb 0x208a574cc59135d 0x37f444248238e6e) (w 0x2dd668e89ae9617 0xf6e6b9872107b5 0x2e2623c85af1eb1 0x2e3a16ec2dd135d)))) (q (q (q (w 0x4a425c8d0bd14de 0x22c68e981a91162 0x2ec63518d970da5 0x65c5f3d21312d1) (w 0x488a5fdca3911f2 0x30f2618c1bd01a2 0x26143b883e31012 0x61c5ca4c3d8f7e)) (q (w 0x21402f829f10de 0x5b490e920d08f6 0x1fd44fb85a703b2 0x23e42d090690fce) (w 0x41a43f387f513ee 0x5f202fc5a10b4e 0x13d483487f51792 0x487402f85db0bba))) (q (q (w 0x48fa02fc16d03b2 0x33920becc330fe2 0x26ba060c0c10176 0xbe44d741878402) (w 0xbe617e89ae8403 0x26ba17ec321135d 0xbec4d743219476 0xdc61b889ae85f7)) (q (w 0x26ba1bec37d135d 0xbdc4d742ff85fe 0x1f9e51e89ae85ef 0x3aa072c0e5135d) (w 0x3744d740eb85ca 0x36e06d89ae81bb 0x26ba071c0e3135d 0x1d144d7473f8e7e))))) (q (q (q (q (w 0x81e10389ae8e8b 0x26ba16cc2d9135d 0xddc4d742db85b6 0xde61bc89ae86ef) (w 0x84a104c209135d 0xe344d7421385ca 0xe2e1c589ae871b 0x26ba516ca2d135d)) (q (w 0x2fdc4d74a3b96f2 0x2de660189ae947b 0x26ba5fbcc41135d 0xe244d74bd797ae) (w 0x2f1e5e389ae8713 0x26ba601cd15135d 0x9ac4d748a7914e 0x2ef65de89ae84d7))) (q (q (w 0x26ba620ccd7135d 0x33644d74c4999c2 0x316664189ae989f 0x26ba62fccd3135d) (w 0x32f44d74c739976 0xe5e172839698f7 0x26ba641cd5b135d 0x37144d74c879a96)) (q (w 0x2efe5df89ae995b 0x26ba542ca85135d 0x37fc4d74cbb9ca6 0x68e0d189ae997b) (w 0x26ba583cb07135d 0x3ce44d74b05960a 0x335e7f689ae99a7 0x26ba66ccfa7135d)))) (q (q (q (w 0x3e7c4d74ce19ee6 0x344e82489ae99ef 0x410a68ace6d135d 0xb940744d1b85ca) (w 0x347684f89ae81d3 0x22ea6a2cfd5135d 0x336c4d748bb85ca 0x2cc659889ae99b7)) (q (w 0x26ba633cc67135d 0x455c4d74d4ba1d6 0x356e88789ae9aa7 0x26ba6b0ce3b135d) (w 0x449c4d74d69a276 0x55e0ab89ae9adf 0x26ba6c2d109135d 0x3fa44d74d199a32))) (q (q (w 0xc0618089ae9b4b 0x26ba680cd01135d 0x329c4d74b039606 0x2b6656c89ae994f) (w 0x26ba58acb15135d 0x45ac4d74daba2ca 0x37568bd89ae9b8b 0x26ba651cca3135d)) (q (w 0x43844d74afb95f6 0x37f67ff89ae9bcb 0xe4a6ffcfb5135d 0x45244d7439385ca) (w 0x16ee2dd89ae9c0f 0x26ba172c2e50721 0x496c4d743919822 0x35ae6b589ae9823)))))) (q (q (q (q (q (w 0x26ba081c103135d 0x3fcc4d74ddd9bba 0x2d765ae89ae9c17 0x26ba62bcc57135d) (w 0x1b8c4d747438e86 0x207e40f89ae8dc7 0x26ba710d29b135d 0x21d44d74e3ba532)) (q (w 0x31e06389ae90eb 0x26ba5bfcb7f135d 0x3f9c4d74e059c0a 0x394e95789ae9c9f) (w 0x26ba694cd29135d 0x43c4d74e65a592 0x39b698189ae821f 0x26ba749d169135d))) (q (q (w 0x216c4d743bd877a 0x6360c689ae90b7 0x26ba106c20d135d 0x12fc4d746dd8dba) (w 0x291e52389ae897f 0x26ba74bceb7135d 0xe044d7420f841e 0x3a9e75389ae8703)) (q (w 0x27ca4d7cc39135d 0x3aae4fb8c39806e 0x3a4275bc1010261 0xca46d24ecd9a36) (w 0x3b862f592a89b4b 0xee62cb85910771 0x1f1451f84af1181 0x322c71b4eeb8f06)))) (q (q (q (w 0x131c17a8e869c6f 0x1a6c2ee85e30b02 0xcec6cb90ba9ddf 0x371c45a86cf216e) (w 0x246c4828915149e 0x244c5368abd11d6 0x1cbc3a48773218e 0x8dc18f46cf8f06)) (q (w 0x3c8491842378292 0x1ccc3444abd8ffa 0x1a6c2878a808d13 0x2afc4fc450f9072) (w 0x2b141c98bbc9deb 0x119421285fb1db2 0x4a2c00490590872 0x11d421b815f0b4a))) (q (q (w 0x2b3c40684bd09be 0xa6c3f187670c96 0xbea1c9cd4315f2 0x113405c44378e52) (w 0x2b1666a86be8bf7 0xdde16d837705fd 0x2c2567cc832265 0xe240f2828b052a)) (q (w 0x3f0483086249db3 0x6762d285e1033a 0x46146498fbf0bc5 0x1be4230462588ba) (w 0x3bf61aa932488c3 0x3b0a2dcc5b92139 0x1dac29287250caa 0x7e446f4f098876))))) (q (q (q (q (w 0x293c7bc4f0f86d6 0x1b3a78cc737164a 0x2ec0944f218cde 0x3f4c704852a9e4f) (w 0x2452798cf310252 0x3441b687731046 0x3ce640888b69047 0x3822541ca831d0d)) (q (w 0x272279fc56b0ae2 0xedc1d3899d1a02 0x26145ab87089e9b 0x199c70e470987c6) (w 0x4b04293811d001e 0x169c0e885db0ada 0x36ca7a8cf2b09e6 0x2c627a9c4f3100a))) (q (q (w 0x2e3447590bf0abe 0x106c3418aac9633 0xe9c58c862d13e2 0x3394386871913f6) (w 0x27e42848b570a52 0x4b5c23e83b1001e 0x13cc28685c71c12 0x27dc1968667130a)) (q (w 0x29cc4e4844d0172 0x2ab6293843b13e6 0xa840508fc712d1 0x37c454581ad037a) (w 0x441404685570ab2 0x1c5c38c847702c6 0x4742948aad0e1a 0x26145ab800f0a12)))) (q (q (q (w 0x13cc7958f5125aa 0x18d44f889f513b6 0x63c314862d0c62 0x1cbc19683e30b4e) (w 0x2c642b38b8c811b 0x4a7457b447786ce 0x24545278b8d1b8e 0x4572556c72f0ee6)) (q (w 0x110c67a800f0432 0x150c4b44b19884e 0x2d3458c8c231eb3 0x182c65b8f5113b6) (w 0x218c4c283611906 0x179c48582d706aa 0x97423890b70cfa 0x2454527891f111e))) (q (q (w 0x16642a6869b11e6 0x11dc5568efd1192 0x63c28685c70d4e 0xe9c85f88eb0d4a) (w 0x2343b989130f06 0x97619687550e5e 0x97423d85731e5d 0x3bf446485990a92)) (q (w 0x11dc4c281d1155a 0x42fc65b86a50d4e 0x63c2e3808d11d6 0xe9c3aa85a70a1a) (w 0x11ea046c60b065a 0x26d212ece8d1e8e 0x42fc1d38471a102 0x97419989f10c5a)))))))) (q (q (q (q (q (q (q (w 0x16042d089f71392 0x176c4fc87ff100a 0x75c27990d915c2 0x3a1c83190a484bb) (w 0x29b48ee92111b6e 0x1dcc2518913169a 0x1ce431587510666 0x11342d5847088ef)) (q (w 0x27dc23b89c88947 0x128c4fc87f50ffa 0x176c3be858113da 0x11ec7e0847d0bc6) (w 0x32dc4fa81d71e8e 0x303212ec60b04ba 0x27dc1998773055a 0xe3c263894d1392))) (q (q (w 0x9742ed91f31e4a 0x182c65b81d70ea2 0xe3e39c89f50c56 0x3afc482847f0d99) (w 0xccc3b986711236 0x27b44fb89c908ee 0x392c3de87f50ffa 0x182c65b81d70ea2)) (q (w 0x128c4fc87390c56 0x16841c7447793ea 0x27e423b919904ba 0x11c212ec9f50946) (w 0x2d3454085191eae 0x1dcc48f891310fa 0x27b44fb89c90666 0x392c3de87f50ffa)))) (q (q (q (w 0x75c3a8838f2332 0x27d4315860b196e 0x27c412e85810e72 0x1b4403c8620871f) (w 0x131c5a688db1502 0x4a9c53b89251256 0x18ac3058cb70ea2 0x11c64fa866f0f06)) (q (w 0x2a0400d84a910b9 0x121446c8b4d1d66 0x1b34522890111fe 0x15642a585db098e) (w 0xe3c4fc866f08e2 0x18ac39c825d0b02 0x11343a889f10bce 0x182c65b89f503ae))) (q (q (w 0xe3e7ae89f684bb 0x11de755853b17cd 0x30ac1c38e0d01d5 0x37f486e8b3900f2) (w 0x11dc69887411e8a 0xf8c4f98eab0b8e 0x1d0444189f4870f 0xe1c4ed8d2f0c7a)) (q (w 0xe1e3fe89f31d56 0x10e223bcca51d55 0x33642b580630caa 0x2bbc9788301225e) (w 0x171c1f18b39191e 0x47d423d43018ffa 0x21f448c899d1b7e 0xc043998773123e))))) (q (q (q (q (w 0x3694647911b13f6 0x14dc4ed84771672 0x27cc2e389ed070e 0x1ff41f18eab0e9e) (w 0xa4e22e82928603 0x3174539850918a5 0x195470e438784a2 0x23a21cc43b09d2)) (q (w 0x2c944248f2d06d2 0x210c3bc887710f6 0xda61db898501e6 0x11de57792f105f5) (w 0x318455d80c506d2 0x160421c86410a12 0x11f427489fb0bb2 0xe1c8cc847b2542))) (q (q (w 0x7bc4a6829303ce 0x4a7c21d9061133a 0x27cc3b587fd0606 0x3aac180825112d2) (w 0x189c314931483df 0x14240949057193e 0x13a429385250e4a 0x65c571876b0876)) (q (w 0xcbc09789f30606 0xa4e4ce83b71d56 0xda64f88cf10bed 0x290a183c30705cd) (w 0x1d9c3f685a5242a 0x27d433f84ab13f6 0x38e420c8a9f1d7e 0x422c6ab89ef08de)))) (q (q (q (w 0x29b429d89ed0a86 0xe6c213891b120a 0x23cc431889d112a 0x97c1f3833b10ca) (w 0x179c398891511b2 0x2d34540888f1c56 0x18b484c891f1226 0x3cac8b143878ee2)) (q (w 0x10e64fd899d198a 0x297475d89db13de 0x86c2a181972116 0x215c18383870022) (w 0x1dc41f3833b10be 0x2a042138db1007e 0x2d3448f888f1c56 0x245446c825f1226))) (q (q (w 0x179c398862d2132 0x43b40ca84388437 0x27bc23784a9095a 0x14ec84589db1aae) (w 0x1dc40088543032e 0x29b448f884b0bce 0x244c5a68a81084e 0xb9a183c62d2132)) (q (w 0x227418388191abe 0xfc43e886310ca 0x2d347158a811b62 0x245446c825f1226) (w 0x223c10d85e70e62 0xc1e3169099123e 0x32b416c8501207d 0x26d444089fb13f2)))))) (q (q (q (q (q (w 0xcfc19e8dcd06aa 0x179c1838351255a 0x182c2f785ed0e62 0x29b448f887d122a) (w 0x86c31690991226 0x3cc6fc852e860f 0x1d0c4f689b50ece 0x27ec4fc85010a2e)) (q (w 0xcf46e683551102 0x3bc2138351067e 0xcfe6fc8526867b 0x1e2425485410b31) (w 0x27b419f8df70f92 0x3bc21380f701e6 0xc1c19e8863114a 0x17b45368a810436))) (q (q (w 0x223c715860b0bde 0x97c4898b4d123e 0x18b484c891511b2 0xcf417385e70e62) (w 0x179c12f821b060e 0x182c2f785ed0e62 0xfc536891511b2 0x223c7158a811b62)) (q (w 0x42644898b4d123e 0x381c643403f8c5a 0x4bc43fb8669147a 0x27bc6d5829e81ef) (w 0x27dc29980f713ee 0x27da07bc9ed01ee 0x1b14741821b97f6 0x51207bc44d01ee)))) (q (q (q (w 0xe044fb425f99b2 0xcf628680f6860f 0x49fc19fc2071ca5 0xcf44f692f11d2e) (w 0x54c18290988703 0x3a5c24489f1011e 0x241446886cd1732 0x24f4155884b1682)) (q (w 0x2d8c49f89391276 0x27cc65b86311d0e 0x26144a684db0702 0x77c0f483b70b1a) (w 0x3a4c736899d1672 0xf8c183833d13da 0x426a182c75513ea 0x35243f98d8f0036))) (q (q (w 0x233415582a7149e 0x136c3378b99119e 0x1f4c1ff87dc8557 0x3c7c66c8ae8867b) (w 0xbda1c0c70f0e46 0x293c10387a3069e 0x22444808cd9001e 0xcf434c8fcd0d9a)) (q (w 0x1d9c15585810702 0x253417984db13f6 0x6b459c81e9232a 0x11344fa8e6d0cde) (w 0x4cac305850d07c6 0x1e451d8985148e 0x27c471d89f70c5a 0x3c21e8e188557))))) (q (q (q (q (w 0xb1c3338247040e 0xaae03c8a470556 0xc3a19ec1e91911 0x14921c0c2cf0652) (w 0x15646f8438788b6 0x30c17f8557069e 0x11ec2ce8fd30176 0x1c9c39282711e62)) (q (w 0x180c8c887190e3e 0x199c18187450412 0x42fc73f88ea8873 0x27c4316867b0cf2) (w 0x3d34397866d0872 0x214a21cc08d133a 0x426401f88c50d4e 0x1cbc197874f0c5a))) (q (q (w 0xb74798403f836a 0x320222dc71d0e52 0xbfc36e843d00ca 0x1d14104919108b6) (w 0xd3c1b3803f13e2 0x2344ce81b50d8e 0x422c2a189ef13b6 0xcbc181812f0ee2)) (q (w 0xe9c0cb872f0f7e 0x2c7c0cb812f0872 0x6d43a7832f01e6 0x3a01fc54113de) (w 0x4a5421d916718c2 0xfc4f992e10ed6 0x15044f784f3032e 0x2d5c0618a528873)))) (q (q (q (w 0x14246ef8abb069e 0x194149800f0b02 0x10ec6f68ffb1c3e 0x10e44f992e1252a) (w 0x65c1978667007e 0x13cc07981b507c6 0xfe4ce854113de 0x65c4f78f5115c5)) (q (w 0x1dcc48f888f0e12 0x1d3c1d385410e5e 0x8c8884293865e 0x26c273820700d2) (w 0x2b2c8c2800f0dba 0x27d4868894d187a 0x5b40e88c830526 0x2eb44f7888f0e12))) (q (q (w 0x1d3c3b98541123e 0x65c3978799065e 0x364a011c9f3074e 0x1af42db8a7d1ac6) (w 0x18f44ed843b1b72 0x1e643df89f51a62 0x4747b0409b8c52 0x18a470c8065001e)) (q (w 0x27cc0cb843b0046 0x10e660589ee8527 0x26c0978293252a 0x2b8c0cb89f30046) (w 0x37bc28386da8527 0x2c004807108d6 0x8c14986550136 0x10ec3b58303025e))))))) (q (q (q (q (q (w 0x8e4f9819715c6 0x2d5c149c5592165 0x24d44a689170b02 0x34c4973866f217e) (w 0x4c44f7803f13ea 0x26740da80f30a82 0xcbc3a789f10046 0x2b8c1d383e30e5e)) (q (w 0x4a5404d899c8047 0x422c43e89ef101e 0x1a644758df7127e 0x8c55a8db9042a) (w 0xcbc3b889f315c6 0x8e1d381970f06 0x23aa046c08d0871 0x182c4fa8cb70c62))) (q (q (w 0x150c01f89da8137 0x26740da80f30262 0xe9c011809b0e9e 0x4bc011808d065e) (w 0x27c4e44023832e 0xfe4fc89ef136a 0x1174647809108f5 0xeac1da803e811b)) (q (w 0x24635e8db8807f 0x26e21d8655165d 0x4c653e8d7d05f1 0x216a237c7ff19ad) (w 0x345223fce690232 0x1c7417c44a383d6 0x169495c44ab8e1a 0x139e3a49140895b)))) (q (q (q (w 0x11ea210c7490841 0xe12280ce092486 0x15f480743858fca 0x423228bc47508f2) (w 0x123454b452f858e 0xd6a2a4c5a51866 0x324480f435b864a 0x153639d8a948a97)) (q (w 0x155e167835f1dd9 0x3a9a15cc7ef0571 0x4314720456b8956 0xc7c18c82d90736) (w 0x1e0c8558cdd042a 0x167633787510d36 0x3092310c7cd14b1 0x3412338ca3315aa))) (q (q (w 0x1624304467d8ab2 0x1b1e6738c9a8c13 0x52a36dc2dd05f5 0x1c0c3cf47099636) (w 0x1f363238f1c8e87 0x1e723e9c7191ba5 0x1ad45de479d8e5e 0x1b8c18c46b58f5a)) (q (w 0x1eb61668b108dc7 0x3b2222fc70d08bd 0x16346bf47f38fda 0x21263998f1a901f) (w 0x1762429cab92389 0x4042ab48579f82 0x1d746c5487b874a 0x22963b18a9c9107))))) (q (w 0x4042464c3512441 0x43ba467c3ad1bc6 0x95c5e0493d8756 0x172c77f84489477) (w 0x415423045cb8ec2 0x2d3434d87511762 0x246c482891314da 0x147b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3456776133339891872641972057149234950594150404),(9,1459208065542299657),(14,126034243265919892595023877),(17,4686036011200463429657),(26,4685909879624235917343),(27,2040039),(28,16711606425),(30,108203214755541699262603271),(31,572025328839942191),(35,113260906135695),(36,126457260597391),(40,72240955565824604694970503),(44,8782535928677774482651515682463790),(46,779210157246783623),(47,1139534411454455953),(53,1044947826981871749),(62,1080995317645107374),(69,130302598054029),(70,77380587521269540593410208),(71,5801001902343641559859117187842065),(72,76775645023141755612676297),(73,130857387729079),(74,370272078236985594391291418254612587675654),(76,62870599701049876713406600),(77,1071983719337238711),(79,139103321989303),(80,68010157747890537482051728),(82,11806208971939372064785),(85,7121222419309793493125),(86,515045321926098099812703469702),(92,16711950408),(94,8191075032088595030158),(95,98417364869254),(96,1148541614467227795),(99,127008962437172),(107,1033125766064871882756),(109,84122639949876),(110,86321663205428),(112,968360241816281140),(113,84122639835188),(114,86321663090740),(115,824244503850426503),(116,85772108734517),(117,702643465285042229),(118,628946386297930151885490462885),(120,2576175535504918568270860653076505),(123,1139528366959370292),(125,11437373172956122243091),(127,9445746381771072979101),(129,707149263868567604),(130,13872496536165877743671),(135,7121289976603275853876),(149,1148541614736023735),(152,8191322751509583790132),(154,1153027620096680081),(158,136903560593591),(166,711647910324084761),(168,23576857594774246954082331),(169,38387564200851427920691238),(170,2576175540339293496502987849465878),(171,6936691930377273630772),(172,549700692219197856098387468438),(173,9224385467181551575197),(175,1153060607929049303),(176,1085491219616694358),(178,9224362949183750496415),(179,9076870067984168173734),(185,2576175538829464527169595507990557),(186,940927521831035315783253532701),(190,9408852905719422787737),(191,136904297742360),(195,11611185204),(196,66497856775238581576958099),(198,59546533312454463620956212),(201,26125390024826175387184786943403835493996145197060),(203,14362288153),(204,84122438541446),(206,9445881507353758081184),(207,609136020496080754006604038278),(208,557121078272726585324201902213),(209,77378373745313420347080756),(211,68010157743385838343037070),(215,4237560836368527116421913098799508570543112198),(220,1121506816657260608),(224,711654512695975969),(241,7674566190327542120497),(247,9335065921727062917175),(256,1098981675118133300),(259,11074052148),(260,15369281588),(262,846771847970201652),(263,1085494519158644788),(264,8560329705974398378119),(265,1026915284114505781),(269,136355616833729),(270,8523364151435908800665),(277,76473634987712128990503090),(278,8523364136589078970500),(282,139104933036233),(283,74357534913294641977827478),(292,1000352270494138369670474276896),(293,220455974060076),(296,1139534415212847257),(302,4868342873543808695749678541365301),(303,720660063086231604),(304,93091309770781282659573780),(305,968378385771577497),(308,9408979022450967945369),(309,1098976177224319028),(311,136353804779545),(312,9076811512392852299977),(316,123705327009937),(320,940927521757234823741596647469),(321,70622985924103462791720735788228821039),(322,108203214755541699262930991),(323,10268852361),(324,38388006882151508784439321),(327,8560320688878868045960),(328,8560329707621518287023),(329,8302034742798030348381),(332,1153060609405583580),(334,131402243891334),(335,14362542201),(337,2576138394884560044429112944885777),(341,564565645093398088152492335156),(343,4132331908230449299472),(345,9408852905718818807991),(347,106115355779217),(348,9408924951217691918511),(353,77380144830927622167339181),(357,76775644847480476873769104),(362,15385156547615750807578),(364,12282388532),(365,12550823988),(366,12013690932),(369,74357940935334443680751763),(370,7084410015748688412725),(371,2140065532221906542598),(373,11363464596172608667668),(377,2576175538829538377219378900549704),(378,14130714927699797540944),(379,103365100077108),(380,1098976176620339252),(381,1098981675118002228),(382,95118292983860),(383,9002857882567748780084),(384,9335065928873888497719),(386,626470202844039693329924284468),(387,1139542660073062452),(388,11437274089914821238809),(389,2576165636820418230639172333789222),(392,86869942214751),(393,74357129229051205103542439),(396,104465886920854),(400,1107989974219931700),(401,7932955736241568268447),(414,9408924951215208538164),(415,103364361756724),(416,130870721258093759498174490),(418,8560302678328783478967),(421,85770296107069),(422,1022421581635739802),(429,314471831225602389870454767636),(436,107602810205992344533631012),(439,1085494519158989007),(440,106115557187636),(441,140202833617053),(443,9002853371271070253108),(444,139100906020916),(445,139100905914525),(446,106115557072948),(447,106115556941876),(448,93696215663654594907783190),(449,140202699579596),(450,9408979022450968158381),(451,4990057139416048119476405591638153),(452,103915527053364),(453,139100905906228),(454,139100905775156),(455,16175079544),(456,1139536613296111668),(457,5172640919135090053105432059625624),(459,1135011021691519029),(460,1416267480067691236941042362310795070001217575),(463,1751935993403244575),(468,8560329705973458854023),(472,9335137992517187403981),(476,4685900878472496381983),(477,19345137664825822487609374),(478,72543961761470703555387444),(479,9445602263833345523871),(480,140200686117036),(484,968380033428299912),(488,140200551833772),(489,140200551743647),(493,77078097766904607815360671),(496,9371806280889344049310),(503,136902687572032),(514,2393485283571957786742675072081942),(517,9445602263833949544608),(522,574474001627545014367587459225),(523,2576145825245948874594892160344089),(528,115457101795697490986917919),(529,9335137995816192016584),(532,108203214796074095909396553),(539,1098994320172810292),(540,15033630841),(553,562189010621888952252984812037483732213782),(555,2576145827361938038853907807453232),(556,136352864600089),(557,4564074536701151770123606389096500),(558,9445746393866841956512),(559,9039940546092196282568),(560,13208422760010325221414),(563,574473094674898860917516206212),(567,1121528813467656244),(568,4868276003018292260885869923967068),(569,224306412503116),(571,1139516820543406132),(575,67103315953355358341333044),(576,61146779985817827149733313980473409580),(579,1459226207484157956),(581,9003056068993060839629),(584,1013431975707672717),(585,8560316192426267582662),(590,1148538315932745878),(593,1013394038529761332),(594,13577312602189103489072),(595,18777455051243149394418089102080794656),(597,135800693096500),(598,9445881507353758130336),(600,16711983287),(602,8855446084306689687696),(607,1121499671577124916),(610,72846562295392469364818062),(614,14093884489946423287870),(615,67798376576661560934468366874886914121),(616,539806844529100977525486698641),(617,77380587593335931865243849),(619,3320765255821304053764),(620,111225344864159680946511889),(625,8560329695528098078856),(627,115457101795697490987040815),(639,38388006954214600514904086),(640,72846340902934538966605960),(642,1801492083522560018),(645,633902378212016725990781411528),(647,59485528986915326377045499185126367292),(650,1139547611433074913),(651,9445867996554338762908),(659,122060220711062),(662,1148536115969646727),(663,9445818459158669271233),(675,9445746381770133455005),(676,9408852905719288570009),(677,77380587593328783898837152),(678,1148557009912299708),(680,77380144799410121357140121),(681,628947897159989211547749826710),(683,2393485284176420696551638926860310),(692,3542193746400837730332),(693,1153058404811571252),(699,9335083938325132976273),(701,138553499295900),(703,96718677547956825762471984),(705,314466089934835922396606816260),(708,1751935993403334700),(709,106389051208812818512216095),(717,38084668604606074516504606),(718,40877472922764031140061478763438579777),(725,2576175538829538377217728290676789),(728,9445881520549575532763),(732,1148536115768320153),(733,9408979020804116783156),(734,1008928926440464542),(735,1071984270166769830),(737,13208440776058035019846),(741,75264118786714899630899400),(746,136904297742400),(756,224307217989731),(763,107598678058758090038738980),(764,107599010140684363212816420),(765,16711950537),(770,1062977070777794724),(772,30225543850852327656562692),(777,309519165776233375327597371445),(778,38387896242220013063675951),(779,115759001155155279460483110),(780,309520675531379683284700364822),(781,51512290927688938728386912515430735925),(782,633902378212016725990982738120),(784,38388006967746293205024828),(786,9445746393866438967453),(787,8781690632659889864870),(799,122060220588179),(800,76472860093842898354847876),(802,42540468503563585849316579985233526940),(805,5192928282312841064356876314665161),(808,63145591216896164340720242416517832733),(809,2576175538829538215069448933728281),(824,2393485283571957786744324742176797),(825,7464808182514804135206361469042733),(827,51177813418727111886541525564109504518),(830,1153045206041075745),(836,2576165632587738844808485624078365),(839,9445872502354197463197),(842,1135039063399170237),(847,108203030288100962167349295),(848,314474553079813667132507897902),(852,21104030033901339208544336862708727864),(858,5132046388157991812474359244103732),(862,76775645059170552631640265),(864,628946084066479752377378791590),(867,7896026206651404198021),(871,314474553374970580062079615032),(872,13134644792563942072388),(877,1098981673104728116),(878,81922609283100),(879,9445746396616157946057),(881,8449478081103512387636),(883,5192925804921273141655914646208686),(894,21103847425351937794003856275733217300),(898,886439425257561279649062641747),(900,720662262310830132),(901,127243944051482240049889330),(926,38387453493340096380002329),(927,16712114228),(929,14020088509751603200051),(930,16443547700),(931,9445881522746920943823),(943,968380033428299924),(955,1121530463808921783),(956,11437553313092724842521),(958,8302025743298779676831),(959,17181909224),(973,1098981675117879348),(974,14020088513051010891868),(977,1711436585126035516),(978,309521583996816493258520043549),(982,1148522370866266163),(988,1153060608667254972),(990,968387732828315801),(993,1002839635146589524105638330372),(996,1720444884026638398),(997,1445725306757038142),(998,8523427196882553733255),(999,386275075358320667287496359953),(1000,1139543212379906212),(1001,1148548762098712766),(1004,1153061708313116862),(1005,17114800369),(1011,103364630192180),(1017,1148550411231813822),(1030,77078356133924276428005582),(1031,14093884494344469569567),(1032,216055242866692),(1033,218254266122244),(1034,8301904128510815764552),(1035,213858904293420),(1036,222652312633348),(1037,3318039),(1038,8892402627247341117606),(1039,74357940782199408342237236),(1040,216057927548972),(1041,20771641897890264323698981343733194777),(1042,905311496703254663),(1043,3547445),(1044,720662262310830213),(1045,2535600817611565187643751281172505),(1046,3318031),(1047,3547409),(1048,62870046294216368882516103),(1049,63475357754257671850197139),(1050,16980549752),(1052,38388006967746293205286972),(1053,3547417),(1054,136352864862328),(1055,139653412757623),(1056,3547421),(1057,85765463941141),(1060,762607636604166552172183658516),(1061,3547423),(1063,3219749),(1064,3252517),(1065,21103786600415720133422095515993243679),(1067,9445746397716005208265),(1068,9445746396615688069273),(1069,7785390790849267400756),(1070,3320765255824928448516),(1071,217707194990636),(1072,216060075294796),(1073,222105241501740),(1074,224854020571180),(1075,4259615217133407037070513791978543282611765292),(1076,702640713217089569),(1078,51180267763613152794333976917988253716),(1079,86321931657350),(1080,21104030021522241010247460868982374465),(1081,2140029502323630850052),(1082,86321663098932),(1084,3137847),(1085,2393539754444843617994706369372189),(1086,3547447),(1087,1787978535861379090),(1088,126035018231867610875183154),(1089,9408979025203170099420),(1093,77380550627781392704594073),(1094,8191322730618124664967),(1095,3547457),(1096,8191322753158112985223),(1097,968389931113570457),(1098,3318085),(1101,3252551),(1102,3318087),(1103,67103316016415098771914884),(1104,51177630844839428511210078645851930630),(1105,217709342736460),(1106,136904768413748),(1107,1153060604707446836),(1110,38388006967746293204910118),(1111,38388006967746293205008422),(1112,557140120071893146995522715793),(1113,3449175),(1114,933445177517486532621052477519),(1116,2454463750953809455401036138545184),(1117,864795044049289269),(1118,3969690554303389798429058855267370635759140910),(1119,140200014872726),(1120,29017724957496355706208286),(1122,2576165636215955190224169480749087),(1123,51177630745803016331848049084952788996),(1124,93091568047717962198982676),(1127,2576168112700127735912759235444767),(1128,3514721),(1129,8892362091551219843205),(1130,93694961046367352297766943),(1132,3416421),(1133,3449189),(1134,3481957),(1135,309519165776233357734605922340),(1136,3121511),(1138,3449191),(1139,3481959),(1140,2941239),(1141,38388007003778938716012600),(1142,14020088513050473963580),(1143,9408965508355497320620),(1144,33854018585804027250196524),(1146,1040432131183157383),(1147,2393485283571957786742675004956694),(1148,14362935417),(1149,1044962122311188663),(1150,96718751605150747711701024),(1153,2393604140929220610521119093817382),(1154,3481969),(1155,40878122078713591506643612087557226551),(1157,124826092412252981700476978),(1158,38388007003766291043885087),(1159,309519165776233364882236907537),(1160,4464580473187998277652),(1163,2576175541247943486330891066376248),(1164,93696437038111870624899103),(1168,9408969986661927780404),(1169,314474553264218049226603929629),(1171,9335115478367811158180),(1172,1148518522240204950),(1177,3137845),(1178,2454463750953809455402135918673952),(1182,14093884491595489222703),(1189,77380661425339424065429681),(1200,74355948353677314230747160),(1202,93092785803076889464971293),(1214,314473646274561299195126587417),(1228,76167012617679747336822837),(1239,968380033294082100),(1283,136901479374935),(1291,1080990369707925609),(1293,9298194966416557285481),(1299,9150666049822886010953),(1301,5050877122663260428804862715420773),(1302,134698496884788),(1305,96716463916146683877253149),(1306,13422764129),(1307,15033376855),(1308,15034138745),(1309,762606125262424594248332877869),(1310,113945944480637461352546351),(1311,14093884498194169839678),(1312,14093884498192558907423),(1313,1148541614467727558),(1315,968384431072108596),(1316,3383607),(1317,2547993),(1318,14093884498192760234015),(1319,3416445),(1320,3121505),(1321,7564052382712138514580),(1322,9335065929424517562561),(1323,77077581330118790929023142),(1324,14093884498193834369086),(1325,9445881514500583710918),(1326,113945944467105218839371798),(1327,7748648029807043665453314189025302),(1328,93696215663658443332821014),(1329,11437373174605322559519),(1330,1148557009912430812),(1331,1148539965200285846),(1332,1148536116573626521),(1333,38388006895667805359087654),(1334,3383679),(1335,3137917),(1336,87421443301508),(1337,1013428127551529110),(1338,38388006967746293205008432),(1340,93091900048575593386844185),(1341,130300450308196),(1342,134705074331846),(1343,1013397337601654920),(1345,21103948896836493624020395472378642488),(1346,1148557007965921332),(1347,139104932864201),(1348,9150310206077084893214),(1349,2576175539735826751408600114397213),(1350,9187523502031695700121),(1351,869283249036984350),(1352,5645379301272462032926),(1353,9445818456959444811977),(1356,140204713124072),(1357,11806776483217989402680),(1358,136905708339252),(1359,111225640025578959729721392),(1360,64987179143083960426365063),(1361,7933032307332046069895),(1362,36572293687334791633207316),(1363,17181909193),(1364,1148555905970987158),(1365,1049444273005068352),(1367,11363739315200122454036),(1368,13245199145770534174752),(1369,3137895),(1370,1040457422434017446),(1371,1108007568553533587),(1373,1040449725517078678),(1374,76472860116370242340880544),(1375,139104933036257),(1376,314474553079777608646191734809),(1377,14093884498194169970750),(1378,74357793419941843433873586),(1379,999917328266420359),(1380,70126220946838673094656133),(1382,3137857),(1383,68010010358585532997468212),(1384,869283249036443676),(1385,2535603293493525574025291447631910),(1387,136905372737737),(1388,135802303709236),(1389,106115355779246),(1390,106115691282558),(1391,1153054008711544992),(1392,9445818456959310438560),(1393,13422764057),(1394,633902378359595188228338614447),(1395,77380661402831872966623391),(1397,9445872508951536042172),(1398,9445872497403911602276),(1399,16980549684),(1400,111225861422538290530746416),(1401,3320765255823988736044),(1402,140754200461527),(1403,4021822604766240948252),(1404,1148557009174143191),(1405,1098981673708707892),(1406,136905708437705),(1407,7121267437711665987636),(1408,968384434159108228),(1409,9408699765736550334516),(1410,9335178524913699397684),(1411,9445872513898734166068),(1412,9445881489758954447001),(1413,11843381721201604542526),(1414,77380587570808036982833302),(1415,3088693),(1416,1148522370866495638),(1417,16174760113),(1418,1148557006153613364),(1419,1107989974219931795),(1421,86321931657268),(1422,84122639171612),(1424,1044947826982305928),(1425,105015844151461),(1426,3416373),(1427,9445872508950931939516),(1428,9445872508949925167261),(1429,9076766473647195152519),(1430,100617327526020),(1432,1139511321576022068),(1433,104465886994582),(1434,14130498728525914570784),(1435,2352920464364654436887582388551712),(1436,88520954478656),(1437,725165861937872960),(1438,76473782561664169179316385),(1439,725163659088871452),(1440,3449209),(1441,299617156655956188533887336477),(1442,299616552193046385068060434461),(1443,20106967047816328580607980009158869009),(1444,8449622213886123122823),(1445,1013428126947205273),(1446,3383655),(1447,14093884494344469831742),(1448,76473450493253093336817872),(1449,116010759012502),(1450,119860794851527),(1451,105563586273341),(1452,77682560577619534917410966),(1453,16624095218389588881104917),(1454,1148518520562180148),(1455,140204444647617),(1456,9445881507353287975065),(1458,38388006967746293205024816),(1459,2576165636215955190226369040875551),(1460,1144045712428294318),(1461,72846562326919316090921136),(1462,633901471333153050184327495877),(1463,1040453574142926980),(1464,9445746390018014355616),(1465,9445818463007429755053),(1466,1121500773102043188),(1467,36572293687334791498874900),(1468,1098981675453677620),(1469,118207768879236),(1470,84122774044702),(1471,968374536339898420),(1472,100615582834820),(1473,1085495066498482312),(1474,1085478024068251784),(1475,6715326495144419672197),(1476,9408947489558740263112),(1477,37782916733511589930901524),(1478,38388007003775639375806520),(1479,14020097521897922011165),(1480,314474553079777631738687561757),(1481,84121766518805),(1482,7416307274094698725521),(1483,8523364151435908800644),(1484,106389641527148872808505361),(1485,905329638242435217),(1486,8302034745000006516893),(1487,21104030021515892747557267085877198886),(1488,711652310518341665),(1489,93696436785893249061896230),(1490,792301272474878625565158596629),(1491,141303955308608),(1492,314456417236916848212670988320),(1493,2576175539735826751410799204630559),(1494,933445177628180501811991920693),(1495,96718751479049957943935007),(1497,1035942826683719814),(1498,1040449723704950919),(1499,623995533130310267332200112324),(1500,130307698565256),(1501,623994323909329234524088893573),(1502,139100905914420),(1503,9408979020803176914996),(1504,93091568025198314727579684),(1505,15385147574505182167100),(1506,126035128889807458127020068),(1507,1121496923536261172),(1508,1139531116677685405),(1509,9335097462319832735945),(1510,93696104730989123407880230),(1511,140204444229811),(1512,11437553318590417379366),(1513,604170053135926692917126078488),(1514,9076667379610174193814),(1515,1139511321575858228),(1516,2576175541247943450299891802611741),(1517,8264852992934283845665),(1518,14020097521899197399100),(1519,314474552489270129104798400543),(1520,7708078258839841559098541828579348),(1521,309521886338924824917369618461),(1522,2352920464969264934159934936088608),(1524,633898146676441616215547707565),(1525,9445818464106941382829),(1526,9408924972110761763009),(1527,140204578291884),(1528,2535603292888877994092713793224736),(1529,114852565098911132782436397),(1530,1153027619291390109),(1531,1121499673590530100),(1532,633901471333153050184327233708),(1534,74357940935341591244529842),(1535,14020088513050675093573),(1536,9076653868811292082326),(1537,1148518520964980788),(1538,138003139313814),(1539,578539513006268212442194661313869657817135),(1540,1589839395187032124),(1541,10201538657),(1543,9408830389920510238877),(1544,9445872508950931791924),(1545,9408947493956786569375),(1546,139104932995287),(1547,633902378470275652120437309614),(1548,5172633491494854327295388845072537),(1549,1121531010141839510),(1550,9408947493956987871391),(1551,16710549528),(1552,716156463458951304),(1554,93696104744499372399837215),(1555,14020088513050473963612),(1556,14020088513050473570349),(1557,110511657263252),(1558,96718234826099057001496593),(1559,7084252354570109820981),(1560,792374714829082662683344609305),(1561,9408852905719489896601),(1562,160950945523586523114898718742),(1563,96718677547953526690521113),(1564,2039910),(1565,14093884498192089227295),(1567,9445818464106941358256),(1568,9445881522745175892020),(1569,77380661402831324217827543),(1570,111225787599526599590420497),(1571,14093884496544566927454),(1572,1148518521837371444),(1573,9445746393866908729503),(1574,1121530463808921815),(1575,1107986125392363572),(1576,1144019871287582878),(1578,96718234970215894479208465),(1579,1121520016703365172),(1580,9002812836675132104756),(1581,13171538285660035973180),(1582,1040455223410835663),(1583,1031422181135917108),(1584,1108003719121903763),(1585,118210789040275),(1586,968374535333134468),(1587,77077322904563871630131252),(1588,9408965501208202059959),(1589,106115557081245),(1590,9408965512753745240223),(1591,963883583378350217),(1592,1107994922022486151),(1593,124807187562548),(1594,4686035998006323879967),(1595,38387490413869084560539692),(1596,628947897750361596845895303334),(1597,124805576818740),(1598,91819959591047),(1599,1085481872896082056),(1601,968361341596360756),(1602,14093884498192089145375),(1604,1148550409083945012),(1605,1720444884026351671),(1606,7748766872050815147554488925798470),(1607,9445872500153832251552),(1608,9445818456958974943392),(1609,9445746396066401747101),(1610,905311496569036933),(1611,13422764119),(1612,14094316880042885357686),(1613,87971199107205),(1614,136905708339429),(1615,74357498236005668173193351),(1616,70126220915305778919956615),(1617,1139500876215558196),(1618,10201538647),(1619,9445872497404247441460),(1620,1040435979809603759),(1621,9408884439714182652111),(1622,16442687540),(1623,1148524020133937318),(1624,567041223198826935265331978373),(1625,16912425077),(1626,9445872508951536099516),(1627,131956831412335),(1628,15033098265),(1629,905311496300437556),(1630,1148536114761687092),(1631,5192923331761572848961158962184352),(1632,77380144857962415681773744),(1633,93091900341310668878880793),(1634,1148541614467629206),(1635,633883636688441236072824627301),(1636,1121499673254854708),(1637,67103315912816914783772817),(1638,14093884496542821785631),(1639,9371810785588952809630),(1640,1135012671898640540),(1641,968358592548855860),(1642,1108016912255041711),(1643,140754200223796),(1644,84122639843380),(1645,9335183005420361007156),(1646,108203214782563847118823462),(1647,765085332285368784425711026229),(1648,8117436673482284015668),(1649,13422567511),(1650,1148541614467727510),(1652,7748766888976957276835357435682910),(1653,111225861422538290866479152),(1654,2576175540340363448195508410384416),(1655,8191178623676855869590),(1656,15301812341),(1657,13208332683068834390054),(1658,13208413748962578186278),(1659,125906363514932),(1660,77078282337941882249027756),(1661,8892371098750475092104),(1662,6494006103054195196039),(1663,136352864329753),(1664,1085491218207727668),(1665,1148541614467588255),(1667,139101174472878),(1668,6051198665896525602885),(1669,77380624486820780614983845),(1670,314474552120375782775898505247),(1671,77380661402831873436532908),(1672,9298194926832661831741),(1673,968361891083739188),(1674,720660062750679092),(1675,77380661380308377741394079),(1676,1153061705292709940),(1677,85771907293237),(1678,135802303840308),(1679,14093884496544566927422),(1680,70124745018141798422585480),(1681,5192928284428498061084938158391454),(1682,1144014365272825887),(1683,824242854582960260),(1684,1098978924325543988),(1685,1026930674324349033),(1686,8412616117600708796470),(1687,125357748330601),(1688,131956697145449),(1689,314474552415622775944287592494),(1690,100616522317956),(1691,950360136756641924),(1692,138553766912117),(1693,9445818456959444811983),(1694,9445881489758954430617),(1695,314473344264642967556124303385),(1696,61964864639088882328150152),(1697,1148557008301646014),(1698,1031424930250530868),(1699,1747438441694011396),(1701,1148518521434718260),(1702,115461677007078480159907902),(1703,16711950448),(1704,74357461301979076927676551),(1705,76775866442592142153121844),(1706,16711606296),(1707,59489565169092874325779411905010057288),(1708,7748648029807043665453314189025305),(1709,633902378470167539337678536756),(1710,76473561187227784720392392),(1711,93696104730989123407650835),(1712,1107991623890296884),(1714,16644636824),(1715,1080994217999442092),(1716,1031434828539559988),(1717,9445872508950931685428),(1718,1148557007630377119),(1719,5608481308422950846488),(1720,77380661434362020106969276),(1721,1148536116574019785),(1722,59487983381331663684235822655876169829),(1723,51510039263260711473697133034555457540),(1724,8301940153461960220805),(1725,8560316181430479790216),(1726,122060220711091),(1728,7932964725840985636894),(1729,767558489956262898957153460249),(1730,125906699345972),(1731,14020097521898996146236),(1732,14020660528478205911100),(1734,14020088509750529458235),(1736,9408965508355497582782),(1737,1040453574142976132),(1738,118209782145156),(1739,14093884496544902029359),(1740,9408979022453853921468),(1741,1040453574143393993),(1742,9076766458802244731033),(1743,8892375591354986168456),(1744,1148557009375387855),(1745,14020088509750529499195),(1746,76472859994741161731760183),(1747,2454463750953809626560362772365348),(1748,8560302679977648242821),(1749,1139534413736124468),(1750,77077913376038258994585776),(1751,107598678076773038438522948),(1752,13208413752811003355174),(1753,9445746393866908999839),(1754,107598678058756989990314020),(1755,14093884495993535733819),(1756,1071983720276877513),(1757,9408924972110828986569),(1758,14093884494345342033979),(1760,126035128867289459990233148),(1761,108312969494662),(1762,783716505653289012),(1763,2576175541247943486330891066114104),(1764,118207567093831),(1765,13423018105),(1766,14093884494345342009403),(1767,9408979023553701355727),(1768,110510717608068),(1770,9113736533433572950068),(1771,314470018906806646048475709472),(1772,139103053660317),(1773,9150553435095270621214),(1774,73751042726502087084449844),(1775,2576098772038406225591369034096662),(1776,9408924967162288283820),(1777,11843381719552337100862),(1778,1153058409174073396),(1779,37783433336941040001228877),(1780,7261652348470038079608838326902822),(1781,122060219670551),(1782,8560329699926614810760),(1783,132505782591689),(1784,2576175539735826751410799204818976),(1785,633902378211985201893505482950),(1786,1153045212618481821),(1787,14093884496544365289527),(1788,122609975935006),(1789,945856316234855744563084771390),(1791,139098758209588),(1792,111225787599528250737033264),(1793,132504104681649),(1794,137999716352052),(1795,1139546510780276788),(1796,981902929958609095),(1797,136904768675892),(1798,87971199082632),(1799,14362288225),(1800,8892375589155761168519),(1801,9445746393866707402911),(1802,8560329696077853892743),(1803,8560221605838304977032),(1804,8560316181430479683716),(1805,594281344819589377503037358216),(1806,1044949476249747589),(1807,8560316185279173566662),(1808,1121531563320287284),(1809,999917328266616967),(1810,1040453574142902404),(1811,140204444647665),(1812,1144046262788169902),(1813,59489443474633438990124932787111059488),(1814,107599010100150317097787465),(1815,93696104744499372198453273),(1816,96718234826097957221376017),(1817,93695551342177711003418671),(1818,7261870192367526728186649626689543),(1819,34896808379662800788705550535177163068387407052804),(1821,136903627710516),(1822,140202431144134),(1823,8302025743298309906577),(1824,14020088513050138124341),(1825,1076486768202145926),(1826,4685909879623765975069),(1827,136905372541121),(1828,16712081534),(1830,2576175539736601708340871393149008),(1831,116009483796532),(1832,140204444647649),(1833,846766900167876660),(1834,16712081504),(1835,1121518367436062918),(1836,9445872513900143747292),(1837,38388007003780587916345400),(1838,136904768757953),(1839,314474553374970576210902892599),(1840,9076811512392851906713),(1841,9445818459157327061168),(1842,9076694401206528942132),(1843,107603142224867673034735684),(1844,999917328870596761),(1845,9408979023553499766974),(1846,968384431541919796),(1847,139104933036225),(1848,1139547611433173233),(1849,139104933036273),(1850,968382783818088601),(1851,140204444623080),(1852,111225344855152483302383633),(1853,110511187443849),(1854,136905708314825),(1856,9187514494832574906515),(1857,136902150586440),(1858,87421443252359),(1859,14093884491596093440062),(1860,115457101755155197662339103),(1861,84122572750871),(1863,314473947989642491072568983582),(1864,87971199090823),(1866,13422567449),(1867,1031434828539699252),(1868,9003096605238333579428),(1869,52896666541324006669254792),(1870,14093884498192559169598),(1871,9408965514403348226225),(1872,9408924968810615922841),(1873,77380661434359820211380431),(1874,314473646385435442613838397520),(1876,9445881505702342967468),(1877,983142),(1878,77380144848956865694474416),(1879,140754200477925),(1880,8560320698774203703348),(1881,107598678099293235598630948),(1882,87971467567237),(1883,2535593380602265058317868655181855),(1884,96718751551107551914565649),(1886,9445881516150320775343),(1887,36574359961389319372439608),(1888,14362091545),(1889,9408884439714182586569),(1890,9445881521099398504670),(1891,8781695141208057897161),(1893,8449545644995674964101),(1894,720661712555008053),(1895,824246703007891601),(1896,7727890247903465320234632484626505),(1897,1139540463197888669),(1898,110511187476628),(1899,76473450466227645402628272),(1900,557135888794662531743066685492),(1901,487303957835889037671412652044490075652140),(1902,1108003719927685270),(1903,93696104730988573517619222),(1904,9003051565391755378821),(1905,628947897750361596845895565510),(1906,139104932782273),(1907,720660063086346385),(1908,716156463458975889),(1909,63473212974270073368504562117532696606),(1910,2393485284176568275008928950255638),(1911,42539859952020108563101081043840327742),(1912,35061247124807245331931161),(1913,59488125434957518210115935308151054406),(1914,136905708281980),(1915,140204444549345),(1916,1153027619291398207),(1917,933445177628180510611306487837),(1918,1842040971433844782),(1919,1108009218089869447),(1920,999917328669024391),(1921,96717644530285399425548319),(1922,19608019637851744244579809760379093014),(1923,136904567349449),(1924,9408879931166014693577),(1925,9335137996365948010660),(1926,1035941177416278183),(1927,37783101291044110783127597),(1928,136905372770529),(1929,633902378359608698477062373582),(1930,252559415309527806868046798854),(1931,93091900089111838659616788),(1932,1032479775680659593313728765972),(1935,138003609215111),(1936,314474553374970580061811155000),(1937,945899833727092297571810943031),(1939,6715326495144419696774),(1940,19607431447974447308873147609761701913),(1941,1013428127148531847),(1942,11363739317949035880468),(1945,5111761501465224958596606862622853),(1946,96718751334932021088870425),(1947,11806208974138932191257),(1948,189666963800068),(1949,9445881507354093740240),(1950,37783101318059662709833774),(1951,9335065932723656401095),(1952,1013428127551135879),(1953,8892362091551219982469),(1954,1099005318040985733),(1956,96718751587136349269319728),(1957,1153061706366836926),(1959,123705729687687),(1961,8892344071655152689311),(1962,9408974489714014150812),(1963,11437553318590417379350),(1964,10201538633),(1965,17181909233),(1966,16712081633),(1969,5903665252851260727429),(1970,77380661380308926490812592),(1972,1062977070777794597),(1973,8486529200182671515712),(1974,96717644530288698296041501),(1976,140204712927451),(1978,96717644530288698296041503),(1979,1108007568822427798),(1981,8892375602350102446216),(1982,2352920464969228040671787516952596),(1983,968384431541919879),(1984,905324141154082951),(1985,1108005919286091926),(1986,9335137994716412084412),(1987,1148557009375502556),(1988,1148557009912512756),(1989,17114833145),(1990,1139547611097391305),(1991,1148524020133838998),(1992,140754200338633),(1993,108312164221061),(1994,9445872506202152755387),(1995,968374535937269895),(1996,1144037465621373086),(1997,309504657153562302308401053728),(1998,131406069620886),(2000,110511657263254),(2001,96718677692073663508422681),(2002,8744801651410163278022),(2004,1144046262788145329),(2005,93698798207824914244902934),(2006,12953534641),(2007,1040435979809603750),(2008,125359158239381),(2009,8560329707622524969126),(2011,7261830582517546880698291272990726),(2012,127008962560183),(2013,711647912471830561),(2014,11437508280944943357974),(2016,123709689569481),(2017,1080990367828877417),(2018,77380661434359821083853020),(2020,999917328065290393),(2021,126035128795205474451865645),(2022,131957436235919),(2023,14462751817976295047214),(2024,96718677764131257143500817),(2025,1108009218089869462),(2027,9187564039927511089359),(2028,118209782366343),(2029,20771641897890264323577387452530417693),(2030,9408852905718818726041),(2031,21103948896836493291803338118088876061),(2032,5192923331761572853469155495108801),(2033,96716463925153882997776413),(2034,72846082459332233862955144),(2037,9298240003512342618217),(2039,11474446838078146199614),(2040,73753035317191153793925269),(2042,14094316844858177626215),(2043,9445746381771072995481),(2044,1148554810553598177),(2046,1040455223410417817),(2048,1085494515601817736),(2049,140204444647656),(2050,77380661380305078736838828),(2052,9408947465916823994534),(2053,136904298799297),(2057,42540427933790804778689802671530410144),(2059,16712081601),(2060,9445881507354093740192),(2061,87971199090821),(2062,1040449724912705683),(2064,112163609419941),(2065,9335137996365679403184),(2066,9445818456959444263057),(2067,9445881518899099844731),(2068,38388006751547119590703133),(2069,13245334269153927553118),(2070,77680605177702377904586888),(2072,93091014604860055328292869),(2073,8302003220352303620249),(2074,75566940623003356736667826),(2075,17181909221),(2076,6288274921542192701679705044205574),(2077,42207978933214922353553953089818779654),(2078,13208364209366677250121),(2080,9445746393866707673247),(2082,2089338279360887753966861708214294),(2083,139104932864215),(2085,1076457079710187656),(2086,139650191532151),(2087,1080989268317249641),(2088,117661166936161),(2091,122060220457095),(2092,122060220211335),(2093,314474553374930038865783070751),(2094,1040455223410417811),(2096,1040455223679312073),(2098,38386900045993434027507756),(2099,77077913376038260135559344),(2100,123709689569425),(2101,103363288014900),(2102,2576165636215955190224169480740893),(2104,16980582641),(2105,16712114300),(2106,968374535937269896),(2107,9445818463007228428464),(2108,999917327058518166),(2109,141303955292272),(2111,1013410532143865992),(2113,1085495064552153224),(2114,1085495064552218769),(2115,3763342978061292322820),(2116,9371954918371362455710),(2117,16643792921),(2121,8855473070164419616798),(2122,1108003719121936531),(2123,96717644530288698027540505),(2124,13872496543862660833336),(2128,34156250045217882449068076),(2129,14020097521899533074492),(2131,9482775006496293314710),(2132,38388006967746290789048373),(2133,108505778346419773397311553),(2135,3456755711745456934152852248078421375251030020),(2136,93091900318794869966807076),(2137,8302034753246343700625),(2138,9335178530961617551548),(2140,1711436585125765173),(2142,14093884498193834369118),(2143,38388007003775639510040632),(2144,96718234826099057001693229),(2145,3763397025106856566790),(2147,933444573054567718107344601165),(2148,1819524072808636460),(2149,609136020496080757307890385030),(2150,124826276857169123924820030),(2151,77380661402831324217852123),(2153,7416311779893550694533),(2154,114852565098911131977130029),(2155,93091014645394101443600404),(2157,314474553079768621790184005663),(2159,14020088509751603241019),(2161,1148524020133937302),(2162,136354475868247),(2163,106115691372716),(2164,9076667379610442629270),(2168,9335137992515777699993),(2169,725163654659670032),(2170,1157564208629153856),(2171,38388006967746293205090369),(2172,77380587552798586611278025),(2173,9482765964655509372982),(2174,104465886863495),(2175,1819489987813892140),(2176,1040445876622377156),(2177,1153061705292939424),(2181,140204712665248),(2185,14020088505352482988085),(2186,1819489987679658030),(2187,886441238941222441687785971782),(2188,9445818456958035304601),(2190,287221736446443472858439221268),(2191,105015642783903),(2192,633902378359595182179548192902),(2193,1085478024404041864),(2194,8486529181490973843486),(2197,554659404806737431020709216392),(2198,93091014645394101443641389),(2200,1013398437112283152),(2202,314470925933374897526504087590),(2203,1121516718168203417),(2204,107603142445550652047007842),(2206,9445818460806795747517),(2207,100615985488004),(2208,115457101795695841719599151),(2209,100617059295382),(2211,111225861386506744799698991),(2213,106115557105821),(2214,1049429433625288852),(2215,1013410532143866004),(2217,77075994693949071583117448),(2218,8301958181607116439685),(2223,314474552895139031673011953689),(2224,74357830281905344559308966),(2225,968361341193601156),(2227,1040456871738253447),(2230,8560316184729215893636),(2231,3023169),(2232,1085491220221452497),(2233,124523528879920601868279825),(2234,636377653753832155586510692516),(2235,7748791630851748451635522859499567),(2238,14093884494345342009395),(2240,41875631369449486008200255760758186148),(2242,123709890871453),(2244,115457101795695838296924199),(2245,15975452360722967076886),(2246,7896093772740442660997),(2247,1148557008704381135),(2248,1085493418036633764),(2249,1008928926910218396),(2250,85770296369245),(2251,77078208559972786263220425),(2252,139103322218702),(2253,574473699912616955320017666181),(2254,108203546837467422882717769),(2255,77077839584549018143350918),(2256,1062977070777835653),(2257,911231467998003576728762228781),(2258,1112516666678870180),(2260,107600485893726007131431013),(2261,9076694401208206639236),(2263,8560325178182092259462),(2264,16712122597),(2265,2576175539736011340463570250334263),(2266,77380144848956864352297136),(2267,1148541615004565708),(2269,1153061705292685465),(2271,255033179546521786635035754500),(2272,111225344864159682556985361),(2273,42540468498610616544949466179386720444),(2274,115457101755155197461012511),(2277,9445881522749001294014),(2278,1076464776828543126),(2279,1153058410315161801),(2280,9445872510600199495868),(2281,8301967182756440096913),(2282,8523301091694270054553),(2283,8855464099249048592480),(2284,8560316181426318901319),(2287,77380587593332631518388400),(2288,9039904516195933970589),(2289,9445818463007429484711),(2290,9335151509363181977757),(2291,19647295310230786880356356),(2294,9445746396615687774361),(2295,1000352269977413361175225606176),(2296,14093884498194371297374),(2297,8302034753246343667857),(2298,9445746389468392448153),(2299,115457101755155196991250463),(2300,314470925933311831188131192863),(2301,8744801640414845673608),(2302,77077101530108245583274134),(2303,564567458740417980666567925896),(2304,314470925933374893678213390389),(2305,9445872500154771439775),(2306,8486529178192438960152),(2307,1035953272043544681),(2308,11437661439067005837365),(2309,1000352269977413360075713994784),(2311,1157564208629399648),(2312,108203030288100962368938063),(2313,1085491218744877209),(2315,12819341489),(2316,2576165636215955190224169480740881),(2317,21103847425351937720198863931641634836),(2318,139103322218524),(2319,1819487788119474205),(2320,93091568025199964062130196),(2323,7748474768760792842387),(2324,314471832996512338944708681748),(2325,1085491219885859022),(2326,762607636235218156049880293382),(2327,9003096602489420095689),(2329,633901772974222031897009561653),(2330,123705863905308),(2331,8191322758108935544991),(2332,93091014604860055328366597),(2333,1144019320927789214),(2334,864796144030818462),(2335,1153061706769506511),(2336,1148550411634614491),(2339,36573843384974869593858077),(2340,14499433610549794291756),(2341,36573843236356081890598931),(2342,8855473069064907989020),(2343,8855337961076086874140),(2344,8855473088856117289024),(2345,93696436884977388666396697),(2346,124826276740054089982205983),(2347,96720596288596104649867319),(2348,9408979014206107541697),(2350,1033125767164584837124),(2351,84122438541444),(2352,5172633493308612027649047381131438),(2353,108206203191135883687157858),(2354,115460348697398782632910958),(2355,609136020865038153478327918729),(2356,2619698896935045136423),(2357,8560226109437932355718),(2358,9076766462650871070879),(2359,8892344075503443386521),(2361,574474001627504458328219648134),(2363,3590300973190610308006220138799133),(2364,118209782268051),(2365,123710025162956),(2366,4219246330294658315468693994274948),(2367,8523422700979843440772),(2368,314470925933374897526839713823),(2370,10134659209),(2371,860291443818004616),(2372,64987548150027427373047942),(2375,9445881516150320717996),(2377,933445177628180476522553319469),(2378,8892371100951109099721),(2379,9408924968811085684889),(2385,1085491219885859020),(2386,9076667379610442629286),(2387,14020097521898996146268),(2389,968358042658816132),(2390,93696104726487173115076630),(2392,1121528813736173783),(2394,1035937873578999833),(2395,633901168695811224612172914893),(2397,1153045214564819104),(2399,633898146455049152787792527496),(2400,557140121105158536195325821085),(2401,1044961019443609733),(2403,3833675032247264563819316886568992),(2405,3265767563345017791948793716342832),(2406,1148541614467260563),(2407,767561212105392368128266330137),(2413,8302003220901925413017),(2414,9335178530961013309619),(2415,999917327528419481),(2418,1035927981531652233),(2419,2454458798286957949166765570514961),(2420,9445881522747591958688),(2421,93091900341310668878880788),(2422,106115557081140),(2423,886400735498763035597200941135),(2424,139101174472756),(2425,9445881510652762874046),(2426,10779299433934358609316527681843013485578617552917),(2427,84122707066913),(2429,138001394286764),(2430,7416311780993062330500),(2431,140202431144086),(2432,7933005263191407739012),(2434,720660062952112260),(2435,968384433085481113),(2437,134702926586031),(2438,77380550627777544346738844),(2440,126458199482487),(2441,104465886683271),(2443,9076811512392583839894),(2444,70125999540867744992256132),(2445,8302003219252859297939),(2447,77380144799410672321093833),(2453,15301845109),(2454,5829743153170881191989),(2455,9371657626911563587637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14942ec92b716a9 0x165c2394a458e42 0x22646ab44738b22 0x37343e288210dfe) (w 0x9d423048998ea2 0x172a53bc7511b2e 0x3b6a2e5c03708f2 0xec5304285850a)) (q (w 0xe9c7b64a81979a 0x1c047fa8704952b 0x2b941bd47018d36 0x1c1627586871652) (w 0x296e70486b114b5 0x1e0437f8e670f75 0x1f8c7b888568f77 0x15c459348578b4a))) (q (q (w 0x15c435b847a952f 0x1ade42b8af90726 0x16946d083b108f5 0x1ff40af84f313f6) (w 0xec435b89fa8763 0x4bc3fe830302be 0x20d472889f68763 0xec61d889fb032e)) (q (w 0x1ff44b481ed25d1 0x27da1d8c3b113f6 0x3bbc31486310efe 0xedc0f687fd0602) (w 0x480c3d9899d0cda 0x178c4fa8fc10f1e 0x7b41d887fd15c2 0x2e453089f68d6f)))) (q (q (q (w 0x1d54743893f10fa 0x40490989f5060a 0x17844ce8581076e 0x1adc8cc84df23ea) (w 0x11343fe89ed0602 0x2462182c1ed0762 0x1dcc4ce891f10fa 0x3694909862d04ba)) (q (w 0x20d44f6830113e2 0xc143968741195a 0xec43aa879903da 0x1e6c320430592d2) (w 0x1484653872318c2 0x1ff42e98b3d0a46 0x149235bcaef25e2 0x1ee438b87210ba6))) (q (q (w 0x9444b445d38f6a 0x10ec8804305860a 0x3b7a48cc49509d2 0x3bc1cd81391496) (w 0xc9c3d38c050812 0x29247d584089497 0x4e439588370f5e 0x14240778523018a)) (q (w 0xdd40b540c5864e 0x1c3438e87b70192 0x210c52580c50a56 0x316284812f01d2) (w 0x31435b8c05160d 0x14c038823b0c82 0xc143aa8fa508ca 0x176424a904102be))))) (q (q (q (q (w 0x79c0d684e90ae2 0x17b41d887fd191e 0x2672062c68d1232 0x27da291c13901e6) (w 0x24fc41d8523065e 0x32c204839b0f8e 0x14c03886410192 0xc141d887550ffa)) (q (w 0x1f1a064c44d0172 0x28641db8d751566 0x2692291c7551512 0x2d345368c8d1ab2) (w 0x1dcc48f891310fa 0x18a4291832f19e2 0x5ac7d680c908da 0x1c8c3c087910f4e))) (q (q (w 0xc141d887550b8e 0x1254346904102be 0x27d464781e7035a 0x24642c083e30d0e) (w 0x31428e8521084e 0x1ff427485710bb2 0x2692064c44d0172 0x2d345368779191a)) (q (w 0x1dcc48f891310fa 0xc9c3aa8cf1142e 0x18ac4748d748a3b 0x286451083b71b06) (w 0xc9c167851d1512 0x171c05c80c9160a 0x410418283b10eaa 0x1a1c4fa868d191e)))) (q (q (q (w 0x17642c083e3089a 0x24643fe84e90ae2 0x1022062c0c5084e 0x199c11d86932476) (w 0x1ec46d9842508ca 0x10d47d287fd0dbe 0x2e1a064ca5509be 0x1de44ce423b8016)) (q (w 0x4e441b851d9492 0xc9c421846b00a6 0x14241388e070cc2 0x79c11d86410192) (w 0x11746d980ef035a 0x295421a84df14e6 0x1efc3fe8303018a 0x14e182812f0762))) (q (q (w 0x27dc488863103dd 0x210c7f0904713ea 0x174c1a792f10f52 0x168c22e86df14fa) (w 0xc143fe843509be 0x21aa062c0531da6 0x210c4fb8f2d0a3a 0xa641a792f11cde)) (q (w 0x295482085710f72 0x1ff40298ed3018a 0xc12029c3050762 0x27da029c053032e) (w 0x14e22680530172 0x25a4062c25111f1 0x411c4ba40c980a6 0x322c43284ce83df)))))) (q (q (q (q (q (w 0x23fc49d82730ce6 0x2d344738d0711b2 0x40f42f3901311c6 0x128423a85ef0e72) (w 0x40dc4f8423b8d36 0x18a44fa89fb0476 0x39741c78e510e2e 0x27dc4ed83011cde)) (q (w 0x9440f689ed106a 0x14c3fe80c912d2 0x8ee02984590193 0x27b2139c05308b1) (w 0x8ec82383058a72 0x8ee02989db0192 0x276c11d85430191 0x14c4ed40c980a6))) (q (q (w 0x25cc29784228477 0x150c3fe897112de 0x18ec31a805304a2 0x18d4180823b0c7a) (w 0x397451343278476 0x8ee193823b0c52 0x27dc11d87fd206d 0xc9c4fb8f5d064e)) (q (w 0xc9e42189688477 0x3141c780531b95 0x9ca062c38f00a6 0x14c6e581ef1dca) (w 0x9ce29c89da83df 0x14c0f7896913da 0x1edc3c78abc83df 0x23e40f687fd106a)))) (q (q (q (w 0x7bc128919900a6 0x14c47c438f8192 0x3be21d8c1ef04a2 0x1a3427e8eef056e) (w 0x27d47288cbf13f6 0x19b40f685e30e2e 0x1ff48cc8e6f0532 0xc041d889f7106a)) (q (w 0x31411d80c900a6 0xe3c1ba81ef04a2 0x25a2064cdab018b 0x14c4ed80c9060a) (w 0x315c0648d6483df 0x14e02980c503de 0x3a062c20705ed 0xbec17b82dd040e))) (q (q (w 0x5120f7caef19b2 0x33640eb8c5916fa 0x267455f8f4f0e3a 0x492211dcaef13ee) (w 0x40e453088550746 0x1d3c1678005016e 0x165494040058652 0x27d44fd92010476)) (q (w 0x3aac7ae8e510856 0x20d44e489f113ee 0x25a402989ed0a6e 0x21ea05bc9ed0a72) (w 0x8ee192875b0362 0x1e3460b88bb0f6d 0xade81585c28533 0xc063da8d670f6d))))) (q (q (q (q (w 0x292453691891799 0x3a182c3b50eaa 0x1c341c48afb0f36 0x43f416c83212286) (w 0x34a4985838886eb 0xdd489f80e50fce 0x361c5378c3a86eb 0x36f41d59064871f)) (q (w 0x1a6c52c90bd218e 0x293c5f9891314da 0x347a1d1c783122a 0x1a6c5a68a6d08c2) (w 0xed660589748763 0x259a211c53312e9 0x3f6a22cc96f0c76 0xe9c5d6445d8e5e))) (q (q (w 0xb3c068884888c3 0x46544fc44cf865e 0x187c8cf862289bf 0x148e21d8a428a3b) (w 0x27ea297c1ed2035 0x27e44da899d1482 0x174e05b89dc8ae3 0x15e623a84790af1)) (q (w 0x42fa17ac2f50f89 0x86426b4641876e 0x1a4e3f58cd689af 0x14be071852f13dd) (w 0x1ade0f68d13001d 0x1d9c6f092f3219d 0x27b435b89ee8dbf 0x1840a4452f8a5e)))) (q (q (q (w 0x1094551912a8d6f 0x18c21e80090722 0x2a1424c8d9880c7 0x1f521c8caef25e2) (w 0x1c9c17d44999c0a 0x19044ca47118e22 0x1ada395c97b12fe 0x14bc08b89ef03da)) (q (w 0x1c4c21b452f93da 0x36c16e82f8886f 0x8361be820c8d6f 0x11de06d82dd08ed) (w 0x15e423d91931eed 0x2a141c882690276 0x1d9c5778b152216 0xe467368a3484d3))) (q (q (w 0x49fc155c2ab13e5 0xf0410685799ad2 0x9a44fc8a3500f2 0x38c2bc420d8b8e) (w 0x412c3ea457980f2 0x381497684030802 0x45c0078207018a 0x1e410685791daa)) (q (w 0x27e41c88a35148e 0x27b43b385c704d2 0x68c670420d8a5e 0x137c58d837f03be) (w 0x9a62ac85c7100e 0xe4606292ab1da9 0x2c040318f990a4d 0x7a4071813b001e))))))) (q (q (q (q (q (q (w 0x39b403c83c90722 0x28d4031c47725e2 0x475415544778b8e 0x15e41c8837d06e2) (w 0x28d452380791ad2 0x27b4106847713f2 0x29445cc420d8a5e 0x26444ac858d254e)) (q (w 0x26a450c89f904d2 0x27d44d78a2f03d2 0x1e41e48d6900c6 0x18e2e38e3b1cda) (w 0x278401b82f313c5 0x27ca134c9e713d6 0x27c426a866f1c9a 0x382c31480372656))) (q (q (w 0x27dc1f18cd7174e 0x14bc106806304d2 0x326c92f406393da 0x18e03189f484d3) (w 0x27dc155c7612361 0x27b410680630723 0x11de77289f680c7 0x27b4106806313f2)) (q (w 0x11dc4d784de80c7 0x14bc10689ed00c6 0x27dc3b08e2080c7 0x18e10689ed00c6) (w 0x313a23bc0db0db5 0x2c04295452f8232 0x1a4e34989f68af3 0x840378e4f2195)))) (q (q (q (w 0x1be0718009028e 0x8344f6869300c5 0x11421b852a80c7 0x2f0a106c117028e) (w 0x3bb444386f70e06 0x1c8c17d443787e6 0x2f3c4fb46938e1e 0x1bde66489f68db7)) (q (w 0x319c51b46db8db6 0xf0236dc6db00c6 0x161c4ce478f830e 0x28dc031458793de) (w 0xc1e4fc83070f23 0x2bf23d3c53100c5 0x2b644ed87a98e7e 0x28223d3c7a713ee))) (q (q (w 0x293c47286512362 0x290450589371272 0x26e44d080370b2a 0x18c3d38a0f1312) (w 0x1b6c4fa89fb15b2 0xb6437b4307860e 0xc1e0318a37060e 0x9c24d81350111)) (q (w 0x68c1278ce1030a 0x9e0ef82f70816 0x12fc0ef80c52609 0xc1c01386db100e) (w 0x9c74881ee804f 0x27da013c30703be 0x18c6648089992e 0x4d416e9304826b))))) (q (q (q (q (w 0x9c0f680c51856 0x840074027821e 0x18a062ce910296 0x9c56c8e2121ca) (w 0x4d629989f6821f 0x283a0d1ce4700c6 0x18c28681a31472 0x43e013810f1c8e)) (q (w 0x43c0f6880515bd 0x145c2e24027804e 0x68e0f68c2a821f 0x2220f7c53713ed) (w 0xb760d180631006 0x7b472e914d0ad5 0xc1c0448062860f 0x2d7a044c1a305ba))) (q (q (w 0x3a5c27d41a38e7e 0x2fe461f86ed1e96 0x4bb41e0833d0d66 0x22401392f106fa) (w 0xb7601383711c06 0x16f47a5866709f5 0x17f42558498860f 0x16f418386eb0d2e)) (q (w 0xf0419e86b31d7a 0xdf4031850d25da 0xb74044802725e2 0x9c1b88e031612) (w 0x28e45af89f685bb 0x1e8c33789f10e8a 0x46545cc88cd149e 0x26142c3894d13ea)))) (q (q (q (w 0xd3c031850d13de 0x7a497889f906fe 0xf040448b09081e 0xb7601382dd06fa) (w 0x9c16e83711f59 0x311c3978eaa85bb 0x232c5278a6d0f42 0x1e0c2c28b99119a)) (q (w 0x26144fd894d232a 0xdfc1a78063060f 0x2244f792f113f2 0x276a16ec02705ba) (w 0x1d6298814b00ea 0x18c16e81e913de 0x2243c842dd8112 0x27d480b833d93ee))) (q (q (w 0x2244f742dd85ba 0xb743f5833c8113 0xd3c03a8306867b 0x100c97889f906fe) (w 0x22419e802705ba 0x20044fb402780c6 0x14cc16e802713ea 0x4bf2013c0630112)) (q (w 0x35544fb40759976 0xb763f88d188113 0x7b42868f8111f1 0xc1e013806319b2) (w 0x32145be8fa1192d 0x5ca19ec0e314da 0x27c45be8c2702ee 0x276c6b48fa11b12)))))) (q (q (q (q (q (w 0xcf4492853700c2 0x2c6c4c281ed01c6 0x3244fc878319b2 0x9c0318307136a) (w 0x49bc2a8810e867b 0x2014680853713b6 0x14343df833d13ea 0x26d406481ed1636)) (q (w 0x3260138063060e 0x7b406482dd13f5 0x27ec39f8e508193 0x27d2087c0c913ee) (w 0x3244fb82dda02e 0x32606489f6860f 0x28ac4018de513e1 0x43c0648dab13f2))) (q (q (w 0x3244018aa7060e 0x18c286821a8193 0x43e22689f51d06 0x1b140d1847113f5) (w 0x3244f784df021e 0x3a5c4f887351636 0x18c28680f713f2 0x28e44fb40f7804e)) (q (w 0x324031850d01ee 0x18c06489ef19c6 0x3de74b91668193 0x178a087c2d911e9) (w 0x3dc66c41a3a3fe 0x23e4064802713e6 0x3240318eab0a1a 0x39443878e9e804f)))) (q (q (q (w 0x12e40514063806e 0x93416080ab0166 0x2162051c06703d2 0x9a2055c57309de) (w 0x75408983c91d02 0x43474040c9806e 0x3b944fc40f7806e 0x14c40dc89da83ab)) (q (w 0x7544f683e30437 0xe44da805313de 0x3e2c4fd41d593f2 0x7564fc81d50583) (w 0xaac4f68f9119c5 0xc1e32f8e5d13de 0x27bc183821b174d 0xaac32f89ed1cba))) (q (q (w 0x140c26b421b87c6 0x239428d8cf32422 0x2114423801d1166 0x3834039894d011e) (w 0x3c12a847d016a 0x2b7423d85810202 0x19144ce86c70736 0x103c4c28ecd0a2e)) (q (w 0x46ec2d8870f1612 0x27ec3ae8b5f00c6 0xf8c59c89ef198e 0x1b143ac8799006e) (w 0x276c215850d0c56 0x26d40ea82dd154e 0x86c4f880270072 0x276c29887711d56))))) (q (q (q (q (w 0x30242e8401d954e 0x26142c0836d0366 0xdc8dd850b09be 0x267457a87610f32) (w 0x135400e89ed0192 0x7543378aa713b6 0xb7410d89f1004e 0x1e0c2c68ea480c7)) (q (w 0x18ac26a806313f6 0x27b4064899d13b6 0xb743378aa7003a 0x3aac10d89f103aa) (w 0x18744fd40638ee2 0x18c59c89ef198e 0x744f6876115ea 0xb7401b83e3154e))) (q (q (w 0x3aac10d89f103aa 0x324188401d8ee2 0x338c26a89ed1d4a 0xb74337862b13b6) (w 0x1dc4755821b13e2 0x2e9c3c1880313de 0x18e0ea83e3003a 0x2e9c031844d0371)) (q (w 0x3a00ec3e3003a 0x9d48434063a03a 0x3260c38b78811f 0x20720dcc33b1b99) (w 0x2c8423d41d58d5e 0x95608c8c488437 0x450216ec4af11e1 0x120c747403f807e)))) (q (q (q (w 0x30a41428a58860f 0x293c5a68a6d2172 0x15842ad890111fe 0x19bc2f38e4d0d9a) (w 0x1d4426a87830e6e 0x4972142c6330d36 0xdc500433b802e 0xc6c10f8388867b)) (q (w 0x6c44ce437185b2 0x9340c38dc5130a 0x6b468a800e8807 0x100c624810b16ba) (w 0x3a201c9691806 0x2612081c97b0206 0x5048a9831506e2 0x38c103806d1ca6))) (q (q (w 0x102e3b481ad05b2 0x3c08580db0289 0x102e5ae81ad0816 0x11c60df81b11289) (w 0x25a460184030816 0x2e0468a894c8807 0x25ec1ec83208817 0x100c0de81b50ed2)) (q (w 0xbf406e800e8907 0xc7c6248b03044a 0x1da416c84830642 0xdc43f3800e8907) (w 0x48408d83d90ed2 0x100c0da899d0906 0xdc620181bd130a 0x100e0d681b70815)))))))) (q (q (q (q (q (q (q (w 0x2e844d081b512d9 0x70c0dd897a8817 0x6fc03389448907 0x250a24cc97b001e) (w 0x6c40db800f00ce 0x3a440a5810b0932 0x261224cc1ad028a 0x39c0a4805b08e2)) (q (w 0x39e0d6849919b2 0x16c4c281bf1299 0x453a02dc0e720fe 0x16e073805b19b2) (w 0x39e02d8b1b229d 0x447c18f870d04d5 0x11c616c93130086 0x6b402d8b1b0289))) (q (q (w 0x25340db899c8933 0x39c24c8b8100ce 0x6b402d8b1b0296 0x39e7dd8bda80b7) (w 0x100c4d081c30205 0x44408a810b01ce 0x6fc4c4410380b6 0x313c6e2886912a2)) (q (w 0x50403380210956 0x40c02d81ad01c6 0x11c4419800e80cf 0x100e58d814110b6) (w 0x11c639f87631aa5 0x26240df8ee912a1 0x6b408180670806 0x3a24cc05b07c6)))) (q (q (q (w 0x126406d849b9d0a 0x100c4c481bf12a2 0x16c1f181ad1342 0x21a2201c0670206) (w 0x2c6c06d84830936 0x40c20192f700ce 0x262458d8ee680cf 0x63c0d881bb01ce)) (q (w 0x6b402d810300ce 0x19e0da896900b7 0x2672073c2d91fb1 0x8404c406780ce) (w 0x3c4a6906900fe 0x16c0d68969038a 0x447c599811b0242 0x2b64255826b0712))) (q (q (w 0x1c5c0ad870d05b2 0x20c204cc0670e36 0x69423d818109e2 0x56c18b804323a6) (w 0x40e04b871b0e2e 0xc640c0c05d223d 0x25a40e2894d0206 0x264072913f0dba)) (q (w 0x19c0b6805b035a 0x41ac0d081848133 0x16c14f418580fe 0x46ac69b92368343) (w 0x320c190911f05fa 0x2640d081250b4e 0x2542033c2d900ce 0x25b204cc941038e))))) (q (q (q (q (w 0x27ba0d0c1c50392 0x16c0338969038e 0x2fdc5918cfc80cf 0x3741c48083001e) (w 0x313c88f83cf01ca 0x1d8c5ba8471063e 0x35ba041c2d9141e 0x2dd4238911f00ba)) (q (w 0x6b404181c712ea 0x102c033816d06e2 0x17602d81a10132 0xe240108e9b0635) (w 0xbec17c807f223e 0x1cfc3b1807f84d6 0xb644ba8d6f001e 0x39403f408382da))) (q (q (w 0x283c89f873f0ec6 0x48408d8083038e 0x102c0d0809900ba 0x19c02d81ad05b2) (w 0x1fe1ea837480bb 0xe2489f80e50309 0x6d44ba407f80fe 0x6d44ce40839352)) (q (w 0x2660d6805d00fe 0x10ac94084b112dd 0x61601b89710b2a 0x49c6ca8d6f1a51) (w 0x1ddc4b9818512d6 0x2644af89790172 0x6b403f80830e7e 0x19c0b6805b06e2)))) (q (q (q (w 0x34a4007407f80ba 0x257c090811b1ade 0x25d44a0873f036e 0x1fc033816d00b6) (w 0x255c56b813c8107 0xd3c18d8215115e 0x1e6c4a989f9223e 0x39462f8bd705fa)) (q (w 0x1cfc3b1800f12aa 0x494090811b006e 0x7140a6895912b6 0xdc416c807f0106) (w 0x34d203fc05d00ce 0x11c418f80e501ba 0x7144ac80838ec6 0x1fc033837105b2))) (q (q (w 0xc7c1128d6e8133 0x2e64ba876308e2 0x16c1b882d90132 0x26603f806702da) (w 0x16c1b882d90171 0x2e603f806702da 0x1fc1b882d90105 0xbf40ab800e8107)) (q (w 0xdd41ea911f0712 0x40c76c8ad881bb 0x60419083192626 0x37404b81a720d2) (w 0x2e40da80831352 0x19c02e807f0132 0x6f44c2405d835a 0x16e02d896900ba)))))) (q (q (q (q (q (w 0x1762e0908923a1 0x35c2033c7f9152d 0x1fb479d407f8f1a 0x25e74a89688107) (w 0x16c204cc79702c9 0x18ac90840b98fd2 0x39638e831281bb 0x3d8a081c74f14c1)) (q (w 0x1d9c621411b83ba 0x4f639b90b08243 0x2e220a6c7651d45 0x16d478441578ece) (w 0x60639d888282cb 0xae20c2c74f0701 0xdc78941a18796 0x69e3a08d5c834b))) (q (q (w 0x435215cc3292525 0xb6495243138e6a 0xdc63a58ebe862f 0xf6a1bac7ed2009) (w 0x1d9c57343818ece 0x100e199884887b7 0x11fa205c74f1501 0x24051442b804e)) (q (w 0x11c62a089ee8147 0x3772082c32d0209 0x1d2448b447f86c2 0x126619692e68907) (w 0x371a24dc74917b1 0xc940aa44b98e92 0x12fe386850a82ab 0x187226bc74f1055)))) (q (q (q (w 0x6c434444f18ece 0x9ee13d8a7689f7 0x3c62281c6a30d41 0x1d9428e450b86c2) (w 0x14761e086de8a37 0x377a2a8c7491df5 0x1be4779455b865a 0x8b66ca822c8ad7)) (q (w 0x129a2c3c75b1d6d 0x1d546ac427d84fa 0x155e1928556894f 0x19c22d8c75514bd) (w 0x1ec435a45b5864a 0x170637987ba8b7b 0x486a2e2c7491505 0x1d4460345fd8662))) (q (q (w 0xa0e3ac82828c3b 0x143a328c7171489 0x18ac2ce450f8ea2 0x19c637d89068b3b) (w 0x1c3c13592fb0d25 0x1d441d1426b8e46 0x118e7e084628747 0x448a344c07908d1)) (q (w 0x4fc12346a180f2 0x101c10f8c6a827f 0xf1609283c50632 0x3a157cd97055d) (w 0x860108407a4f2 0x912203c06d080d 0x1e412146b580f2 0x1b7e2798dec8db7))))) (q (q (q (q (w 0x90c7d7820321cd 0x1bde3b78d9c8dd7 0x20415e80690165 0x58c2d081a88df3) (w 0x25c400e89d082c7 0xa3418c41a9806e 0x89473a428d843e 0x4640a3886f087a)) (q (w 0x13242c545a180f2 0x162e1b08f168993 0x3cca37dc0790285 0x31fa38dc20b083e) (w 0x1d54186475b80f2 0x169c4ce4777874e 0x201483b479193da 0x1e5e2778683058e))) (q (q (w 0x1e9e7068d270291 0x5c0ff47afa4be 0xd64168813d05de 0x326a09ec84f1042) (w 0x8b46e581191672 0xca44da822724f2 0x149a116c53d0666 0x3bc2c086ff24c6)) (q (w 0xedc08185c50f8a 0x29b45a6891f10fa 0x1d2439987731226 0x49c18c453d8d36) (w 0xd7486047b1844a 0x1eee25b8e1c8f6f 0x1af425b8c9f24d5 0x1dac6dc86470bd6)))) (q (q (q (w 0xb4c17846478876 0xcd441142f1819a 0x1f1e15082468d7b 0x3b523f3c1dd1cd9) (w 0x57491347fd8232 0x38246f7875a82bb 0x201e11386f69003 0x243a411cb130dd1)) (q (w 0xe9488e482b9a12 0x20ce0388dd09063 0x5460d8815102f1 0x20de32f875d1939) (w 0x16fe21f82290b7d 0x2ba422c2a10479 0x9142368047092e 0x13b423a86670592))) (q (q (w 0x11d633391de815f 0x38c09d87290af1 0x125e23b82f70402 0x13b608a82251f1d) (w 0x29648bb83b324d1 0x240449b860f0c22 0x1e0c3a8869b11c6 0x29b48be8d828767)) (q (w 0xedc48f891310fa 0x1bcc7f78fbc8af3 0xedc07985790ee6 0x1c044854579865e) (w 0x1c063a88b4d14da 0x23fc36884550d99 0x1156337862f11ae 0x2a42317c36d1071))))))) (q (q (q (q (q (q (w 0x8546f4484780f2 0x29b467492650b02 0x6aa424c69b169a 0x1baa0d5c5270092) (w 0xac4109825305be 0x89c12282430576 0x89c5a946eb8caa 0x2c4a10ec119043a)) (q (w 0xb7e37b824505be 0x367a427c2cd0805 0x433232cc41b0cb2 0x21665368e871b92) (w 0x52c17b81ad258d 0x24c242dc0e3040e 0x21a672080ef2316 0x1dda43dc0cb0b15))) (q (q (w 0x12ec786488381de 0x85415082448977 0x91c37086029167 0x22ee405877e8dc3) (w 0x1f12466c5091601 0x216444248e9966a 0xd6c0998eec91e3 0xc72099c2cf074e)) (q (w 0x101a47ac9350736 0x348418f4901844e 0xafc12349078632 0x15ae2b587a0921f) (w 0x28a48bc2272001 0xb8487140818102 0x6c00c8aae8147 0x24661ac92208033)))) (q (q (q (w 0x3a051c10b0145 0x18403682390d6e 0x255e3b490088473 0x1944b6c9070485) (w 0x1a484149a9844a 0x19ec0fc85f4935f 0xdac33d8c5b0e6e 0x1234572467b8e6e)) (q (w 0x1a1c03f87b3177a 0x3f12246caef0f1a 0x15bc5e48d2323c2 0x39a22b7c7670b5e) (w 0x119a343c5af0a0e 0x12746f080410d0a 0x24580847b0b5e 0x3636c86d7001a))) (q (q (w 0x19433382251705 0x199c35585be8083 0x94c0c3824688cf 0x18fa24ec2210086) (w 0x101c0078c630976 0x4582203c06100da 0x46d225dc64f0446 0xd0c18046d78cce)) (q (w 0x3a1eec3dd247a 0x14244488e7b1d96 0x3c2c81190208db3 0xd1c38f8b130c02) (w 0x1d043408aeb1cb2 0x168c69d43478cb6 0x2246732842a8c03 0x2d2c31382950139))))) (q (q (q (q (w 0x110426290251e02 0xad4361409d8b46 0x199c36b86e5052b 0x14c04f89b4898b) (w 0x123c7ca40539392 0x57c2ec847b1a46 0x350c1288e611cd2 0x5348cc8fc50e26)) (q (w 0xf7204fc5a50ece 0x1e340be8fdd0db2 0x130c3a3923f0536 0x169453e8af92332) (w 0x215c79f8cc50336 0x3c2a0a6c19d1a86 0x196c10485bd196a 0x196c3428b728337))) (q (q (w 0x123e272888a8537 0x130e32d82090c09 0x16f67a18b49001d 0x10742be8687235d) (w 0x10f45808f7b1b86 0x13cc333875b00f2 0x33e2313c1e1259a 0x1a1e355906717d6)) (q (w 0x1b5e090854908f5 0x11ec27e80810a39 0x30cc2a48ffd16de 0x2b6a040c5a502fa) (w 0x1f6420687950d72 0x5f436b440d8fae 0x10460f684108a3b 0x15240be815708f5)))) (q (q (q (w 0x1f5c3c9847a82fb 0x15263b385a50fe6 0x4a8a24ec49d047d 0x193c1638dad187e) (w 0x11ea35cc6ab2482 0x7b46488c930156 0x10ec3918ac48157 0xf1c1598c690fb2)) (q (w 0x8fa159c7670b4a 0xb0c136800d045e 0x3ab45f685a51bc2 0xb1c37686b31eca) (w 0x3e92006c66709e6 0x28d44f742c38876 0x241c1018d348daf 0x1b6617082868407))) (q (q (w 0x207a3a3c39b0f59 0x1eba3cac10b01b6 0x34d23d6c2d918b2 0x1e5440f8d4b01c6) (w 0x20648f740e38ed2 0x2bbc1c580c88f5f 0x3246c283008193 0x99c123438b9882)) (q (w 0x334c007806d067e 0x1d146e2866b02d6 0x39c071824f030e 0x300c08c82550a5e) (w 0x2bbc1c5416b8ece 0xcdc4b4424f8f1a 0x99e15e823c84ab 0xbfa1c5cd5f0f5d)))))) (q (q (q (q (q (w 0x21d400782cd040e 0x320c0778123061a 0x3c7c72185248247 0x1d9c3eb87d90e42) (w 0x1e5409d87ac8a4b 0x1da43a28cf701c6 0x19ae246847a81c7 0xad424e8199048d)) (q (w 0x196c58d8dc506ee 0xdde10487450d6e 0x43fc30487c31aed 0x75c1ee47ad873a) (w 0x2be425f86bb095a 0x1f8c3c6880d1a86 0x44455443dd8b4a 0x177a35dc5ad1832))) (q (q (w 0x203457c8575096e 0x183a25bc5a50fc6 0x4ec098442f885e 0x12b425e8f9d0412) (w 0x1f8c4068af907ba 0x16940ab89f902d6 0x22340cc814a8263 0x251209dcb1b03c2)) (q (w 0x23d21eec1e503a2 0x39a483a8729035a 0x177e19987330232 0x20346a18a9b0959) (w 0xe944ce44ad8fc6 0x3bc08981030f5f 0x1ebe3d789348f87 0x1f0c0a181ad03ae)))) (q (q (q (w 0x177c4da89110196 0x1d9c2d292cd050e 0xccc3b9891f10fa 0x3f0c6e585df8e66) (w 0x25323ebc9f30e96 0xe6c0d681e5168e 0x27e44c28d43096e 0xccc3eb836106be)) (q (w 0x1d2c4fa8fc30e66 0x110c12f44b793e6 0x2d2c0eb81132066 0x26144da8b45133a) (w 0x4c409d816b0e5e 0x3f0c3b892cd02ae 0x1b5c4e484b70b4a 0x97e5e289f082d7))) (q (q (w 0x2d5a0b5c16b1b95 0x169496681310276 0x1dc425b816b1b96 0x1aea098c9c90dae) (w 0x4c447c413b83ae 0x3f146e791988263 0x78495d847a82d7 0x16943f68157091e)) (q (w 0x1ca4638844882af 0x39a47e4848f0887 0x1e4c283815a8893 0x3f246d08442891f) (w 0x16943f684491cd2 0x46647e244438ece 0x16943f6816a8893 0x6fc49a416b8ece))))) (q (q (q (q (w 0x55c1968b57130a 0xe6c4da8cb313f2 0x1494221894d02d6 0x16947ac9025097e) (w 0x18d436b81310fda 0x23e44f9874b13b6 0x80c12341319392 0xdfc8814157917e)) (q (w 0x409a0b5c7f103ce 0xd3c1be87a10782 0x1b5c0be8dca8887 0x137c3d241318262) (w 0x20a20bec9f9130a 0x18d44ef44b783be 0xac41e080fe897f 0x14963f88d3d0576))) (q (q (w 0x4c02098c13111f1 0x11ea35dcc951c1a 0x1f846d0856f0e0a 0x4254007456f8f1a) (w 0x181420d841f1c12 0x15ba36bc767040a 0x4bfc23d456f8ece 0x4702382c7bd0226)) (q (w 0x85411e47a5855a 0xe6c1e98bcd057a 0x5363f1814c857b 0x46621e9cfc10ef9) (w 0x189c2f047d79b42 0x1fb454987d709e6 0x1d1c7b645e18b4a 0x2614065835f0806)))) (q (q (q (w 0xccc08c85a10ffa 0x1eba313c827111e 0x32c0a281ad0396 0x21f44da87c31222) (w 0xccc3998773123e 0x12644ce47479392 0x7740e587af929a 0x27d44e487330292)) (q (w 0x2e544a647d9936a 0x100c4ce82ad0196 0x70c1af8a331686 0x1dcc48f8827111e) (w 0x203616783330e66 0x261240fc36113f1 0x26d43e1880d0fb2 0x27d44f780790c4e))) (q (q (w 0x1ccc3b9891f10fa 0x18c460589c90666 0x27cc3a5813113ea 0x15bc4c247c393de) (w 0x27241b0835f13f2 0x33c12b87ac8adf 0x26140e18b431eda 0x24445e08747002e)) (q (w 0x223c31389b50ade 0x2d3448f882710fa 0xccc39987731226 0x95e605874b1392) (w 0x22fc4d486850dad 0x199c3b3811925fe 0x27c44f789b51816 0x3bc97f88008c4f))))))))) (q (q (q (q (q (q (q (q (w 0x26740dd83a51dda 0x302c03c86590e0a 0x189c18182cf0ade 0x1f0c12b862d13e2) (w 0x2724199813113de 0x177a12bc9f30e96 0x26722b7c14d103e 0x6d437c89851996)) (q (w 0x3cf2313c1ad037a 0x159c38390a1085e 0x246428588c70abe 0x261442186bd14f2) (w 0x9dc15082a91af2 0x4431389351172 0x2454711863f001e 0x13d44898b4d104e))) (q (q (w 0x247c4478e31129a 0x1d2c39986310ee6 0x3f2c6bb42778666 0x22c42ac80ef1b46) (w 0x3340fb90b3057a 0x26144ce83dd01a6 0x133c71789111782 0x1dc13b89b5059e)) (q (w 0x12b471889f9129a 0x209c43e888f0b4a 0x1dcc48a8a4f123e 0x15bc4b483330e66) (w 0x1d2c12b89f50c62 0x9de09889c913e6 0xd7c4fc921d10ad 0x2724098827706c2)))) (q (q (q (w 0x15cc2a4427784ae 0x1af449a89850736 0x15643f683330e66 0xaf63eb89f906c2) (w 0x26d44ce839b1e51 0xa6c1ba83db1a1e 0xd8415e862d13e2 0x25a43eb81ad13f2)) (q (w 0x1fb42f08083033a 0x95c2d2827709e6 0x27244f983330e96 0x28e412bc1310ece) (w 0x1e464a87a684ef 0x22fa217c1e1057b 0x11d44fa44ad9702 0x178c0f5894d055a))) (q (q (w 0xa848e5919908f6 0x6c47f188b90736 0x1da4217898506be 0x2d844ce8a63136a) (w 0x27b43f18f711f82 0x1dcc48f887d111e 0x78a23ac3330e66 0x6c43d38b43004a)) (q (w 0x267427a81eb1d9e 0x1b147e8813b129a 0x1ccc3b9891f111e 0x4ee09880790666) (w 0x9b424a85ff0d2d 0x2d0c15086ef048e 0x4a5c7bd899d0362 0x27d427986670fda))))) (q (q (q (q (w 0x1e421789850276 0x4c4988847513f2 0x33c6bc89848277 0xa841568819129a) (w 0x5c44788b92416 0x1dcc48f88271782 0x12020f1c3330e66 0x19bc47691130f0a)) (q (w 0x9b61ce83610c12 0x44b44f886610e35 0x8640f183eb04da 0x3bc5be8103030a) (w 0x75c75086fb13ea 0x2f04065899d002e 0xd84167858b14c6 0x11d409d89f9136a))) (q (q (w 0x9dc0cb896900f2 0x21f44138a4f120a 0x1dcc48f89151236 0x27cc98887330262) (w 0x2724199825713da 0x2d4435891988277 0x8c44ab41859f0e 0x11ec73191911626)) (q (w 0xf4494787f30b3e 0x78e27987ed0536 0x267495f81ad0b0d 0x25a403c8ea10eb6) (w 0x27e40f189b5032e 0x28e427987ed030a 0x18c431689f513e2 0x27b4199813b0c52)))) (q (q (q (w 0x4c412b89c913e6 0x90c1458bbc8277 0x19841048247092e 0x2ef20c2c07915de) (w 0x365418d879b043e 0xb64064892907a2 0x8aa0f1caef0ece 0x17b423d85af1ab6)) (q (w 0x36843f085bb091a 0x8ae3b38bbf15de 0x38c3fe8e651af5 0x243a118c76700f2) (w 0x1bc4664257830e 0x1ef408985b914d2 0x614736406f8ece 0x5340f18392830b))) (q (q (w 0x22447ee414d8262 0x11ac2b692c084db 0x13d403b90b303ca 0x21d4038871a83cb) (w 0x9b213bcf2b159e 0x1f4a136c5a50ece 0x198475883450d7e 0x1d9c18d821f0b4a)) (q (w 0x485c123428b85b2 0x1c43308d850516 0x33541c4428b840e 0xbf470282f711de) (w 0x1e8a1c9c2d910ea 0x198413b42938526 0x2514337829284ef 0xe2417f42939346)))))) (q (q (q (q (q (w 0x81c53e8d7d0702 0x2b3c43a92c108f6 0x2e741498f2b091e 0xa4e2d28e3107ba) (w 0x81c53e8d7d05fd 0x74456788752582 0xe062d28f2b091e 0x4ec098822b0299)) (q (w 0x3c1038392829b 0xe4e3b380e70c7e 0x15cc2b68a5b08f5 0xfae2d287ed1526) (w 0x7c40c389af001d 0x39c65e83750c7e 0x78438443758b4a 0x4bfc79382fe8903))) (q (q (w 0x116c2be913d1dfe 0xa6c8c883db1a1e 0x13cc3b382090e8a 0x16943f68a9307d6) (w 0x90c11091ae8537 0x91a17fc0791b8a 0xbfc60543db856a 0x4ec09886610412)) (q (w 0x834007445b93de 0x2bbc58d833f08ee 0x1d9c09d8c0b071a 0x25343f38c0a891b) (w 0x12344fc866f1cf2 0x27c43b9891b120a 0x26d4196845b19e2 0x1d2c4e4813b0262)))) (q (q (q (w 0x27bc4f989f50c62 0x116c2d08c0a88b7 0x302a22dc9ef0262 0x29c2324185830a) (w 0xda411984131542 0x2c040fb81171c32 0xd3c23b8497001e 0x26741d28b4510b6)) (q (w 0x1e4736806f03ea 0x1dcc48a88d915de 0x116c4c2818519e2 0xcb4098876713de) (w 0x272409d81e3136a 0x27cc4fa86310e96 0x1ff2053c9ef1816 0x2d144da80e719b2))) (q (q (w 0x2d5c605806f133a 0x26140538cb313f2 0x4ec09889ef08b6 0x27cc4fa86311392) (w 0x26d424c894c814f 0x1bc13681eb133a 0x18c44e4813b1cda 0x32cc09889f313ea)) (q (w 0x1eba0c2c0a7029a 0x27d4330827703ca 0xb5c8df41e39966 0x3cdc717830906ca) (w 0xa4c1a783808467 0x437c00d8233133a 0x19bc368869f0bea 0x26d40f189f10bce))))) (q (q (q (q (w 0x223c4fc85a50726 0x293c46c891f10fa 0x1dcc4898b4d122a 0x27d4318874b1966) (w 0x3f34609857c83c7 0x38fc05980b10922 0x13d42d2876703b2 0xa2c0fe825e8163)) (q (w 0x39c31f800f0022 0x2d141cf89b5109a 0xe6c03b80b1133a 0x24d415082a9129a) (w 0x2d5c0de8c371fa2 0x245444781e3130a 0x25a412a8773123e 0x53465989f9030a))) (q (q (w 0x27d431880a70b4a 0x1d2c4e4813b0262 0x81c5bd40a793e6 0x168458d82ff028e) (w 0x29c3338c0b00f2 0x26d2058c1310276 0x1bc118899d168a 0x2c44c28b571816)) (q (w 0x27e465986671392 0x4c409d80a70456 0xb240fa8f7e8167 0x1bc1188247235e) (w 0x2c4605866700f2 0x2cc31689f10412 0x4ec05389f313de 0x2d342b5406f8262)))) (q (q (q (w 0x2454489839b149e 0x18b484c8427126a 0xdd414d89f10926 0x6745ab8559035a) (w 0x1fb41f582550106 0x1bc2d285e109e6 0x199c1158cb313f2 0x4ec0988767014e)) (q (w 0x1be4f9874b1392 0x1e424040839472 0x4c40418ca5014f 0x2c603789ed0276) (w 0x25347b88cb30931 0x29fc0f58fc1133a 0x13c0258c7d08d6 0x19841048243235e))) (q (q (w 0x1e44f986311392 0x12e4da81310276 0x1d60eb807514fd 0x1f8c3c681870601) (w 0xd3c4fc8cad0402 0x23545a2845d059a 0x1dcc48f887d074a 0x26d4196804b19e2)) (q (w 0x1bc4f6874b1392 0x26144f989f50c62 0x20c03a899d0162 0x12e098813b00f2) (w 0x12b2059c7e3049d 0x33620a6c187040e 0x6166a58147044a 0x1f720ecc315250d))))))) (q (q (q (q (q (q (w 0x240c34c87d50bae 0xab40ec831b042a 0x32ec2518921129a 0x4545c08cd9067e) (w 0x27e4337814d030a 0x38c4f885e70166 0x20c025876905b2 0x272409d813100f2)) (q (w 0x27cc4fa86310e96 0x1bc4f68ca50162 0x90c02791ae8097 0x27c43168da6809f) (w 0x13c0fb820919e2 0x13cc7bd875b0826 0x27244da832d0106 0x12c33389f30e96))) (q (q (w 0x20e09d813100f2 0x13cc3f691210eb5 0xad466c826b1472 0x53445f8247022a) (w 0x1e412b80830ed2 0x12c333806f0276 0x1bc4f68ca50262 0x1e40ef86ba8097)) (q (w 0x48403f847a80df 0x1fe3f292590e82 0x22fc10182bb027d 0x28c08c93070ffa) (w 0x91a041c76900f2 0x2f02058c2c500ee 0xd3c20d868d1ed2 0x496403f812108f6)))) (q (q (q (w 0x1bc605407f8fca 0x27bc330807f02fa 0xca43b9891f104e 0x27cc318874b136a) (w 0x1ccc098804b13ea 0x466c007407f9472 0x1e405184ed0106 0x1fc60580838cc2)) (q (w 0x1fe098804b13de 0x14940a589651309 0x14c4fc807903da 0x1dcc48f882707c6) (w 0x27cc318874b0652 0x1ccc098804b13ea 0x103c15880fe8167 0x6740cb40e383ce))) (q (q (w 0x29e407fc98503ce 0x247c41380b312d2 0x1d2c19482cf0ee6 0x4c44fa89f30c62) (w 0x14c4fc87f10e66 0x4ee02583e300fe 0x14ec4f683450565 0x4ec4da808312d2)) (q (w 0x12c330807f0fe2 0x1bc51c407f8262 0x204a037c1310096 0x2bcc45183572496) (w 0x2a7c10a88448107 0x1734041869d19ba 0x246c48285630aba 0x48b40fc81f72472))))) (q (q (q (q (w 0x2d3471a869f104e 0x21f416785e71226 0x1d2c3189099123e 0xe6c73540838652) (w 0x355c07c8699061a 0x4ee71a889d1032 0xebc0658e8b0205 0x4ec90f88631222)) (q (w 0x26740d980830992 0x1e428687671ada 0x7e491c891d11a2 0x38d434f8827245a) (w 0xb3c2f38913169a 0x18c484c891f10fa 0x4c4226804b13ea 0x27c419489f30e96))) (q (q (w 0x26140be8a3900fe 0x27bc4f989f500de 0x4c403c84b680df 0x26d405184ed001e) (w 0x2ac2041c04b00de 0x136c1c28cf509be 0x8544a68715084e 0x438c45f85810a56)) (q (w 0x224c13181ad03d2 0x28e483a811925be 0x26d43b483c70106 0x12c4fa807900de) (w 0x1fc4f889f30262 0x1be4f78c0b13de 0x247c4138cc301fd 0xca4059909912d2)))) (q (q (q (w 0x1fc44f986310e96 0xf8c037805313f2 0x12c4fa807f13e2 0x145c22540838262) (w 0x14740f684ed0346 0x3f041b987f100f2 0xacc4f640b38256 0x21745a684a101ba)) (q (w 0x159c2af891303f6 0x1af484c837111be 0xdb40598969066a 0x20c4da8373130a) (w 0x1fc402989f90cde 0x1ccc03f89f100de 0x27cc318874b07c6 0x4c4226804b13ea))) (q (q (w 0x1bc013843880df 0x304349407f8096 0x33942ac81290886 0x11ec3908f1f256e) (w 0x340c98681210c8a 0x1fc401387670b4a 0x245452781971966 0x14c65989f90ee6)) (q (w 0x26d4197807f02d6 0x27cc318874b07c6 0x9c4b4813113ea 0x302a03fc04b00de) (w 0x16a48e14083804e 0x102415d8bef1d52 0x87c04189ef0fe2 0xf1c16c8d61195e)))))) (q (q (q (q (q (w 0x12c037807f0ed2 0x1a141c3824680df 0x16bc2838de1040a 0xb1c7b28e6308f6) (w 0x1fe3b387ef0cce 0x8545578b93061d 0x1e4123824503ee 0x8ba041c2cf0652)) (q (w 0x684123823f00ca 0x55a032c2c70cce 0x1da403c80a30232 0x91c6e186a08167) (w 0x10433380790146 0x209c04140a3858e 0x18b484c891f10fa 0x4c4333807f13e2))) (q (q (w 0x1d2c025806f058e 0x26d4605832913e6 0xa7a03fca3913de 0x4c403f800d2232) (w 0x36025806f0fde 0x25a4059844b0145 0x10440a89ef0a82 0x3d94362844d001a)) (q (w 0x1fbc0988667058e 0x192006c04b00de 0x1fbc16384090f1e 0x19622686c515fe) (w 0x11ec27b85b303e5 0x2fe461f86ed1982 0x4bb47aa86b31d7a 0x9c3f78f651912)))) (q (q (q (w 0x1941be837f25e2 0x1bc0068667058e 0xa72006c1310096 0x11c30f8623088a) (w 0x102c12c8f148097 0xe94781827507e6 0x25b2032cc250376 0x84411381191202)) (q (w 0x27a037c6490bd6 0x46483c407f8fc6 0x18a041c5a51b96 0x10ec32a8689083e) (w 0x86a04fcab50452 0x195403c8e3d02ca 0xf4452b40a38876 0x1e436d824504ca))) (q (q (w 0x3a059c2270caa 0x33146d485091942 0x306830843b0a46 0x193c20a8e3d1bdd) (w 0x1c9421d86ab103a 0x32ac91540dd9b76 0x1694762871f0d0e 0xa1a07fd2410fda)) (q (w 0x202084c14b0212 0x2063f886b90146 0x201a060c6550181 0x1a5417b412185b2) (w 0x180c3038ff1092a 0x17ac32482090e8a 0x94c16d82f88253 0x8243a284bb1fe2))))) (q (q (q (q (w 0x4ae32785eb041e 0x37ca098c2db0401 0x88c122413b8eca 0x3a09fc64f056a) (w 0x12ec761825305c6 0x8243a2922f1dc2 0x193c3b285eb041e 0x463c224414d88ce)) (q (w 0x16943b287e315de 0x596094800c82af 0x5ae3f68dcf0cd5 0x4ae3b2814d0255) (w 0x3460580a31469 0x5361538af28147 0x28e4f780a31471 0x37660580dd1469))) (q (q (w 0x146c022804d12d9 0x1d942f586491f66 0x18f42ef4045844e 0x3044e489db06c2) (w 0x136051800d0102 0x31b4584894b0819 0x1fc43b285ad079a 0x89c06080828103)) (q (w 0x2cc4b44083801a 0x34041819711f2 0x1fc02689f88107 0x27d400680c11b96) (w 0x28c04189b50e9e 0x11ec87c8d30809b 0x463c8cc8f7108ea 0x26d43a787e300a6)))) (q (q (q (w 0x65c4b480a30106 0x3402688f90caa 0x2148db85da80ff 0x138c70a80ad230a) (w 0x6b44c2894d09ea 0x63c2c3823b036e 0x28c04189b50652 0x1e4006865513da)) (q (w 0x1340cb896911f2 0x351a042c07f13f2 0x40c8898589090a 0x24546e0887d149e) (w 0x4264337912d123e 0x2df438d89f11a62 0x32c00b814301de 0x27d4399858b1782))) (q (q (w 0x1e416783290e9e 0x47f2056c9f906c2 0x15fc20f839b16fa 0x253438982ad176e) (w 0x176c8f9879302b6 0x27d45ce918508f6 0x26740eb85ad13f2 0x58c1cd857e8167)) (q (w 0x3c5be847b0d96 0x1564658841b2226 0x47cc70a846b08da 0x26147e8894d09ea) (w 0x34c42f58ec30166 0x221c48a89310ee6 0x75c0568b25104e 0x1ccc042899d0b5a)))))))) (q (q (q (q (q (q (w 0x26d4194874f13ea 0x27b429b80a30106 0x23e403c800d0caa 0x27e4026819712d2) (w 0x1b1c075407f80fe 0x14940408e0d0296 0x1e403f89c91672 0x1340cb88f912d2)) (q (w 0x28c2e3800d0106 0x4ec5898be8809b 0x1d942d68c1d1a2e 0x1fb4920864f0d56) (w 0x1d6c91a92be80ff 0x25a427980790476 0x20c0cb88f9136a 0x27b44e4807f133a))) (q (q (w 0x193c3f680ff0d72 0x13600680a3009a 0x2dba03fc0830145 0x31144a68f590946) (w 0x1dcc4f8891b120a 0x32cc4fc863d02ca 0x1694060815713b6 0x28c4fa804d001a)) (q (w 0x1fc4da832d0e9e 0x3f048fd847a8103 0x463c8cc8f710f66 0x1343f1878d15de) (w 0x1e400686550146 0x20447c819712d2 0x8243a286028107 0x10dc698866d0bd6)))) (q (q (q (w 0x20c4fc8b5708ba 0x26740d88101074a 0x1e40538075130a 0x65c47c89690caa) (w 0xf8c196808113da 0x1d3c051804d001a 0x2b8a03fc07f136a 0x9c4b4800d0182)) (q (w 0x13403f89c90146 0x27240138969032e 0x27ba03fc04d00fe 0x1fc32780ff01ba) (w 0x2db42364081801a 0x25a4279807902d6 0x23e492087ed0256 0x193c0408a39032e))) (q (q (w 0x1d94026807f0d56 0x4734477400d801a 0x392026c24d07ae 0xc645888d9100fa) (w 0x3fc2026c723009a 0xb6c5fe407d98e6 0x261490e91ec80ff 0x20e08c83208103)) (q (w 0x26c2042c3591b19 0xc72051c3330652 0x4b0a026c767009a 0x132059c0710cc2) (w 0x2c5c007404d824a 0xd8461740c19b2a 0x3960ff82f081bb 0x89c16f9279050d))))) (q (q (q (q (w 0x196c10940ff8c9e 0x4ee092895e8257 0x3df20a1c205048d 0x46409d415785a2) (w 0x58e3b782348277 0x59662a916f0f49 0x1cc0b5c1130291 0x72c0b540738396)) (q (w 0x5f607b828702d7 0x61639d8afd1365 0x41a0cec5c10e15 0x1c8c96e403d807a) (w 0x1d8441a8e70820f 0x3e244fd41a193ee 0x5f404b41a38ec2 0x2364338819c82fb))) (q (q (w 0x24dc49c842708a2 0x1ce494085e7069e 0xd474482cf064a 0xaac4ce89b513e2) (w 0x14fc2e4817d0112 0xdc65b89f50ec2 0x27dc0d081a30ea2 0x276c7558559106a)) (q (w 0x25a4039899c833b 0x7240e381bb129a 0x382470b847a80e7 0x20d457e819c8343) (w 0x25320cec9f70ec2 0x375c23d82ad0aee 0x2f244fa85810b6e 0x82c8b185288347)))) (q (q (q (w 0x1a345e586050e4a 0x6ce56387610836 0x18a43b088350ef5 0x6764fb819d0393) (w 0x20c407986f111ed 0xcc4068835f059e 0xa6434882e483c7 0x6042a687df0706)) (q (w 0x1cec3b0803714ca 0x2a5431488f08303 0x26d43bd8325074e 0x1d844b480890226) (w 0xd7c4fa8eab0e76 0x27ec4c28e45133a 0x15641f18c150302 0xd6a0f9c19d13ee))) (q (q (w 0x7e61af897d0de6 0x7e44da81631d29 0x26140e181f31086 0x30540c089fb196e) (w 0xdc0ce83e30ab2 0x4bd47cd418193ee 0xc9441883a50eb2 0x67639b8361059e)) (q (w 0x3e8a0f9c0f30809 0x34c2c141f99616 0x1d541ad815503f2 0x71c39b8361074e) (w 0x2240ce89b48403 0x137c0b6853f0407 0xf64026421b9d56 0x5c857404d806e)))))) (q (q (q (w 0x2f042c5839d0552 0x209c7d183f91c66 0x1cdc1b0888f10fa 0x2672115c331059e) (w 0x1cc4ed821b02fa 0x5f60c089f709be 0x365429080711641 0x1d8457e877f214e)) (q (w 0x7ca10dc3830cd2 0x7ce19882cf0eb2 0x90c10f831524c1 0x365446f807103ee) (w 0x1c4c85389f11ae6 0x86c783877f0e1e 0xcc40f989b515fa 0x27d41b08761006e))) (w 0x27ec10181f38cd2 0x3aac1b0816d006a 0x6044fb84df00e6 0x20382fa)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6287846589451531618079919199920147),(3,3456776133339891872641972057149234950594150404),(6,2089081),(9,1459208065542299657),(12,11363739322896838205445),(14,16711688345),(16,7932924201697455186054),(17,4686036011200463429657),(19,12953264180),(26,4685909879624235917343),(27,2040039),(28,16711606425),(30,487330542497219261398660118514996592435218),(31,945824577984145328812505956399),(32,1085478024068391047),(34,9408879935014238224567),(35,113260906135695),(36,126457260597391),(37,609136625549358437523426361487),(38,77078208559967288033730719),(39,8560325187529149284488),(40,72240955565824604694970503),(41,16980385856),(44,8782535928677774482651515682463790),(45,100609676443681),(46,5192925808548345712372336549134494),(47,1139534411454455953),(49,8523364146484884848772),(50,435612939698101645445505352366852177043487),(51,1139543211977056444),(53,1044947826981871749),(55,9076838541687533265049),(57,968360238057529377),(58,8301940144115842875444),(62,604184865318312831692454404148),(63,74357940935341591244529716),(64,9445872500154033184796),(65,9076766462650870865972),(66,14020088509750529450037),(68,12281905176),(69,130302598054029),(70,77380587521269540593410208),(71,3763356488860174434308),(72,76775645023141755612676297),(73,130857387729079),(74,370272078236985594391291418254612587675654),(75,13423018081),(76,990912328974688415),(77,1071983719337238711),(78,633898146676437116465285030041),(79,1040457422434017433),(80,68010157747890537482051728),(81,864791192133902389),(82,11806208971939372064785),(83,1013420427614298164),(85,77380144799407921796718745),(86,28136716739224519967075971407878748882851930218526),(87,8892253991963137810568),(88,1044945627421900945),(89,125907571703941),(91,9335079445721493610551),(92,1148554810285105371),(94,8191075032088595030158),(95,98417364869254),(96,9076766462650870710404),(98,743181909715222674),(99,127008962437172),(100,139100503253044),(107,1033125766064871882756),(109,84122639949876),(110,864776898751209525),(112,968360241816281140),(113,1153045212618539165),(114,51181200588555841720533005150787362820),(115,118209782014004),(116,85772108734517),(117,702643465285042229),(118,628946386297930151885490462885),(120,2576175535504918568270860653076505),(123,1121514518138265747),(125,11437373172956122243091),(127,1085494518219202713),(129,11437526295343385714710),(130,13872496536165877817399),(131,1139540462862303411),(132,720663361822580884),(135,1040432129505288244),(141,707149264204210309),(144,1040449723704746036),(145,3456947657089177296315865586825836985439412276),(148,9298240004069145509940),(149,8892380076810255237173),(152,1098981675722113076),(153,21103888044640506752096445022693752857),(154,16643792983),(157,968374535332282392),(158,7971749583082518228833622561243180),(159,132506654728328),(161,1044961019443912840),(166,279801652587471652243129073681),(168,386576056526353756644992003909695610003476),(169,38387564200851427920691238),(170,314474553264073912597447180310),(171,287221736446438969808567664660),(172,549700692219197856098387468438),(173,9224385467181551575197),(174,7748474770410060284051),(175,1153060607929049303),(176,1085491219616694358),(177,1139547609352446135),(178,279807698175894996663237279761),(179,9076870067984168173734),(181,968361341596409992),(185,2576175538829464527169595507990557),(186,940927521831035315783253532701),(190,532374667795920753380586692661),(191,136904297742360),(192,76472490731062278247424053),(194,9335174032856392990774),(195,11611185204),(196,66497856775238581576958099),(198,59546533312454463620956212),(201,26125390024826175387184786943403835493996145197060),(203,14362288153),(204,84122438541446),(205,633901773564567415396318699572),(206,2535556235751625540624242287280152),(207,609136020496080754006604038278),(208,70125741286450713058222216),(209,189339001171594696786334945340811841031768421651906592),(210,77380661420850671200747726),(211,9335137995816192155848),(212,136896043286552),(213,569519521387264314457717989526),(215,4237560836368527116421913098799508570543112198),(217,5132066193989583882987133982023839),(220,14093884494345342001211),(224,711654512695975969),(228,1139547609351782505),(234,8892371093252916764838),(236,7047507517102942773384),(241,19647073949294206656946201),(242,70125999572398989697589393),(247,16643711049),(249,2843683973931308794557353422034898570898038809),(252,2576175540340474259265989263138841),(256,314474552489360206595239616537),(257,4868310656876653133700694442156063),(259,11074052148),(260,15369281588),(262,74356870853012241870020660),(263,1085494519158644788),(264,8560329705974398378119),(265,1026915284114505781),(269,9408960996509063127223),(270,1040449724912951449),(277,71947000852864610377033683888094052377),(278,69823399083482980773470261),(283,74357534913294641977827478),(284,1099006412451815476),(285,3210026233041367851037),(292,1000352270494138369670474276896),(293,220455974060076),(296,1139534415212847257),(298,83571004416057),(302,4868342873543808695749678541365301),(304,93091309770781282659573780),(305,968378385771577497),(307,779214006007242888),(308,720660063086329993),(311,136353804779545),(312,9076811512392852299977),(313,13422485529),(316,123705327009937),(317,115465624213968196416708655),(318,2292169806059954760057502753415200),(320,940927521757234823741596647469),(321,8620969961438410917737639629439023),(322,314474553079777633937912307765),(323,10268852361),(324,38388006882151508784439321),(326,100617193644182),(327,8560320688878868045960),(328,8560329707621518287023),(330,9372031488361724756145),(335,14362542201),(337,2576138394884560044429112944885777),(341,16711983319),(343,7748194942241508022820307042926608),(347,38387896287281850947977286),(348,113945944534689999508381741),(350,905324141154115737),(352,16980582526),(353,71637415141873852511551689),(357,76775644847480476873769104),(362,15385156547615750807578),(364,12282388532),(365,12550823988),(366,33854018585813373099032620),(367,72846340889406145347920008),(371,2140065532221906542598),(373,11363464596172608667668),(377,2576175538829538377219378900549704),(378,2576168112700828914875934930763838),(379,103365100077108),(380,1098976176620339252),(381,1098981675118002228),(382,95118292983860),(386,124826276897675129070723119),(387,2576170585860197134638972379185182),(389,2576165636820418230639172333789222),(392,86869942214751),(393,14020088513049668362285),(395,9076667379610039926836),(396,104465886920854),(401,7932955736241568268447),(403,85772107948053),(413,1365185175439756402694),(414,136903559790678),(415,103364361756724),(416,130870721258093759498174490),(418,8560302678328783478967),(419,77380587593330983593279688),(421,85770296107069),(422,1022421581635739802),(429,314471831225602389870454767636),(439,1085494519158989007),(440,4464598511229094887480),(443,1085493414815014964),(444,139100906020916),(445,139100905914525),(447,106115556941876),(452,103915527053364),(453,29233489522755884461294197111296321743622569508868),(454,139100905775156),(455,314474553079768619039928582175),(456,15369691256),(459,1135011021691519029),(460,1416267480067691236941042362310795070001217575),(465,7646782895129870252964139848360001),(468,8560329705973458854023),(472,124826276857169123924754470),(473,566250962586455696292709509926038484123679),(474,136349643186200),(476,4685900878472496381983),(477,19345137664825822487609374),(478,72543961761470703555387444),(479,9445602263833345523871),(480,140200686117036),(482,64986884071754269598146717),(484,968380033428299912),(489,68010194902618253036880031),(493,1085495065290506376),(494,1013398437380734992),(496,9371806280889344049310),(503,136902687572032),(513,93091752515155400356765716),(515,8486470657789723353225),(517,93696215411453565665189895),(520,9445746381770938777753),(523,2576145825245948874594892160344089),(528,115457101795697490986917919),(529,1116976276981866520),(532,108203214796074095909396553),(533,8191322743262508384308),(535,1013420429359161497),(553,562189010621888952252984812037483732213782),(554,124523971615292470328074313),(555,2576145827361938038853907807453232),(556,8412616101108034379800),(558,2535600817613114759186888637276189),(559,9039940546092196282568),(560,933445177628180501811991863349),(561,8560302679977648242884),(567,1121528813467656244),(568,15033376793),(569,1837538473331490847),(571,1098981673440272436),(575,9002812832824961802301),(576,1013396238089912372),(577,314474553374984089761181564984),(579,1459226207484157956),(581,9003056068993060839629),(585,8560316192426267582662),(588,299616552525263421529078882321),(589,314474553374948058761917800477),(590,8560127016499953066036),(593,1013394038529761332),(594,13577312602189103489072),(595,945879886450947027661186392089),(597,135800693096500),(600,16711983287),(602,8855446084306689687696),(603,869281050014056581),(604,314474553374984089761181302840),(605,1108018014988288175),(607,8265042131474853978208),(609,1085497267937902644),(610,5192925804921273132636621099344073),(614,14093884489946423287870),(615,93091752515156500069720089),(616,539806844529100977525486698641),(617,77380587593335931865243849),(619,309521582115032403515944443929),(620,111225344864159680946511889),(623,138548934877277),(627,115457101795697490987040815),(632,77380661398322226696741064),(637,314473343821745464454160834589),(639,38388006954214600514904086),(640,72846340902934538966605960),(641,38388006967750691788636218),(642,1801492083522560018),(647,7261417112660377793911753280249916),(650,1139547611433074913),(651,9445867996554338762908),(659,122060220711062),(662,1148536115969646727),(663,9076766458802043297844),(670,35725578552354923345286464728943992863),(675,9445746381770133455005),(677,77380587593328783898837152),(680,113945944534690003401089053),(681,628947897159989211547749826710),(683,292173496603562474858977927190),(685,2576165629565424313787410708422678),(692,3542193746400837730332),(696,14094456525170129748062),(699,9335083938325132976273),(700,314473344338456986889673236505),(701,138553499295900),(709,11363757335096324431892),(717,38084668604606074516504606),(718,4989925893892093645027035914739777),(720,968384433085456537),(725,2576175538829538377217728290676789),(728,945879886450947027661186392086),(730,292173496529775498564542390301),(734,72846230253995293899169938),(735,1071984270166794375),(737,13208440776058035019846),(738,2576165636216287407283723330633784),(741,1121520016971981000),(745,76472970819350484180713527),(746,136904297742400),(756,224307217989731),(763,107598678058758090038738980),(764,107599010140684363212816420),(765,16711950537),(766,2576153250165031459983562138394644),(768,9445818456959310553295),(770,1062977070777794724),(777,309519165776233375327597371445),(778,38387896242220013063675951),(779,115759001155155279460483110),(780,309520675531379683284700364822),(781,51512290927688938728386912515430735925),(782,70622499146272974635121726990330511407),(784,38388006967746293205024828),(786,9445746393866438967453),(791,314474553079777633937710817309),(799,122060220588179),(800,314474553374930038865850195999),(803,76775645023141755612635282),(805,5192928282312841064356876314665161),(808,633901168695811224612172939479),(809,2576175538829538215069448933728281),(812,1085493418036633736),(825,7464808182514804135206361469042733),(827,51177813418727111886541525564109504518),(829,37783433336941040000999469),(830,1153045206041075745),(836,1044945627757707417),(839,9445872502354197463197),(847,108203030288100962167349295),(852,21104030033901339208544336862708727864),(858,1044945626281066649),(859,1098968479300739124),(861,7933005263191676231816),(862,2535600817613557656701535607037977),(864,628946084066479752377378791590),(871,314474553374970580062079615032),(872,13134644792563942072388),(876,100617327681673),(877,1044945625609961625),(878,81922609283100),(879,72846340961486832418758792),(880,636374933560057558228610089096),(881,8449478081103512387636),(883,5192925804921273141655914646208686),(885,69823878703372086650404917),(891,968374537145335961),(893,905311496300576916),(894,21103847425351937794003856275733217300),(896,562187348275293266236191923118097965006898),(904,124807187431476),(917,42206680655955148702089181132784861212),(926,38387453493340096380002329),(927,16712114228),(929,14020088509751603200051),(930,16443547700),(941,1085481872896082073),(943,968380033428299924),(955,93696436785893249061896214),(956,11437553313092724842521),(958,8302025743298779676831),(959,17181909224),(968,123710024106014),(970,74357940782199408543555636),(971,1085493419378843841),(973,1098981675117879348),(974,14020088513051010891868),(977,1711436585126035516),(979,824246703007793284),(980,136905708085300),(984,118210252169351),(987,96718234826099056733233197),(988,1153060608667254972),(989,8818588616159659606149),(990,968387732828315801),(995,127554355789873),(996,1720444884026638398),(997,1445725306757038142),(998,8523427196882553733255),(999,386275075358320667287496359953),(1000,1139543212379906212),(1005,17114800369),(1031,14093884494344469569567),(1032,216055242866692),(1033,218254266122244),(1034,8301904128510815764552),(1035,213858904293420),(1036,222652312633348),(1037,3318039),(1040,216057927548972),(1041,8892402629997261095098),(1042,905311496703254663),(1043,3547445),(1045,1828862576704976956448257170321242866443624465),(1046,3318031),(1047,3547409),(1048,287221736372633977464543240212),(1049,13490077833),(1051,17114800357),(1052,38388006967746293205286972),(1053,3547417),(1054,136352864862328),(1055,139653412757623),(1056,3547421),(1059,7416280250844042493982),(1060,8377167535838923441221850459078759),(1061,3547423),(1063,93093892589676127068594196),(1064,3252517),(1065,21103786600415720133422095515993243679),(1068,1022603457747123634779745738814),(1071,217707194990636),(1072,216060075294796),(1073,222105241501740),(1074,224854020571180),(1075,4259615217133407037070513791978543282611765292),(1076,373896279871193124455749967925),(1078,51180267763613152794333976917988253716),(1079,86321931657350),(1080,21104030021522241010247460868982374465),(1081,2140029502323630850052),(1082,86321663098932),(1084,3137847),(1085,11363865454473401262133),(1086,3547447),(1087,1787978535861379090),(1088,126035018231867610875183154),(1089,93697322508836911886819378),(1094,8191322730618124664967),(1095,3547457),(1098,3318085),(1100,4259929638372505559577604093013725535137021996),(1101,3252551),(1102,3318087),(1103,67103316016415098771914884),(1104,51177630844839428511210078645851930630),(1106,136904768413748),(1107,1153060604707446836),(1110,38388006967746293204910118),(1111,38388006967746293205008422),(1113,127552476028967),(1114,933445177517486532621052477519),(1117,76776087826070366389534912),(1118,3969690554303389798429058855267370635759140910),(1120,29017724957496355706208286),(1122,2576165636215955190224169480749087),(1124,93091568047717962198982676),(1127,2576168112700127735912759235444767),(1128,3514721),(1129,8892362091551219843205),(1132,3416421),(1133,3449189),(1134,3481957),(1135,309519165776233357734605922340),(1136,3121511),(1138,3449191),(1139,3481959),(1140,2576168112700718031724217452855328),(1141,38388007003778938716012600),(1147,2393485283571957786742675004956694),(1148,14362935417),(1149,1044962122311188663),(1150,96718751605150747711701024),(1152,8523364136589280223366),(1154,3481969),(1157,124826092412252981700476978),(1158,38388007003766291043885087),(1163,1085494516071661704),(1164,93091900318794869966807060),(1169,314474553264218049226603929629),(1171,9335115478367811158180),(1177,3137845),(1178,2454463750953809455402135918673952),(1182,14093884491595489222703),(1200,74355948353677314230747160),(1206,9076843019995104592008),(1228,76167012617679747336822837),(1236,9076843029891850092679),(1283,136901479374935),(1291,1080990369707925609),(1293,9298194966416557285481),(1302,134698496884788),(1306,13422764129),(1309,762606125262424594248332877869),(1310,113945944480637461352546351),(1311,14093884498194169839678),(1316,3383607),(1318,14093884498192760234015),(1319,3416445),(1321,7564052382712138514580),(1324,14093884498193834369086),(1326,113945944467105218839371798),(1331,1148539965200285846),(1332,1148536116573626521),(1333,38388006895667805359087654),(1334,3383679),(1336,87421443301508),(1337,1013428127551529110),(1338,38388006967746293205008432),(1341,130300450308196),(1343,1013397337601654920),(1347,139104932864201),(1349,2576175539735826751408600114397213),(1350,9187523502031695700121),(1351,869283249036984350),(1352,5645379301272462032926),(1353,9445818456959444811977),(1354,792320012116377257676275900445),(1356,140204713124072),(1358,136905708339252),(1361,7933032307332046069895),(1362,36572293687334791633207316),(1363,17181909193),(1365,1049444273005068352),(1367,11363739315200122454036),(1371,1108007568553533587),(1373,1040449725517078678),(1375,139104933036257),(1376,314474553079777608646191734809),(1377,14093884498194169970750),(1379,999917328266420359),(1380,70126220946838673094656133),(1382,3137857),(1384,869283249036443676),(1385,2535603293493525574025291447631910),(1387,136905372737737),(1393,13422764057),(1398,9445872497403911602276),(1399,16980549684),(1400,111225861422538290530746416),(1401,3320765255823988736044),(1402,140754200461527),(1403,4021822604766240948252),(1406,136905708437705),(1408,968384434159108228),(1414,77380587570808036982833302),(1415,3088693),(1417,16174760113),(1421,86321931657268),(1422,84122639171612),(1424,1044947826982305928),(1426,3416373),(1429,9076766473647195152519),(1430,100617327526020),(1432,1139511321576022068),(1435,2352920464364654436887582388551712),(1436,88520954478656),(1437,725165861937872960),(1438,76473782561664169179316385),(1439,725163659088871452),(1440,3449209),(1441,299617156655956188533887336477),(1442,299616552193046385068060434461),(1443,20106967047816328580607980009158869009),(1444,8449622213886123122823),(1445,1013428126947205273),(1446,3383655),(1447,14093884494344469831742),(1448,76473450493253093336817872),(1450,119860794851527),(1451,105563586273341),(1452,77682560577619534917410966),(1453,16624095218389588881104917),(1455,140204444647617),(1456,9445881507353287975065),(1458,38388006967746293205024816),(1459,2576165636215955190226369040875551),(1460,1144045712428294318),(1461,72846562326919316090921136),(1463,1040453574142926980),(1464,9445746390018014355616),(1466,1121500773102043188),(1467,36572293687334791498874900),(1468,1098981675453677620),(1469,118207768879236),(1470,84122774044702),(1471,968374536339898420),(1472,100615582834820),(1473,1085495066498482312),(1474,1085478024068251784),(1477,37782916733511589930901524),(1478,38388007003775639375806520),(1479,14020097521897922011165),(1480,314474553079777631738687561757),(1481,84121766518805),(1483,8523364151435908800644),(1485,905329638242435217),(1486,8302034745000006516893),(1487,21104030021515892747557267085877198886),(1489,93696436785893249061896230),(1490,792301272474878625565158596629),(1492,314456417236916848212670988320),(1493,2576175539735826751410799204630559),(1494,933445177628180501811991920693),(1495,96718751479049957943935007),(1497,1035942826683719814),(1498,1040449723704950919),(1500,130307698565256),(1501,623994323909329234524088893573),(1502,139100905914420),(1504,93091568025198314727579684),(1507,1121496923536261172),(1508,1139531116677685405),(1510,93696104730989123407880230),(1512,11437553318590417379366),(1513,604170053135926692917126078488),(1514,9076667379610174193814),(1518,14020097521899197399100),(1519,314474552489270129104798400543),(1520,7708078258839841559098541828579348),(1521,309521886338924824917369618461),(1522,2352920464969264934159934936088608),(1528,2535603292888877994092713793224736),(1530,1153027619291390109),(1531,1121499673590530100),(1535,14020088513050675093573),(1536,9076653868811292082326),(1541,10201538657),(1543,9408830389920510238877),(1544,9445872508950931791924),(1549,1121531010141839510),(1551,16710549528),(1552,716156463458951304),(1554,93696104744499372399837215),(1556,14020088513050473570349),(1558,96718234826099057001496593),(1560,792374714829082662683344609305),(1562,160950945523586523114898718742),(1563,96718677547953526690521113),(1564,2039910),(1565,14093884498192089227295),(1571,14093884496544566927454),(1573,9445746393866908729503),(1574,1121530463808921815),(1575,1107986125392363572),(1576,1144019871287582878),(1578,96718234970215894479208465),(1579,1121520016703365172),(1582,1040455223410835663),(1583,1031422181135917108),(1584,1108003719121903763),(1585,118210789040275),(1586,968374535333134468),(1591,963883583378350217),(1593,124807187562548),(1594,4686035998006323879967),(1595,38387490413869084560539692),(1596,628947897750361596845895303334),(1597,124805576818740),(1598,91819959591047),(1601,968361341596360756),(1605,1720444884026351671),(1610,905311496569036933),(1611,13422764119),(1612,14094316880042885357686),(1617,1139500876215558196),(1618,10201538647),(1620,1040435979809603759),(1622,16442687540),(1625,16912425077),(1627,131956831412335),(1628,15033098265),(1629,905311496300437556),(1633,93091900341310668878880793),(1635,633883636688441236072824627301),(1636,1121499673254854708),(1638,14093884496542821785631),(1639,9371810785588952809630),(1640,1135012671898640540),(1641,968358592548855860),(1643,140754200223796),(1644,84122639843380),(1645,9335183005420361007156),(1646,108203214782563847118823462),(1647,765085332285368784425711026229),(1649,13422567511),(1653,111225861422538290866479152),(1654,2576175540340363448195508410384416),(1655,8191178623676855869590),(1656,15301812341),(1658,13208413748962578186278),(1659,125906363514932),(1661,8892371098750475092104),(1663,136352864329753),(1664,1085491218207727668),(1667,139101174472878),(1669,77380624486820780614983845),(1670,314474552120375782775898505247),(1672,9298194926832661831741),(1673,968361891083739188),(1677,85771907293237),(1678,135802303840308),(1679,14093884496544566927422),(1682,1144014365272825887),(1685,1026930674324349033),(1686,8412616117600708796470),(1687,125357748330601),(1688,131956697145449),(1689,314474552415622775944287592494),(1692,138553766912117),(1695,314473344264642967556124303385),(1696,61964864639088882328150152),(1698,1031424930250530868),(1702,115461677007078480159907902),(1703,16711950448),(1704,74357461301979076927676551),(1705,76775866442592142153121844),(1706,16711606296),(1707,59489565169092874325779411905010057288),(1711,93696104730989123407650835),(1712,1107991623890296884),(1717,9445872508950931685428),(1719,5608481308422950846488),(1721,1148536116574019785),(1725,8560316181430479790216),(1726,122060220711091),(1728,7932964725840985636894),(1730,125906699345972),(1731,14020097521898996146236),(1732,14020660528478205911100),(1737,1040453574142976132),(1738,118209782145156),(1739,14093884496544902029359),(1741,1040453574143393993),(1748,8560302679977648242821),(1751,107598678076773038438522948),(1752,13208413752811003355174),(1754,107598678058756989990314020),(1755,14093884495993535733819),(1756,1071983720276877513),(1758,14093884494345342033979),(1761,108312969494662),(1765,13423018105),(1770,9113736533433572950068),(1772,139103053660317),(1773,9150553435095270621214),(1777,11843381719552337100862),(1779,37783433336941040001228877),(1781,122060219670551),(1782,8560329699926614810760),(1783,132505782591689),(1784,2576175539735826751410799204818976),(1786,1153045212618481821),(1787,14093884496544365289527),(1788,122609975935006),(1789,945856316234855744563084771390),(1791,139098758209588),(1792,111225787599528250737033264),(1796,981902929958609095),(1797,136904768675892),(1799,14362288225),(1800,8892375589155761168519),(1801,9445746393866707402911),(1804,8560316181430479683716),(1805,594281344819589377503037358216),(1807,8560316185279173566662),(1809,999917328266616967),(1810,1040453574142902404),(1811,140204444647665),(1812,1144046262788169902),(1813,59489443474633438990124932787111059488),(1814,107599010100150317097787465),(1816,96718234826097957221376017),(1819,34896808379662800788705550535177163068387407052804),(1826,4685909879623765975069),(1828,16712081534),(1830,2576175539736601708340871393149008),(1832,140204444647649),(1834,16712081504),(1835,1121518367436062918),(1836,9445872513900143747292),(1837,38388007003780587916345400),(1839,314474553374970576210902892599),(1842,9076694401206528942132),(1844,999917328870596761),(1846,968384431541919796),(1847,139104933036225),(1849,139104933036273),(1850,968382783818088601),(1851,140204444623080),(1854,136905708314825),(1857,136902150586440),(1859,14093884491596093440062),(1860,115457101755155197662339103),(1864,87971199090823),(1866,13422567449),(1868,9003096605238333579428),(1870,14093884498192559169598),(1877,983142),(1878,77380144848956865694474416),(1879,140754200477925),(1881,107598678099293235598630948),(1882,87971467567237),(1884,96718751551107551914565649),(1888,14362091545),(1891,8781695141208057897161),(1896,7727890247903465320234632484626505),(1899,76473450466227645402628272),(1902,1108003719927685270),(1905,628947897750361596845895565510),(1906,139104932782273),(1909,63473212974270073368504562117532696606),(1910,2393485284176568275008928950255638),(1912,35061247124807245331931161),(1914,136905708281980),(1915,140204444549345),(1918,1842040971433844782),(1921,96717644530285399425548319),(1922,19608019637851744244579809760379093014),(1923,136904567349449),(1925,9335137996365948010660),(1927,37783101291044110783127597),(1928,136905372770529),(1936,314474553374970580061811155000),(1937,945899833727092297571810943031),(1941,1013428127148531847),(1942,11363739317949035880468),(1946,96718751334932021088870425),(1948,189666963800068),(1951,9335065932723656401095),(1952,1013428127551135879),(1953,8892362091551219982469),(1954,1099005318040985733),(1956,96718751587136349269319728),(1961,8892344071655152689311),(1963,11437553318590417379350),(1964,10201538633),(1965,17181909233),(1966,16712081633),(1973,8486529200182671515712),(1974,96717644530288698296041501),(1978,96717644530288698296041503),(1981,8892375602350102446216),(1985,1108005919286091926),(1986,9335137994716412084412),(1989,17114833145),(1990,1139547611097391305),(1992,140754200338633),(1993,108312164221061),(1995,968374535937269895),(1996,1144037465621373086),(2002,8744801651410163278022),(2004,1144046262788145329),(2007,1040435979809603750),(2008,125359158239381),(2009,8560329707622524969126),(2011,7261830582517546880698291272990726),(2012,127008962560183),(2014,11437508280944943357974),(2016,123709689569481),(2017,1080990367828877417),(2020,999917328065290393),(2023,14462751817976295047214),(2025,1108009218089869462),(2027,9187564039927511089359),(2031,21103948896836493291803338118088876061),(2033,96716463925153882997776413),(2034,72846082459332233862955144),(2037,9298240003512342618217),(2043,9445746381771072995481),(2044,1148554810553598177),(2046,1040455223410417817),(2049,140204444647656),(2053,136904298799297),(2059,16712081601),(2060,9445881507354093740192),(2062,1040449724912705683),(2065,9335137996365679403184),(2068,38388006751547119590703133),(2070,77680605177702377904586888),(2072,93091014604860055328292869),(2074,75566940623003356736667826),(2075,17181909221),(2077,42207978933214922353553953089818779654),(2082,2089338279360887753966861708214294),(2083,139104932864215),(2086,139650191532151),(2087,1080989268317249641),(2088,117661166936161),(2091,122060220457095),(2092,122060220211335),(2093,314474553374930038865783070751),(2094,1040455223410417811),(2096,1040455223679312073),(2098,38386900045993434027507756),(2100,123709689569425),(2102,2576165636215955190224169480740893),(2104,16980582641),(2105,16712114300),(2106,968374535937269896),(2108,999917327058518166),(2109,141303955292272),(2111,1013410532143865992),(2114,1085495064552218769),(2116,9371954918371362455710),(2117,16643792921),(2121,8855473070164419616798),(2123,96717644530288698027540505),(2124,13872496543862660833336),(2129,14020097521899533074492),(2132,38388006967746290789048373),(2133,108505778346419773397311553),(2137,8302034753246343700625),(2138,9335178530961617551548),(2140,1711436585125765173),(2142,14093884498193834369118),(2143,38388007003775639510040632),(2145,3763397025106856566790),(2147,933444573054567718107344601165),(2148,1819524072808636460),(2150,124826276857169123924820030),(2153,7416311779893550694533),(2155,93091014645394101443600404),(2157,314474553079768621790184005663),(2164,9076667379610442629270),(2168,9335137992515777699993),(2169,725163654659670032),(2170,1157564208629153856),(2171,38388006967746293205090369),(2173,9482765964655509372982),(2174,104465886863495),(2185,14020088505352482988085),(2186,1819489987679658030),(2187,886441238941222441687785971782),(2191,105015642783903),(2194,8486529181490973843486),(2198,93091014645394101443641389),(2200,1013398437112283152),(2202,314470925933374897526504087590),(2203,1121516718168203417),(2204,107603142445550652047007842),(2209,100617059295382),(2211,111225861386506744799698991),(2213,106115557105821),(2218,8301958181607116439685),(2223,314474552895139031673011953689),(2230,8560316184729215893636),(2232,1085491220221452497),(2233,124523528879920601868279825),(2234,636377653753832155586510692516),(2235,7748791630851748451635522859499567),(2240,41875631369449486008200255760758186148),(2242,123709890871453),(2246,7896093772740442660997),(2248,1085493418036633764),(2250,85770296369245),(2251,77078208559972786263220425),(2252,139103322218702),(2254,108203546837467422882717769),(2256,1062977070777835653),(2257,911231467998003576728762228781),(2258,1112516666678870180),(2260,107600485893726007131431013),(2263,8560325178182092259462),(2264,16712122597),(2265,2576175539736011340463570250334263),(2274,115457101755155197461012511),(2279,1153058410315161801),(2283,8855464099249048592480),(2284,8560316181426318901319),(2289,9445818463007429484711),(2290,9335151509363181977757),(2291,19647295310230786880356356),(2296,14093884498194371297374),(2297,8302034753246343667857),(2299,115457101755155196991250463),(2300,314470925933311831188131192863),(2306,8486529178192438960152),(2307,1035953272043544681),(2308,11437661439067005837365),(2311,1157564208629399648),(2313,1085491218744877209),(2315,12819341489),(2316,2576165636215955190224169480740881),(2318,139103322218524),(2324,314471832996512338944708681748),(2325,1085491219885859022),(2329,633901772974222031897009561653),(2335,1153061706769506511),(2339,36573843384974869593858077),(2342,8855473069064907989020),(2343,8855337961076086874140),(2344,8855473088856117289024),(2345,93696436884977388666396697),(2346,124826276740054089982205983),(2347,96720596288596104649867319),(2355,609136020865038153478327918729),(2356,2619698896935045136423),(2358,9076766462650871070879),(2361,574474001627504458328219648134),(2363,3590300973190610308006220138799133),(2364,118209782268051),(2365,123710025162956),(2366,4219246330294658315468693994274948),(2368,314470925933374897526839713823),(2370,10134659209),(2372,64987548150027427373047942),(2378,8892371100951109099721),(2387,14020097521898996146268),(2389,968358042658816132),(2390,93696104726487173115076630),(2392,1121528813736173783),(2394,1035937873578999833),(2397,1153045214564819104),(2399,633898146455049152787792527496),(2401,1044961019443609733),(2405,3265767563345017791948793716342832),(2407,767561212105392368128266330137),(2413,8302003220901925413017),(2418,1035927981531652233),(2421,93091900341310668878880788),(2422,106115557081140),(2423,886400735498763035597200941135),(2430,7416311780993062330500),(2431,140202431144086),(2440,126458199482487),(2441,104465886683271),(2443,9076811512392583839894),(2444,70125999540867744992256132),(2445,8302003219252859297939),(2447,77380144799410672321093833),(2453,15301845109),(2454,5829743153170881191989),(2455,9371657626911563587637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122c4f8862b1c01 0x253423682ad09b6 0x1c94704806b083a 0x4bfc53385270e26) (w 0x2c9443d80308463 0x38c459b888703ee 0x21c20e894d055a 0xb3c39b836100d6)) (q (w 0x35cc23d406b864a 0x1eec23d4087981e 0x1c84283851f0fba 0x18641cd806b010e) (w 0x8ac484823101de 0x25a2035c75913ea 0x3c038806b02d6 0x14b402689b5156e))) (q (q (w 0x1d842ac89fb1bf2 0x267433484df00e6 0x1ac3df88ba80d7 0x3aac0be86690406) (w 0x6044fb85c707c6 0x27dc724818113f2 0x16041cd81f880d7 0x1c4c38a8529063a)) (q (w 0x8044da8afd024a 0x1ce63a899d0ec2 0x1cc4b4807902d5 0x137c755899d0ea2) (w 0x15840be806b18ea 0x3002035c9f70302 0x2da44114073a23e 0xf3c88f84eb0d16)))) (q (q (q (w 0x3e0c18e847b07aa 0x1c4c38a852b1dba 0x1d8401b8afd024a 0x1ac4fc40878cca) (w 0x6ec0ce406b8302 0x15dc268847a82fb 0x411c4f741819792 0x172a100c06b03f3)) (q (w 0x80e91587ff263e 0x149c1128fc11765 0x4947c190790bb6 0x26d43c8899d03a2) (w 0xdc28690a90ca6 0x8c619883610ec2 0x176491f86510349 0x6963f480b90b4a))) (q (q (w 0x27bc4b4823113f6 0x395401b8eab13ea 0x1fa480c423193f2 0x26d40f090a913f6) (w 0xe475589f513de 0x8044fc8e550462 0x2162100c06b0ab2 0x8c61d38a492412)) (q (w 0x265a119cde307e5 0x69211ac3a7075a 0x1e435d41a5806e 0x93e0fc89f8849b) (w 0x27c212bc3ad147d 0x267409291b10b3a 0x27ec8148653136a 0xcc47ae89f5034a))))) (q (q (q (q (w 0x27bc4c28969037a 0x1d8412783611d56 0x17647eb8202849f 0x6963f485a5034a) (w 0x93a101d04713f1 0x806100806b0ab2 0xe44da90a913f5 0x411c4fc8d4f1d56)) (q (w 0x156410089ef034a 0x1df2035c9f700d6 0x29b4561420189e6 0x3f4c38b815a849f) (w 0x45c42ee415b8a0e 0x405c4e4425f8a96 0x1a6c17a426580d6 0x3b944e4426b8ea2))) (q (q (w 0x272213ac06b04db 0xd641cc427780d6 0x18ac33782b719ba 0x30a48d889f11b12) (w 0x24dc49c8a4f11ca 0x1d844fc8783217a 0xdc4f9869b0ea2 0x562145c30313ea)) (q (w 0x73c1e28cef0576 0xa2c2c08311024a 0xa142d5415989be 0x27d44fc91b113e2) (w 0x17244da803713e6 0x9dc4f7876102b2 0x25a0acc26504ea 0x27244fd87eb154e)))) (q (q (q (w 0x5664f7815900d6 0x99637592791065 0x5644ba908b141d 0x9d60e783c482b3) (w 0x117a142c76b1aa1 0xdc72b85d90966 0x18bc4c2428b8e26 0x27ec75589f513e2)) (q (w 0x27d466389f08527 0xa4c0f389fb1d56 0x2a9c4fc828b0b02 0x200c7378af51d5e) (w 0x5644fb81a50ec2 0x1ae03589c90ab2 0x3aac4fa8ac11369 0x3d7403541a593f6))) (q (q (w 0x2dea035c15913ee 0x52c0acc14500da 0x2ae40280aa8517 0x9da0adc15b07a5) (w 0x1ae03589f7003a 0x1ca13bc01d1391 0x9d409282bb0562 0xdac42f42758ede)) (q (w 0x3d41c5429386b2 0x3d63aa83a71eae 0xa661b087371be1 0x4c5a14dcf8308f5) (w 0x370c7bd429d94e6 0x199c0078071048e 0x15d43fc83468567 0x181427a808a858b)))))) (q (q (q (q (q (w 0x107c105803108da 0x3b5a018c66100e2 0x1fe40af90231c12 0x82e79f84928117) (w 0x84a166c43b1591 0x221454a402b8056 0x84e1af83250462 0x3e406a878710e5)) (q (w 0x20c45f1821904fa 0x70c1d285b511ee 0xc94167873706be 0x814302427d8eb2) (w 0x19840a142059772 0x51c05f823c8287 0xb2e14382cb088a 0xb3c06780d5000d))) (q (q (w 0x21f4413858b000f 0x2e7c0d889310432 0xd7c1d3902917ba 0x1cdc3ac8325059e) (w 0x276356809c81ab 0x10d41fd871500b9 0x39d4131831f20f2 0x1ba202ec76f0232)) (q (w 0x1cc361868b057e 0x199c03c82df043e 0x98e3b787bd0226 0xb5e0dd858d10a5) (w 0x5240a280d9050d 0x2dec14384b685c7 0x1d6a172c2e3021a 0x204a178c4e1086a)))) (q (q (q (w 0x93217ac0fd01f2 0x36a4007424d83c2 0x2fd40e783be85ff 0xc066de9268839f) (w 0xc2631986391429 0x7e64fb809703f1 0x4a9c187ced11c99 0x1d4418743118cde)) (q (w 0xc3e33792a70d36 0xc244e789d913a2 0x1d4418889f0862b 0xc244f989fb0d36) (w 0x1cdc3b080372362 0x27dc0fc806b13f2 0x13c457a41f993ea 0xdc4f783118fd2))) (q (q (w 0x276c04b89f703f2 0xc865c98eec83f3 0x44c5bd80df12f5 0x594879814b0292) (w 0x1a6c19283a70426 0x30e44e482d7136a 0x135407b8287003a 0x1ac109c9fb0072)) (q (w 0x7e439d877b0c52 0xd664fa89f70ec2 0x1dfc314821313e9 0x7403583591016) (w 0x84e4f789f703f2 0x74c4a687cf13f1 0xd66089816b0292 0x2674787827d02f9))))) (q (q (q (q (w 0x27c41ac832513f2 0x26d213ec12f064a 0x27cc13e80398072 0xaac01b83091392) (w 0x3e2c00e80f7050e 0x27dc10989ef13ea 0x464424421383f2 0x2f743a889bb124a)) (q (w 0x27cc4fd830f2152 0x1cdc184831506c2 0xaac00e803713ea 0xc443b08abf13f2) (w 0x27dc01b806b0426 0x2d520fcc9db03f2 0x75c5a58c4b1c26 0x9f61af8a948427))) (q (q (w 0xbce4fd82f313e1 0x179c95387011249 0xbca184c7830c56 0x30e4226850d1e0e) (w 0x9b64f7826d13f2 0x273a179c80b154d 0x1cdc16783091e0e 0x14544fc803713a2)) (q (w 0xc2680586690ec2 0x293c1d98d811091 0x4a9c337867b124a 0x39f44e7862b0bce) (w 0x1d443c183091362 0x27e480589d913a2 0x1d8401b826d0a2a 0x3bc0c0426d8cd2)))) (q (q (q (w 0x253413e8777130a 0x24fc156888f10fa 0xc941678d1f11d2 0x6061d3869b0eb2) (w 0x6cc4a680770341 0x2f240e481a302ca 0x6043798ef1130a 0x1a6c1928969038e)) (q (w 0x27dc0fc8669074e 0x25a439e899c8303 0xa846a041a38d36 0x425c03b81a1039a) (w 0x2614442894d1792 0x18ac778823102ca 0xc944b489f10e72 0x68c0c083a70d36))) (q (q (w 0x27ec0fc89f70cd2 0x27dc0fc826d1d56 0x28520b2c9ef00d6 0x25c45128a2301e2) (w 0x3c44cc89fa81e3 0x202c8e789ef006e 0x9b41f1876102ca 0x3c603589f703f2)) (q (w 0x27dc3b081630309 0x3c417981f9089a 0x27dc0fc826d07c6 0x39f44f840f180d6) (w 0x113401b89f310e2 0x596226817e82c7 0x14544fc873702c5 0x9b407889fb0cd2))))))) (q (q (q (q (q (q (w 0x27dc3b0806b0a1a 0xfba078c9f503f2 0x7e407881638f7e 0x46844f8418193ee) (w 0x444c007866d0cde 0x37e4498852d156e 0x27cc0f9822b133a 0x1d8401b81c713f2)) (q (w 0x27bc3348a990f7e 0x6044b48669232e 0x27dc0fc80f100d6 0x19a454c89f88303) (w 0x86c026899c830b 0x71c4f989b503e6 0x465c4f78185006e 0x7dc3e3404d8cd2))) (q (q (w 0x241426385f51c02 0x24ac496846d11b6 0x184c03891130826 0x3c31585e70cde) (w 0x3c1c711863f12de 0x25dc4b187370436 0x2a6401b804d12e2 0x1ac0c081630cd2)) (q (w 0x27d44fb81f901e2 0x1fa43258af4809b 0x202a078c761006e 0x74097844d02fe) (w 0x19a43bd873b154e 0x13c34441818ec2 0x1b44759841303ee 0x39a20d0c66f00f2)))) (q (q (q (w 0x19a43bd87130436 0x58c0c041a38ec2 0xb3c19088308367 0x1dea0e4c3a5064a) (w 0x7363b0866920e6 0x7260dd87590391 0x7ce50a89a31376 0x269419283a51ee9)) (q (w 0x223c46d81a1137a 0x19bc88989311256 0x7ce1b0807903e6 0x19bc46e892d2225) (w 0x7cc5058a090342 0x269c0e489be8343 0xd840d08a1f141a 0x29a40d181b3039a))) (q (q (w 0x1c4c396818101e2 0x1e415586690ef6 0x2122078c761006e 0x3c402641818ea2) (w 0x1364fb806b03f2 0x3c611f92e5048d 0x1344fb80971ca9 0x1b1474189c88343)) (q (w 0x68422689f7009a 0xcc414c89fa8347 0x6ce7c689f9038e 0x21c0e3d32f13f1) (w 0x39547c681b3136a 0x1340d0806b0346 0x198c73b896913ee 0x68602689f70342))))) (q (q (q (q (w 0x5ac0cf8d1b028d 0x1dec38981c70226 0xdc3329071050e 0x395413b80f70ec2) (w 0x37c580419f8fb6 0x5ac4c241a381b2 0x27ec4fc80d5265a 0xdc4f9812f0a1a)) (q (w 0x9dc0cf80791f1a 0x31d404389a482d7 0xdc51289bd1446 0x68c4c941b39f1a) (w 0x2a340a389ab1c8a 0x28c44e18119010e 0x21e03c86631f1a 0x11ec8d780ed0055))) (q (q (w 0x44c89b8b2b028e 0xaac03c8037265a 0x198c3bd871305e2 0x3264734402b8ec2) (w 0x29b401581191836 0x1c4c3a88bdd124a 0x1d84331877b0e5a 0x5ac04383610366)) (q (w 0x39544fd8277033e 0x27dc02681a10fb6 0x164c15b402b80d6 0x2cb2026c783085a) (w 0xf0c1588ca90166 0x19542f583a918f2 0x1e7a035c76d044e 0x21e3c18bdd15ee)))) (q (q (q (w 0x217c86486a70545 0x15402b88131032 0x2fd48a581ce80ab 0x2ce143814080af) (w 0x1e0c8d985cf0465 0x25b2076c73706c2 0x193c113831f0db2 0x42c14341418eda)) (q (w 0x67e330820482d7 0x2b0a0d0c6611775 0x40a20d1c3f1159a 0x338c4f741b3837e) (w 0x72601589ed038f 0x27ea0e6c02b13d9 0x744bc41cf8b0a 0x1fdc4e441f393b2))) (q (q (w 0x7244fb86690efe 0xe9c3e58a9483f3 0xd7c19289fb0d36 0x7445d41f983f2) (w 0x3aac33481f912ee 0x7344fb81cf0a6a 0x73e4fa89b50392 0x7240e7818513ed)) (q (w 0x73e50389f6830b 0x2e420c2c1cd030a 0x14d40d481f30b0a 0x7ce13b89688353) (w 0x27dc4fa81630351 0xf8c3cc82f282c7 0x7dc02784688353 0x27c430988df0826)))))) (q (q (q (q (q (w 0x25a4192883700f2 0xdb401b89f3136a 0x27d44fb86690aca 0x58c0d481630a6a) (w 0x27dc0e681850392 0x58c0e781cc82c7 0x7320b1c9ef130a 0x744b4418584e6)) (q (w 0x764e4818513ee 0x1fd44da9037016d 0x6a601589f713f2 0x13f20e7d0a91369) (w 0x2d8428b92bb20d2 0x75c3f480b90b5a 0x8ec4ce896913f6 0x1e6461c81cf136a))) (q (q (w 0x740b189f70352 0x5fc015818513da 0x2240c2816313ee 0x27da00ec9f5030a) (w 0x261400e81630bf6 0x27bc29a81f2803b 0x2e601589f713da 0xe9c3bb88790999)) (q (w 0x58e34d82cf064a 0x4260e5810905c5 0x5fe0158cb913d9 0xdc4f981630581) (w 0xac4f6803913f2 0x72c171416393ee 0x58c0778101133a 0x27b44b48039003a)))) (q (q (q (w 0x27bc0bf89f70056 0xf720b1c9f50172 0x160444285dd1d72 0x494c20b91f91492) (w 0x1dd44fd8763136a 0x1cec13986691532 0x7401b89f30aea 0x58c4fc80530fea)) (q (w 0xac4fb89ed13ea 0x197c05b89da8353 0xe43fa877f154e 0x58c4fc81a912d2) (w 0x38a01cc9f70056 0xe8493440e39006 0x43dc31088af0756 0x32545be41639e1e))) (q (q (w 0x5f44ce81cb05c6 0x27cc6aa8969136a 0x740b689f7006e 0x2e40bf89ef0072) (w 0xaec2a340b98392 0x26740d283c10796 0x7407180571bea 0x2e44fb88030072)) (q (w 0x15e4fb81f31392 0x162c5c5845310d5 0x2d409640e3864a 0x32c06b81091d22) (w 0x237c10c81fb01c6 0x27c4387866f208a 0x1d743f488371ca2 0xc9485480ef13f6))))) (q (q (q (q (w 0x26d40f082e3059e 0x27cc6aa896913b6 0x5b44fb80370056 0x15c1b080b9003a) (w 0x760c281cd0072 0x26d4258816313e1 0xdc4f983612152 0x35c77b89fa81af)) (q (w 0x740b283310cd2 0xe402b80b913ee 0x1c7c785401d93ea 0x3d6c00e40399cb2) (w 0x1ffc65c405793ee 0x73400e89f700ae 0x2e64fb81f300af 0x19943bf86c520f5))) (q (q (w 0xe9c076801d13ee 0x27bc2c280b9064a 0x1d4c00e89f71eba 0x27ec60f802b13da) (w 0x8da015c05713ee 0x15e3b181d70222 0x27dc00e87db0055 0xae20590c2803b)) (q (w 0x743998ba505dd 0x35e51a801c8173 0x26144ce805f1299 0x365c25288c080bf) (w 0x3bac28183bb23e2 0x1af448c86750abe 0xcd439980d10936 0x38e3c1801d0e92)))) (q (q (q (w 0x1842076c05313f1 0xbba084c60f24d2 0x4b600e87330e86 0x1c0c383803f0211) (w 0x7201fc69b0e96 0x28d450541639eb2 0x344e24165803a 0x8443938bb482fb)) (q (w 0xb1c5c1823f0042 0xd1a010c2270c9e 0x28c20bfc7f9034e 0x2bdc0424185801a) (w 0x21600e87332172 0x284a0d2c00d13b1 0x479c05c41a7801a 0x18741d387770816))) (q (q (w 0x34c00e8335059e 0x98409640b9819a 0x1ccc464412d86d6 0x3d220d4c01d0666) (w 0x7419987331476 0x102c19d41c986ba 0x3d5c0ba858b1782 0x741998733074e)) (q (w 0xae43b9417586c2 0x73600e87330652 0x1dbc08f82e121d1 0xb441ab82ee839f) (w 0x27ba0fcc01d0e66 0xac5e8420581da 0x37b2015c01d074e 0x86e83082119f82)))))))) (q (q (q (q (q (q (q (w 0x3450e422b8caa 0x139c2a08306846f 0xeac69f86d3094a 0x1ccc8a386a3127a) (w 0x249a130c2a5003a 0x812136c6490bd6 0x149a139c01d0a82 0x26d44ce843b024a)) (q (w 0x27bc0cb89db0f22 0x9de00e81630a82 0x195403b84f51bd9 0x65c4ed894d0533) (w 0x1ccc13b8d3f055a 0x742a089ef02c6 0x209c43e81a90056 0x1ccc3a48773123e))) (q (q (w 0xbfa13bc01d066a 0x195421d906118c6 0xcc0cb89db136a 0x4dc12480f51032) (w 0x98413b80d3019a 0x223c43e8a6d120a 0x1dcc48f89131236 0xcd40b187330e92)) (q (w 0xce00e854113de 0xcc07ac00d13f5 0xce00e827313e6 0x864e380211365) (w 0xdea09bc7f90119 0x1fe403384d30d5e 0x2c3408e81f08493 0x1dc41985e30492)))) (q (q (q (w 0x4a542498e1f1f4a 0x372c21d84f30dbe 0x27bc4fa864f0ff2 0x65c1f1801d0a82) (w 0x9cc4f989f9003a 0x3ee44da40338066 0x16046fd41f193e2 0xe9c5e8861b042a)) (q (w 0x244c536891f10fa 0x9866e5801c8493 0x78c1a78a531309 0x2674099847b0186) (w 0x71462e8abb136a 0x14246308c6320ba 0x37b403b8833129a 0x10ec83084631f82))) (q (q (w 0x9cc4f9876b04c2 0x1ccc3a4854113de 0xcc314801d066a 0xce00e800d13f6) (w 0x72061c5410039 0x14ec01981e3832e 0x71402f4033803a 0xd7409981b5037a)) (q (w 0x15044f7827313f6 0x3419a87330e9e 0xc8a019c033003a 0x1c945cb405fa23e) (w 0x26d46d4813391f6 0x19542a089ef20c2 0x98401981c58876 0x65c4fc89f3003a))))) (q (q (q (q (w 0x9d44ce4033803a 0xf409c4261936a 0x42440d87c100aa 0xfc13d90c9055e) (w 0xfcc381870705a6 0x100c27d81f91686 0xd7c0de84cf1862 0x209c41d888f01a2)) (q (w 0x244c5368b4d123e 0x1d2c19a87330ee6 0x1bfc977403d803a 0xe9c6fb88990f92) (w 0x27d43fc8aec807f 0xfc34d89ef243a 0xd3c88a88192062 0x3cb430e8d5f0816))) (q (q (w 0xb3c1d381c90172 0x209c43e888f1236 0x29b42868b4d123e 0xcd439987731226) (w 0x15600e82050e96 0x4247db86a50865 0x208442a8863113a 0x4940e8815a8173)) (q (w 0x165c1ae88988273 0x3e144fa8cb7238a 0x26741d68f35069e 0x26d44c289f10272) (w 0x182c4f7921d13b6 0x29b45a6891f111e 0xcd439987731226 0xf402a801d0e96)))) (q (q (q (w 0xdc20adc2050a1a 0x11ec23e84190cfe 0x27d43fc815f0c02 0x1a6c00089ef243a) (w 0x42405c889511e6 0x6a486b886310ca 0x14345a6891f104e 0xcd439987731226)) (q (w 0x179c00e82050e96 0x17dc24385f48173 0x1ccc88a82e9112a 0x26720fcc5e7003a) (w 0xc9c4ed89b50272 0x3cd44f78163243a 0x56c05c80d303f2 0x245446c891f111e))) (q (q (w 0x1d2c19a87330ee6 0x143401e8055003a 0x58c01980c3040a 0x166444d88c2807b) (w 0x1e2430784a91aae 0x1f143e48d3f0dfe 0x2d34353827b0756 0x1ccc3b9891314da)) (q (w 0xf400e874b066a 0x58c06182050a1a 0x2d4201ec1e30066 0x13cc0458345052a) (w 0x27d44ed89f1136a 0xd7c0de835b13de 0x30c102860b0e66 0x18b431487bf02c6)))))) (q (q (q (q (q (w 0xcc00e803d0c62 0xad4347405581a2 0x276c4c289f10116 0x27bc4fa87f900aa) (w 0x18b431481630186 0xcc00e803d0c62 0x278416289e48067 0xcc0cb403d9306)) (q (w 0x3d400e4033803a 0xce4fc803300ab 0x2e64e4826113d9 0xc9a09cc00d1329) (w 0x209c096415b8172 0x4b648a8a4f123e 0x38e00e8cc301c5 0x278a0f1cda91b25))) (q (q (w 0x27fa010c9dd0042 0x2672035c9b700d6 0x65c0fcc9c91ea6 0x78c4ce426193b6) (w 0x27b4830843b0f22 0x276c4f789f30caa 0x2ada139c0c302c6 0x198400786030e1a)) (q (w 0x27b44ce89f11e56 0x141448585e513b6 0x21440ff80110006 0x2abc42f824b03ee) (w 0x4b448d82cf0506 0x247c413891910fa 0x29b43c18c470b02 0x1a6c367866f0cda)))) (q (q (q (w 0x1d2c39987731226 0x26120ffc01d0c62 0x38c4f781ff0172 0x29b448f8827025a) (w 0x1dcc48d89051226 0x1d2c19a87330c62 0x2e600e80f5003a 0x38e4fa826113dd)) (q (w 0x38da05cc01d0172 0x7419a82cf0c2a 0x244c536891f10fa 0x1e0c34d8c2902b6) (w 0x30c05c80cd01a6 0x245452781630066 0xcd439986310ee6 0x38c00e82730e96))) (q (q (w 0x30c0b1801d01ea 0x271c40a89b28173 0x2ffc33c8dae819b 0x7429d80b881a7) (w 0x21fc00180e48173 0x217c2f488511102 0x1084042863710ca 0x244c49f8c290ee6)) (q (w 0x16442cb8b25149e 0x135c43b8a4910fa 0xb3c1db87790512 0x743a483350e66) (w 0x3ecc13240038f06 0x26e432a843b044e 0x282c4ef89cd13fa 0x19bc31b849a810b))))) (q (q (q (q (w 0x1ac50040e3803a 0x27cc21d81f080d7 0x39403589ca81cb 0x27b404d89b480d7) (w 0x18dc367869913e6 0x1efc00e806b0cde 0xcd400189db0d8a 0x2e40618033003a)) (q (w 0xb1c5b5400382c6 0x13cc04dc9c900d7 0x27bc314869913b6 0x244c49f87731586) (w 0xedc3bc8a4910fa 0x743a483350e66 0x26f40e289b681cb 0x8404289c9102a))) (q (q (w 0x58c00189f501ca 0x2e40618033003a 0x30a41dc8c468007 0x244c8638a4f14da) (w 0x18c472d8773122a 0x743a487330d36 0x1a6404d40218f06 0x1de443e893f1586)) (q (w 0x199c00e8749076e 0x20544e4408589e6 0x276c042809b936a 0xc01089f513de) (w 0xcc00e833502c6 0x7407a80b90186 0x72001c01d0a76 0x165c04340218a76)))) (q (q (q (w 0x8cc042ca4f0b22 0x6d479a83ad110e 0x3441b083350e66 0x21e3c1801d0e92) (w 0x7440928b9d0539 0x1e444ce89b50ede 0x2e6011898513da 0x8404380d1003a)) (q (w 0x276c01980c30006 0x27bc00e80f502c6 0x21444340878186 0xcd43998f350bfa) (w 0x276a042c361003a 0x21600e80850172 0xbac5f085f110cd 0x16445368b25149e))) (q (q (w 0x2214443848902ae 0xeb42fe84fb1756 0xcd43998f3522be 0x1e0c00e874906c2) (w 0x199c4fa40d1837a 0x10744f8846d01c6 0x3c14e803109d2 0x18fc56381251066)) (q (w 0x1e444ce80e90ede 0x5b419a89b513da 0xd8439981bd06b6 0x30c04280d1003a) (w 0xc04381630042 0x27bc0b189db0066 0xe4b480550186 0x1dc0f2865924f5))))))) (q (q (q (q (q (q (w 0x10ec0f140218cce 0xc62d3865520c2 0x743a481c9007d 0x428c470850e8067) (w 0x1424138403f8cde 0x2163b580910c8e 0x3fc4ee863b13fd 0x21e001801d209e)) (q (w 0x280c5c0802f1ef5 0x87436d896d13de 0x1db4113808700f2 0x21e4f980030c52) (w 0x2e0408a8f43088d 0x27bc50180918282 0x24c7dc806f097a 0x27cc061c0030eda))) (q (q (w 0x8744ff4087810e 0x1b140018d2b142e 0x912068c01d0c6e 0x277403c800d1f52) (w 0x24c7dc806f097a 0xc00e876d044e 0xa747e0828e80df 0x4643b780791fa6)) (q (w 0x1bc5058a011f86 0x21c362863d01a2 0x1be3148003003a 0x18a44f686df13dd) (w 0x3862043c00300f2 0x283421d90611b52 0xc03c80871406 0xb247f240878c52)))) (q (q (q (w 0x102c14088a081a3 0x24dc43e8827149e 0x227c2c08a3f127e 0xa1c03680b5021a) (w 0xca416780030e66 0x2d63c1801d0e9e 0x27cc00e80871a5d 0xc04f89ec810f)) (q (w 0x39447c801c81cb 0xf8420840e9810e 0x3ff416388051fee 0x75c82e80b2825b) (w 0x2d2059c0030226 0xe9c1b0800300c2 0x6dc5ad8154816b 0x4bc4ce894d0366))) (q (q (w 0x12c05a80d10006 0xbbc5e080cb0166 0x1ccc1b083a719be 0xca416780030ed6) (w 0x165c7e7404b803a 0x272205acac3027a 0x12ec096904d0096 0xc00e800d0ed6)) (q (w 0xdbc4da89fb0097 0x342f585ef0c52 0x3944f789f5003a 0x1be03780e9010e) (w 0x322a068c17f13f1 0x85481d861f0d32 0x3a60e48bd10816 0x27bc068c0d113e9))))) (q (q (q (q (w 0x27cc04380e500de 0x27fc03c821a80df 0x18a40018d2b23ae 0x21e00e86370d8a) (w 0x1f347d485ff0481 0x276a072c2290b7e 0x18f404389ed013e 0x27cc001801d00de)) (q (w 0x193c03c86de80df 0x3fc23089b4810f 0x26d209ec01d0006 0x100a0aac00301fe) (w 0xc09784fb000e 0xe9c20582cf104e 0xccc3b9891f10fa 0x495a0abc01d0e66))) (q (q (w 0x27e40339023069e 0x11047e9847b02b7 0x5547ab824901de 0x223c327876b027a) (w 0xccc3b9891f10fa 0xc07f904d0e66 0xfc20aac01d001a 0x3494612840b011e)) (q (w 0x140fd80b3135a 0xd842c58bc10196 0x44b4006904d0e66 0x1600e8333059e) (w 0x178c1a782a12595 0x466427780672046 0x483c0af809d08f6 0x8dc0be8005030a)))) (q (q (q (w 0x223c43e882702aa 0x1ccc1998773123e 0x3fc826864f00de 0x1600e800d0006) (w 0x201409683970821 0x7400680ab058e 0x2724047c00301fe 0x1600280ed0f32)) (q (w 0x2eb41d68ffd134d 0x842055c003003a 0x41d2059c0790caa 0x27d207fcf971202) (w 0x27bc4f989ed000a 0xb8c75a8b80800b 0x5560f0812d8006 0x1bdc73a82cb0631))) (q (q (w 0x4647fe927904f2 0xc00e800d044e 0x2ce83080b282c7 0x1b141f181631369) (w 0x5b64f689f3000a 0x743a481571309 0x24f4015417d80de 0x32c2c081a90057)) (q (w 0xc08d814516de 0x3d5c077801d0666 0x3ff44ce8499129a 0x5b40e4817d03c2) (w 0x223c43e882714da 0x27cc3b9891f1226 0x1403787330666 0x743a489ed0006)))))) (q (q (q (q (q (w 0x58c0f680fe8237 0x58e4da80ff8006 0xd04433416d8d8a 0x5c433a83b70abe) (w 0x4bac24d89a30f42 0x247c41380e306da 0x1e0c614891314da 0x1ccc3b98915149e)) (q (w 0x5c6167801d0e92 0xa4c081801105e9 0x16046c383b716de 0x5c4395898b12f6) (w 0x3fc001800d1ffa 0x293c48f887d0d8a 0x244c3c18305122a 0x743a487330ee6))) (q (q (w 0x78417289c88023 0x3b4001816d0022 0x144f6811b00de 0xca411689b28023) (w 0x1b1405980ff0022 0x744f68003000a 0x7400689fb13e6 0x4f4055400593de)) (q (w 0x1d2439983330ee6 0xdbc0254011803a 0x19242f789d31362 0x12e2f58003013e) (w 0x29b418280b50c81 0x1dcc48f8913104e 0x1d240e687830e66 0x269c19483b7003a)))) (q (q (q (w 0x12c0478ffd137e 0x27c06887990022 0x1bc001801d0186 0x27ec4f680050bde) (w 0x4600e800d13e6 0x29b40b183a701d1 0x244c447887d104e 0x1ccc1998773123e)) (q (w 0x192400e8749001a 0x102a025c5eb0ed6 0x33c4ce8677076e 0xb3c1b692eb0936) (w 0x1dcc48f882710fa 0x743a487330652 0x2ae1728002811f 0x7b47fe808f130a))) (q (q (w 0x3fc4da80031392 0x1bc02580ed0d8a 0x27b400886c5000a 0x7400689fb13e6) (w 0x3dec697400593de 0xb246e1894d2432 0x267448b82430542 0x44408a810b00da)) (q (w 0x193c11381411702 0x1ccc19989f5136a 0x4600e800313de 0x89c0a0816b1705) (w 0x27d44da89c90c9e 0x1bea008c0030022 0x325c06585f110d2 0x1dcc7968bc103ae))))) (q (q (q (q (w 0x11841b08cdf133a 0xc3998783121a 0xe9c00e83290e9a 0x8ec0eb899c8097) (w 0x13cc67d8081257e 0x7bc3fc89db00f2 0x27bc3b8804b13f2 0x193c00e80050006)) (q (w 0x27249098c968097 0x444fa89f10096 0x74002800313de 0x12e97e88468023) (w 0x9144ce92771309 0x1ccc113907f085e 0xc03c801d0666 0x144449e406f8caa))) (q (q (w 0x26d41d38f5700b2 0x29b40f789db00de 0x1dcc48f891310fa 0x1d3439987710666) (w 0x16600e800513de 0x7464b80790dd5 0x12dc025406f8006 0x26744c28c9700f2)) (q (w 0x26d4194890d01c6 0x81459c89c900de 0x1b144f88d3100b2 0x7400280030022) (w 0x912008c01d01ea 0x31e425e8c6f0522 0x1db411380931f72 0x11602285eb0c92)))) (q (q (q (w 0x24c25e80910005 0x1147d486b480b3 0x89c04984bd00b2 0x17bc00189b503e2) (w 0x11600e800d0c92 0x75c4c2823b1339 0x1bea02cc00303c2 0x337c5be858b0196)) (q (w 0x4afc3fc89f9121a 0x192403c8f4319f6 0x16400689fb074e 0x143400e8011008a) (w 0x325c002800313de 0x2b2037c01d000a 0x19244fc890d19be 0x16400689fb074e))) (q (q (w 0x143400e8011008a 0x144f7844d00de 0x36dc01540818006 0x29245368f570a22) (w 0x392015c01d0666 0x8a42df843f00a2 0x26140fb886f04da 0xac4358403155e)) (q (w 0x1ccc37d80cb2452 0x16416789fb0c92 0x27d42868011008a 0xc4f7807900de) (w 0x1400e800d0102 0x90c114886e8057 0x2ddc20181f7130a 0xe9c16780030196))))))))) (q (q (q (q (q (q (q (q (w 0x3bc7ab8877164a 0x14600e800d13f6 0x3d24007834f0311 0x487434c86c90b7e) (w 0x165411d87c9130a 0x1dcc0288f4516fa 0x21f44428913127e 0xac0778f571492)) (q (w 0x1ccc03c80810e82 0xe9c19986490e9a 0x11402c800d13f6 0x1bc4fa850d0022) (w 0x74002800313de 0xae002801d192e 0x1e490981a10095 0x24344ce8c970097))) (q (q (w 0x14c1028b391392 0x344fd80450056 0xc4f7850d0022 0x464f9801d000a) (w 0x743a7833300ca 0xbb419d82ee8057 0xc097801d0e66 0xec5248006808b)) (q (w 0x155c5d4835b110a 0x70c1af8e4504fa 0xccc001812f0e66 0xe9c00e874f059e) (w 0xee299801c800f 0x42028c1df0155 0x14e00e860b1c1e 0x39141a7818b1309)))) (q (q (q (w 0x15544ce89c9006a 0x2aec6cd81132112 0x171c1788def0a0e 0x2c8470f8d7b001a) (w 0x27c03c8e190052 0x1954001843b0d12 0x182c0088053146a 0x1dca014c055003a)) (q (w 0xa44e48d310492 0x27c32a843b00aa 0x1ccc0018053146a 0x1d3c194860b0022) (w 0x5a41a64029803a 0x386c1298ec708f2 0xb1c15d84011c52 0x90c123822307fa))) (q (q (w 0x52c01784b703d2 0x35ec70f86891c32 0x407421d83c91642 0x28d404f80790caa) (w 0x171c001802900a6 0x74006860b0022 0xc0ef812c8053 0x44c3de829a805f)) (q (w 0x28d410e89b480cb 0x182c008802900a6 0x15a2014c003003a 0x12242c9858f248e) (w 0x12e45c690bf126a 0xe9c1b0801d0e66 0x1be64b801c80a7 0x29b45d1860d1bed))))) (q (q (q (q (w 0x32c2c5886b1492 0x27c420f8b7d0df6 0x18a431689f51ef6 0x243402980592152) (w 0x27bc4da89c9059e 0x4c443c1803b0022 0xc03780790052 0x14e00e80a300aa)) (q (w 0x2062e285192199 0x100c4c290f113ea 0x3d5c07786fb0196 0x247c489887d104e) (w 0xe9c16787330ee6 0xec4f780590006 0x2464e4801d0146 0x13cc7bd8b710eb5))) (q (q (w 0x18a431889f50ff2 0xec4f780590122 0x27e44f989b51392 0x74014931100a6) (w 0x154001806f00f2 0x2674025825c80a7 0x26d40f69213121a 0x1e6401d801113de)) (q (w 0x1540378003003a 0x812008c05307c6 0xf8c008804b8a66 0x51a008c01d00a6) (w 0x27d40658f431702 0x18b431886fd13e2 0x13ec1d681b10b2a 0x41fc4c2899d06be)))) (q (q (q (w 0x27bc0378079085e 0x27cc4e483330076 0x44014801d0e66 0x27ca029c0550006) (w 0xfc4f840598052 0x18c43d3836d0342 0x205403c9213130a 0x7b429b8c97057a)) (q (w 0x1e6402c803b13de 0x1540018011003a 0x14c1f1804b00a6 0x42d2008c9ed003a) (w 0x7dc2fb89f114f6 0xbc400c82411bb2 0xa840c9834f0cce 0x3e44fc898513ea))) (q (q (w 0x16340dd8035101e 0x212c015853d1e06 0x55c03c891511b2 0x209c44781c90a1a) (w 0x2f4410a8b4f0816 0x21f47ab80ef1a9a 0x244c53683a7123e 0x3441f87330ee6)) (q (w 0xc00e8a350052 0x11f463b40198022 0x2f241a887bd08f6 0xc4c28045133a) (w 0x2d3448d82830066 0x55c1678a35089a 0x209c44781c90a1a 0x247c43e840b1eae)))))) (q (q (q (q (q (w 0x244c53683a7169e 0x3441f87330ee6 0x27cc00e80290022 0xa4051801913f2) (w 0x344fd89b5003a 0x5d44da4019803a 0x27ec015c003025e 0x247c413887d0032)) (q (w 0x1ccc3b98915149e 0xa4006883f0146 0x2c0200cc9c9003a 0x514869875b01b2) (w 0x264c51481e109e6 0x48ca019c0110006 0x1144fa87f902be 0x8c44c281e113f2))) (q (q (w 0x209c489800313de 0x55c1678019000a 0xe9c2058f570a1a 0x1ccc3b9891f10fa) (w 0x44006883f0146 0x251a01dc01d0052 0x160493490b3014a 0x43341d887b71b7a)) (q (w 0x43c44df869b238a 0x13ec1d6897f0aea 0x29b448f888f0006 0x20fc39987731226) (w 0xfe00e8029001a 0x43ec26382ad15e1 0x47cc04685db128e 0x2d2c0eb85a71e7e)))) (q (q (q (w 0x246c482803f132e 0x3441f87330ee6 0x1434002801d0052 0xfe00180111372) (w 0x26e44df90fb04bd 0x176c2638a3c8097 0x1edc6de858124d2 0x1a6c8e290cd0762)) (q (w 0x25fc2ba81e10096 0x247c44784fb075a 0x1dcc4898a6d000a 0xa4006883f0e66) (w 0x444dc801d0a1a 0x57c109404b8006 0xe6c42c90fb00a7 0x44c0eb85a70356))) (q (q (w 0x26e401f804b132e 0x244c001803b1386 0x20fc05187330ee6 0x1400e8029001a) (w 0x66008850d0032 0x11b428084950989 0x1e4279866705e2 0x27ec00c89c88077)) (q (w 0xaa00cc01d001a 0x293c48f882710fa 0x20fc3998773122a 0x272400e8029001a) (w 0x27ec00e80a30032 0x11ea00cc01d001a 0x1d0432c82f123ca 0x26144f88a7b13ea))))) (q (q (q (q (w 0x44001807913f2 0x35c00e86310c5a 0xd41a789f30057 0x196423d40358052) (w 0x27c44fa8bc90f7a 0x1e44ce89f9130a 0xc316863101ae 0x14340038035003a)) (q (w 0x2c04590403f8022 0x434c0a2847b01b2 0x2f2451a80790f7a 0x26944c681130396) (w 0x1c01a803f1446 0x4428680290006 0xd600c8629003a 0x3fac019810d0b79))) (q (q (w 0x18c40148a111436 0x143400e8019000a 0xa019c0030022 0x1d6a01fc011049a) (w 0x13cc32c815f1c12 0xfc4c7898b0ff2 0x18b403c803313de 0x7400c80050c62)) (q (w 0xc01a80110a1a 0x27a401e89de8067 0x18c431a862d0066 0x442868035000a) (w 0x1512019c01d0032 0x3e41ad80171e72 0x23dc0d88be50432 0x1ccc019835f0b6a)))) (q (q (q (w 0x3441f8003025e 0xe9c16780a30052 0x143401a80050c6a 0x5e00e80190022) (w 0x27d43c881d7026d 0x27e44f7850d133a 0x143400286310006 0x14a019c01d0022)) (q (w 0x3f0c4ef899b0ff2 0x18d400b803313d2 0xc00e8035000a 0x64008850d0052) (w 0x11200bc9c9136a 0x183427f8ac31266 0xe9c16783610432 0x1434535800713e6))) (q (q (w 0xa4008800d107e 0x5c00c801d0146 0x6dc010894c800f 0x27d40ce898513e2) (w 0x27bc0088003025e 0x7400286310c5a 0x18d44ed80110a1a 0x44286801d000a)) (q (w 0x2214306824e8043 0x20fc0108fe30b6a 0xd8400e8029001a 0x442868005074e) (w 0x1ef48c282008043 0x2cfc4ce898513ea 0x143400e80050c62 0xce4f780030022))))))) (q (q (q (q (q (q (w 0x75c100855901a9 0x27bc019899d13ea 0x143188003025e 0x276c00e80110a1a) (w 0x1c00286350042 0x7405180110a1a 0x27244da80170032 0x1e00e800d13f6)) (q (w 0x2f344fa82151709 0x247c43e83b70a7a 0x20fc19487330ee6 0x4400e8029001a) (w 0x25ea00bc00300f2 0x1e41e48ad10156 0x267200cc0110006 0xc03c83c9002e))) (q (q (w 0x28d401489f30022 0xaa010c01d000e 0x3bc1a78f0502de 0x52c0a38bc1035a) (w 0x2a9443b80cb164a 0x91c10a81f7179a 0x18c44fa82c7048a 0xa4006883f0e66)) (q (w 0x18a4167801d0652 0x16341db800300f2 0x4402880028057 0xa401589f28067) (w 0x1b9c8f182448057 0x424c34082c70ff6 0xf2401589ab224a 0x44006802900f2)))) (q (q (q (w 0x28d43148003003a 0x86003801d0042 0x2e3c52680191469 0x24544898a4f14da) (w 0xb1c926402b803a 0x163410a8923048a 0x18a416783b717be 0xac01987330ee6)) (q (w 0xa4006883f0652 0x1e41e4899d003a 0x8451a80110006 0x8602a801d000e) (w 0x484c4d5808f13e9 0xf2400c89a104a2 0x140018079002e 0x81200bc0110a1a))) (q (q (w 0xcc4c2401987c6 0x165c07c81af06da 0xedc82d830d0816 0xb3c48a8a4f104e) (w 0x1ccc3b9891f10fa 0x3441f87830652 0x3aa015c01d0052 0x29fc024801f017a)) (q (w 0x2d2c3af81130b4e 0x44014897b1312 0xce0198003151e 0xcc97580cb0515) (w 0xc5478011003a 0x209c00b80190056 0x20fc3998773123e 0x741948029001a))))) (q (q (q (q (w 0xc90989ee802f 0x1434002863113ea 0x276a00cc01d0022 0x7400280170c6a) (w 0x5c00c80110a1a 0x74006802113f6 0x2722003c9b5000e 0x98a00bc9851c8a)) (q (w 0x663b7806509d6 0x74014800d133a 0x8600880070006 0xccc3b981811225) (w 0x1ccc4e489f313ea 0x74014800d107e 0xc00880070232 0x263a00bc0170042))) (q (q (w 0x2d9c156834f00ce 0x44c414e8333118a 0x1ccc4c489811326 0x6b408c876f003a) (w 0x168400b807920ea 0x860018011000e 0xae00e833309f5 0xce4e690f50075)) (q (w 0x109c10a86171d0d 0x30463192790736 0xa4006883f001e 0x1e40a38d1b003a) (w 0x1434d876f0232 0xc00385a1002e 0x53201ac0110a1a 0x33ac3c4878b0996)))) (q (q (q (w 0x19b415b91a30d9a 0x11b424f84271556 0xd47c9802522aa 0x7ac4a48147089a) (w 0x3f4c7e0807920ea 0x1dbc4e6829d08fa 0x60447f88d70d36 0x5c002801d13a6)) (q (w 0xc08c850d0b42 0x219201ac0070022 0x19b48d18ceb054e 0x11b424f83391556) (w 0x3e4c012831d07be 0x18fc0078729043e 0x16042398e6920f2 0x60446b88ff006a))) (q (q (w 0x46644a48fc108fa 0xa7401989d314e6 0x275c4e681eb1fa6 0x3401480210056) (w 0x346c83a844d003a 0x1dbc08c8079028e 0x1c2d08017000a 0x63c008850d0006)) (q (w 0x1ccc1998b668043 0x8406e89c9003a 0x168403c9075035a 0x860088003000e) (w 0x247c18e8827109d 0xd7c49a87730736 0x8459f8a910666 0x6b406585a1002e)))))) (q (q (q (q (q (w 0x1ccc03c9075028e 0x74014800d107e 0xc00381190ede 0x314409540178022) (w 0x1ec4506823d12da 0x21bc5a382a1044a 0x23141d6895101be 0x7840ee81470666)) (q (w 0x4b40d684071676 0xa4006883f0e66 0x1c08c876f003a 0x5c06b80110006) (w 0x87c1ef4021831e 0x142493c815d063a 0x4b0a012c76f05c2 0xac4c240338cb6))) (q (q (w 0xa493382868057 0xc00381190ede 0xac4e440358022 0x21b449a40218042) (w 0x41d40a381ad0196 0xa4006883f0e66 0xc00381190ede 0xae00e83330022)) (q (w 0xee00b80d713dd 0xd7c3b98b0f0055 0x41d45488b3f0666 0x20fc399803b006a) (w 0x46400e8029001a 0x35c0088003000e 0x69a00bc021002e 0x742d080d702aa)))) (q (q (q (w 0x8600380110006 0xc17082870055 0x1dcc48f8827000e 0x3441f87330666) (w 0xae1af801d0052 0x6fc0d3827912b5 0xc741cd89351eda 0x8409c835f0056)) (q (w 0xccc3b9891f111e 0x20fc3998017034a 0x1dbc00e8029001a 0x4400180070232) (w 0x18d40aa89de802f 0x742d080d7000a 0x1c008850d0006 0x50c93e4021802e))) (q (q (w 0x13dc023802b8066 0x494432c82f10592 0x26140fa8e451ed6 0x84014801d031e) (w 0x35c03c896d20ea 0x443b780030232 0xce00380170c52 0xb2427b80af0055)) (q (w 0x6402381f5224a 0x74006802905e2 0x1e44b690750042 0x443b780030232) (w 0x6600380170c52 0x1cc032841b033d 0xcc00c9093142e 0x35c03c896d043e))))) (q (q (q (q (w 0x4643b78029003a 0x18a40088003000e 0x18fa00cc9ef002e 0x285c00786e50bae) (w 0x2da420d802d092a 0x51c590846d043e 0x26a47e0907512da 0x340148079053a)) (q (w 0xc08c8fd30c52 0x7400880070ede 0x171c002863513b6 0x44286801d0032) (w 0x7400689fb002e 0xc741ff8d0a800b 0x91c10f80bf17aa 0x1dbc163866705be))) (q (q (w 0x46403c814720ea 0x464816805c802f 0x41c5ac87b88033 0x156400c821f1a0e) (w 0x27e436685d10cda 0x2e4426d88cb11fe 0x27cc4a68cb70302 0x70483a858d130a)) (q (w 0x5c4fa83c91736 0x46403c81471a36 0x34003802f0ede 0xc0148011003a) (w 0x1e41e4899d000a 0x28d400280110006 0x10400b4019803a 0x6600c89ee802f)))) (q (q (q (w 0x7b483a80790069 0x1400380110006 0x8400c89fa8043 0x50a00cc01d001a) (w 0x285c10f8bd50576 0xa403c801712da 0x4643b7801d001a 0x140088003000e)) (q (w 0x12fa001c0190c52 0x740018165146a 0xe01080190052 0x13045518db90849) (w 0x45c71285531f32 0x1621d876b0012 0x2162003c00300fd 0xe9c4898a5d01de))) (q (q (w 0x37ac307400d8d36 0x24e443e88e51f7a 0x26ca008c6f5127e 0x196c01c40178a86) (w 0x6600182090ff2 0x4c4a00ec32b1381 0x89411f8243242e 0xa62c688ce8043)) (q (w 0x127400780db0769 0x2ef41bc802d056a 0x3c2c2618c7318f6 0xc32d82090d02) (w 0x31f404c81f48057 0x46bc23d8e111626 0x464402782470486 0x824178809f00f2)))))))) (w 0xb600183770cb6 0xb4017ca3513ed 0x2d8b8e 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,628943363688165653936881213575),(3,9076897086833690337467),(6,7647000773181136668702445471727671),(8,521349476560771011440882445980036617404471),(9,1459208065542299657),(11,900819989152841753),(12,1139543212245655772),(14,9150404781667179241497),(16,1044939029681045639),(17,4686036011200463429657),(18,5152264411579608562689049386713235),(19,12953264180),(20,2576168112700238416377201492754463),(21,9335169526511140872216),(22,5030634338023670527140857367437409),(23,16644636769),(24,1040455223410761887),(27,2040039),(38,38388006967746293205229647),(39,8560325187529149284488),(43,75264229467159548195496089),(45,100609676443681),(47,7932924208294994952351),(49,8523364146484884848772),(51,1139543211977056444),(53,8892402627797768077505),(57,9076622338665963839638),(58,8301940144115842875444),(62,604184865318312831692454404148),(64,562167574102282225467935319734957346586647),(65,9076766462650870865972),(66,76775645023141756283838665),(67,8892371098751414640793),(68,12281905176),(69,76473450466227646342176944),(74,370272078236985594391291418254612587675654),(75,13423018081),(77,8301579830301693575222),(78,77380144826435018595885209),(79,1040457422434017433),(80,68010157747890537482051728),(83,1013420427614298164),(88,1044945627421900945),(89,1040455223410761881),(91,9335079445721493610551),(92,37388614460255646286023745095787053081),(98,743181909715222674),(99,127008962437172),(100,139100503253044),(102,68009456595949507293216822),(105,7708197100479039342841568797958221),(109,84122639949876),(112,968360241816281140),(115,118209782014004),(118,15100510272),(120,8560325178182897877156),(122,1032313),(123,1121514518138265747),(125,11437373172956122243091),(130,13872496536165877817399),(132,59485346408086460724119696396658262060),(135,1040432129505288244),(144,1040449723704746036),(145,3456947657089177296315865586825836985439412276),(148,9298240004069145509940),(152,1098981675722113076),(153,70126220901794980038107268),(154,16643792983),(157,968374535332282392),(159,132506654728328),(168,386576056526353756644992003909695610003476),(169,38387564200851427920691238),(172,968361891083747465),(173,53174008466583302838231319694478417975),(175,1153060607929049303),(176,1085491219616694358),(179,9076870067984168173734),(185,2576175538829464527169595507990557),(195,11611185204),(198,59546533312454463620956212),(203,14362288153),(204,84122438541446),(205,633901773564567415396318699572),(209,2576175540340953744005867116101680),(220,14093884494345342001211),(227,15034024023),(231,968380035039068307),(234,8892371093252916764838),(236,7047507517102942773384),(249,16710631448),(252,8892344071655151632414),(257,136904298913916),(258,8322285632),(259,11074052148),(260,15369281588),(261,626467785988668796629268693193),(262,74356870853012241870020660),(263,1085494519158644788),(265,9445746395516645925017),(277,1040455223410761864),(281,2576168112700127735913859015704608),(282,819742002123382847),(284,1099006412451815476),(298,83571004416057),(299,115457101809206639326666783),(307,779214006007242888),(308,720660063086329993),(309,314473646385435442613838282814),(310,1139540463600836772),(311,136353804779545),(316,123705327009937),(322,8523395679382683246727),(326,100617193644182),(332,1040455223410761873),(335,14362542201),(341,16711983319),(345,8892344063956893188230),(353,71637415141873852511551689),(358,8560329705424642711685),(362,15385156547615750807578),(363,314470925933356882029489692703),(364,12282388532),(365,12550823988),(366,33854018585813373099032620),(371,2140065532221906542598),(379,103365100077108),(380,1098976176620339252),(381,1098981675118002228),(382,95118292983860),(384,63473212956936494044420197740234244135),(389,2576165636820418230639172333789222),(393,14020088513049668362285),(395,9076667379610039926836),(414,136903559790678),(415,103364361756724),(418,8560302678328783478967),(421,85770296107069),(439,1085494519158989007),(443,1085493414815014964),(447,106115556941876),(452,103915527053364),(454,139100905775156),(455,314474553079768619039928582175),(456,15369691256),(465,7646782895129870252964139848360001),(472,124826276857169123924754470),(474,136349643186200),(478,72543961761470703555387444),(489,68010194902618253036880031),(493,1085495065290506376),(529,1116976276981866520),(532,108203214796074095909396553),(533,8191322743262508384308),(535,1013420429359161497),(554,124523971615292470328074313),(555,2576145827361938038853907807453232),(556,8412616101108034379800),(558,2535600817613114759186888637276189),(561,8560302679977648242884),(567,1121528813467656244),(568,15033376793),(571,1098981673440272436),(575,9002812832824961802301),(576,1013396238089912372),(577,314474553374984089761181564984),(585,8560316192426267582662),(588,299616552525263421529078882321),(593,1013394038529761332),(595,945879886450947027661186392089),(597,135800693096500),(600,16711983287),(602,8855446084306689687696),(604,314474553374984089761181302840),(605,1108018014988288175),(620,111225344864159680946511889),(623,138548934877277),(659,122060220711062),(663,9076766458802043297844),(680,113945944534690003401089053),(685,2576165629565424313787410708422678),(696,14094456525170129748062),(700,314473344338456986889673236505),(701,138553499295900),(717,38084668604606074516504606),(728,945879886450947027661186392086),(735,1071984270166794375),(737,13208440776058035019846),(745,76472970819350484180713527),(746,136904297742400),(764,107599010140684363212816420),(784,38388006967746293205024828),(786,9445746393866438967453),(799,122060220588179),(809,2576175538829538215069448933728281),(825,7464808182514804135206361469042733),(830,1153045206041075745),(847,108203030288100962167349295),(852,21104030033901339208544336862708727864),(858,1044945626281066649),(859,1098968479300739124),(864,628946084066479752377378791590),(871,314474553374970580062079615032),(872,13134644792563942072388),(877,1044945625609961625),(878,81922609283100),(880,636374933560057558228610089096),(881,8449478081103512387636),(904,124807187431476),(927,16712114228),(930,16443547700),(941,1085481872896082073),(959,17181909224),(968,123710024106014),(970,74357940782199408543555636),(971,1085493419378843841),(973,1098981675117879348),(974,14020088513051010891868),(977,1711436585126035516),(980,136905708085300),(1000,1139543212379906212),(1031,14093884494344469569567),(1032,216055242866692),(1034,8301904128510815764552),(1035,213858904293420),(1042,905311496703254663),(1045,1828862576704976956448257170321242866443624465),(1046,3318031),(1047,3547409),(1049,13490077833),(1051,17114800357),(1052,38388006967746293205286972),(1054,136352864862328),(1056,3547421),(1061,3547423),(1068,1022603457747123634779745738814),(1072,216060075294796),(1073,222105241501740),(1082,86321663098932),(1086,3547447),(1089,93697322508836911886819378),(1094,8191322730618124664967),(1095,3547457),(1106,136904768413748),(1107,1153060604707446836),(1110,38388006967746293204910118),(1113,127552476028967),(1114,933445177517486532621052477519),(1118,3969690554303389798429058855267370635759140910),(1122,2576165636215955190224169480749087),(1128,3514721),(1129,8892362091551219843205),(1132,3416421),(1133,3449189),(1138,3449191),(1139,3481959),(1140,2576168112700718031724217452855328),(1141,38388007003778938716012600),(1148,14362935417),(1150,96718751605150747711701024),(1154,3481969),(1163,1085494516071661704),(1178,2454463750953809455402135918673952),(1182,14093884491595489222703),(1200,74355948353677314230747160),(1206,9076843019995104592008),(1291,1080990369707925609),(1302,134698496884788),(1306,13422764129),(1316,3383607),(1319,3416445),(1324,14093884498193834369086),(1326,113945944467105218839371798),(1334,3383679),(1336,87421443301508),(1338,38388006967746293205008432),(1347,139104932864201),(1349,2576175539735826751408600114397213),(1353,9445818456959444811977),(1358,136905708339252),(1375,139104933036257),(1385,2535603293493525574025291447631910),(1387,136905372737737),(1393,13422764057),(1399,16980549684),(1401,3320765255823988736044),(1414,77380587570808036982833302),(1417,16174760113),(1421,86321931657268),(1422,84122639171612),(1424,1044947826982305928),(1432,1139511321576022068),(1438,76473782561664169179316385),(1440,3449209),(1442,299616552193046385068060434461),(1443,20106967047816328580607980009158869009),(1444,8449622213886123122823),(1446,3383655),(1451,105563586273341),(1455,140204444647617),(1458,38388006967746293205024816),(1459,2576165636215955190226369040875551),(1463,1040453574142926980),(1466,1121500773102043188),(1468,1098981675453677620),(1469,118207768879236),(1471,968374536339898420),(1472,100615582834820),(1478,38388007003775639375806520),(1483,8523364151435908800644),(1489,93696436785893249061896230),(1495,96718751479049957943935007),(1497,1035942826683719814),(1502,139100905914420),(1507,1121496923536261172),(1513,604170053135926692917126078488),(1528,2535603292888877994092713793224736),(1531,1121499673590530100),(1535,14020088513050675093573),(1541,10201538657),(1544,9445872508950931791924),(1551,16710549528),(1552,716156463458951304),(1558,96718234826099057001496593),(1562,160950945523586523114898718742),(1563,96718677547953526690521113),(1565,14093884498192089227295),(1574,1121530463808921815),(1575,1107986125392363572),(1576,1144019871287582878),(1578,96718234970215894479208465),(1579,1121520016703365172),(1583,1031422181135917108),(1584,1108003719121903763),(1585,118210789040275),(1586,968374535333134468),(1593,124807187562548),(1601,968361341596360756),(1611,13422764119),(1617,1139500876215558196),(1618,10201538647),(1622,16442687540),(1625,16912425077),(1627,131956831412335),(1628,15033098265),(1629,905311496300437556),(1635,633883636688441236072824627301),(1636,1121499673254854708),(1638,14093884496542821785631),(1639,9371810785588952809630),(1640,1135012671898640540),(1641,968358592548855860),(1643,140754200223796),(1644,84122639843380),(1645,9335183005420361007156),(1646,108203214782563847118823462),(1649,13422567511),(1654,2576175540340363448195508410384416),(1656,15301812341),(1658,13208413748962578186278),(1659,125906363514932),(1663,136352864329753),(1664,1085491218207727668),(1670,314474552120375782775898505247),(1672,9298194926832661831741),(1673,968361891083739188),(1678,135802303840308),(1685,1026930674324349033),(1686,8412616117600708796470),(1687,125357748330601),(1688,131956697145449),(1689,314474552415622775944287592494),(1692,138553766912117),(1695,314473344264642967556124303385),(1698,1031424930250530868),(1702,115461677007078480159907902),(1705,76775866442592142153121844),(1706,16711606296),(1712,1107991623890296884),(1717,9445872508950931685428),(1719,5608481308422950846488),(1725,8560316181430479790216),(1726,122060220711091),(1730,125906699345972),(1731,14020097521898996146236),(1738,118209782145156),(1739,14093884496544902029359),(1741,1040453574143393993),(1752,13208413752811003355174),(1754,107598678058756989990314020),(1758,14093884494345342033979),(1765,13423018105),(1770,9113736533433572950068),(1773,9150553435095270621214),(1779,37783433336941040001228877),(1787,14093884496544365289527),(1791,139098758209588),(1797,136904768675892),(1804,8560316181430479683716),(1810,1040453574142902404),(1811,140204444647665),(1813,59489443474633438990124932787111059488),(1814,107599010100150317097787465),(1832,140204444647649),(1837,38388007003780587916345400),(1839,314474553374970576210902892599),(1842,9076694401206528942132),(1846,968384431541919796),(1849,139104933036273),(1854,136905708314825),(1857,136902150586440),(1859,14093884491596093440062),(1860,115457101755155197662339103),(1866,13422567449),(1868,9003096605238333579428),(1870,14093884498192559169598),(1877,983142),(1878,77380144848956865694474416),(1879,140754200477925),(1881,107598678099293235598630948),(1884,96718751551107551914565649),(1888,14362091545),(1905,628947897750361596845895565510),(1914,136905708281980),(1918,1842040971433844782),(1923,136904567349449),(1925,9335137996365948010660),(1928,136905372770529),(1936,314474553374970580061811155000),(1937,945899833727092297571810943031),(1941,1013428127148531847),(1946,96718751334932021088870425),(1952,1013428127551135879),(1966,16712081633),(1981,8892375602350102446216),(1989,17114833145),(1992,140754200338633),(2002,8744801651410163278022),(2007,1040435979809603750),(2008,125359158239381),(2014,11437508280944943357974),(2016,123709689569481),(2017,1080990367828877417),(2020,999917328065290393),(2031,21103948896836493291803338118088876061),(2044,1148554810553598177),(2049,140204444647656),(2053,136904298799297),(2065,9335137996365679403184),(2074,75566940623003356736667826),(2083,139104932864215),(2087,1080989268317249641),(2088,117661166936161),(2091,122060220457095),(2092,122060220211335),(2096,1040455223679312073),(2098,38386900045993434027507756),(2102,2576165636215955190224169480740893),(2104,16980582641),(2111,1013410532143865992),(2114,1085495064552218769),(2117,16643792921),(2124,13872496543862660833336),(2133,108505778346419773397311553),(2143,38388007003775639510040632),(2145,3763397025106856566790),(2150,124826276857169123924820030),(2157,314474553079768621790184005663),(2171,38388006967746293205090369),(2174,104465886863495),(2187,886441238941222441687785971782),(2191,105015642783903),(2200,1013398437112283152),(2202,314470925933374897526504087590),(2204,107603142445550652047007842),(2209,100617059295382),(2230,8560316184729215893636),(2233,124523528879920601868279825),(2234,636377653753832155586510692516),(2235,7748791630851748451635522859499567),(2240,41875631369449486008200255760758186148),(2246,7896093772740442660997),(2248,1085493418036633764),(2250,85770296369245),(2252,139103322218702),(2254,108203546837467422882717769),(2257,911231467998003576728762228781),(2258,1112516666678870180),(2260,107600485893726007131431013),(2263,8560325178182092259462),(2264,16712122597),(2265,2576175539736011340463570250334263),(2284,8560316181426318901319),(2299,115457101755155196991250463),(2306,8486529178192438960152),(2307,1035953272043544681),(2343,8855337961076086874140),(2346,124826276740054089982205983),(2358,9076766462650871070879),(2361,574474001627504458328219648134),(2364,118209782268051),(2365,123710025162956),(2368,314470925933374897526839713823),(2370,10134659209),(2372,64987548150027427373047942),(2378,8892371100951109099721),(2389,968358042658816132),(2390,93696104726487173115076630),(2392,1121528813736173783),(2394,1035937873578999833),(2407,767561212105392368128266330137),(2413,8302003220901925413017),(2422,106115557081140),(2444,70125999540867744992256132),(2445,8302003219252859297939),(2453,15301845109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722622 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xce007806d235d 0xf8c1bb857b0059 0xac1da80030b8e 0x2a425a402b93da) (w 0x2ef40988252805b 0x91c12188a70442 0x2ef201ac00300c2 0x1b419f82430446)) (q (w 0x1adc01a800f0066 0x2c8401640358006 0x90c027905708d6 0x1e47368033048e) (w 0x1d1435b809f0cc2 0x171c01780030412 0xae1da89ed0056 0xb600180271391))) (q (q (w 0x2752017cc0b0056 0xac0178975004e 0xf6c5de402b8006 0x3c2c0198c7300c2) (w 0x1d1435b865b0fa2 0xaa017c0030412 0xae84589f70a66 0x1d1410480790dc1)) (q (w 0x1dfc73e87190006 0xac32e896913ea 0x382c67189ec8073 0xac01c80030cae) (w 0x1f417b403993ea 0xf67838ec08077 0xe474a802b0072 0x8248ba8d1c8073)))) (q (q (q (w 0x19743bf8a9d0e32 0x27b201fc0030e8a 0x276c020c5310556 0x276a01fc9f9007e) (w 0x1efc020880b1f22 0x1061f186c50b8e 0x1044fd88370055 0xe401f879903e6)) (q (w 0x1d1401d40398056 0x2c6c062403b8006 0xe201fc0031946 0xe474a802b007a) (w 0xc1bb89688057 0x18d428885448073 0x24d461a8233116e 0x157c2b381bf10c2))) (q (q (w 0x68c545894d0d4a 0x90c15082c9042a 0x1843c18b57048e 0x1adc01989f91966) (w 0x1d14104865b005e 0xe9c19687590c16 0x25a401389c901ea 0xc0158039130a)) (q (w 0x6fc842894c8073 0x2d5c336878317e2 0x180c4fc8cb3130a 0x1d14104802f06ee) (w 0x3d44b480271392 0xac4f78f1113ee 0x27cc2f586430006 0x3d41968039074e))))) (q (q (q (q (w 0x9c4e48f1113ee 0xac4b489f513de 0xc17c402f8006 0xf600182fc8073) (w 0xbda020c00305f5 0xc06d40458006 0x12600181fc808f 0x2bba025c0030e7d)) (q (w 0xc3a240518006 0x15600182d880a7 0xe3202cc00305b5 0xc58e405d8006) (w 0x1b60018a2c80cb 0x2fda037c00316f1 0xc5ba407d8006 0x236001896080ff))) (q (q (w 0x2f1a047c0030711 0xc97640918006 0x2660018bbc8127 0x317a04fc003189d) (w 0xc63940a38006 0x2a60018c82814b 0x32ea055c0031959 0xc3cd40ad8006)) (q (w 0x2d60018cc8815f 0x335a05ec00319a5 0xc68940bf8006 0x30e0018d1c8183) (w 0x336a062c0031a89 0xc59840cf8006 0x3560018d5281a3 0x375206bc0031add)))) (q (q (q (w 0xc6ff40d98006 0x3760018c1081b7 0x382a06fc0031ad5 0xc62b40e38006) (w 0x31e00180c681cb 0x2dfa074c003062d 0xc73240eb8006 0x3fe00188a481f3)) (q (w 0xef2081c0031cd9 0xc0c641078006 0x45600186dc8217 0x336208dc003041d) (w 0xc070412b8006 0x4b60018b1a81c3 0x21d2098c00306fd 0xc68041378006))) (q (q (w 0x4f600184a28273 0x11ba0a0c0030dc5 0xc21541438006 0x55600184aa829b) (w 0x9a0abc0030411 0xc23b40278006 0x58e001871082bb 0x43a0b2c0030419)) (q (w 0xc103410f8006 0x16e001805a82d3 0x14ba0b5c003030d 0xc35b416d8006) (w 0x5c6001823882df 0x33da0bac0031b09 0xc19f417d8006 0x29e00180a682ff)))))) (q (q (q (q (q (w 0x48a0c0c0030901 0xc3ca41238006 0x32600180c8830b 0x1d20c3c0030f51) (w 0xc0cd40758006 0x39e00180e68313 0x4a20c5c0031ac1 0xc09041298006)) (q (w 0xe00180828243 0x5bc3308b490065 0x512019c15700a6 0x2b4538800f008e) (w 0xac4f74083904a 0xd541b282dc815b 0x51635490bf11d6 0x192401a87ab0075))) (q (q (w 0x214029815704da 0x46642728188806b 0x2b44fc87f90032 0xbc01189f68033) (w 0x6600c80ad2562 0x6401dc0f513ed 0x11ea00cc0ad2562 0x3a641298683000e)) (q (w 0x46c1b7876b0976 0x55c0298a210bd6 0x640cb802e800f 0x46e56b89f681eb) (w 0x55c3ff80d91d5d 0x3d408d826f0cb6 0x6601780ad0032 0x1ac0788297047d)))) (q (q (q (w 0x13cc4e480f1858e 0x372c32d8157252a 0x2b400c802f025e 0x35f400f80a281eb) (w 0x13cc27c8bb300f6 0x91c93d80f10086 0xb1c3cb860b047e 0x196c07a89d5000e)) (q (w 0x64017812f02ae 0x33fa003c0ad2562 0x3c440788a0509e6 0x182c4e481570cb6) (w 0x2b400c8007032e 0x65c7554019805e 0x27d401780070032 0x663aa92ce800f))) (q (q (w 0x2532003c0071369 0x3ef426c80ef04f2 0x24fc49d887d120a 0x276c00687731e46) (w 0x27cc0198fc3196e 0x1c05687550d8a 0xaac4fb832d074e 0x25a40768035005f)) (q (w 0x2b43df80070d8a 0x2dec13c403593f2 0x397a021c959027a 0x294301407b874e) (w 0x1e743d0866d069e 0xcc4b440a380a6 0xbc4e44033815a 0xe440198dcb004e))))) (q (q (q (q (w 0xbc0428128805f 0x1c36280350f32 0x42017c0ad0f7e 0x15e43b98f230f22) (w 0x1d5434d8631001a 0x27cc1d3832f0a1a 0x1c05682050023 0x282019c02f0056)) (q (w 0x46bc1e98833023a 0x15644ce8f2b03b6 0x293c4e480b10146 0x18c42bc8773122a) (w 0xcbc05680070d36 0xcc011872f0f06 0xbc0ab86610eaa 0x220c42c403393e6))) (q (q (w 0x27da01ac3a71492 0xba019c2ab0066 0xcc41e803315c6 0xce017812f0556) (w 0xcc0428ae31079 0x1b14155802f025e 0xbe05687bf000e 0xce1a9814f05a9)) (q (w 0x27da042c02d12d1 0x30d2050c9c901ca 0xa8410a81010362 0x1d41238243133a) (w 0x29c03c83a7130a 0x27b40ab8969010a 0x2b40cb89db0cc2 0x1fd48c04075805e)))) (q (q (q (w 0x1dfc38c91a50186 0x276c4fb86612362 0x1d4051c15700a6 0x1d605680070d8a) (w 0x212052c33d1409 0x28a058c0a3065a 0x1d436280b1065e 0x23e2003c0ad000e)) (q (w 0x27dc0178007089a 0x197c06c91b0805f 0x1c2268157005e 0x7840ac8180800f) (w 0x1c01d402f825a 0x27bc7fc89fa80eb 0x1d432f802b00a6 0x6c41fb4007800e))) (q (q (w 0x75c041402b874a 0x1e00389b480eb 0x1a6c86683010761 0x196c01040a394da) (w 0x55c4fa89690256 0x2b6003817d02ea 0x14c062816f001d 0x234a029c00702ae)) (q (w 0x372c8c8931900e2 0x11c432d8157000e 0x4940394071825e 0x2c625889f680e7) (w 0x2c2038c00700e2 0x1c4fa8071032e 0x7c0ec4071815a 0xc6c94281d8815b))))))) (q (q (q (q (q (q (w 0x55c02a821f013e 0x2c6003817d02ea 0x194c1cd926d1339 0x2c404c89f91cb6) (w 0x25a44fb803b066e 0xd3c063805513e6 0x14c3b7807102ea 0x30e155800701ce)) (q (w 0xe6c1d68ddb0639 0x184146823c81b3 0x55c06280531702 0x27dc14f8007043e) (w 0x5d404c80b10ec6 0x82058c0c3000e 0x9544ed80530cc2 0x32cc1d187730a6e))) (q (q (w 0x55c4fb803b0c62 0x30c4f6875702ea 0x27e400380c713e6 0x1c25880710162) (w 0xc6c0568d948043 0x1dbc02a821f013e 0x8f4942814080a7 0x272404982b1043e)) (q (w 0x1c0be817502ae 0x95c3c840078042 0x20c47c40218b02 0x24e013896880e3) (w 0x2b63a487551381 0x27cc0bf800500c5 0x42fc014862d069e 0x6ec4f887bf0f06)))) (q (q (q (w 0x1c4f7899d0b1a 0x2314459830a8053 0x112031c3a7065a 0x4fc09592730132) (w 0x18c31689f3000a 0xa44fc80790cce 0xe9c0dd858d146a 0x26744b48731065a)) (q (w 0x27dc4f789f5136a 0x1efc4f889c913da 0x27bc8458007015a 0x35ec21e812a800b) (w 0x1c03c8667028e 0x44c031ca350053 0x27b44fb89f512d2 0x164f780052116))) (q (q (w 0x2f4073817f001d 0x314412983430692 0x1dbc3df800302da 0x49403140b19816) (w 0x18e05889f51816 0x27da058c1690071 0x27bc4f6800500c6 0xaa407e90c2800b)) (q (w 0x203c744830b127a 0xe9c2c68baf0b62 0x247c43e888f065a 0x18e082891314da) (w 0x31544a681d30205 0x28d41d3891f111e 0x18c4ce832d020a 0x27c44da86c51a62))))) (q (q (q (q (w 0x2b44fb8c0b000e 0x20c82840c3800a 0x18c4cf896b03a6 0x247c4478c55129e) (w 0xcb44ff8637020a 0x28142388007074e 0x1405680c3136e 0x2aa031c9c913de)) (q (w 0x32dc06a8db12156 0x39c090812b13e6 0x1efc08c831f042a 0x27c43b780550d8a) (w 0x27bc60580c3800e 0x18c00289c913ee 0x4ac0a3400593da 0x18e073811900f2))) (q (q (w 0x1141a4816b04a5 0x5fc0078047017a 0x3c01e911e808f 0x15409280a9063a) (w 0x36201ec0e70ede 0x8f205ec76f00aa 0x112062c2bb02d6 0x31e09b800f02d2)) (q (w 0x3a06cc169001d 0x39c0b58169039e 0x14238809281cb 0x3d611181d481e3) (w 0x14013908b12e9 0x3192002c0f1141e 0x4dc04880d502d2 0x2463b0804b01ce)))) (q (q (q (w 0x27b4002866501c5 0x202c05f89ec81e3 0x2fe00287bf01e2 0x592078c761030d) (w 0x27c207ec761025a 0x3f404b4105800e 0x3c406d805d018e 0x3f600280bf13da)) (q (w 0x276a08dc1131841 0x47600289ed01e2 0x46c57980331339 0xaa4472894d0852) (w 0x85c49b8939055a 0x1d4489a8e8708ae 0xe9c34d862b0bce 0x2532019c5630aba))) (q (q (w 0x44c08d885922e6 0xcc16b411b8d36 0x261408d899d0b1a 0x307c1d384d50c56) (w 0x27d402580e302e2 0x47404b87611ce6 0x2fc4f6810501e2 0xdc4f980fd000a)) (q (w 0x27b40788e95000a 0x11a019c9c9000a 0x39c001816d0132 0xce01989ee817f) (w 0xcc0788027012d 0x164f689ef000a 0x12019c11901a9 0x5a45c04097826a)))))) (q (q (q (q (q (w 0x3f633386b481ab 0x27d208cccb90009 0x46e04b89f920e2 0x38648b682210895) (w 0xa84047816901fa 0x19467680b502aa 0x46cc2b284df0b9e 0x1c741d3847f00f2)) (q (w 0x1dec4e4896913b6 0x16143a9850d0a62 0x4cac3cc804b006e 0x27d400280070cca) (w 0x23e08d80970232 0x1405accb9183d 0x108a047c097011e 0x23c0028cb9004e))) (q (q (w 0x142988e828237 0x170a047c08f0236 0x90c472816923b2 0x3a1c03c82151272) (w 0xe9c08c8969226a 0x19a44f889c90b0a 0x1dc4755853113b6 0x1c002808f012e)) (q (w 0x23e0028097016a 0x140478cb90125 0x82c549400593de 0x1c3fc84f30cce) (w 0x168c8cc80dc811f 0x22c0478b130127 0x3e496d9198812f 0x1efc0b6803301be)))) (q (q (q (w 0x1dbc00287f900a2 0x124c6ca8b0c8067 0x10ec32682cd1f4a 0x2d600387f909e6) (w 0x10f4027810d01b1 0x1d6c33380790052 0x1cc4069402989e6 0x78401f404f8c5a)) (q (w 0x3d04007403f81b6 0x19c0bf815d08f6 0x2d140af834f01a7 0x1444fa89850ff2) (w 0x14406940d9807e 0x2672069c7f902be 0x143fc815f0426 0x436134814881bb))) (q (q (w 0x4660eb81130182 0x14082873101b1 0x36406e89a681b3 0x372a06cc0050232) (w 0x3644b440dd811e 0x27423d40d993f2 0xad40459023240e 0x1fe4069815f0132)) (q (w 0x413a04ec0070c52 0x1c04e8a1f0166 0x3d424980de8237 0x1fe407ac4f30876) (w 0x46c4b98459240a 0x1406c86290c5a 0x27b400389f9020a 0x265c1a78fde81b3))))) (q (q (q (q (w 0xcc069809d12fe 0x1408c803f0e92 0x26fc3b780be8067 0xce08287310066) (w 0x2bc007931b1b95 0x19e02a805100ce 0x2645b3813b013d 0x1cc40028067069e)) (q (w 0x4812033c76f00b6 0x39c0338459016a 0x14019897312c6 0x27b406c8007020a) (w 0x3040cc403393f2 0x4b40f08181111a 0xa6043802880cf 0x19c3a4845d1309))) (q (q (w 0x141d390bf0b02 0x34bc0028119133a 0x1c00283030052 0x3f2407c814c810f) (w 0x1604033897f0ede 0x1d241d6845d217e 0x1408c899d000a 0x1c0148d2c813b)) (q (w 0x18c09092068053 0x21c04e80070052 0x1c2014c033000a 0x13c579403383ae) (w 0x365c2578591028a 0xeb446288eb217e 0x23f44898a6d11b2 0x293c189891f111e)))) (q (q (q (w 0x1d243988773122a 0x25b2027c1050f06 0x1db411386db01aa 0xa44f6406380f2) (w 0x27d2014c96913ea 0x144fb804b189a 0xa6016802913da 0xb6279866700d5)) (q (w 0x27e2014c02912d1 0x4bc253858101ba 0x244c536891f10fa 0x23c4fc406b800a) (w 0xa403580050f22 0x1ae014812f1b96 0x27cc3fc80f51b95 0x4264314862d13f2))) (q (q (w 0x4bc082800500d6 0x1ae00387490052 0x8e03580230051 0x49e45cb8427222d) (w 0xacc005850918c6 0x199c04589c301ce 0x26ac3b7807280d7 0x24c04740719386)) (q (w 0xad469f80710ff2 0x1ac1508b13057e 0x244c5a68731000a 0x1ae3a487310ee6) (w 0x49e406782272069 0x2bc0078509023e 0x1543b780e70192 0x262038c00700a2)))))))) (q (q (q (q (q (q (q (w 0x2674038805f043e 0x2b8a02fc0550192 0x414014802300d6 0x372c3fc809680d7) (w 0x14035862913f2 0x13a035c029025e 0xa84159404f836a 0x2e4073863f186e)) (q (w 0x143a489b50042 0x29b448f888f15c6 0x41439887731226 0x8c035804f0e92) (w 0x10ec09940218052 0x26d44f9864d059a 0x414010862d000a 0x1c0108d2f0046))) (q (q (w 0x15e434c802c8043 0x143a481f91392 0xa457180210052 0x3ab416189f28047) (w 0x14697800709e6 0x201416380070c52 0x8c31680051392 0x26a011c021020a)) (q (w 0x150c066402d889a 0xa4002802d805a 0xa2010c0230042 0x864fa8021032e) (w 0x366c71290592511 0x50c01089f68047 0x940074029800a 0x9607381371b2a)))) (q (q (q (w 0x14010802902c1 0xcb44da402193ea 0x11a027c9f70053 0x1dbc001816d199e) (w 0x13c4b4800381ce 0x12023c7bf07c6 0x9c001406b81da 0x11e02380848007)) (q (w 0xcbc00283370059 0x8402389f70042 0x46412a89c8805b 0x27dc00280210272) (w 0x147ae89ed005a 0x49544ce402193ea 0x41439887731226 0x1ba016c0210ea6))) (q (q (w 0xd3c3fc87b52272 0x27e405587810dfe 0x267461d8ccd16ce 0x1401689b500b6) (w 0x244c536891511b2 0x1d4c08287310ee6 0x20c4ed402d8042 0x43f409540478a6e)) (q (w 0x32404c911f0082 0x450c02a89f90156 0xcc016406f8222 0x25a401080050a1a) (w 0x29c697402d810a 0xd9c0ad4033800e 0x156c442918d084a 0x165492a810108da))))) (q (q (q (q (w 0x267427980790362 0x14341818d2f130a 0x1c00280330c52 0x27cc03189b48067) (w 0x1c31480331a5e 0x75c0418d2e8067 0x272400380050066 0xb43168969004e)) (q (w 0xb64fb8021020a 0x27dc016853b0041 0x26d2016c0051eba 0x276c019c007016e) (w 0xcdc00e406393f2 0x3d74027802c803b 0x87c07e404f800a 0x3ec40204073856a))) (q (q (w 0x27e43fc80df0132 0x27ca041c0070156 0x3f448b821519ea 0x343449c82a111ca) (w 0x84082899d1876 0x13cc3ad842700b6 0x13c002807920fe 0x1cc041836713ee)) (q (w 0x10bc03c89851ef6 0x13c02a80050cce 0x325c010404f92d2 0x27da027c04f13ee) (w 0x3d74016804f066e 0xcbc4da404f800a 0x13c016808513ee 0x205429b8020805b)))) (q (q (q (w 0xb44e489f7000a 0x27d40028f5d009e 0x3432a89f28043 0x18dc39887731c32) (w 0x25d44b18009087a 0x31c419896b12de 0x2b40108005014e 0x1c4fc80db00ba)) (q (w 0x3405989f28013 0x25fc31b87310ee6 0x262c4c3895d1322 0x2b401080050012) (w 0x33c43b94009800e 0x18c4006802d800e 0x1c01089ff1432 0x25ac0778278809f))) (q (q (w 0x2d1c0068a5d129e 0x1a6c00287312132 0xd202ec0210c56 0xac47488850e06) (w 0x40c0f58959055a 0x1402e89ed12ea 0x18ac34d81b1075a 0x285201ac04f0042)) (q (w 0x1c4ff896f0166 0x25543988b46809f 0x40c05981eb1442 0xeb44f68021000a) (w 0x2882039c005009e 0x1cc31b89ed0166 0x1ce002804f0042 0x25047e0807708d5)))))) (q (q (q (q (q (w 0x2d1c21d90610caa 0x25d44b886370e62 0x84027807312d6 0x26d2027c005075a) (w 0x6c4056804f006a 0xfc4c540098012 0xcc4ee4035800e 0x4f495582788067)) (q (w 0x126489889430182 0xfc4c8924f0e62 0xd401086c50066 0xfc4bf4033800a) (w 0x27e400289690066 0x1c2e940338012 0x9e40ae92aa806b 0x2d9c4a9834f027a))) (q (q (w 0x28646788d2b168e 0x1c00283ad0042 0x2424447802a807f 0x276c02184d9055a) (w 0xeb4010869b00ba 0x2dba015c0050362 0x35340a48955167a 0x3c08b806104f2)) (q (w 0xd3c536815d02fe 0x42645a38b671226 0xeb402880210e62 0xac7558043800a) (w 0x6c40028035007e 0x18e44ed402b80a2 0x144010803f0056 0x25a400280350362)))) (q (q (q (w 0xd8c15280a28057 0x2d9c021906d1226 0x34b44b187312132 0xac4dd89b71382) (w 0x6c41d680ad0042 0x27e40048033000e 0x1403a8009933a 0x3401889708057)) (q (w 0x25bc4ba86372132 0x84002802b12d6 0x360038009015a 0x25a400281190069) (w 0x3600489f9001a 0x344db811912c5 0x2632004c0050012 0x8403d80a70166))) (q (q (w 0x784312400d800a 0x2024002800d1322 0xf8c01086c50f32 0x19f449a400d8f7e) (w 0xae00290bf171a 0x1b1401580b3142d 0x1c002932b0042 0x2024006836713ee)) (q (w 0xf8c01086c50f32 0x2b44f683a70f7e 0x364da89690012 0x19c0bf8b6f1a21) (w 0x42fc2c0834f000a 0x1ec69c8d2b0056 0x1c1d387990042 0x1b143cc880913ee))))) (q (q (q (q (w 0x27b43df83e30042 0x25a40068009015a 0x30c4fb4009936a 0x244f689690042) (w 0x26940d8898c8013 0x1e0c1a5862117e2 0x1c010866f2656 0x5c40c08105046a)) (q (w 0x411c4fc80e30232 0x244f6804b006e 0x2364368400d800a 0x29641358937089e) (w 0x27e43c1866f21ee 0x18ac0c3904712ce 0x25bc4b18971074e 0x1d8401b8021001a))) (q (q (w 0x1c002800913da 0x1efc02b8002801b 0xae00280ff00aa 0xe6c0938bd30c41) (w 0x337410a831b063e 0x25c43a8869b2156 0x18a44fc802b12de 0x3402a80ff157e)) (q (w 0xdc02589ed0ec2 0x1c01080050012 0x364fb80290013 0xa019c25512e9) (w 0x1efc019800d0232 0xe00489ed000a 0x841a5862113e5 0x4640178105046a)))) (q (q (q (w 0x411c4fc80370056 0xfb4310400d800a 0x258a015c02116ca 0xe9c1d6808d0276) (w 0x25bc4b8802b0736 0x411c01b89f9001a 0x244f680030ec2 0x42001c007000a)) (q (w 0x253401080050532 0xa004c0211d72 0x247c447800915c6 0xc08286372132) (w 0x27dc4da8021015a 0x17c1a78f348013 0x36f4084400d80e2 0x1a6c2f38e2b2346))) (q (q (w 0x29b45a6891511b2 0x426448d89051226 0x27e2008c0210e92 0x360048003001a) (w 0x2d040038d310059 0x1b143a4800d1112 0x2612006c9f70042 0x16041a7863f018e)) (q (w 0x16c85f8b6708ba 0xeb4073872f0e92 0x10ec3608fae805f 0x18a450b8345044e) (w 0x8436280050f7e 0x2e2019c00700aa 0xb401781050aa2 0xc01080050066))))))) (q (q (q (q (q (q (w 0x372c004800d0e92 0x31a016c003025e 0x264401e80250016 0x2f45f8834f06ce) (w 0x16c1f187bf01ce 0x286433787350f06 0x3401680070042 0x80c00240098012)) (q (w 0x296453684548017 0x3aac4f88cb713b6 0x1c1d680210d8a 0x3c40058771006e) (w 0x21f4091400d8012 0x109c49f834f0a4e 0x43dc52c86210696 0x844ce8eab0f22))) (q (q (w 0x2c002804b0ee2 0x26d41d387550012 0x2fc2006c00d020a 0x4cac3c183e316ae) (w 0x9600380210cde 0xeb403f81251339 0x24408280250736 0x3402d800b0f7e)) (q (w 0xe2004c9ed0012 0x27c6ca816900a6 0x1543b780710132 0x144fc9047003a) (w 0x244f6833700da 0x31c4c8400b8006 0x8f2006c34f06ce 0x30b4150895900d2)))) (q (q (q (w 0x361c498888f07ea 0x49e46ca8169001a 0xac510822701d6 0x2f450c805b01ce) (w 0x1c19b8021003a 0x761f48a74801b 0x26ec4de802b07ca 0x3442012c0070042)) (q (w 0x841f683e516ca 0x74015402d8f32 0xb44f9801d8042 0xdc0128091020a) (w 0x3619587bf001a 0x7601583e50039 0x2c00689ff014a 0x1c0018009066e))) (q (q (w 0x2600280ed0007 0x2e40b884d0091 0x36010869b1b61 0x1a6c3188f210209) (w 0x2722012c0090042 0x2a4063402b8006 0x35c085402d8262 0x418421d84630b7e)) (q (w 0x79c6e5895d0caa 0x1b3c2a8869912ba 0xd3c013800512e2 0x18dc3b9866f0972) (w 0xbe010872f0e92 0x31842d181631dc5 0x8ac16688330046 0x1dac32a80310876))))) (q (q (q (q (w 0x1401086c50f7e 0x22f2011c02713e6 0x642c892ad0e0e 0x1efc4ce857101e6) (w 0x8a422281668033 0x642d3802d050a 0x276c4c2876b000a 0x1e6436785510d32)) (q (w 0x236448f887d116a 0x246c4829177122a 0x4ad44898a6d0f06 0x19bc25c834f0046) (w 0x1d2431b8773005e 0xac08280210e5e 0x8c00b8009004a 0x18dc25c834f005e))) (q (q (w 0x9401581050cde 0x5e004872f0042 0x6600180a10009 0x4540224017802e) (w 0xd3c07389c901ca 0x1cbc31b866f0972 0x18dc3b985510042 0xc3a4872f020a)) (q (w 0x6400b80210012 0x6c005401793da 0x31400f8d948047 0x7e3b780e901d6) (w 0x5c19780030109 0x6e40114003936a 0x24ec3688eb322ee 0x239c12c88d911fe)))) (q (q (q (w 0x3445688e3169a 0x1d243c1869b15a6 0x27cc010866f0e5e 0x7c10a8227020a) (w 0x3940c58107008a 0x1b1401580030ede 0x6400380210012 0x204489400393da)) (q (w 0xcb43b98a5d074e 0x18dc39880030ea6 0x1407680210d36 0x223c0084009820a) (w 0x53c173400d923e 0x6540c8867304fe 0x144c42588d9120a 0x24dc49d81530862))) (q (q (w 0x47dc1d69281127e 0x2614037899d0b2a 0x1cc44fc896901a2 0x179c010869b0c6e) (w 0x244da805b020a 0x343b940118006 0x1d4c02d8011066e 0x8408286370e62)) (q (w 0x3b40018009136a 0x75c0234009800a 0xc0028969133a 0x1dcc48992550a76) (w 0x8431b8753065a 0x3b400181050e62 0x43c652400d800a 0x10405780bb001e)))))) (q (q (q (q (q (w 0x16c1cd8935069e 0x89c0768faf063e 0x1cc400280ab0ea6 0x15401081050c6e) (w 0x27cc00689b50eda 0x3a008c0030012 0x43c0c2812b0162 0x1ac1f1801104aa)) (q (w 0x344da80550eda 0x26055800913e6 0x1c1c00090c31745 0x2ffc6da85f30016) (w 0x419443e88d9149e 0xd9448f89150d46 0x1dcc47590bf06aa 0x19bc31b84830972))) (q (q (w 0x1cbc3c180030ea6 0xe9c004802100f6 0x25a2005c9b5020a 0x252006c04500ca) (w 0x10640098001002a 0xf9c36a853709ba 0x225c455882d1d3a 0x36d477e88631a66)) (q (w 0x1cbc00285c70bf2 0x45dc61d836506aa 0x1d4c004866f0f06 0x601086370006) (w 0x40fb853b0019 0x20bc46c8a6d120a 0x246c45a834f06ce 0x12e448f89151226)))) (q (q (q (w 0x19bc31b84830ee6 0xc3a98021020a 0x16c004872f0f06 0x14ec00140018016) (w 0xa4000c001010a 0x5fc1a7838e8017 0xc7c0888b81133a 0x744f9876d044e)) (q (w 0x9540058055020a 0x400480030042 0x5cc0bb90da8003 0x212004c0030042) (w 0xc2868001032e 0x22a400d88108003 0x137407d86d10bea 0xab46f3887d11b2))) (q (q (w 0x2d94135893f126e 0x142e383a71bee 0x13433787350f06 0x46742f3801d0d36) (w 0x8487b84312156 0x27da005c62b0006 0x2c010400d8002 0x2a1c031400b93e6)) (q (w 0xc286800513f2 0xdc00581048023 0x2e0068011136a 0x842ca80091071) (w 0x14e44f040098006 0x2672008c0070006 0x79c0ed89850012 0x840028011198e))))) (q (q (q (q (w 0x2724805880313e6 0xdc0358005010a 0x26005800d136a 0x343b18ef50009) (w 0x4044400b8012 0x46a403e40018012 0x188449b834f11b2 0x85418d839b14b2)) (q (w 0x1a6c31590ab19ba 0x1d8c02a80030ea6 0x843378009001a 0x4cac08289f30016) (w 0x1c005800d006e 0x1429c85d48013 0x4004800d0006 0x27ea001c03b0003))) (q (q (w 0x5442cd40058002 0x1b542e8825b0a9e 0x5e434f84291c5a 0x236c48288d102f6) (w 0x24b44978841169a 0x1e8c49889251256 0x13548ca85e70cde 0x27bc4f88b570eb2)) (q (w 0x4b44fa806513e6 0x276c0d680cb136a 0x4340a3862913f2 0x38c7c580f101ee) (w 0x389c01b83e313da 0xc02580051ca2 0x400a000c0070002 0x19a467140098096)))) (q (q (q (w 0x394400089ef0012 0x6001804b000a 0x3840c1882b1299 0x1c4f8803713e6) (w 0xe541178266800f 0x1640038cd103ea 0x5fc0b4814b0072 0x27e44ed800f0256)) (q (w 0x3c407b81170226 0xdc1f189ed1f16 0x389c00089f51ca2 0x71c001804b000a) (w 0x1d740c3804b1ca2 0x1dea000c003000a 0x143ae800102e2 0x14fc4b480030096))) (q (q (w 0x1d740c389da8003 0x4003c003000a 0x27bc0258e508003 0x600180050002) (w 0x3552004ce5113dd 0x113400080031d2a 0x240024001800e 0x272400080030096)) (q (w 0x12c5af80048003 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h42 h44 h64 h92 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u84 := (R (R (R Z4023 u20 20) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2722622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3308,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z920 84),Z4126,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1646,Z2588⟩,⟨⟨Z285,Z3596,Z285,Z285⟩,(R u21 Z1142 21),(R u37 Z1907 37),Z2790⟩,⟨⟨Z531,Z3827,Z531,Z531⟩,(R Z1340 u92 92),Z2064,(R u57 Z2924 57)⟩,⟨⟨Z702,Z3946,Z702,Z702⟩,Z1539,Z2382,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3330,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z968 84),Z4151,(R u84 Z968 84),(R u84 Z968 84)⟩,(R (R Z1759 u97 97) u106 106),Z2643⟩,⟨⟨(R Z349 u69 69),Z3663,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z1958,Z2814⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,(R Z1392 u92 92),Z2214,(R u121 Z2940 121)⟩,⟨⟨Z761,Z3972,Z761,Z761⟩,Z1557,Z2412,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1038 84),Z1808,(R Z2673 u20 20)⟩,⟨⟨(R u65 Z441 65),Z3752,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,(R u101 Z1998 101),(R Z2856 u117 117)⟩,⟨⟨(R Z612 u92 92),Z3895,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1470,(R u44 Z2242 44),(R u121 Z2977 121)⟩,⟨⟨Z792,Z4062,Z792,Z792⟩,Z1583,Z2432,Z3231⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3522,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u21 Z1083 21),Z1854,(R u84 Z2689 84)⟩,⟨⟨Z497,Z3784,Z497,Z497⟩,(R u121 Z1277 121),Z2043,Z2900⟩,⟨⟨Z654,Z3923,Z654,Z654⟩,Z1513,Z2343,(R u121 Z3028 121)⟩,⟨⟨Z816,Z4106,Z816,Z816⟩,Z1605,(R Z2486 u108 108),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z924 84),Z4133,(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1654 u92 92),Z2593⟩,⟨⟨(R Z296 u69 69),Z3616,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1154,(R u37 Z1913 37),Z2794⟩,⟨⟨Z539,Z3832,Z539,Z539⟩,Z1362,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z720,Z3952,Z720,Z720⟩,Z1543,Z2390,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3341,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z972 84),Z4163,(R u84 Z972 84),(R u84 Z972 84)⟩,Z1771,Z2647⟩,⟨⟨Z399,Z3690,Z399,Z399⟩,Z1197,(R u37 Z1969 37),(R Z2829 u53 53)⟩,⟨⟨Z559,Z3875,Z559,Z559⟩,Z1398,(R Z2219 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z773,Z3978,Z773,Z773⟩,Z1561,Z2416,Z3194⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R Z1814 u97 97),(R u84 Z2677 84)⟩,⟨⟨Z455,Z3757,Z455,Z455⟩,(R u84 Z1227 84),Z2019,Z2866⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3903,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u85 Z1487 85),Z2276,(R u57 Z3000 57)⟩,⟨⟨Z797,(R (R Z4068 u42 42) u106 106),Z797,Z797⟩,Z1587,(R u44 Z2436 44),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3545,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 Z1106 85),(R Z1868 u108 108),(R u84 Z2693 84)⟩,⟨⟨(R Z508 u106 106),Z3792,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1305,Z2048,Z2908⟩,⟨⟨(R Z666 u69 69),(R (R Z3929 u42 42) u106 106),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1517,(R Z2351 u42 42),(R u121 Z3038 121)⟩,⟨⟨Z820,Z4112,Z820,Z820⟩,Z1611,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3296⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z929,Z4139,Z929,Z929⟩,(R Z1658 u92 92),Z2616⟩,⟨⟨Z309,Z3620,Z309,Z309⟩,(R u85 Z1159 85),(R u101 Z1935 101),Z2799⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,Z1366,(R u44 Z2177 44),(R u121 Z2932 121)⟩,⟨⟨Z747,Z3958,Z747,Z747⟩,Z1547,Z2398,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z87,Z3412,Z87,Z87⟩,⟨(R u84 Z1016 84),Z4167,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1785,Z2652⟩,⟨⟨Z404,Z3716,Z404,Z404⟩,(R u84 Z1213 84),(R u37 Z1974 37),Z2840⟩,⟨⟨Z566,Z3879,Z566,Z566⟩,Z1406,(R u44 Z2228 44),(R u57 Z2948 57)⟩,⟨⟨Z780,Z4050,Z780,Z780⟩,Z1566,Z2421,Z3204⟩⟩,⟨⟨⟨Z139,Z3491,Z139,Z139⟩,(R u85 Z1066 85),(R u44 Z1820 44),Z2681⟩,⟨⟨Z471,Z3762,Z471,Z471⟩,(R u57 Z1242 57),Z2025,(R Z2883 u64 64)⟩,⟨⟨Z622,Z3909,Z622,Z622⟩,Z1501,(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨Z807,Z4072,Z807,Z807⟩,Z1592,(R Z2459 u64 64),Z3247⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3569,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u85 Z1112 85),(R u37 Z1875 37),Z2765⟩,⟨⟨Z515,Z3816,Z515,Z515⟩,Z1312,Z2052,(R u57 Z2914 57)⟩,⟨⟨Z678,Z3933,Z678,Z678⟩,Z1527,Z2369,Z3052⟩,⟨⟨Z824,(R (R Z4116 u42 42) u106 106),Z824,Z824⟩,(R Z1628 u64 64),Z2554,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,Z4145,Z956,Z956⟩,(R (R Z1734 u33 33) u42 42),Z2626⟩,⟨⟨Z334,Z3644,Z334,Z334⟩,(R u85 Z1169 85),(R u101 Z1939 101),Z2806⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,(R Z1388 u92 92),Z2188,(R u121 Z2936 121)⟩,⟨⟨Z753,Z3966,Z753,Z753⟩,Z1552,Z2404,Z3158⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u84 Z1031 84),Z1798,Z2659⟩,⟨⟨(R u1 Z411 1),Z3727,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R u101 Z1988 101),Z2850⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,Z1447,(R u44 Z2232 44),(R u57 Z2955 57)⟩,⟨⟨Z786,Z4056,Z786,Z786⟩,Z1573,Z2427,Z3208⟩⟩,⟨⟨⟨Z154,Z3505,Z154,Z154⟩,(R u21 Z1078 21),Z1845,Z2685⟩,⟨⟨Z486,Z3776,Z486,Z486⟩,(R u121 Z1265 121),Z2030,Z2888⟩,⟨⟨Z647,Z3915,Z647,Z647⟩,Z1507,Z2329,(R u57 Z3014 57)⟩,⟨⟨Z812,Z4078,Z812,Z812⟩,Z1598,(R Z2482 u108 108),Z3261⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3575,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u21 Z1132 21),(R u101 Z1895 101),Z2770⟩,⟨⟨Z524,Z3821,Z524,Z524⟩,(R Z1336 u92 92),Z2057,(R u57 Z2919 57)⟩,⟨⟨Z694,Z3939,Z694,Z694⟩,Z1533,(R Z2377 u106 106),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z901,(R (R Z4122 u42 42) u106 106),Z901,Z901⟩,(R Z1632 u64 64),Z2567,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3309,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z921 84),Z4129,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1648,Z2589⟩,⟨⟨Z287,Z3608,Z287,Z287⟩,(R u21 Z1143 21),(R u37 Z1908 37),Z2791⟩,⟨⟨Z532,Z3828,Z532,Z532⟩,Z1341,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z711,Z3949,Z711,Z711⟩,Z1540,Z2385,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3331,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z969 84),Z4152,(R u84 Z969 84),(R u84 Z969 84)⟩,(R (R Z1760 u97 97) u106 106),Z2644⟩,⟨⟨(R Z352 u69 69),Z3665,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1190,(R u37 Z1959 37),Z2815⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,Z1393,Z2215,(R u121 Z2941 121)⟩,⟨⟨Z763,Z3973,Z763,Z763⟩,Z1558,Z2413,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u84 Z1039 84) u92 92),Z1809,Z2674⟩,⟨⟨(R u65 Z443 65),Z3753,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,(R u101 Z2000 101),(R Z2858 u117 117)⟩,⟨⟨(R Z613 u108 108),Z3896,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u85 Z1475 85),(R u44 Z2243 44),(R u121 Z2979 121)⟩,⟨⟨Z793,Z4063,Z793,Z793⟩,Z1584,Z2433,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z176,Z3524,Z176,Z176⟩,(R u21 Z1085 21),(R Z1865 u108 108),Z2690⟩,⟨⟨Z499,Z3786,Z499,Z499⟩,(R u121 Z1280 121),Z2044,Z2901⟩,⟨⟨Z657,Z3924,Z657,Z657⟩,Z1514,Z2344,(R u121 Z3029 121)⟩,⟨⟨Z817,Z4107,Z817,Z817⟩,Z1606,(R Z2487 u108 108),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z925 84),Z4134,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1655 u92 92),Z2594⟩,⟨⟨(R Z297 u69 69),Z3617,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z2795⟩,⟨⟨Z541,Z3833,Z541,Z541⟩,Z1363,(R u121 Z2109 121),(R u57 Z2929 57)⟩,⟨⟨Z722,Z3953,Z722,Z722⟩,Z1544,Z2391,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z4164,Z980,Z980⟩,Z1773,Z2648⟩,⟨⟨Z400,Z3696,Z400,Z400⟩,Z1198,(R u37 Z1970 37),Z2837⟩,⟨⟨Z560,Z3876,Z560,Z560⟩,Z1400,(R Z2220 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z775,Z3979,Z775,Z775⟩,Z1562,Z2417,Z3199⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1817 u97 97),Z2678⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,Z1232,Z2021,Z2872⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3906,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u85 Z1488 85),(R u37 Z2278 37),(R u57 Z3001 57)⟩,⟨⟨Z804,Z4069,Z804,Z804⟩,Z1588,Z2437,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z180,Z3563,Z180,Z180⟩,(R u85 Z1107 85),(R Z1869 u108 108),Z2694⟩,⟨⟨(R Z510 u106 106),Z3793,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1309,Z2049,Z2909⟩,⟨⟨(R Z668 u69 69),Z3930,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1518,Z2358,(R u121 Z3039 121)⟩,⟨⟨Z821,Z4113,Z821,Z821⟩,Z1614,(R u121 Z2516 121),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3321,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u81 81),Z4140,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1712,Z2617⟩,⟨⟨(R Z323 u5 5),Z3632,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R Z2802 u117 117)⟩,⟨⟨Z545,Z3858,Z545,Z545⟩,Z1381,(R u44 Z2179 44),(R u121 Z2933 121)⟩,⟨⟨Z748,Z3959,Z748,Z748⟩,Z1549,Z2399,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,(R u84 Z1019 84),(R Z1787 u33 33),Z2653⟩,⟨⟨Z405,Z3719,Z405,Z405⟩,(R u84 Z1214 84),(R u101 Z1985 101),Z2841⟩,⟨⟨(R u44 Z569 44),Z3880,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1407,(R u44 Z2229 44),(R u57 Z2950 57)⟩,⟨⟨Z781,Z4053,Z781,Z781⟩,Z1569,Z2424,Z3205⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u44 Z1823 44),(R u84 Z2682 84)⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,(R u57 Z1245 57),Z2026,(R Z2884 u64 64)⟩,⟨⟨Z630,Z3910,Z630,Z630⟩,Z1503,(R u101 Z2313 101),(R u57 Z3011 57)⟩,⟨⟨Z808,Z4075,Z808,Z808⟩,Z1595,Z2465,Z3258⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3570,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1129,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2766⟩,⟨⟨Z518,Z3817,Z518,Z518⟩,Z1313,Z2054,(R u57 Z2915 57)⟩,⟨⟨Z681,Z3936,Z681,Z681⟩,Z1529,Z2370,(R Z3074 u64 64)⟩,⟨⟨Z825,(R (R Z4117 u42 42) u106 106),Z825,Z825⟩,(R Z1629 u64 64),Z2562,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z4146,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1750,Z2630⟩,⟨⟨Z335,Z3645,Z335,Z335⟩,(R u85 Z1170 85),(R u101 Z1940 101),Z2811⟩,⟨⟨Z550,Z3862,Z550,Z550⟩,(R Z1389 u92 92),Z2196,(R u121 Z2937 121)⟩,⟨⟨Z756,Z3969,Z756,Z756⟩,Z1553,Z2408,Z3178⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3439,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1034 84),Z1799,Z2661⟩,⟨⟨(R u65 Z434 65),Z3729,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u84 Z1219 84),(R u101 Z1995 101),Z2852⟩,⟨⟨Z592,Z3884,Z592,Z592⟩,(R u21 Z1449 21),(R u44 Z2233 44),(R u121 Z2973 121)⟩,⟨⟨Z787,Z4057,Z787,Z787⟩,Z1574,Z2428,Z3209⟩⟩,⟨⟨⟨Z172,Z3517,Z172,Z172⟩,(R u21 Z1079 21),Z1848,(R u84 Z2686 84)⟩,⟨⟨Z488,Z3778,Z488,Z488⟩,(R u121 Z1268 121),Z2031,Z2893⟩,⟨⟨Z648,Z3917,Z648,Z648⟩,Z1510,Z2332,(R u57 Z3015 57)⟩,⟨⟨Z813,(R (R Z4103 u42 42) u106 106),Z813,Z813⟩,Z1599,(R Z2483 u108 108),Z3262⟩⟩,⟨⟨⟨Z189,Z3578,Z189,Z189⟩,(R u21 Z1133 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,(R Z1337 u92 92),Z2059,(R u57 Z2921 57)⟩,⟨⟨Z697,Z3940,Z697,Z697⟩,Z1536,(R Z2378 u106 106),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z903,(R (R Z4123 u42 42) u106 106),Z903,Z903⟩,Z1635,Z2579,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z922 84),Z4130,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1652,Z2590⟩,⟨⟨Z288,Z3614,Z288,Z288⟩,(R u21 Z1144 21),(R u37 Z1910 37),Z2792⟩,⟨⟨Z534,Z3829,Z534,Z534⟩,Z1349,(R (R Z2086 u33 33) u42 42),(R u57 Z2926 57)⟩,⟨⟨Z718,(R (R Z3950 u42 42) u106 106),Z718,Z718⟩,Z1541,Z2388,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z970 84),Z4153,(R u84 Z970 84),(R u84 Z970 84)⟩,(R (R Z1763 u97 97) u106 106),Z2645⟩,⟨⟨Z374,Z3668,Z374,Z374⟩,Z1191,(R u37 Z1960 37),Z2823⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,Z1395,(R Z2217 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,Z1559,Z2414,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u84 Z1040 84) u92 92),Z1811,Z2675⟩,⟨⟨(R u65 Z446 65),Z3755,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u84 Z1225 84),Z2009,Z2859⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3897,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u85 Z1481 85),(R u44 (R Z2245 u42 42) 44),(R u121 Z2981 121)⟩,⟨⟨Z794,Z4064,Z794,Z794⟩,Z1585,Z2434,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3525,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u85 Z1103 85),(R Z1866 u108 108),(R u84 Z2691 84)⟩,⟨⟨Z502,Z3787,Z502,Z502⟩,Z1288,Z2045,Z2906⟩,⟨⟨Z660,Z3925,Z660,Z660⟩,Z1515,Z2345,(R u121 Z3036 121)⟩,⟨⟨Z818,Z4110,Z818,Z818⟩,Z1607,Z2488,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4137,Z926,Z926⟩,Z1656,Z2601⟩,⟨⟨(R Z298 u69 69),Z3618,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z2796⟩,⟨⟨Z542,Z3835,Z542,Z542⟩,Z1364,Z2170,(R u121 Z2930 121)⟩,⟨⟨Z723,Z3954,Z723,Z723⟩,Z1545,Z2392,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z4165,Z982,Z982⟩,Z1782,Z2649⟩,⟨⟨Z401,Z3701,Z401,Z401⟩,Z1202,(R u37 Z1971 37),Z2838⟩,⟨⟨Z564,Z3877,Z564,Z564⟩,Z1401,(R Z2221 u108 108),Z2946⟩,⟨⟨Z777,Z3980,Z777,Z777⟩,Z1563,Z2418,Z3200⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),Z1818,Z2679⟩,⟨⟨Z462,Z3759,Z462,Z462⟩,Z1235,Z2022,(R Z2880 u64 64)⟩,⟨⟨Z618,(R (R Z3907 u42 42) u106 106),Z618,Z618⟩,Z1496,(R u37 Z2287 37),(R u57 Z3002 57)⟩,⟨⟨Z805,Z4070,Z805,Z805⟩,Z1589,(R u44 Z2446 44),Z3245⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3564,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u85 Z1109 85),(R Z1870 u108 108),Z2753⟩,⟨⟨(R Z511 u106 106),Z3797,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1310,Z2050,Z2910⟩,⟨⟨Z671,Z3931,Z671,Z671⟩,Z1519,Z2359,(R u121 Z3040 121)⟩,⟨⟨Z822,(R (R Z4114 u42 42) u106 106),Z822,Z822⟩,Z1617,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z4141,Z936,Z936⟩,Z1724,Z2618⟩,⟨⟨(R Z326 u5 5),Z3639,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),(R u101 Z1937 101),(R Z2803 u117 117)⟩,⟨⟨Z546,Z3859,Z546,Z546⟩,Z1384,Z2181,(R u121 Z2934 121)⟩,⟨⟨Z749,Z3960,Z749,Z749⟩,Z1550,Z2401,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3428,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u84 Z1022 84),Z1796,Z2655⟩,⟨⟨Z406,Z3725,Z406,Z406⟩,(R u84 Z1215 84),(R u101 Z1986 101),Z2842⟩,⟨⟨(R u44 Z574 44),Z3881,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1410,(R u44 Z2230 44),(R u57 Z2951 57)⟩,⟨⟨Z783,(R (R Z4054 u42 42) u106 106),Z783,Z783⟩,Z1571,Z2425,Z3206⟩⟩,⟨⟨⟨Z146,Z3500,Z146,Z146⟩,Z1076,(R u44 Z1829 44),(R u84 Z2683 84)⟩,⟨⟨Z476,Z3774,Z476,Z476⟩,(R u57 Z1248 57),Z2028,(R Z2885 u64 64)⟩,⟨⟨(R Z643 u5 5),Z3911,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1504,(R u101 Z2317 101),(R u57 Z3012 57)⟩,⟨⟨Z809,Z4076,Z809,Z809⟩,Z1596,Z2469,Z3259⟩⟩,⟨⟨⟨Z185,Z3572,Z185,Z185⟩,(R u21 Z1130 21),(R u101 Z1889 101),Z2767⟩,⟨⟨Z520,Z3818,Z520,Z520⟩,Z1314,Z2055,(R u57 Z2916 57)⟩,⟨⟨Z684,Z3937,Z684,Z684⟩,Z1530,Z2371,(R Z3099 u108 108)⟩,⟨⟨Z827,(R (R Z4120 u42 42) u106 106),Z827,Z827⟩,(R Z1630 u64 64),Z2563,Z3302⟩⟩⟩,⟨⟨⟨⟨Z61,Z3327,Z61,Z61⟩,⟨(R (R Z959 u17 17) u20 20),Z4147,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1751,Z2641⟩,⟨⟨(R Z347 u69 69),Z3649,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1941 101),Z2812⟩,⟨⟨Z551,Z3863,Z551,Z551⟩,(R Z1390 u92 92),Z2207,(R u121 Z2938 121)⟩,⟨⟨Z757,(R (R Z3970 u42 42) u106 106),Z757,Z757⟩,Z1554,Z2409,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3441,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u84 Z1036 84) u92 92),Z1800,Z2664⟩,⟨⟨(R u65 Z437 65),Z3732,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1220 84),(R u101 Z1996 101),(R Z2853 u117 117)⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,(R u21 Z1452 21),(R u44 Z2240 44),(R u121 Z2974 121)⟩,⟨⟨Z789,Z4058,Z789,Z789⟩,Z1580,Z2430,Z3210⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3519,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u21 Z1080 21),Z1850,Z2687⟩,⟨⟨Z491,Z3780,Z491,Z491⟩,(R u121 Z1271 121),Z2033,Z2894⟩,⟨⟨Z650,Z3918,Z650,Z650⟩,Z1511,Z2333,(R u121 Z3026 121)⟩,⟨⟨Z814,Z4104,Z814,Z814⟩,Z1600,(R Z2484 u108 108),Z3263⟩⟩,⟨⟨⟨Z258,Z3579,Z258,Z258⟩,(R u21 Z1140 21),Z1905,(R Z2776 u53 53)⟩,⟨⟨Z529,Z3825,Z529,Z529⟩,(R Z1338 u92 92),Z2060,(R u57 Z2922 57)⟩,⟨⟨Z698,Z3944,Z698,Z698⟩,Z1537,(R Z2380 u106 106),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z4124,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1640,Z2580,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3311,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u84 Z923 84),Z4131,(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1653 u92 92),Z2591⟩,⟨⟨Z291,Z3615,Z291,Z291⟩,(R u21 Z1145 21),(R u37 Z1911 37),Z2793⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,Z1358,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z719,Z3951,Z719,Z719⟩,Z1542,Z2389,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z971 84),Z4162,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1765,Z2646⟩,⟨⟨Z388,Z3670,Z388,Z388⟩,Z1192,(R u37 Z1961 37),Z2824⟩,⟨⟨Z558,Z3874,Z558,Z558⟩,Z1397,(R Z2218 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z772,Z3977,Z772,Z772⟩,Z1560,Z2415,Z3193⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u84 Z1041 84) u92 92),(R Z1813 u97 97),Z2676⟩,⟨⟨(R u65 Z447 65),Z3756,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u84 Z1226 84),Z2011,Z2863⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3902,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u85 Z1482 85),(R u44 (R Z2247 u42 42) 44),Z2999⟩,⟨⟨Z796,Z4067,Z796,Z796⟩,Z1586,Z2435,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z178,Z3540,Z178,Z178⟩,(R u85 Z1104 85),Z1867,(R u84 Z2692 84)⟩,⟨⟨(R Z507 u106 106),Z3789,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1302,Z2046,Z2907⟩,⟨⟨(R Z665 u69 69),Z3928,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1516,Z2349,(R u121 Z3037 121)⟩,⟨⟨Z819,Z4111,Z819,Z819⟩,Z1608,(R u57 Z2490 57),Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3318,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z927,Z4138,Z927,Z927⟩,(R Z1657 u92 92),Z2615⟩,⟨⟨Z308,Z3619,Z308,Z308⟩,(R u85 Z1158 85),(R u101 Z1934 101),Z2797⟩,⟨⟨Z543,Z3837,Z543,Z543⟩,Z1365,(R u44 Z2175 44),(R u121 Z2931 121)⟩,⟨⟨Z724,Z3957,Z724,Z724⟩,Z1546,Z2394,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),Z4166,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1784,Z2650⟩,⟨⟨Z402,Z3703,Z402,Z402⟩,(R Z1205 u20 20),(R u37 Z1972 37),Z2839⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,Z1404,Z2222,(R u57 Z2947 57)⟩,⟨⟨Z779,(R (R Z4039 u42 42) u106 106),Z779,Z779⟩,Z1565,Z2420,Z3202⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),Z1819,(R u84 Z2680 84)⟩,⟨⟨Z465,Z3761,Z465,Z465⟩,(R u57 Z1239 57),Z2023,(R Z2881 u64 64)⟩,⟨⟨Z621,Z3908,Z621,Z621⟩,Z1500,(R u37 Z2291 37),(R u57 Z3003 57)⟩,⟨⟨Z806,Z4071,Z806,Z806⟩,Z1591,(R u44 Z2448 44),Z3246⟩⟩,⟨⟨⟨Z182,Z3566,Z182,Z182⟩,(R u85 Z1111 85),(R u37 Z1873 37),Z2764⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,Z1311,Z2051,Z2911⟩,⟨⟨Z677,Z3932,Z677,Z677⟩,Z1520,Z2365,(R u121 Z3041 121)⟩,⟨⟨Z823,(R (R Z4115 u42 42) u106 106),Z823,Z823⟩,Z1627,Z2541,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3323,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,Z4144,Z954,Z954⟩,Z1728,Z2619⟩,⟨⟨Z331,Z3641,Z331,Z331⟩,(R u85 Z1168 85),(R u101 Z1938 101),(R Z2804 u117 117)⟩,⟨⟨Z547,Z3860,Z547,Z547⟩,Z1385,Z2185,(R u121 Z2935 121)⟩,⟨⟨Z751,Z3965,Z751,Z751⟩,Z1551,Z2402,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u84 Z1025 84),Z1797,Z2658⟩,⟨⟨(R u1 Z408 1),Z3726,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u101 Z1987 101),Z2849⟩,⟨⟨(R u44 Z578 44),Z3882,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1413,(R u44 Z2231 44),(R u57 Z2953 57)⟩,⟨⟨Z785,Z4055,Z785,Z785⟩,Z1572,Z2426,Z3207⟩⟩,⟨⟨⟨Z152,Z3501,Z152,Z152⟩,(R u21 Z1077 21),(R u44 Z1835 44),Z2684⟩,⟨⟨(R Z481 u42 42),Z3775,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 Z1251 57),Z2029,Z2886⟩,⟨⟨Z645,Z3914,Z645,Z645⟩,Z1506,Z2325,(R u57 Z3013 57)⟩,⟨⟨Z810,Z4077,Z810,Z810⟩,Z1597,Z2471,Z3260⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3574,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u21 Z1131 21),(R u101 Z1891 101),Z2768⟩,⟨⟨Z522,Z3820,Z522,Z522⟩,(R Z1335 u92 92),Z2056,(R u57 Z2918 57)⟩,⟨⟨Z687,Z3938,Z687,Z687⟩,Z1532,Z2375,(R Z3100 u92 92)⟩,⟨⟨Z883,(R (R Z4121 u42 42) u106 106),Z883,Z883⟩,(R Z1631 u64 64),Z2565,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z967 84),Z4150,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1754,Z2642⟩,⟨⟨(R Z348 u69 69),Z3661,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1180,Z1957,Z2813⟩,⟨⟨Z554,Z3864,Z554,Z554⟩,(R Z1391 u92 92),Z2211,(R u121 Z2939 121)⟩,⟨⟨Z760,Z3971,Z760,Z760⟩,Z1556,Z2411,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3445,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u84 Z1037 84) u92 92),Z1801,(R Z2672 u20 20)⟩,⟨⟨(R u65 Z440 65),Z3742,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u84 Z1221 84),(R u101 Z1997 101),(R Z2855 u117 117)⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,(R u21 Z1456 21),(R u44 Z2241 44),(R u121 Z2976 121)⟩,⟨⟨Z791,Z4061,Z791,Z791⟩,Z1582,Z2431,Z3211⟩⟩,⟨⟨⟨Z174,Z3521,Z174,Z174⟩,(R u21 Z1081 21),Z1851,(R u84 Z2688 84)⟩,⟨⟨Z496,Z3783,Z496,Z496⟩,(R u121 Z1274 121),Z2042,Z2897⟩,⟨⟨Z651,Z3919,Z651,Z651⟩,Z1512,Z2339,(R u121 Z3027 121)⟩,⟨⟨Z815,Z4105,Z815,Z815⟩,Z1603,Z2485,Z3291⟩⟩,⟨⟨⟨Z284,Z3591,Z284,Z284⟩,(R u21 Z1141 21),(R u37 Z1906 37),(R Z2777 u53 53)⟩,⟨⟨Z530,Z3826,Z530,Z530⟩,Z1339,Z2061,(R u57 Z2923 57)⟩,⟨⟨Z700,Z3945,Z700,Z700⟩,Z1538,(R Z2381 u106 106),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z4125,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1642,Z2586,Z3307⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
