import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (lf 106113677893785) (lf 106115691389105) (lf 1958123)) (node (node (lf 92919001325701) (lf 10469859356) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289417) (lf 7315628109) (lf 7986798647)) (node (node (lf 17044108140551) (lf 11275108392) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446953) (lf 8120967241) (lf 3424537)) (node (node (lf 981886983952621714) (lf 16107724912) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 141302345490593) (lf 3342667))) (node (node (node (lf 2483101701) (lf 9664102416) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 1597507) (lf 69826572574767)) (node (node (lf 17043571204103) (lf 123155906297886) (lf 17043571204103) (lf 17043571204103)) (lf 1532067) (lf 7449731087) (lf 2089087)) (node (node (lf 100615985504407) (lf 15435874356) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 68725718605853) (lf 3309863)) (node (node (lf 8117414157133615890572) (lf 17046683720) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105565801365676) (lf 13134550210374361710628) (lf 3490145))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 56629748359175) (lf 62129856913457)) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 44535388905489) (lf 141304358904001)) (node (node (lf 2214797333) (lf 15772074038) (lf 2214797333) (lf 2214797333)) (lf 1387137825643986964) (lf 69825498701903) (lf 3424565)) (node (node (lf 8191075032088930599054) (lf 15033401440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823216672815) (lf 1908841) (lf 3260777))) (node (node (node (lf 7305658333200028598407) (lf 10201563160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707362447522) (lf 12175328519692063703106) (lf 974931)) (node (node (lf 29139004465171) (lf 16107044899) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1810629) (lf 3457285)) (node (node (lf 17044376608787) (lf 12885917760) (lf 17044376608787) (lf 17044376608787)) (lf 104465886920854) (lf 140202833862815) (lf 3375425)) (node (node (lf 35736342700049) (lf 983147) (lf 35736342700049) (lf 35736342700049)) (lf 140200551833775) (lf 57731139051561) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 141300197744801) (lf 68727060930605)) (node (node (lf 1155085) (lf 10469998620) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 14832771277) (lf 8523849851)) (node (node (lf 30238650327059) (lf 131952670539816) (lf 30238650327059) (lf 30238650327059)) (lf 91882494649641645491191824) (lf 1549291054145536024) (lf 3490077)) (node (node (lf 51131384569883) (lf 1597564) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 1013431976714698912) (lf 3277139))) (node (node (node (lf 4630683653) (lf 9664266256) (lf 4630683653) (lf 4630683653)) (lf 55528894308389) (lf 811075) (lf 110621361574202983892762670)) (node (node (lf 113809185431687) (lf 15771877406) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 16040730831) (lf 14093884496544902529086)) (node (node (lf 118209782161559) (lf 983092) (lf 118209782161559) (lf 118209782161559)) (lf 7084346957107568115856) (lf 12839366271999406604316) (lf 3457321)) (node (node (lf 34636696870935) (lf 14362173526) (lf 34636696870935) (lf 34636696870935)) (lf 35738356244511) (lf 108203214782563847118798918) (lf 3342691))) (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 127008023044231) (lf 13577312604388730732592)) (node (node (lf 7674638256168252833928) (lf 589859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449485359) (lf 62128917192721) (lf 141304291655872)) (node (node (lf 84122774184073) (lf 139650191573046) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680295) (lf 69825364418639) (lf 3359031)) (node (node (lf 18144022470681) (lf 1925220) (lf 18144022470681) (lf 18144022470681)) (lf 96114251522628260181950494) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 10940022812) (lf 40134925950983) (lf 40134925950983)) (lf 26940786663461) (lf 1925325) (lf 1007667)) (node (node (lf 10182728842672787832836) (lf 1015843) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1450033) (lf 103367511432038389123694614) (lf 3383707)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 140202699579599) (lf 3506497)) (node (node (lf 87046201075363972919820312) (lf 17046683755) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 9371810785588751483038) (lf 66527500509225) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 106115288670369) (lf 110016382146554406048989228)) (node (node (lf 9887797121271134789636) (lf 92369580261406) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 368675) (lf 15906611405) (lf 8523833403)) (node (node (lf 47830836371463) (lf 12214255668) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607919) (lf 6376087635) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 15033172040) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311901) (lf 6913040483) (lf 3178845))) (node (node (node (lf 11074084997) (lf 15771762704) (lf 11074084997) (lf 11074084997)) (lf 88255274378863047984037892) (lf 55530505183301) (lf 140203907735727)) (node (node (lf 927837190414786694) (lf 139648580960286) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 13893165199) (lf 141304358756543)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 3691421747) (lf 14832853149) (lf 3244331)) (node (node (lf 86441664369572614550798350) (lf 14362312790) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 69823350956087) (lf 131407277777095) (lf 3457381))) (node (node (node (lf 10134560903) (lf 117657945423896) (lf 10134560903) (lf 10134560903)) (lf 88859811120685952352403462) (lf 1035945575395639430) (lf 9445818464107210014928)) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243471) (lf 123709085556881) (lf 3195139)) (node (node (lf 101715094446217) (lf 117660629778496) (lf 101715094446217) (lf 101715094446217)) (lf 11437512780695877238806) (lf 123710025195735) (lf 3506487)) (node (node (lf 35736342749209) (lf 17046683748) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372703) (lf 66527500755017) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331929608) (lf 1794243) (lf 8523817079)) (node (node (lf 86321931657349) (lf 11274715176) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 14899929238) (lf 3522833)) (node (node (lf 120407060603027) (lf 819267) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 9371954918371161129118) (lf 3293509)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 15638249640) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (lf 417827) (lf 9445602264933595545760) (lf 1957999)) (node (node (lf 112710479126669) (lf 10603749406) (lf 112710479126669) (lf 112710479126669)) (lf 1925293) (lf 7449747535) (lf 1711436586065690716)) (node (node (lf 87421443301523) (lf 589876) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 14967070875) (lf 3309861)) (node (node (lf 6936696433977169445004) (lf 1925192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 59930430971941) (lf 3318163))) (node (node (node (lf 11074183301) (lf 139647641436176) (lf 11074183301) (lf 11074183301)) (lf 92370051022980) (lf 112163408068740) (lf 9372022478413690945710)) (node (node (lf 82208726765350394861289480) (lf 1335348) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992677) (lf 8781650092566125265038) (lf 140754602934462)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 14832738461) (lf 3457327)) (node (node (lf 105014032031895) (lf 15033262176) (lf 105014032031895) (lf 105014032031895)) (lf 34638576148511) (lf 130857454854342) (lf 3424615))) (node (node (node (lf 13355835527) (lf 10201423896) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 5436416069) (lf 9445818464106941382832)) (node (node (lf 84672462880915) (lf 15436374118) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 1080978823360118928) (lf 3293443)) (node (node (lf 828746454143238280) (lf 12885778496) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552431766) (lf 140202833862871) (lf 3522875)) (node (node (lf 35736342732825) (lf 15436021862) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 62129454227529) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289447) (lf 6241787981) (lf 8523800679)) (node (node (lf 702645114753925252) (lf 13087604776) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695672361) (lf 8120967255) (lf 3178773)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325083) (lf 6510338081) (lf 3195211)) (node (lf 106113677910161) (lf 1441187619047604256) (lf 909419) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 141300197744825) (lf 1941613)) (node (node (lf 92919001391241) (lf 15771861020) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 7315496973) (lf 7986667575)) (node (node (lf 30238650343447) (lf 126455112319016) (lf 30238650343447) (lf 30238650343447)) (lf 62125695639569) (lf 6510157849) (lf 3490073)) (node (node (lf 1286173) (lf 983107) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 141302345474257) (lf 3391821))) (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 565315) (lf 69826438291535)) (node (node (lf 25840603766799) (lf 10604019742) (lf 25840603766799) (lf 25840603766799)) (lf 1925307) (lf 100949364644900102929432590) (lf 69827243663455)) (node (node (lf 118208171548823) (lf 876596) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 68725987057741) (lf 3375401)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 103916332482716) (lf 13134568226422339960868) (lf 3514795))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 30239321546759) (lf 56630151012359) (lf 13577312605488510992464)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488437388) (lf 62128917192777) (lf 141304358772929)) (node (node (lf 2214797321) (lf 131953610063926) (lf 2214797321) (lf 2214797321)) (lf 11363464594523139899412) (lf 69825498701855) (lf 3473717)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 62129454243941) (lf 3178861))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 1695949) (lf 974899)) (node (node (lf 29139004497941) (lf 16107462768) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 14765555860) (lf 3482023)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 140202699612375) (lf 3408193)) (node (node (lf 53330676293657) (lf 1925240) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 66528037642313) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 141300197728441) (lf 68726792429645)) (node (node (lf 15944059559941) (lf 139648446742556) (lf 15944059559941) (lf 15944059559941)) (lf 8560118009301034123400) (lf 15906513101) (lf 8389615707)) (node (node (lf 47830836371475) (lf 11275272232) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 1794139) (lf 3522845)) (node (node (lf 51129505521685) (lf 17046683715) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311925) (lf 1153045214564941984) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 117657408552976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528088969221) (lf 1614019) (lf 140203907735783)) (node (node (lf 96217938927759) (lf 131951999451166) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 14027448463) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 1015860) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320616) (lf 105181121531399715726917660) (lf 3522857)) (node (node (lf 52228882915351) (lf 15772336214) (lf 52228882915351) (lf 52228882915351)) (lf 69823350956091) (lf 108203214782563847118798886) (lf 3375461))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 1035945575865442498) (lf 132507191877809)) (node (node (lf 1204243) (lf 1335368) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 132506252353743) (lf 141303352131776)) (node (node (lf 88520954929289) (lf 12885450816) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579116744491030) (lf 69825364418591) (lf 3408183)) (node (node (lf 18144022470673) (lf 16107044964) (lf 18144022470673) (lf 18144022470673)) (lf 106115691405495) (lf 66528037642343) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 92369446043676) (lf 40133852209157) (lf 40133852209157)) (lf 10920688686960707141640) (lf 1695939) (lf 811059)) (node (node (lf 86321931657363) (lf 1335420) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 122609976533143) (lf 3522823)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 105565532897448) (lf 122609976598687) (lf 3522881)) (node (node (lf 88521357631641) (lf 17047576702) (lf 88521357631641) (lf 88521357631641)) (lf 9371806279240076607646) (lf 108807456308923179341512744) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 141300197695665) (lf 132507057627309)) (node (node (lf 86321394720901) (lf 10603626526) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 1695823) (lf 8255135803)) (node (node (lf 47832447049751) (lf 12885426228) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849681) (lf 6376087579) (lf 3211553)) (node (node (lf 85837127663781805736230924) (lf 819272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 106993846205060452603936802) (lf 3277149))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 55530236715013) (lf 140203773452495)) (node (node (lf 927837191354310790) (lf 11274616867) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 16040845519) (lf 140203773386943)) (node (node (lf 118208171532423) (lf 13087719478) (lf 118208171532423) (lf 118208171532423)) (lf 3959857203) (lf 15101305037) (lf 3260715)) (node (node (lf 86441664369572614550765582) (lf 139652339056726) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356146207) (lf 131407277777063) (lf 3539301))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 4899528773) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 132505178579089) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 123158187999296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437512784544503480342) (lf 140202833862875) (lf 3522871)) (node (node (lf 35736342749201) (lf 15435915366) (lf 35736342749201) (lf 35736342749201)) (lf 140200686117047) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 10469531676) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 1925339) (lf 8121147495)) (node (node (lf 10537345173) (lf 100066832859176) (lf 10537345173) (lf 10537345173)) (lf 62126769446959) (lf 14430027926) (lf 3358995)) (node (node (lf 120409073885339) (lf 1597540) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 3342661)) (node (node (lf 88521357598865) (lf 1015928) (lf 88521357598865) (lf 88521357598865)) (lf 1441187619047702576) (lf 16108036264) (lf 3506553)))) (node (node (node (node (lf 873787397950718084) (lf 86871082516496) (lf 873787397950718084) (lf 873787397950718084)) (lf 811043) (lf 9445602264933595480224) (lf 69826572574823)) (node (node (lf 112711552868493) (lf 13087522846) (lf 112711552868493) (lf 112711552868493)) (lf 1433763) (lf 6375989319) (lf 1711436586065690684)) (node (node (lf 100615582834835) (lf 14362001460) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 122060556427418) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 16107044936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95507501207548606221221916) (lf 59930162274341) (lf 3342687))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (lf 94569074278532) (lf 1630279) (lf 1974385)) (node (node (lf 82209907356971112272592904) (lf 12214255651) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11611185293) (lf 1712209) (lf 1153061708313116862)) (node (node (lf 7896026205551422750854) (lf 12214632502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661720085) (lf 1826911) (lf 3178801)) (node (node (lf 122608365592731) (lf 15772418144) (lf 122608365592731) (lf 122608365592731)) (lf 69823216705591) (lf 130857454854310) (lf 3457383))) (node (node (node (lf 11208417415) (lf 15771828248) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 4899512329) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 1925155) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 5839151123) (lf 3326211)) (node (node (lf 828750302635278472) (lf 15772155968) (lf 828750302635278472) (lf 828750302635278472)) (lf 104465954168998) (lf 123710025162911) (lf 3178813)) (node (node (lf 35736342732817) (lf 15436054630) (lf 35736342732817) (lf 35736342732817)) (lf 105015911309471) (lf 62129454227497) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (lf 101716168335497) (lf 7315529805) (lf 8523800663)) (node (node (lf 1237015) (lf 11274879016) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 8120885321) (lf 3293461)) (node (node (lf 981871590655615122) (lf 1597547) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 12986944728738600452128) (lf 3244363)) (node (lf 123705863954577) (lf 1441187618913386528) (lf 876643) (lf 3375485))))) (node (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 106115691323553) (lf 68727060930661)) (node (node (lf 684626317392527492) (lf 131951865233436) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034123428) (lf 100344827939109294114897932) (lf 8121147497)) (node (node (lf 30238247673863) (lf 11275165736) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446929) (lf 8120967193) (lf 3522841)) (node (node (lf 51129237069845) (lf 1597560) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860061) (lf 141302345474209) (lf 3457359))) (node (node (node (lf 1409392645) (lf 9664225296) (lf 1409392645) (lf 1409392645)) (lf 55528357437477) (lf 581699) (lf 69826438291503)) (node (node (lf 43432789811215) (lf 126454441230366) (lf 43432789811215) (lf 43432789811215)) (lf 1053944579064430754) (lf 14027448519) (lf 69826975227999)) (node (node (lf 100615582834823) (lf 1925172) (lf 100615582834823) (lf 100615582834823)) (lf 132503030800529) (lf 68725987057693) (lf 3408169)) (node (node (lf 52229017165851) (lf 14362116182) (lf 52229017165851) (lf 52229017165851)) (lf 1564735) (lf 1892455) (lf 3195235))) (node (node (node (lf 1543626759) (lf 10200973336) (lf 1543626759) (lf 1543626759)) (lf 56628540153895) (lf 127008023109831) (lf 13577312605488510992432)) (node (node (lf 7674638256168252850316) (lf 1335363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 53331750363153) (lf 141303419248833)) (node (node (lf 10330320810210796666888) (lf 12214796342) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 69825364451415) (lf 3506485)) (node (node (lf 8191210140627843072142) (lf 15435874404) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823216607263) (lf 66527500755045) (lf 3244397))) (node (node (node (lf 40133315338247) (lf 86871887822876) (lf 40133315338247) (lf 40133315338247)) (lf 8486322024707295297670) (lf 1679555) (lf 1007715)) (node (node (lf 29138736029701) (lf 983075) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 1761367) (lf 3514795)) (node (node (lf 50029859676187) (lf 589891) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 122610245099679) (lf 3440961)) (node (node (lf 53330676293649) (lf 1015915) (lf 53330676293649) (lf 53330676293649)) (lf 7084410014100092207262) (lf 66528037642281) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 106115557105825) (lf 68726792429613)) (node (node (lf 24740957921293) (lf 10603487262) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034107016) (lf 15906480325) (lf 8389615675)) (node (node (lf 47832446984211) (lf 11275305000) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 6376104027) (lf 3359007)) (node (node (lf 51131384602653) (lf 17047249022) (lf 51131384602653) (lf 51131384602653)) (lf 35738221912093) (lf 1153045214564843680) (lf 3178841))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 1630403) (lf 132507192058031)) (node (node (lf 113810124972175) (lf 10604183582) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 14966972615) (lf 14093884496544365527102)) (node (node (lf 118208171532435) (lf 17046683700) (lf 118208171532435) (lf 118208171532435)) (lf 8855234388183685070992) (lf 15101305051) (lf 3162411)) (node (node (lf 86440483642843358226989070) (lf 131955757547606) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738356211759) (lf 108203214755541699262988326) (lf 3391845))) (node (node (node (lf 79187223900077411688054791) (lf 13087473688) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88858040197222780681601030) (lf 963883583311200390) (lf 141303419314353)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 3154436111) (lf 123709085573265) (lf 3162371)) (node (node (lf 101715631349911) (lf 13087801408) (lf 101715631349911) (lf 101715631349911)) (lf 11437512784544503578662) (lf 69825364353055) (lf 3424567)) (node (node (lf 35736342749213) (lf 983140) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117051) (lf 62129454243913) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 10469408796) (lf 40134925950981) (lf 40134925950981)) (lf 10920940892388331929636) (lf 1794255) (lf 679987)) (node (node (lf 10268876947) (lf 17046683683) (lf 10268876947) (lf 10268876947)) (lf 26941189333009) (lf 14899929286) (lf 3178765)) (node (node (lf 120407194837147) (lf 15033172035) (lf 120407194837147) (lf 120407194837147)) (lf 105565532897432) (lf 140202699579551) (lf 3547567)) (node (node (lf 88521357631633) (lf 16107110512) (lf 88521357631633) (lf 88521357631633)) (lf 1581121) (lf 132506789404841) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 303139) (lf 7121298999747529801888) (lf 131957302051020)) (node (node (lf 95117487743109) (lf 100066161770526) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 5436465223) (lf 68727732019293)) (node (node (lf 47832446984199) (lf 548916) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766697) (lf 14967087323) (lf 3178789)) (node (node (lf 103914654638235) (lf 15435874376) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810925) (lf 59930430972003) (lf 3342685))) (node (node (node (lf 11074117765) (lf 9664659472) (lf 11074117765) (lf 11074117765)) (lf 94569275629730) (lf 11953832472922519257092) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 11275624488) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 14966972559) (lf 140754603065566)) (node (node (lf 118209782210711) (lf 12214403126) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 15101304989) (lf 3309867)) (node (node (lf 88521357615255) (lf 15033204832) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956079) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 13355786375) (lf 10201366552) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 40136939708425) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 1335396) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122137102) (lf 132506252353681) (lf 3252619)) (node (node (lf 720660063086346376) (lf 12885721152) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015777091735) (lf 123710025195679) (lf 3391803)) (node (node (lf 53328528793617) (lf 15772467302) (lf 53328528793617) (lf 53328528793617)) (lf 106115691307167) (lf 57731273269289) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222823) (lf 1053962173398220994) (lf 8121147479)) (node (node (lf 10268876933) (lf 105564391079976) (lf 10268876933) (lf 10268876933)) (lf 35737416605737) (lf 122060220711062) (lf 3490067)) (node (node (lf 102815008776339) (lf 15435874371) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 1843297) (lf 3490121)) (node (node (lf 106113677910169) (lf 17046683768) (lf 106113677910169) (lf 106113677910169)) (lf 1441187619047702560) (lf 1925227) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (lf 1351843) (lf 9445602264933327044768) (lf 62129856897103)) (node (node (lf 95118293049477) (lf 10603790366) (lf 95118293049477) (lf 95118293049477)) (lf 1532079) (lf 7449731143) (lf 1711436586065559612)) (node (node (lf 118207768879251) (lf 15033172020) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 1810525) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 983112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 13134568226422340206660) (lf 3375457))) (node (node (node (lf 13221798021) (lf 86871619387416) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 56630151028807) (lf 62129856946281)) (node (node (lf 82209907429036952849072136) (lf 12215148598) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218149) (lf 53331750412361) (lf 140203706269886)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 69825498701915) (lf 3375413)) (node (node (lf 122606218043535) (lf 131956428636256) (lf 122606218043535) (lf 122606218043535)) (lf 69823216705567) (lf 127558852591782) (lf 3178857))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 99135754491495030974873608) (lf 1007735)) (node (node (lf 15944596496403) (lf 1335403) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 6107586579) (lf 3350935)) (node (node (lf 828750302635262088) (lf 131954281152576) (lf 828750302635262088) (lf 828750302635262088)) (lf 104465954168982) (lf 140202833862863) (lf 3211583)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866551) (lf 66527500738633) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 10469802012) (lf 84122371432581) (lf 84122371432581)) (lf 101716168319113) (lf 6241755205) (lf 8523800631)) (node (node (lf 17044108140563) (lf 117659019165736) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446957) (lf 5839069209) (lf 3277079)) (node (node (lf 981886983952629915) (lf 1925315) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026805) (lf 123710025212113) (lf 3260747)) (node (lf 123708011454623) (lf 106115691421873) (lf 1007723) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454621) (lf 141300197744817) (lf 68727060930637)) (node (node (lf 756683911430455428) (lf 10469965852) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560081976655523119240) (lf 14027432133) (lf 206716307161192)) (node (node (lf 47832447000599) (lf 15771959336) (lf 47832447000599) (lf 47832447000599)) (lf 91880723694654925561987088) (lf 8120770585) (lf 3293467)) (node (node (lf 51129237069837) (lf 1015875) (lf 51129237069837) (lf 51129237069837)) (lf 35738221977645) (lf 1153045214564942032) (lf 3227987))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 680003) (lf 110620845065368920025317422)) (node (node (lf 87420906365063) (lf 10604077086) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 14966989007) (lf 14093884496544902529118)) (node (node (lf 118207768879239) (lf 16107044916) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607889) (lf 68725718491165) (lf 3424553)) (node (node (lf 17044242358287) (lf 126458199326806) (lf 17044242358287) (lf 17044242358287)) (lf 35738356244535) (lf 61029808365607) (lf 3309923))) (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 56627600613383) (lf 118211393151111) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850312) (lf 1597603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 62127843385361) (lf 141304291786944)) (node (node (lf 88520954929301) (lf 12214829110) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 69825364451359) (lf 3522869)) (node (node (lf 1318945) (lf 876644) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 57731273498697) (lf 3260781))) (node (node (node (lf 40133852209159) (lf 10469269532) (lf 40133852209159) (lf 40133852209159)) (lf 1384489) (lf 1794253) (lf 1007699)) (node (node (lf 29139004465157) (lf 1335416) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 52232641470487) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 1597512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717107875993) (lf 140202699612319) (lf 3473729)) (node (node (lf 87045020344130017658339344) (lf 1925244) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588751548590) (lf 62129453998121) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 141300197728433) (lf 68726792233005)) (node (node (lf 42333143965709) (lf 10940039198) (lf 42333143965709) (lf 42333143965709)) (lf 385069) (lf 13758931085) (lf 8523833435)) (node (node (lf 30238650327047) (lf 139649252048936) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783057) (lf 6241869907) (lf 3490079)) (node (node (lf 33537050976269) (lf 14362001480) (lf 33537050976269) (lf 33537050976269)) (lf 68723839311917) (lf 1153045214430625952) (lf 3211609))) (node (node (node (lf 10000343173) (lf 9664495632) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 1613893) (lf 140203907735759)) (node (node (lf 113810124955783) (lf 10604216350) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 16040714439) (lf 14093884494345342271550)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 8855301943827497320592) (lf 123709890977949) (lf 3195179)) (node (node (lf 86441664369572614550798358) (lf 14362280022) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 108203214782563847118569510) (lf 3424613))) (node (node (node (lf 9597689991) (lf 10201137176) (lf 9597689991) (lf 9597689991)) (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 132506789224625)) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 132506252353741) (lf 3187075)) (node (node (lf 101715094462601) (lf 12885491776) (lf 101715094462601) (lf 101715094462601)) (lf 11437512784544503578646) (lf 105784551419033653416149022) (lf 3473719)) (node (node (lf 53328528793629) (lf 1015908) (lf 53328528793629) (lf 53328528793629)) (lf 106115691372719) (lf 62129454243881) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 1925327) (lf 13651140118577370775602)) (node (node (lf 10537312403) (lf 17046986878) (lf 10537312403) (lf 10537312403)) (lf 62125695688745) (lf 122060220711062) (lf 3457297)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 140202699514015) (lf 3227973)) (node (node (lf 106113677910173) (lf 16107143280) (lf 106113677910173) (lf 106113677910173)) (lf 35738356260913) (lf 16108036326) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 83572547584016) (lf 1335443) (lf 1335443)) (lf 319523) (lf 9445602264933595545776) (lf 130307833036972)) (node (node (lf 95118293082253) (lf 105563719991326) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 6376005711) (lf 68726792364093)) (node (node (lf 84023517438318590189256710) (lf 1597492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318390276241) (lf 14832853147) (lf 3227941)) (node (node (lf 103914386186381) (lf 876616) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810909) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 13221601413) (lf 9664692240) (lf 13221601413) (lf 13221601413)) (lf 774711505958748292) (lf 13758931077) (lf 9372026984762365821102)) (node (node (lf 44533509398541) (lf 426019) (lf 44533509398541) (lf 44533509398541)) (lf 15906250925) (lf 16040714383) (lf 140754603065534)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 3959873587) (lf 123709890863261) (lf 3326251)) (node (node (lf 122608365609119) (lf 126458870415456) (lf 122608365609119) (lf 122608365609119)) (lf 69823350956063) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 4899528713) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1080987069898670284) (lf 3260675)) (node (node (lf 828750302635278484) (lf 126456722931776) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 123710025162959) (lf 3440955)) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117039) (lf 66528037642341) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 10469572636) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824393) (lf 1679437) (lf 8121147447)) (node (node (lf 10537312389) (lf 11274838056) (lf 10537312389) (lf 10537312389)) (lf 26941055115281) (lf 6510272585) (lf 3522835)) (node (node (lf 120407194820755) (lf 15436636262) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 53332690051105) (lf 3162443)) (node (node (lf 123705863954585) (lf 17046683772) (lf 123705863954585) (lf 123705863954585)) (lf 11806208975238779502624) (lf 893035) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 9445602263833815416992) (lf 69826572574799)) (node (node (lf 112710479093893) (lf 117658348077086) (lf 112710479093893) (lf 112710479093893)) (lf 1925295) (lf 7449862223) (lf 1711436585126035516)) (node (node (lf 87421443301511) (lf 819252) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 68725987057755) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 1015880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 13134568226422340206628) (lf 3408225))) (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 56630687899719) (lf 62129856946225)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 62127843418185) (lf 141304358904033)) (node (node (lf 18143619768341) (lf 12214689846) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125460) (lf 69825498701911) (lf 3391797)) (node (node (lf 7010483411371519295630) (lf 15033368672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 34638307647519) (lf 130857387475110) (lf 3211625))) (node (node (node (lf 13356032135) (lf 10201530392) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 745551) (lf 974947)) (node (node (lf 29138736029715) (lf 1925283) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 12470404365078690807826) (lf 3416479)) (node (node (lf 1269787) (lf 12885884992) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 123710025097375) (lf 3277119)) (node (node (lf 53330676293661) (lf 16108052592) (lf 53330676293661) (lf 53330676293661)) (lf 105015642808479) (lf 66527500738601) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 126454307012636) (lf 92918464454789) (lf 92918464454789)) (lf 128105521225897) (lf 7315497029) (lf 7986798679)) (node (node (lf 30238247673875) (lf 123156577386536) (lf 30238247673875) (lf 30238247673875)) (lf 35737416572945) (lf 8120885273) (lf 3408153)) (node (node (lf 981886983818403986) (lf 16107044931) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311931) (lf 123710025113761) (lf 3293515)) (node (lf 88521223381137) (lf 141300197744829) (lf 1941739) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27e60e683af07e9 0xf0c4fdc6890d55 0xf5c15249fd8cfa 0x199c35543cd879a) (w 0x1b0c2c749ff8cc2 0x1eb63ff87ac9403 0x1e2a501c56909d9 0x19ac1a8478b9016)) (q (w 0x202c3a44a058b5a 0x28262a189fc940f 0x1e7c505c7ff0ff9 0xf0411f834c8f3f) (w 0x1c5439882310526 0x1b3436986cf0daa 0x1aa2506c67d000e 0xddc0c04a0f8c36))) (q (q (w 0x242a508c19b0342 0x1dc03d883505fe 0x2856198834e9427 0x48c2784a178226) (w 0x286e40588089433 0x1a743558a1d8ff6 0x287e344867b0a96 0x288608c811f0035)) (q (w 0x1a64511ca0b0fa9 0x38c19f4a258c86 0x28a60fb815a944f 0x16a2515c1f502b5) (w 0x202c3f44a2d8b22 0x7f44af4a2f9012 0x1d8a518c9bf115a 0x1fe43bc4a338ffe)))) (q (q (q (w 0x257c1b4890a946b 0x1f1e3e687c6946f 0x28e610681f51141 0x19ba51dc36902b6) (w 0x162a3efc6e90fbe 0x7f42b08a3d8d86 0x1d063f78740947f 0x254a520c5cb0c8d)) (q (w 0x225a51dc8ff1476 0x56c51d820d03ee 0x290e503873c9477 0x18ac35b4a45869a) (w 0x29261f18358948f 0x292e47a8367125d 0x292c1b2836911e5 0x210c1b188489497))) (q (q (w 0x1e82525ca4b108e 0x28cc39f47a18f46 0x293e3d0857a949b 0x28dc42f48139026) (w 0x294e2ad84f094a3 0x1d8252ac3b10d55 0x281c3b04a579016 0x296e18a82a494b3)) (q (w 0x2976438836910d5 0xb3616882cd0699 0xd02168c7490699 0x202c3e94a5f8662) (w 0x1b96372870894c3 0x1c26489836911e1 0x118439a87990efd 0x9541af4a638526))))) (q (q (q (q (w 0x299e1d2835c94cb 0x1cde14986dd0e6d 0x1faa522ca4514bd 0x2912534c73f0ffe) (w 0x1682522c3310cee 0x19ec4fa4a6b8cd6 0x29be1d283f894db 0x552538c56d1431)) (q (w 0x3cc4364a7383d6 0x29de3ff873e94eb 0x261647389850035 0x29e64828367127d) (w 0x215253dc3671289 0x29fe42e8a7d8bae 0x2022540c3dd0549 0x2a0e1fc8a5794ae))) (q (q (w 0x2a1648e820d1225 0x2a1e4d1820d12a1 0x2a26101820112a5 0x2a2e10181eb1141) (w 0x1d94546c7ef0fd9 0xfe4548c687151f 0x2a5610181549527 0x1ed254bc55b09dd)) (q (w 0x2a663d587b59016 0x1cd41494a9b8b5a 0x7dc2b0858c8e6b 0x20265308808953b) (w 0x29861ba82dd07d5 0x1f6434386e30fe1 0x2a7e0b8851a8dc7 0x226e447889b0035)))) (q (q (q (w 0x2a860918127023a 0x233c4b58a21113d 0x14940c94a219542 0x87c1af88bc9543) (w 0x2a96222898e9547 0x2002553ca5907e9 0x1fbc40047418e82 0x2aae3a0869c9553)) (q (w 0x1a6a556c5250d39 0x281c3fd4aaf943a 0xec433e869d069a 0x198c19e4ab18d12) (w 0x2ad61d8834c9567 0xd3255bc76107e9 0x2a9e33e83b1154e 0xfd4519ca330ff9))) (q (q (w 0x1cfc3ff87249573 0x57255ec26d1577 0x2aac19e4abf81e2 0x2b0e1cb85251583) (w 0x1f2a562c1d71079 0x189c563c461146a 0x75c1db83f89593 0x203c3f7874c9597)) (q (w 0x2b36355834d0e9b 0x1b4a567c073102d 0x2b4600387310fce 0x1f5c393c7ef0e4d) (w 0x1b7c3fe869c8faf 0x1ba43a4835095a7 0x2b56198833c8e93 0xd3256bc6650b3d)))))) (q (q (q (q (q (w 0x2b6e33e8ad98662 0x7140e0837907cd 0x1b6e36e86da87cf 0x2b6a36ec22904d9) (w 0x1a2434e4adb8762 0x150c1e18acc95bb 0x168256fc6890cfa 0x1062570c2290bc2)) (q (w 0x18144a14ae38796 0x2ae434e4ae59276 0x2ba652683f495cf 0x184c23a4aeb867e) (w 0x10b432c8653094a 0x196415b865095db 0x285e3418a16856f 0x2bbe32882b70c2d))) (q (q (w 0xfec578ca330d35 0x182434d4af38716 0x2bde17483fa95eb 0x1a6a3bac7a30ee9) (w 0x1b9c3824af98c7e 0x1b5436980068e0b 0xb4637482d08da7 0x1b5616e82d7082d)) (q (w 0x266a0b5c16b0385 0x1a62374c9930c0a 0x1b9c3954afb88fe 0x1d4e37387528e57) (w 0xa4a373c6e70e8d 0x1cc41494ad195a2 0x2bf6335834c8e63 0x2bfe47d82571269)))) (q (q (q (w 0x1182580c6650b39 0x28cc34f477b8ef6 0x1f663ed87d89607 0x159c582c16d0a35) (w 0x2ad633e8ab4960f 0x2c2626184c91051 0x1aaa585c0930341 0x1b340034b0d8cd2)) (q (w 0x1d8c1fd46cd8d9e 0x1ca63ed87288d9f 0xd2a380c7ef0e01 0xd421a5c3530cc6) (w 0xf0c45543538662 0x1a241d88ae6961f 0x2c4e1f186bc9623 0x2c5611485e104dd))) (q (q (w 0x2c5e07d853b09e1 0x17c226c42d0899 0x2c6e0b4819c9633 0x1a7258ec0970189) (w 0x2c8619f8b1f8cd2 0x1b7e36f873f0ffa 0x36239fc31f0189 0x2c8e07787fd82d2)) (q (w 0x2c82592c669067d 0x135a590c8050e8a 0x7fc05f80c70132 0x2c9e03e80c089af) (w 0x2b62594c1c702b9 0x2ba419e4b2b875e 0x2cbe3028698965b 0x2cc630483950d35))))) (q (q (q (q (w 0x1e5e2308a350f2d 0xe8251ac093164d 0xc141fb4b2786ee 0x2cd617f83fa9667) (w 0x191259bc39710e1 0xcfa59cc6a71012 0x156c2c44b3b9486 0x2cfe21784e2967b)) (q (w 0x2d06332851d0b3a 0x9c25a1c4a50b11 0x7641fd47d78fae 0x197c2ce4b458722) (w 0x152c1db86aa968f 0x2d2e335859e9693 0x1d1c3d78b4d8682 0x201c400876d0fde))) (q (q (w 0x196424586528e8f 0xb7e16f80b28917 0x298a5a7c61b0d4d 0x203a0b2c16302ca) (w 0xad41964b518fde 0x2d4e20e841905b6 0x1a6c5aacaa90f5d 0x2d662ab84ec96af)) (q (w 0x2d6e20e82070745 0x26125aec12f09e5 0x16cc32d4b5f825e 0x156435c45b38cae) (w 0x1bc4144b6187a6 0xe7c1524b6380ea 0x158435c439d873a 0x17402f835e96cb)))) (q (q (q (w 0x188c3128a6296cf 0x2dae28e858696d3 0x27f25b6c05302b5 0xf3c1ce4b6f8a96) (w 0x2b8a5b8c41d083e 0xc7418882a5073a 0x19942d44ae396e2 0x1ebe3f787ae96e7)) (q (w 0x16325a8cb510f71 0x1f6c3dd4b758a76 0x2dde265858c8f77 0x2a8a5bcc55b0b19) (w 0x155c2c64aa38252 0x14bc2c54b7b8996 0x4941314b7d8aa2 0xd6c1ae821f05ae))) (q (q (w 0x2e06051816496ff 0x1ec25c1c6050d35 0xbc0ab47b18fb6 0x14742714b8582b6) (w 0x2e2601984e2970f 0xf2c1e7831d0549 0xd6a5c5c419083e 0x2aa43f64b8d84b6)) (q (w 0x194a554c69d0fdb 0xf2c1524b8f8d8a 0x2e4e1e9835a9723 0x2db25b0c6c316c1) (w 0x174c4ca4b6d80b6 0x1b6c0034b958bd2 0xdec1d284188db7 0x2e6612e835e972f))))))) (q (q (q (q (q (q (w 0x287a5cdc0ab0389 0xf845404b9d876e 0x2e7e30c86b69503 0x195a5d0c2e106b5) (w 0x16442d54ba38c06 0x2e9e2ac84f0974b 0x2ea600580090275 0x2eae11e83a506b1)) (q (w 0x1af25d6c61b0c89 0x1db43b54baf8c32 0xfde40a83f70ed7 0x19225d8c3a506b5) (w 0x13540644bb3898e 0x10fc2c885ac976b 0x13f44ce4bb78cfe 0x1ee63f787b889fb))) (q (q (w 0xe8a3f7c3471545 0x2d22551c295053a 0x19ec1db868907ee 0x1c463b6871087ef) (w 0x1aa2557caaf13f5 0x19d45364bb98d12 0x2d263448b4894db 0x2a0e5a483b71505)) (q (w 0x2eee2f485e51335 0x8da5dec54b13f5 0xb7a11bc0350576 0x87411b405780ae) (w 0x98610f8260846f 0x18d216fc6010c71 0x10b422546358c02 0x113e216844e8897)))) (q (q (q (w 0x97a21cc42b0871 0x87c132425f843e 0x98e10f826284cb 0x18da228c42d08a1) (w 0x17fc30a46378c02 0x185e2ff86168c2b 0x8ea11cc21d0471 0x87411a423b843a)) (q (w 0x18462fb8610846b 0x942126c2170499 0x85c1274251842e 0x137e21384de849f) (w 0x18a221ac4230869 0x17e431346298bf2 0x164e2fd85928c4f 0x28d2118c2150461))) (q (q (w 0x171c5db463983fe 0x2ede33c8a0e946b 0x29525dfc6710d55 0x19ec5a44a558cfa) (w 0x2ef633d8bbc9693 0x2b32576c29915d9 0x19ec5414acd8cfa 0x2da62fc8b689507)) (q (w 0x1a506c2151419 0x1b4400346d98db2 0x1e36b80068da3 0x132015c6e10055) (w 0x1bcc068404d8dd6 0x1b8637a80d08daf 0xa4a068c6f701a1 0x1cbc14946eb8e5a))))) (q (q (q (q (w 0xa4e39982928de7 0xdca16ac73905a9 0x1d5c1b946f58eaa 0xdce3ac83728def) (w 0x1182396c77708c1 0x1df4230472f8ef2 0x1ce63bf84608e67 0x1212230c78108c1)) (q (w 0x1e1425144858f06 0x1d563c384de8947 0x164a26fc78909bd 0x1e942c947578f52) (w 0x164e3d385928eb3 0x19ba3bbc7e10cdd 0x1f8c33747798fca 0x1c36405870c8cdf))) (q (q (w 0x1bd236bc80b0dad 0x1ffc24246f58ffe 0x1dde3ff8776890b 0xaa377c7db0ddd) (w 0x1f6c16a402b8fb6 0x128e3ed84a285ab 0x1c3a381c7a30e05 0x1e8c370470f8f46)) (q (w 0x1c2e3b6870a8dc3 0x132378c76d0de1 0x1db4068404d8eda 0xdce3b6837281a3) (w 0x1baa38dc7f70e35 0x1fdc39646eb8fee 0x1b463fc86d08e5b 0x1cba379c7f90de5)))) (q (q (q (w 0x1fe43ac472f8ff2 0x1c5e3f387168eb3 0x1dba38fc7e70e3d 0x1f9c3aa476d8fce) (w 0x1dbe3e687c08eab 0xa4a003c7cd000d 0x1f3439942938f9a 0x1bee3cc86fa8e67)) (q (w 0x1dc2383c7990e0d 0x1e6436c47718f32 0x1ce63cc87388db3 0x6a3bec97d0035) (w 0x10ac00d446b88d6 0x1dfe461801a8857 0x6a3c0c97b0035 0x10b400d44218842))) (q (q (w 0x1196232801a885b 0x6a238c4710035 0x25cc00d478391f2 0x1e1e4b3801a8f0b) (w 0x6a3c4c94d0035 0x263400d47999312 0x1e964c0801a8f47 0x6a3d3c96b0035)) (q (w 0x25dc00d47a99266 0x1f36426801a8f83 0x6a3edc96f0035 0x209c00d47e1922e) (w 0x6e43a801a8fc7 0x11d200cc01908e9 0x3c23a47e5918e 0x5600a8474801f)))))) (q (q (q (q (q (w 0x1df223ac8df0fc9 0x84c3bf477d91be 0x1dfe46e87808427 0x1d5a210c8c50841) (w 0x86c2c947578436 0x1d6610d87588b27 0x1e123c0c8b50f05 0x232c3c3478391aa)) (q (w 0x1e2646087888f0b 0x1e8a3ccc8eb0f31 0x238c3d247a391de 0x1e9e46787a68f4b) (w 0x1f023d4c8bd0f51 0x21043e647c191b2 0x1f6e46987da8f9b 0x1f8a3f0c8b90fc1))) (q (q (w 0x21a400d47e3903a 0x1f961148b4c8037 0xfc23f3ca9107f5 0x1fde1d78a1714b2) (w 0xcf23fcc2290b45 0x2a4a3ffc22914d6 0xe2c444480b876e 0x177c4c9481d8712)) (q (w 0xccc56848278bd2 0xcfc113884d866a 0x1eb43ff4869868a 0x644c2487594ee) (w 0x22f64f1800f002a 0x230e092811b0855 0x231e092811b1309 0x1b9c3d78b4b0679)))) (q (q (q (w 0x181434d88071002 0xd3a47cc2290bb6 0xd3a48bc3af0226 0x2dbc40a89338ea6) (w 0x253608983310786 0xf0c50b49678cea 0x1a1c534833e92d7 0x2a041ae496f8662)) (q (w 0x25de54783f492e7 0x1a1a4bdc3890fcd 0x25f61db897792ee 0x260607680f50f01) (w 0x262618286051765 0x194e2f6862b0ca5 0x10c404784c10909 0x2482047c60b0a4e))) (q (q (w 0x2522242c9270c36 0x2a4a260c3b7075e 0x2a444fc498d860a 0x24ec2eb894294d7) (w 0x26842ee89d0951f 0x228c2ee889c9527 0x175c2f189929697 0x24ec2ee89349767)) (q (w 0x273c2eb89ee9783 0xe2c1c8886c9787 0x2f1e2658586978b 0xebc49a4bc98aba) (w 0x177448f4bcb913a 0x17744cf4bcd9232 0x58436b4bcf939e 0x2d045c146d7866a))))) (q (q (q (q (w 0x1f543d68a0b0d3e 0x6ca5a0c9890c0a 0x6cc05281af1702 0x1fde1c487f69703) (w 0x2cee1988b3b142d 0x1ae25e8c2570b75 0x2f562b68bd387b2 0x19943a187b10b3d)) (q (w 0x8a42ed88f9067a 0xf5c20e4bd78c0a 0xc3c18d8b9097b3 0x2f5a5c8c41f0832) (w 0x267247cc8f90cd2 0xb8c05f45038a06 0x199434c4bd785b2 0x2f6e3d68a0b0b3e))) (q (q (w 0x2b425eeca0913e9 0xa92123c241048e 0x1b4a187c31b061e 0x9145d24bdf81fe) (w 0x85c10a826c97c3 0x2f9609680d897c7 0x27325f3c339069d 0x22f22edc5e50bb6)) (q (w 0x4d42784be98ac6 0x2fb612285ac97d7 0x1e22281c5050a05 0x2fbe00780150032) (w 0xd425f8c0fb09e1 0x543d14bf38486 0x106a5fac9eb001e 0x186c2d44bf787b2)))) (q (q (q (w 0x1aaa5fdc59117f3 0x4145ef4bfd877a 0x2f7e09b87a2820b 0x16725ffc103069d) (w 0x25c44c38c018c0a 0x2792601c4230852 0x30162fb85fd0d36 0xe6a603c6891705)) (q (w 0xdc21c439b8eb6 0x1a3434e475b891e 0x2612605c3851813 0x2d7a606c12d0266) (w 0xb243544b5f826e 0x1b045fb4c0f858e 0xc24375873a97ef 0x304601485a28613))) (q (q (w 0x1dce21a86db0ee5 0x16b2609c5fb0b3d 0xb1c1a64c158cd6 0x85c10a826e982f) (w 0x306e1bf8c089833 0x16b20fcc1f917ed 0xb145d24c1d8092 0x1ec43f84c1f8592)) (q (w 0x30760238c1c9843 0x3042611c62b0cb1 0x17e4353422b8456 0x18ac35d4c118bfa) (w 0x304e2fb8c12984b 0x309e30682ab0d35 0x1f7a614c3ab07e9 0x1a6a2cbc6950b2e)))))))) (q (q (q (q (q (q (q (w 0xea41fa46959602 0x2b5c6134b0186fe 0x9c1374c278c1a 0x1af431586ca9857) (w 0x19cc5d246cb8d72 0x30be09a8360985b 0x2fba618c53b09dd 0x10ec6184bef92b6)) (q (w 0xfe2619c0fb1863 0x1a443544c358766 0x30e63dd87f0986f 0x18425e9c6c117a5) (w 0x189a61dc7390f92 0xdfc6144c3d8fa2 0xbac17a87349853 0x3c00a87a6987f))) (q (q (w 0x189a620c9ab0032 0x310e35586ad0cf2 0x13c21e4c75f0791 0x1dac1fa475f96be) (w 0xd8411e826e988b 0xeac3488c42988f 0x310e3978a630f96 0x1ab6357865d0d59)) (q (w 0x2952357c3f914ae 0x281c50d834f0cd2 0x312e3408be09893 0x313636083cd0d71) (w 0x1b0418e83cd0d6d 0x314650d86aa989f 0x16b25aacb550b39 0x16442e48be1093a)))) (q (q (q (w 0x13ba24ec2450d02 0x2ae456e4be18876 0x14941c88ae69573 0x2bc657883f495cf) (w 0x14f62a0853d0e71 0x2fd2168c2d10e45 0x1aa25fac9eb0032 0x15b444e4c538cfa)) (q (w 0x1c040a24c559342 0xc7418882a48e03 0x316622484f298af 0xd3a62dc68117d9) (w 0x312262ec761140e 0x2c0c1fd4c498cfa 0x3122581c38f0c12 0x1a243534c498762))) (q (q (w 0x2bbe3178aee98bf 0x1ada630c0990341 0x2ac0624c638c62 0xf9435e4c658626) (w 0x30d61788c3498cf 0x10c6218860b0b39 0x31a608183af069d 0xd32635c48d0871)) (q (w 0x31b634083ad0492 0x16a2637c24b06a1 0x22f224ac499092a 0x92c2d64c71890e) (w 0x158c27644438886 0x110e340844298e7 0x113a63ac38b0d35 0x31e62d88c77895e))))) (q (q (q (q (w 0x17425684eb0899 0x31f606b818098f7 0x57263fc7a10fe5 0x1a245124c8181ea) (w 0xb8c0584a258c36 0x11b42aa81c30382 0x70e3bb880c8163 0x19e430d86891671)) (q (w 0x2ce6076815685c7 0x55a641c6050d29 0x18ac6274c858252 0x321e02a844e989f) (w 0x322627884f30aae 0x15ea645c12314a5 0xe2c641479f8f3e 0x18145aa869e9907))) (q (q (w 0x4a42784b558716 0x1a24569880c991b 0x14941cb89fb15a7 0x3c403e815c991f) (w 0x2ae05581be9923 0x19220dfc12909e5 0x12b42274c938992 0x325e27984f1192b)) (q (w 0x10f630e843d0b51 0x243230ec61b0d59 0x17444814c9993f6 0x1440ae4c9b91f6) (w 0x178c4844c9d82ae 0x328633d89fa993f 0x98a172c2e51741 0x130c3244ba180b6)))) (q (q (q (w 0x2d3e33c8b4e9947 0x190a600c5911801 0x186c5a788099012 0x329e54086b8994b) (w 0x167a654c13709e5 0xd32655c5910b86 0x261a656c2170432 0x1b0c657c98b0d12)) (q (w 0x281c3f44cb18b16 0x32d61c588f89967 0x1aa206ac0d50841 0x20343fd83f315f2) (w 0xe2c3bb87df0ec6 0x1a2421484270662 0x3d406a4af98762 0x32de280896481ab))) (q (q (w 0x1f7c2eb87ab1805 0x25fc48a833112e2 0x109c2c58cb10d8a 0x300e10686770852) (w 0x145c4c18cb712da 0x2592658c9310a32 0x212c4c18cb98a0e 0x30842ce4cb19962)) (q (w 0x10a421185d70d0e 0xd3c5f889689843 0x308265dc3af122e 0x1f7c55b4c218c0a) (w 0x1afc4c586890762 0x109c2c48587038e 0x2ade1c583310852 0x1fd444c87531975)))))) (q (q (q (q (q (w 0x25a442586871916 0x259427d85070bba 0xcc44c1867712e2 0x32c44a589310a32) (w 0x32dc4b64cb1922a 0x32c64c18cb1197b 0x1ad265fc5df0b41 0x15644c54cc18c56)) (q (w 0x1d4c3bb8cbb0d12 0x177434387f50fd6 0x261c4b8889912ca 0x109c48a83311916) (w 0x2d0a661c6770852 0x27c5084b438aae 0x80c0fb817a813f 0x331627d89649423))) (q (q (w 0x32f46618cc792d2 0x1aea661c9311296 0x332e3178cc98aba 0x333600c800f0841) (w 0x13ec4b44ccf8996 0x261c610897099a3 0x33560fa815699a7 0x35c0ab820d1979)) (q (w 0x8040fa817a99af 0x14d4280896c99b3 0x2e14091896502f6 0x108466c8cc512d2) (w 0x32c466180d519ae 0x108c1148cbe81ab 0x17a44b24cb18852 0x1fac3434cbf91ee)))) (q (q (q (w 0x3366344877719af 0x25c465887ad19ad 0x245433b8cbf19b7 0x3541b488f71262) (w 0x156465740d59986 0x14044b4896d1806 0xcc43bb896509f6 0x19dc2148427122a)) (q (w 0x10945f64c038fd6 0x300c4984bed8852 0x259206ac0d51986 0x19dc34389710bba) (w 0x333a06ac0d51262 0x30844bf4c03899e 0x32e44254caf8d8a 0x1aea06ac0d5197f))) (q (q (w 0x16322b7c62f0ade 0x1b9c3d94cc3899a 0x13c425684f2999f 0x2ffe1988bfe99bb) (w 0x280a66fc3250191 0x17545f64ce1888a 0x31741fa4bed8d02 0x339617f83f899c7)) (q (w 0x300a673c6190b51 0x14d42c54c0392f2 0x33ae3448a5499d3 0x186c5db8b510b51) (w 0x2ffa676c429084a 0x3544c14cef8786 0x13b402e84f081ab 0x33ce22384ee99e3))))) (q (q (q (q (w 0x33d61d781d707f1 0x13ca387c70f0ea1 0x7c42c5475180b6 0x33e6198833e99ef) (w 0xcfa67dc389067d 0x32dc4c14cfd872e 0x33fe6628982996f 0x5ee28c855b02f5)) (q (w 0x1c3e0d7870f069d 0x14646788cff12d1 0x33460938cd099ff 0x25fc0bd84cf0b11) (w 0x174467680f30a66 0x111c4ba8155002a 0xec4279844900aa 0x25a45d3898b0d12))) (q (q (w 0x284433b897909f6 0x32e44258cd10022 0x260c4c38cff12ca 0x32dc4b6893101aa) (w 0x13ec279896882f7 0x2fb2223c05500a2 0x23dc344866f0f76 0xda44c5833112ea)) (q (w 0x56c5d389150892 0x13ec4b4812709e6 0x83433b8429084e 0x252c65f8965088e) (w 0x32dc4b6898702f6 0x356498898301aa 0x300a0bdc1d107e9 0x15642c34447802a)))) (q (q (q (w 0x284600a8ccc8cdf 0x12242658979088d 0x28464bc8a10888f 0x33ca5f6c2d90cad) (w 0x155c5084c03824e 0xec41f94cb98aa2 0x33362a9851a997f 0x334625384a90d75)) (q (w 0x2d62669c67719a5 0x25d44b48b59888a 0x28444b285d109f6 0x3362676c5330a5a) (w 0x1ad266cc429084e 0x29ac4a54cf38aae 0x212c54e820d1132 0x15742c6896909fe))) (q (q (w 0x262c35f862f19e6 0x334c4bf8ced19b2 0x261c5088873072e 0x19dc29685350a66) (w 0x334c4bf4cd98662 0x111e66c852d088e 0x259427d84ed12d1 0x32ea669c4a7094a)) (q (w 0xe244fc8761140e 0x7dc439894b1132 0x155c2c48203041a 0x141c27d884b12d2) (w 0x111c66983310cee 0x27f265dc91512ca 0x10a421386890386 0x22644c589870cee))))))) (q (q (q (q (q (q (w 0x33144b4855b0ab2 0x24c448a83310a76 0x161c657894a8387 0x30844bf84cf156e) (w 0x146c50889710cee 0x24542238cbb0386 0x3564c380d51262 0x2be20e1c20d0b19)) (q (w 0xe3c57a44478cfa 0xcc41d8834e9263 0x108607684209423 0x191a06ac0d51305) (w 0xe2c19e4ab78602 0x108607a842095eb 0xfd257cc2670be1 0xf0c5104c2183be))) (q (q (w 0x260c06a8cbc995f 0x32ee22784ec81ab 0x562662c3a506c1 0x95c6444cd381ea) (w 0x336606a812906be 0x2e9a676c3d306b1 0x13ec4c14cf38252 0x138c5b3842099ff)) (q (w 0x13c42798cb90a66 0x259467f89690252 0x32de65b896d01aa 0x1fac3738ab30d0d) (w 0x32c411488750f66 0x252c47b838b0bbe 0x108c65b836506ce 0x261c4b8898301aa)))) (q (q (q (w 0x25c612b835e8847 0x562211c4231229 0x21a01dc0330076 0x5640ab820b19b2) (w 0x35421181290076 0x17444be44238842 0x262c4b289750ce2 0xe246548ba70892)) (q (w 0x80c44c894b10e6 0x56c51481c7041a 0x226606a8129122a 0x22644bac055037d) (w 0x25ea211c0d50846 0x108c663489985fe 0x262c3388cda8847 0x13ec2f48969174e))) (q (q (w 0x23dc0a7898792ca 0x354211891506ce 0x21cc3388898829f 0x82c101898b104a) (w 0x10840aa8ba7038e 0x13ec2f489690252 0xd9c47b83651296 0x53c06a8423122a)) (q (w 0x4944c3414f92ca 0xd9c48a88f7029e 0x53e65e80d50846 0x260a210c4670ae1) (w 0x824043414f829e 0xec0ac815712ea 0x108e1c887e68077 0x2fe2412c5590d69))))) (q (q (q (q (w 0x362212c429084a 0xe2c1fa417182e2 0x118c2658aee90e7 0xb6c31b48f78d7e) (w 0x261e1858a5a85b7 0x262e240850d08c1 0x296e1dd83c114c5 0x206a21ec5cd0879)) (q (w 0x2b12559c1e503ae 0x1b0c5ea41e383c6 0x5400c87cc958b 0x5fa577c85b001e) (w 0x178c4eb417f86f2 0x1b6c4c54bd58ba2 0x1a7419f869b004e 0xb4141498b867a))) (q (q (w 0xbc141402d806a 0xcfa5fcc039006b 0x5fc0e0484d909a 0x1a241cb8aac82ff) (w 0x32c61ca869c955b 0x1c5c08a8bf30461 0x32de39a87310db2 0x18d265cc2af0d3d)) (q (w 0xcf231ac2e7096e 0x282c53b83951972 0xa5414e83a09973 0x85410c8af4997b) (w 0x22dc1c58ae9198f 0x246241809095d3 0x16aa241c4fb1191 0x4dc5324cd98c36)))) (q (q (q (w 0x336e28388c894cb 0x7344bb4cff907e 0x14044644d018722 0x954092835e9a07) (w 0x1ca43f886869a0b 0x336e66d88e49a0f 0x30e63438c390b55 0x1faa241c48311c9)) (q (w 0x7341fa4d0997b6 0x135410580c69a17 0x343e4ba815a9a1b 0x2f8e2f2830117c5) (w 0x1a1a688c5e91191 0x17744644cb39966 0x23842f188c89a27 0x5400c82129a2b))) (q (q (w 0x340c4684d17801e 0x3466106841c9a07 0x336610d821719b1 0x346e08e80810425) (w 0x1a1a68ec6770d0d 0x219a684c6051a12 0x36c0798343072e 0x347e45b82150432)) (q (w 0x55a663ccc7116d 0x17943434d2181f6 0x1fd4373833c9a47 0x2cfe06d8b3e9a4b) (w 0x163a693ca7719ad 0xedc1fa4d29894e 0x3d407682129a57 0x12b412b844e9a5b)))))) (q (q (q (q (q (w 0x34c666388e89a5f 0x34ce1b4808102b9 0xd4246dc8db1a2d 0x3ec09488bb0cee) (w 0x120c4668219042e 0x14044724d1791ca 0x34de09489709a6b 0x2232688cd1111c9)) (q (w 0x80420d4d399916 0xdec17483ef117e 0x323446643ef874a 0x13542c6441b8906) (w 0x232269ec20b1a77 0x344c3084d359a6a 0x120428784df0f8e 0x2b74343869b0fbe))) (q (q (w 0x1410c86710d12 0x18ec24182910436 0x1fac39e88b70716 0x331c373880714ee) (w 0x20fa002c8e911ca 0x23242838ba71a2e 0x120c466800511da 0x2394663873d140e)) (q (w 0x1669a88d111d2 0x22ec13583ef1959 0x18c1b483651166 0x85c68b815502ae) (w 0xe5c4338207042a 0x138a10dc8b711d2 0xa460d0826b8eb6 0xfbe299852d11b5)))) (q (q (q (w 0x163c2a884cf11b5 0x120c4668b7b0b16 0x120c4668b7b07de 0x33fa1f7cd3511a2) (w 0x34d446883ef041a 0x1600288bf11ca 0x23940028d150d0d 0x22ec67988ec800b)) (q (w 0x120c46686770ce2 0x86c45f43ef91ca 0x1b9c663833d1a3e 0x143fa87530e56) (w 0x22dc10a821907de 0x33fc69a88d111d2 0xdec148400591ca 0xfbe69888be8437))) (q (q (w 0x33643adcb51169d 0x106c46b853b0b96 0x120c46688e11a6e 0x1a241b188e50ce2) (w 0x34d4468441b91d2 0x1420d86c50f8f 0x346a20dc8e519fe 0x23340ab815d024e)) (q (w 0xf0c69c48678906 0x83443380db148a 0x85c66d883f06d2 0x22ec24188cd042a) (w 0x1f1c45b88e50836 0x1d2c53b8d308837 0x1cf469848679a2e 0x236e20d88bf11a3))))) (q (q (q (q (w 0x2d742788d2f06bd 0x5644ba80810426 0x281c55a88bb06ce 0x86410b886711b6) (w 0x106c45f8483119a 0x156c1db888c8427 0x14ec47486c913f6 0x1a840028a1b09e2)) (q (w 0x23344728671117e 0x2ba447448db8906 0x4d444683b703a2 0x281c46d8ab51176) (w 0x36c109883f11a2 0x120c4668219042e 0x235a446c41b117e 0x233422488c90ba2))) (q (q (w 0x13cc69688e50906 0x19c453b87eb0d0e 0x84c4338483119a 0x22341a08cdb107e) (w 0x106c45f8219042a 0xd72109c8e5116e 0x4a41b384f10d62 0x120c4668cdb107e)) (q (w 0x106e10988ed000a 0xfbe00286c307dd 0xfbc07d87490e79 0x22ec33b87c7174e) (w 0x85c10988ed0836 0x239424188cd0432 0x84c68888b28427 0x1d4c68b8cfe842f)))) (q (q (q (w 0x106e47286870fea 0x13c42c0815519fd 0x30640318483119a 0x1b9c1a080db0e56) (w 0x22cc00286870fea 0x22dc10c88e50426 0x85610b841b042a 0x22fc3a1872917c5)) (q (w 0x1afc36183ef11c2 0x1410a867111da 0x340c47282131166 0x53c425400591ca) (w 0x84e2148592829f 0x1d6210ac4290ead 0x1afc5e442178852 0xfbe2e28c2c8433))) (q (q (w 0x10920fcc32703f1 0x38436b441b8cf2 0x120e2e18bfa884b 0x1fda2c0c683122d) (w 0x17644c44593839a 0x1d260e98c348daf 0x25ba3abc46f11ed 0x77c57347598cee)) (q (w 0x1fde338897c8f8f 0x202a41fc67714d5 0xaa4613480b8ce2 0x219e17e8b029097) (w 0x312a01dc3650075 0x19e4241488d8b92 0xee094803a8907 0x22ce2c882290b41))))))))) (q (q (q (q (q (q (q (q (w 0x213a45bcb951935 0x2b4245dcb63159e 0xb1c1b880cd183a 0xd441368341067a) (w 0x1d4c39586e715b2 0x1412286810662 0x9b4155833c917f 0xcc439586e7117e)) (q (w 0xb4413648bf848a 0x1a042e48c1f05a6 0x1b62168c88d048a 0xd440148c1d019a) (w 0x1eb450383410b42 0xcc4392872314ee 0x1a042c8834701aa 0x1412285c90452))) (q (q (w 0x22fc00f83409193 0xd1c06a83310dce 0x115423f8434917f 0x1ecc2d0859f0046) (w 0x1dc4464826f117e 0x9142e485ad0e6a 0xcc416885910d02 0x1444685f90452)) (q (w 0x1a4c26e877885a3 0x1dec3b684348d27 0x1a4c3b9476d88fe 0x11fc15682d10eda) (w 0x1ecc2d0859f08aa 0x12741a380d5117e 0x10c136888d0bf2 0x9142e485ad04de)))) (q (q (q (w 0x10e00285910d02 0x168222ac22f0681 0x12761a0847f999e 0xb1c349cafd0b55) (w 0x156469e476d8592 0x49c08e87a28ee7 0x23262ef890e911b 0x2522466c20d02b9)) (q (w 0x266a468c6710cee 0x235e5d989cb0bba 0x236e33a8677126d 0x236c4a28683135d) (w 0x239656b8b8291c3 0x268c474c4fb1321 0x13e4280898e91db 0x206c0ee886491ef))) (q (q (w 0x73c0ea881883bb 0x13144cd41d583ba 0xd9c4b841dd8992 0x3c00c87e28993) (w 0x162a48bc831002a 0xb3c323496f9a52 0xf645b2497d858a 0x1f963d687e49313)) (q (w 0xfca288c51109bd 0x19f41988a6b98ba 0x11c08b4acf8762 0x13ba568c34f069a) (w 0x1a1a573c05100aa 0x19c44fe8a2f945e 0x156c09684f095d3 0x1344266800e95fb))))) (q (q (q (q (w 0x59600281649607 0x21a25a8c00516d1 0x141234869800a 0x1b3600286cc848f) (w 0x1b42003c005000d 0x1436d46d1800a 0x1b4e00286d28db7 0x1cd236cc0050db1)) (q (w 0x145c04735800a 0x1cde002873696c7 0x1baa398c0050e61 0x1437946eb800a) (w 0xa4e00282928de7 0x298a5b4c0051885 0x1461f4a63800a 0xc2600283089703))) (q (q (w 0x296a082c0050209 0x144264a5b800a 0x262e002898a909b 0x5ea002c005196d) (w 0x141c47d417b876e 0x198c5864bc99216 0x3ac0788984961b 0x150c4fd89f297c7)) (q (w 0x1c841274bfb876e 0x14044cf4c198db2 0x150c4fd8bfb184f 0x1140d84bfb876e) (w 0x14542b84045835e 0x30b627b899c835f 0xd7a61ac6d90e69 0x34dc42f4c3f8252)))) (q (q (q (w 0x310e4d789d9128a 0x312e48582291659 0x312c09e8a7b1885 0x140c42f4c43939a) (w 0x23f2621cc431897 0x310a62ec9a50452 0x19ec33c86710cfa 0x150c1db8b0d17f6)) (q (w 0xb7c32a467b83ae 0x310e622881497f7 0x19ee0eb83b70cf6 0x311611886d90e31) (w 0x936398871f0499 0x1f6a64dc4c30c8d 0x26ec00c800f002a 0x32de09784f0995b))) (q (q (w 0xa12663c2290681 0x277266cc28b0062 0x163a66dc6710ce6 0x2b9c0aa4cff841a) (w 0x1e442944d03824e 0x9c6224d118e5a 0x2fa622c33d067e 0xc3e03e830f012a)) (q (w 0x187c35384970c85 0x1fc43ec87e91436 0x345616486269a27 0xebc1a78a5913f1) (w 0x1a0c083834e9a2f 0xc8c48341078662 0x346e2eb85df13be 0x2bba68fc5011331)))))) (q (q (q (q (q (w 0x3234694c9990a0e 0x34be68f89e29a5b 0x11cc234846f195a 0x2e9c2ad83ea9a63) (w 0x1d4c1a780fb09e2 0xcc433b86870fea 0xe94151829f1282 0x11bc2348d2c9a6b)) (q (w 0x14ec4fd4d2d88e6 0x1a1c3f48a1b1a5a 0x34d41e989eb0ce2 0xe5c4414d2d874a) (w 0x14d4505869d1a6b 0x2ef42c5880d0a3a 0x27ac45485730d12 0x11cc23783d307a2))) (q (q (w 0x113269bc9ab074a 0x3ec51485bf00aa 0xd3c454823d10b6 0x1d4c50b8ad9020e) (w 0x250419886870fea 0x34b44d586751a6e 0x34c41d2846f0c02 0x279c4f184050802)) (q (w 0x346c4e44107880e 0x22a2083c9e3020e 0x8a41394d1b977a 0x16ec02f85b89a5b) (w 0x141c4cc4d378c02 0x249269fc9e31a73 0x13c46204107820e 0x11bc234853b0a96)))) (q (q (q (w 0x8a44e44d4188e6 0x36c1228a451a87 0x13ec4d54a45993a 0x4944cc815b12ea) (w 0x29161d28a451282 0xcc46a2ccb3069d 0x172c07d81251282 0xc8c03d89df02b6)) (q (w 0x10041d28a45120e 0x41c4ea8673080a 0x34d419f4a45924a 0x3ec0ab80db01d6) (w 0x1fd43a986e7069e 0x19cc19889e70d0e 0x2ce269ac9d50b96 0x34d44a08b398236))) (q (q (w 0x10041d2832313be 0x1df44928107080a 0x34c0ae4d35948a 0x9c40318d4782b6) (w 0x91456c874f0e52 0x241c2e98b391282 0x19cc522877d1a6a 0x101420083a505d2)) (q (w 0x278c492810713aa 0x2ce627d8998948b 0x2046404d3593c6 0x352e69a89aa9a93) (w 0x10145228b850252 0x10146a44d4d8802 0x9b26a4ca450802 0x1ca44f185d31a86))))) (q (q (q (q (w 0x241c122834f0e9e 0x250419886811a92 0x29145c280fb1a9a 0x101420083a505d2) (w 0x41e492810713aa 0xcc41228abd0681 0x2af61228ad8948b 0x34a2507c689141d)) (q (w 0x11a42378473020e 0x27ec2a38b50820f 0x41c4f14d298d52 0x350e28089e2820f) (w 0x11bc23485011959 0x2aa43434d4988e6 0x341c1394aa98d12 0x56c093877c9a9b))) (q (q (w 0x2f842d74d4f9a8e 0x3546683826c97c3 0x26aa6a9c60914c5 0x41c35b4d559672) (w 0x3d46a74d578c02 0x347c6564d4f82ba 0x11a44f18d570d86 0x9c26abc47308de)) (q (w 0x1d44cc4d59848a 0x8a44924d5b920e 0x357e2e48d5d84e6 0x250449282291489) (w 0x56c0ae812901b6 0x18c6ad885b041a 0x272448385c905d2 0x29146838d5e948b)))) (q (q (q (w 0x17241748d1f1376 0x355c4f58679120e 0x11a423784731882 0x1cac6ae4a459392) (w 0xba46ad86870fea 0x27ac33c89070b92 0x3542683c9c91aae 0x250449282450452)) (q (w 0x2914683885b06ca 0x241c4e485c905d2 0x29166ab89eb0cf2 0xcf41dd82b105a1) (w 0x29dc33c8331157a 0x167c39187b5140e 0x164411487250f5a 0x2e841ae4d078b92))) (q (q (w 0x29144f14ba186b6 0x354607a88cc948b 0x29164f18b391489 0x290259ccd0704d9) (w 0x17344cc46e38dc6 0xba426386e29483 0x245c4cc861b0cf2 0x11a4239846f0642)) (q (w 0x27ac522832313be 0x277c52089e31aae 0x2bba190ca450646 0x83c2c746e39a7e) (w 0x9cc55d833c922f 0x1a62520c2290662 0x11a43714a458d12 0x1132234c47308de))))))) (q (q (q (q (q (q (w 0x322c4dd447388de 0x1134371c9990a02 0x34fe234846f13c6 0x97c196864f0b75) (w 0x26ec040807d0b1a 0x4a408e8501085a 0x5740ab89e318f6 0x180414c840f081a)) (q (w 0x2664234829f11be 0x103e19089d508e6 0x97c196864d0b75 0x1064040807d0252) (w 0x180414c815d02ae 0x27542348107053e 0x350c4dd432d8642 0x10b26a1c469041a))) (q (q (w 0x103c0ab832d023a 0x26646a1846911be 0x3b4216432d88e6 0x350c1968d4f005e) (w 0x11cc4cc846911be 0x1fd407d8932865b 0xf0c57486871a82 0x279c2f483310cee)) (q (w 0x241c4f1894113d6 0xda41b289250d6e 0x41c300832d0826 0x266469f88a908d2) (w 0x41c2248d4a820f 0x97a083c32113aa 0x13cc13c812900b6 0x34d44d585bf0b72)))) (q (q (q (w 0x2754234829f0c02 0x321202dc1070642 0x734405410786ca 0x14d44f5888304f3) (w 0x1934327858f0ee6 0xa64194832b0416 0x16c4ad82e9053e 0x82c6a743218b82)) (q (w 0xa042f6827f065e 0x26ec64588a90642 0x266427d85011356 0x216c02d829f0532) (w 0x1394226427f9a72 0x3b40ac428188de 0x17742114321823a 0x80c44189c913ce))) (q (q (w 0x26640e385011376 0x19dc14089ab1a9e 0x9dc13a82571282 0x216c02d895b05d2) (w 0x16e469b85bb1a72 0x27ea140c60104fe 0xedc4f3832d945e 0x26ec5d389eb0ce2)) (q (w 0x22a429d85e90a02 0x1b8c0948c8d1332 0xa04483825f089a 0x9fc2dd8d370b72) (w 0x256c237829f0c02 0x278c69c885b00b6 0x9fe094815a84bf 0x27ac45481d11015))))) (q (q (q (q (w 0x256c17485590ab6 0x18045e8428180b6 0x286c586834c865f 0x103e3fa87e90ea6) (w 0x20c2211c38b13cd 0x298a226c9df064a 0x11ec158849518da 0x30dc33486650d1e)) (q (w 0x186c5db8bad0c8e 0xba44bc85f50b96 0x281c12f89d50ce6 0x256c1d88a1b0f6a) (w 0x15b435e446f80b6 0x156435e447393d6 0x11cc454447b8c02 0x18041d283af0762))) (q (q (w 0xd62239c05b12b6 0x11cc4a0812906ce 0x256c17483f3074a 0x17444cc449580b6) (w 0x22a41408bea8ee7 0x250428281d11376 0xfcc24a847310b6 0x1a1c3f387f50ed6)) (q (w 0x19cc17484230ee6 0x256c492825f13aa 0x2092140cd5500b6 0x29341f944738c02) (w 0xa0614089e2892b 0x172412282291671 0x91460a8ab4904b 0x1ed43fa87530cf2)))) (q (q (q (w 0xedc5df48df8fd2 0x3234645853b1152 0x356422b88de9267 0x216c4d589331282) (w 0xba44cc850709f6 0x286c3fa872b0d12 0x26ec4f386870fd2 0x275433c89070ba6)) (q (w 0x256c4f1828104be 0x2ad64f18d1f00b6 0x180426a86bf0ca1 0x2ad44f58d490bfe) (w 0xa6414083290656 0x278c4cc805b053e 0x97c32685ee8503 0x11cc6aa43298502))) (q (q (w 0x278c69789bb0652 0x13c42ad8d308653 0x35640a183f88657 0x1d3c50387290ec2) (w 0x11320a1c2450696 0x32fc1fc846f03c2 0x1fa43f8876b0fb2 0x50c48386870fea)) (q (w 0xcac07d812310b6 0x19e414085c105d2 0x27ac1d8825f13aa 0x16c4ad89e30652) (w 0x14ec122840e8287 0x193c192858d120e 0x26ec4ef88310c9a 0x2b2c23781c703a6)))))) (q (q (q (q (q (w 0x1dac3ec8cbf07f2 0xba43fa87e90fe2 0x97c4ea86790502 0x278c19489eb0762) (w 0x1704343805b12b6 0x97c4ea86790502 0xcae4f1832913d6 0x50e19581431151)) (q (w 0x13c429d89fb13cd 0x97c4ea8679026a 0x1fa450d81431282 0xd82195c32913d6) (w 0x74442d844d8252 0xfe419588a907d2 0xca44ad82e90546 0x1fd43b581431282))) (q (q (w 0x552195c29f00b6 0x22a2237c4f3190e 0xcac1d283b7185e 0xca44f5805b12b6) (w 0x170434381431282 0x97c4ea86790502 0x352c4f1832913d6 0x2db409482648287)) (q (w 0x32a44d5428182b6 0x98402f899909f6 0x50c12f829f04c6 0x220c4bd89248653) (w 0x26ec14081c70406 0x174427d85011356 0x275433982e9053e 0x216c02d895b04be)))) (q (q (q (w 0xca413a82771a72 0xf9202dc9990286 0xa7c2ac847b191a 0x32a20a1ca710546) (w 0x97e131826100be 0x1f42130c05f0ea1 0x17c22742758e6e 0x16e02d89e284ef)) (q (w 0x8a46558a9905a1 0x181447c83950706 0xa7e344869a8503 0xcfc1a780cd1889) (w 0x2e0c1258331157a 0x1a241c58adb1262 0x282c40a86e70ea6 0xb461d88a0f101a))) (q (q (w 0x16ec4a0823d15b5 0x105a194c601065e 0x16c151829916b6 0xa8e07981568533) (w 0x56a195c4bf0c91 0x8a419e432f80ee 0xb4633c82d088f7 0x68225fc059089d)) (q (w 0xccc19e464d8816 0x150431186a68ea3 0x216e29a8b3c8a83 0x2e02441c6eb0f85) (w 0x4ac59149318db2 0x25ee1d58c368257 0x2a6639882430da5 0x2ad6345850d0d31))))) (q (q (q (q (w 0x2b2e34683830d35 0x2d3a155c2ab14c5 0x19c41964b238d12 0x2ce607b8290865b) (w 0x1bd25adc3630839 0xbcc39a4b818666 0x3056379871c97a3 0x181c34c84790c85)) (q (w 0x1fc43ec87eb1416 0x305660a824e88f3 0x2eda5adc3d116b5 0xf4468d4bb796e6) (w 0x27f44544c85874a 0x11a2643c53b0ab6 0x26aa3bec77d01da 0x286c2348d351266))) (q (q (w 0x26ec34386890fd2 0x279c4ad89e30ce2 0x14340c58d109267 0x1d6435483f5093e) (w 0x24cc4a083b119d6 0xe2c34d8add0902 0x282c50d89e70d12 0x1fd43f587e90ed6)) (q (w 0x25e42fa895b0d0e 0x17d64f189250ce2 0xdec4ef8b831391 0x321414c84150d8a) (w 0x282c344820d00b6 0x1a1c3f48a1b0fd6 0xd944f1867113ce 0x25d43be429988d2)))) (q (q (q (w 0x4a40ad8b8502ae 0x8341b282991356 0xf0c454429988d2 0x11a407d8123069e) (w 0x321c27889e30ce2 0x25041988d351356 0x1fa43a98a1b0532 0x17d44f386870fea)) (q (w 0x278c33889bb124a 0x17d626a86568533 0x11a423986c30285 0xa644f58d351356) (w 0x17a44cc41439376 0x278a14cc14313c6 0x277a3b9c1430ee6 0x18044cc85e3171e))) (q (q (w 0x26ec4f1805b0bfe 0x34aa3bec1430b82 0x22a4418842303a6 0x277c32a86e309aa) (w 0x266450385e30ec2 0x180469a89ab0652 0x26ec234805b0bfe 0xa64483877313aa)) (q (w 0x24944f181430b82 0x277a02dc77d12b6 0x11cc35f89990bc6 0x16c4f58d351356) (w 0x16e4f189bb0286 0x2d3c0a1c6650b55 0x45436942998c36 0x108e1d387308653)))))))) (q (q (q (q (q (q (q (w 0x11a636686f901d1 0x11ce16582d30b55 0x16e4f18d1f00b5 0xfcc56c82690679) (w 0x17fe3b587530dce 0x180656880070df9 0x8a42c888bf04dd 0x1b8e10082a28d9b)) (q (w 0x14aa37cc1e519c9 0x942295c7330f26 0x1dce1378273058a 0x22823bec68d0d35) (w 0xd12418c1ef040e 0x2e92454c387045a 0xdfc3be48bf84d2 0x1df61b28cec86ff))) (q (q (w 0x241e1b283d306b9 0xa92492c25d0b79 0xd7c1e583cf043e 0x30aa499c05b06ba) (w 0x1c743b94941803e 0x256e17687308ee7 0x9ca4bcc69117f9 0x18843564999855a)) (q (w 0xcc41118a0c9357 0x29c03049bb8452 0x1a441b886aa80c3 0x84e10987de9393) (w 0x256a4eac36502ad 0xe0c3a8495b85ee 0xea41d987308ea3 0x278e0fb886493bf)))) (q (q (q (w 0xd124f3c06304e1 0x1f7a4f5c2230726 0xcd436d47df8666 0x2b4608686e0941b) (w 0x16ba5c7c3d30d71 0x42c37045af848a 0x186c109410b82c2 0xabc13942138d46)) (q (w 0x1b860868be68d47 0xa921e6c05b0799 0x16c1ce42a580b6 0x2dc602d8b70873b) (w 0x2e2a540c05b1501 0x16c4b94b8b80b6 0x3e02d800e92e7 0x525c8c05b1721))) (q (q (w 0x16c00c401580b6 0x2e9602d8c4c8033 0x313a5f3c05b18ad 0x16c5714bfd80b6) (w 0x30ae02d8ca695c7 0x2c0a4c3c05b130d 0x16c1874b0380b6 0xc3e08c879880b7)) (q (w 0x28e442981fd1079 0x804106887a989b 0x315e00787e0989f 0xe6a642c3ad0e69) (w 0x7a405d439b8dd6 0x7a61918b5a8177 0x34ea068c16101a1 0x7f44324b5b841e))))) (q (q (q (q (w 0x315a418c83110f6 0xf3262bc019002a 0x321e20c841f062a 0x1e02653c07b04c9) (w 0x167a3c0c00f0032 0x5fc0e24cab8b22 0x1a7a057c11f015e 0x19a419e417f8716)) (q (w 0x311415483f2997f 0xe1c39a4ced867a 0xe444354d1b86fa 0x34be65f869c9a3f) (w 0x337a698c5910b41 0x71266fc20b09aa 0x186435d46358c6a 0x2a2c4f1887a9a6b))) (q (q (w 0x7ac0f9881893c7 0x21940ff881a9517 0x20c0ae4d379516 0x168e30285a29a73) (w 0x34ee07580f10fb5 0x34fe106820310e1 0xf6e1ef83db0549 0x33026a0c4af0d69)) (q (w 0xba45374d438d7e 0x34619a80d094df 0x35261c3822d0679 0xa923c0c0150f01) (w 0xb2c1274d4b8796 0x355612b835a9a9f 0x1aa26a5c3cf1a95 0xabc19e4d578c42)))) (q (q (q (w 0x1aa468a83f29ab7 0x2b8e3628ae29abb 0x5ae1ed816b0549 0xfca6afc6c512c1) (w 0x18843224d61981e 0x4840fb81569ac7 0x359e30289269acb 0x35a608c811f1309)) (q (w 0x22f2316c62d0b75 0x134445e4d6b8a5e 0x13542c74d6d899a 0x35c62af88bc9adf) (w 0x2dca058c1770161 0xb640e241778c36 0x2dce08c87a885b3 0x16ea6b9c76b0fb9))) (q (q (w 0x7844144d758c32 0x358e6078d629aef 0xfe26a9c6071aa5 0xb3c3544d799ae6) (w 0x35ae29b8d6a9af7 0x22f26bec3e50d71 0x35826bfc5530aba 0x47c1874d61876a)) (q (w 0x2dce08f8b72861f 0x9926c0cb670859 0xb5e146828905ae 0x22f2441c8830c21) (w 0xf7c1b04d838996 0x3616267858e87bf 0x1e1251ac7b71469 0x33da6c3c11b024a)))))) (q (q (q (q (q (w 0x5b40cd4cf78ac2 0x362e1ce8c869b13 0x3636100839d083d 0x10726c5c2011b15) (w 0x8046c583d70616 0x363e1258c349b17 0x3212649c3051925 0xedc30e4c85874e)) (q (w 0x364e3da80429b23 0x364a4ddc2271375 0x167c3d987ab0e56 0x364e19885910452) (w 0x1b561ad86d51741 0x1b9c434c9eb10d1 0x2e865d88b0c93d7 0x27b26cac5e11399))) (q (q (w 0x23ea6cbc9cd0bb2 0x23244e84d999776 0x26f42eb89b49193 0x36762ef88549b37) (w 0x367e6a5811b06b9 0x368648185e513ad 0x368e3da8a1b0531 0x6400780150f09)) (q (w 0x369e0b9851a9b4b 0x1ec4655c5c91955 0x36ae52b8b0c9b53 0x1aac35383ab16a1) (w 0x18c11e8b149b5b 0x277419880429b5f 0x346a6d8c2291292 0x1d3430e4d1b8db2)))) (q (q (q (w 0x96c1ef4db3957a 0x48431a8b1284b7 0x88c19e43df87c6 0x2c2e0788b0a8c6b) (w 0x602589cdab15d5 0x125419f4dab8a32 0x26126dac3310762 0x4845b94db780ee)) (q (w 0x22ce2e488b296e7 0x1b826dcc67118bd 0x7c442d46e18d06 0x337e0418cde90b7) (w 0x2eb2508c67d1421 0x174c6ac4bad8b96 0x283e33c8a0e9ab3 0x16ba55ec6811579))) (q (q (w 0xce456845af8d02 0x150633c854095a3 0x2b8a085c4db0215 0x3840684ae3840e) (w 0x2c600880b081a3 0x367a6c5c3691b15 0x3402d4d9f802e 0x103e33e840e80b7)) (q (w 0x354a057c011015d 0x1b0c4c44d538bee 0x368e33c8da29313 0xa623b6c2490ed9) (w 0x17246c942998cf2 0x10e11480429b27 0x36ca109c6a50425 0x72c5b146a58cfa))))) (q (q (q (q (w 0x36b633c8dac96c7 0x2b42002c6830009 0xd946cf44db89b6 0x16e104805a95a3) (w 0x1db2057c46d015d 0x36a43a1476d8d02 0x1ed439480429b3f 0x35c62aa8d709b53)) (q (w 0x5ae1ed8b9b02d5 0xfd213ac2750c51 0x1f40aa46299626 0xb6616c83e69627) (w 0x23ea5cdc7d90e9d 0x36744214db3904e 0x172c2e989089b3b 0x36cc2ee89009b77))) (q (q (w 0x327c6cc4901904e 0x17144ee4c9f9776 0xd9c4b94d9993a2 0x2dae29d8b6a9b67) (w 0x36f642a85c510ad 0x36fe2ee85c51329 0x36fc4c985d11389 0x23bc31585ba9b7f)) (q (w 0x3ec5084dc1843e 0x266c2e589949b87 0xd14117884c9b8b 0x29dc3f248a99152) (w 0x13de27b884e8fcb 0x138a6e3c4cd0b11 0x13f442f4dc98072 0x24c07b81a09b97)))) (q (q (q (w 0x373e05681c49b9b 0xaa43244dd18abe 0x13ec4274dd3855e 0xf2614983c89bab) (w 0xe4e1c083930e69 0x18a26ebc4870871 0xccc19f4dd9876e 0x2c6e0778b1a9bb7)) (q (w 0x16fa27ec4ff09f9 0x10bc43a4ddd8952 0x1dce36887729bbf 0xcc411482230009) (w 0x62002c34701aa 0xcc46344de1953e 0xdc01980c098d3 0x53c23440c18872))) (q (q (w 0xf0411f8ad888d3 0xd9c08d89709bc7 0x379e07086d89bcb 0x1f6a6f4c36502b5) (w 0x2fca6f5c0ed01ea 0x139c1094bf3822a 0x1a4461b834f0d56 0x286c4dd86d90776)) (q (w 0xd12109c33117e6 0x30f2273c875167e 0x39c36c4b3f8e6e 0x2aec1a24bf381c2) (w 0x18c06d82731577 0xe4a61ec15b02ae 0x125423d439397e6 0x2fce198847a892b))))))) (q (q (q (q (q (q (w 0x10a6f6c0e708a9 0x1ca43dd8cc701ce 0xcc43a5874f14ee 0xb7616e83e49bdf) (w 0x1c641a80711339 0x37c614a829707d5 0x1cac3738941198d 0x8a46c98cab0f66)) (q (w 0x364e12283310b92 0x138a6f9c2c50611 0x10bc3fc4df5891a 0x37e62a98cc09bef) (w 0x15ba6fdc4fb1341 0x38c67c456f87b2 0x375627f8dd49bfb 0x3712500c20d1401))) (q (q (w 0x34c07c4bd597aa 0x3e617489e681a7 0xfc24f3c2ff0b25 0xb7c32b43f18ec6) (w 0x1cac12286cc9b8b 0x23a627c88e88d9b 0x304e1148c130d99 0xfba6ffc2eb07f1)) (q (w 0x37fa134ccab04d2 0xc4c15243ef876a 0x2eb430d82688627 0x1fa43da87eb0f5a) (w 0x368a134c7f10fb2 0xbf46424bad848a 0x27a2655c3fb07ea 0xbd41fd4dff9822)))) (q (q (q (w 0xb4c31342f5871a 0xb4e33389ff0d4e 0x6360c6818b0eb1 0x4ea1c6c02708d1) (w 0x434194413b81ae 0xca61d386f2821b 0x253a353c0e10eb1 0x21f24ffc9550bba)) (q (w 0x17444274e018bba 0x25742eb89549c07 0x381e27d89189c0b 0x23ea704c4fb1269) (w 0x13ec4ca4e0b89f6 0x383e10585889c1b 0x2d3a708c0f30521 0x4c41b04e138cca))) (q (q (w 0x342e1c48d0a8263 0x1cc436c810d18dd 0x312270ac3a7190a 0x264a624c54b0226) (w 0x106c4bf4e1789f6 0x16e458c85ba92ff 0x26d42ee89909633 0x386e1da83f29c33)) (q (w 0x232a098c25d0261 0x11a212ec8d50bba 0x30b44df4e1d819a 0xfec526847a985b) (w 0x1b3a526c1df0712 0xcc3c246cf90ea 0x331270fc15d193a 0xeec3554e21847a))))) (q (q (q (q (w 0xdf419e4e238d22 0x306438e822f0de6 0xd3c08a8d49049e 0x1d4c3738ad90dc2) (w 0x1b0452341158662 0xe2c5784e2587a6 0x38a628389969c4f 0x38ae4cb85011371)) (q (w 0x38a442c8129174e 0x27a44d4893f13c2 0x38be3f686869c5b 0x38a642c8e2913c1) (w 0x38c64918c7512b1 0x1ab23bfc9750efd 0xd6427883a50a76 0x2e143bf815a9c67))) (q (q (w 0x17a44cb477f8252 0x30444078a8d0d0e 0x304633884f10a76 0x17ec2fc85d31871) (w 0x4a46088a788bf7 0x304253cc93f13c2 0x2202608c9e10252 0x80c3b589591a16)) (q (w 0x229c1d28815041a 0x322c1ac8e330efe 0x4a42fc82571bca 0x342c52b86a88eff) (w 0x80c4538881076e 0x229e2fc85fd03ee 0x295e0948c8902b5 0x295c10688a712b1)))) (q (q (q (w 0x38ac4f086710efe 0x27844918c11120a 0x38b4714893f14f2 0xedc713477f9352) (w 0x8fc54c48a783a2 0x1dec2908468920b 0x1bd252bc14f0da6 0x18fc63a46f582c6)) (q (w 0x1b9c50d88070d52 0xcc419f8db50e7a 0x371a53cc67d0d12 0x179c64d4a998abe) (w 0x29361808a4c9823 0xd420f4c6c503d1 0x37c0728905020a 0x19f46774c398662))) (q (q (w 0xddc0ca817899df 0x113a0cac1b501ae 0xe243fb41b599e2 0x22660ed889886ef) (w 0x2e3a02fc05f06c1 0x141c4c74b8f8aa6 0xa2a713c8511b8f 0x195a042ccd9010a)) (q (w 0x19c44d94e29895e 0x91e12382709c57 0x2692716c3c51aad 0x23f44d78e358bbe) (w 0x129400a844e9c6f 0x330e2ab8cc29c73 0x4e271dc55b0271 0x14c45834e3d8012)))))) (q (q (q (q (q (w 0x18cc22285b89c7f 0x37f61cb8dfc9c83 0x390e30486051889 0x167a535cc8514d5) (w 0x203c3d687b9117e 0x2c8c30d82e3101a 0xd72171c6050b22 0xd9457148bf87a2)) (q (w 0x18d61ca8634990b 0x362722c51f08c1 0x10b42764e47825e 0x392e29d832c9c93) (w 0x2a343d78b470d0d 0x1eb432e8cd6968f 0x2d1c40086950d36 0x39362f48784968f))) (q (q (w 0x1d82727c5010f09 0xe2433d4c5198a2 0x19ee1c5867a9ca3 0x1062729c2330505) (w 0x7a272ac207073a 0x121c5fd41e983fa 0x158c62b4bfb88c6 0x87c2df4e578ad2)) (q (w 0x396e538888e9cb3 0x1e8a72ec38b07e5 0x1ea41d883af1cb6 0x5c72dc3a5089a) (w 0x397e10f8013001a 0x1a243388a2f0d51 0xd3c19888b89cc3 0x13c464680fb0f52)))) (q (q (q (w 0x4c00680170ab2 0x323433b87a89cc7 0x140446985591cc6 0x343c287f50ea6) (w 0x1ea2731c0170026 0x140433b88d319e6 0x39843d18e630d0e 0x16ec30c8e5f04ba)) (q (w 0x4c0068785043e 0x97646c88eb002e 0x97472fc4fb119d 0x4c00687850f12) (w 0xe2c45c425d802e 0x399672f87849cc7 0x399e00b8013001a 0x151c734c4811a21))) (q (q (w 0x2b7434d89f91412 0x282c50d87a91442 0x1fa464684f10ed6 0x14ec24f87f50fd6) (w 0x1a24730832d0d0e 0x139446e88c51cc6 0x19c40098017001a 0x32346334e6b91d6)) (q (w 0x29c428088d30ab2 0xa8414d8e6b0f46 0x4c00b800d0f12 0x5c3c4821f1cb6) (w 0x153a633c013001a 0x319c73347978f2e 0x5c009800d0f0a 0x3982633c25d0b82))))) (q (q (q (q (w 0x156451088ef076e 0x140446984ed09e6 0x139430c85c1001a 0x97463c878511d6) (w 0x3400b878918ce 0x5c3c28e5f0026 0x1a7a12ec013001a 0x1e12633c4e30a3a)) (q (w 0x3400b8e5b89f6 0x13ca72fc8e70026 0x32560948c8d192a 0x166e217859b18cd) (w 0x137c00384430e65 0x23142cb850f019e 0x33e3da859111ba 0x29c42ac86bf1af9))) (q (q (w 0x33c3d28add0f46 0x8bc2cd8b471906 0x1eb45058ad50862 0x1fac3f480db0dce) (w 0x398c34387590fea 0xcc428088d311d6 0xa8414d8c950f52 0x1e9c3c486730b4a)) (q (w 0x16440098017001a 0x2354465825d0b8a 0x237c34340cf9172 0x103a14dc5d30ce6) (w 0xec414d86871862 0x1e5a14dc2450ce6 0x126c53142a18c46 0x239c72f80ce8887)))) (q (q (q (w 0x12c40e240cf9082 0x3cc67e801a8937 0x4c006801701b6 0x165e28088ca8a1f) (w 0x288452945c591a6 0x1394420800d111e 0x55a399c59711a6 0x143c45a80fb06d2)) (q (w 0x1d4c3738abd069e 0x232c2e886870fea 0x234c399820d0786 0x1a0406788410b2e) (w 0x113a287c8eb0662 0x4c2768597894a 0x83436185590b1a 0x1e8c2e280cf1082))) (q (q (w 0x4c00680170a1e 0x143e4738e670b4a 0x2612171c5c905c5 0xd943f788cf1cb6) (w 0x3400b850f0f52 0x22e406788410026 0x1716657834e8a1f 0x1cce36185590b19)) (q (w 0x1fba447cd791935 0xe5c47c47ef86ca 0x23161dd8c36916b 0x2356465850111cd) (w 0xcc439e8da90e85 0x237e29a84e291bb 0x4e42cb81fd16f1 0x1a92529c4f109da)))))))))) (q (q (q (q (q (q (w 0x12242c546a58786 0x319e2838784986f 0x319c4c24c83819e 0x4c00b800d1937) (w 0x33f664d80ce995f 0x15446bcc52d0b15 0x36a62a88cba9afb 0x180c5224e6388da)) (q (w 0x39ae3028b469ccf 0x39b618281e107f5 0x232a737c53b13f9 0x5c00689850bc6) (w 0x14b423a4e718026 0x12946ee44758a66 0xcec2d14ddd843e 0x5c0068cfc8677))) (q (q (w 0xf4c35d4cfd8026 0x15642278a53095e 0x377423a4a538d86 0x83439988d90b16) (w 0x1b0c65788410a1e 0x2354469855919fa 0x5c0068e5f0f4e 0xf0c6a24caf8026)) (q (w 0x323407d87a90662 0x322c44d867109e2 0x14ec574889a99fb 0x1fbc3d48cfd1916) (w 0x2354469884111d6 0x397c3d38e710fc2 0x344c28caf11de 0x26146338013002e)))) (q (q (q (w 0x23560098017001a 0x320a475c55b17d5 0x5c006898511aa 0x48c54b48d58026) (w 0x172c30d8e6091df 0x235421684f2952f 0xcc41c58ce297d7 0x13cc71d8cac98cf)) (q (w 0x320e09e850509da 0x1ea2657c32d0f31 0x13940948a210786 0x32b42808da49443) (w 0x28865108bea99fb 0x1e1a5f5c5070f99 0xb8431b478791aa 0x2612170c5bd0b72))) (q (q (w 0x1f3423284711906 0x2354216846b1442 0x1a842f982e09443 0x18ec46a842d08d6) (w 0x1e62510ca2104ae 0x286c276853b1b72 0x19c4641c6870fd2 0x16fc30c85c1130a)) (q (w 0x11ac35082e11442 0x288631d88d5085a 0x10b44c285cb1905 0x1f0433c861b11aa) (w 0x173c5d64a219442 0x172c17087c0975b 0x11ac216863b0b82 0xb864c286a111aa))))) (q (q (q (q (w 0x2614170853b195d 0x235421684ed1442 0x1e8c2ac8cfc85c3 0x11c4232846b05c2) (w 0x10b4276898511aa 0x36c5c342e191aa 0x288618186488f83 0x2cc41ca822d197d)) (q (w 0xe646b18a62970f 0xe162938521070a 0x11ac17084fb1881 0x261446a847108ca) (w 0xd9c68242e18f0e 0x157c0fb80ae88d7 0x1e1e2ab8cf0815f 0x28f2641c55119e1))) (q (q (w 0x74c5414a3d841a 0x354c1cc869a9507 0x135448b4caf8e6e 0x1a8c34d49178d8a) (w 0x2e0a351c39905ee 0x1a245228d13070a 0x286c3f58a0b0c0a 0xe163f887d90fd2)) (q (w 0x32fe08d81250f4d 0x33f603d80810f4d 0x33de35f853519ed 0x34164a483310939) (w 0x29dc5058b1f08f5 0x2cd60f28b34963f 0x34be53b8a0b1a5d 0x351617f81d307f5)))) (q (q (q (w 0x37226b1c24506a5 0x12ac05f4dc9807a 0x15942784ddd8192 0x397e1c58b2c9c77) (w 0x397a738c3011cb9 0x39ce4a484c10662 0x26ca527ca4f0e89 0x316466d4e759bf6)) (q (w 0x39e628089c29cef 0x163429685331c71 0x14044d04e398b16 0x2f7e0978bde9cf7) (w 0x39f629c8531001d 0x14c41008c7d0331 0xe5c1c5888b12c6 0x27dc34387eb1a5e))) (q (q (w 0x24b411a82970572 0x372446880390a3a 0x218c0918129111a 0x232411b82210a0a) (w 0x14cc296800e846f 0x141c4d04c7d9b92 0x3a0644688631cff 0x8dc4e18b5918fa)) (q (w 0x195447c89f0846f 0x12bc2f882b3057a 0x24b411a8397094a 0x14d42ab888b09da) (w 0x3a046e48c7d13ee 0x3a0e11b890f13a2 0x4a4742c50510c5 0x1fa439587b51b62)))))) (q (q (q (w 0x24b466d86870fea 0x8dc464890f13a2 0x8e400e8e831386 0x27c42d9825e846f) (w 0xdac3648cb5089a 0x12240db81f512c6 0x14542568bf50ae2 0x372427984f113ee)) (q (w 0xc4487815502b2 0xaf4742892d0072 0x8e411a82950566 0x27d411b89d10aea) (w 0x31f42ab84f0846b 0x8dc11a89c30472 0x1544278423593ea 0x39cc12b8360846f))) (q (q (w 0x71c103896307d2 0x113c06c817d0342 0x252211cc8b10f46 0x141c431846b15aa) (w 0x16841cb87b30dce 0x27740cf85911116 0x8e400884491b56 0xae415d89a11526)) (w 0x12b42ad8295052e 0x13cc278892d0476 0x10bc4e8822109c2 0x4611b89f7007a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749017621098016838501415330152333316),(3,1805979735667294212),(7,119860593524869),(8,42207552940705663315613474314567794809),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,128450877253388956818538501),(22,6789194545579405975685),(26,55617081717386495296446597),(29,64987031690746704375783572),(33,7261835529744121302002566739337220),(34,86441664369572614550798343),(38,130868802688602808906743815),(43,113260906135695),(45,58337533764408135539343493),(47,896320791733518471),(48,59847953106111429574983815),(56,79172890468361),(66,574459795310133834047684739206),(71,126035128835749417312296977),(72,9887945740058838016004),(79,4462669916623847844076646281920645),(85,57430433512784046031290513),(87,8301967165713808564359),(88,68010157747890537482051728),(93,3211677551755978414082067196615399095620698120),(96,7674764377299790995598),(103,12886237208),(104,130869245478019521155612691),(105,702645114888167556),(106,1491011),(124,10921269704093625294886),(130,14647012062339038109700),(131,7932969247039242313876),(133,129660504112334830194294803),(134,14647106643980540108804),(138,39553203948530946810815529063941601174741299085352),(149,100615985537171),(152,1040435979809448071),(157,7896026205551691227270),(161,108203399286036679835312166),(167,548888),(178,2150128559605231334346751075393563),(181,4503148070054836992469201363058833),(184,986374640124461203),(187,886403456061535570322036416582),(189,11806488200064943775769),(191,14020088505352482988085),(198,36573843384974869593858077),(202,103914654621847),(215,9371954918371362455710),(218,1035949974515990727),(223,118210789040281),(225,9445746397715199697049),(234,711654512695975969),(238,131947905556497),(241,711652310518341665),(244,8892344059559316627615),(252,9408924951217557463185),(265,2531914614652310699025165945380775968912020309386027220996),(266,224307217989731),(267,216060880781411),(268,1148550411231920335),(269,990879889489035325),(277,107598382910851807147368453),(280,10773348923201055662084),(282,1144032514127732862),(283,123709756727446),(285,11544076420),(291,3300654586388159899674493626128887333768986628),(294,262460819745340580137078677510),(295,10847144907794660253702),(296,10847144912193109417990),(301,1040432130981879958),(302,864780748921446502),(304,14429773959),(305,1035923583082487942),(306,1035927981531652230),(308,933445177480570523726381883433),(309,14765162637),(314,311994441502579288907440308268),(315,126457663250599),(316,38387859353240412604325917),(319,7932928714642595979400),(320,37783101291044110716018729),(328,990895282853224596),(329,1806001728584532012),(332,945894393560867997995703713830),(333,4361089485184754108492433230061609),(335,1711437685778645052),(336,172881887584468717800025651669693069017118),(337,828750302903738518),(338,102266259734690),(341,2150158270771006118243477641109550),(347,9445818464106941382829),(358,11437512780695877312527),(360,314474553079777614694311190581),(361,7748786679091443709134187568717902),(362,128452426897000134244352014),(363,574473698252265855907775185030),(364,5152281742740121750094793346826382),(365,1144046262788145329),(366,7084410014100092149918),(367,1144045712428351662),(368,80273342496881),(369,314474553264290111771061764137),(370,131403989049519),(378,11806208965891655467037),(388,277330607695589446404865884176),(391,716156463525953660),(393,8892168410377017901201),(400,968375085223272584),(404,118780872779649556926545964),(405,111225344855152481960271920),(406,4686036011203080994878),(407,6789122479188201316487),(413,7220847338065807797775501864902677),(421,1396149973036613654),(425,11437512780696078565398),(441,130870721258093759498174490),(443,314473343821745462803484106781),(447,1711436585125814331),(450,62642445476904501575201048702302568477),(454,1365185175439622160390),(457,262463237855265752723526688774),(461,262462633392378466706752110620),(462,869298643609600157),(484,311992928758686608703401328670),(486,1148524020670759074),(493,860288145685758111),(495,631421964071222991588758380697),(499,5152281742740121736583994464714894),(503,11806488200064071442464),(504,15347983837391013412896),(507,314474552120375782775898505247),(519,13909417040410885677094),(525,13208440776058102145091),(528,9371954918370355814558),(529,119687567144360528807575596),(530,124824616379946375282081811),(533,887298196832829572),(534,896305396087570564),(536,107599010100150317097787465),(538,1459208065542299652),(540,13691822212),(542,108203214796074095909396553),(545,2150170653798176453410861072367660),(547,38388006967726499579748405),(549,126458200178887),(550,968378385771577497),(551,126457663250566),(552,126458200121478),(554,11363649242107861958661),(560,15053020595190753755202),(562,923326993851793540),(564,1033125766064871882756),(567,69521167655622367090229396),(568,986377388634980484),(569,108203214755541699262930991),(570,123709890871459),(572,113945870734198511432958029),(573,11363649245956354228265),(575,11400556267445663858724),(577,13208440776058035019846),(578,1080990362929848372),(581,9445818464106941358256),(586,250083535267882063511752671273),(589,67103020836979225140650134),(590,257522057164172478927826354196),(593,128452427041132916653998094),(607,126457663250575),(608,1144014365272825887),(612,1040432130579177622),(619,4868332964280174423327107244474504),(621,15827698258648691277843),(623,1801489334743490578),(627,8458527442281703817503829112725540),(635,83569393983512),(638,712729),(641,794649),(647,10939588632),(648,1801492083522560018),(661,2515281263158786803703400460992540),(670,122408425186410819356295234),(672,14093884496543895789647),(695,9445881516149314166943),(704,11437373174605322534943),(713,26296534901074886576562205),(715,126457864577158),(717,114853413662641073013882917),(721,107599010140684363212816420),(727,108202919607636518030991401),(738,51510688419232639882833980058558152726),(749,7584161833),(762,77380144857966263972266129),(765,4464643549424525844518),(767,8782575531877776878563117842710569),(768,3456776133339973017135667135255494038388785156),(776,13429734148748914294828),(778,16108069068),(779,15906472108),(782,14093884491596093440062),(787,13503521126143398363182),(788,314465182133603519358027694100),(790,1085495069048692902),(794,11363757328498919055401),(795,1144046262788145326),(796,7674552683927042113669),(806,636367678234040732257176682636),(809,77380661380311127124476073),(823,9445881507354093740240),(829,4686035998006323879967),(841,7261870196599025378302320429162534),(842,940942028867007175288410374204),(849,63144333702548070753345090521059696648),(850,314470925933343350887830331423),(851,36573843236356081890598931),(854,1720444884026638398),(855,38387453479834795660148768),(869,9408879932265995960510),(870,8783169755489673232327282944024617),(871,2109620683221846651329439890481184),(872,1769950938648330244),(873,1787965337157812228),(874,633894820470041541673427067048),(875,111225787599526599590420497),(876,1823994134176776196),(877,1842008532686258180),(878,89464348029142593159110694),(879,15385147558008749203476),(880,1396163717401862163),(881,869295893689606294),(882,3514653),(883,3547445),(884,131949784834120),(885,1751958533056086060),(887,3481873),(888,3547409),(889,1769972931565568044),(890,1032478867289171909012273487901),(891,126941712344346214680379418),(892,11806353092076256960529),(893,3318037),(896,15532302638996890222600),(897,3514649),(898,3547417),(899,3318043),(900,833250047998459944),(901,3547421),(902,3383583),(903,2393557084698662332589892580884502),(904,3547423),(907,3252517),(909,3186983),(911,3252519),(915,3449129),(916,3481897),(917,3547433),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,9408852905719489896608),(922,1819512527466643500),(923,1842030525603495980),(924,14942340130748496445506),(927,72845455256526777146785932),(928,3121461),(931,115154169283443240294711316),(932,1441187618040832017),(934,3137847),(936,1387177408666705956),(937,3547447),(938,1787978535861379090),(939,1148550411701723343),(940,4464580473187998277652),(941,13245334269153927553118),(943,999917327058239608),(949,3547457),(950,108210298305266000844955695),(951,3285353),(952,3318085),(953,402911604467305548626650698080924291088388),(954,3514697),(955,15385134061506068627506),(956,15938536383717355175986),(957,14610298737421724516418),(958,9408708772936409096342),(959,7181353014),(960,981897982156013608),(961,80273342496868),(962,80273342496840),(963,123709488226439),(964,864771401797632064),(965,3383639),(971,2150173131189928875084353894891550),(972,80273342496892),(975,14056855885013754445856),(976,3514721),(977,1143994578694602878),(978,1080944183911415920),(979,963850593599782998),(980,819735405523927094),(982,3416421),(983,3449189),(984,3481957),(986,3383655),(988,3449191),(989,3481959),(992,13154099221),(995,4612235510912603635741),(998,684627416702812184),(1003,13614165527149926465544),(1004,3481969),(1005,1008886589873487968),(1007,124826092412243085021896757),(1008,80273342496820),(1009,657604719426961424),(1010,126034501659974902867107860),(1011,36574359943354027390402592),(1014,3121529),(1015,968380035038994585),(1019,38387859353240413409640479),(1020,107598382910851808959569961),(1022,716158662482231443),(1023,881506399096678750456002289705),(1028,14130714927699797540944),(1029,38387859353240412604334111),(1033,14130642861308592652320),(1038,85766269542453),(1042,38387195256937462955900969),(1043,8121032745),(1048,869283245211238428),(1055,36573843258876828940754973),(1061,114861087508177387602190381),(1062,51177427936563469212387987540404125700),(1069,1013428127618293917),(1075,4612194975767178092576),(1076,51177427936563469212387985891740778502),(1081,11806479192865823432736),(1082,126034354072493372836585513),(1089,277331515939669825596911108140),(1094,9371914347487110922366),(1095,2292184663456931848695686485114912),(1100,299617156655956188533417549841),(1101,711649014467035166),(1107,314474553411841525468658655257),(1108,51177428023221085793878941840464576518),(1113,13134545706772720951337),(1114,4612194980714175078429),(1115,126455112474729),(1117,83572547723273),(1118,119860593524856),(1119,869295895434485910),(1121,7268841412844082880644),(1122,14093884494345341984823),(1123,824242854582845560),(1126,8301904129062719357064),(1128,139650191532151),(1130,1335409),(1131,16107118697),(1133,117659958976631),(1134,93393320049403090404974596),(1135,123708212748436),(1136,14362787959),(1138,7708197100478707265419444872511524),(1140,15033376855),(1141,123709488029855),(1142,123159664599136),(1143,1013428126947205273),(1147,14362288225),(1148,4612194980714644938793),(1152,11275280489),(1154,2150098843603716459575852614696964),(1155,1148524020133732502),(1163,1085491220019945617),(1170,1044962120432017543),(1176,2150098845719447346883892655210500),(1177,869295895434592406),(1184,10920940888539839766533),(1190,38388006990255492161773599),(1197,14610298719827592028177),(1203,38388007003766291043885087),(1205,11437553330685045284895),(1207,1153045214430617760),(1208,1040432681274646678),(1209,9408668240540165488790),(1210,968374535467376775),(1211,36574359943354027524718624),(1212,14093884494344268242975),(1213,14093884494345342033979),(1214,13577312602188096593959),(1215,13208949690512576405571),(1216,756688860038086696),(1218,80273342496888),(1219,869296994543542434),(1220,140202833617055),(1221,34714098371530974360876913147404806476809793323014),(1222,299617156988173228844136005649),(1228,89464532510089730620424200),(1237,14093884491595489198127),(1245,421971238626495623837783361260723659489286),(1252,14093884494344268259387),(1258,7121267459154894831764),(1263,14610298723676822274079),(1265,725163659088871452),(1267,215421213909605466986906886161),(1269,71946615370702779726509971208621162502),(1276,11806208974138932191261),(1277,14093884498194169839678),(1278,14093884498192558907423),(1279,105561237299264),(1280,9408852908468268966041),(1281,140202162643142),(1282,7261870196598804012851693875413014),(1283,3383607),(1284,14093884498192760234015),(1285,3416445),(1286,15089733919010300411908),(1287,14093884498193834369086),(1288,11437553318590417379350),(1289,5645320753929161023537),(1290,11437512784544503603222),(1291,11437373172956055117855),(1292,122060220391577),(1293,3383679),(1294,3137917),(1295,38388006873161902319960095),(1296,111225344855152482161336337),(1297,3121521),(1298,314474553079800153585719410768),(1299,11363464594523139842073),(1300,8301863582922177691784),(1301,7121271962204766388360),(1302,108203214782563847118823494),(1303,210564597858408),(1304,725145517147291678),(1305,3121473),(1306,15348154995619142377510),(1307,833250051756654632),(1308,869283249036984350),(1309,455608181404255965171851526174),(1310,9408852909568585900185),(1311,1148541614803132575),(1312,257522055762161382530610438152),(1313,2548021),(1314,1711437685778645084),(1315,1153061708514517182),(1316,9408668240539762811030),(1317,833201119059836952),(1318,279804977834402324929709416477),(1319,11400524738399579013152),(1320,833231906056503320),(1321,5172583969359257582630027780046982),(1322,14093884496543291547703),(1323,20771337599837721755763337266649415684),(1324,2629943),(1325,2576128490155799620174094440783916),(1326,6825997952931338715164),(1327,1387138925356941332),(1328,9371806280889343991966),(1329,262470492037476332793191841836),(1330,968375087236718727),(1331,101167351906367),(1332,3088693),(1333,67128407373934418065678652638176313366),(1334,17046626391),(1335,1441256895997812768),(1336,140202162249881),(1337,5866771764703841648776),(1338,84122639171612),(1339,3416373),(1340,2576175538828136249009048058765332),(1341,833258850064728118),(1342,684613671397957656),(1343,1080947481573662744),(1344,1148522920622260386),(1345,38388006850631808615440401),(1346,725163659089150004),(1347,7895931627206777421888),(1348,725165861937872960),(1349,725166961448943632),(1350,3449209),(1351,1080963974248079414),(1352,176479737397352),(1353,139646433435753),(1354,8301741982433502462088),(1355,4686036011203685048382),(1356,8302025738897511932049),(1357,107900983300638041969311782),(1358,9445881507353287975065),(1359,999920078253432979),(1360,703187724824897537175839735820),(1361,12685009052),(1362,1040445326731427912),(1363,38385793119740276106379296),(1364,38388007003783336762769468),(1365,1391681012522254396),(1366,14020097521897922011165),(1367,314474553411886585107184074812),(1368,314474552304843223513463930918),(1369,711647912471830561),(1370,1711436585126060123),(1371,111225344864159681416273961),(1372,38388006873149807692054560),(1373,1337602078234935316),(1374,11437445230550093045801),(1375,6789122481387425824901),(1376,37783433282875301464260644),(1377,37783433305389451108974621),(1378,1148541614467588255),(1379,13540387581146570522690),(1380,2271904730338006202848682145497134),(1381,1711436585125765173),(1382,38387896201690914952200230),(1383,38385793119740276307787798),(1384,869295344940425363),(1385,1724948484660625468),(1386,1387141674270367780),(1387,13134635782615975370788),(1388,11437512784544503603238),(1389,11437553318590417379366),(1390,1711437685778513980),(1391,38388006895662307465281567),(1392,107598124629397786098835497),(1393,72846082535910472508784797),(1394,1080963974516547638),(1395,122060220211335),(1396,38388007003775639509983263),(1397,19647332235247982129446932),(1398,633898146676441616215547707565),(1399,981897982155882520),(1400,37783433354935644885319712),(1401,37783433354935644281241632),(1402,11363757335096190189604),(1403,1441249191900184608),(1404,15638249513),(1405,14020088513049064480837),(1406,123709487833235),(1407,1040423327975784488),(1408,11806479192865621934111),(1409,1013429776952729733),(1410,999920078253449373),(1411,1148538865956675741),(1412,79172421296209),(1413,66497856775238581711151237),(1414,1720444882952634419),(1415,8855148793948214386743),(1416,38388006873149807557795872),(1417,5903647236803349586053),(1418,89464237222577360865640456),(1419,14429184023),(1420,1071984270166900942),(1421,8117414157133750182035),(1422,62870636653085369849487502),(1423,126035128835757662777286697),(1424,15790975927630359339028),(1425,14093884498193834369118),(1426,1387176309222187028),(1427,105565801250971),(1428,828746454008922145),(1429,93696104744499372399837215),(1430,19647332235247982129479712),(1431,14020088513050473963612),(1432,14020088513050473570349),(1433,96718234826099057001496593),(1434,11806353092076122742801),(1435,7084252354570109820981),(1436,990895282853224581),(1437,26296424243129542303277076),(1438,8302025743298779676831),(1439,277332120402588641210264829996),(1440,3002106140506260349597222644973585),(1441,8302025743298712887456),(1442,11806479192864883712025),(1443,37783396461468940560269372),(1444,14093884498192089227295),(1445,86869539627038),(1446,881506399244266231986032771092),(1447,14093884496544566927454),(1448,314470321470415540720478142508),(1449,5192891141994123632034088530215056),(1450,2535581006341135292622127065735221),(1451,1607853794636169276),(1452,127008694264015),(1453,9445818456959444590737),(1454,118210789040275),(1455,968374535333118072),(1456,1148541614467588279),(1457,389300641935232441916208542080267184160785),(1458,1153061707440439455),(1459,109413756493959),(1460,4259615214973086965939501976721855834537443372),(1461,1153045213624393821),(1462,828754151395762311),(1463,14093884498192089145375),(1464,633883637574137181230851162269),(1465,716156463525953590),(1466,1153045213624926303),(1467,9445818456959444705440),(1468,9445746393866908729503),(1469,9445818456958974943392),(1470,9445746396066401747101),(1471,69520245219352135804977305),(1472,126035017979635242799374362),(1473,14020088513050473963580),(1474,828750302635278469),(1475,114859316620751259287593005),(1476,120956212289669),(1477,633898145016036472505312231584),(1478,1040435979876753583),(1479,9445881507354026451127),(1480,633883637721715641268445642897),(1481,1148524020201087142),(1482,126451958226985),(1483,9445602261633180622909),(1484,1040432681274491015),(1485,3023159),(1486,38388006873161902521286687),(1487,140754602672239),(1488,115459204999266211096936499),(1489,9445818464105330507885),(1490,9408924967160811716770),(1491,140202833797270),(1492,963870386419851397),(1493,828762946816958503),(1494,124826276857168573564903465),(1495,140202632265839),(1496,101167352037439),(1497,8121098345),(1498,72846082459336082153635976),(1499,63477898215840277688793395428265082942),(1500,14093884498194169970750),(1501,131949516365865),(1502,14093884498192089202719),(1503,14093884496545103724606),(1504,100063679160374),(1505,131949717823593),(1506,85770296107069),(1507,9445818456959444811983),(1508,11274616857),(1509,819741998432395327),(1510,8121032756),(1511,8322490473),(1512,122105677222655503525879852),(1513,1148550411030372511),(1514,131956831363177),(1515,7047444454062500708488),(1516,77380661164109754017374368),(1517,126035128867289459990429732),(1518,115461787282202461265649695),(1519,9371914363979785339006),(1520,7261652348470038079608838326902822),(1521,707149264137011320),(1522,968361341395042451),(1523,1085473625552068770),(1524,9408843898520101027960),(1525,5608467797629438206025),(1526,77380144857966262831538351),(1527,981897982156210240),(1528,14899929111),(1529,11363649245956488470569),(1531,77077913200374231879385247),(1532,6789194545579406041221),(1533,5152328797761643523429053203087534),(1534,9408924972108614082722),(1535,93696104730988573517668377),(1536,107599010140684363347304516),(1537,999917328669024391),(1538,25502244924),(1539,14020097521898996146236),(1540,1711436584052031547),(1541,1711436584052023325),(1542,968361341193584760),(1543,14093884496544902029359),(1544,111225344864155832655675433),(1545,8783169831047536958241606363160617),(1546,262474118076930293647676858374),(1547,93696104699460627078701094),(1548,252559716987521837668862312452),(1549,1711436584052072507),(1550,108203214755541699262603271),(1551,108203214755541699464142895),(1552,11806353092076257116189),(1553,77380661380308928101482672),(1554,9445881516150925017278),(1555,8322490465),(1556,11806488233050628382752),(1557,9445881505702342918306),(1558,15033368663),(1559,968378385771577503),(1560,118207567093831),(1561,118203875909655),(1562,262463237744553761983627837444),(1563,9445746397715266904224),(1564,4427119891651573693960647503465179189317148693),(1565,2271899778577775274351287710793772),(1566,30575489467444639920810319109345845284),(1567,968375087236694169),(1568,981902380337037398),(1569,1724914395572043808),(1570,51177306242105847302383458256748167174),(1571,732917933985560745725237952520),(1572,15237582609869884022815),(1573,10201530465),(1574,869283245211238424),(1575,869283249036984348),(1576,11843381719552337100862),(1577,14093884496544365264951),(1578,1004420922859913246),(1579,119860593524788),(1580,127008022642823),(1581,108202698242201285109932073),(1582,963862685005815845),(1583,14093884498194169970782),(1584,66498484090639526938181777),(1585,1153061708514181295),(1586,72845455265533977341075596),(1587,309520675531379683284700364822),(1588,93696104744499372399779865),(1589,15906414724),(1590,11437445232199360462895),(1591,93696104915636158038458375),(1592,981899631557910648),(1593,140202431144134),(1594,14020088513050138124341),(1595,131407076188294),(1596,131407277514886),(1597,14966907031),(1598,123708883902597),(1599,3088737),(1600,828750302635163781),(1601,123709756727431),(1602,72846082535909921343643801),(1603,633902376256405123706484179104),(1604,1035951623782973577),(1605,123709487833241),(1606,122060220588185),(1607,314474553264218049226603929629),(1608,6789122481387425898629),(1609,111225344855152483302383633),(1610,1035946124077375622),(1611,126458266828934),(1612,115458614451227882764615720),(1613,80273342496793),(1614,828750302635262087),(1615,131952670613609),(1616,14093884498192559169598),(1617,111225344855152483302449200),(1618,314473646385435442613838397520),(1619,69519950026403262925840521),(1620,118210789040263),(1621,1000352269977598010409483690016),(1622,1008926177124515936),(1623,4561019643068894426825963467554573223954071581),(1624,14020088513049064284205),(1625,170982179258472),(1626,4612194980714980483113),(1627,122060220588179),(1628,15385147558008279416877),(1629,1035949974515990662),(1630,12886450351),(1631,7896030706402270937174),(1632,1153061708514517214),(1633,9445746393866841620625),(1634,100616455241791),(1635,11363649242107862130708),(1636,9445881514501254799550),(1637,9445881516150522241214),(1638,1148541614803345562),(1639,2924853),(1640,1153061706366836926),(1641,828746454143139973),(1642,7121271962204766388372),(1643,228706539716712),(1644,8560118009301034123397),(1645,139653412757623),(1646,14430101654),(1647,8892344046363163631756),(1648,140203236450511),(1649,292173496603584993957834391574),(1650,11806208975237504303121),(1651,108207678930658481849253958),(1652,1153045214564450461),(1653,14093884498192558989367),(1654,3568538476257635046128936893837132156448686086),(1655,11437553313092724842521),(1656,14899929223),(1657,1148541614467506329),(1658,11806353092075787255839),(1659,1148550411231420573),(1660,1387141674270367764),(1661,11363487112521276694548),(1662,7895967656007152246870),(1663,9445746396615688069273),(1664,309521584181288422752305537053),(1665,8191322730618124664967),(1666,42206680576711269266622535236520804372),(1667,89767428043307229095829545),(1668,309521584181328976592046358564),(1669,11806208975238309601309),(1670,72846082459332233862955144),(1671,64986552030352146263359623),(1672,262472305979671133941301526556),(1673,933445177517486532621052477519),(1674,13503521126143398363185),(1675,292173496529775496914805170198),(1676,77379554359468630516039833),(1677,2150098845719558045365482201071620),(1678,206716307046455),(1679,6198808639032118452264),(1680,828750302635261975),(1681,1693419988264558633),(1682,1697890048424689700),(1683,169882667630696),(1684,4259615217133407037068699517697311712884391967),(1685,11806488200064943783967),(1686,89464348029142593159110664),(1687,15385147558008749203492),(1688,13134550211474074664996),(1689,7121204408760111628421),(1690,1153061707239112815),(1691,725163654659670032),(1692,6789163015433339699345),(1693,8264848494286016135264),(1694,9445818456959444263057),(1695,1013398437112578076),(1696,1153061707239252167),(1697,1148550411634614494),(1698,11806208974137992667153),(1699,828750302635253896),(1700,11363649248705133297709),(1701,869299743725289634),(1702,36574359943344680266399752),(1703,10847144917140509089798),(1704,8301904129062719258757),(1705,309519165997544756919495245870),(1706,1040435979876753577),(1707,115457101795695841719599151),(1708,89464975227449398050234376),(1709,11363685274753373192237),(1710,4259940559476217273453168278638742062718500924),(1711,1157557610485874752),(1712,945882908765622199109221318703),(1713,93696104915636158239940630),(1714,8301863596116719902868),(1715,1080932637361348660),(1716,716156463525953656),(1717,1013431426018943096),(1718,1013429776952729720),(1719,9445818456959310102673),(1720,1013432525396369528),(1721,3023169),(1722,127558852329583),(1723,648557933122297881),(1724,1153045214564933792),(1725,115457101795695838296924199),(1726,1153045214363574432),(1727,1148541615004549240),(1728,7342632904284024488068),(1729,8892344073304957091960),(1730,9445818456959310471328),(1731,824242854582845512),(1732,66499000473372251483439244),(1733,77380661164101506740494489),(1734,633883637574105654933947916441),(1735,17614360195764928077432756408097587204),(1736,115457101755155197461012511),(1737,3984960646211910934569),(1738,65977744695337),(1739,131949449257033),(1740,1144040757646008425),(1741,1080987063992262752),(1742,756688308402987032),(1743,11400574282943886073892),(1744,8855473075661977755750),(1745,124826276857169123925016614),(1746,119860593524808),(1747,999920078253678749),(1748,8486515704233505439878),(1750,63473212966837899587181743815665393708),(1751,89466672481051857104838697),(1753,77075773283475643096572054),(1754,38385793119740276307787796),(1755,5645361291824506896504),(1756,14093884498194371297374),(1757,1080956277666685031),(1758,1035911485299957784),(1759,15436030057),(1760,1085495069048594558),(1761,11437661439067005837365),(1762,5192925804921273132636621099106478),(1763,117655865049113),(1764,14765301893),(1765,10201530455),(1766,8117414157133615865989),(1767,67103020796430335752716433),(1768,68009715161141307633746065),(1769,13577312602188096577573),(1770,10201538647),(1771,14027366532),(1772,314465182133594508309072961556),(1773,1387141674538803220),(1774,7637744768020833730696),(1775,126037785180420023637155881),(1776,8191345273908451582099),(1777,93696437024583479422476329),(1778,1040432130579177619),(1779,122406174444905658178387972),(1780,7121267459154894831752),(1781,1008890439170834528),(1782,11363649242107862032389),(1783,93997782959210404992327709),(1784,1144019320927789214),(1785,277330607695589446404731625488),(1786,130306893521044),(1787,107601666449312979251273769),(1788,9445881516150925041883),(1789,139646433435735),(1790,11363757329598631878681),(1791,1720514703551979614),(1792,702628069370306588),(1793,684613670861070360),(1794,1080969471806218304),(1795,8120885300),(1796,100063679012918),(1797,92367097618472),(1798,126451958202455),(1799,8302034753246813429905),(1800,990895282853224601),(1801,14093884491596093481054),(1802,231980319633815932900298316118758548457986450704711684),(1803,8120991831),(1804,123153423343712),(1805,11806488200064943915055),(1806,1033125767164584837124),(1807,59546385738499674921386056),(1808,100615380787239),(1809,14093884494344268242999),(1810,1148550411634352311),(1811,117657945710678),(1812,77380144848943670346965168),(1813,1144031961217425494),(1814,115457101795695841719476255),(1815,209465086230632),(1816,14020390255875379265643),(1817,945851176566060885467527635054),(1818,963836847757901865),(1819,117659019321430),(1820,9445768917363543564448),(1821,120410952949910),(1822,6715326495144419672197),(1823,140202430685341),(1824,1148545463832207567),(1825,419248647526212502388084480795719975976966),(1826,1010196854899879905402200621122),(1827,968374535534575763),(1828,8191322731717166416004),(1829,8227819882754733834302),(1830,5387052824449145184297),(1831,657599221734514785),(1832,4685909879623765975069),(1833,55617081735402543207481477),(1834,633893309312767021187264168093),(1835,1148540514956050484),(1836,130857387475107),(1837,657599221734514775),(1838,11806479192865823432752),(1839,37781330218939061262123040),(1840,4686036011203483729982),(1841,1035951624051941510),(1842,7895940630560291979385),(1843,1711498159052529756),(1844,269902968640626434001976442908),(1845,37783396483986938697121852),(1846,11806425149670160539665),(1847,14094316844858378477599),(1848,96718677764131257546350633),(1850,139652339056761),(1851,9371914345836769648759),(1852,1144037459111125065),(1853,139646433435745),(1854,121509860581509),(1855,139646433435673),(1856,9371914346386324177017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a040088e7b1385 0xd9c1af4011807a 0x16b411e8e7f10c6 0x336c11a84f30876) (w 0x16442d087ab0f6a 0x2744217822113ba 0x1644682423993ea 0x274411089dd0472)) (q (w 0x8d400880db085e 0x218a11cc92d13ea 0x112473f87a301da 0x366411c425f89e6) (w 0x8d4008803d04be 0x27d401e8e8113ea 0x147468489f68023 0x2cba01ec9f109c6))) (q (q (w 0x1b9c40183410f82 0x197c2cf87b30f62 0x8e630286630cba 0x1fac37387ad1699) (w 0xf434380db0fea 0x24b44fb86050472 0x1e8a01ec22113e2 0x258c077836314ca)) (q (w 0xe5c1c589491116 0x8e606d834514be 0x96427980510515 0x24b212cc5ed0892) (w 0x1b9c11080390472 0x8d454986870fea 0x14d473c403993ea 0x24b469783971116)))) (q (q (q (w 0x1fac01c84e30a3a 0x2a4c4d082210d0e 0x361201cc9f50022 0xe44fb42398a66) (w 0x372444684c88073 0x1a74283851d10c6 0xe2c19e86e7100e 0x27dc1108963125a)) (q (w 0x33645ef897084bf 0x95c12f832306c6 0x19744688cdb0bda 0x268401e80390cc6) (w 0x8d40088a9313a2 0xe5c1a2401193ea 0x145c0c0403981c6 0x6061c18904807b))) (q (q (w 0x464fa80111ce9 0x8d60cd8b270341 0x97e1c881db07f5 0xb5a159c3651a1d) (w 0x222a15dc28904c2 0x91454d42bd81e6 0xb5e2e485911166 0x23721f4c38b13ed)) (q (w 0xcc423d82d70866 0x3cc46f42d78d02 0x7640718aea88d7 0x127c35444ad8662) (w 0x11c50d8a5719d6 0x149c3b0802701c2 0xfd472f8aeb19c6 0x1a241988aa71622))))) (q (q (q (q (w 0xe441d884ad0cfa 0x13861d78a16895b 0x24a22d0c1d319c9 0x47427945ad9c0e) (w 0x129c2448c568b67 0x14b462b44a78a2a 0x2f145698cea8a2b 0x119c29b809e8f57)) (q (w 0x1f0617380b2813f 0xfaa464c3b71571 0x287459743eb86ea 0x1ada46fc68913fa) (w 0x14cc62b497196a6 0x29961058d6e943b 0x1f8254dc2ff1505 0xd82553c127023a))) (q (q (w 0x392255cc5ab047a 0x4b62788133025a 0x4ce3a987b90d25 0x1a4e26584cf18ad) (w 0x2b4e2c5858f0aa2 0x14b45698b7b1439 0x18141344a1d95a6 0x2b4e18a823a84d3)) (q (w 0x2c9e42285071231 0xb7a5a6c0731ab1 0x398a328c6510622 0x2d4e349857f19e2) (w 0x186434c8b6b1b71 0x2d4c32d86590c06 0x282c34486c5143a 0x1a1c3f48a1b0fd6)))) (q (q (q (w 0x19e42d6891b1256 0x24a449088f10ba6 0x356436a89108d33 0x1034208884500de) (w 0x23c4490820d080a 0xc9c4108a1d05d2 0x1a1c3fa872b0d32 0x16b448d86790d8a)) (q (w 0x24a449088f10ba6 0x1a1c134892a880b 0x174c48f8405124e 0x24a4490867911e2) (w 0x10162248ca884d3 0x2f4a206ccd10b19 0x2f646c644118ada 0x194432d45ad8402))) (q (q (w 0x2054099880e8ca3 0x1922099c67d0d52 0x1cca34cc5e705f2 0x1b561f6891d150a) (w 0xc9c4908b4d1041 0x24a445c82e917fa 0x2d36703891a9173 0x140448e8a851439)) (q (w 0x202e0e9880a943b 0x24745a9c5011231 0x2f4e280891c96d7 0x29125ecc1b518e5) (w 0x4d427a4bdf9c5e 0x12de25b87c089eb 0x1f0603580670da5 0x14525facdd709c5)))))) (q (q (q (q (q (w 0x140448d891d16b2 0x1456244891909f6 0x3982639cbc5107d 0x224c49683c3090a) (w 0x32344778a031222 0x141c27d88451236 0x315c34984a51232 0x24ac24484a70a5a)) (q (w 0x2d4c48e8515179a 0x129450144859252 0x14561d88c52894f 0x2eda349c3051015) (w 0x211630d87b51436 0x246e1bd8dcd1789 0x2aa25dbc43909c5 0x28bc30e4aa98ce2))) (q (q (w 0x307660e8c6e945f 0x1082629c43b0b51 0x2b4c144442188c6 0x12142c54ad38516) (w 0x4bc1af44858b1a 0xc9c36285f498df 0x339663989128beb 0x247c1c289270d8a)) (q (w 0x24ac235868710da 0x48c01984851126 0x24442788aa70296 0x2f344918915191a) (w 0x5245c44d058ce2 0x3d45c44149954e 0x34261db832c9713 0x2444264803b1226)))) (q (q (q (w 0x138c4958c8915d2 0x5245c487e101da 0x156c62b88930a66 0x341429d85570aa2) (w 0x9a4489403b979a 0x248448885f10536 0x15462c88f11952 0x2f3401d812700f6)) (q (w 0x1b0c672886c8077 0x121448885351256 0x52c09481491126 0x24b45d3855914e2) (w 0x2d4c48e8bcd0076 0x31cc436403b9252 0x1a6c6b3891e8293 0x14d4049891b19be))) (q (q (w 0x2474105815d06d6 0x282c1f680f50a02 0x52433b86870fd6 0x144c0b3414b9222) (w 0x1b6405081b3035a 0x25dc1c787350e0e 0x52c41081d30e92 0xcdc19c81490306)) (q (w 0x1d4c388834f0cd2 0xebc54886870fea 0x19dc00e8923122a 0x89448f41499222) (w 0xce448282f71a9a 0x24541a7834b066e 0x1a1c3fa87531246 0x28720a5cbcd0cee))))) (q (q (q (q (w 0x9c418189270d82 0x1a1c3fa872b0692 0x52c1e1892d0cee 0x8040ae870900e6) (w 0x3d45e681491226 0x2a9c00e89290076 0x224c094891101f6 0x13ac35d41678246)) (q (w 0x6ce360862b0b7e 0x249c26386051441 0x914490891f0366 0x24b40b38351047a) (w 0x1cc0a583a50786 0x1fd43a98709003a 0x57434387f10fb2 0x224c0a489130402))) (q (q (w 0x2a9c07a80fb0246 0x4a448886770076 0x1b520a5c929179a 0x190a0b3c4bb0986) (w 0x17cc30281671aea 0x24840d9891f124e 0x244c699823d048a 0x1f6407d81490e12)) (q (w 0x3d40ae86870fe2 0x2f3433b803b154e 0xf0c49683a51252 0x48c44981291222) (w 0xe6c5c1891e8367 0x9a60c1892305f2 0x9a43248605123d 0x1fac505870902ce)))) (q (q (q (w 0xefc1dc87f10fb2 0xd4433483c3125a 0x1a1c3fa87530366 0x524489820102ba) (w 0x3d407d81231126 0x244433b803b154e 0x59e4948bcd0252 0x3242698e570d71)) (q (w 0x59c49386c11172 0x1c241d283c3125a 0x57434387f50e56 0x224c0a489130402) (w 0xec07a80fb0246 0x2f3409489110cee 0x52c41080931252 0x18342cf414b954e))) (q (q (w 0xce4482891f044a 0xd3c1a5866b066e 0x1fac3a987ad0296 0x57438486870fea) (w 0x7449189150402 0x244c488867701ea 0x224c4948bcd0292 0x3ec55381290246)) (q (w 0x183448f414b8076 0xce448283990d36 0xd3c1a58669066e 0x1fd43f587531416) (w 0x2f3449189150d0e 0x2a120b3c9110cee 0x1b0c24241b38a02 0xf0c4968bd30ab2))))))) (q (q (q (q (q (q (w 0x6cc0ae870902ce 0x3d400e814b10da 0x2f340a489131222 0x4a409188931252) (w 0x24ac01d80fb154e 0x2e9c5b541499232 0x27ec495414b8292 0xf0c33887e91436)) (q (w 0x59e488814b125a 0x59c449855b16d5 0x24b433886870a76 0x2a520b3cbcd0296) (w 0x59c278422581e6 0x2f3468441678292 0x6cc48c42698a76 0xec489836502b6))) (q (q (w 0x9a449641b38292 0x21b453a8a7284d3 0xe442928aa88537 0xec13488930536) (w 0x52449581b3179a 0x52c4968167191a 0x2f140e687f684d3 0x322c112889310da)) (q (w 0x24ac0d98269123a 0x2f340a4803b02ce 0x2c9c494814b125a 0x5260ba8be48077) (w 0x2c120a5c6c50471 0x14c46c441678a62 0x18745d582988367 0xf641e9813884d3)))) (q (q (q (w 0xa6e3608c248533 0x1be217bc2050b11 0x282c34a42f98762 0x190c3ea83378f5a) (w 0x27a19cc6050bb2 0x27e101800b01e2 0x1a7c3328c1d1c85 0x1b9c50587b50d3a)) (q (w 0x1fac3f480e10ea6 0x172c34387590fea 0xd261cb83310cee 0x1b4a1a5ca6d1c55) (w 0x1baa1ccc0fd0202 0x1e921cdc3b30752 0x112449242e185c2 0x121646a88e28753))) (q (q (w 0x371a264cdcb135d 0x375442845139baa 0x13f428989ae8be3 0x1be60e888648dab) (w 0x1c1e41681d31141 0x26c43d2c4fb133d 0x109c21487de8fc3 0x189c3e5872f0de6)) (q (w 0xb243208481055a 0x31d4602849f0a1a 0x1aa41f9868715ba 0x1d8c3f58807177e) (w 0x1cf453b86e71436 0x109e1c586890ce2 0x18fc24f850d1591 0xfcc5df86a90592))))) (q (q (q (q (w 0x286c3fa876b0ce2 0x31d42408c050fd2 0x282c1c58add0d12 0x14cc3c044298fd6) (w 0xe2c5a346278a5a 0x190617f825e8c7f 0x2b1a397c20f1985 0x2aa434d8d5d0902)) (q (w 0x1a7428686890ce2 0x282c3fa876b0d12 0x1a1c3f48a1b0fd6 0x3984196849f0ce2) (w 0x254c6a1895c8f97 0x156423a8a3c8fbf 0x1114465850111a6 0x143c46c862b1cb2))) (q (q (w 0x4c00680170f9a 0x234a23ac8d511c6 0x4f42828299174e 0x3994009801708ea) (w 0xf3400b800d0026 0xd3c6a783508533 0x199467386bc88eb 0xfcc156869a9043)) (q (w 0x14cc45e438f871e 0x4846f4486d8a5a 0x22e66e084849127 0x368212ec25d11cd) (w 0x1b042b748d59b76 0x238e4748c2c8adf 0x1b52473c129197d 0xa5c02d46d5827a)))) (q (q (q (w 0x24460ff8b0a80b7 0x1cca489c1fb1ba1 0x4d445f4733841a 0x245633e8e22917f) (w 0x224a462c67d1189 0x111c168489383ea 0xace09282b285a3 0x2cfa223ce770695)) (q (w 0xcc402149198bf2 0x5ae0f6816a8087 0x2fea2fdc6730bf5 0x19e4422491b891a) (w 0xb4e33082d2908b 0x11ba330c6811839 0x1724609446f99ba 0x1b362e486cc923b))) (q (q (w 0x11421c2c5d70709 0x1a0c08a491f94a6 0x19fe33f8e14822b 0x276a109c67d0425) (w 0x3552490c99f0ba2 0x38c2491cd4b06c6 0x1afc6fc49258bee 0x24ae00782e0924f)) (q (w 0x2b52496c16d02d2 0x1b9c1ca829f055e 0x28763f58a0b0fea 0x354c65785291489) (w 0x1cb43c884610d12 0x1e4635f8a9c8e5b 0x6fe21681bf0f51 0x28864da88b3136d)))))) (q (q (q (q (q (w 0x2916345850d0d39 0x9b2529c689165d 0xe5c5134a73982e 0x47409387da944f) (w 0x8c00f849c94eb 0x341c56a826f11ba 0x8a42c88331048a 0x12762ac8cf08047)) (q (w 0x237629685331b49 0x2a162ad8c3716f1 0x2a4626685570b11 0x125e24c84971b71) (w 0xcc41a78b97067d 0x2a562aa8d788933 0x2a9e2c584890b19 0x34e20dac1b509d9))) (q (q (w 0xcc45754ac78416 0x2c2e2f08d2c960b 0x1fa43a987b51409 0x14bc28d4a058fea) (w 0xf0c457452f82da 0xc8c1b4841c964f 0x19fe636867e967f 0x1b6a4b8c3d312e1)) (q (w 0xe4c52f4b53844e 0x1b04611439395aa 0x2de608e8ba696d7 0xf2c6a589871ca5) (w 0x97e182825e972f 0x138a01dc03b1699 0xc7c1894b4d886e 0xc7e1d88c208627)))) (q (q (q (w 0xcb239fc0970e7d 0xec4944bab874a 0x24a63618b8e8077 0x399a078c0f11625) (w 0x182434c4bbf8a3a 0x2f163608b3e8d33 0x138a5e6c6c11b15 0x14d417b4bd3890e)) (q (w 0xebc0e9898c97f7 0x126c2274c138cee 0x12fa24dcd030246 0x23dc4d744bf8962) (w 0x30763448ac2982f 0x8fc3a9872b14e5 0x2dde2ae8b7694e7 0x1072610c39719f1))) (q (q (w 0x28f25bfc36516fe 0x30962968c238aa6 0x310257dc47d15f5 0x3102616c5530aba) (w 0x162c2c6852d0996 0x1e1c00a4c378472 0x43c23447879906 0x338c62bc0270212)) (q (w 0x55c041836a9913 0xeb42114caf82aa 0x1c5c37d80e90dc2 0x3a601382310e32) (w 0x2c0a211c5011325 0xe7237dc85b1c7e 0x2ae0f681970156 0x127c5318d571875))))) (q (q (q (q (w 0xe720f6c9fb0d52 0x9404843d587aa 0x2fa2012c2b1031e 0x141c42440918ad2) (w 0x67c28c818f991a 0x1eb4505869506f6 0x63a38cc6050bb2 0x1a1c33889630ac6)) (q (w 0x63e2ec87190fd6 0x13c409c85011511 0x6840cf851902da 0x2c0c78b4706f6) (w 0x25844af86050bb2 0x254a0b6c95d1cfa 0x24bc4b1895119e6 0x19dc33886750a02))) (q (q (w 0x178c28386871092 0xb822ecc7eb031f 0x17644a7471998b2 0x5de0bb8b4e8bb3) (w 0x10bc4aa86050ff1 0x379407688f509c6 0x3d45a647f98a66 0x31644b087f908ca)) (q (w 0x1ed450d817712ae 0x14cc01d818f0fd2 0x10ec4b18bef0ce2 0x2e9c11b8cdd0a76) (w 0x23040948c8d09e6 0x254c27d89510bc6 0x1fe628388490a02 0x2cda581c5331699)))) (q (q (q (w 0x2554302869502da 0xec271842f006e 0x25845818bef0a5a 0x1eb431d800901ea) (w 0x8da0b6cb591416 0x2fbc3c38471023a 0x34fc0d044719182 0x1a541bd839710e2)) (q (w 0x2554217848f0c0a 0x282c3d6896109c6 0x316234ac5330076 0x3b42328be9824e) (w 0x2d640b684710d2a 0xe5c4b0416d9182 0x3cc01d875910e2 0x1fe4497869501b6))) (q (q (w 0x212428089530f5a 0x300a238c5e30a0e 0x8dc5918bef0a76 0x258424e812712c6) (w 0x225c0fb8e388d2b 0x283c2ab83c309de 0x8dc4b186c717de 0x1a54170811d16f2)) (q (w 0x25840c787e91436 0x1fe4497863b08e2 0x25440b689570f5a 0x2124280895309f6) (w 0x126a238c5e30a0e 0x14ec44b88ef03ee 0x283c59183a50786 0xd24384469592ae)))))))) (q (q (q (q (q (q (q (w 0x57428e853514ba 0x161435a43498b12 0x37242f782ba8b0b 0x2041a4814d0b0a) (w 0x12bc502824511ea 0x3ec5f7843b094a 0x15645d38e6309da 0x1fa450d869512c6)) (q (w 0x3d45818961031e 0x5b44ab84710012 0x1eb43fc892f0cee 0x13ec4a885e31296) (w 0x141c424850112a6 0xb820b6c5d90c76 0x2aba0c7c0f701de 0x1d0465842bb8d12))) (q (q (w 0x8a401c43498c6a 0x367c01c447191f6 0xe5c3ac45858c06 0x14be2aa852e8bb3) (w 0x1894124876d05a9 0x33a2166c3c1059a 0x1d344fe42d5840e 0x37dc271455599de)) (q (w 0x363a34ac51d0d2e 0x19dc50a83510596 0x158c27847098662 0x1db62968a3c8e9b) (w 0x1fe609b812f05c1 0x20ea460ce2f053d 0xe5c460494b872e 0x19d433989a694bb)))) (q (q (q (w 0x14c0288358955f 0x2f9c3098dc480a7 0x118c1e58d4b079e 0x31661068dd497df) (w 0x266c4c786c50472 0x316662c898e997f 0x1b145c78ccb1b49 0x33966ea898e9997)) (q (w 0x21a405182ed0179 0x3b43c2807b11f6 0x56c4ea806301b6 0x2d8c07d8111170a) (w 0x163c41484bb0396 0x1c4437386f114ca 0x287c40a851d0a4e 0x22744d0854b13f6))) (q (q (w 0x352c1e883d3054e 0x267c4cb8965074a 0x321443b803b0cea 0x232c1b28b8b06f6) (w 0x31ec2dc41118d8a 0x192c3278b7f1266 0xc7459f858f0b16 0x72e3628365083a)) (q (w 0x200454688270d0d 0x1a240e5851d0d3a 0x332c59f89a111f6 0xd945c5837b0222) (w 0x19d465f8c5919ca 0x232c4cd86c5131e 0x35f46d24111933e 0x11c20e5cb7b0472))))) (q (q (q (q (w 0xa5c49189011a4e 0xec28d899302f2 0x2e3c65b89a10ce2 0x23746d28e630aa2) (w 0x21dc475899f1196 0x37412342ed8f0e 0x5143518c0b05d2 0x1c143958a0b0cae)) (q (w 0x2f7c3fa87eb0c06 0x23ec45b88bb0d0e 0x20a4427899712ca 0x37634489950ce6) (w 0xec2e0860314b9 0x37419186590cae 0x1474339801d1342 0x26543c2891f095e))) (q (q (w 0x32dc276858701f6 0x132c2ab8cdd16b2 0x71c4cf878705da 0x21dc106884f041e) (w 0x37636281cb040e 0xec16f8ba314b9 0x2fbc6df84171546 0xc8c1b1867108c6)) (q (w 0x17b412b8084848f 0xd8c191824704b2 0x1b9c238803a810b 0x21448086870fea) (w 0x264c2ac89a10ce2 0x37426785330b0e 0x81c107884f10ee 0x1b1408881cb041a)))) (q (q (q (w 0x2164cf88cb1336 0x275206ec91f09d9 0x298a088c11b01da 0xabc1a241cb9596) (w 0x9661ca829f048f 0x298a157c505109d 0xf1a176c3bd078a 0x71218ec6f30eba)) (q (w 0x19a463a43c780ba 0x192e2a986b888e3 0x1a52327c74118e9 0x1eb45ed87e501b6) (w 0x13442c746598452 0x199c327833e8d2b 0xcfa327c38b0cda 0x29dc273447188e2))) (q (q (w 0x147458f44e78452 0xf3c5c646a389ce 0x1c663fc8718879f 0x1d764a88cb51361) (w 0x282c2d18afb0869 0x282c47244358f5a 0x13a23c3c6050f5a 0xf40cc44e988a6)) (q (w 0x6660e88dd8807b 0x1f960a287031641 0x293230bc2c10c2d 0x333c2d148cb8662) (w 0x3c73e8b4c91cb 0x248e1c58cf8923f 0x4b2499c2c50229 0x2cc40e54a4d8ada)))))) (q (q (q (q (q (w 0x2bee505817e8397 0x9d25a6c12705c1 0x332213ac3b1075a 0x35cc36b46338c66) (w 0xcc42ff4b8d84be 0xbac24a86108bff 0x1ce456487c9051e 0x1aa42868481093e)) (q (w 0x10ec22e47c999d6 0x30143e48c7488bb 0x17fc403881515ba 0xd1c06a867d0d12) (w 0x13c23e4c38b0662 0x189c2c54ac9969a 0x3541ca8180969b 0x4742784181868e))) (q (q (w 0x166c3c34ac99592 0x166e5058605066e 0x31d23c3c3b10f91 0x75c63347c995ae) (w 0x18dc17380c495af 0x347c48642db85b6 0x5449542e791ea 0x81434a46378032)) (q (w 0x2df466186368d2b 0xbda34ac2050d2a 0x24c26c42f789a2 0x24ae004892d0336) (w 0x223a0eec1dd1065 0x2baa496c2c5059e 0x1d1c529437d86fa 0x148430f8a5a9747)))) (q (q (q (w 0x201c3e44a5b8c0e 0xcf43a186e70f62 0xebc63347c98716 0x1a6c3a08cf897b7) (w 0x18844048d5697df 0x2fba404c67d0782 0x154c31b4bef872e 0x2fbe0718bee9817)) (q (w 0x163c2c584d11815 0x356c34d4c0b841e 0x30e43984c59872a 0xd1c06a863519f2) (w 0x35040da4c398662 0x32fe2ac8c7b89da 0x12b456e818b067d 0x2bca661c3910662))) (q (q (w 0x20545074cc98d12 0x332e67783c30ea6 0x2baa667c3b118cd 0x3982672c3310762) (w 0x170c60048d591aa 0x300628088fa8b87 0x48c66a4ce79216 0x33a636182d499ab)) (q (w 0x16342c7855d0c4d 0x339c47f86c31a07 0x129c5a64d05921e 0x13ec47e4b4d8ab2) (w 0x242c68288fb169a 0x243c67388ff0d86 0x8345e48842969b 0x2d3667388ff169a))))) (q (q (q (q (w 0x189c3c085530b15 0x2f2611c8d030996 0x37f2421c5071085 0x2352521cbff1486) (w 0x2d3448589030c36 0x22dc34348d59212 0x1a1a45bc90b0cfa 0x14ec64c4bff9202)) (q (w 0x286c1a780fb09e2 0x1fd43f483310ea6 0x22445ff83c30076 0x21aa5ffc6771916) (w 0x83410188f518e6 0x13b46458b431122 0x20fa64cc557121a 0x339e43588f505ce))) (q (q (w 0xf0c46a86c516f5 0x24346738b4d041a 0x100c1738aa891ab 0x126c71c8157121e) (w 0x7dc477812314e2 0x147429a88d51122 0x243448085571932 0x1564574890e85cf)) (q (w 0x23bc44884ed0a76 0x260448682e7089e 0x392c0da44039202 0xb9c24e890f0786) (w 0x224448589010806 0x29dc3f588b685cf 0x21ac4878397067e 0x26040798331093a)))) (q (q (q (w 0xb9e17380db11e2 0x100e3188bed0d6d 0x2f6224dc1f31625 0x2baa318c46d0ac6) (w 0xe243e381df0cd2 0x235607a8b02916f 0x1a1a478c3970075 0x129c3994b139c6a)) (q (w 0x2f662f1898e894f 0x2f6a5f6c4d30191 0x151c1764bdb8226 0x127c3cb42ed8a9a) (w 0x326634486a913f6 0x3e620e80f902a5 0x45c1dc83bf0e69 0x1e00386d90dfa))) (q (q (w 0x269208bc2230689 0x3b467e41538bba 0x2d8c07d815b13aa 0x20ac14f869d0902) (w 0x203466f87111416 0x27ec15382bf102a 0x2cfc44f83a51a96 0x21e44b489a903d2)) (q (w 0x2e2c1bd853b190a 0x1a241a588cf06ca 0x1b1461b8c2d1366 0x7a64d8820d0296) (w 0x1a1c3f586a31349 0xdec1a581e911fa 0x52c61b8b8b185a 0x141c428820d06ca))))))) (q (q (q (q (q (q (w 0x54c4d886c5119e 0x7a601d89ad010a 0xefe29885390c6d 0x103237ecca31345) (w 0x10362ae83d30d86 0xe1446680f310f1 0x26a46f289a519fa 0x19c41b289b112d2)) (q (w 0x2cfe0f4861b134e 0x301c61bc6590075 0x2cfc47e89a50c0a 0x1a1c3f58a0b03d2) (w 0x2cfe4d189b10ce2 0x2ad41b88c0f0555 0x282c4608d130c8a 0x39843f887d90fd6))) (q (q (w 0x11e43f48a1b18be 0xaae34486710d0e 0x1e5c1de83c50e59 0x3b402787a686e3) (w 0x224c6b281c5170a 0xdc2396c3650242 0x227c1b8c5470a9a 0x11e41d2853b0e5a)) (q (w 0x286c59f8e6118be 0x1a1c3f587e91416 0x25a44d486890ce2 0x26c40f483ed150e) (w 0x36cc4b8472d9346 0x14cc46a8c0b11ce 0x10745c782b50c6e 0xf4c361840d0832)))) (q (q (q (w 0x327c396489386ca 0x224c4d980f51a66 0xfb454381e90c76 0x1cb24b8c8cf1346) (w 0x3b467e88fd0bca 0x25c447389d502b6 0x7a431d88931366 0x2a1c1b289a3119e)) (q (w 0x26c20f4c9af07da 0x1d6406d89a50b36 0x236c49b86870fd6 0xec428857503d2) (w 0x217453f8e6a8e5b 0x1d8c12f489390aa 0x25c62cd876291cf 0x5f255ac60515e1))) (q (q (w 0x301c4e645178a2e 0x27ec59fc80d1416 0x50e32e8142971f 0x242c1808b4513e5) (w 0xea605c95f13da 0x2eb43ce4c9f8716 0x14943cf8aac9947 0x29dc50584708f3f)) (q (w 0x337e2ac86d488e3 0x26740a284250f81 0x13f44d78ba701f6 0x1bfc32782fd13be) (w 0x11c43b183f5168a 0x1cf42fe81d901c6 0x26fc34489f51306 0x1b9c403869f0a4a))))) (q (q (q (q (w 0x10963348389144e 0x10944f686bf148d 0x11c43b183f5074a 0x14944df81d901c6) (w 0x289c37388070d3e 0x1a244fa83890cd2 0x1afc66f86b8884b 0x298c21e899c89fb)) (q (w 0x276427e89ed05fa 0xb1c1d287b7084a 0x11c43b183f5168a 0x17f432e81d901c6) (w 0x149c346868b0cca 0x26fc34489f51306 0x1b9c403869f0a4a 0x10963348389144e))) (q (q (w 0x31e422785b719b1 0x2e9c24e84ed181a 0xd1c249836d0daa 0x302c17e83c914c6) (w 0x2d9435e86bf13da 0xba41d283ed027a 0x1d8c1fa8b45058e 0x17f40ec80e308e2)) (q (w 0x260c293868d0d16 0x27d421288ad0ac2 0x1a7c29289bf0d12 0x19a451386e7100e) (w 0x4f4289436d8712 0x1ae435f88d68793 0x141c4d083c90ab2 0xdb434385071322)))) (q (q (q (w 0x7641fa83a50fd6 0x197407184710ec6 0x201c34f85250d12 0xe243348a270dce) (w 0x2bc42cc8e5e86db 0xe2c34483b10662 0x186c30282aa8793 0x22b40cc885e884b)) (q (w 0x6fc3e6443d93ea 0x1b7c3f544fd819e 0x1a2469445138d0e 0xcb429082a08c9f) (w 0x2aa2150caa91cc2 0xa861c882a10a4e 0x1ed41a6866b18b5 0x1ede3fa87e90ea6))) (q (q (w 0x102635a84090d79 0x277e3438d2f0fd5 0x29a45f94b65872e 0x302e2b186b494d3) (w 0xe5413682ad053d 0x23ac4a3426d8446 0xab64e088af1362 0x30364af8507129d)) (q (w 0x38b207fc0ff08e9 0x1a043db4c5b8ce2 0x34d42d747b7848a 0x1fa43db87b5074a) (w 0xe7c01e81a098f3 0x43c1a8403d852e 0x88c4cc42438486 0xa3465382849333)))))) (q (q (q (q (q (w 0x1ccc2448a3c994f 0x19dc5894cd98ab2 0xe246714b1391fa 0x12043084cdf8662) (w 0x18461c5869d18ea 0x105a671c8f71345 0x2a1a188c6c10622 0x178c3964d038a02)) (q (w 0x4cc3dd81429a0b 0x2b6c30d87bb8e9e 0x29645954d098762 0xec40994d0f93f2) (w 0x7944474133848a 0x1cc4c741e5860a 0x2ade30d8ab6911f 0x331c45980290085))) (q (q (w 0x1eec55e40438662 0x348450a47bb848a 0x19dc68fc7f50ea6 0x2c4c4d74d21935e) (w 0x2f643434d279a42 0x349c5e689ad1a42 0x26bc1d28677119e 0x31741c94bcd8076)) (q (w 0x1b9c56c8243047e 0x23f458987f50ea6 0xe9433b89691352 0x26bc19883d9113e) (w 0x23dc36189a29627 0x21e45898c871a43 0x26bc467803b179a 0x26b45ec8758979b)))) (q (q (q (w 0x321c4d886c1072e 0x26c2643c9af119e 0x321c71b8759072e 0x26bc01d80f310f2) (w 0x21e25e6cbcd01b6 0x2f3401d839f1626 0xa321cfc9af0532 0x3b43ac8cfd0b82)) (q (w 0x26b2146c9af01b6 0x17042f18ca70ca6 0x347c3434653935e 0xe7c146898f0ca6) (w 0xffc1fe82c10572 0xf5c5e6837b0076 0x19dc1a383a50532 0x1cb4671428d935e))) (q (q (w 0xe7e4d7813d06f6 0x26b41cf8d210831 0x26bc4d9828d178a 0x26bc5e289ad17b2) (w 0x21e21cfc9b3051a 0xff606d80f31842 0x1b0c17486fd0869 0x199420c84150ee2)) (q (w 0x167c1bd822b0e6a 0x331c3028a730ea2 0x18d44d2822911f2 0x1fc437387ad0fb2) (w 0x348c2f287f50fd6 0x26cc14686771352 0xcc44d7839f11fa 0xd4c07d80f8882b))))) (q (q (q (q (w 0x36c3fa87530e56 0x269c3ac8687048a 0x10645fe837b1c6e 0x19dc46786c1083a) (w 0x3e64d788fd051a 0x3e44d684151361 0x3e601d839f1366 0x241a146c0fb0b89)) (q (w 0xe7e19889370242 0x38dc1bd8d250d0d 0x269c5fe8bf718ba 0x19dc47e88cf157a) (w 0x1a1c53489a4882b 0x31041bd848b0b82 0x2ff4315856717ee 0xf6436088cf0536))) (q (q (w 0x338a21ac6770ade 0x1c0248c790ac2 0xcf44a080cd0446 0x25a44d4837b0eb2) (w 0xe7c20a813d0d82 0x1b9c122875306a6 0x174c34387f50e56 0xec21a89a70cee)) (q (w 0xf645e288fd135e 0x223c6ac400783ea 0x7e45fb882b05d2 0x1a1c3fa872b000e) (w 0x19dc21a89a70ba6 0xf645e288fd135e 0x2dfa003c1f50076 0x2f1400389371c4a)))) (q (q (q (w 0x1e36081f507b2 0x263a024cc1703d1 0x25420fcc9af1a06 0x10c4d240498092) (w 0x1cac37387ad0f6a 0x1a1c3fa87eb0fd2 0x291c4d340438ba6 0x10e47e86c10086)) (q (w 0x12ec2df845d131d 0x8ac01486030cae 0x331c1c98469003e 0x8fc31589a518ba) (w 0xd344d38109047a 0x1dd455e8243069e 0x1fcc3a986e70f5a 0x38dc34387f50fd6))) (q (q (w 0x23f402183a50802 0xec07c833106d2 0x1b0435089691352 0x24dc003889f027a) (w 0x25440fc89af11b6 0x26bc71389ad0092 0x7e1b5815c800f 0xe2c40e85351381)) (q (w 0x10e334869a8053 0x1264378397128d 0x7e61b28cf91289 0x88e1cb85250dbd) (w 0x17a115c1a90289 0x1b04631405d80ba 0x35fc361858c80bf 0x2dec11c8780869b))))))))) (q (q (q (q (q (q (q (q (w 0x4a467388f2873f 0x10064878b4d174e 0x8343628551073d 0xedc47988f5191a) (w 0x23ca1cfc32d13fa 0xe7c29d8c8d17fe 0x1a1c3f48a1b121a 0x1006200839f8ce2)) (q (w 0x10562a3854d1a21 0xe7c48786bf1791 0x22421cfc4010406 0x24321cfc39f1916) (w 0x7a173cc8b05ce 0x189c07a8b89169a 0xb9c5ac8ac917fe 0x2ffc487401f868e))) (q (q (w 0x7e1cf801f0ab2 0x189c173cbf50b1d 0x10144c089d50d8e 0x1ed450d81771206) (w 0x19c446a86870fd2 0x13cc48786370876 0x14ec2ac85570aa2 0x7c4798c8d0252)) (q (w 0x243a00fc39f1212 0x304c13c88f319e6 0x21ac40f88f5060a 0x7c101820b041a) (w 0x322c448839f1212 0x7ec2c4401f9202 0x23ec00f884284f3 0x7c70588fc803f)))) (q (q (q (w 0x7c60088fe803f 0xe7e4098d90803f 0x10061d7811319bd 0x10d65a483b71885) (w 0x93200fc01f1215 0xed44d5404b8096 0x220c24f897a849b 0x1534230445d9876)) (q (w 0xb140a144698a8e 0x28520a1c679181e 0x38f2023cad9008e 0xda400f449f8016) (w 0x159e2a888bc86d3 0x285438e83ad0651 0xcc400180cd08ea 0x29ec56340cd8cee))) (q (q (w 0xc04182801f106a 0x1a0c0e684008653 0x11d63ad84828803 0x281c50d8d7b15b1) (w 0x26121e0c3c10cfa 0x2fc00f807f00f2 0x136203cc2e90602 0x213a03fc46d08ce)) (q (w 0x11746d6446d8bba 0x213c280885288bb 0x152c27888508907 0x217c6ce832d0a76) (w 0x218c1d2836306aa 0x21841e8883d07a6 0x16fe72584f08adf 0x21841e98bab10c5))))) (q (q (q (q (w 0x174e19983728b8b 0x18942188a6302ca 0x1ebc42b86a90b22 0x1fec4008b591436) (w 0x14b434e8aef100e 0xe5c58184e30a3a 0x2e5c01d8bf90066 0xe9442c814f130e)) (q (w 0xa9c1e8883d0796 0x15bc34488411a96 0x21841e988630ce2 0x179642a884f0bba) (w 0x189e2c38bbf0cad 0x169468a8b0b0075 0x1ce43e786270b2e 0x2d6c40b88bb011e))) (q (q (w 0x1cac505885d17ce 0x1fd43f583850c32 0x179400f86871cc2 0x151c27682d51076) (w 0x1f342e2853b0a9a 0x16fc097813706ae 0x21040a7884f0bba 0x20f41e583a510b2)) (q (w 0x218c338885507a2 0xcb22dfc86107a6 0x152c27d80850bae 0x20f41d285bf10a2) (w 0xf4c431885507a2 0x11b442a45bf90c2 0x217c2df848288db 0x1b1453f832c8b7f)))) (q (q (q (w 0x218442f84f710a6 0x13de431854b10c6 0x214c362842510b9 0x215c6de884f0a02) (w 0x16fc42f8859029e 0xf4c431886110aa 0x2c0c30a82c2884b 0x1c641198bf9005a)) (q (w 0x1faa016c25718de 0x7c34388c1186e 0x1b1442e8605005a 0x21542ee850110a6) (w 0x1094427867110c2 0x101c27b885110be 0xe942b785bf07fe 0xf4c43188411a96))) (q (q (w 0x1a72016c3d1107a 0x1a240168849193e 0x101e64f88488587 0x34440e68dd50541) (w 0x25dc46084810aee 0x188c161850d080e 0x1a1c3f58a0b1cc2 0x21640a78e03065a)) (q (w 0x19c40168849074a 0x1a1c214803a8587 0x11b43388849029e 0xb0e16183a5005a) (w 0x101e4bb865d15e1 0x138a1c8c391039a 0x2e9c1aa87f9006a 0x19d43e488510442)))))) (q (q (q (q (q (w 0x78c42985350cc6 0x205c18b83911076 0xe941c5840703a6 0xb442483e3107a) (w 0x210416188631502 0x1cdc3ca8528806b 0xbcc345847d06ab 0x397463a817f06fe)) (q (w 0x1fd43f5876b1416 0x101c0f180350d0e 0x224c00f842f04ae 0x216401d838b11f2) (w 0x18ec4208a81054e 0x20f442a86050722 0x2124161886307c6 0xd5201ac3a5005a))) (q (q (w 0xbcc345847d03c6 0x397463a817f12ee 0x1dac42c803b0716 0x18141bf81830fea) (w 0x1a1c3f58a0b10aa 0x1eb442a85c31092 0xe9433986870fd6 0x218c54082a707c6)) (q (w 0xd442b88410586 0x340441d4355805a 0xd442b867306aa 0x20f40168849074a) (w 0x29f4161886307c6 0x12dc2ae86b4806b 0x2c74064804f0166 0x205c26a86bf012e)))) (q (q (q (w 0x78c0e982e910a6 0x1dac4bb83f3038e 0x340441d86870fea 0x19cc64f81e3907a) (w 0xb442483a510ae 0xf8c4208a8107c2 0xd442e82c310c6 0x1564660435588da)) (q (w 0x140442983918d7e 0x78c33a8851109e 0x11b41aa803b0716 0xf84540803510ba) (w 0x2104161886307c6 0x78e0168849074a 0x10a2161c16917c9 0x14342a743558762))) (q (q (w 0xcc40718cfa87c3 0x254c2ac87de87c7 0x10962f086a2880f 0x11f62a680a50361) (w 0x24da27bc1f31b9d 0x154279454f81f2 0x21bc574888a8adf 0x143c46c45bf90ca)) (q (w 0x171628089348b87 0x21da0eecb0903b9 0x49c4c245e59c02 0x282444e4615823a) (w 0x194e63b86bc8c4f 0x238a197c209065d 0x14044cd46df8aea 0x1ee03d801e8dfb))))) (q (q (q (q (w 0x2ca38ec5430f3d 0xc6c02d80c90956 0x16e03e8209052a 0xa5629b84cf19fd) (w 0x14ec29f8c8d135d 0x12ae33e894c8637 0x26d229fc2b31929 0x2aec585475b85ae)) (q (w 0x149434f47718452 0x171449c4775872e 0x21da3cfc9450f03 0x1fbc0df47cf8a02) (w 0x36043cf47a98f52 0x49c0ad820d09e6 0x1e7e19087a90026 0x309c3ac83970f9d))) (q (q (w 0x176462747df8076 0xec6df87df1382 0x293c1a145d9841a 0x17bc19182830442) (w 0x131416b801f15a6 0x27344f983970a4a 0x27644ce8835137e 0x14ec21d85d9110e)) (q (w 0xcc4678826109e6 0x1b8c5f4803b0f3e 0x56c10681c7065e 0xcbe093815901b6) (w 0x2652144c289003d 0x15ea262c9b70a02 0x7760ee868718fe 0x184c32b848917a5)))) (q (q (q (w 0x37ac35b82990bb3 0x33844298cad17d2 0x2ff460589bf0a0e 0x264431586c111a6) (w 0x268c27d89be8bdf 0x30622f7c9910bde 0x24cc56c42c5858a 0x29bc24547df8ea6)) (q (w 0x159465647ef8d6e 0x148c51247f38ad6 0x9c70e48138c0e 0x17342f189d8903f) (w 0x210e50d8c989083 0x49400d88c308d5 0x238c4d1486b8236 0x7640e6883c911f))) (q (q (w 0x224437c883a9123 0x77c0eb88648df3 0x1c1e55987069123 0x230e45681d110bd) (w 0x233e44381d910bd 0x26fc46cc5071321 0x23ce07d84f291b7 0x8346118a951be1)) (q (w 0x16c435e48f58a5a 0x1b1467f8bea91f7 0x19ba47ec53305c2 0x141c067466f8d7e) (w 0x1e14215898511fa 0x2612215cdd70872 0x14043ed48fd9c9e 0x10ac47e87da91ff))))))) (q (q (q (q (q (q (w 0x23f62ac8c2c8857 0x378a3f9c55b0fe5 0x17f449249018cfa 0x242633b8a149207) (w 0x247a078c1ff01e1 0x14dc17b490b81ee 0x7ee0fd8a9885ef 0xc421a9c67706a5)) (q (w 0xf5c02f431187ae 0xb8e33c82e280bf 0x220a023c677008d 0x2402d48838bee) (w 0x24362fb8c3a80b7 0x2f7a487c6811409 0xf54055491f8ce2 0xf563388a5c8157))) (q (q (w 0x31ca460c6711181 0x17e413a49258306 0x24ce33b8a4284eb 0x50a1bbc1cd06ed) (w 0xe2c23841438592 0x11c61e686b88593 0x29e2453c689114d 0x19c41c249418716)) (q (w 0x208632e8820870b 0x3582011c5c90045 0x19e40bb45c98d12 0x1a0e3418bda82ef) (w 0x28ba165c2cb1259 0x89c002492d8ce2 0xb3633c82cc800b 0x1a8a4b4c33114d5)))) (q (q (q (w 0xc5400f46598cb2 0xc5e18b801e862b 0x7a18cc319003d 0xc2c00f42338466) (w 0xc8e191801e8617 0x7a2f6c5ed003d 0xc9400f436386c6 0xc36186801e864b)) (q (w 0x7a041c083003d 0xd9c00f40818102 0x94e129801e86cf 0x7a12bc257003d) (w 0x9f400f427b84f6 0x95612a801e84fb 0x7a142c285003d 0xa2c00f42838506))) (q (q (w 0x7e143801e8517 0x17ca131c26704c5 0x99c043428784ce 0x99e133836a810f) (w 0x7b21b5c6790c9d 0x266414f41ed8bee 0xc8c14545f3872a 0xec1c587e68c9f)) (q (w 0x1e6417483230f12 0xa124bdc67705c2 0x9742e183690bda 0x4f410e821f0a1e) (w 0x87e1b485ac843b 0x107c20e83750745 0x976235820d0d8a 0x4f406783230439))))) (q (q (q (q (w 0x143e0df87a6843b 0x76c3f3897b0cea 0xc8c19287890fc6 0xe5c3c185dd05d2) (w 0x14043ed846b0036 0x10ac170821d0f0a 0x19dc28745c38f32 0x249444d450f8cea)) (q (w 0x10b43cc81bf11de 0x1f8c27d87a68fc7 0x11ac00d87830bba 0x10ac3c285010fb6) (w 0x13b23f1c2e1043a 0x23bc1a38df111fa 0x107427d87a7037e 0xda410686c504ba))) (q (q (w 0x1f6c2e187e30f12 0x10b423287850a02 0x97621582e1043a 0xe5c00d846b11fd) (w 0x10ac34387eb084a 0x1ea433b825d0f32 0x6e3c287830f4e 0x1a1c3c186a30fd5)) (q (w 0x1e24067838b0a1e 0x39343cc813d0036 0x24c200dce5b04ba 0x6c01d40cf80d2) (w 0x9761e189088037 0x16e2215c01b1309 0xb8431588b9085a 0x326c3e6442d8f46)))) (q (q (q (w 0x212c6f944658856 0x10b2287c27304de 0x372170c2e10bda 0xd8c20e40dd8ab2) (w 0x2c2c191442d8646 0x8145da45c385d2 0x21823c1c093064a 0x31bc23247858a0e)) (q (w 0xc6018827d0f13 0x9f61b380810f11 0x30fa327c3630c9d 0x134c32a478986ce) (w 0x1e8e1928bec8f33 0xa923d3c6231459 0x1b72186c319061a 0x33e2f08b15019e))) (q (q (w 0xc0455e8a5919e9 0xe2c21e46dd875e 0x155c2b3443d93e6 0x95c1b18b928acf) (w 0xec433e834e8f53 0x32402780c48f9b 0xc1c303832a809f 0x1bac3ca873b0a52)) (q (w 0x14d470843078e6e 0x27d4255803a8657 0x26bc4a289f3115a 0x259c3d244ab8d86) (w 0x1cec27d889c8e77 0x26b41cb8d048f2b 0x1f8e36289b1131e 0xec3f187951bf5)))))) (q (q (q (q (q (w 0x1f8e36186d50956 0x212e25586c31ce9 0x14d4079821b0e59 0x263c4d688790bc6) (w 0xec3f1884b0f2a 0x1b5436285f1041a 0x382449b45f18956 0x6a255c4ab0be2)) (q (w 0x27540ad80ed00a6 0x348a00dc3651b0e 0x20428e869d0fda 0x3d470f815d09c6) (w 0x2046a845f18016 0x56c09284648dab 0x14c23247959a8e 0x13ec43b40538f2a))) (q (q (w 0x3544019846b0fc7 0xd945de83a500a6 0x21aa3f6c20d0222 0x3cc371815d0066) (w 0x212e1b2820d08d6 0x21ae3ca807b08c9 0x1fb400d83970be1 0x286c4a78365041a)) (q (w 0xcb43f483a5076e 0x152c3388bbb1a46 0x267c344873b126a 0x83400d45f18c76) (w 0x2ef44a783a50daa 0x6e1b3899f1692 0x2a343f6c8d70d0d 0x23a42f8801b101e)))) (q (q (q (w 0x13ec44e873b126a 0x6e6ea863b0ce2 0x741c189051831 0x213c0848ac91316) (w 0x33bc4848ad9008e 0x18843a986e71416 0x15343fa87eb143a 0x2ba43438e610a76)) (q (w 0x265c4b2863b0ce2 0xf0c54b83310d12 0x17c64cf863b11ae 0x1cee12b836306b5) (w 0x1fac5058c071325 0x119244dc6710d0e 0x2e1415988b981d6 0x4a41b28201020e))) (q (q (w 0x3dc077846491fb 0x264410385350522 0x23f442784050a0a 0xe2c1cb894f10ee) (w 0x267c5d9889b06f6 0x354a2f8c5f1126a 0x286c59185470a9a 0x1fa415583c5077a)) (q (w 0x2654343861b152e 0x18ec33885f117aa 0x17c64cf899712ca 0x226e1ac8261192d) (w 0x17c44c748ff8252 0x24c60408cd28be3 0x14cc577497b8252 0x2ba44e049818a5a))))) (q (q (q (q (w 0x3b40ab820d1272 0x14ec5f48465023a 0x2c5c57449879592 0x27044d5c3c31212) (w 0x14b431b49d59272 0x2d646a888d51712 0x3ec5c24a0593aa 0x28144c34a2f9212)) (q (w 0x5e414e80b2930f 0xdc148851b017e 0x138c205841300fe 0x15446be85891712) (w 0x3d446a86370a5a 0x16ea005c20d0016 0x104c06282db00ae 0x138c143858f091e))) (q (q (w 0x554299808717ea 0x154408e80ed0c6e 0x8340058ac908ca 0xda45f489d516b2) (w 0x18ec350816d130e 0x1a1c3fa87530a02 0x19c400d85f10bc6 0x14d434a88368017)) (q (w 0x251c4e088891826 0xddc1db86c70852 0x1a1c31d86a107da 0x26ac423407f8ce2) (w 0x140403f800b10c2 0x1d4c2d28507029e 0x17c42f186870fea 0x1962005c6710036)))) (q (q (q (w 0xa1e42a807f8c0a 0x141c01a85e30e76 0xb6e1db8428853b 0x53c430829d1092) (w 0x1a1c3f585a50a0e 0xd7214ec6710bc6 0xe941db816d06ca 0x35244e7435d8252)) (q (w 0x11941538ad102da 0x18dc23b88d514c6 0x1a3c310861f046e 0x1aac3568b0d1382) (w 0x14ec4bc835d13f6 0xa740948c8d19ba 0x53c280863b080a 0x286c3fa86e70a0e))) (q (q (w 0x19c42f186870fd2 0xd7605980c4853b 0x2c1a3877f0539 0xdc2005c01b0be2) (w 0x2c8c23c83c30efe 0x1fac505861b152e 0x19c434387e91436 0xcac43f429d8d12)) (q (w 0x15344c5837b072e 0x24240238ae90212 0x14fc49e83310786 0x26dc16d816d041a) (w 0x1a2414e885713a6 0x1d4c283814f0a02 0x1fac50587f50dce 0xdc633885e30d0e)))))))) (q (q (q (q (q (q (w 0x14ec3328c5309dd 0x242449686a901f6 0x1ed43fa87530786 0x19c434387e91436) (w 0x10ec0bb44138c36 0x4a464684f30a76 0x21844ed8413128e 0x1fa43da8a1b06e2)) (q (w 0x141c2f186710d0e 0x1ec19741778be2 0x104e64a897b06e3 0x4de12a813706b1) (w 0x2e00d800b02ed 0x21e41fe85350435 0x1cb40f48397126e 0xb6c3738951150e))) (q (q (w 0x268c343829d0fea 0x53c00589b110a2 0x17c428385010bc6 0x56a005c01b0ce2) (w 0x25d445c41778106 0xa76094815b02ae 0x11920b6c16d129d 0x6ac35542db81da)) (q (w 0xcfc0c886690352 0x4a412e89388353 0x19c465981ab81f6 0x37c19a834084bb) (w 0x17c628288d88683 0xdec1c58a890339 0x26f46cd8e6a833b 0xda40ae4669936a)))) (q (q (q (w 0x1192396c9531512 0x335a08fc11f0232 0x1cee2ef838b0d46 0x9143d9875306a5) (w 0x1faa45cc9b71442 0x17bc34389bd00fe 0x24b639d89530bbe 0x177c03f87eb1a45)) (q (w 0x261e1d789088bbf 0x36201ec09d0079 0x243c343409d82de 0x1b2c6d382dc82df) (w 0x1d342b185ef0252 0xb7653886310a62 0x24e433985d102dd 0x323421d80fb136e))) (q (q (w 0x15a45018cdd19c2 0x264411e82dd195a 0x1c1c633803a82df 0x1a1a16ec0810e5a) (w 0x1af41d282dd0f6e 0x24e431c86730ba2 0x12c407d8a75136e 0x3384646843b094a)) (q (w 0x15a45018cdd0c5e 0x27040798a711322 0x1cea16ec8531346 0x26d449c85ed0cee) (w 0xec09489530b76 0x18c43a685ef0c56 0x27040b782dd195a 0x11ba0b7c8531346))))) (q (q (q (q (w 0x270439d892d1512 0x118c4858a750076 0xb7607989b508ce 0x17bc3738af512a5) (w 0x19cc57089b70f66 0x8a416e86630cbe 0x26d401d89c11322 0x3cc29c84e3085e)) (q (w 0x1c1e12b878885bb 0x19cc33b89b71272 0x27418686548f6f 0x18ac5f482e10bda) (w 0xebc4bb409d8d42 0x71c54489390716 0x27413b846f0f12 0x13cc2ee82dd0f6e))) (q (q (w 0x29d44da8c6b1bae 0x14e4485803b09c6 0x234c0b7846308ce 0x29c445080f31322) (w 0x5be42989a31382 0xdec1c58a890521 0xec271842f0cd2 0xb764e080f30a72)) (q (w 0xcc334838b0e59 0xec271842f0872 0x27040798ce1077e 0x23a44d1816f05ba) (w 0x1cb2170c8d910a6 0x18e4040882d1826 0x12942588a751272 0x15a45018cdd191a)))) (q (q (q (w 0x3cc1708631195a 0x26f42f18a711142 0x268c4c8816f05ba 0xb8646c885311d2) (w 0x24e46918245121d 0x3374646843b01f6 0x19cc65685691406 0x268c42989b70c62)) (q (w 0x177a258c9910bc6 0x26d431cc9390cee 0x32b401d874d0252 0xb7417084b119c2) (w 0x268c4e0816f137a 0x5be46c885311d2 0x25a2170c3af1609 0x181c3bd8739021a))) (q (q (w 0xe2c34e869f0d16 0x5be0b789be821b 0x114c27980fb1171 0x268c4df875b0876) (w 0x2702258c5a511c6 0x254c4da86558e76 0x4a464a82610efa 0x26fc33984b11272)) (q (w 0x12c62d288e31346 0x26d2334c3971381 0x17bc4de89c111f2 0x1a2e43d866912a6) (w 0x180c41682e90f31 0x1f24315864107f6 0x1a8c33189bd0ec6 0x26d439d8cb50452)))))) (q (q (q (q (q (w 0x24e4094874d195a 0x338433489c1124a 0x228443d868b039a 0x17a425889b714e2) (w 0x26fc47189a30cd2 0x12c64c8816f10f6 0x198c72f472d95f2 0x26d41d282290e76)) (q (w 0x4a427985b5089a 0x1a2c0e689251272 0x5bc43d89c10e5a 0x29c445084b10b82) (w 0xd6a258c9bf11da 0x12c401d426384c6 0x36c592803a8963 0x1a2e505859b1706))) (q (q (w 0x1cb64508a71111d 0x5640ab80830421 0x30e26980c28e73 0x24c439c80ed1b01) (w 0x234c1b3812909e6 0x17744da473987da 0x24e401d8669107e 0x26fc47489a30e72)) (q (w 0x1cb40d184b11322 0x1faa396c16f10f6 0x1d6434380db0b36 0x1d3613082648e73) (w 0x34c42298b9f1459 0x1cf43a187b50f62 0xa0c1108ad5136a 0x1b0420b8aa30e9a)))) (q (q (q (w 0x26dc2e886730646 0x104c49c887b0cd2 0x12c41b4816f1322 0x26fc01d85ef111e) (w 0x1f6a3adc72d12a6 0x1d341418233065e 0xc843ad829907ae 0xda44df84130646)) (q (w 0x254c2f7888f0962 0x29d464b42998e5a 0x17bc14c808100f6 0x223c39689530962) (w 0xf5e39c89b48533 0x1edc3d489c11272 0x16cc66e8669089e 0x264453a84650bc6))) (q (q (w 0x5bc43d808100f6 0x254c4df803b0962 0xa644de888f0e5a 0x26d46cd87388827) (w 0x270409489390cee 0x26f43348deb02b2 0xec0b7887b17d2 0x254c4df84b106d2)) (q (w 0x104c14c888f0e5a 0x24e44bd879e8b67 0x27041eb895306d2 0x26dc33985cb0cd2) (w 0xa644de84130b66 0x1cb401d89bf111e 0x5be0b7887b0962 0x5bc14cc8db10a5))))) (q (q (q (q (w 0x270c00588a082df 0x2e4df803b02de 0xf5e46d88531432 0x104e03d83691475) (w 0xb7443d83851381 0x19c44dc896d0d0e 0x26d43f9816f1386 0x26442f1800b07ae)) (q (w 0x236c42989bf137a 0x14ec11e8be08017 0x1ed450d82691c66 0x25d419742698c36) (w 0x10e216ec3650012 0x10840d784e31712 0x37ac0ac8cd5065f 0xd946468cdd05ba))) (q (q (w 0x236c429816f0252 0x6bc5db438592a6 0x5bc53a84f10842 0x97427843d79bd6) (w 0x2045c485e9035e 0xec0b789c307ae 0x236c42989bf1322 0x97466e43d79142)) (q (w 0x5bc4e180810bd2 0x236c42989bf0076 0x97453a8cdc84bb 0x37ac66a88a107ae) (w 0x254c46d88531322 0x26d42ee868684bb 0x281c3f489c30ce2 0x228412e81590356)))) (w 0xec0b789c319aa 0x254c4df89911bd6 0x12ec8db10a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51509734987502575441508606129801043986),(3,1148535560240545856),(5,131956429480032),(7,119860593524869),(8,17047003262),(10,119860593524871),(12,119860593524883),(13,5829743150972931858485),(15,8560081975006121230376),(17,38387195256940211869229097),(18,1207024627612819469),(20,995348298569588789),(21,128450877253388956818538501),(22,869299743725125656),(24,64986515060305552884154408),(26,57732960079545391746261016),(28,11363757328497979400217),(29,52),(30,477897147109524877472645136517),(33,1711436585125773363),(34,86441664369572614550798343),(35,11437526295343385714695),(36,819740898182479925),(37,262464748901864310168371920935),(38,130868802688602808906743815),(39,7674638256168252833927),(41,57430765657760713921413252),(43,113260906135695),(45,58337054081508224680427653),(46,109414159147143),(47,140203907358895),(48,59847953106111429574983815),(56,79172890468361),(60,3245547058904539065788997959163953),(61,84121834545192),(63,126035128889807458126962729),(64,84121834528808),(65,84122371432488),(66,8301904128510815764552),(67,648593671881523241),(71,126035128835749417312296977),(72,1148540514956050552),(78,23295369906022628391937077839463862105642412048424),(79,8301958157964865118341),(85,477901982886594815883943747725),(87,8301967165713808564359),(88,68010157747890537482051728),(93,3211677551755978414082067196615399095620698120),(96,7674764377299790995598),(97,72845344589564887233036424),(102,421970241705587918949327415112471710703635),(103,3300654585889090928969156612836980741860638724),(104,130869245478019521155612691),(105,702645114888167556),(106,1491011),(110,631418941572174994578355667078),(116,3456759802112935742742340370331298469932892181),(120,707149264204210309),(124,529896674274061642701094961207),(127,51513548157273642575244132079219400710),(130,14647012062339038109700),(131,7932969247039242313876),(133,129660504112334830194294803),(134,2329486769000774954205589980249645365086154984430896513028),(136,869295344135118995),(138,4828255632155160073100154185134072239816556584),(139,11363464594522804396052),(143,87421443301508),(149,100615985537171),(150,999917325649174660),(152,1040435979809448071),(153,314473646274736963220765335593),(155,7932955736791659372584),(157,7896026205551691227270),(161,115465624213968196416708655),(164,968376734893375635),(165,1085491219013312672),(167,548888),(169,963836847757901897),(178,2150128559605231334346751075393563),(179,122060488827037),(181,549700692145365843257385468049),(182,105561237364800),(183,17114595424),(184,986374640124461203),(187,6789122479188201316392),(189,11806488200064943775769),(191,14020088505352482988085),(192,2535563662182935433296210846433284),(198,36573843384974869593858077),(199,131951932645510),(202,103914654621847),(204,314465182133594508309005803540),(206,4462518872524992528125962727432245),(212,34896786292617753598248084249559560141368325234708),(213,51512128628777171925999999482564354079),(215,9371954918371362455710),(217,8080394567646874599564),(218,126458737123534),(223,64985740238497216365363254),(225,9445746397715199697049),(229,4237311749177297981555786200275051154778791982),(234,711654512695975969),(238,4868134868182075034638133114929184),(241,7047480478460130828312),(242,279807698175895001061485166609),(244,7896075758891352981590),(246,34894767858756870447681648983888226573354873077804),(252,762629401696575079185786511380),(253,1013430876330254481),(265,309071608233917839066560810585508399901809738808180740),(266,224307217989731),(267,216060880781411),(268,1148550411231920335),(269,990879889489035325),(270,132502091145256),(271,633902376256351068415522447400),(273,15385147560757058314260),(274,1013396238090027144),(277,693265463762203131503955836936),(280,10773348923201055662084),(281,95118829854760),(282,66498004403236016451911820),(283,123709756727446),(284,1153054010859167904),(285,11544076420),(289,93696104699460626541699079),(291,11363685274753373151252),(294,14093884491595489222703),(295,10847144907794660253702),(296,10847144912193109417990),(297,127005338427432),(298,100616522227752),(299,127005875298344),(300,114859316629765052390809620),(301,1040432130981879958),(302,8265109720105826910272),(303,11806479219254303629329),(304,14429773959),(305,69520245219352135603372073),(306,1035927981531652230),(307,105565532897321),(308,68625756456078315395662742737931534439),(309,14765162637),(310,7708048548278898633409100779954214),(314,274853519207739438184538759212),(315,126457663250599),(316,8302034753246813479057),(317,101716033871912),(318,64986515060298955814387752),(319,7932928714642595979400),(320,37783101291044110716018729),(321,6789194543930004275240),(322,8560118009300832780328),(323,1032487936557347487537950957592),(324,8560118003803140194344),(325,8560118009300832550952),(326,6287925832425859360697507331366962),(328,990895282853224596),(329,1806001728584532012),(330,77380144799402424238579865),(332,15033630816),(333,9408924972110560370878),(334,64986552030352146531819652),(335,1711437685778645052),(336,11602063207603230047492104238926142863872901759005),(337,828750302903738518),(338,102266259734690),(341,2576175541247758991868556340953154),(342,558499136123879454),(343,83571004678216),(345,7932969247039242313863),(347,9445818464106941382829),(349,38388006990267039651184700),(350,1143998427991883804),(353,968361341596369043),(354,252559717098202302111119622148),(356,15385147566805177770004),(357,279805884528803071295477833760),(358,8620910540316525224013882622099503),(360,38388006967746290789048373),(361,945896811412502722554310058062),(362,1153045214564720797),(363,255046176163273525740431646761),(364,5152281742740121750094793346826382),(365,84122639843460),(366,968380035038912647),(367,1144045712428351662),(368,19647258425753687946420244),(369,38388006967746293205286953),(370,131403989049519),(371,9445746396612466475140),(374,314468810017930061362114166815),(378,11806208965891655467037),(379,1013431975707648145),(380,96718751479049957876768785),(387,18480553841315143450695213909453526529640807239019516020359184),(388,277330607695589446404865884176),(389,106114751782952),(390,1085469776657268776),(391,716156463525953660),(392,9408924951217557668015),(393,1085469776657268881),(394,106114751766568),(395,97318390079528),(396,132503030833192),(397,6752197451547725799519),(398,262462633466165444101101944862),(399,96718751479049958212427805),(400,968375085223272584),(401,132504104607784),(402,132503030603816),(404,557119264551798123170619637809),(405,1013413280990077081),(406,4686036011203080994878),(407,628941248031047284151924457609),(411,126035128867289459990233148),(412,309519166034487785762796896316),(413,7220847338065807797775501864902677),(416,1387137824704372755),(420,37783433282871452972195881),(421,139652339015799),(422,77077322972126664818163832),(425,11437526291494960676886),(426,7646782895130054670844387771473973),(430,4219251282054889275498432847511686),(433,106115288719400),(435,101717107744808),(436,106115288473640),(437,63473212974265539158703144723340951583),(438,37783470248423791700189209),(440,64986884076245223163854888),(441,130870721258093759498174490),(443,38387859353240412939870237),(446,19647332230744382502076436),(447,1711436585125814331),(450,1008924526312685632),(454,1365185175439622160390),(455,114859759342613973703311405),(456,1148550411634614487),(457,6247244621162348395399592877989894),(460,14647012049144898576388),(461,14352044306644888551455),(462,869298643609600157),(463,21103786600415720133422095515993243679),(468,1044962121572868231),(479,131956228079773),(480,15237582629110666403887),(483,67102725648525156399825031),(484,314474552784620701765276704800),(486,1148524020670759074),(487,1040437629144195247),(490,38388007003777839204311069),(493,860288145685758111),(495,631421964071222991588758380697),(496,105784551419035302683590686),(497,11363487113620989648921),(499,5152281742740121736583994464714894),(500,1143983578947231797),(501,9371806280889344049310),(503,11806488200064071442464),(504,15347983837391013412896),(507,314474552120375782775898505247),(510,762635747376518423623556849717),(512,3210026233041367851037),(513,9445881516151260446895),(514,127008022913159),(515,77077544364574144218267712),(516,1148548761762930849),(518,9408852901320436670624),(519,13909417040410885677094),(520,1148550410560610463),(521,477891102111388306520408391710),(522,2576128491969815615461235752165404),(525,13208440776058102145091),(528,1144037465621373086),(529,8120991841),(530,126035128835747217416822825),(531,765085332285368784425711026229),(532,7646782895130054670844387771531317),(533,84122438516868),(534,77380144655278989154451496),(536,107599010100150317097787465),(538,38388006850631809420754975),(540,13691822212),(542,628921298135198639545553166356),(545,2150170653798176453410861072367660),(547,1143996777784877175),(549,126458200178887),(550,968378385771577497),(551,126457663250566),(552,126458200121478),(554,11363649242107861958661),(558,2341748230270809861282368854170147404992486148782904688684),(560,15053020595190753755202),(562,9798992004),(564,123315119551120690450546719),(565,123708212748441),(566,83571004743704),(567,8486470635797477507220),(568,9445881505703014006946),(569,108203214755541699262930991),(570,38387896287281850947977286),(572,113945870734198511432958029),(573,11363649245956354228265),(574,708140088780875086135868735505),(575,11400556267445663858724),(577,123155503849496),(578,1966243),(581,9445818464106941358256),(586,250083535267882063511752671273),(587,14093884498194371059791),(588,422001315452576172962174286935346016075796),(589,5866753748655930482821),(590,140202833797255),(591,819742003801809029),(593,128452427041132916653998094),(595,9408852905719422787737),(597,9482639881463565566110),(598,314474552821352054828417941533),(603,131402243891334),(607,15436669071),(608,1144014365272825887),(610,126458870571110),(612,14362542200),(619,4868332964280174423327107244474504),(621,15827698258648691277843),(623,1801489334743490578),(624,11437373174605322559519),(627,126038633730647414276530217),(628,846786653651258483701507989526),(634,999917328065290399),(635,67103020796429785594249361),(638,64986847011609844342243352),(641,794649),(647,284382280271211533532973781148691160724195540906147848),(648,1801492083522560018),(649,309521584181288437595578474516),(650,14093884496544365289527),(651,995397782834741403),(661,2515281263158786803703400460992540),(663,123709756268701),(670,122408425186410819356295234),(671,8486470653941432713369),(672,14093884496543895789647),(679,529896674274160725743000076374),(682,38388006882151508784439321),(691,1013432526134935672),(695,118207567437959),(704,11437373174605322534943),(706,4807240592208833571637136569114649),(713,26296534901074886576562205),(715,126457864577158),(717,126035977494082992298827836),(720,11806208975237504294929),(721,107599010140684363212816420),(726,633902376256387104909458383001),(727,108202919607636518030991401),(735,5152182697260149988047995743748124),(737,732933348158817309264225673224),(738,100063679094838),(740,945882908765635709908103430191),(745,130870721258093759498199066),(748,77380144857949218253676692),(749,7584161833),(751,37783396506509884636176425),(754,85770027999260),(758,132506789404712),(760,15033376793),(761,7708048548278898633409100779954184),(762,8892402629996791210129),(765,544994385696464934),(767,1072091739731173935371474346025),(768,3456776133339973017135667135255494038388785156),(776,7708216907519667890909367100678188),(778,968358042658701432),(779,15906472125),(782,14093884491596093440062),(787,115458245516350257065689143),(788,314465182133603519358027694100),(790,1085495069048692902),(792,140203169374423),(793,9445881510652964102334),(794,11363757328498919055401),(795,131956026753228),(796,4543710399175670537369536663298089),(799,309521583812353561069726736437),(800,11806479192864413949969),(805,1153061707440677054),(806,636367678234040732257176682636),(807,72846340790326953545629736),(808,5192925804921273141655915116216513),(809,9408875427565313441926),(810,554633711959780223426081759273),(812,126035128867289459990110249),(816,886458763716739102561779728391),(823,9408924968811891450064),(829,4686035998006323879967),(831,3456759802611396243640586916833859183545827332),(833,37782141889190203077427231),(837,126041880452186579355344956),(841,38387859393794250868252689),(842,77380107905922524633079953),(844,111225787599515054718165033),(849,126035128849273409461723177),(850,314470925933343350887830331423),(851,36573843236356081890598931),(854,1720444884026638398),(855,38387453479834795660148768),(869,9408879932265995960510),(870,1072164276793168497290850508841),(871,2109620683221846651329439890481184),(872,1769950938648330244),(873,1787965337157812228),(874,8301904129062719234088),(875,111225787599526599590420497),(876,1823994134176776196),(877,1842008532686258180),(878,279805582297312133344009723935),(879,794711),(880,1396163717401862163),(881,869295893689606294),(882,3514653),(883,3547445),(884,131949784834120),(885,1751958533056086060),(887,3481873),(888,3547409),(889,1769972931565568044),(890,1032478867289171909012273487901),(891,126941712344346214680379418),(892,711654513232584737),(893,77077323003627120782090373),(894,131949516423265),(896,15532302638996890222600),(897,3514649),(898,3547417),(899,1040449723704746024),(900,3456780220052196516919280683034774613589639172),(901,3547421),(902,3383583),(903,2393557084698662332589892580884502),(904,3547423),(907,3252517),(908,8855477605104289464452),(909,3186983),(910,314474552489378214395135647773),(911,3252519),(915,3449129),(916,3481897),(917,3547433),(919,9445746393866841890961),(920,1783483730447679532),(921,9408852905719489896601),(922,1819512527466643500),(923,1842030525603495980),(924,2535600817613446976242041622028341),(925,37783396506503285150490665),(927,72845455256526777952116878),(928,3121461),(931,115154169283443240294711316),(932,1441187618040832017),(936,1387177408666705956),(937,3547447),(938,1787978535861379090),(939,1148550411701723343),(940,4464580473187998277652),(942,64684615408069254316466217),(943,999917327058239608),(949,3547457),(950,9408852909568518791321),(951,3285353),(952,250085953045702788528489005064),(953,402911604467305548626650698080924291088388),(954,14020088505352818434077),(955,15385134061506068627506),(956,15938536383717355175986),(957,14610298737421724516418),(959,7181353014),(960,123157517115446),(961,72846082373759442292351016),(962,83571206201417),(963,314474553042879622396837797929),(965,3383639),(968,9408924968811085684889),(970,6789226065828122787972),(971,2150173131189928875084353894891550),(976,3514721),(977,72845344517507293060857896),(978,8322490455),(979,886403455877005073692398051398),(980,1148544911525994536),(981,47152793000966896682016823),(982,3416421),(983,3449189),(984,3481957),(986,3383655),(988,3449191),(989,314470019275912664308439752745),(992,14647043593583743614985),(995,4612235510912603635741),(996,309517654655852330344134361124),(997,172884214037719771400932070998304895778876),(998,11437553318590417354774),(999,85770027933724),(1003,13614165527149926465544),(1004,3481969),(1007,39553203948530946810815529063941601174741299109928),(1008,14362312825),(1009,85770027851804),(1010,2535528999559530106184172130435080),(1011,36574359943354027390402592),(1014,206724293140598),(1015,6491004975546562053424275075375136),(1019,38387859353240413409640479),(1020,1080982120351064196),(1022,716158662482231443),(1023,881506399096678750456002289705),(1028,314473646385435442612294574127),(1029,38387859353240412604325905),(1033,314474553079782138637051363405),(1038,85766269542453),(1039,1365185175439756402694),(1040,886442145340542829720847048774),(1042,38387195256937462955900969),(1043,8121032745),(1048,869283245211238428),(1055,36573843258876828940754973),(1056,126451421356105),(1057,4605276767710550536411412497807127082120495134),(1058,124826276857169123924820030),(1061,68009198620783145752141852),(1062,51177427936563469212387987540404125700),(1069,1013428127618293917),(1075,4612194975767178092576),(1076,51177427936563469212387985891740778502),(1077,55617339931263982550155304),(1078,123709890871416),(1081,11806479192865823432736),(1082,126034354072493372836585513),(1089,33853944789819433645621292),(1094,9371914347487110922366),(1095,15034138720),(1096,711654509541597217),(1097,72541157550092636624748568),(1100,299617156655956188533417549841),(1101,8486470652292232568982),(1107,38388006945207401125765145),(1108,51177428023221085793878941840464576518),(1113,13134545706772720951337),(1114,4612194980714175078429),(1115,37782510824075525559132180),(1117,83572547723273),(1118,119860593524856),(1119,968380035106267295),(1120,4686036011203349512252),(1121,711652312061845537),(1122,1720444884026351671),(1123,824242854582845560),(1124,38388006873149807557607455),(1125,279804977834402326029422370845),(1126,8301904129062719357064),(1127,702645112807104545),(1128,139650191532151),(1130,123708816695429),(1131,16107118697),(1132,123153423269913),(1133,15033171993),(1134,123709890871368),(1135,314474553079768622890031177759),(1136,14362787959),(1138,93394131760212470410018852),(1139,15348254081406537539601),(1140,15033376855),(1141,123709488029855),(1142,123159664599136),(1143,1013428126947205273),(1144,8389107741),(1145,14430027799),(1146,633893310272011227667870621849),(1147,14362288225),(1148,4612194980714644938793),(1149,9408888943313541456062),(1150,968380035038945433),(1151,8486470652292232568985),(1152,11437553313092724973609),(1153,208920095203435),(1154,2150098843603716459575852614696964),(1155,1148524020133732502),(1156,11437526295343385714710),(1157,119860593139845),(1158,277331515718263861816842534956),(1159,113945095885355379520225302),(1160,8117414155484079988869),(1161,8301967182756440096913),(1162,1720444882952609847),(1163,1085491220019945617),(1164,33854018585804027250196524),(1165,628946386297930151885222052014),(1166,1072164286016540534145626316841),(1167,4686036011203349512284),(1168,126452159684713),(1169,11363757335096324431892),(1170,37783396443433098486734877),(1171,1148550411634614491),(1172,1148541614736023735),(1173,39881302521181483182598833949612605573),(1176,828746454143115304),(1177,309521582115032403515944443929),(1184,314474553079606475708776751124),(1189,5756068766864311230488),(1190,38388006990255492161773599),(1197,14610298719827592028177),(1203,38388007003766291043885087),(1205,11437553330685045284895),(1207,1153045214430617760),(1208,97021757823331892105879612),(1209,9408668240540165488790),(1211,36574359943354027524718624),(1212,14093884494344268242975),(1214,13577312602188096593959),(1215,13208949690512576405571),(1216,1013431426018902040),(1218,80273342496888),(1219,93696215424963814657089558),(1220,140202833617055),(1221,34714098371530974360876913147404806476809793323014),(1222,299617156988173228844136005649),(1228,89464532510094128935411720),(1245,421971238626495623837783361260723659489286),(1252,14093884494344268259387),(1258,51512128628785935752721459062409437215),(1263,309521584181288437595578474532),(1265,725163659088871452),(1267,215421213909605466986906886161),(1269,71946615370702779726509971208621162502),(1276,11806208974138932191261),(1277,14093884498194169839678),(1278,14093884498192558907423),(1279,105561237299264),(1280,9408852908468268966041),(1283,3383607),(1284,14093884498192760234015),(1285,3416445),(1286,15089733919010300411908),(1287,14093884498193834369086),(1288,11437553318590417379350),(1289,5645320753929161023537),(1290,11437512784544503603222),(1291,11437373172956055117855),(1293,3383679),(1294,13909417057452846129197),(1295,38388006873161902319960095),(1297,3121521),(1298,314474553079800153585719410768),(1299,11363757328498918924313),(1300,8301863582922177691784),(1301,7121271962204766388360),(1302,108203214782563847118823494),(1303,6288002587429152938681807942377525),(1304,725145517147291678),(1305,3121473),(1306,15348154995619142377510),(1307,833250051756654632),(1308,869283249036984350),(1310,9408852909568585900185),(1311,1148541614803132575),(1312,257522055762161382530610438152),(1314,1711436584253612092),(1315,1153061708514517182),(1316,9408668240539762811030),(1317,833201119059836952),(1318,1148536113352401028),(1320,833231906056503320),(1321,14020097521898996146268),(1322,14093884496543291547703),(1323,20771337599837721755763337266649415684),(1325,1416267480067752096550160367624577235917570077),(1327,1387138925356941332),(1328,9371806280889343991966),(1329,262470492037476332793191841836),(1330,9445818456959310045329),(1331,101167351906367),(1334,17046626391),(1336,140202162249881),(1337,1072091741169988442425332670500),(1338,8265109703064537825376),(1339,3416373),(1343,1080947481573662744),(1344,1148522920622260386),(1345,38388006850631808615440401),(1346,9445746393866707402911),(1347,7895931627206777421888),(1348,725165861937872960),(1349,725166961448943632),(1350,3449209),(1351,1080963974248079414),(1352,8302025743298712567953),(1353,139646433435753),(1354,1153045214363123871),(1355,4686036011203685048382),(1357,38388006850631808145678353),(1358,9445881507353287975065),(1359,999920078253432979),(1360,703187724824897537175839735820),(1361,12685009052),(1362,1040445326731427912),(1363,1153045214564819104),(1364,4686036011203080978492),(1365,1391681012522254396),(1366,14020097521897922011165),(1367,126458199482487),(1368,314474552304843223513463930918),(1370,309521886228262374873621823520),(1371,911162256478245238451875618857),(1372,7261573110636117258354211385303138),(1374,11437445230550093045801),(1375,6789122481387425824901),(1376,37783433282875301464260644),(1377,37783433305389451108974621),(1378,1148541614467588255),(1380,1080985970789261444),(1381,1711436585125765173),(1382,38387896201690914952200230),(1383,38385793119740276307787798),(1386,1387141674270367780),(1387,2535593383624579634376039356162070),(1388,11437512784544503603238),(1389,11437553318590417379366),(1390,1711437685778513980),(1391,38388006895662307465281567),(1393,72846082535910472508784797),(1394,1080963974516547638),(1395,122060220211335),(1396,38388007003775639509983263),(1397,19647332235247982129446932),(1398,633898146676441616215547707565),(1400,37783433354935644885319712),(1401,37783433354935644281241632),(1403,1441249191900184608),(1404,15638249513),(1405,15385147566806989807669),(1406,123709487833235),(1407,1040423327975784488),(1408,11806479192865621934111),(1409,123708816654469),(1411,1148538865956675741),(1413,89464237222577361335427080),(1414,1720444882952634419),(1415,8855148793948214386743),(1416,38388006873149807557795872),(1418,89464237222577360865640456),(1419,14429184023),(1420,1071984270166900942),(1421,8117414157133750182035),(1422,62870636653085369849487502),(1423,126035128835757662777286697),(1424,15790975927630359339028),(1425,14093884498193834369118),(1427,711638568434917431),(1428,828746454008922145),(1429,93696104744499372399837215),(1430,19647332235247982129479712),(1431,14020088513050473963612),(1432,14020088513050473570349),(1433,96718234826099057001496593),(1434,11806353092076122742801),(1435,7084252354570109820981),(1436,990895282853224581),(1437,26296424243129542303277076),(1438,8302025743298779676831),(1439,14130777986341723316284),(1440,3002106140506260349597222644973585),(1441,8302025743298712887456),(1442,11806479192864883712025),(1443,37783396461468940560269372),(1444,14093884498192089227295),(1445,86869539627038),(1447,14093884496544566927454),(1448,314470321470415540720478142508),(1449,123615100264526885496700934),(1450,2535581006341135292622127065735221),(1451,1607853794636169276),(1452,127008694264015),(1454,118210789040275),(1455,968374535333118072),(1456,1148541614467588279),(1457,389300641935232441916208542080267184160785),(1458,309521584181288437595108573213),(1459,109413756493959),(1460,4259615214973086965939501976721855834537443372),(1461,77077913376038258994585776),(1462,828754151395762311),(1463,14093884498192089145375),(1464,633883637574137181230851162269),(1465,716156463525953590),(1466,1153045213624926303),(1467,9445881516150522241184),(1468,1148541614467260563),(1469,9445818456958974943392),(1470,9445746396066401747101),(1472,126035017979635242799374362),(1473,14020088513050473963580),(1474,828750302635278469),(1475,114859316620751259287593005),(1476,120956547833989),(1477,633898145016036472505312231584),(1478,37783101282021518969380881),(1479,314474553338099611561124937788),(1480,633883637721715641268445642897),(1482,126451958226985),(1484,1040432681274491015),(1485,3023159),(1486,38388006873161902521286687),(1488,115459204999266211096936499),(1489,21104030014093089654154149078323462164),(1490,9408924967160811716770),(1491,140202833797270),(1492,963870386419851397),(1494,124826276857168573564903465),(1495,140202632265839),(1496,101167352037439),(1497,8121098345),(1499,120959970476164),(1500,14093884498194169970750),(1501,131949516365865),(1504,100063679160374),(1505,131949717823593),(1507,9445818456959444811983),(1509,819741998432395327),(1511,8322490473),(1512,122105677222655503525879852),(1513,120960306487444),(1514,131956831363177),(1515,7047444454062500708488),(1518,115461787282202461265649695),(1521,707149264137011320),(1524,127008022667399),(1527,37783433354930146722947097),(1528,14899929111),(1529,11363649245956488470569),(1530,120960306020484),(1533,1013431975908974737),(1534,9408924972108614082722),(1537,999917328669024391),(1538,25502244924),(1539,14020097521898996146236),(1540,1711436584052031547),(1541,1153061708313092311),(1542,12885426201),(1544,111225344864155832655675433),(1546,262474118076930293647676858374),(1549,1711436584052072507),(1550,38388006895661207953637405),(1551,108203214755541699464142895),(1552,11363757329598631878676),(1554,1148541614736023705),(1555,8322490465),(1556,11806488233050628382752),(1557,9445881505702342918306),(1559,968378385771577503),(1560,118207567093831),(1561,118203875909655),(1562,262463237744553761983627837444),(1564,3457034754419874204058988976873740450589384729),(1566,30575489467444639920810319109345845284),(1568,981902380337037398),(1570,51177306242105847302383458256748167174),(1571,732917933985560745725237952520),(1572,15237582609869884022815),(1573,10201530465),(1574,869283245211238424),(1576,11843381719552337100862),(1578,1004420922859913246),(1579,16624095218389588881104917),(1580,114859316620756203868667949),(1581,115457101795697490986917919),(1583,14093884498194169970782),(1584,66498484090639526938181777),(1586,72845455265533977341075596),(1587,309520675531379683284700364822),(1588,93696104744499372399779865),(1590,11437445232199360462895),(1591,968375087236694163),(1592,981899631557910648),(1594,14020088513050138124341),(1597,1153061707776245975),(1598,123708883902597),(1600,828750302635163781),(1601,123709756727431),(1602,72846082535909921343643801),(1604,1315832450431440257448942230054333931317297173),(1605,123709487833241),(1606,122060220588185),(1607,314474553264218049226603929629),(1608,6789122481387425898629),(1609,111225344855152483302383633),(1610,1035946124077375622),(1611,126458266828934),(1612,4259615217133325877717608864581077478777798686),(1614,828750302635262087),(1616,14093884498192559169598),(1617,106692389562949135944310825),(1618,314473646385435442613838397520),(1620,118210789040263),(1621,1000352269977598010409483690016),(1623,58035154677005093749031057),(1624,14020088513049064284205),(1625,170982179258472),(1626,4612194980714980483113),(1627,122060220588179),(1628,15385147558008279416877),(1629,1035949974515990662),(1630,12886450351),(1631,1153061707776270551),(1632,1153061708514517214),(1633,7708078258839841491549495354630173),(1634,100616455241791),(1635,11363649242107862130708),(1636,38388006945207401125904416),(1637,314474553079777608646191734809),(1638,1148541614803345562),(1639,314474553264073912597447180310),(1640,1153061706366836926),(1642,7932969247588931018900),(1643,228706539716712),(1644,9408852905719288570009),(1645,139653412757623),(1646,14430101654),(1648,140203236450511),(1650,38385793119740276307656724),(1652,1148541614937350301),(1653,14093884498192558989367),(1654,3568538476257635046128936893837132156448686086),(1655,11437553313092724842521),(1656,14899929223),(1659,1148550411231420573),(1660,1387141674270367764),(1661,11363487112521276694548),(1665,64683471890091664535527488),(1667,89767428043307229095829545),(1668,314470925970277376929588224038),(1669,11806208975238309601309),(1670,72846082459332233862955144),(1671,292173496529775498564542390301),(1672,262472305979671133941301526556),(1673,933445177517486532621052477519),(1675,292173496529775496914805170198),(1676,77379554359468630516039833),(1677,2150098845719558045365482201071620),(1678,206716307046455),(1685,11806488200064943783967),(1688,13134550211474074664996),(1691,725163654659670032),(1693,8264848494286016135264),(1694,9445818456959444263057),(1695,1013398437112578076),(1697,1148550411634614494),(1698,11806208974137992667153),(1700,11363649248705133297709),(1701,869299743725289634),(1703,10847144917140509089798),(1705,309519165997544756919495245870),(1711,1157557610485874752),(1713,93696104915636158239940630),(1714,8301863596116719902868),(1716,716156463525953656),(1717,1013431426018943096),(1718,1013429776952729720),(1720,1013432525396369528),(1723,648557933122297881),(1726,1153045214363574432),(1727,1148541615004549240),(1728,7342632904284024488068),(1729,8892344073304957091960),(1730,9445818456959310471328),(1737,3984960646211910934569),(1738,65977744695337),(1739,131949449257033),(1740,1144040757646008425),(1745,124826276857169123925016614),(1747,999920078253678749),(1748,8486515704233505439878),(1751,89466672481051857104838697),(1754,38385793119740276307787796),(1755,5645361291824506896504),(1756,14093884498194371297374),(1759,15436030057),(1761,11437661439067005837365),(1769,13577312602188096577573),(1771,14027366532),(1773,1387141674538803220),(1774,7637744768020833730696),(1775,126037785180420023637155881),(1776,8191345273908451582099),(1779,122406174444905658178387972),(1781,1008890439170834528),(1782,11363649242107862032389),(1783,93997782959210404992327709),(1784,1144019320927789214),(1786,130306893521044),(1790,11363757329598631878681),(1791,1720514703551979614),(1794,1080969471806218304),(1796,100063679012918),(1798,126451958202455),(1799,8302034753246813429905),(1800,990895282853224601),(1801,14093884491596093481054),(1803,8120991831),(1804,123153423343712),(1805,11806488200064943915055),(1808,100615380787239),(1812,77380144848943670346965168),(1815,209465086230632),(1820,9445768917363543564448),(1821,120410952949910),(1823,140202430685341),(1824,1148545463832207567),(1826,1010196854899879905402200621122),(1827,968374535534575763),(1832,4685909879623765975069),(1834,633893309312767021187264168093),(1838,11806479192865823432752),(1839,37781330218939061262123040),(1840,4686036011203483729982),(1841,1035951624051941510),(1844,269902968640626434001976442908),(1846,11806425149670160539665),(1847,14094316844858378477599),(1848,96718677764131257546350633),(1853,139646433435745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1a0d5c1ab1141 0x17a40b789c30ce2 0x214c4df825d06d2 0xf5e4c8895311b6) (w 0x26e44db86cd1369 0xda401d83851272 0x254c46d885304ba 0xf5c3f487b50fea)) (q (w 0x23c401280ba8963 0x1c4c37684970942 0x331c114850f0cb2 0x1bcc3758919084a) (w 0x14ec62f8915136a 0x48c0aa84f100c6 0x16944ea88a11472 0x24044e086350962))) (q (q (w 0x1bc43d68a0b1436 0x1fa43a9872b0dce 0x17a41eb87f50fd6 0x26e46f5825d06d2) (w 0x18ec0b789c30ce2 0xe1449c83310016 0x214c4df89910076 0xc22012c95311b6)) (q (w 0x341c13782b100e6 0x8a401188251b26 0x12fc0e240bb848a 0x26d2158c4ef04bb) (w 0x240455e83bb0176 0x18ec0b789c31372 0xec1c289390016 0x945f489b70ba2)))) (q (q (q (w 0x236c42989bf1322 0x270c33884131966 0x26dc2e8812702de 0x26fc4c8802517d2) (w 0x2e4a988db10a6 0x2ee004836906e1 0xf0c05d8cb31579 0x2fa44db85d10016)) (q (w 0x270c3388991004a 0xec1c2893902de 0x254c46d8853137e 0x20b2005c9bf11da) (w 0x278c0ff83b70b42 0x2c0b789c310f6 0x2c3388654804b 0x3602184c16f1386))) (q (q (w 0xc241b383211262 0x23a44d1812909e6 0xdc601d89b511a6 0x71c4f1838912ed) (w 0xf5e67d887a870b 0x286c30e8c311089 0x12c6508803a892f 0xc264da83090075)) (q (w 0x11c1c382cf1829 0x103c356891512ee 0x55429d81c70076 0x1d4c1d8867109e2) (w 0xb3e3f48a1b0fea 0xc2416780fb0961 0x1d4c4dc85a51bd6 0x24e470c86870fea))))) (q (q (q (q (w 0x270c005867106e2 0xf5a167c00902de 0x346a1c3c0db1a76 0xe144bb83d78212) (w 0x3ec1c38155038e 0xcc45088047059a 0x1fc41d889b912da 0x1ed43fa86e70ea6)) (q (w 0xdc449c86870fd2 0x5bc4e1800b0ce2 0x7416789b70076 0x2282167ce190012) (w 0x1a1c3fa875313aa 0x270c33883711c32 0x248c4e0438782de 0x68c1c2815501b6))) (q (q (w 0x1fd437383b1070e 0x2c3388e190d0e 0xb3c53a816f1386 0x23b401d83711272) (w 0xdc66408794859f 0xa6614c82cf137d 0x9f2028c0510add 0x325418482cf84ae)) (q (w 0x264428388530532 0x21ec01282a28613 0x17fc484838901f6 0x1a1c3fa876b0ea6) (w 0x214c33883ed04ce 0xc2449c83b10a0e 0x17a4005816f1386 0x9601d8991137e)))) (q (q (q (w 0x270429d85dd0659 0x20453a84f1136a 0xc2449c83b1004a 0x270c4c8850710a6) (w 0x26fc14c800b02de 0x209c19689c0804b 0x26fc573853b00f6 0x15465489390762)) (q (w 0x5bc4e180250532 0x2364429400b8016 0x223c005c9bf0016 0x8240438158804b) (w 0xd9423281110236 0x31b43ef8cec8533 0x17fc02383f30dc2 0x1dac33a83ad0662))) (q (q (w 0xa2a184c6e70ea6 0x16a1c2c2570bda 0xe0c6ed405b812a 0x1d445a98460812b) (w 0x241a1c3cd530c0e 0x1204441440f8236 0xed43128bb88963 0x173c1228d08876b)) (q (w 0x317c239844289df 0x16445a886a9145a 0x167a221c6890cf2 0x18345ab860d045a) (w 0x12947144473872a 0x15be3738bf28a1f 0x1fd43f487b50d99 0x8ee15c823a8b3f)))))) (q (q (q (q (q (w 0xc422d9c129120d 0x94c31643119546 0x6423242538bda 0x2f1a007c00f002a) (w 0x143c27640198aae 0x156424e8cba8a1f 0x11c41ec805a8b9f 0x2b2431b84d90c96)) (q (w 0x1214253873319b2 0x12bc2e7405b8ab2 0xf662ac84ed0d76 0x83436a840f00a5) (w 0x18da238c36307a6 0x103c206805311aa 0x24a41e98365041a 0xda4106841e881b))) (q (q (w 0x18cc3258636881f 0x178e1b48d18890b 0x33642538631001d 0x23d45bb800e894f) (w 0x178c11c83750746 0x83410e85ad081e 0x3a10ec32306d2 0x16b61068239184a)) (q (w 0x2dac24584cb001d 0x18ac49385ed0646 0x133c30986568bdf 0x18b66418da88c3b) (w 0x22bc325c3c31579 0x19564fb89db128e 0x3a32cc239001d 0x8e42c584cb0a5a)))) (q (q (q (w 0x3a334c20d0386 0x7f45428a9516f6 0xc8c004826283fb 0x4441b2841d00a6) (w 0xd9436a886a80a7 0x1962131c20d0222 0x3a354cb7b1afa 0x3a35dca950abe)) (q (w 0x8345bd8b7d052a 0xa1453085e2852b 0xc8c1b4840f04c6 0x19a411c86bb0bda) (w 0x15742d646cd841a 0x1ec04084648b5b 0x8c438b87c48dd7 0x1cb648189e48ddb))) (q (q (w 0xf7a13fc36704fd 0x2a431b43df8ac2 0x2a602780c70132 0x2a426884cd0c6d) (w 0x8140f8881a8153 0xf7e0fb83de8e67 0x1192376c6ed0c21 0x3600b800d0026)) (q (w 0x1104087824b121d 0x5e1008abe8027 0x24f23a6c11d0855 0x39523a8c6730cee) (w 0xc2e103841d0616 0x1dec1c086a70da5 0x112425b46a794c6 0x15e02b85bb0b7a))))) (q (q (q (q (w 0xe12224cc0d1091 0x46c1ee86eb061a 0x95c1b3835f06b6 0x18ac12b85ba861b) (w 0x46437543858bda 0x3904007411982ba 0xf7631586c11816 0x16f636185ef00b5)) (q (w 0x18ac2f6848b07b9 0x32aa1eec3230d82 0x158435a448b8db2 0x358a2f7c6bf0c56) (w 0x7fc630475b97e2 0x24241eb85fe8efb 0x90c59583af047e 0xf5e33b83310ea6))) (q (q (w 0x208a02dc6c300b5 0x1e26133886f1922 0x144a24dc1230935 0x29cc1c945138ce6) (w 0x1a1c3fa86e70662 0x39c401d43938cee 0x1e6619886348f2b 0x1e7e2ac86bf0d71)) (q (w 0x2b023dbc3831811 0xe2c61c47c58716 0xeb41d386e70ea6 0x1f7e1c585fe8fb7) (w 0x194e2768cf10ca5 0x22ac4428389107d 0x208e1d289088fe7 0x209635c84f101f6)))) (q (q (q (w 0x22ba422c36711fd 0x24ea435c947130e 0x1af2447c9430d16 0xe2c4478909074a) (w 0x13b42578ba701f6 0x2184538886a911f 0x223e5d380fb111e 0x3ec48483a50ca5)) (q (w 0x166c417465389e2 0x113a45ccbfb01ee 0x194a1e3c4bf078e 0x24d434387f50ea6) (w 0x213c4ca8c950ce6 0x33c45ea85050a02 0x1d4c373888e8ca7 0x223e34387f50fd6))) (q (q (w 0x122a469c16d12b9 0x39406f81410496 0x1b9c1c58923121e 0x265c4cf89350ed6) (w 0x141c3fa899b132a 0x13c407d888f0d0e 0x33c42278bd50876 0x37e3a880d509da)) (q (w 0x37c46986c318f5 0x1af206fc65302de 0x396646886103c6 0x21dc5c182310071) (w 0xe6c45c88210e2a 0xe943738a0b0f6a 0x1fac3f482fd060a 0x1a1c3f389770fea))))))) (q (q (q (q (q (q (w 0x2274339838b03a2 0x141c4cd8995133e 0x37400e88d301ca 0x32dc3fc81350efe) (w 0x5bc06f8347191a 0x10ec27884e50ca6 0x113c257859717aa 0x37601d84ed19e2)) (q (w 0x264a06fc501055d 0x24d41c586770e72 0x234c280899b133e 0x21da072c8d70016) (w 0x1ba400b8a0b0eea 0x2b2434380810fd6 0x24d4427867706d2 0x2c2808505133e))) (q (q (w 0x141400540e581ca 0x39646b80e48017 0x24bc572863f1275 0x8d43f94141928e) (w 0x13643238317080e 0xba40a685890976 0x18642d8801f0512 0xd4c1d2823d0d7a)) (q (w 0x1fc43a987d91212 0x50433b86870fea 0x14b4271842f006e 0x235407a8c7d0c6e) (w 0x16f45bc8ac90dd6 0x2d64276857514e2 0x3945d380fb01ba 0x24d428388468283)))) (q (q (q (w 0x1ce442a414d8282 0x218442e88490716 0xabe0a0814d0cee 0x22245268e3f1215) (w 0x127a203c00d10d6 0x121c6eb84d90df6 0x2e9c29a84e30b12 0x50406e80e516b2)) (q (w 0x221439c887c8283 0x39b4455448b8cee 0x122c0a0873303e2 0x101c491838b01b6) (w 0xabc60683e318d2 0x3745ac8ba701f6 0x1b9c3a9876b01ca 0x53433b86870fea))) (q (q (w 0xabe36186b88283 0x1d4c48483a50282 0x53433b86870fea 0x235c0728ba701f6) (w 0x394646848281cb 0x1d8c57b41418016 0xbc16486f9003e 0x16c427180db01ee)) (q (w 0x181444986bd085e 0x218442a80350716 0x31f412b885d1302 0xe9447d801e806b) (w 0x1d8c5a28d0b05d2 0x3dc01782c910ee 0x2d1c21784e301b6 0x227437489930716))))) (q (q (q (q (w 0xd4283899f11ba 0x23ac3fc844918fa 0x2e9c27687a916b2 0x323406e82570282) (w 0x7e01d88d701ca 0x2b5a017c317017d 0x2f2c4cf803581f6 0x13c449a894f113a)) (q (w 0x1e8a05fc7510a02 0x29c406f40dd8132 0x2fe0b780bf01cb 0x20fa0a0c86b12c1) (w 0x25844578889103a 0x20942e2414d928e 0x1d4434387f50ea6 0x2fc012801f0d82))) (q (q (w 0xc5e11e85ba817f 0x1d4c27880fb06a6 0x171433b86870fea 0x5bc00f85ed0c56) (w 0x4141a940bf817e 0x2fe05f803a87c7 0xd644e8bcb0069 0x24d2203cdbf017d)) (q (w 0x140434284f1006a 0x253a01ac0bf184e 0xf7401a84498a02 0x3940b78407003e) (w 0xd601d80bf1c32 0xd405fcc8d01bd 0x282c376403582de 0xe4435f8c7a81bf)))) (q (q (q (w 0x7e00f803501cb 0x3ec4a38d6313b5 0x177c211403589e2 0x309c2e286770dfa) (w 0x18e44e04407803e 0x7c20389b5137a 0x108e3ed87de880f 0x101e0b780bf080d)) (q (w 0x253c3a988230535 0x167c39d87f5132a 0x3ec41389930d0e 0x265c49a867709e2) (w 0x309c203801f0a02 0x2fe01d816f017e 0x50402d86c3148d 0xe94430803514e2))) (q (q (w 0x7c4a386771212 0x1d4c05f8ba701f6 0xb5449740358fea 0x250c024838b0d7e) (w 0x12649d807f084a 0xd64a380351a39 0x250c02d8cb502d9 0x24ec5ac800f124e)) (q (w 0x119434388d50ea2 0x211c0248b790fd6 0x17a401a80bf093a 0xebc4514049803e) (w 0x29c43cf88d30e76 0xe9433b80bf003e 0x212439d885480b7 0xabc33b801f00b6)))))) (q (q (q (q (q (w 0x1fd43a98909074a 0xd402486770d0e 0x17a405f8ba701f6 0xd601d8507003e) (w 0xe944a7829b1335 0x24241eb85df132a 0x3545d380fb0eb6 0x74538889d132e)) (q (w 0x1fd43a98993133e 0x2de421588270d0e 0xd449a8677093a 0x12601d801f017e) (w 0x289c4a78ce910ed 0xcc44cb86e70846 0x2eec1c88b9480b7 0xea0a0c0bf003e))) (q (q (w 0x267c34387f500b6 0x24d433b8049109e 0x50405f801f006a 0x212465a8854806b) (w 0x32343cf885d16c2 0x32340f180bf003e 0x1e14283803b006a 0x266a024c035191a)) (q (w 0x267c4c988f91a86 0x50639d899280b7 0xe2c02d89950ce6 0x2fc024899f003e) (w 0x1245b0894f0076 0x1df200fc0bf006a 0x3d4215403581e6 0x16e190815d0093)))) (q (q (q (w 0x2e00f85590015 0x4a4422825706b1 0x14040b740bf86ce 0x1d3214dc01f0ab2) (w 0x16a157c6e31216 0x16e0e381d50106 0x32520eacc6f0e31 0x273a190c00d061a)) (q (w 0xd4271837b1bbe 0x255201ac00f01e6 0x100c1ce44078d46 0x8042718291091a) (w 0x2f4c00686c101e6 0x2702201c53901e6 0xa6c4cf44238716 0x1ba4217863e8857))) (q (q (w 0x3cc271894f1326 0x158c00785390536 0xa6c427801f0ad2 0x265429285128907) (w 0x3d42328be910ee 0x122e14d80db01da 0x24d468583a5017d 0x264c2cd89250ec6)) (q (w 0xe2c14d899b10ee 0xa6c4a7838b0916 0xa6c2158483109e 0x7c3508c5511ae) (w 0x21145e544838536 0x26543398977074a 0x12be14d801f0ada 0x123404e84eb0b71))))) (q (q (q (q (w 0x242c07984e3090e 0x15a42b1800f0a72 0x276006862b0bda 0x1e045e5867712ed) (w 0x253c1c584af061a 0xa6c00f856d0ab2 0x166457d448d801a 0x21cc2928e5f0ec6)) (q (w 0x1e045e585e50662 0x36fc4c9830d013a 0xa6c4a7856d0ab2 0x213c006801f091a) (w 0x120e14d8483133e 0x57205fc3d3017d 0x77424580830412 0x21dc29283970a76))) (q (q (w 0x158c05d8369055e 0x24d433b801f0ad2 0x213c46b829b017e 0x2fe241842b0536) (w 0xa0c2e0822113bd 0x149408e86eb0516 0x325c1328751072e 0x87c188832110ee)) (q (w 0x1b0414d80bb06d2 0x213c00683dd0646 0xa6c241842b017e 0x197c23f847a817f) (w 0x776114873b0cc6 0x3cc2718993085e 0x2b0a10fc38b0a72 0x1cec145c6630cba)))) (q (q (q (w 0x87c43b89930452 0x7c2b48563001e 0xa6c4a788270536 0xe2c59b421f8856) (w 0x2fc10f884e8643 0x177c4c9421f8536 0x19dc2d9893488ff 0x120e14d899b08fe)) (q (w 0x264c114828b16c9 0x3c20188770a4a 0xa6c00f85690ac6 0x87c05f842b0906) (w 0xa6c42780bf104e 0x31540eb894e817f 0xda4157805a843f 0x120a145c84f0176))) (q (q (w 0x267c0e788770806 0x3c14d86a118aa 0x213c00f85690ac6 0x1a8405f821f0516) (w 0x7c2b485630ada 0x5bc005803b0536 0xd02005c01f0ab2 0xf4409b401f8462)) (q (w 0x22bc5568864817f 0x17e428a877e82df 0x4d441e421f8bfa 0xa2e2618ab68463) (w 0x304214dccc51619 0x217a157c62105de 0xccc1be42ef86ce 0xdf612b8a488683)))))))) (q (q (q (q (q (q (q (w 0x2512118c1290461 0x2fa44c2442b8ebe 0x322472f448381da 0xcc417083af0d02) (w 0x2d9c654448b8716 0x122c4a282ef192a 0x242a246c85f13b2 0x13c41f286151b4e)) (q (w 0x1b2c670830d04a6 0x3442f8a71013a 0x29c445681d7091a 0x27cc2ba83ed10be) (w 0x14744fa8503110e 0x11ba04ec9f30a4a 0x217c079812303d6 0x19ec456850304a7))) (q (q (w 0x242c161846487cb 0x48c5f48cdd1c76 0x140c161c85f01e6 0x27433d88ad07ca) (w 0x2764f98525110e 0x22b41d781d710e5 0x55413f8123128a 0x324c41a808303fe)) (q (w 0x18142cd87630faa 0x217c07989cd1b2e 0x267428189ed0716 0x27cc2928887013a) (w 0x11346d78154813b 0xe941d789450252 0xf961c581d707ea 0x94e45682c304a5)))) (q (q (q (w 0x2cd441a81ff07ca 0x178443a87630e4a 0x3cc271842f139a 0xe2c4ce850310be) (w 0x3cc43e444d910e 0xaf443144af90aa 0x122e0eb848a857b 0x27428e85250899)) (q (w 0x91456d409d93e6 0x13ae2b787b2889b 0xec45038dc3092d 0x144e62883f48a07) (w 0x133626684d1001d 0x105228acc8b1129 0xedc45385130902 0x260c4f088ad1186))) (q (q (w 0x158e344838b10be 0x143434d84810f2d 0x4cc56688070c46 0xcc412283b10fbe) (w 0x158c0d188eb128a 0x17544f9838b0d12 0x260c4f084e50cf2 0x2744df899d0306)) (q (w 0x15a621289cc8267 0x22b40bd856d8ec6 0x18ec3c3894511d6 0x2744df899d10be) (w 0x32d44e6456f8716 0x15bc2d8c9ed0b3f 0x173a099c13313e6 0x16c410c86bf1982))))) (q (q (q (q (w 0x4cc4fa855913e6 0x4ce04e89bf0a3a 0x133c265862d1179 0x169433c856310b6) (w 0x27cc04e89bf0306 0x186420a86ac8adf 0x12043b08a1b0b76 0x22b41db88a702f6)) (q (w 0x260c4f088eb04ae 0x2744df838b10be 0x4b40b3890a882b 0x251433e85630ab6) (w 0x27642f68b59082a 0x2744df81830ade 0x4ce00689f30266 0xc1466486051399))) (q (q (w 0x1b1c34a883503c2 0x1474350813313da 0x2744df885f07da 0x2cc03c413393e6) (w 0x19240498cbd00f3 0x375c1488b07153e 0x8145488d6d0976 0x1f54736883517f6)) (q (w 0x365c302859b0ec6 0x63c4f684e3139a 0x27d42ac849d01ca 0x26744f9838b0266) (w 0x2744df83ed0a3a 0x24c4c2413390be 0x2a61028ddd0152 0x159c04c804f06b9)))) (q (q (q (w 0x20d426a8a911c1e 0x1d8c1f98d4505d2 0x27cc1c5899d084a 0x27341f68291197a) (w 0x1afc4fa83b701e6 0x322c45682030d52 0x19f40e985128133 0xd9c0418945106a)) (q (w 0x242c30a82a3044a 0x80c29d85570aa2 0x7861db89f30d12 0x20d433e81d3199d) (w 0x13c426a894501f6 0x2640f08589191a 0x27cc35f838b13ea 0x322c45682030d52))) (q (q (w 0x37604180dc8133 0x251403d827b04f9 0x36c33e815502ae 0x20d40e986290a26) (w 0x1a241db861501ba 0x15642b389f5013e 0xe2c45682030a76 0x26fc04c813280f7)) (q (w 0x1a5206ec51d013a 0x3742ac83ed0d8e 0x78604e89bf0a3a 0x27b413dc59f13e5) (w 0xa721aec0dd04fb 0x14aa14ec13d05de 0x286c52a868f13fa 0xfe435787610c3e)))))) (q (q (q (q (q (w 0xc141ae829d128a 0xedc0f0883503a6 0x159c4fa8477013e 0x260c4f0853b0ab2) (w 0x322c45682030306 0x27b404e89bf0266 0x1a8436341e181ba 0x7842c580dd07da)) (q (w 0x2744df81330406 0x2e1414e44158a3a 0xa7609e82ef0252 0x32f41d080b3005d) (w 0x5cc56489110126 0x2a446b68ccd1906 0x2de437582030b12 0x19745c189cc805f))) (q (q (w 0x282c0aa80fb18ce 0xfe4170876301b6 0xbc41a81d3060a 0x2de437589f30716) (w 0x251420a83af13ea 0x27b40f0835d053a 0x80c64588ad01ba 0x26fc1f6851d0266)) (q (w 0x664456402f813a 0x14ec2ac855b13ea 0x221c42f80e30712 0x12b4475894481bb) (w 0x221c4f0809d137e 0x3ec3804133805e 0x22b40bd84f10eca 0x38c46783890266)))) (q (q (q (w 0x2744df80dd10be 0x11820b9c02f110e 0xedc2a68aeb141a 0x1ac03388ad087a) (w 0x26744fa81730266 0x27cc290852701ca 0x233c1c4898313c2 0x374443885f01c6)) (q (w 0x1ae04e89bf005e 0x1dec57583350f81 0x22b42a683b7133a 0x149c0b98133087a) (w 0x260c4f089f30a42 0x217c07188cf0712 0x376350802f110e 0x1b9c01080671099))) (q (q (w 0x1d1c17e82f3028a 0x1a6c57986ff100e 0x365c302836d0592 0x2e9c4ce80fb139a) (w 0x27b406e89f513e6 0x217c46780e300d6 0x260c4f0809d137e 0x8601788870712)) (q (w 0x295a035c20b02ed 0x6c402286ad0942 0x6143b0870d1436 0x18a468580e101ce) (w 0x156c45681cd076e 0x278404e89bf0a76 0x149c010813d0712 0x116017888713e6))))) (q (q (q (q (w 0x76c2c484d51069 0x32344a284ad038e 0x844f0851d008a 0x221c4f9809d137e) (w 0xca41f84045805e 0x120c4e68d970b36 0x12b45c7867913b2 0x22b446a81cd076e)) (q (w 0x278429d855b0ace 0x3764f6899d0712 0x162c4a281c70959 0x11436380dd191a) (w 0xfb428e86a113e6 0x84017888713c2 0x18c2022c09d137e 0x864267800f124e))) (q (q (w 0x365c4b841338cde 0x7341d78873139a 0x1854456894501ea 0x2e9c5388c8d133a) (w 0x156409989ed13e6 0xe24010804513ea 0x2744df802f110e 0xe5408b40218a3a)) (q (w 0x29dc0c4833e805f 0x40c1e1874b0e1e 0x38c198867d19de 0x27662589be808b) (w 0x8f412b8da313b1 0x2c6c055819a8207 0x340f780ef02d2 0x25e423984428157)))) (q (q (q (w 0x1a2433c85910b8e 0x289a077ca1b0f6a 0x1b9c50d81031742 0x27345c188070ff6) (w 0x724022894506c6 0x1a2429d855b115a 0x844af89f3072e 0x167422d8144822f)) (q (w 0x22b433581c902e7 0x1b9c3d788eb144e 0x201c40089450e0a 0x3ec3028b8317de) (w 0x1a2408b84f1139a 0x26741cb885f01c6 0x365c04e89f3110e 0xa4a08bc9ed133a))) (q (q (w 0x1b9c5058b871596 0x1e4c32187dd0faa 0x181468885290c3e 0x2d64485812c82ef) (w 0x142c2868ca513b2 0x2d0c2764189801a 0x66e2c480f71256 0x6240bb8477025a)) (q (w 0x15d447589451012 0x60c344898313c2 0x81c28e85890976 0x844af89f30c0a) (w 0xe720c4c00d13da 0x3dc2cb8291079e 0xd8c3af84ed19e2 0x6c600682070b12))))))) (q (q (q (q (q (q (w 0x2e1c56580b5060d 0x282c3ec847709b2 0x1d3c0bb8b5914ee 0x33bc28689d90e96) (w 0x251440485551996 0x18140c488ad0362 0x162425d89cd1b2e 0x260c4f085750a3a)) (q (w 0x60c4f989ed0d12 0x2674010895f040e 0x276412b81d4816b 0x2d7c279843b08ea) (w 0x27342aa894506c6 0x15442ad890b115a 0x1a2405a853b0aae 0x844af89f313da))) (q (q (w 0x2744fa885f022e 0x127c0698bf4816b 0x2e9c5b08a3f0b0e 0x257c36185590a3a) (w 0x162a069c09d0042 0x156436180d3040e 0x257c28e80b501a7 0x273205ac09d0042)) (q (w 0x5de1cb811791f2 0x27cc4f680b5110e 0x3dc677842a83ab 0x1fc14888ad0e96) (w 0xdec103851d0312 0x257c4f989ed11f2 0x63c14840f78042 0x2514103851d080a)))) (q (q (q (w 0x844af89f30aaa 0x156c17188ad13b2 0x23e41bd80f70a76 0x27d40ea89cd0bb6) (w 0x27b404e89f310be 0x257c28e80d3016a 0x105a05ac09d0042 0x65409c83cb06c6)) (q (w 0x33c428d80d702f2 0x6426788bd09e2 0x14740fe86a90b0e 0x257c191809d0d8a) (w 0x2b8a069c0b50042 0x1aa206bc00d06c6 0x1b1406980f7840e 0x2d4010895f013a))) (q (q (w 0x195c17282de81a7 0x3bc3fd869b0c06 0x25141b183970d12 0x1b144c189e1008a) (w 0x11dc2ab853b0646 0x22b40e48521099e 0x217c4f988870ab6 0x159c4e689d913ea)) (q (w 0x257c05a809d01a6 0x352c1ad40ef8042 0x4e6006836304ae 0x184c09c80451289) (w 0x72407785ed0cb6 0xc8c362885f110e 0x14ec4fa802112be 0x159c267855b115a))))) (q (q (q (q (w 0x3dc04e80b501a6 0x844af80b50d8a 0x156407240d3813a 0x2d404e80d301df) (w 0x8a42c2865081a7 0x6d42bf89cd15f2 0x221c4f9885f13b2 0x1b1400c81330d52)) (q (w 0x178427386fe8033 0x13c407d89cd028a 0x221c071899d00ea 0x10cc015413990be) (w 0x3f408087730116 0x1bfc3928743028a 0x273411484e70072 0x4e429d80451b2a))) (q (q (w 0x27d441a80190b4a 0x4cc48b88ad038e 0x38c1cb81fd0d52 0x27cc4c1851d110e) (w 0x267406980750d8a 0x274010895f016a 0x2d436280f710be 0x6604e802112be)) (q (w 0x345b883151a95 0x1162a186a48057 0x55c05ac11d0dd5 0x8451b80d382ba) (w 0x86c47c40fd8032 0x3f428e8101939a 0x149444380f30402 0x257c00c89bf13e6)))) (q (q (q (w 0x1a5c27541398042 0x2f720bccd931166 0xe74273805f101a 0x267414885e106f6) (w 0x5e44ec82c3115a 0x273407e813913da 0x23f42718945085e 0x149444380f30402)) (q (w 0x4f428e89bf13e6 0x34010895f0032 0x2ec36a82da80bf 0x83451b80fd0273) (w 0x844af801900be 0x8e01189cc81fb 0x276429f89f5128a 0x83407a8483094e))) (q (q (w 0x644f9839701fa 0x5e602f802112be 0x27b40c4c6c50d51 0x8a43a187b10b46) (w 0xcc44e6847b0bc2 0x41c2718945085e 0x14741cb899d02f2 0x257c00c89f3041a)) (q (w 0x41e02f80fd0042 0x23920bcc6c50529 0x179c4e6847b0452 0xa444ce842f06f6) (w 0x83428e80f308d6 0x251419880fd13e6 0x221c0bc89ed11fa 0x844af805f020e)))))) (q (q (q (q (q (w 0x2aac67c40198032 0x14e4298800e8043 0xe0c1ca873080bf 0x41e1c58b1081fb) (w 0xe640d3895b0179 0x58c037808b028a 0x19ac0d4817280df 0x1c140718a270cc6)) (q (w 0x286c403870b0dce 0x1a7c40087af0ff6 0x163a05ec1c9072e 0x1cbc6be886d1ada) (w 0x2f44ce4173841e 0x33e44a288eb115a 0x201c42f80e30dce 0xe5c4f686050d3e))) (q (q (w 0x2f600c809d13e6 0x1b0c3d483d307b1 0x33e44a280bd13ea 0x181434f88070dce) (w 0x27b400c89cd1b2e 0xe5c42f80e3133a 0x2f604e89f3110e 0xd44512803f1a9d)) (q (w 0x41425d818f142a 0x3f459e82910e3e 0xf0422a88ad06f6 0xcc433e8cef0042) (w 0x365c344898313c2 0x1d4c3fd8605133a 0x273452988070dce 0x27b404e853510be)))) (q (q (q (w 0x1c644ec41958032 0x40c591890b18de 0x6c429d85570aa2 0x14d44f689f306c6) (w 0x121c0cd41039436 0x156c59e84e31bae 0x33bc0ca88ad01b6 0x1fec3a98103128a)) (q (w 0x27346cb8a53100e 0x27b44f9885f0032 0x27429a8207133a 0x15646744103817a) (w 0x2f404e810313ea 0x18145d140bd92be 0x27cc00c89cd0452 0x14d4080410393da))) (q (q (w 0x36c0718887040e 0x179c42f89f30206 0x40e04e899d13da 0x72407183970fc9) (w 0xb5445680fb110e 0x15643618ac5174e 0x27cc00c810313ea 0x27442f899d00ea)) (q (w 0x65625f84f48207 0x2f64af81030179 0xa92081c00d0799 0x34540419b801a) (w 0x6c60068b8a834f 0x2e920eac00d1721 0x345fe41e1801a 0x8660068d4a83df))))) (q (q (q (q (w 0x5aa14ac00d07b5 0x34642416b801a 0x4b6006812c854b 0x30aa0dfc00d037d) (w 0x3418942db801a 0xb96006830c85c7 0xc2a177c00d1095 0x344b942fd801a)) (q (w 0x3be07789f4801b 0x15d46778a310d51 0x1cf450380bd0d8a 0x257c4f98331144e) (w 0x274077885f013a 0x3dc4434307817a 0x257c05e86c5060e 0x5cc0384307813a))) (q (q (w 0x22b40e481a9028a 0x1b1419f8663117e 0x1c1442f80e3017a 0x286c403870b0dce) (w 0x64344869d0ff6 0x2744af89f3072e 0x251406b888706c6 0x2744af80bd060e)) (q (w 0x31425b85f480e3 0x86415f82c1009e 0x83c0ea841d07a2 0x3ba062c6c509aa) (w 0x1c605e809d00e2 0x6440c980b700dd 0x1d1437787030dca 0x8a43b880390e86)))) (q (q (q (w 0x27341cb80e300ea 0x71c1038835110e 0x7f43548173115a 0x217c4c189e10032) (w 0x257c05e86c513e6 0xe64ce8071013a 0x22a445680670455 0x6444a286e711d6)) (q (w 0x84578880705e6 0x5fc57987030dca 0x27cc3028b2106da 0x233c0718389139a) (w 0x260c4f08019110e 0x267442f8039013a 0x65c03c406793da 0x14bc6668649197a))) (q (q (w 0x3c25d82911bc2 0x127417b8bfb031e 0x1a5454886c70ab2 0x1f647368835040a) (w 0x5fc40388030ed6 0x14d44e68d970c0a 0x27b403389f30716 0xe41f6809d0032)) (q (w 0x22b2033c99d10be 0x12b4464894511d6 0x233c04e89e10032 0x3bc01c88870712) (w 0x1be03389f3013a 0x248c508813f020d 0x5ec45688eb128a 0x201c3b587530dce))))))))) (q (q (q (q (q (q (q (q (w 0x14d409989f515ba 0xe2c42f809d0032 0x19c03789f30072 0x9143eb8c108073) (w 0xaba033c5e70c36 0x712037c9011736 0x3b43754071832a 0x48c5158cd500eb)) (q (w 0x3d4204815c80f3 0x13c408e86150dd6 0x190c2bd86190a76 0x200c40287d90f42) (w 0x27346cb86050eea 0x22b402d871d13ea 0xe400c80bb00f2 0x27cc4ce84c3110e))) (q (q (w 0xe451b89ed137e 0x5dc4f9405b92be 0x27b402d8887013b 0x2de13487d280b7) (w 0xc7a05ecca30af5 0x251406bc5030ec2 0x3be1c4803906ce 0x15ea06bc38901ad)) (q (w 0x2514134879d0636 0x22b409180ef01ae 0xe400c8e510cf2 0x21044ec84c303be) (w 0x39c3468c3481af 0x1f1c12582cb0212 0xebc6878d1705c2 0x1a04198838903be)))) (q (q (q (w 0x3bc53888ac81df 0x260c4f0801910ce 0x276444381df0072 0xd7a077c9f31082) (w 0x4a464a813384aa 0x27d4077894506ce 0x16c443803901ae 0x35e4df89ed133a)) (q (w 0x323445686dd1289 0x15ec4fa853b14e2 0x1da43ec87a10516 0x35c18083fb0ece) (w 0xe400c89d91082 0x16c443838903be 0x26fc4f6899d0986 0x278425689f281af))) (q (q (w 0x36c2cd40ef83be 0xb844e68d970ec6 0x29c44f988ad13f2 0x77c01c80ef13ea) (w 0x267402d88870712 0xd7a077c9bf13da 0x251209fc36704ae 0xe407781738e0e)) (q (w 0x232c4e640d781ae 0x15ec29d8c8d128a 0xc041fd87690f42 0x644ce84c301ae) (w 0xe240ef89ed0072 0x16e4df805b110e 0x22b4477812304b9 0x14ec47f89450786))))) (q (q (q (q (w 0x286c5078b23074a 0x27d4344869d0ff6 0x83400c89d9094e 0x2b2206bc03913e6) (w 0x22b44fe853b0daa 0x1a743fd8a1b1916 0x642de89f50d12 0x3be01c89f3072e)) (q (w 0x35c07782631289 0x27cc1cb89ed146e 0xe5c08b803912be 0x27ca06bc9ed13e6) (w 0x45e4f680ef85a2 0x29c407d8d171159 0xe2401c8193974e 0x276434080d70662))) (q (q (w 0x16c06b811713ea 0x191a08bc9d9110e 0x2de30d8679016e 0x276405b8ba713e9) (w 0x131c06b83051082 0xd9c094806b106a 0x25144f6899d0072 0x2de443805b022e)) (q (w 0x22b44f981cd020d 0xe408bc0191916 0xebc55a4195928a 0x22b432e89cd039a) (w 0x27d44f98a710326 0xe2401c89ed032a 0x1c1c06b89450662 0x221c02d8039016e)))) (q (q (q (w 0xebc24a89cc816f 0x25141988c8b115a 0x2dc18083890072 0x27b4443805b01ae) (w 0x323406e89f2816f 0x221c02d80d70072 0x2e9c02d40d7816e 0x16e01c80b70252)) (q (w 0x16e02d80d713e9 0x8c05bca3700f1 0x1fec50d8a09115a 0xe44f98397155a) (w 0x25144df895f110e 0x114c698402393b2 0x1d0c3da87b1145a 0x186456a85c70e7a))) (q (q (w 0x88424484910cae 0x3d421b828309c6 0x47430a80910dd6 0x325c4e6826518f6) (w 0x28dc19180bb0622 0x25144ec8681133a 0x27cc1cb895f0d82 0x8c4fa803900b6)) (q (w 0x23cc6b14023910e 0x273416b8def0876 0x221c4f983970046 0x25144ec8681133a) (w 0x282405b88ac8047 0x27cc55687fb1436 0x221c01c83dd13ea 0x2de4df895f00b6)))))) (q (q (q (q (q (w 0x22e046808b1209 0x195c0a884911be9 0x23610484d30192 0x22e039808b1629) (w 0x107c32b82c10205 0x824269808d083a 0x5840b1808b106a 0x278455081910112)) (q (w 0x1b943a187291306 0x1b041cb8bf30e8a 0xcc41148c1d13ea 0x17640814089839e) (w 0x3c04480db148e 0x29c46708c0b115a 0x27d4360862b03de 0x644e68229183a))) (q (q (w 0x26fc02d88870072 0x8c05b89f30662 0x8e4af899d128a 0xe4044c2dd1929) (w 0x2365338b0c8117 0x33540ac81af1711 0x2341a180db0532 0x201c3fd86e71436)) (q (w 0xd944df89f5155a 0x14ec0948cdd05ba 0x16cc1cb8039191a 0x221c4e6822913e6) (w 0x8c01c808b0e0e 0x8340c4402392be 0xe44af80230117 0x39c300402380b6)))) (q (q (q (w 0x30d2046c33101c2 0x1d8c073868d1972 0x1f1c08781090492 0x345c68789f905c2) (w 0x27d453888ad075e 0x260c4f08019095a 0x1a0419883890072 0x8c44389f303be)) (q (w 0x1b9c0468922816f 0x734403824b0ea6 0xec42568add1562 0x32634083310712) (w 0x3244fa86bf197d 0x278400c84e513e6 0x16c443813d1306 0x276405b89bf0046))) (q (q (w 0xe9461740b78072 0x394433c88ad191e 0x14ec1308023110e 0xe464a8c8d13e6) (w 0x3264ec80b7128a 0x84418c809b0185 0x4a41b3827f001a 0xbd425e81648137)) (q (w 0x1d8c1d981910af6 0x88c45b86e50f42 0x30e0ef83891642 0x69c35886b3056d) (w 0x84402e8af909a6 0x26c06180db08de 0x29c404888ad08ee 0x14ec4f980c913ea))))) (q (q (q (q (w 0x3234279805100b2 0x260c4f08019192a 0xfb44ce805b110e 0x2dc4a281290046) (w 0x27d202cc9bf0072 0x23ac5d388ad1192 0x27cc01c81290032 0xd9c035883503b6)) (q (w 0x4a444380230712 0xe402c80b7128a 0x197418b8d0e80d7 0x29c445683af0f8e) (w 0x27d431583890072 0x77c4f089f3095a 0x8c02d8887137e 0xe42f6817300b2))) (q (q (w 0x22b202cc05900b6 0xc7c4fa8a7113f2 0x27345f98a770ec6 0x26fc44383890072) (w 0x1ffa04dc02300b2 0x15ec4e68d9508b2 0x1b9c3d787a10636 0x2b744038801100a)) (q (w 0x77c1c4899d0032 0x26c4a28059110e 0x27cc4df80230072 0x2c0471080ce8193) (w 0x1c9407080e707ea 0x11dc58f80c30ec6 0x22b429d8091139a 0x260c00c8a71191a)))) (q (q (q (w 0x77c1c4899d13c2 0x25140948059110e 0x8c4f980390136 0x16606489f5137e) (w 0x25140118117110d 0xe444fa80390e0e 0x1ae02d805900d6 0x27d44f981cd1191)) (q (w 0x644758ba7115a 0x8c02c88870712 0x26e4a280390252 0x1e1c04d40b7816e) (w 0x8c035805b0c76 0x8e4f980b70b4a 0x2dc011839113e9 0x572011c05b00b2))) (q (q (w 0x80407982a3016a 0x251202cc0390046 0x294402c405b8112 0x1664af8039027a) (w 0x19e039830300cd 0x1c4c29e81e70179 0x204c1a486f30e6a 0x19c1dd89f30d12)) (q (w 0x251419887bb00de 0x260c00c81a311fa 0x60c01c813d13c2 0x267426185cd0046) (w 0x27b44fa861b137e 0x19e02c895f13b2 0x19c456804500b5 0x276401c895f00b2))))))) (q (q (q (q (q (q (w 0x1164fa89ed137e 0x24c25280611309 0xb640b48bd7018e 0x2b427b81c107ce) (w 0x16e09181eb0ad6 0x16c5f180a709ad 0x191c0418caf05d2 0x79411e87d3106a)) (q (w 0x25141d88d090a06 0xe40f58123053a 0x267426185cd0046 0x27b44fa861b137e) (w 0x16e02283ed13b2 0x19e0eb8543073d 0x1c455c853b1c25 0x1ed450d8497074a))) (q (q (w 0x13bc14589450fa6 0x22b40f5812300b6 0x186c33c804500ce 0x8c01c801913ea) (w 0x27b426189d90b9a 0x1baa022c99d137e 0x16e0ad815701d6 0x27644f982811399)) (q (w 0xe401188fd128a 0x19e4f6895f00b2 0x27ca035ca710071 0x60c01c813d091a) (w 0x1ac45681d70046 0x26fc033804500df 0x1164f6806704f6 0x4f44f98adf04a5)))) (q (q (q (w 0x276447e8945048a 0xe447e89450662 0x19e02c895f0046 0x47430a803d03c1) (w 0x3cc201846f0122 0x19c4fa84110402 0xf6011803912be 0x4f44f9867b04a5)) (q (w 0x19e4fa80230072 0xf40378071807a 0xbfc21786ce80df 0x14e441a84e3139a) (w 0x3234237809103fe 0x122c0eb89450252 0x29c44f988ad0716 0x60c01c813d01e6))) (q (q (w 0x1754038803d0046 0x1144ce89d900de 0x424369403d937e 0x3bc02c4045821e) (w 0xf4101829d128a 0x27644f680230072 0x1c6645803880df 0x540e982f71069)) (q (w 0x36c5f182e11806 0x80c14e894500b2 0x397200ac0230072 0x20d43b080a905d2) (w 0x27c0e98a07117a 0x3ec30a8c67069e 0x22b41d7801502aa 0x1bac4f9838b00e2))))) (q (q (q (q (w 0x27d43188b790ab2 0x1a0402c833100de 0xf4101829d128a 0x564ec80230072) (w 0x8a037c0710079 0x1e0c30a8039044a 0x41c0e988350106 0x16414e89450032)) (q (w 0x8c01c820313e6 0x1c407289f480e3 0x1bc45689f300f6 0x8c01e8059002a) (w 0x156c15840158072 0xe941e188ad0246 0x25144f6861b0f76 0x129c47e817913ea))) (q (q (w 0xe4011803d0406 0x26744ec80150baa 0x257c13e801480df 0x14d404c401580de) (w 0xf4037895f002a 0x16200ac0390046 0x315c633403d80ce 0x1d8c505869d0cba)) (q (w 0xebc57583f5165a 0x27cc456838b03ae 0x4f400c803d00d6 0x16419880230306) (w 0xe43838945137e 0x4f4161403d802a 0x33841df810080cf 0x237c4e6406b93ea)))) (q (q (q (w 0x27cc456806b0a86 0x23f44a280f300ce 0xe400c895f0402 0xf44df80150046) (w 0x19c01c406b93da 0x1aa037c0150046 0x22f2035c03d04fa 0x1b0467084031816)) (q (w 0x6bc27840718c56 0xdec07d829119ba 0x20343a98425069e 0x28241e1867d102a) (w 0x1c419889cd13ea 0x27cc47e894501e6 0x8c01c895f0402 0xf44df899d002a))) (q (q (w 0x1ae03788ad00d6 0x2cd441a81ff07c9 0x178435187630e4a 0x3cc4f989cd0716) (w 0xf403788ad00d6 0x26740118039137e 0x14d40798100807b 0xf401c80230406)) (q (w 0x43c40f892280d7 0x197c403834f0dce 0xebc34f87c90e96 0x18142cd8b550662) (w 0xa744e68d97128a 0x27cc456838b00d6 0x11ac0798067085e 0x26740c1813d0032)))))) (q (q (q (q (q (w 0xf44f680230406 0x27ca00cc039002a 0x644f6805900d6 0x2645ac8d6a8033) (w 0xf400c817912be 0x5600a80230072 0x66120814304e1 0x8e05f8135192d)) (q (w 0xbf201cc8eb1145 0x26d2015c2070056 0x1d0460340398072 0x132201ec397144e) (w 0x35c413c4059802a 0x2b74734869a80cf 0x1b7c4d7406b8d12 0x3d46b4406f802a))) (q (q (w 0x1c60fa8a2b02ba 0x1ee5988a230d31 0x9cc138823f0009 0x2262f380730606) (w 0x2463448c510f29 0x29c024c0ed0091 0x26e03e8db68133 0x43204fcd971339)) (q (w 0x29e1c583fb1466 0x2a6209804902ad 0x1b5410681a31ad2 0x2d64af8a37137e) (w 0x26bc4fa8b3f16dd 0x2de45689f3002a 0x1243758b6d0505 0x12a435a40bd81da)))) (q (q (q (w 0x28f40e1886d017f 0x5425580b70a76 0x27cc1cb8059016a 0x25144af806f137e) (w 0x2f415c81028187 0x2f610685e3081e 0x1e2c5c1866709d1 0x1f543e98a0b066e)) (q (w 0x27346cb86050c92 0x121c27180bd05d2 0x163c2c584bb1afe 0x83451b8015135e) (w 0x257c4f9839713da 0x2f602c806f137e 0x14cc2ae80bf0699 0x2dc06180bd10da))) (q (q (w 0x834470899d0956 0x257c4f9839713da 0x2d44568113137e 0x26bc4a2805900de) (w 0x163a05bc887002a 0x2d40798bf50956 0x83451b85350daa 0x40a05ec9bf12be)) (q (w 0x2f405b40bf862a 0x2de02c806f002a 0xdd41d180b51be1 0x1b14191840f0bc6) (w 0x1bc4df8059016e 0x2dc362821d12be 0x257c03789bf00b2 0x1bc02c8015017a))))) (q (q (q (q (w 0x1eac2668b74816b 0x25040ed818b106a 0x278454a89f3095a 0x100445681f713da) (w 0xec400a89af110e 0x1b1c02c806f137e 0x2d405bc9f507da 0x39c05340bd928a)) (q (w 0xc141d28aeb10ce 0x20d42498cd103b6 0x35b445e851d13e6 0x2a54553858b153a) (w 0x27b419889e11306 0x22b42b081f70712 0x26fc00a89af0802 0x2f42053c05900de))) (q (q (w 0x201c32486d906fe 0x1d1437387d509b6 0x12449182c9007e 0x2ebc19c40c381b6) (w 0x138c657842f0372 0x133428d815f0186 0x7dc1f685890976 0x1f24117822d0ac2)) (q (w 0x9d2061c3310c0a 0x191407083a70cfe 0x1f64174892307e6 0x31c3b587530dce) (w 0x124c05688071006 0x1474436858302fe 0x8b411780830186 0x18145c687c9106a)))) (q (q (q (w 0x27844c189cd1b2e 0x7dc1c489ed0662 0x267402c8401115a 0x221c05389f3135e) (w 0x251400a88e1016a 0x29e03789bf017a 0x2a542c7896f18e1 0xfb4061c6c7017b)) (q (w 0x11ac29a8203016a 0x16403789bf014e 0x205467589f2818f 0x22b4270854b0ea6) (w 0x25144d789f5018e 0x2d02063c015016a 0xe2c41a89cd1b2e 0x15842c489f31ada))) (q (q (w 0x267410189ed1c7e 0x3cc03789bf0a6a 0x121c6bf40c980b2 0x1a2a067c58b0b1e) (w 0x27cc1c589cd1b2e 0x22b4270874b14ee 0x25144d780c70192 0x29c00a80b513da)) (q (w 0x26465740a7933a 0x7dc19280831a1a 0x8e454a8d828133 0x31e0fb86bf0f22) (w 0x6f4056886d0b11 0xc940418d0d0132 0x12b40ed883509aa 0x7dc4f980c713ea)))))))) (q (q (q (w 0x2d41f6894513c2 0x16403789bf014e 0x26420088ac8133 0x251405a8015135e) (w 0x6cc6c185888133 0x80c46a80371ae2 0x326079846b0a6a 0x35a411287fd0dd5)) (q (w 0x3cc03789bf0192 0x1afc06740c980b2 0x1d4c40a8b4913ea 0x27cc06488ad09c2) (w 0x221c101853508d6 0x16400a89af0132 0x2d44a2806f137e 0x1d41b84099814e))) (q (q (w 0x29e1b381f71aca 0x51c1d2825506b1 0x1dac2cd8b330092 0x273436b87dd0faa) (w 0x82c41a89f3013e 0x26744f6836706e2 0x22b444381cd0712 0x164131895f014e)) (w 0x27e03789bf0132 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,51509734987502575441508606129801043986),(3,1148535560240545856),(5,17114521721),(6,1148519072331563158),(7,14631420108),(8,17047003262),(9,113945095885357028787609607),(10,14429388853),(11,7121271961105254645893),(12,7748766923128263027132948168384520),(13,5829743150972931858485),(15,6247705145132758196074212579500036),(16,37783433282875301598502932),(17,69521167597088768087285800),(18,1835104),(20,995348298569588789),(21,77379554359465331913891880),(22,869299743725125656),(23,11363757328498583478292),(24,64986515060305552884154408),(26,567627546216084814591647205634979205128233),(28,968374531910271006),(29,52),(30,314474553079768600347224023065),(33,1711436585125773363),(34,14647012062339440762884),(35,11437526295343385714695),(36,10268876934),(37,262464748901864310168371920935),(38,130868802688602808906743815),(39,7674638256168252833927),(40,14429528199),(41,5192893615154119108661173332213913),(43,8560329699926480240783),(44,10201530421),(45,6789122481387425939496),(46,109414159147143),(47,14832746653),(48,59847953106111429574983815),(51,68010194857576206630527096),(53,63140905975320217622819762066220875804),(55,8053858357),(56,7121271962204766273656),(58,84122639867944),(60,7932969247588931018792),(61,309521886228167803678889451561),(63,126035128889807458126962729),(64,84121834528808),(65,84122371432488),(66,8301904128510815764552),(67,648593671881523241),(68,3457018418872176569382332621561082866594627601),(69,1085491219684401305),(70,3456776133339973017135667245935961229827940358),(71,126035128835749417312296977),(72,314474553264290106820843257897),(74,1387177408666705940),(76,100063611625512),(77,689131017068421240),(78,540494081248534557),(79,8855139791697298759720),(83,1013410532143865896),(84,3914960663801907575627429445959710),(85,66498041238175718977986705),(87,8301967165713808564359),(88,68010157747890537482051728),(91,76775644685311850108608565),(93,968380033025499176),(94,77379554481069667134988408),(95,1148524020670799912),(96,7674764377299790995598),(97,5152326318556576078244567133184120),(98,72846082535910472508899473),(99,9408924968807797301368),(102,421970241705587918949327415112471710703635),(103,77380661308244734711693432),(104,130869245478019521155612691),(105,7932928701997742456872),(106,1491011),(111,567611759686290796807270489894932118282244),(116,3456759802112935742742340370331298469932892181),(120,707149264204210309),(123,9445818456958974828701),(124,529896674274061642701094961207),(126,14610384314609596538926),(127,51513548157273642575244132079219400710),(130,14647012062339038109700),(133,129660504112334830194294803),(136,869295344135118995),(138,4828255632155160073100154185134072239816556584),(140,55616491376532992619085864),(143,87421443301508),(149,100615985537171),(150,122060220391556),(152,1040435979809448071),(153,828762946817548328),(155,7932955736791659372584),(156,68010010322570479605555240),(157,7896026205551691227270),(159,1040432129505411112),(160,37783396506487342231887913),(164,968376734893375635),(165,1085491219013312672),(166,475423987040252248200642887733),(167,548888),(169,963836847757901897),(179,122060488827037),(181,67102135271649454511538321),(182,105561237364800),(183,114853782737148431183552542),(184,986374640124461203),(187,4612226512508636438557),(188,8892344071654615523481),(189,11806488200064943775769),(192,2535563662182935433296210846433284),(198,36573843384974869593858077),(199,131951932645510),(204,314465182133594508309005803540),(205,12483674284),(206,4462518872524992528125962727432245),(213,51512128628778683157169583755140792373),(215,9371954918371362455710),(216,77380144655277889710121120),(218,126458737123534),(223,7932789082711437377590),(229,4237311749177297981555786200275051154778791982),(238,2535600813381763723583692686663721),(241,7047480478460130828312),(244,7896075758891352981590),(246,34894767858756870447681648983888226573354873077804),(252,762629401696575079185786511380),(253,1013430876330254481),(254,9445818456958974828703),(265,309071608233917839066560810585508399901809738808180740),(266,224307217989731),(267,216060880781411),(268,106115691372716),(269,990879889489035325),(270,633902378027459192917488508968),(271,1720444883825246273),(274,1013396238090027144),(280,968374535332282392),(281,95118829854760),(282,66498004403236016451911820),(283,123709756727446),(284,1153054010859167904),(285,12684927108),(289,93696104699460626541699079),(291,11363685274753373151252),(294,14093884491595489222703),(295,10847144907794660253702),(296,10847144912193109417990),(299,127005875298344),(300,114859316629765052390809620),(301,1040432130981879958),(303,11806479219254303629329),(305,1013416031312617512),(307,105565532897321),(309,14765162637),(310,7708048548278898633409100779954214),(315,126457663250599),(317,540494082053939241),(318,1080929885629095977),(319,7932924198398114988072),(321,6789194543930004275240),(322,8560118009300832780328),(323,1032487936557347487537950957592),(324,8560118003803140194344),(326,6287925832425859360697507331366962),(328,990895282853224596),(329,1806001728584532012),(330,105015642783903),(333,115459168029208073919512627),(335,1711437685778645052),(336,11602063207603230047492104238926142863872901759005),(337,828750302903738518),(338,8892344059559316529305),(341,2576175541247758991868556340953154),(342,558499136123879454),(344,69521425950588288814538902),(345,7932969247039242313863),(349,38388006990267039651184700),(350,1143996227424321560),(354,252559717098202302111119622148),(356,15385147566805177770004),(358,8620910540316525224013882622099503),(359,69823399006939383589814312),(361,945896811412502722554310058062),(362,1153045214564720797),(365,1153061707239055532),(366,968380035038912647),(367,1144045712428351662),(369,132503634845841),(370,9408924972107942797352),(371,9445746396612466475140),(374,314468810017930061362114166815),(375,8301904128513232019484),(380,96718751479049957876768785),(382,77379554359468630515884072),(388,71946919705890198373380075912723603503),(391,716156463525953660),(394,106114751766568),(396,132503030833192),(398,262462633466165444101101944862),(400,864776898751209525),(401,132504104607784),(402,132503030603816),(404,557119264551798123170619637809),(405,1013413280990077081),(406,4686036011203080994878),(407,628941248031047284151924457609),(413,7220847338065807797775501864902677),(416,2398355985198288732180),(421,139652339015799),(422,77077322972126664818163832),(425,11437526291494960676886),(426,7646782895130054670844387771473973),(433,106115288719400),(435,101717107744808),(436,106115288473640),(437,63473212974265539158703144723340951583),(440,828762947488784520),(441,130870721258093759498174490),(443,38387859353240412939870237),(446,77077544224957611122016296),(450,1148550411634270248),(451,28135300469020532069232304747031250388287192449030),(454,1365185175439622160390),(455,114859759342613973703311405),(457,20106723629176317131498320186482860038),(461,14352044306644888551455),(468,1044962121572868231),(474,115457101809206639930646575),(480,15237582629110666403887),(483,69521425910060841983803551),(484,314474552784620701765276704800),(490,38388007003777839204311069),(491,71946919705883851475888571116633186308),(495,77077876473539612107858073),(496,105784551419035302683590686),(497,8052884172046511355364877527097348),(500,1143983578947231797),(501,9371806280889344049310),(503,11806488200064071442464),(507,314474552120375782775898505247),(510,762635747376518423623556849717),(512,3210026233041367851037),(514,127008022913159),(515,1032500025815503079443288989737),(518,9408920465210451878041),(519,77379554359467530467352616),(525,13208440776058102145091),(528,1144037465621373086),(529,1008859097451700277),(530,126035128835747217416822825),(531,765085332285368784425711026229),(532,7646782895130054670844387771531317),(534,77380144655278989154451496),(536,107599010100150317097787465),(538,38388006850631809420754975),(540,13691822212),(545,34897343597550057887119129673395410492580658888748),(547,1143996777784877175),(548,105561237233728),(549,126458200178887),(550,93696436957034982704324649),(551,126457663250566),(552,126458200121478),(554,11363649242107861958661),(558,2341748230270809861282368854170147404992486148782904688684),(562,9798992004),(564,123315119551120690450546719),(565,123708212748441),(566,83571004743704),(567,8486470635797477507220),(568,9408852893623183941672),(569,37783433336941040000999469),(572,113945870734198511432958029),(573,11363649245956354228265),(574,708140088780875086135868735505),(575,37783396506509882690019369),(578,77380661375804778315612350),(588,422001315452576172962174286935346016075796),(589,7932816108158431928453),(593,128452427041132916653998094),(597,9482639881463565566110),(598,314474552821352054828417941533),(599,81920327385112),(600,33853944789828779494457388),(608,1144014365272825887),(610,126458870571110),(614,123709689569425),(623,1801489334743490578),(624,11437373174605322559519),(627,126038633730647414276530217),(628,846786653651258483701507989526),(638,64986847011609844342243352),(647,77380144848951367465296048),(648,1801492083522560018),(649,314473646569839811512922243104),(650,8302003207155009110046),(651,995397782834741403),(672,14093884496543895789647),(679,529896674274160725743000076374),(682,38388006882151508784439321),(692,126035128921315610336862249),(694,97020909250564510143914025),(704,11437373174605322534943),(713,26296534901074886576562205),(717,126035977494082992298827836),(720,11806208975237504294929),(726,77380661380305079273791641),(727,108202919607636518030991401),(735,5152182697260149988047995743748124),(737,732933348158817309264225673224),(738,100063679094838),(740,945882908765635709908103430191),(745,130870721258093759498199066),(751,37783396506509884636176425),(753,77379554359468629978980392),(754,85770027999260),(758,132506789404712),(759,1148550411634614431),(760,15033376793),(761,7708048548278898633409100779954184),(765,544994385696464934),(767,1072091739731173935371474346025),(776,7708216907519667890909367100678188),(779,15906472125),(782,77380144857960215316136109),(787,115458245516350257065689143),(793,9445881510652964102334),(794,11363757328498919055401),(800,11806479192864413949969),(805,93696436957029485011869727),(806,636367678234040732257176682636),(807,72846340790326953545629736),(810,767599599632803315298366562345),(812,9445818456959176261792),(816,886458763716739102561779728391),(820,9445818456959444590745),(831,3456759802611396243640586916833859183545827332),(833,37782141889190203077427231),(841,38387859393794250868252689),(849,126035128849273409461723177),(851,90552633044032679757586308832677235061417642263887876),(852,1153054010859249824),(861,9445746398264686805151),(870,5192925804921088642669636710768680),(872,1769950938648330244),(874,8301904129062719234088),(875,111225787599526599590420497),(876,1823994134176776196),(877,1842008532686258180),(880,1396163717401862163),(881,869295893689606294),(883,3547445),(884,131949784834120),(885,84122438541352),(888,3547409),(890,1032478867289171909012273487901),(891,126941712344346214680379418),(898,3547417),(899,1040449723704746024),(900,3456780220052196516919280683034774613589639172),(904,3547423),(907,3252517),(909,3186983),(915,3449129),(916,3481897),(917,3547433),(918,25502941291),(920,1783483730447679532),(922,1819512527466643500),(923,1842030525603495980),(924,2535600817613446976242041622028341),(925,37783396506503285150490665),(927,72845455256526777952116878),(932,1441187618040832017),(937,3547447),(938,1787978535861379090),(939,1148550411701723343),(940,4464580473187998277652),(942,64684615408069254316466217),(949,3547457),(950,9408852909568518791321),(951,3285353),(955,15385134061506068627506),(956,15938536383717355175986),(959,7181353014),(960,123157517115446),(964,3894673302438098687098097645092880),(965,3383639),(972,11363757329598632009769),(978,8322490455),(979,886403455877005073692398051398),(982,3416421),(983,3449189),(986,3383655),(987,1711436584052023349),(988,3449191),(994,37783433282878050243330084),(997,172884214037719771400932070998304895778876),(998,11437553318590417354774),(999,85770027933724),(1004,3481969),(1007,1072093857306726644684136292393),(1008,14362312825),(1009,85770027851804),(1011,36574359943354027390402592),(1014,206724293140598),(1015,6491004975546562053424275075375136),(1019,38387859353240413409640479),(1029,38387859353240412604325905),(1038,85766269542453),(1039,1365185175439756402694),(1043,8121032745),(1048,869283245211238428),(1055,36573843258876828940754973),(1057,4605276767710550536411412497807127082120495134),(1069,1013428127618293917),(1076,51177427936563469212387985891740778502),(1077,767577836311457876235734392854),(1078,123709890871416),(1082,126034354072493372836585513),(1089,33853944789819433645621292),(1094,9371914347487110922366),(1096,711654509541597217),(1097,72541157550092636624748568),(1100,299617156655956188533417549841),(1101,8486470652292232568982),(1107,38388006945207401125765145),(1114,4612194980714175078429),(1117,83572547723273),(1119,968380035106267295),(1120,4686036011203349512252),(1122,1720444884026351671),(1123,824242854582845560),(1124,38388006873149807557607455),(1126,8301904129062719357064),(1128,139650191532151),(1130,123708816695429),(1131,16107118697),(1136,14362787959),(1139,15348254081406537539601),(1140,15033376855),(1141,123709488029855),(1143,1013428126947205273),(1147,14362288225),(1152,11437553313092724973609),(1153,208920095203435),(1156,11437526295343385714710),(1157,119860593139845),(1158,277331515718263861816842534956),(1161,8301967182756440096913),(1164,33854018585804027250196524),(1165,628946386297930151885222052014),(1166,1072164286016540534145626316841),(1167,4686036011203349512284),(1168,126452159684713),(1169,11363757335096324431892),(1170,37783396443433098486734877),(1171,1148550411634614491),(1177,309521582115032403515944443929),(1189,5756068766864311230488),(1190,38388006990255492161773599),(1203,38388007003766291043885087),(1205,11437553330685045284895),(1211,36574359943354027524718624),(1212,14093884494344268242975),(1214,13577312602188096593959),(1215,13208949690512576405571),(1216,1013431426018902040),(1218,80273342496888),(1220,140202833617055),(1221,34714098371530974360876913147404806476809793323014),(1222,299617156988173228844136005649),(1228,89464532510094128935411720),(1245,421971238626495623837783361260723659489286),(1252,14093884494344268259387),(1265,725163659088871452),(1267,215421213909605466986906886161),(1269,71946615370702779726509971208621162502),(1277,14093884498194169839678),(1278,14093884498192558907423),(1279,105561237299264),(1280,9408852908468268966041),(1283,3383607),(1284,14093884498192760234015),(1285,3416445),(1288,11437553318590417379350),(1289,5645320753929161023537),(1291,11437373172956055117855),(1293,3383679),(1294,13909417057452846129197),(1295,38388006873161902319960095),(1300,8301863582922177691784),(1302,108203214782563847118823494),(1303,6288002587429152938681807942377525),(1306,15348154995619142377510),(1308,869283249036984350),(1312,257522055762161382530610438152),(1314,1711436584253612092),(1317,833201119059836952),(1323,20771337599837721755763337266649415684),(1325,1416267480067752096550160367624577235917570077),(1327,1387138925356941332),(1329,262470492037476332793191841836),(1330,9445818456959310045329),(1331,101167351906367),(1334,17046626391),(1339,3416373),(1343,1080947481573662744),(1345,38388006850631808615440401),(1347,7895931627206777421888),(1348,725165861937872960),(1349,725166961448943632),(1350,3449209),(1351,1080963974248079414),(1353,139646433435753),(1355,4686036011203685048382),(1357,38388006850631808145678353),(1361,12685009052),(1362,1040445326731427912),(1363,1153045214564819104),(1364,4686036011203080978492),(1366,14020097521897922011165),(1367,126458199482487),(1374,11437445230550093045801),(1380,1080985970789261444),(1381,1711436585125765173),(1382,38387896201690914952200230),(1383,38385793119740276307787798),(1386,1387141674270367780),(1388,11437512784544503603238),(1389,11437553318590417379366),(1390,1711437685778513980),(1394,1080963974516547638),(1395,122060220211335),(1396,38388007003775639509983263),(1398,633898146676441616215547707565),(1404,15638249513),(1406,123709487833235),(1407,1040423327975784488),(1408,11806479192865621934111),(1409,123708816654469),(1413,89464237222577361335427080),(1415,8855148793948214386743),(1418,89464237222577360865640456),(1419,14429184023),(1420,1071984270166900942),(1422,62870636653085369849487502),(1427,711638568434917431),(1428,828746454008922145),(1429,93696104744499372399837215),(1431,14020088513050473963612),(1432,14020088513050473570349),(1434,11806353092076122742801),(1436,990895282853224581),(1437,26296424243129542303277076),(1441,8302025743298712887456),(1443,37783396461468940560269372),(1444,14093884498192089227295),(1445,86869539627038),(1447,14093884496544566927454),(1448,314470321470415540720478142508),(1452,127008694264015),(1454,118210789040275),(1457,389300641935232441916208542080267184160785),(1459,109413756493959),(1460,4259615214973086965939501976721855834537443372),(1465,716156463525953590),(1467,9445881516150522241184),(1472,126035017979635242799374362),(1476,120956547833989),(1484,1040432681274491015),(1486,38388006873161902521286687),(1492,963870386419851397),(1494,124826276857168573564903465),(1496,101167352037439),(1497,8121098345),(1499,120959970476164),(1500,14093884498194169970750),(1501,131949516365865),(1504,100063679160374),(1505,131949717823593),(1511,8322490473),(1514,131956831363177),(1524,127008022667399),(1527,37783433354930146722947097),(1529,11363649245956488470569),(1530,120960306020484),(1533,1013431975908974737),(1538,25502244924),(1539,14020097521898996146236),(1542,12885426201),(1546,262474118076930293647676858374),(1549,1711436584052072507),(1551,108203214755541699464142895),(1552,11363757329598631878676),(1555,8322490465),(1556,11806488233050628382752),(1559,968378385771577503),(1561,118203875909655),(1566,30575489467444639920810319109345845284),(1568,981902380337037398),(1570,51177306242105847302383458256748167174),(1571,732917933985560745725237952520),(1572,15237582609869884022815),(1574,869283245211238424),(1580,114859316620756203868667949),(1581,115457101795697490986917919),(1586,72845455265533977341075596),(1594,14020088513050138124341),(1605,123709487833241),(1606,122060220588185),(1610,1035946124077375622),(1611,126458266828934),(1612,4259615217133325877717608864581077478777798686),(1614,828750302635262087),(1616,14093884498192559169598),(1623,58035154677005093749031057),(1624,14020088513049064284205),(1625,170982179258472),(1628,15385147558008279416877),(1630,12886450351),(1632,1153061708514517214),(1633,7708078258839841491549495354630173),(1635,11363649242107862130708),(1636,38388006945207401125904416),(1643,228706539716712),(1645,139653412757623),(1646,14430101654),(1650,38385793119740276307656724),(1655,11437553313092724842521),(1656,14899929223),(1659,1148550411231420573),(1660,1387141674270367764),(1661,11363487112521276694548),(1665,64683471890091664535527488),(1669,11806208975238309601309),(1670,72846082459332233862955144),(1672,262472305979671133941301526556),(1673,933445177517486532621052477519),(1685,11806488200064943783967),(1691,725163654659670032),(1694,9445818456959444263057),(1695,1013398437112578076),(1700,11363649248705133297709),(1711,1157557610485874752),(1713,93696104915636158239940630),(1716,716156463525953656),(1717,1013431426018943096),(1720,1013432525396369528),(1723,648557933122297881),(1726,1153045214363574432),(1727,1148541615004549240),(1730,9445818456959310471328),(1738,65977744695337),(1740,1144040757646008425),(1754,38385793119740276307787796),(1756,14093884498194371297374),(1759,15436030057),(1769,13577312602188096577573),(1771,14027366532),(1779,122406174444905658178387972),(1782,11363649242107862032389),(1790,11363757329598631878681),(1791,1720514703551979614),(1794,1080969471806218304),(1796,100063679012918),(1798,126451958202455),(1800,990895282853224601),(1803,8120991831),(1804,123153423343712),(1805,11806488200064943915055),(1815,209465086230632),(1820,9445768917363543564448),(1821,120410952949910),(1826,1010196854899879905402200621122),(1827,968374535534575763),(1840,4686036011203483729982),(1841,1035951624051941510),(1844,269902968640626434001976442908),(1847,14094316844858378477599),(1853,139646433435745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f427184670871 0x27d400682970a2e 0xca406c89f307ee 0x1bac04080ed0236) (w 0x221c1c481cd013e 0xd9c1a38015135e 0x22b4131895f13da 0x1bc4df8099014e)) (q (w 0x46c375409f80b2 0x80c02d8371016b 0xd9c03789bf013e 0xf7a04fc0590132) (w 0x3261b3812106fa 0x1bc4df826300b1 0x4cc02440d78132 0x16404c836702b2))) (q (q (w 0xbec3888b6281bb 0x2e741fb88150a4e 0x3961db8b490a96 0x8cc14183570d71) (w 0x1afc6bf82db0632 0x231c46a80e513ea 0xe244f980dd01f6 0x82c1018835110e)) (q (w 0x27844c18371038e 0x27c1b38015135e 0x29c45680d712be 0x16403789bf0132) (w 0x11f45c08a6281bb 0x149c17882fb0e22 0xfdc40a880d0a42 0xedc5a48b9d0d12)))) (q (q (q (w 0x161a072c38b03a6 0x5f428b855317ea 0x27d435f800d052e 0x57c101888701ca) (w 0x20d406c815713e6 0x20404180ed0236 0x29c45680dd0dd6 0x544d789e11306)) (q (w 0x2641b3806f137e 0x35c4af809f00b2 0x2064f6809d001b 0x3cc05e840b0521) (w 0x221c106853508d6 0x253445680590102 0x238403789bf13e6 0x26600a89af128a))) (q (q (w 0x192434e8a5b0dc1 0x201c11382130c8e 0x30f403d8a070fb2 0x131c39e87430dce) (w 0xe5c41a8cf90606 0x3b4443809b116a 0x1c40ab86e301b6 0x544d789e11306)) (q (w 0x164106800d0bce 0x1bc4df89f30d12 0x27cc4a688ad0132 0x54470899d135e) (w 0xa8a03dc9ed128a 0x99c05b80998406 0x1644fa807b12be 0x2514006806f137e))))) (q (q (q (q (w 0x2762688a0080f7 0x20d4319848510da 0x42c6b1808913b2 0x1d0c3a28a070e52) (w 0x7e41d283b90e7a 0xcc447089e11676 0x22b408986c313da 0x26bc4a280591312)) (q (w 0x99c4f98397002a 0x27e03789bf001a 0x2de1818a411399 0x18c4ce800d0bce) (w 0x276299809c81af 0xd34266852d17e9 0x376106807d013a 0x55406e80d71069))) (q (q (w 0x27b41cb809f01b6 0x99c4f9820d133a 0x1bc4df807b001a 0x11aa04fc94500b2) (w 0x221c067c535019e 0x834361809f01af 0x26fc03d800d04ce 0x22204fc05900de)) (q (w 0x20d450387290216 0xee439e87430e8a 0xe5c59d8cf90136 0x22b444380db01da) (w 0x1b8c0ad815713e6 0x26bc4f0820d1312 0x27b4198800d002a 0x22602c806f137e)))) (q (q (q (w 0x26c53b88e71069 0x55c06d80ed1246 0x22b40fb8a2913e6 0x26fc4f689af0802) (w 0x2244af805900de 0x26744a2807b013e 0x264443407b802a 0x26fc02c809f00f6)) (q (w 0x5dc006407b80de 0xdc32680708113 0x14d423582d51712 0x3d46b88089110e) (w 0x27cc02c820d11aa 0x22b46b4806f137e 0x5447089af129a 0x1c64f98059128a))) (q (q (w 0x179c41a8073016d 0x27b44f98397001a 0x1db42664089933a 0x83404e834d1afe) (w 0x26404480d68133 0x26fc3618059041a 0x251403889f500de 0xcaa038c07b13da)) (q (w 0x9f44af407b86f6 0x2732038c00d00e2 0x285c3a58a7717e6 0xe5c6b888ad0786) (w 0x1b140a589f30cd2 0x3400a89af041a 0x221c02c806f137e 0x22b44f388348113)))))) (q (q (q (q (q (w 0x544d781f70416 0x3403789bf00b2 0x1245098db48133 0x2640ad815701b6) (w 0x2244af82670712 0x1644a2800d110e 0x99c36282e6813b 0x14d40798b8902ae)) (q (w 0x3404e8203044a 0x27602c806f137e 0x27cc53b8a0b1985 0x2244af87cd0e96) (w 0x22619889e1110e 0x52c05e8ba90871 0x11ac29a82030d8a 0x1f342b4874a813f))) (q (q (w 0x27cc04f895f0716 0x3404e80fb0112 0x25141988015133a 0x16403789bf00e2) (w 0x52c6bf86688113 0x20d204ec6bf041a 0x8e417f8d7f1a7a 0x544d780990b26)) (q (w 0x31c45686bf001a 0x1bc4df809d12be 0x80c067409980b2 0x27d435f8099110e) (w 0x1bc4df80590112 0x32038c071128a 0x2444f9408984f6 0x27d400683b70a96)))) (q (q (q (w 0x24600a89af14da 0x233464e8b891309 0x14d410183650222 0x80c061409981e6) (w 0x1c404c846b0a6a 0x22b402c806f137e 0x221c04c895f0122 0x1bc4df80590102)) (q (w 0x27b2040c9ed00e2 0x204206895f0112 0x1c403789bf00b2 0x2c7402780b28103) (w 0x8d465e82b5012e 0x2a6c4f9404f8342 0x82c4af88ad106a 0x544d7820d03ee))) (q (q (w 0x1bc4df800d00b2 0x29431184a28113 0x163c34d84bb121a 0x14842938a0b09ce) (w 0xa9c40688110a3a 0xe9410c8ca1143e 0x35c455188ad00a6 0x19a40a581b10a76)) (q (w 0x1c44c183650d8a 0xe5c2ea843f0c76 0x26bc00689f30d12 0x27640448081002a) (w 0x1bc4df899d110e 0x1172029c9f500b2 0x2b744cc85210a4e 0x282c3518727076a))))) (q (q (q (q (w 0x1d843b187651436 0xbfc0ed86411992 0xe5c344805312be 0x18ec4f0898313e6) (w 0x544d78a6d0102 0x221c4fa89d90baa 0x20d44ce800d00e6 0xd9419380c480a7)) (q (w 0x27342738a348123 0x12404d8061047a 0x175400a89af01da 0x18602c899d001a) (w 0x246c06c817505c5 0x123c57c809b18ca 0x112c03084e302aa 0x3400a81fb00ce))) (q (q (w 0x27cc1cb805309aa 0x27d44ec80890102 0x221c02c806f137e 0x19e0e6843480c3) (w 0x286c25c86191771 0x2b43fd8451074a 0x2b74057855f1226 0x484030851d10da)) (q (w 0x27cc1cb8067115a 0x27d400a89af14da 0x2444af84d5110e 0x26fc038808100a6) (w 0x21a029c05900de 0xdc45c488c71732 0x1c4006820d06ca 0x18603789bf00b2)))) (q (q (q (w 0x1e2c23d866d09d1 0x1c8c07d8a7710ea 0xba42e18c3d0e4a 0x185c11485e10cae) (w 0x14ec2be84b3139a 0x26bc334814b10da 0x6c44ce800d002a 0x1c41b280810d8a)) (q (w 0x1bc4df8059041a 0x27cc1cb8a6d00c2 0x20d40398015135e 0x1902030c99d001a) (w 0x20d4030895f0ada 0x26744f98397001a 0x5540318c4680c3 0x1aac1d281310092))) (q (q (w 0x17842128725101a 0x162429d89cd0452 0x22b4090868914da 0x257c26a839700ce) (w 0x27d403880810122 0x26bc4ce800d13e6 0x14c030820b002a 0x16403789bf110e)) (q (w 0x17242e989188113 0x286c5dc82a702be 0xe9414a81c10ed6 0x244c05688070ff6) (w 0x21b456e84930abe 0x22b409080890a3a 0x82c048895f00ce 0x27cc1cb868900c2))))))) (q (q (q (q (q (q (w 0x27d453680530b4a 0x26fc02c8015135e 0x20431d807100de 0x27402c4053910e) (w 0x18603789bf0102 0x273458584e70e49 0x1cc443838900cf 0x257c00682ff133a)) (q (w 0x1754030c05300c2 0x1ad2044c00d133a 0x1afc436855d0c5e 0x276404480530102) (w 0x34f2044c06f137e 0x82c35f82391afe 0x1640448091906a 0x204029806f137e))) (q (q (w 0x346ca80608113 0x15746604061933a 0x26fc04080890d7e 0x182044c05300de) (w 0x1bc4df808910da 0x26fc02c80530122 0x19a029c08100de 0x1cc29a89f30716)) (q (w 0x257c00682ff133a 0x26fc0408053054a 0x18602c807100de 0x80c23184b50181) (w 0x892033c46b17f6 0x1ce090812b0136 0x13c23380930871 0x3cc03380730ae6)))) (q (q (q (w 0x1c41528bfb08d6 0x5402c80530406 0x20403789bf09aa 0x2b439f816a80cf) (w 0x2e7445681211ae2 0x1ce28e85371ad6 0x344ce8d9500c1 0x1cc033800d906a)) (q (w 0x26bc4fa800d09aa 0x5410189f30716 0x20402982a512be 0x164038806f137e) (w 0x5635f858a801b 0x1afc00a8d851afd 0x14c101800d0102 0x14d402c806f137e))) (q (q (w 0x3603789bf00a6 0x56105808306e1 0x3cc0f5811900b5 0xcfc1c68ad480a7) (w 0x140401240598662 0x1cc460a83e280c3 0x19e1a380d5001a 0xd6a037c0610019)) (q (w 0x6941b9407187fe 0xe0c1998979077a 0x19c43f48a1b0fea 0x16aa039c689001a) (w 0xcfa025c5a90096 0x1c414840438086 0x81c29a8405031e 0x141c006402b8056))))) (q (q (q (q (w 0x14d459c812c80e3 0x39bc67840818ab6 0xa44040818f107a 0x33e441d837b040e) (w 0x3400588631842 0x1fd43738b591302 0x22643087e91436 0x10bc42a833b1125)) (q (w 0x218404480db09c6 0x1eb45ac898110ba 0x19c453f86870fd6 0x226006800b10c6) (w 0x2124048c35510c1 0x1a1c42b814f0112 0x2c431867114fe 0xb41ad4089801a))) (q (q (w 0x24e42388491496 0x24c1db842910c1 0x211c12b88eb107a 0x29fc0a786870112) (w 0x3400588630ce2 0x13ec428806f10ae 0x2152037c071001a 0x53c43082ab0c0a)) (q (w 0x2c431861b10b2 0x13ec0378851001a 0x1c442e800d14fe 0x2184143885c80df) (w 0x218c33886870fd6 0x1bc27d88510016 0x1be006807114fe 0x2522044c0071365)))) (q (q (q (w 0xc2049c9370016 0xd8c32782850752 0xc612b85ed0646 0x25e4ee800b134d) (w 0x2664fb800b1361 0x1d54288845f05a5 0x1b1441886a88137 0x7f204ec575181a)) (q (w 0x39a43db409f8d8a 0x2c45840a59596 0x2c4a840ad913e 0x1b1407b40af92c6) (w 0x268c00589c28167 0x29142a680a4816f 0x27a205ec38312f2 0x10a060c9a90016))) (q (q (w 0x20ea021c395048e 0x18443080b31842 0x19c434387f50dce 0xc4423800b10c6) (w 0x1c442b88511092 0x34236800d00de 0x53c04840c380e2 0x2c43186710d0e)) (q (w 0xd82048c00d00e2 0x10a40f183b70462 0x340058863029e 0x244423825710c2) (w 0x218c33888570d0e 0x11b400680710016 0x30c0388851001a 0x153402386a68123)))))) (q (q (q (q (q (w 0xf0c34e8481148a 0xe5c07383d515d2 0x1a2441d8c4d0782 0x218436280b30d52) (w 0x1d4c505850100c2 0x1a1c3fa87eb0fd2 0x218c3388859029e 0xc442380910016)) (q (w 0x1c442b88511092 0x34236800d00de 0x2874430409180e2 0x2c43186710d0e) (w 0x1bc0188071108e 0x2124048846d001a 0x1c4006885110ae 0x20f412b8c2e8123))) (q (q (w 0xd541d283b7108e 0x215c0a788610852 0x2c43186710d0e 0x34048807110a2) (w 0x246038800d08da 0x242061c4fb0019 0x2182048c00d09f6 0x11c40f40c780e2)) (q (w 0x2ba436d8468819f 0x20f434e84810026 0x308407383d501c2 0x1b1441d81fd072e) (w 0x1b9c50580610166 0x1bc34387f50fd6 0x19cc2e88859029e 0x31c34488490122)))) (q (q (q (w 0x34428800b10c6 0x2d446dc40d580e2 0x1a74305852108d2 0xe5c344800d053e) (w 0x1374218844281af 0x200406887b50f5e 0x174406b88070ff6 0x12a06ec591001a)) (q (w 0x23c3dc84dd16a2 0x2054406880f01a2 0x3433985d101ba 0xd6a047c7370b22) (w 0x1104403804d047a 0x1e9a026c0650142 0x14844078a630f72 0xa7c34e80d70c16))) (q (q (w 0x23c36c8441009a 0x19cc2e887350e6e 0x1361cb8689001a 0x307c0c384570171) (w 0x1ee40d6869d145a 0x203c38886f11416 0x28c5dc8815101a 0x19cc2e88625078a)) (q (w 0x1961cb8689001a 0x3c30b85570a1d 0x1341b7819a811f 0x23c23182df0c3a) (w 0x2a8c00e885500ca 0x105c40b8465038e 0x3ec097883b085a 0x398c36280c5107a))))) (q (q (q (q (w 0x184011889b0166 0x211c525802d026e 0x212419180c701aa 0x169442c814f00de) (w 0x214400588630122 0x2b52011c071001a 0x28446618923019e 0xb61c5800d0762)) (q (w 0x2da453185771851 0x13634485410a3e 0xedc1bb80bd06d5 0x21640a788eb107a) (w 0x2aa424087e91436 0x218c3448c750716 0x1a1c3f58a0b0016 0x196429800d0ce6))) (q (q (w 0x12040168847009a 0x1a241c58aa918ea 0x282c50d80c7076a 0x1fa43b587530dce) (w 0x8c34387f50fd6 0x21640a7806f0c76 0x218c04886730ba2 0x1c400688510016)) (q (w 0x21542c884728047 0x2442e880c70d12 0x34428800b10c6 0x3427d802300e2) (w 0x136280800c8047 0x1bc059894b0849 0x218c33886870fd6 0x8c2f480710016)))) (q (q (q (w 0x1c442a808f801a 0x17241d584b08123 0x1f2c63a873b1552 0x214c04888490716) (w 0x18ec0638689009a 0x1dac42c814f00de 0x286c3f58a0b0fea 0x218c33886870fd2)) (q (w 0x8c2f480710016 0x58c37b4091801a 0x644418333077a 0xf5445d869d0902) (w 0x20ec626820f072e 0x1b14059808f0d52 0x1cac546806f0c76 0x1ed43f58a0b0fea))) (q (q (w 0x19c434387e91436 0x1a2404880230bd2 0x1c4006800b10c6 0xb403288468033) (w 0x140403080191092 0x1d4c42c8091018e 0x1fac50587f50dce 0x2c43186710d0e)) (q (w 0x8c2f4807110a2 0x188c6dc4019801a 0x20f42348a5704a2 0x1b6c617860f0e42) (w 0x32c434d81e30db2 0x1b44238335047a 0x9b4344839500d2 0xbc2f987990c6a)))))))) (q (q (q (q (q (q (q (w 0x286c00c828f018e 0x1fa439586e71416 0x19c434387f50fd6 0x53c428800b10c6) (w 0x8c2f4807110b2 0x6600684fb001a 0x8e4e8800b1349 0xbe4a780311269)) (q (w 0xc64d6800b13e1 0x2682032c5050019 0x644cf40698016 0x1be034898e80db) (w 0x1c6445800b10f1 0x10a047c5231c89 0x1fac50587f50dce 0x263c01789948087))) (q (q (w 0x40018066805f 0x8543bc87550123 0xf0446287370e62 0x18f42908a071436) (w 0x8439e86e70c12 0x37f45f7803d0eb2 0x1a240068671072e 0x1040a2403d8662)) (q (w 0x1cc4033810506a6 0x1fd431087530e0a 0x175c22a86870556 0x33e41ca89930c0a) (w 0xcc43388965012a 0x175c4c94041801a 0x2272033c019001a 0x71c4c788770102)))) (q (q (q (w 0x1fd41bd86e70082 0xf403386870eb2 0x3403686710032 0xf8201ec065004a) (w 0xc7439b89fb0f36 0x10c31083831436 0xaac68988c10fd2 0x18142eb8687123e)) (q (w 0x19c44b2803d1326 0x1b400c806f0d12 0x3fa01ec065001a 0x1c6c3bc84df0006) (w 0x1efc3de876f042e 0x24404d40418bd6 0x1cc414987790fa2 0x10430685950e6e))) (q (q (w 0x286c1e08c990776 0x1b9c2408521140e 0x2fbc3ac80210e7a 0x19c44b283971bfa) (w 0x861988689001a 0x9400c809d131d 0x84017404180ca 0x1b401e899b0082)) (q (w 0x3400c806500de 0x14d410d8c068043 0x21dc4c889931062 0x3400c806f129e) (w 0x1044cd80671c5e 0x19c401080db01c6 0x1b4006801900de 0x18ec374402180ca))))) (q (q (q (q (w 0x1ed420d861b0556 0x172c33986870fd2 0xf6006806f001a 0x1064a780b310ed) (w 0x10e4a7809f1139 0xf44cd8025131e 0x8400c806d00ca 0x253c04289348043)) (q (w 0x3427f8020807b 0x7a010c019132e 0x1c5c3bb87550002 0x175c39b8731042a) (w 0x2cc43438c5b014a 0x29dc50587e9102a 0x281c3a985470a9a 0x33bc2aa89330e96))) (q (q (w 0x3433883310786 0xac43b40018d12 0xd8c5d986e907aa 0x26544a78aff126a) (w 0x7e31d800d131e 0x3430285d707a9 0x400f89908057 0x2594010806500da)) (q (w 0x1044c740018032 0xf0c4998025003f 0x44cd802f001a 0x84032806d0032) (w 0x25fc1768b4e8003 0x282c3da8a1b1662 0x1a1c3f587e908f2 0x18ec30d85cb152e)))) (q (q (q (w 0xbe344800d0ce2 0xf41e189330081 0x19e4cd800d131e 0x64000802f004a) (w 0x6010806500da 0x4006801900dd 0x3427f8019132e 0x22742f7899a8003)) (q (w 0x32010c9951342 0x1534035408189fe 0x17dc2898a0b0a8e 0x5ec45383b70ec6) (w 0x19c4071838b03a2 0x3a042c689001a 0x13b40b38b03154a 0x227443b855b025a))) (q (q (w 0x36c00c898f132a 0x244042806e8123 0x1b400c800d12ca 0x38c040800100ca) (w 0x1b1c26581b48123 0x216c0f885350b16 0x263c44e88770ab6 0x19403686a1010a)) (q (w 0x1694071800107da 0x6404089650122 0x204006801900de 0x1aa042c065004a) (w 0x151c2a68a0b12ca 0x229c0cc87630bee 0x35da035c38b02f6 0x24d43638ce509aa)))))) (q (q (q (q (q (w 0x156c47585350b16 0x227443b885b03e2 0xe2c1f6806b131e 0x16640f6406b8d42) (w 0x29dc505834504b2 0x12041a085471436 0xddc46487610ec6 0x5ec45383b70332)) (q (w 0x1a2400686710716 0x23ac49a409183b2 0x3394048898f113a 0x644b2806b03b2) (w 0x204042838b00ca 0x194012806d0002 0x3400c808100de 0x3433881408003))) (q (q (w 0x23ac3ac893480cb 0x34021889d1776 0x10c23f80668087 0x3433880e3072e) (w 0x1b40008065131e 0x11fc4cd40438032 0x640328043003e 0x1b400686710002)) (q (w 0x3427f800d0be2 0x13fc006801900de 0x644274001801a 0x36c16440018002) (w 0x661c586050b36 0x2eb46b18c330b5d 0x10e0a9898e803f 0x36fc000800d0e0e)))) (q (q (q (w 0x2ecc0064065801a 0x37b43a4804080cf 0x1b9c02386d1049e 0x2b3440a876b0ea6) (w 0x13c4414853b13f6 0x1bac04180cb023a 0x19dc198813d029e 0x1a241e18001001a)) (q (w 0x1063c6871b0f1e 0xf22035c3251a19 0xda4466406d83a6 0x20a403689ff0103) (w 0x3446b800100d6 0x104284406b9326 0x4f44c9805700d6 0x2d2c5ac88d70b82))) (q (q (w 0x2f040058a931916 0x2fa40248bcf00ca 0x10600680430002 0xe2c2f2817912a9) (w 0x3446b8001072e 0x11c62c8c4480af 0x20343a986e71416 0x13c429d89fb102a)) (q (w 0x53c37580cb023a 0x19dc1988001027a 0x1792035c689001a 0x55411281c7095a) (w 0x37a036c001001a 0x2844567874b0552 0xcf4013806d01f6 0x3419884271246))))) (q (q (q (q (w 0x2552036c9c70d12 0x15c035806d0102 0xf0c5e780410bba 0x2fa464580491696) (w 0x2c54980651782 0x386400680430002 0x1060068dbf001a 0x1b142f183eb081d)) (q (w 0x552021cc8b0646 0x48c0fb8afd0dd6 0x22c4ab40578002 0x1bac00b846480cb) (w 0x5e02d811d024e 0x227a020c0670081 0x26cc09087cb076e 0x53c0068385027e))) (q (q (w 0x269c4d48001027a 0x2c62035c38b135a 0x26cc036c62b0eae 0x24dc470868706aa) (w 0x4f40a7800d00d6 0x26b44d385ed0002 0x103c11d86cc80d7 0xda419186c50daa)) (q (w 0x1ac00389510103 0x944d389ad1362 0x1452003c0410002 0x53c1aa84290982) (w 0x4383800b027a 0x86c02c406b801a 0x42468582030a6a 0x22bc0a683b1021e)))) (q (q (q (w 0x322c024894710d6 0xfb4000813d17d2 0x1fd437387530ed6 0x3400588d10d0e) (w 0xddc0468cfa8107 0x1b9c000813d029e 0x1d4c1d880470662 0x21600686870fea)) (q (w 0x2344343806b0105 0x3400580010e0e 0x11c16283f280d7 0x15c45884c11656) (w 0x2b5406d80cd045e 0x4f40a7838b1246 0x352400588d10002 0x15e04c800d0662))) (q (q (w 0x1ac06080230126 0x1fd43b587530dce 0x1c1c46880410d0e 0x1ae006800b0002) (w 0x1b140218aa3081d 0x3400581790646 0x2422021c0010e0e 0x225c1e189fd162e)) (q (w 0x286c000800d1916 0x2463fa87e90ea6 0x2344021892f0d0e 0x4006800b0e0e) (w 0x2a24106814c812b 0x400686a91916 0x26e00087071abe 0x26c04a8043015d))))))) (q (q (q (q (q (q (w 0x10e020800d00d6 0x10a41db8c8b1155 0x409e814f001a 0xc4338868713de) (w 0xb3c13f406b801a 0x1d4c51740958566 0x1a1c29d87f51592 0x2544a183c315d2)) (q (w 0xda44f78c8b1156 0x19c4035895d041a 0x10400680430062 0x299a021c0070002) (w 0x10a44ed406b8252 0x4f40a7836700d6 0x2c66d86870002 0xb44ed406b801a))) (q (q (w 0x282c035893d012b 0x1fd43f587530dce 0x104000813d0d0e 0x2c66d809713a6) (w 0x275c032806b801a 0x9400380010086 0x14741bd8e10800f 0x301c63a88791a7e)) (q (w 0x1a24302802b165e 0x1fac50589b10002 0x3401286710d0e 0x97c4154043934a) (w 0x11ac1b3801510f2 0x2d1c343842f11c2 0x641c587630fd6 0x196000800d0c0a)))) (q (q (q (w 0x26e01289a51362 0x2a1c23883690a9d 0x10c4d9809b12a2 0x1c0208001004a) (w 0xedc64588a28087 0x341c58429180e 0x282c000813d029e 0x1c1c000409b8fd6)) (q (w 0x1a1c04d8083013b 0x10c003804100d6 0xa42035c00d0ce2 0x21bc28e837b0272) (w 0x8340158b2f180e 0x4f4525892f1276 0x282c344809d0002 0x3433886870fd6))) (q (q (w 0x255401588708107 0x14841b981ec8137 0x1a740c286070786 0xe5c61083d51146) (w 0x409e814f0056 0x1fa450d87f50dce 0x1fac50586891662 0xcc400686710d0e)) (q (w 0x242400e80448143 0x301c1e18ac901fa 0x16fc43e88650a76 0x53c64580a11102) (w 0x274000800b027a 0x282c3fa87530c76 0x1fa434483c10fd6 0x11600686710d0e))))) (q (q (q (q (w 0x24400bc369002d 0x404180450406 0x11600686710d0e 0x242407d813902ad) (w 0xda464588af0786 0x1144a38961041a 0x10434387f50ea6 0x4035800d0ce2)) (q (w 0x1160038043013a 0x47409386d508c9 0x834015887f00b6 0x255c00089db06d2) (w 0x1c0358045138a 0x30402b40078086 0x1fd437387530ed6 0x27446880930d0e))) (q (q (w 0x116006800b012e 0x4e436a888d02ad 0x2bc02bc369041a 0x40038023008a) (w 0x34021800b0082 0x3409181aa800f 0x1c01240418002 0x5e00b8000800f)) (q (w 0x1243758b290869 0x29c092811b1696 0xe2c5e08367027e 0x345e78001001a) (w 0xd9c12b835a8087 0x10a41d28e090002 0x10c343813d029e 0x1c33a8001004a)))) (q (q (q (w 0x3400387a5001a 0x3427d803c8087 0xf60038043004a 0x31d440383090229) (w 0x13ec4c989970b32 0xe2c213868715aa 0x4f40a7868906aa 0x3400080070cea)) (q (w 0x1c00687a50762 0x52c35d86688087 0x253a022c20d0d8a 0x1ae003805b8186) (w 0x1ac040c0810001 0xf435080250086 0x53c1aa87ec807b 0x10e000800d027a))) (q (q (w 0xf4035c0c31335 0xc14541403d800e 0x54053882f1146 0x18ec54785d706ce) (w 0x228a041c00d0002 0x181457283b7014e 0x20c34388c10852 0x19d409e814f0716)) (q (w 0x18ec0008007004a 0x1a4c4574083801a 0xd9c00a80a7106e 0x18ec0418bc3128e) (w 0x20e0068001004a 0x3400386750085 0x14ec0fb858c8087 0x25f412688af0976)))))) (q (q (q (q (q (w 0x286c62487d915b6 0x1fa43f88753022a 0x273c4f286870fea 0x20c1d880431786) (w 0x4f40a783ed0d8e 0x3431d86a10cea 0x10e0008007004a 0x413180a7112d)) (q (w 0x1b545b980a88107 0x20c4978895041a 0x20e000813d1496 0x3404181a30035) (w 0x1ec39c4083804a 0x38144aa89610136 0x40fb800d0c76 0x3401587e280f7))) (q (q (w 0x2a2015c00d1c2e 0x1b54029802b061e 0x19d40fb807b06d2 0x40038025001a) (w 0x34003801b0086 0x25ac5e18cb28037 0x10c041801b12ce 0x18ec00680070cea)) (q (w 0xb94549401b807a 0x345e08001001a 0x46c37582888057 0x95c172813f0022) (w 0x462f6800106ce 0x3c11c81c70fdd 0x249c35f862b0eae 0x1fd43b580111292)))) (q (q (q (w 0x342f6802b0d0e 0xf646b800c8057 0x74c01e8bb112ed 0x32400a88ab1066) (w 0x250c1c5836704ae 0x401589f113de 0x17bc549402b801a 0x71c32c4043801a)) (q (w 0x1a0c49386bf0eae 0x10c5e78b4b1526 0x82021c5ed001a 0x1fd43a9858109f6) (w 0xac02186870662 0x1c012801b0cea 0x13ec4cd4021801a 0x8600680070042))) (q (q (w 0x24ec547801919ad 0x18ec0068675128e 0x228c36b889c8057 0x385a021c81b115e) (w 0x19d434387eb0032 0x2ec44c64019801a 0x10c00c883703a6 0xf434387f10fb2)) (q (w 0xd9c12b8015014e 0x18ec00680010cea 0xe2c39c8e168033 0x10e003800d0cea) (w 0x36c079881d0eb1 0x1e9203dc001001a 0x6401580670086 0x3400380250042))))) (q (q (q (q (w 0x86361821c8033 0x4008892f1292 0x250c23889f08023 0x98c0b6402b92ba) (w 0x3400c80110056 0x382400080250036 0x258a008c007001a 0x13942f6806d0102)) (q (w 0x327409d819c8057 0xaf429a80530dc6 0x8341b483971116 0x27c44fb89630e72) (w 0x19d4272813d13a2 0x94006803d068e 0x34fc19540438002 0x1ce41bd83970642))) (q (q (w 0x4006895512c2 0x103c05f841880a7 0x19e3618369041a 0x1e92036ce170019) (w 0x1d6406d806d0b36 0x1ac029806706f6 0xf434387eb0086 0x6c00c80110056)) (q (w 0x1c00080250cea 0x38240064011801a 0x55c03a815a8033 0x44706401b8002) (w 0x32008c00d000e 0xb3c0ac402b91ee 0x1e0401ec3670252 0x40158be90092)))) (q (q (q (w 0x1694008800d0aea 0x169427c80108087 0x14040374053801a 0x1694008805300cf) (w 0x207c19f406b801a 0x1b6000813d067a 0x342d28c270021 0x16642bc82ba80eb)) (q (w 0x1a1c28089930792 0xe2c2148427067a 0x409e814f00ea 0x19dc19885a50022) (w 0x10c03583b1001a 0x2062eb87388087 0x42041c4f90019 0x3402185a50892))) (q (q (w 0x5e10080168137 0x3428088f710ee 0x26c2d280110002 0x286c03c8626813b) (w 0x2ab43fd850111ee 0x342d28011013a 0x404d836900d6 0x26e47b801080d7)) (q (w 0x309c006409d801a 0x1ae03580748143 0x1d600685a50135 0x26e4a88707125d) (w 0x2ec024803d0b89 0x1694008800d00ea 0x10c029806b0136 0x384074403d8002))))))))) (q (q (q (q (q (q (q (w 0x266c0408dd3188a 0x16242c584bb0d7e 0xcc4006813d029e 0x40fb89230716) (w 0x10e270889d0ac2 0x306c43b8de70e69 0x1d4c021851d0a6a 0x4f40a789970612)) (q (w 0x1f643f58a0b0002 0x1b9c56a80270fe2 0xe2c3ac86870fea 0x11a029c00d133e) (w 0x53c02980030cfe 0x265c1988001027a 0x1b9c56a80270ea6 0xe2c3ac86870fea))) (q (q (w 0x10a001c00d133e 0x316428e86650cc2 0x1f6456a80031972 0x1d4c3738a0b0f6a) (w 0x1fd43f587e90fe2 0xe2c4cb83310d0e 0x26846df800d133e 0x4401284fb129e)) (q (w 0x3401e8aaf0056 0x30c11689928007 0xdbc06580270e12 0xe8c3758c0515aa) (w 0x1064466831506f6 0xe9406d82fd0bc6 0x1b9c50589090932 0x53c3fa87eb0ea6)))) (q (q (q (w 0x6c07d800d027a 0x10e0008369041a 0x345ea80211b31 0x1a1a010c03d0002) (w 0x47c25580210086 0x9410686d50036 0xc1b4802b0022 0xd1c01e8aaf0002)) (q (w 0x1940114003801a 0x25440068cf70062 0x1b41a740119366 0xcc449283af0026) (w 0x1a1c3fa86e70ea6 0x4e1c5800d0ba2 0x1afc5bb8aa71881 0x1bac12f80b10062))) (q (q (w 0xd1c65781551056 0x40fb8951001a 0xfea010c9b30ac2 0x1c2465c82a9031a) (w 0x8407d8909074e 0x9c008887901c2 0x248c0098ad5113e 0x268c4d883fd0716)) (q (w 0x4f40a789510056 0x1fac4d483310002 0x1fd437387530ed6 0x25c03785d10d0e) (w 0x3401e8aaf0006 0xda468180f88023 0xc037801107da 0x6a001c00d0002))))) (q (q (q (q (w 0x460008371016a 0x12c33285910c21 0x1afc3e186b70c32 0xbec4cd80218736) (w 0xfd41fd83a5060a 0x22740e387491602 0x5405380111052 0x30c49a89a106ce)) (q (w 0x1dac50587b50e5a 0x1a1c3fa87eb0fd2 0x36fc000838b001a 0x16c04e802b004a) (w 0xc006803d155e 0x3822013c00d0f4a 0x23a2021c00d0006 0x9c021804b84c6))) (q (q (w 0xc2013c00d0002 0xe9418282fb0042 0x1d2458089770fce 0x44415889f038e) (w 0xac4d18015014e 0xd9c4d489b30716 0x1dac0008003126e 0x1ed43f58a0b0fea)) (q (w 0x1bc2e886870fd2 0xf45578027012e 0x9c4a889b1001a 0x8647b81e8802b) (w 0x540008003126e 0x3442001c00d004e 0x12042a48545031a 0x2aa419689770bee)))) (q (q (q (w 0x4f40a7800d1182 0x36fc1d8838b0002 0x6402d800d007a 0xc01e8aaf0106) (w 0x5600687a5001a 0x259c00cc0c31139 0x6c08f8e09001a 0x20c012820d0daa)) (q (w 0x541b4800d0006 0x5600687a50002 0x29c02d84350031 0x441018321038e) (w 0x20c012800106ce 0x3402580150006 0x267a00ac001002a 0x210a00ac0150186))) (q (q (w 0x1fa4240850d0aee 0x1a1c4608aa9065a 0x53c2e8801312ee 0x344d48001027a) (w 0x664c783b10716 0x4444f81c71a55 0x1dac01589a3014e 0x263c2e886870fea)) (q (w 0x6449b83670716 0xf45578003134e 0x460008015001a 0x2a1c36a828d0035) (w 0x1fd43a9802b1346 0x2abc4c785d10d0e 0xda401e89a70006 0x400a801112a2)))))) (q (q (q (q (q (w 0x7a2001c331001a 0x254400189370056 0x26c400a80010022 0xe3c39b4003802a) (w 0xedc3fb846900e6 0x1a24000813d029e 0x1fd43b5838b001a 0x39ea008c7eb1416)) (q (w 0x6600680158016 0x32c023808d00b1 0x55415886eb074a 0x2b409181f70ab6) (w 0x2dc03480990026 0xfa467c80db0032 0x53c4ee8093015e 0x1b9c3a984e5027a))) (q (q (w 0x2c66d86870fea 0xc000800d007a 0xa410182908027 0xdec211807b1112) (w 0x214508804700da 0x1b9c3a983310762 0x2c66d86870fea 0x1394000800d007a)) (q (w 0x112400640198006 0x4f40168934804f 0x282c3fa86e70ea6 0x87c28080010fd6) (w 0x1a1c3f48a1b004e 0x4c01e800b19b6 0x284006800309ca 0x4c00c89468053)))) (q (q (q (w 0x4419640198052 0xe2c34e8481076e 0x282c006868918ea 0xa8443740118fd6) (w 0xf1c57383a5044a 0x7dc2ad8b43089e 0x4444a88ef0246 0xed41c5869d0a3a)) (q (w 0x87c00c8689005a 0x1b9c3a9813d029e 0x286c3f58a0b0fea 0x2c66d86870fd2) (w 0x4c000800d007a 0xa401284e5000e 0x2444b040198006 0xa40128019125e))) (q (q (w 0x2c66d86870026 0x4e006803d0006 0x4c006803d1b7d 0xd3c07d8c968027) (w 0xf40058cdb0786 0x3400180bb0662 0x18444e40198002 0x1d4c03c80190053)) (q (w 0x2c66d86870fea 0x4c1b4803d0006 0x662ba800d0002 0x5e00180170001) (w 0xf400689210031 0x1e400b88648033 0x282c50d8aad1412 0xda400187eb0fd2))))) (q (q (q (q (w 0x36fc34340438002 0x2c66d80190086 0x34009803d0006 0x3400a80028033) (w 0x2ec64b40198032 0x3ec0008003007a 0x1d4c19883c3069e 0x2c66d86870fea)) (q (w 0x10e001800d007a 0xda40018079115d 0x3f2021c0430002 0x4243bb898b0eaa) (w 0x15342a385f90b4e 0x398456c834f008e 0x4f40a783c315d2 0x282c37384e50002))) (q (q (w 0x1fa43da82cd0fd6 0x1fc43fa87530662 0x2c66d86890d0e 0x11e006803d0006) (w 0xda4001807910c9 0x34a00bc0170002 0xc00b8c2101b6 0x11c0008a3906d2)) (q (w 0x1a1c3fa86e70086 0x3401e800b19b6 0x5e00184e5000e 0x172c4cd808b1321) (w 0x3400380170ba2 0x1e000800309ca 0x640038057016d 0xc00584e50002)))) (q (q (q (w 0x1e04003c013001a 0x6fa00bc575001a 0x2ec36a801b023a 0x24e4009820d06d2) (w 0x40018007002e 0x4e1bb800c800f 0xf464a8b6709e5 0x4003812906ce)) (q (w 0xddc43d40038006 0x2b2003c00d12a6 0xe24434401787ae 0x4f40a7821f07de) (w 0x1b9c3b580030002 0x663f48a1b0fea 0x25200dca110b89 0x1d4c000813d089a))) (q (q (w 0x1fac50587f50dce 0x1a1c3f48a1b043e 0x171400684e50006 0x1124006800b11a2) (w 0x364232403d801a 0xf5c2b8801d0a32 0xbe40428d371516 0x1dac005813d029e)) (q (w 0x87c00080490fea 0xc34387e91436 0x55c2e2800d09ca 0x2fa402484f119ba) (w 0x3400588d10002 0x10c07d801a8087 0x234434387f50ea6 0x99c013800d0016))))))) (q (q (q (q (q (q (w 0x1394033803d0006 0x108c2ff401b801a 0x24e405b89530762 0x234434387f509ca) (w 0x6c00680030016 0xf60798bb68037 0x2edc06d80190f9d 0x10840d7803d1122)) (q (w 0x3400584e50002 0x172004c03f0012 0x13cc646846f036e 0x12ba00cc129192e) (w 0x6406d8cc719f6 0x325c13b829b0012 0x286c3738003027a 0x4a466e84f30fd2))) (q (q (w 0x1fd40008c8d0a76 0x1fdc59a881a8013 0x4078819f06f6 0x19c434387f50ed6) (w 0x5ba00cc00d0006 0x71c00c881d0fee 0x138c5c4803702aa 0x15c40d78519176e)) (q (w 0x1fac50580010842 0x6600686710d0e 0xd1c095890b09f9 0x10e5568836806f) (w 0x68c00081f31a6e 0xc0457689ca808f 0x9bc138822905d2 0xd8411e85b50b6e)))) (q (q (q (w 0x524723819b0376 0x4094825b0006 0x126c02188188097 0x554031804b09fa) (w 0xdc40e8b35008e 0x12400c8e3b0d92 0x2c09e8009080a 0x1fd4395876b068e)) (q (w 0x19c434387eb1416 0x13cc646800d0006 0x6c000812919ba 0x1cec1564009804e) (w 0x111400740198072 0x6fc2108b5d02e2 0x554237807709e2 0x3c41a3800d0016))) (q (q (w 0x3cc00081ff0252 0xedc00385a1105a 0x1dac00d80011142 0xc33886870fea) (w 0x1e0048953001a 0x139400180190019 0x386a00cc1a3068e 0x6a013c00305d6)) (q (w 0x254c00686710032 0x270a003c0070012 0x1c006800b002a 0x1fd416389ea800f) (w 0xfc34389770fce 0x4f40a78049088e 0x4a4006800b0006 0x13941a3877f0002))))) (q (q (q (q (w 0x202a004c38901b6 0x28443c4889505fe 0x5600680030002 0x544f480170125) (w 0x48c3a98465003a 0x32743fa80fb023a 0x2344133868702ae 0x1394001813d029e)) (q (w 0x80c0c1800d0016 0x21a00ac001000e 0x9ac5c48dd7009e 0x14d4235805119ba) (w 0x410181550006 0x5400080178252 0x1c00a88eb000e 0x225200ac00101e6))) (q (q (w 0x4f40a6802d0022 0x282c37387530002 0x1fa450d821f0fd6 0x1fd43b5881d004e) (w 0x6600686710d0e 0x9c00980111111 0x1a1c3fa876b103a 0xe2008c00d0ce2)) (q (w 0x22bc554851d09ce 0x15d440e80190022 0x87c3f58015000e 0x19c434387e91436) (w 0x4600684e50006 0x4e00188990019 0x198c53b847b0045 0xc32080130ec6)))) (q (q (q (w 0x3427280710712 0x8f43928b148027 0xde401183610d46 0x1f42328e4702fa) (w 0x554037806300ee 0x8dc00684e50006 0x24000820b0252 0x25240e680131072)) (q (w 0x2b40388389107e 0x264006800b09ca 0x1c00684e50022 0x1540244009802a) (w 0x23bc1338a2902ae 0x1c00481f70246 0x2447580030002 0x27244dd4009800e))) (q (q (w 0x13c43ac8a5f0a76 0x3ec084815701b6 0xcc41e18243069e 0x4f40a78267125e) (w 0x1b9c3a989590002 0x1a1c3f48a1b0fea 0x2c00489630ce2 0x225c00b800d0006)) (q (w 0x1c00485751512 0x322c00080f30002 0x1bd2003c001000e 0x4244dd86910702) (w 0xf0c121834f0726 0x409e814f0662 0x1a1c3fa87530fd6 0x4600680030ce2)))))) (q (q (q (q (q (w 0x1a1c3f58321080d 0xc00589630ce2 0x25840048007001a 0x3400188270012) (w 0x24e432588a0800f 0xc00680b7136e 0x1fd43a9801e8013 0xc34387e90f6a)) (q (w 0x1952009c61b001a 0x234434387f50ea6 0x5600680030016 0xe94158855b00c1) (w 0x344cf89db157a 0x48c3fa87530006 0x1a1c003800103ea 0x2c4688015001a))) (q (q (w 0x28240144015801a 0x1a1c3f48a1b0aea 0x22c0044017801a 0x1c2728001002e) (w 0x234434387f50ea6 0x2600a800d0016 0x3c48f84771105 0x1cdc2b58565011e)) (q (w 0x17ec1d283bb0562 0x91455e891d0a82 0x1fac3d6813d029e 0x1e643f48a1b0f6a) (w 0xc48086e7001a 0x48c34487f50ea6 0x1314003800103ea 0x26d200bc00d0aea)))) (q (q (q (w 0x24741d282b10ab6 0x1ed43f587ad157a 0x1fd43a980030fd2 0x1c00081f50246) (w 0x27c4db4019802e 0x18ec00380170032 0x234434380150012 0x8a004c00d0016)) (q (w 0x2400ac9dd123a 0x1fac3d687f509ca 0x234434387e90f6a 0x2600680030016) (w 0x1d4c55e8013161d 0x3400186870fea 0x247400989ca802f 0x1ed43f587ad0fea))) (q (q (w 0x3400186870fd2 0x3400588d113b6 0x7401e401b8012 0x72c0c0851d08ee) (w 0x4241c3898b123e 0x2b64484854d0a8e 0xf0c4fe824310fe 0x22944e989d70022)) (q (w 0x409e814f002e 0x1fa450d87eb1416 0x1d4c48080090662 0x234434387f50dce) (w 0x1a2400680030016 0x4c00c40178036 0x2712009c00d0d0e 0x275c3f5800300fe))))) (q (q (q (w 0x1a1c00d80170026 0x24006800b11a2 0x1eb43fa84e5002a 0x1a1c3f487b50fd6) (w 0x34001800b11a2 0x32009c9470013 0x5e00480158b8a 0x400b808b1271)) (q (w 0x4c0178943000e 0x2254006800b1292 0x66004893d127e 0x1b141d28a971285) (w 0x23bc2ad8e390562 0x2c4a480171272 0x48c004893d001a 0x1c000801903ea))) (q (q (w 0xcbc0aa40098026 0x2fa40248cdd09e2 0x3ec59389088027 0x22bc0088888802f) (w 0x4c29d82011bfe 0x1fa450d800709e2 0x3400588d10d0e 0x2272009c0010012)) (w 0x286c73d8a09009a 0x234434380a10fd2 0xcc00d0016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,434216),(2,51509734987502575441508606129801043986),(3,14429978677),(4,1035946124009865269),(5,17114521721),(6,983093),(7,14631420108),(8,38387305950912704095182877),(9,37222745050700361954796191704800485429),(10,100062068129845),(11,767570582498299283880660099125),(12,64986478130755070656438325),(16,7896075758891353186390),(17,69277353541718),(18,1835104),(21,14362091573),(24,1080933187922559062),(26,567627546216084814591647205634979205128233),(29,52),(32,93700016129835724455018549),(34,1085491218207727769),(36,10268876934),(38,6510157877),(45,105558955262005),(47,14832746653),(56,702630819223224348),(61,671093523445375029),(63,126035128889807458126962729),(67,648593671881523241),(68,963839597006733376),(69,1085491219684401305),(76,69277555040342),(80,8322293813),(85,66498041238175718977986705),(91,1008875593884500054),(97,5839069237),(165,1085491219013312672),(215,9371954918371362455710),(238,2535600813381763723583692686663721),(244,7896075758891352981590),(283,123709756727446),(307,105565532897321),(345,7932969247039242313863),(366,968380035038912647),(375,8301904128513232019484),(421,139652339015799),(528,1144037465621373086),(562,9798992004),(565,123708212748441),(704,11437373174605322534943),(726,77380661380305079273791641),(751,37783396506509884636176425),(800,11806479192864413949969),(820,9445818456959444590745),(849,126035128849273409461723177),(883,3547445),(925,37783396506503285150490665),(937,3547447),(942,64684615408069254316466217),(978,8322490455),(994,37783433282878050243330084),(1007,1072093857306726644684136292393),(1008,14362312825),(1009,85770027851804),(1043,8121032745),(1094,9371914347487110922366),(1119,968380035106267295),(1128,139650191532151),(1130,123708816695429),(1136,14362787959),(1140,15033376855),(1147,14362288225),(1153,208920095203435),(1156,11437526295343385714710),(1157,119860593139845),(1169,11363757335096324431892),(1205,11437553330685045284895),(1265,725163659088871452),(1285,3416445),(1308,869283249036984350),(1330,9445818456959310045329),(1366,14020097521897922011165),(1386,1387141674270367780),(1396,38388007003775639509983263),(1409,123708816654469),(1452,127008694264015),(1476,120956547833989),(1499,120959970476164),(1524,127008022667399),(1529,11363649245956488470569),(1605,123709487833241),(1606,122060220588185),(1614,828750302635262087),(1646,14430101654),(1726,1153045214363574432),(1803,8120991831),(1821,120410952949910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506352 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x17c23280ab010d 0x13443b401b9216 0xe5c5f9401d955a 0x740388023003f) (w 0x38ec66e81550036 0x28400c812303ea 0x1fd4373800709ca 0x234434387eb1416)) (q (w 0x12400680030016 0x66000800917d2 0x4404380351111 0x5544578b030a66) (w 0x154410689e5001e 0x1fac66e84f10026 0xc00588d10d0e 0x40048be90092))) (q (q (w 0x1394003800d0132 0x1d4c2728099002e 0x2c46886870fea 0x177c4554011801a) (w 0x8dc00788a30296 0x14ec5748a391142 0x1c0018cdd09e2 0x4006800b11a2)) (q (w 0x22aa009c0110032 0x3c2ef8d7d0d8a 0x2d641e188d51146 0x1044848465041a) (w 0x1c00980fb023a 0x234434387f50ea6 0x2fa400680030016 0x4400c80010012)))) (q (q (q (w 0x52c2ef89f08027 0xc11b800f0046 0x834006800b09ca 0x5e0008b59000e) (w 0x177c6be86c50061 0x223446a8023001e 0x2dc1068b59002e 0x139400180110026)) (q (w 0x3400588d1000e 0x3e00c80010012 0x21ec4e0801f1369 0x322c66e81550036) (w 0x3c09181f51c76 0x45f480490032 0x1a1c3fa86e7000e 0x34001800b11a2))) (q (q (w 0x3e4a380098012 0x1a008c0090029 0x24ea009c0010116 0x234434387eb00fe) (w 0x3c00680030016 0x24e400480131286 0x562004c0090022 0x6bc0248bb71712)) (q (w 0x323416e8cdd0842 0x4005812906ca 0x2e00680070012 0x8340ab82b30091) (w 0x4a400383650016 0xd9445f80010012 0x209c0008009000e 0xac003c003001a))))) (q (q (q (q (w 0x1c3f0800c8013 0x254439d89a48017 0x3e0068003000e 0x1194019846b10f9) (w 0x3844f18c9d02ba 0xe9c56a80050196 0x248c03d873b075a 0x1d4c3ef85810716)) (q (w 0xc34387f50dce 0xcc40008025001a 0x240c133800f00b6 0x238434387eb1416) (w 0x24006800b0006 0x30c49b4005800e 0x14007c935000e 0x14ec574889e800b))) (q (q (w 0x43628669008a 0x2692008c007001a 0x444d6801380fe 0x1a1c00480250fd6) (w 0x46003800d0006 0x1fac00880130111 0xfb400680030d0e 0x11444e4011800e)) (q (w 0x9427d80011336 0x1fd43a9896b0012 0x4e00680110d0e 0x343f5807f1c2d) (w 0x3434380130006 0x16b44d040138022 0x44cd86c50cd2 0x1427d8010802b)))) (q (q (q (w 0x1c00688e10016 0x4c0048025002a 0x1c470800b000a 0x1fc70b80108027) (w 0xc34387eb0026 0x1c00688e1000a 0x92002c00f0016 0x2e006800711ee)) (q (w 0xa007c0071361 0x26941c5800d03ba 0x21e4007846b085e 0x2c2ba81e912a2) (w 0x2e0038001000a 0x190428e8a651055 0xd2c3b187c50d7e 0x1cec35186630cba))) (q (q (w 0xc4d689a50452 0x3c0058397001a 0x40038009004a 0x243ae89a48013) (w 0x26003800307da 0x4004802112a1 0x1e0028007001a 0x1a004c00d11d2)) (q (w 0x385a005c00d0f4a 0x3400386750e76 0x253a005c00b0006 0x24002800105de) (w 0x3400384fb0016 0x600680070fc6 0x267c1cb86a31325 0x19d434387eb0002)))))) (q (w 0x13ec00680070006 0x344138007001a 0x3b0006 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,Z815,Z1637,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z181,Z3955,Z181,Z181⟩,Z1034,(R u37 Z1913 37),(R u57 Z3014 57)⟩,⟨⟨Z517,(R Z4026 u114 114),Z517,Z517⟩,Z1200,(R u44 Z2240 44),Z3434⟩,⟨⟨(R Z670 u69 69),Z4096,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,Z2471,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3901 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,Z1659,Z2815⟩,⟨⟨Z305,Z3972,Z305,Z305⟩,(R u85 Z1069 85),(R u37 Z1974 37),Z3211⟩,⟨⟨Z544,(R Z4043 u90 90),Z544,Z544⟩,Z1225,Z2339,Z3505⟩,⟨⟨Z723,(R Z4113 u100 100),Z723,Z723⟩,(R (R Z1548 u90 90) u126 126),(R Z2565 u58 58),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,Z943,Z1775,Z2866⟩,⟨⟨Z401,Z3988,Z401,Z401⟩,(R u85 Z1111 85),Z2024,Z3299⟩,⟨⟨(R u44 Z578 44),Z4060,(R u44 Z578 44),(R u44 Z578 44)⟩,(R (R Z1312 u28 28) u58 58),Z2390,Z3566⟩,⟨⟨Z772,(R Z4139 u126 126),Z772,Z772⟩,Z1571,Z2647,Z3797⟩⟩,⟨⟨⟨Z139,(R Z3938 u126 126),Z139,Z139⟩,Z984,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨⟨Z465,Z4009,Z465,Z465⟩,(R u85 Z1168 85),(R u122 (R u106 Z2160 106) 122),Z3334⟩,⟨⟨Z619,(R Z4077 u126 126),Z619,Z619⟩,(R (R Z1393 u89 89) u123 123),Z2418,Z3614⟩,⟨⟨Z794,(R Z4156 u124 124),Z794,Z794⟩,Z1597,Z2663,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,Z820,Z1642,Z2768⟩,⟨⟨Z247,(R Z3959 u126 126),Z247,Z247⟩,Z1039,(R u101 Z1933 101),(R u57 Z3106 57)⟩,⟨⟨Z524,Z4030,Z524,Z524⟩,Z1206,(R u44 (R Z2245 u42 42) 44),Z3456⟩,⟨⟨Z681,(R Z4100 u126 126),Z681,Z681⟩,Z1512,(R Z2483 u108 108),Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3906 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z898,(R u37 (R u1 Z1678 1) 37),Z2832⟩,⟨⟨Z333,Z3976,Z333,Z333⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R Z3233 u64 64)⟩,⟨⟨Z548,(R (R Z4047 u90 90) u124 124),Z548,Z548⟩,Z1229,(R Z2351 u42 42),Z3512⟩,⟨⟨Z736,Z4127,Z736,Z736⟩,Z1556,Z2615,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,Z1811,(R Z2885 u64 64)⟩,⟨⟨Z405,(R Z3993 u100 100),Z405,Z405⟩,(R u21 Z1133 21),Z2031,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z593,Z4064,Z593,Z593⟩,Z1352,Z2399,Z3572⟩,⟨⟨Z778,(R Z4143 u114 114),Z778,Z778⟩,Z1579,Z2651,Z3816⟩⟩,⟨⟨⟨Z151,Z3942,Z151,Z151⟩,Z990,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨(R Z481 u42 42),(R Z4013 u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1182,Z2196,Z3341⟩,⟨⟨Z645,Z4083,Z645,Z645⟩,Z1437,Z2425,Z3618⟩,⟨⟨Z800,Z4160,Z800,Z800⟩,Z1603,Z2667,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,Z827,Z1649,Z2776⟩,⟨⟨(R Z272 u5 5),Z3963,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1045 21),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨Z530,(R Z4034 u90 90),Z530,Z530⟩,Z1217,(R u37 Z2287 37),Z3467⟩,⟨⟨Z694,(R Z4105 u100 100),Z694,Z694⟩,Z1516,(R u57 Z2490 57),Z3742⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1724,Z2841⟩,⟨⟨(R Z349 u69 69),Z3980,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z3247⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,(R u57 Z1239 57),(R u106 Z2362 106),Z3521⟩,⟨⟨Z748,(R Z4131 u126 126),Z748,Z748⟩,Z1560,Z2626,Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3930,(R u65 Z116 65),(R u65 Z116 65)⟩,Z962,(R Z1815 u100 100),Z2906⟩,⟨⟨Z429,Z3999,Z429,Z429⟩,(R u21 Z1143 21),Z2052,Z3319⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,(R Z1365 u28 28),Z2409,Z3578⟩,⟨⟨Z783,(R Z4147 u114 114),Z783,Z783⟩,Z1585,Z2655,Z3825⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,(R Z1014 u28 28),(R u101 Z1898 101),(R u57 Z3000 57)⟩,⟨⟨Z496,(R Z4017 u90 90),Z496,Z496⟩,Z1190,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3399⟩,⟨⟨Z651,(R Z4087 u114 114),Z651,Z651⟩,(R u21 Z1449 21),Z2432,Z3639⟩,⟨⟨Z807,Z4164,Z807,Z807⟩,(R Z1627 u28 28),(R (R (R Z2697 u100 100) u114 114) u124 124),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z847 1) 21),Z1655,Z2806⟩,⟨⟨Z288,Z3967,Z288,Z288⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z539,(R (R Z4038 u90 90) u100 100),Z539,Z539⟩,Z1221,(R u101 Z2317 101),Z3495⟩,⟨⟨Z718,(R Z4109 u100 100),Z718,Z718⟩,Z1520,Z2554,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3917,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z933 u90 90) u114 114),(R (R Z1761 u100 100) u114 114),Z2858⟩,⟨⟨Z374,(R Z3984 u90 90),Z374,Z374⟩,(R u85 Z1107 85),Z2009,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z559,Z4056,Z559,Z559⟩,(R u57 Z1251 57),(R u106 Z2373 106),Z3540⟩,⟨⟨Z762,Z4135,Z762,Z762⟩,Z1565,(R (R Z2641 u113 113) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u44 Z1829 44),Z2910⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4004,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1157 85),(R Z2060 u100 100),Z3325⟩,⟨⟨(R Z615 u108 108),Z4073,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1388 u89 89),Z2414,Z3596⟩,⟨⟨Z789,(R Z4151 u124 124),Z789,Z789⟩,Z1589,Z2659,Z3829⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,Z1022,(R u37 Z1907 37),(R u57 Z3010 57)⟩,⟨⟨(R Z506 u90 90),Z4021,(R Z506 u90 90),(R Z506 u90 90)⟩,Z1195,(R u44 Z2229 44),Z3412⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1487 85),(R u44 Z2442 44),Z3663⟩,⟨Z811,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,Z1639,Z2753⟩,⟨⟨Z184,Z3956,Z184,Z184⟩,Z1036,(R u37 Z1915 37),(R u57 Z3015 57)⟩,⟨⟨Z518,Z4027,Z518,Z518⟩,Z1201,(R u44 Z2241 44),Z3437⟩,⟨⟨Z671,(R Z4097 u124 124),Z671,Z671⟩,Z1507,Z2475,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,(R u37 (R u1 Z1666 1) 37),Z2823⟩,⟨⟨Z308,(R Z3973 u114 114),Z308,Z308⟩,(R u85 Z1073 85),Z1983,Z3225⟩,⟨⟨Z545,(R Z4044 u90 90),Z545,Z545⟩,Z1226,Z2343,Z3508⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,(R (R Z1551 u90 90) u126 126),(R Z2567 u58 58),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,Z944,Z1784,(R Z2880 u64 64)⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,Z1128,Z2028,Z3300⟩,⟨⟨(R u44 Z583 44),Z4061,(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1313 u58 58),Z2392,Z3568⟩,⟨⟨Z773,Z4140,Z773,Z773⟩,Z1572,Z2648,Z3810⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z985,(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨⟨Z471,Z4010,Z471,Z471⟩,(R u85 Z1169 85),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3335⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,Z1425,Z2420,Z3615⟩,⟨⟨Z796,(R Z4157 u124 124),Z796,Z796⟩,Z1598,Z2664,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,Z821,Z1645,Z2770⟩,⟨⟨Z258,Z3960,Z258,Z258⟩,Z1040,(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨Z525,(R Z4031 u124 124),Z525,Z525⟩,Z1213,Z2276,Z3458⟩,⟨⟨Z684,Z4101,Z684,Z684⟩,Z1513,(R Z2484 u108 108),Z3716⟩⟩,⟨⟨⟨Z61,Z3908,Z61,Z61⟩,Z899,(R u101 (R u65 Z1692 65) 101),Z2837⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,(R u21 Z1078 21),(R u101 Z1988 101),(R Z3234 u64 64)⟩,⟨⟨Z550,(R (R Z4048 u90 90) u126 126),Z550,Z550⟩,Z1230,Z2353,Z3515⟩,⟨⟨Z737,Z4128,Z737,Z737⟩,Z1557,Z2616,Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,(R Z1812 u100 100),Z2895⟩,⟨⟨Z406,(R Z3994 u100 100),Z406,Z406⟩,(R u21 Z1140 21),Z2045,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z596,Z4065,Z596,Z596⟩,(R Z1362 u28 28),Z2401,Z3574⟩,⟨⟨Z779,(R Z4144 u114 114),Z779,Z779⟩,Z1580,Z2652,Z3820⟩⟩,⟨⟨⟨Z156,Z3943,Z156,Z156⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z486,(R Z4014 u126 126),Z486,Z486⟩,Z1187,Z2214,Z3349⟩,⟨⟨Z647,Z4084,Z647,Z647⟩,(R (R Z1442 u90 90) u124 124),Z2426,Z3619⟩,⟨⟨Z804,Z4161,Z804,Z804⟩,Z1605,Z2670,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,Z1650,Z2795⟩,⟨⟨Z284,(R Z3964 u90 90),Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u57 Z3124 57)⟩,⟨⟨Z531,(R Z4035 u90 90),Z531,Z531⟩,Z1218,(R u37 Z2291 37),Z3470⟩,⟨⟨Z697,(R (R Z4106 u100 100) u114 114),Z697,Z697⟩,Z1517,Z2511,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,Z1728,Z2849⟩,⟨⟨(R Z352 u69 69),Z3981,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z3257⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,(R u57 Z1242 57),(R u106 Z2366 106),Z3522⟩,⟨⟨Z749,Z4132,Z749,Z749⟩,Z1561,Z2627,Z3783⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,(R u44 Z1820 44),Z2907⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),Z2053,Z3321⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,(R Z1366 u28 28),Z2411,Z3579⟩,⟨⟨Z785,Z4148,Z785,Z785⟩,Z1586,Z2656,Z3826⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,(R Z1015 u28 28),(R u101 Z1901 101),(R u57 Z3001 57)⟩,⟨⟨(R u106 Z498 106),Z4018,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1191,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3401⟩,⟨⟨Z654,(R Z4088 u114 114),Z654,Z654⟩,Z1470,Z2434,Z3641⟩,⟨⟨Z808,(R (R Z4165 u124 124) u126 126),Z808,Z808⟩,(R (R Z1628 u28 28) u64 64),(R (R (R Z2699 u100 100) u114 114) u124 124),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z849 1) 21),Z1656,Z2811⟩,⟨⟨Z289,Z3968,Z289,Z289⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z541,(R Z4040 u90 90),Z541,Z541⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3498⟩,⟨⟨Z719,(R Z4110 u100 100),Z719,Z719⟩,Z1521,Z2560,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3918,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z934 u90 90) u114 114),Z1765,Z2859⟩,⟨⟨Z375,Z3985,Z375,Z375⟩,(R u85 Z1108 85),Z2011,(R Z3261 u125 125)⟩,⟨⟨Z564,(R Z4057 u114 114),Z564,Z564⟩,Z1305,Z2382,Z3545⟩,⟨⟨Z766,Z4136,Z766,Z766⟩,Z1566,(R (R Z2642 u113 113) u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,Z980,(R u44 Z1833 44),Z2911⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,(R u85 Z1159 85),(R u57 Z2080 57),Z3327⟩,⟨⟨(R Z616 u108 108),Z4074,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R Z1389 u89 89) u123 123),Z2415,Z3598⟩,⟨⟨Z791,(R Z4152 u126 126),Z791,Z791⟩,Z1591,Z2660,Z3830⟩⟩,⟨⟨⟨Z175,Z3952,Z175,Z175⟩,Z1023,(R u37 Z1908 37),(R u57 Z3011 57)⟩,⟨⟨Z512,(R Z4022 u100 100),Z512,Z512⟩,Z1196,(R u44 Z2231 44),Z3418⟩,⟨⟨(R Z666 u69 69),Z4093,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1500,(R Z2459 u64 64),Z3665⟩,⟨Z812,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,Z818,Z1640,Z2764⟩,⟨⟨(R Z189 u100 100),Z3957,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1037,Z1931,(R u44 Z3060 44)⟩,⟨⟨Z520,Z4028,Z520,Z520⟩,Z1202,(R u44 Z2242 44),Z3439⟩,⟨⟨Z678,(R Z4098 u124 124),Z678,Z678⟩,Z1510,Z2477,Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3904,(R u1 Z40 1),(R u1 Z40 1)⟩,Z896,(R u37 (R u1 Z1672 1) 37),Z2824⟩,⟨⟨Z309,Z3974,Z309,Z309⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),Z3228⟩,⟨⟨Z546,(R Z4045 u90 90),Z546,Z546⟩,Z1227,Z2345,Z3509⟩,⟨⟨Z728,(R Z4125 u114 114),Z728,Z728⟩,Z1553,Z2594,Z3767⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3923 u90 90),(R u1 Z99 1),(R u1 Z99 1)⟩,Z945,Z1808,(R Z2881 u64 64)⟩,⟨⟨Z403,Z3991,Z403,Z403⟩,(R u21 Z1130 21),Z2029,Z3310⟩,⟨⟨(R Z586 u28 28),(R Z4062 u124 124),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1314 u28 28) u58 58),Z2394,Z3569⟩,⟨⟨Z775,(R Z4141 u114 114),Z775,Z775⟩,Z1573,Z2649,Z3813⟩⟩,⟨⟨⟨Z148,Z3940,Z148,Z148⟩,Z988,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z473,(R Z4011 u124 124),Z473,Z473⟩,(R u85 Z1170 85),Z2170,Z3337⟩,⟨⟨Z622,(R Z4079 u100 100),Z622,Z622⟩,Z1426,Z2421,Z3616⟩,⟨⟨Z797,(R Z4158 u126 126),Z797,Z797⟩,Z1600,Z2665,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,Z822,Z1646,Z2771⟩,⟨⟨Z261,Z3961,Z261,Z261⟩,Z1041,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨Z528,(R Z4032 u126 126),Z528,Z528⟩,Z1215,(R u37 Z2278 37),Z3460⟩,⟨⟨Z687,Z4102,Z687,Z687⟩,Z1514,(R Z2486 u108 108),Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,(R u101 (R u65 Z1698 65) 101),Z2839⟩,⟨⟨Z335,(R Z3978 u124 124),Z335,Z335⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R Z3235 u64 64)⟩,⟨⟨Z551,(R Z4049 u90 90),Z551,Z551⟩,Z1231,(R u106 Z2356 106),Z3517⟩,⟨⟨Z745,Z4129,Z745,Z745⟩,Z1558,Z2618,Z3776⟩⟩,⟨⟨⟨Z113,Z3927,Z113,Z113⟩,Z957,(R Z1813 u100 100),Z2903⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1141 21),Z2046,Z3317⟩,⟨⟨Z597,Z4066,Z597,Z597⟩,(R Z1363 u28 28),Z2402,Z3575⟩,⟨⟨Z780,(R (R Z4145 u114 114) u124 124),Z780,Z780⟩,Z1583,Z2653,Z3823⟩⟩,⟨⟨⟨Z157,(R Z3944 u90 90),Z157,Z157⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨(R u106 Z489 106),Z4015,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1188,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3372⟩,⟨⟨Z648,Z4085,Z648,Z648⟩,(R (R Z1443 u90 90) u124 124),Z2427,Z3620⟩,⟨⟨Z805,(R Z4162 u124 124),Z805,Z805⟩,Z1606,Z2680,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),Z1653,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z285,Z3965,Z285,Z285⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z3166⟩,⟨⟨Z532,(R Z4036 u90 90),Z532,Z532⟩,Z1219,(R u101 Z2304 101),Z3488⟩,⟨⟨Z700,(R Z4107 u100 100),Z700,Z700⟩,Z1518,Z2542,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3915 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z931 u90 90) u114 114),(R Z1734 u42 42),Z2855⟩,⟨⟨Z353,Z3982,Z353,Z353⟩,(R u85 Z1104 85),(R u101 Z1999 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z557,(R Z4053 u100 100),Z557,Z557⟩,(R u57 Z1245 57),(R u106 Z2368 106),Z3524⟩,⟨⟨Z751,(R Z4133 u114 114),Z751,Z751⟩,Z1562,Z2630,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3932 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z1822,Z2908⟩,⟨⟨(R u65 Z437 65),(R Z4002 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1154,Z2057,Z3322⟩,⟨⟨(R Z613 u108 108),(R Z4071 u114 114),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1373,Z2412,Z3591⟩,⟨⟨Z786,Z4149,Z786,Z786⟩,Z1587,Z2657,Z3827⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z1020,(R u101 (R Z1904 u69 69) 101),(R u57 Z3002 57)⟩,⟨⟨(R u106 Z500 106),Z4019,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1193,(R (R Z2222 u105 105) u123 123),Z3408⟩,⟨⟨Z656,Z4089,Z656,Z656⟩,(R u85 Z1475 85),Z2435,Z3658⟩,⟨⟨Z809,(R Z4166 u124 124),Z809,Z809⟩,(R (R Z1629 u28 28) u64 64),Z2700,Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3899,Z35,Z35⟩,(R u85 (R u65 Z862 65) 85),Z1657,Z2812⟩,⟨⟨Z290,(R Z3969 u100 100),Z290,Z290⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z542,(R Z4041 u90 90),Z542,Z542⟩,Z1223,Z2329,Z3500⟩,⟨⟨Z720,(R (R Z4111 u100 100) u124 124),Z720,Z720⟩,Z1529,(R Z2562 u58 58),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3919,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,Z1771,Z2860⟩,⟨⟨Z378,Z3986,Z378,Z378⟩,(R u85 Z1109 85),Z2016,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,(R (R Z1310 u28 28) u58 58),Z2385,Z3563⟩,⟨⟨Z768,Z4137,Z768,Z768⟩,Z1569,(R (R Z2644 u113 113) u123 123),Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3936,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,Z1841,(R u57 Z2919 57)⟩,⟨⟨Z460,Z4007,Z460,Z460⟩,(R u85 Z1166 85),(R u57 Z2083 57),Z3328⟩,⟨⟨(R Z617 u108 108),Z4075,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1390 u89 89) u123 123),Z2416,Z3608⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,Z1592,Z2661,Z3832⟩⟩,⟨⟨⟨Z178,(R Z3953 u114 114),Z178,Z178⟩,Z1029,(R u37 Z1910 37),(R u57 Z3012 57)⟩,⟨⟨Z513,Z4024,Z513,Z513⟩,Z1197,(R u44 Z2232 44),Z3427⟩,⟨⟨(R Z668 u69 69),Z4094,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1501,Z2463,Z3666⟩,⟨Z813,Z1634,(R u37 (R u21 Z2720 21) 37),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z819,Z1641,Z2767⟩,⟨⟨(R Z190 u100 100),(R Z3958 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1038,(R u101 Z1932 101),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z522,Z4029,Z522,Z522⟩,Z1203,(R u44 Z2243 44),Z3447⟩,⟨⟨Z680,(R Z4099 u126 126),Z680,Z680⟩,Z1511,(R Z2482 u108 108),Z3701⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,(R u37 (R u1 Z1677 1) 37),Z2829⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,Z1076,(R u101 Z1986 101),(R Z3232 u64 64)⟩,⟨⟨Z547,(R Z4046 u90 90),Z547,Z547⟩,Z1228,Z2349,Z3510⟩,⟨⟨Z735,Z4126,Z735,Z735⟩,Z1554,Z2607,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3924,(R u1 Z102 1),(R u1 Z102 1)⟩,Z946,Z1809,(R Z2884 u64 64)⟩,⟨⟨Z404,Z3992,Z404,Z404⟩,(R u21 Z1131 21),Z2030,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z592,(R Z4063 u126 126),Z592,Z592⟩,Z1341,Z2398,Z3570⟩,⟨⟨Z777,(R Z4142 u114 114),Z777,Z777⟩,Z1574,Z2650,Z3814⟩⟩,⟨⟨⟨Z150,Z3941,Z150,Z150⟩,Z989,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨Z476,(R Z4012 u124 124),Z476,Z476⟩,(R u85 Z1171 85),Z2183,Z3339⟩,⟨⟨(R Z643 u5 5),(R Z4080 u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1428,Z2424,Z3617⟩,⟨⟨Z798,(R Z4159 u126 126),Z798,Z798⟩,Z1601,Z2666,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,Z823,Z1647,Z2773⟩,⟨⟨Z262,Z3962,Z262,Z262⟩,(R u21 Z1044 21),(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨Z529,Z4033,Z529,Z529⟩,Z1216,(R u37 Z2281 37),Z3465⟩,⟨⟨Z688,(R Z4104 u100 100),Z688,Z688⟩,Z1515,(R Z2487 u108 108),Z3726⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3910 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1712,Z2840⟩,⟨⟨Z344,(R Z3979 u126 126),Z344,Z344⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R Z3236 u64 64)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1232,Z2359,Z3519⟩,⟨⟨Z747,(R Z4130 u124 124),Z747,Z747⟩,Z1559,Z2619,Z3778⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3928 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,Z959,(R Z1814 u100 100),Z2904⟩,⟨⟨(R u1 Z415 1),Z3998,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1142 21),Z2051,Z3318⟩,⟨⟨Z599,(R Z4067 u100 100),Z599,Z599⟩,(R Z1364 u28 28),Z2404,Z3577⟩,⟨⟨Z781,(R (R Z4146 u114 114) u126 126),Z781,Z781⟩,Z1584,Z2654,Z3824⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,(R Z1013 u28 28),(R u101 Z1896 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u106 Z492 106),Z4016,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1189,(R (R Z2218 u105 105) u108 108),Z3395⟩,⟨⟨Z650,Z4086,Z650,Z650⟩,Z1447,Z2428,Z3635⟩,⟨⟨Z806,(R Z4163 u126 126),Z806,Z806⟩,Z1608,(R (R (R Z2694 u100 100) u114 114) u124 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z842 1) 21),Z1654,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z287,Z3966,Z287,Z287⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z3178⟩,⟨⟨Z534,(R Z4037 u90 90),Z534,Z534⟩,Z1220,(R u101 Z2311 101),Z3491⟩,⟨⟨Z705,(R Z4108 u100 100),Z705,Z705⟩,Z1519,Z2548,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3916 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z932 u114 114),(R u106 Z1756 106),Z2856⟩,⟨⟨Z369,(R Z3983 u90 90),Z369,Z369⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R u57 Z1248 57),Z2370,Z3525⟩,⟨⟨Z760,Z4134,Z760,Z760⟩,Z1563,Z2639,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,(R u44 Z1827 44),Z2909⟩,⟨⟨(R u65 Z443 65),Z4003,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1156 85),(R Z2058 u100 100),Z3323⟩,⟨⟨(R Z614 u108 108),Z4072,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1384,Z2413,Z3593⟩,⟨⟨Z787,Z4150,Z787,Z787⟩,Z1588,Z2658,Z3828⟩⟩,⟨⟨⟨Z172,(R Z3949 u100 100),Z172,Z172⟩,Z1021,Z1905,(R u57 Z3003 57)⟩,⟨⟨(R u106 Z503 106),Z4020,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1194,(R u44 Z2228 44),Z3410⟩,⟨⟨Z657,Z4090,Z657,Z657⟩,(R u85 Z1481 85),Z2439,Z3661⟩,⟨⟨Z810,(R Z4167 u126 126),Z810,Z810⟩,(R Z1630 u64 64),(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z868 65) 85),Z1658,Z2814⟩,⟨⟨Z291,Z3971,Z291,Z291⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z543,(R (R Z4042 u90 90) u114 114),Z543,Z543⟩,Z1224,Z2332,Z3501⟩,⟨⟨Z722,(R (R Z4112 u100 100) u126 126),Z722,Z722⟩,Z1540,(R Z2563 u58 58),Z3759⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z941,Z1773,Z2863⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R u85 Z1110 85),Z2023,Z3298⟩,⟨⟨Z566,Z4059,Z566,Z566⟩,(R (R Z1311 u28 28) u58 58),Z2388,Z3564⟩,⟨⟨Z771,(R Z4138 u124 124),Z771,Z771⟩,Z1570,(R (R Z2646 u113 113) u123 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3937 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z983,(R u37 Z1879 37),(R u57 Z2920 57)⟩,⟨⟨Z462,Z4008,Z462,Z462⟩,(R u85 Z1167 85),(R Z2086 u42 42),Z3331⟩,⟨⟨Z618,(R Z4076 u124 124),Z618,Z618⟩,(R (R Z1391 u89 89) u123 123),Z2417,Z3610⟩,⟨⟨Z793,Z4155,Z793,Z793⟩,Z1596,Z2662,Z3833⟩⟩,⟨⟨⟨Z179,Z3954,Z179,Z179⟩,Z1033,(R u37 Z1911 37),(R u57 Z3013 57)⟩,⟨⟨Z515,Z4025,Z515,Z515⟩,Z1199,(R u44 Z2233 44),Z3433⟩,⟨⟨(R Z669 u69 69),Z4095,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1504,Z2470,Z3668⟩,⟨Z814,Z1636,(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
