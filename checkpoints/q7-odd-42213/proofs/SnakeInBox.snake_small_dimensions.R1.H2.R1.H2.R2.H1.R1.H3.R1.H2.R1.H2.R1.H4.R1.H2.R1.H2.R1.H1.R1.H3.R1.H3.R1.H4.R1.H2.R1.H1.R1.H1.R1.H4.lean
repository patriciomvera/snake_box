import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2742546 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309887) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 15302418532) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 1843297)) (node (node (lf 84122371432583) (lf 3244399) (lf 84122371432583) (lf 84122371432583)) (lf 89464347826477860678582280) (lf 56630687948871) (lf 128108474212521)) (node (node (lf 15944596496389) (lf 10201530392) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 1695823) (lf 958515)) (node (node (lf 102815008792731) (lf 16107462768) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 52232775721031) (lf 3490055))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 13422608456) (lf 123708011454609) (lf 123708011454609)) (lf 12819325087) (lf 123709957996704)) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 99135754527527676485877768) (lf 68727060930637)) (node (node (lf 99516339626117) (lf 10469859356) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 14966972559) (lf 8120901689)) (node (node (lf 85837127663781805736230924) (lf 15771959336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524816023577) (lf 66526426882073) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 55528088969221) (lf 15033262176) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305118384) (lf 129757741613220)) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 647235) (lf 9298226494919463764140)) (node (node (lf 47832446984199) (lf 125354929586206) (lf 47832446984199) (lf 47832446984199)) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 16980345020)) (node (node (lf 52231030431771) (lf 138550545711156) (lf 52231030431771) (lf 52231030431771)) (lf 12819341499) (lf 53332555702301) (lf 3424553))) (node (node (node (lf 7305658333200028598407) (lf 3391845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 16107044971) (lf 30239724216359) (lf 30239724216359)) (lf 11953940561512599404548) (lf 62129454243881)) (node (node (lf 7674638256168252850316) (lf 10200834072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 5436448781) (lf 7583965233)) (node (node (lf 88520954929289) (lf 1335363) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 132505178546321) (lf 1729450434148171840)) (node (node (lf 35736342749213) (lf 109964048269376) (lf 35736342749213) (lf 35736342749213)) (lf 68723570745373) (lf 16980353181) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 1925187) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 6510338081)) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (lf 128104447402149) (lf 113263121064130) (lf 128108407095464)) (node (node (lf 10182728842672787832836) (lf 10940022812) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622121) (lf 7449731143) (lf 811091)) (node (node (lf 102815008776339) (lf 16912769148) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 47834326425623) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 13422755912) (lf 1335331) (lf 1335331)) (lf 4362592305) (lf 1876069)) (node (node (lf 42333143965709) (lf 3342715) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 128106595147913) (lf 110016382146554406048989228)) (node (node (lf 6641530511650192507012) (lf 138548935098396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607919) (lf 53331750412361) (lf 8255135803)) (node (node (lf 103914386186381) (lf 12080037940) (lf 103914386186381) (lf 103914386186381)) (lf 101716973658265) (lf 66526426767385) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 869298094524989600) (lf 61029808136231)) (node (node (lf 113811198713999) (lf 9664225296) (lf 113811198713999) (lf 113811198713999)) (lf 7315234853) (lf 1679555) (lf 13503521126143666798638)) (node (node (lf 83573018345606) (lf 10604183582) (lf 83573018345606) (lf 83573018345606)) (lf 3959873587) (lf 114912858284177) (lf 8389599345)) (node (node (lf 105014166282395) (lf 13422362678) (lf 105014166282395) (lf 105014166282395)) (lf 1548349) (lf 139103322218715) (lf 3162411))) (node (node (node (lf 22541666164743) (lf 3359079) (lf 22541666164743) (lf 22541666164743)) (node (lf 56627600613383) (lf 16912449643) (lf 56627600613383) (lf 56627600613383)) (lf 13490495621) (lf 66528037642341)) (node (node (lf 1543675923) (lf 10200989720) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 7315628109) (lf 132507192107185)) (node (node (lf 101715631349897) (lf 704547) (lf 101715631349897) (lf 101715631349897)) (lf 103366241058964) (lf 8855446076609906966672) (lf 3227907)) (node (node (lf 53328528793625) (lf 12885737536) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 53332690001999) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 16107724912) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148511) (lf 123710025212113)) (node (node (lf 110510650499205) (lf 3539315) (lf 110510650499205) (lf 110510650499205)) (lf 101716168319113) (lf 44535120453701) (lf 876643)) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 100949364644900102929432590) (lf 8389599349)) (node (node (lf 981886983952629915) (lf 11274838056) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136281) (lf 12617969311018801217558) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 835670) (lf 811043) (lf 811043)) (lf 106115691421857) (lf 107598678076773038304034852)) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (lf 1433763) (lf 128107132035209) (lf 132507057823917)) (node (node (lf 30238650343447) (lf 98966650126366) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 62127843418185) (lf 8389615709)) (node (node (lf 121508719730837) (lf 109963242962996) (lf 121508719730837) (lf 121508719730837)) (lf 105565532782744) (lf 104576584825608357357961242) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 131956697071716) (lf 99517145063557) (lf 99517145063557)) (lf 680003) (lf 13208364209916567142438)) (node (node (lf 9346855575561) (lf 123154966773776) (lf 9346855575561) (lf 9346855575561)) (lf 12685025453) (lf 1794255) (lf 16040714415)) (node (node (lf 84626873552489231146975240) (lf 12080021539) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538661720085) (lf 123709085556937) (lf 8389533761)) (node (node (lf 7010483411371519295630) (lf 835638) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570860061) (lf 15101305037) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 3506535) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811084653856798556166) (lf 16912449656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15369543813) (lf 66527500738601)) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (lf 7449468943) (lf 15906513101) (lf 1085498367919587536)) (node (node (lf 828750302635278472) (lf 15301640227) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638307581975) (lf 14832672917) (lf 3326211)) (node (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 15101321435) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 16913031292) (lf 123708011454621) (lf 123708011454621)) (lf 12953575611) (lf 123709958095056)) (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (lf 6789194545579406164104) (lf 99135754527527676485877828) (lf 1941613)) (node (node (lf 10537345173) (lf 10469687324) (lf 10537345173) (lf 10537345173)) (lf 62125695639569) (lf 14027448463) (lf 8389566517)) (node (node (lf 33537051025429) (lf 123156577386536) (lf 33537051025429) (lf 33537051025429)) (lf 31339638497305) (lf 66526963769431) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 983126) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171377) (lf 130307497435301)) (node (node (lf 25840603766799) (lf 3342721) (lf 25840603766799) (lf 25840603766799)) (lf 1925307) (lf 1044945627757707400) (lf 139104127590605)) (node (node (lf 47832447000599) (lf 13087522846) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 62128917192777) (lf 114852565098911132447113276)) (node (node (lf 8117414157133615939732) (lf 12080431156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341787) (lf 122060556427418) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 1925222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 57731273498697)) (node (node (lf 114910844559501) (lf 9664659472) (lf 114910844559501) (lf 114910844559501)) (lf 11611185293) (lf 1053962173398220994) (lf 7584211025)) (node (node (lf 84628054252200188107210760) (lf 12885426211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93091568007182266614972436) (lf 123709085556881) (lf 8120967233)) (node (node (lf 8191210140627843072142) (lf 983094) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311901) (lf 123709890863261) (lf 3440943))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 56630151028807) (lf 62129453998121)) (node (node (lf 1220629) (lf 10201382936) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 15906611405) (lf 1085498367650955440)) (node (node (lf 32437673631771) (lf 1925155) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 14765555860) (lf 3522821)) (node (node (lf 35736342700049) (lf 1597526) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472861) (lf 15101321375) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 835651) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 6510338141)) (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (lf 89464347826477860678565896) (lf 56630687883271) (lf 132506789159081)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 5436465223) (lf 1007715)) (node (node (lf 120407194837147) (lf 983075) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 48934106488855) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 13422649416) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12819226783) (lf 123709823778976)) (node (node (lf 7379454313395251101828) (lf 3195259) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 99135754527527676485861384) (lf 68727060930605)) (node (node (lf 10537312389) (lf 15771861020) (lf 10537312389) (lf 10537312389)) (lf 97318524493969) (lf 16040714383) (lf 13872496542763149099064)) (node (node (lf 88521223397525) (lf 131952670539816) (lf 88521223397525) (lf 88521223397525)) (lf 66524279021593) (lf 66526963769417) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 869299194305118368) (lf 1062977070777794724)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 3288702989) (lf 745539) (lf 1957999)) (node (node (lf 87421443301523) (lf 10604036126) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 101553901350691461298487312) (lf 139104060407996)) (node (node (lf 86440483642843358226989070) (lf 12885426230) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12685107355) (lf 68725987057693) (lf 3457321))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 16108052592) (lf 56628003282983) (lf 56628003282983)) (lf 13758963909) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 10939990040) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 6241755205) (lf 111225344864161882050265136)) (node (node (lf 101715631349911) (lf 1597603) (lf 101715631349911) (lf 101715631349911)) (lf 103366442524836) (lf 132506252353681) (lf 3162371)) (node (node (lf 53328528793629) (lf 12885606464) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 1597547) (lf 106113677910161) (lf 106113677910161)) (lf 35738356244535) (lf 6510321753)) (node (node (lf 110512261111943) (lf 3539313) (lf 110512261111943) (lf 110512261111943)) (lf 101716705222821) (lf 109964519030918) (lf 1925227)) (node (node (lf 10182836931262867980292) (lf 92369446043676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737416622097) (lf 5302181903) (lf 811059)) (node (node (lf 120409073901723) (lf 98967321215016) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 52232641372183) (lf 3358995))) (node (node (node (lf 78582687194285503361908741) (lf 3195211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (lf 96716463925156082222497824) (lf 107598678076773038304280644)) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 1417379) (lf 128107132035269) (lf 110016824881924623630434348)) (node (node (lf 1237015) (lf 10603487262) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 44535523123217) (lf 13946297033705294348346)) (node (node (lf 121508719730843) (lf 105565196386356) (lf 121508719730843) (lf 121508719730843)) (lf 106115288604825) (lf 1794139) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 15301656676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 13208364209916567371846)) (node (node (lf 927828394321764486) (lf 13087408144) (lf 927828394321764486) (lf 927828394321764486)) (lf 7315365933) (lf 1794253) (lf 16175194319)) (node (node (lf 86871620378758) (lf 138549069316126) (lf 86871620378758) (lf 86871620378758)) (lf 3691405331) (lf 132506252353743) (lf 8389599329)) (node (node (lf 105014166282391) (lf 704566) (lf 105014166282391) (lf 105014166282391)) (lf 35738222026781) (lf 123709890977949) (lf 3195179))) (node (node (node (lf 40133852209159) (lf 3408231) (lf 40133852209159) (lf 40133852209159)) (node (lf 56628540203047) (lf 16913358972) (lf 56628540203047) (lf 56628540203047)) (lf 125907571875973) (lf 62129454227529)) (node (node (lf 1812111379) (lf 105563317338136) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 100344827939109294114897932) (lf 132507191877809)) (node (node (lf 720660063086346376) (lf 1335382) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 6107619411) (lf 3252619)) (node (node (lf 53330676293663) (lf 15772155968) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 53332690001951) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 123705863938201) (lf 983107) (lf 123705863938201) (lf 123705863938201)) (lf 34638307647519) (lf 123710025212065)) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 40136939708425) (lf 1007723)) (node (node (lf 10537312403) (lf 10469531676) (lf 10537312403) (lf 10537312403)) (lf 35737416605713) (lf 14027448519) (lf 8121131109)) (node (node (lf 981886983818403986) (lf 13087604776) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542185) (lf 12617996333166656798742) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 876630) (lf 1351843) (lf 1351843)) (lf 106115691389105) (lf 130307766132933)) (node (node (lf 918828891648401540) (lf 3178881) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 1044949476249747652) (lf 139104396091597)) (node (node (lf 47830836387863) (lf 10603642910) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 44535388905489) (lf 8389615677)) (node (node (lf 121508719730829) (lf 12080300084) (lf 121508719730829) (lf 121508719730829)) (lf 1531963) (lf 14967087323) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 15301804132) (lf 125906229469349) (lf 125906229469349)) (lf 811075) (lf 1908841)) (node (node (lf 82209907429036952849072136) (lf 9664512016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 1925327) (lf 1080995317913600174)) (node (node (lf 84628054144109948558278664) (lf 12080930868) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93089501971846011145191444) (lf 132505178579145) (lf 8389402689)) (node (node (lf 8191075032088930599054) (lf 876598) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221977629) (lf 16980386013) (lf 3326251))) (node (node (node (lf 40134925950981) (lf 3539303) (lf 40134925950981) (lf 40134925950981)) (lf 96218610196615) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 10403094675) (lf 10201251864) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122137102) (lf 14832738501) (lf 1085498367919587504)) (node (node (lf 828750302635262088) (lf 15302156388) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947558) (lf 1802436) (lf 3350935)) (node (node (lf 35736342732817) (lf 13422362691) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 123710025195679) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677861009) (lf 13422477384) (lf 106113677861009) (lf 106113677861009)) (lf 106115691307167) (lf 1013431976714698912)) (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123428) (lf 99135164195684672269221896) (lf 68727060930661)) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446929) (lf 14966972615) (lf 7852564533)) (node (node (lf 85835946946058649289785356) (lf 125355600674856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524279119913) (lf 53332287348761) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 16912449622) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171361) (lf 129757943210180)) (node (node (lf 43432789811215) (lf 83572547584016) (lf 43432789811215) (lf 43432789811215)) (lf 1053944579064430754) (lf 1044949476249747592) (lf 139104127590573)) (node (node (lf 47830836371475) (lf 109961766567966) (lf 47830836371475) (lf 47830836371475)) (lf 132503030800529) (lf 53331750363153) (lf 139104127525053)) (node (node (lf 8117414157133615939724) (lf 15772057652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8254906427) (lf 1810525) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 16107044966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505183301) (lf 57731273498665)) (node (node (lf 6493974569610265067656) (lf 138548129792016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 1679437) (lf 7584210993)) (node (node (lf 84628054252200188107194376) (lf 12886237248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93091568025196665124454420) (lf 132505178579089) (lf 7584096321)) (node (node (lf 1318945) (lf 16912449590) (lf 1318945) (lf 1318945)) (lf 33538661785629) (lf 139103322218653) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 15944596496403) (lf 10201423896) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 50029859676187) (lf 1335403) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 14765555860) (lf 3547567)) (node (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 103915996946589) (lf 14967070879) (lf 3162431))))) (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (node (lf 88521357598865) (lf 1597542) (lf 88521357598865) (lf 88521357598865)) (lf 9298023808194401632412) (lf 6510338137)) (node (node (lf 110510650499207) (lf 3309935) (lf 110510650499207) (lf 110510650499207)) (lf 97318121824421) (lf 98531217785703672605851654) (lf 131957033566408)) (node (node (lf 29138736029701) (lf 86871887822876) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 6376005711) (lf 1007699)) (node (node (lf 102814874558611) (lf 1335416) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 52232641470535) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3490121) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 15772221512) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864796144299262110) (lf 6913040483)) (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 128106595147973) (lf 68726792429645)) (node (node (lf 12147990677) (lf 131951865233436) (lf 12147990677) (lf 12147990677)) (lf 132503030849705) (lf 8781650092566125265038) (lf 8389615707)) (node (node (lf 103914654638235) (lf 11275272232) (lf 103914654638235) (lf 103914654638235)) (lf 106115288703145) (lf 53332287234073) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3473751) (lf 2617368583) (lf 2617368583)) (node (lf 55528357404677) (lf 131956428636256) (lf 55528357404677) (lf 55528357404677)) (lf 869299194305052832) (lf 57731273252903)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 12175328519692063703106) (lf 62129856897103)) (node (node (lf 87421443301511) (lf 15771877406) (lf 87421443301511) (lf 87421443301511)) (lf 3959857203) (lf 123709085573321) (lf 16040845503)) (node (node (lf 86441664369572614550798358) (lf 548918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325083) (lf 68725718491165) (lf 3506473))) (node (node (node (lf 13745036271623) (lf 3457381) (lf 13745036271623) (lf 13745036271623)) (node (lf 30239321546759) (lf 983147) (lf 30239321546759) (lf 30239321546759)) (lf 125907840344261) (lf 66527500754985)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 7315497029) (lf 132507192107241)) (node (node (lf 88520954912905) (lf 13422362659) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 18144022437905) (lf 123158187999296) (lf 18144022437905) (lf 18144022437905)) (lf 106115557187741) (lf 1826911) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 1925315) (lf 123705863954577) (lf 123705863954577)) (lf 35738356211759) (lf 6510288929)) (node (node (lf 84122371432581) (lf 3359091) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 113263053914246) (lf 893035)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688721) (lf 7449862223) (lf 679987)) (node (node (lf 837756402579759250) (lf 11274731560) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 12617996333166656897094) (lf 3473683))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 15033172054) (lf 319523) (lf 319523)) (lf 106115691421881) (lf 107598678076773038304280612)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 114912455598217) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 10940039198) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 62127843434513) (lf 2072701)) (node (node (lf 103914654638229) (lf 12080144436) (lf 103914654638229) (lf 103914654638229)) (lf 105565532881064) (lf 6376087635) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 565315) (lf 13208364209916567371814)) (node (node (lf 927837191354310790) (lf 109960827043856) (lf 927837191354310790) (lf 927837191354310790)) (lf 90673421238059478307602444) (lf 1925325) (lf 16175194287)) (node (node (lf 86871553228934) (lf 11274616867) (lf 86871553228934) (lf 86871553228934)) (lf 1482805) (lf 123709085573265) (lf 8389599297)) (node (node (lf 105014166282383) (lf 15033172022) (lf 105014166282383) (lf 105014166282383)) (lf 33539064504349) (lf 16980353243) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3424615) (lf 13745036271621) (lf 13745036271621)) (node (lf 56628540137479) (lf 16107110512) (lf 56628540137479) (lf 56628540137479)) (lf 15369609413) (lf 62129454227497)) (node (node (lf 5570207763) (lf 10201096216) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 14027432133) (lf 132507057856689)) (node (node (lf 828750302635278484) (lf 15033172003) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339772698647) (lf 5839151123) (lf 3260675)) (node (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021021) (lf 52232909938719) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 1597560) (lf 106113677893777) (lf 106113677893777)) (lf 11732417495893935505438) (lf 123710025113761)) (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289417) (lf 48933703852101) (lf 1941739)) (node (node (lf 12147925139) (lf 13087506460) (lf 12147925139) (lf 12147925139)) (lf 35737416572945) (lf 14966989007) (lf 8121131061)) (node (node (lf 981886983952621714) (lf 109962437656616) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542169) (lf 12617996332616565440534) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3440973) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 1925206) (lf 1368227) (lf 1368227)) (lf 106115691389089) (lf 130307766132901)) (node (node (lf 918828892453707908) (lf 3211649) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 936859236700815496) (lf 139104396091565)) (node (node (lf 30238247673863) (lf 105563719991326) (lf 30238247673863) (lf 30238247673863)) (lf 132503030833297) (lf 53331750395921) (lf 8389500989)) (node (node (lf 6936696433977169445004) (lf 123157382692916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4228358203) (lf 14832853147) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 1614019) (lf 62129454243941)) (node (node (lf 82209907429036952849055752) (lf 15771762704) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906250925) (lf 1794243) (lf 1974385)) (node (node (lf 84628054252200188107210772) (lf 442403) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93091568025198314593337380) (lf 114912724066449) (lf 8121098337)) (node (node (lf 8191210140627843104918) (lf 1925174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 15101304989) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (lf 95668720124038) (lf 1630279) (lf 66528037642313)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 835619) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 1802388) (lf 3482023)) (node (node (lf 53328528777233) (lf 13423370312) (lf 53328528777233) (lf 53328528777233)) (lf 106115557073053) (lf 15101321423) (lf 3359035)))) (node (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (lf 12953575599) (lf 123709958095008)) (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 99135754491495030974873608) (lf 62129722662989)) (node (node (lf 10268876933) (lf 125354795368476) (lf 10268876933) (lf 10268876933)) (lf 91882494582086001678942224) (lf 16040714439) (lf 8121032793)) (node (node (lf 85837127663781805736280084) (lf 11275124776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 66526426882121) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 29139809902597) (lf 125359358771296) (lf 29139809902597) (lf 29139809902597)) (lf 106115557105825) (lf 129757943210148)) (node (node (lf 9961593105863934074886) (lf 85771570872336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417261) (lf 1044949476249731208) (lf 8855504637150434525356)) (node (node (lf 47832446984211) (lf 10603905054) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 62127843385361) (lf 16980476124)) (node (node (lf 8117414157133615890572) (lf 131953475846196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8254873627) (lf 68725718605853) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 983142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530236715013) (lf 66528037642343)) (node (node (lf 7674566190327676371080) (lf 85772107743256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992653) (lf 5436448837) (lf 7584194665)) (node (node (lf 88520954929301) (lf 548899) (lf 88520954929301) (lf 88520954929301)) (lf 93091568025198314593222676) (lf 132506252353737) (lf 1729450434685173824)) (node (node (lf 18144022470681) (lf 12885450816) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810925) (lf 16980353229) (lf 3309873))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89464347826477860678582308) (lf 47833655336967) (lf 132506789388489)) (node (node (lf 29138736029715) (lf 15771828248) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 15906480269) (lf 958563)) (node (node (lf 10404369013426501156891) (lf 1925283) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515577) (lf 52232775721043) (lf 3383707)) (node (node (lf 53330676293657) (lf 15033983072) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971885) (lf 14966972575) (lf 3211583))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910169) (lf 876611) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 6510338129)) (node (node (lf 92919001325703) (lf 3342703) (lf 92919001325703) (lf 92919001325703)) (lf 92919941079177) (lf 113812943986823) (lf 131957033566376)) (node (node (lf 29139004465157) (lf 10469269532) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 7449747535) (lf 1007667)) (node (node (lf 120407060603027) (lf 16912449571) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 52232641470487) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3539273) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 131954818023496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 106993846205060452603936802)) (node (node (lf 24740957921293) (lf 3277179) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 114912455614601) (lf 68726792429613)) (node (node (lf 12147925125) (lf 10469965852) (lf 12147925125) (lf 12147925125)) (lf 106114751783057) (lf 1712209) (lf 8389615675)) (node (node (lf 103914386186389) (lf 138549740404776) (lf 103914386186389) (lf 103914386186389)) (lf 106115288703129) (lf 66526963769369) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (node (lf 55528894275589) (lf 15033368672) (lf 55528894275589) (lf 55528894275589)) (lf 869299194036617376) (lf 56631493189671)) (node (node (lf 113810124972175) (lf 9664118800) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 1695949) (lf 62129856897071)) (node (node (lf 86871620378770) (lf 131951999451166) (lf 86871620378770) (lf 86871620378770)) (lf 3557187603) (lf 132505178595529) (lf 15973728446)) (node (node (lf 86441664369572614550765582) (lf 1597494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 104466222637210) (lf 15101305051) (lf 3522857))) (node (node (node (lf 40133315338247) (lf 3539301) (lf 40133315338247) (lf 40133315338247)) (node (lf 56628540153895) (lf 1925240) (lf 56628540153895) (lf 56628540153895)) (lf 15369576645) (lf 57731273269289)) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 5167947789) (lf 132507192107217)) (node (node (lf 101715631349909) (lf 13423108168) (lf 101715631349909) (lf 101715631349909)) (lf 101167217803412) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 53332690034775) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 16107044931) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211743) (lf 106389051217826615441096736)) (node (node (lf 92918464454789) (lf 3391859) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289445) (lf 1646665) (lf 909419)) (node (node (lf 10268876947) (lf 10469425180) (lf 10268876947) (lf 10268876947)) (lf 35737416605737) (lf 7449731087) (lf 13651140117477859147826)) (node (node (lf 981871590655615122) (lf 105564391079976) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 12617996333166656897046) (lf 3490067))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 15301640278) (lf 417827) (lf 417827)) (lf 106115691421873) (lf 107598678058756990325784612)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 1925293) (lf 128106595131529) (lf 132507057823949)) (node (node (lf 47830433718291) (lf 92369580261406) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 53331750395977) (lf 8389615725)) (node (node (lf 121506840682645) (lf 13087703092) (lf 121506840682645) (lf 121506840682645)) (lf 101716906541208) (lf 6376087579) (lf 3195173))) (node (node (node (lf 79187223900077411688054791) (lf 3318163) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 581699) (lf 13208337187768711561254)) (node (node (lf 1187857) (lf 9664380944) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 1695939) (lf 132507191861423)) (node (node (lf 1253401) (lf 11275624488) (lf 1253401) (lf 1253401)) (lf 31339638464533) (lf 132505178595473) (lf 8389533793)) (node (node (lf 122608365592727) (lf 15301640246) (lf 122608365592727) (lf 122608365592727)) (lf 68723570860085) (lf 14832853149) (lf 3260715))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13758931077) (lf 66527500738633)) (node (node (lf 82814444134824463330082835) (lf 13087473688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 14832771277) (lf 132507057660081)) (node (node (lf 828746454143238280) (lf 15033720928) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638307680295) (lf 6107586579) (lf 3293443)) (node (node (lf 35736342732825) (lf 12885884992) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 52232641437727) (lf 3473719)))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 16912449603) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405471) (lf 123709890896033)) (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160329) (lf 44535120437257) (lf 1958123)) (node (node (lf 99516339658901) (lf 109961632350236) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 16040730831) (lf 8389566565)) (node (node (lf 1286173) (lf 11274993704) (lf 1286173) (lf 1286173)) (lf 66524816023605) (lf 53332287348809) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3539277) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 16107044950) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 128108474179749)) (node (node (lf 17043571204103) (lf 3309953) (lf 17043571204103) (lf 17043571204103)) (lf 1532067) (lf 8560226109437932765320) (lf 132507057627309)) (node (node (lf 47830433718279) (lf 10603749406) (lf 47830433718279) (lf 47830433718279)) (lf 106114751733905) (lf 62127843418129) (lf 8389369917)) (node (node (lf 8117288054694580748428) (lf 125356405981236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094124083) (lf 14967070875) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 876646) (lf 125906229436549) (lf 125906229436549)) (lf 1630403) (lf 66527500755045)) (node (node (lf 97316510998665) (lf 131951059927056) (lf 97316510998665) (lf 97316510998665)) (lf 12684992677) (lf 1925339) (lf 7584211053)) (node (node (lf 84628054252196339615170568) (lf 1335350) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93091568025198314593337364) (lf 132506252353741) (lf 8121098305)) (node (node (lf 8191210140627843104910) (lf 16107044918) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221912093) (lf 139103322218701) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 47834058006599) (lf 66528037642281)) (node (node (lf 84672462880915) (lf 125354526933016) (lf 84672462880915) (lf 84672462880915)) (lf 11879702671) (lf 13758931085) (lf 1085498367919390896)) (node (node (lf 17044376608787) (lf 1335398) (lf 17044376608787) (lf 17044376608787)) (lf 11437233557518980268054) (lf 1605780) (lf 3514795)) (node (node (lf 53330676293661) (lf 704579) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 123710025097375) (lf 3391803)))) (node (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 125357748158536) (lf 123708011454617) (lf 123708011454617)) (lf 12953575583) (lf 1013431976714698912)) (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 99135754527523827993837576) (lf 62129722662957)) (node (node (lf 12147957909) (lf 10469818396) (lf 12147957909) (lf 12147957909)) (lf 91882494649641645491191824) (lf 16040845519) (lf 8121032761)) (node (node (lf 85837127663781805736280076) (lf 11275165736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023593) (lf 48934106505241) (lf 3293467))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 15033221216) (lf 55528894308389) (lf 55528894308389)) (lf 7121298999747529801888) (lf 127558718357668)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 3288703013) (lf 630851) (lf 9298240007368015970476)) (node (node (lf 47832447049751) (lf 123155906297886) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 62128917192721) (lf 16980476092)) (node (node (lf 1302559) (lf 12080578612) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 16912449638) (lf 1368103) (lf 1368103)) (lf 11953832472922519257092) (lf 62129454243913)) (node (node (lf 7674638247921714299016) (lf 86871619387416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 7315529805) (lf 7584194609)) (node (node (lf 84122774184073) (lf 1597475) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447573) (lf 123709085524113) (lf 1729450434685042752)) (node (node (lf 18144022470673) (lf 13087801408) (lf 18144022470673) (lf 18144022470673)) (lf 68723570810909) (lf 14832738461) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347826474012186542088) (lf 56629748359175) (lf 132506789388457)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 8707854109071898083468) (lf 958547)) (node (node (lf 87421711769747) (lf 16107044899) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 48934106587207) (lf 3457287)) (node (node (lf 88521357631633) (lf 15301640259) (lf 88521357631633) (lf 88521357631633)) (lf 139100905971869) (lf 1008928926708908190) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2632349c6930e55 0x1632395c39f0716 0x249a539c47b0b2e 0x9441b54a758bc2) (w 0x107415d4a778242 0x22bc4304a798832 0x1df4420859290c3 0x166c53dc1590f2a)) (q (w 0x13dc0594a7d8bd6 0x17ac2cd859294ff 0x2a0e1d383649503 0x22c44204a8587e2) (w 0x164c543c81d1083 0x2a2623d8667093e 0x2a2e327870b06ed 0x1dd43bb886f0fe2))) (q (q (w 0x99c2c98845108e 0x1faa3bac47b0cce 0xdd43ca8a8d9162 0x22b2547c34302aa) (w 0x30c06f48ad915e 0x1d1a548c4d9016a 0xec2394a93884a 0x1cf42b985750d5a)) (q (w 0x68c079818c952b 0x6f41e181948347 0x21043ca4a97836e 0x163a54dc58f1533) (w 0xd0c1ba4a9d8e1a 0x1642550c13f153f 0x11a42bb4aa3827e 0x40c1ab4aa5824e)))) (q (q (q (w 0x1bfc1ca83d3154f 0x4cc5404aa98e1a 0x2aae39e89029503 0x26f44e086ad136d) (w 0x2abe35688f6955b 0x29244f8820f1295 0xea41d3898e9563 0x105c20d82ba9567)) (q (w 0x106e1038170882f 0x1e8255ac6250c95 0x47c2ba47a1915e 0x252410789ee956f) (w 0x22bc4034ab9948e 0x2af636683049577 0x279c55fc6ad0e79 0x2aaa560c9f113da))) (q (q (w 0x2aae48188ff155e 0x2abe4f783ab1349 0x2b0e10f8207127d 0x742562c55d0c31) (w 0xfcc3a041d1883e 0x1df4446870e958f 0x2b262fc861c911b 0x1f8a565c3a91349)) (q (w 0x222442247e39132 0x2a343ef4acd90de 0x2b4623384b8959f 0x2632569c6810c75) (w 0x2b5647489c30756 0x215a56bc38506b1 0x2aec3f0485790b2 0x240255dc3530856))))) (q (q (q (q (w 0x81c0e84ad9955e 0x23941d288ea83a3 0x118c2b94adb9566 0x2b2e56589be95bb) (w 0x9341298a4f0575 0x195c51e4adf8466 0x2b8e546880495c3 0x1c0440487e306b9)) (q (w 0xaea3f1cabb0856 0x118c2bd4abb865a 0x2b9e19c844895cb 0x188a574c7eb06e5) (w 0xd0c56b4aeb8aba 0xd74380835295af 0xd7608f89a886a7 0x1e8a576c11f137d))) (q (q (w 0x47c4e047778eee 0x26ac1d5898a8f47 0x47c4de4ab39566 0x1f44427882e95df) (w 0xaea578c2a7098a 0xf9c1fb86970d9a 0x2bd608a836495e7 0x110257bc1150035)) (q (w 0x9341b54af98672 0x2bf636686f295f7 0x2bfe103841f088d 0x1f4e15387730fa5) (w 0x2c063f088af112d 0x1102581c41f03b1 0x2c161f9824d14f2 0x1d02583c70b0c5d)))) (q (q (q (w 0x17842ba43ff87fe 0x12e427684ba9613 0x2c3616782ba9617 0x6a587c8af0fc1) (w 0x15ea588c985142a 0x17841ff4b138226 0x26d410f89aa962b 0x28b410f89e2962f)) (q (w 0x84c10889e49633 0x8cc11a829e9637 0x2c7e34c8742963b 0x2c8610485d30c39) (w 0x217c591c8b110d1 0x1bca593c64f164b 0x1f441534b298d5a 0x2cae2e987408fa3))) (q (q (w 0x2cb610485f90c41 0xffa597c5b50c39 0x13d437843ff8bb6 0x61e0c385b89663) (w 0x2c0a599c75711fd 0x5ca581c20f0bf2 0x6a59ac211022e 0x164a49cc92d1272)) (q (w 0xce41504b378b32 0x49c57b4b398d06 0x2cee2ef8ae495ef 0x2cf63f088af0f7d) (w 0x2cfe3e088991011 0x1fcc2ca877b1091 0x2d0e233863e9683 0x2154410c8991041)))))) (q (q (q (q (q (w 0x1f344498768968b 0xb6c35f4b47800e 0xaea35fc63b0c7e 0x22643e04b4987fa) (w 0x2d261f58b488f83 0x18ea5a5c34306a9 0xd0c1b94b4d8d72 0xaea5a8c37f169f)) (q (w 0x1dc21f6c3ed0802 0x216442344018ee6 0x9f23b9c7f10ee3 0xf242224847847e) (w 0x1be416a86f096a7 0x2d5e37886c116ab 0x164c3b9c77306ed 0x29f25acc1390686))) (q (q (w 0x21644124a7d8266 0x1e763bd879c904b 0x112422383f5082d 0x1da40034b5b8402) (w 0x1df457447698ed6 0x2ba62b286f08ed7 0x1bcc37c84f10d81 0x2d7e03a815896bb)) (q (w 0x1fca3e3c77b0f8d 0x6040dd47f38ef6 0x1dee3bd87e88377 0xa9a3f4cb47054d) (w 0x1ec24f47cd8f9a 0x2d860ed815a968f 0xaea416c82d0989 0xfa415d4b6387c6)))) (q (q (q (w 0x60c2dc43e987f6 0x1e5a1fdc5fb0307 0xd923f0c7e1115e 0x22244114b6585ae) (w 0x1a5b3c7991047 0x1f7a3b1c7650ec6 0x22243e147659082 0x16425b4c7990f87)) (q (w 0x4e41a18b6b8ee6 0x2dbe09a815896db 0x29f25b8c20b087d 0x3e40aa4a7d83d2) (w 0x2dd6207837896e7 0xd625bbc1331265 0xd0c1bb4b798fc2 0x2df6031815896f7))) (q (q (w 0x126a5bfc5bb0ae9 0x12f25c0c57908b2 0x11c431f4b8388c6 0x2e1e3868590970b) (w 0x1df63be87eb06ed 0x3825c4c17f0371 0x2d9c0ac4b8b815a 0x2e3e45887bc971b)) (q (w 0x2740b947eb8fd6 0x2d8e1f78b629723 0xd5a5c9c2d70809 0xe0c5ac4b95959e) (w 0x2e5e22c857a96b3 0x18b25ccc7c704f9 0x2e761ac8b9b8e16 0x2e7e37c84f10de5))))) (q (q (q (q (w 0x192a5d0c2cf04b5 0x2d8a5d1c5910e12 0x2e962238443064e 0x110c224833114f1) (w 0x2ea629e84a0974f 0x38a5d5c0f902a5 0x157437b4bad818a 0x2ec62af84b4975f)) (q (w 0x2ece0bc817b15e1 0xdaa5dac0ad0379 0x15d25dbc449059e 0x29ac5b14bb98b8e) (w 0xfd415d4bbb87e6 0x116432043e587ca 0x20464528810977b 0x2efe156825b06c5))) (q (q (w 0x54a5e0c2190891 0x27625e1c4a116ce 0x15da5e2c38d0746 0x261457b8bc788ce) (w 0x2f26384864e95ef 0xd9a5e5c05302e1 0x2f3608d81730062 0x111a5e7c11f02d9)) (q (w 0x1b5c39c4bd18652 0x2f5608f836697a7 0x175c5ebc5510c45 0x218e44c886297b3) (w 0x110c2248333082d 0x21be444886e97b7 0x188a5eec54b0c41 0x2e3c4344bdf8bb2)))) (q (q (q (w 0x2e3e05c8bb290d3 0x5dc05b80b90fd1 0x77c0e281c702f2 0x2196444886497c3) (w 0x2f8e0b8802f02d9 0x2e4a5f2c0330aed 0x2e4e1b383650782 0x11225f3c11f06c9)) (q (w 0x107453c8b630662 0x16425f4c221174a 0x210444a4beb9792 0xf1a5f7c59317db) (w 0x174c3a14bf18302 0x2fd622c862e97e7 0x2fde017803106d5 0x6e25fcc3c70575))) (q (q (w 0xe3c4744bfb8302 0x2f2a5e2cbc51202 0x19945104bcb80b6 0x87c0b64bfd8cf6) (w 0x3006356873e97ff 0x289a601c73f14d5 0x2752602ca3708f6 0xdaa603ca67071e)) (q (w 0xbd45864c0981f2 0x2ede1f78bb6961b 0x18dc605c11f0aed 0xd9c5e6825a981b) (w 0x87c08f8172981f 0x2e865d0836a9823 0x3042609c53d0945 0x17e43a34c1586fa))))))) (q (q (q (q (q (q (w 0x105c22382f9182f 0x14410f800b029a 0xd9a60ccb6307de 0x9dc1f78c1904b6) (w 0x2fdc5d04c1982be 0x87c13b8c190892 0x157437c415f82be 0x10040034ba18cfa)) (q (w 0x6840538bb28803 0x2bda5fbc1df033a 0x2fa40514a15942a 0x1440af8bcd142a) (w 0x301c10f837d04ee 0xc0437b415f982a 0x2f3a50ac329088e 0x57e10f837d02be))) (q (q (w 0x303a57bc0790945 0xd3413b835d176e 0x119c6054bcf843e 0x1445e68be90146) (w 0x304410f827702da 0xe3c1a6835d179e 0x57e603837d02be 0xd7633b867114a1)) (q (w 0x2f3e4eb813f128d 0x10125f4c0bf01c5 0x1d444f74c0f8566 0x305612b83669823) (w 0x27bc60cc38713b1 0x18943264c1b82be 0x307e1c789c2983b 0x57e0af8c1b073e)))) (q (q (q (w 0x5325b2cb6506cd 0x27ba60dc00b0012 0xe7c60c4c1f983e 0x20344054c19983e) (w 0x307e01a81bc9017 0x11ec610c6250c9d 0x309623d849e9847 0x96a0afc15f1789)) (q (w 0x2f161b3857708ce 0x309e46d831914dd 0x2762614c59f1451 0x51a615c901071a) (w 0x111a0a3c14b0022 0x21b20a5c20f082e 0x8cc5ea486d9132 0x30b60af837d1133))) (q (q (w 0x30b447183a31309 0x174c2ba415f82be 0xfdc1f382ba985b 0xaa41598406985f) (w 0x30ce23d8a5c9863 0x1eaa61ac0a901a9 0xe3c4d447ab901a 0xe044ec4c37937e)) (q (w 0x30de61b8c398736 0xe64480415f82be 0x1d5c5374c3b8736 0x174c55b4c3d8e9a) (w 0x19ec33b8a26987f 0x252c09f89da9883 0xfbc19984489887 0x250c09f89d0988b))))) (q (q (q (q (w 0x29fe01b8a7e988f 0x1b4a246c4570919 0x115c24446d38d2e 0x11ce22a84728913) (w 0x122a13ac23504e9 0x1a5435e448b88ae 0x1b0634a86c08d7b 0x96212dc23304b5)) (q (w 0x8cc12e42598466 0x2c361198b0c84bb 0x1aaa08bc1171509 0x1a3435446ab8d1a) (w 0x9be116826e8d53 0x1182138c22d04e1 0x113c2424461889a 0x9261158248890b))) (q (q (w 0x117a364c68f0d91 0x1a44313445f889a 0x92e115824a8c4f 0x2cd2542c71515ad) (w 0x19646114ad7874e 0x2dd609f8b74966b 0x2efa5b6c38316d9 0x135454a4bbf856e)) (q (w 0x2c161198b04952b 0x1a548c0151521 0x1d9c003476f8ede 0x1e3b680068ecf) (w 0x13a015c7790055 0x1dfc027476d8f02 0x1de63c580ee809f 0x3ba3bfc78f01dd)))) (q (q (q (w 0x1f2415340ef8f1a 0x1e2e3e582a68f03 0xb32153c7cf054d 0x1f5c166478d8faa) (w 0xbce3ec82f2859b 0xefa3c7c7f5077d 0x1fe41df47c98fee 0x1f2e41484c4877f)) (q (w 0x13123e7c82b0989 0x20c426247d5905e 0x1f5e41984ea898b 0x13aa3ecc83709d5) (w 0x20e428844eb906a 0x1fd642585b08a23 0x189a2d8c84d0b61 0x223c387462790ba))) (q (q (w 0x1c3e448870e8fef 0x1a4a3fcc8a70d25 0x228c34948299152 0x1e9e45887a68d27) (w 0x1e3a3bcc8b10ef1 0x22c43fa478f9162 0x1e36457878c8feb 0x1f5a3e4c8af0f91)) (q (w 0x22bc2d847d7915e 0x1fde45787f68b63 0x1e6a027c889009d 0x21643d4479b90b2) (w 0x1db642c876c8f53 0x1e923bfc8590efd 0x20343c447a5901a 0xae406802a8f13)))))) (q (q (q (q (q (w 0xefa166c80d0599 0x22843fd43bf901a 0x2036450887c8ff7 0x1f2a3c0c8a10f01) (w 0x22943d747cb9142 0x20ae45288768f5f 0x1e2a3b3c8a50ecd 0x22943e7478b914a)) (q (w 0x1a4e45286928f9f 0x204a3d8c8930f61 0x220c40a48139126 0x1e4418006902b) (w 0x1e1a153c883054d 0x213c3cf4787909e 0x205e42788168f3f 0x1dba417c84f107d))) (q (q (w 0x213c3ea476f909e 0x1ed640187b48fab 0x6a3ddc8030f75 0x133c00d4803941a) (w 0x115622a801a899f 0x6a418c95f0035 0x112c00d48339416 0x115e22b801a8897)) (q (w 0x6a264c4c90035 0x264c00d44d589aa 0x20de500801a906b 0x6a41cc9f50035) (w 0x286400d483f93be 0x2136508801a9097 0x6a427c9f90035 0x281400d4859938e)))) (q (q (q (w 0x21de477801a90bb 0x6a43ec9fd0035 0x232c00d4883935e 0x6e48a801a9113) (w 0x136200cc01909b1 0x3c26c488f92c6 0x5600a84d8801f 0x200a26cc97d111d)) (q (w 0x8a4418480392fa 0x20ce4bd88329063 0x189a225c9610895 0x253c41a46278462) (w 0x20de4b98836906b 0x20fa41cc9671071 0x2624425483f92b6 0x21364c0884c9097))) (q (q (w 0x2162427c96b109d 0x25dc42e485992ae 0x21de471887690bb 0x220a43ec96f10f9) (w 0x2304444488392a6 0x6e484801a9113 0x2c12447c4cb1529 0x245484891874a)) (q (w 0x228611f8b9c9127 0x3fc01282390fd1 0xd54209841104ca 0xd0c550837706ae) (w 0x228e3bd87f3027e 0x2a84452cae30855 0x2c1c1aa48a7881e 0xf5449448a9847e))))) (q (q (q (q (w 0xd143f448af87a6 0xd4c1ab823d068e 0x19f423384bc9163 0xc412d48c18aba) (w 0x22a2465c36716ca 0x22a638d8b0f10c2 0x3c00a80191621 0x4fc1ba48ef94ce)) (q (w 0x94c1b34915881e 0x17c42fa801492bf 0x25ee16f874092c7 0x2c041ab497d8d7a) (w 0x26be22c85769327 0x271e2ae86830975 0x1a3416284e515e1 0x26e24efc62d0c5e))) (q (q (w 0x27024fac9b108f6 0x27e6391874d072e 0x164c2b6847d0ed1 0x14cc3eb49fd8b1e) (w 0x1a942e2845b0152 0x17bc2f687d48a67 0x280612883668faf 0x281632b866914b5)) (q (w 0x29524bec97d0e79 0x1862505c7110e26 0x26da506c5f50a96 0x25f2508c7130e2a) (w 0x1cf450cc57309ea 0x19bc4db4a918ba6 0x19bc5154a959362 0x5dc3bc4ae394aa)))) (q (q (q (w 0x7145c781c69603 0x229a582c1c70176 0x2a82453c3d306fe 0xdfc583c343172a) (w 0x10742234b8f881e 0x308e01c8362973b 0xb6c35e4bbf977e 0x1cfc3a0836309f2)) (q (w 0x98c13487e89893 0x2efe5df836484c7 0x312e19883270575 0x56a626c12d0ed1) (w 0x99c60e4c4f8202 0x314e1a487e898a3 0x3156116822b04f9 0x2362445c79d1115))) (q (q (w 0x315e4c28a671896 0x4b462cc34b06e9 0x19dc3368a52825b 0x18ac34c873e8cdb) (w 0x316e226845313fe 0xdd262ec41f1265 0x1c3c94c5f8e1a 0x13de27b80b4800f)) (q (w 0x15d2630c13102b1 0x99c3274c63824a 0x112a633c62518cb 0x12d2634c115024e) (w 0x13e43a04c6b890e 0x13e42e688ee98db 0x2b72637c73f0e82 0x3ec3b74c718bba)))))))) (q (q (q (q (q (q (q (w 0x31d611d862c98e7 0x28e2371c88b0dc5 0x6441f488b8eaa 0xdda63bc00f002a) (w 0x2440724c7984ca 0x2145f44c7b8156 0x31f620f844497d3 0x313263fc0ad01b5)) (q (w 0x1ec0ac4135826a 0x32060988374989b 0x1ffa641c69b0c55 0x1ffe1da8415054e) (w 0x2c42642c0f90ae9 0x15da5f4cc7b17d2 0x1d3c5384c7b81f2 0x322635a873e990f))) (q (q (w 0x1f6a645c20118f9 0x137c18f86ab1056 0x21d4355431f858a 0x18c226fc68d0f96) (w 0x1f2c41d47db804e 0x20ee16286aa8f97 0x323622f84011031 0xdda647c44d004e)) (q (w 0x1e743f9815904f2 0x324611b836884f3 0xde2649c6910c59 0xdca64ac2e705ca) (w 0x8ac13f4c9785ce 0x82c63e4c99845a 0x1e003810a9937 0x3072025c04b0c9d)))) (q (q (q (w 0x226a085c2e905ca 0x1894391862d10ca 0x143432542e98e26 0xfcc1f88928993b) (w 0x126024804a993f 0x564025c79d113d 0xc7c3164ca18e46 0x9e464a827b0e16)) (q (w 0x9e63ce87f302b2 0x18aa13dc4dd08bd 0x9043ed431f8c4a 0x9e603a82788fb7) (w 0x138e27184e90c61 0x1a3441d87d310f5 0x261c563895889d3 0x285c56389dc8c63))) (q (q (w 0x325603d84a09077 0x1152346c68d1925 0x1ad412d4c93807a 0x2dbe0348b6e9947) (w 0x20da652c02504fd 0x329e0078019002a 0x32a6120806f0505 0xa02655c1271095)) (q (w 0xa0a656c7990f86 0x2272657c15b16d2 0x26245dd4cb1904a 0x8cc6494bbb87e6) (w 0x31de4f58c769927 0x32ce3ac874b13e1 0x9f265ac13106ed 0x13cc2f14c919922))))) (q (q (q (q (w 0x21bc44d4cb78aee 0x322265dc7231973 0x1d644f14cbd87fa 0xc2418787d0997f) (w 0x2b1c3a58a3a9983 0x31445184cc38b76 0x331633887470d86 0x640078015109d)) (q (w 0x9e40ac4cc7946a 0x331c2fe893d0262 0x33142f285b30c1e 0x1e744308b2310ae) (w 0x227c44b8895113a 0x19c42d389cb0e46 0x29e466184270e26 0x28d44b58a37197a))) (q (q (w 0x2b1c1f9873f09f2 0x32ec66242799476 0x29e438986711396 0x330e51a896b197a) (w 0x1f1c0aa80f91921 0x227c13381310f3a 0x24f43918a311396 0x330c2d98cc70bfa)) (q (w 0x2b1c39f84f904f2 0x169c3a58a3b07e6 0x28bc3898671146e 0x322a13cc88b197e) (w 0x24f446783f1067a 0x7a40fd891913c6 0x28dc13c81f103fa 0x7fc5f442799116)))) (q (q (q (w 0x4545b28bc49117 0x1d4c4f74bc5954a 0x32fe20f874697d3 0x23ba661c45d093d) (w 0x14243274cc58bba 0x99c312865b18a2 0x151c2a988ee9993 0x9e613c8a389997)) (q (w 0x15d42bb84f308e5 0x333e0058115199b 0x334615d8b491911 0x11ca669c0151925) (w 0x15dc2798cd5801e 0x1fcc4394cd78aea 0x1dae3b587bc99b3 0xa0459fcb3f0855))) (q (q (w 0x337634a873e99b7 0x1fc466fc79b02a1 0xa045b4815899c3 0xccc19482ba96d3) (w 0x3396119836299c7 0x1102673ccbd14f1 0x214c3074ce999c6 0x33ae430862a90a7)) (q (w 0x33b648483f119c9 0x298c00c80151099 0x33c626e862a99df 0x2c2e25d8b0b0ad1) (w 0xd92679c1150aed 0x31b439f4c239846 0x33d63658b5698db 0x33de35985dd0e79)))))) (q (q (q (q (q (w 0x24f267cc0bf01b5 0x2efc6744cfb8262 0x308c651836299d3 0x11e464e4c238e7e) (w 0x328e352862a993b 0xdd267ec71708b6 0x11ca67fc131081e 0x103c0e34d0189ea)) (q (w 0x9ac1b94d038262 0x9b41bb4d05881a 0x1f443e6876f026a 0x141c281864a9a0f) (w 0x342643f86c88a0f 0x113c226849913e5 0x343616482489a17 0x2d2687c6390af1))) (q (q (w 0xb607080e3005a 0x1882688c11d02e5 0x34562fb8d138a8a 0x123268bc10f02d9) (w 0x46c0b94d198a36 0x2edc53c4d1b812a 0x34762e9857a976f 0x30fc4c583851349)) (q (w 0x1cac4c74d1f931a 0x2692690c9a5043e 0xe144c6472b8e56 0x2d8c4c58d23934a) (w 0xca467184190886 0x34841be894f1342 0x262a692c72b131e 0x1bea693c98d070a)))) (q (q (q (w 0x2d8c6934d298d5e 0x26842238449083a 0x268a693c37d129e 0x34846938d250e92) (w 0x347c4d3872b131e 0xdb4327472b934a 0x2c8c2c685930e12 0x19a44d1436d9082)) (q (w 0x139c0d04d1f9336 0x349604681729a43 0x814693c14502e1 0x11e43254d2b8102) (w 0x29e42214d2d8d8a 0x198c4ce4d2f988a 0x308c6244d31932a 0x263c3ac89a49847))) (q (q (w 0x26641be836507e6 0x348c4c5811f0e56 0x34ce2a480de9a47 0x34d60b6805102e5) (w 0x1cac4cc874b1349 0x96a395cd23134e 0x34de1b38d2396ca 0x18f2539cbc914e5)) (q (w 0x268a5e4c6b104aa 0xd3c3174d398cea 0x49c08a88349a77 0x34fe29386f69a7b) (w 0x1d026a0c47b0b25 0x35161fc8d438bc2 0x192a26fc2c909bd 0x320a6a3c593159a))))) (q (q (q (q (w 0x193a641c6250e2e 0x11642b94d49959a 0x23941c8898c9a97 0x119c2b94d4d8e56) (w 0x21045918ba29a9f 0x35366a689a49747 0x12826a8c2f90e8d 0x157437d4d53903a)) (q (w 0x189432a862c9aab 0x4b41358c529aaf 0x1862629c37906ea 0x15743104d598a8a) (w 0x8b411783729ab7 0x357e09c85909abb 0x158c24d80771191 0x3586226844f0a4e))) (q (q (w 0x2c326b1c3a515cd 0x2c362248443078a 0x24dc03a81e518c1 0x338c19e81811192) (w 0x2252630ca0912c2 0xec2ba4d65951a 0x87c30e4d678ae6 0x35ae3ce81549ad3)) (q (w 0x112a6b6c10302a9 0x359c2ba8d6f81e6 0x1b343a34d718b6a 0x1d54507841d1ae7) (w 0x1d1c18181d89aeb 0x35be08e8d6e9aef 0x27da6bcc8950e45 0x11a42bd4d7b9abe)))) (q (q (q (w 0x119c4f94d7d8246 0x18642ae888e9aff 0x360e2da85b71b03 0x360e6c18757141d) (w 0x27ca6c2c5630c3d 0x1d345094d878aba 0x11442278aa29b13 0x25846b98cd09547)) (q (w 0x19c43174d8b9412 0x363e3328a029b1b 0x27ea6c8c75913b9 0x36564ee8d938eb2) (w 0x2a5a6cbc74d142d 0x112c0c7800f0162 0x362450b40b19412 0x2c600c80b0952f))) (q (q (w 0x24c24f867b1321 0x3626226844f00c6 0x1d346cccc2d142d 0x36564ee8d951ade) (w 0x28342fc85570161 0x2c6504861d0c46 0x1b2c6cdc5f50e8d 0x64400c83c51b3b)) (q (w 0x174c50b4d9f831e 0x367a6d1c74d1b43 0x112a6d2c5db0bae 0x152c6d3c019001e) (w 0x36ae50484ef1b53 0x2cb42e885d51b3d 0x1c446d04d9f9412 0xf0c1f881929b43))))))) (q (q (q (q (q (q (w 0x36b61d38d6f06ca 0x5b26d7c74b13f5 0x36ce0c88db1840e 0x3d41b281170786) (w 0x45e6b783a71b5a 0x20744208aa313ed 0x1134227853b0936 0x2dac1338a028937)) (q (w 0x2744c889f7027e 0x27ec464849b13e6 0x5bc10f821b00c6 0x126e228844f02da) (w 0x27ec6d6c59913ed 0x24dc24d816d043e 0x3d41a18db30312 0x285a24dc9ad070a))) (q (q (w 0x17846d9c9fb0e96 0x27ca24dc49b0baa 0x5cc41180951b12 0x5342c88207108a) (w 0x112c228844f0256 0x844103818e9b13 0x167404a89f29b6b 0x112c0b68d8902e6)) (q (w 0x35bc08b849b1b6a 0x27dc6b88d95138a 0x362665887228937 0x1134227867b093d) (w 0x113411f8d8c9b6b 0x367a6c6c71508a6 0x285c3a48a0f1b56 0x367e2cc89fb0ba6)))) (q (q (q (w 0x18c2bb8db51afd 0x24dc095820702d6 0x3634551859113fe 0x22744308841104a) (w 0x11442278897112a 0x35fe08b89ad1ade 0x35fc6d5cd8f0e45 0x1c541c289f71b3e)) (q (w 0x27146b88117135a 0x365424d83ab1322 0x126e1d58db0822f 0x31926bfc09d02dd) (w 0x369a6cfc453089e 0x18742bd84ed0a2a 0x36c6504821f0c46 0x6446ba85fd0031))) (q (q (w 0x1acc1e18c2f0326 0x283c39e87411a8a 0x27ec3a58755142e 0x35bc50489611b62) (w 0x36a62ab8da89adf 0x45c6ca8d711add 0x1d2c5638a16822f 0x2c36586836a9adf)) (q (w 0x2d8c0c883210295 0x2c341e183f107de 0xdaa586ca0912c2 0x283a6cac253074a) (w 0x2fca6d8c7551802 0x36c44fd8da11a1e 0x1c4450b83f318d2 0x31a41b4871313fe))))) (q (q (q (q (w 0x343e3888a1707e6 0x27ea6dbc3f306d1 0x225c39185a71a3a 0x2644338862f10c2) (w 0x11342258c9304a2 0x27ea6dcc23708a6 0x225c39185a717e6 0x19c416d862f10c2)) (q (w 0xd941d2899104b6 0x11344ff8db90016 0x2fce11b83f308a6 0x36e62d48bc713e5) (w 0x22546ddc8411af5 0x1ab450786770e46 0x27141c88451089e 0x36546dc873f1322))) (q (q (w 0xe441f98db717e6 0x271408b88ed1a1e 0x210444a8daa97e7 0x26446dc89f71abe) (w 0xe44228844f04a6 0x271408b88ed1a1e 0x8641e181909b2b 0xe945868365041e)) (q (w 0x36ae6cf8a02961b 0x19c4317885f1646 0x36ba6dbc453089a 0x27fc6db8991161a) (w 0x36be2d089f6961b 0x343c11b8d951619 0x2fcc50b89c51ae2 0xe94341829a961b)))) (q (q (q (w 0x1b3460b4d0f8672 0x10b41f88b630322 0x25841b383690786 0x1d2c50789fb1412) (w 0x2fcc50b8b0d0e92 0xeba586cc691ae2 0x83c63e84430672 0x1d243a58a0f13f6)) (q (w 0x1b2c2fe8746875f 0x177435e800f17e7 0xebc50b87410e7e 0x63c15683c3078a) (w 0x3cc50481230326 0x45c6b880f30896 0x2c44fd43af961a 0x285c3a4874b141e))) (q (q (w 0x36561fc81ab034a 0x2c610c85d50161 0x1d243a58a0f13f6 0x36dc6a18a169b6f) (w 0xf2462d4d439b2a 0x225c3bd886106ae 0x365638a8723113e 0x36546dbc6571405)) (q (w 0xe4461689fb0b4e 0x35ea6cac9ff0686 0x2194397862b0e3a 0x1f7c3f28841111a) (w 0x365450b83df06ae 0x113c6a189130206 0x35c4229844d08a2 0xd0c08b88ed0722)))))) (q (q (q (q (q (w 0x2c344d68715138a 0x1cfa1d7c3af13fe 0x244a6a1c6bb07ee 0xd5c07c81030162) (w 0x1d2c3998a0f13f6 0x244a058c7150e92 0xd0c1ab81031a8a 0x244c2ed89fa9af7)) (q (w 0xf241ed8db10e82 0x285c41487d31af6 0xdd41dd82eb0162 0x210c3f9877b0fee) (w 0x2db46af81391092 0x114422789f70b42 0x130c2298a0712ba 0x45c47683911ae2))) (q (q (w 0x26b438a89c50686 0x31b2058c3af161a 0x1d344ee43af8786 0x361a414c0b10987) (w 0x20a450b495d9ac2 0x1d641ff89fa9053 0xf0c3a04a0793ba 0x362a586c1911b4a)) (q (w 0x6242fc8cd10846 0x1d6450789fb161a 0x281c50489610eae 0x20a405889dd1ae2) (w 0x3cc2ed8574940f 0x1ddc5bf819c961b 0xf4c08183570fce 0x5d4586891303de)))) (q (q (q (w 0x1d644fd834301e6 0xe4450389ad0e2a 0x27744e2811711da 0x359a079c8290162) (w 0x3cc414844b0ba6 0x2c605889dd1b26 0x219a079cb9910cd 0x2a640aa41178ef6)) (q (w 0x113c2c848299abe 0xe0c1ba4a0788a2 0x2c361a181311533 0x113c0f8859b1051) (w 0x15da414c13908a2 0x15d25b6c57509e6 0x199c6cf4b7f996e 0x32de5048da898db))) (q (q (w 0x103c09f8b411541 0x113c2fc893713ee 0x187a5a0c5e508a2 0x17442bd4d618432) (w 0x2c60588a129ae3 0x103c0e287a90fe1 0x361e1c4813119fe 0x18626c9c6ad0c79)) (q (w 0x155c00a4d958bca 0x187431185b70a2a 0x36a603b81589b4b 0x18ea597c5b7165d) (w 0xdfc1ab4db988ce 0xd5a6dec3430e32 0xeac1504dbf81f2 0xf4c1ab4dc1810e))))) (q (q (q (q (w 0x371608c8b089b87 0x106a6e3c3df06ad 0x11126e4c9dd010e 0x30bc3a3873f0dd2) (w 0x285c1038d75083e 0x1d543a589dd141e 0x21042c685e50eb2 0x28244b0844f112a)) (q (w 0x37026e5c59908a2 0x7644c880570672 0x81c32981451b1e 0xebc00a4057883e) (w 0xebe2db85fd0326 0x283c50b8d4500ae 0x1d643aa874b13ba 0x445048dcb0e46))) (q (q (w 0x441d740578b32 0x363e2da8574875f 0x440c983c31b61 0x1c4c4ff8711142e) (w 0x1c544d6811f1b1e 0x363e3888a171b8a 0xe3c1c58dc90e55 0x5146c7805706fa)) (q (w 0x1cae33d872280af 0x63c1e185b50e81 0x1d2c50b8d45031a 0x15c3ac89dd1b1f) (w 0x284c058801113ee 0x1b2c3a34057938a 0x107c00a83af1b63 0x285c2da85dd0bc2)))) (q (q (q (w 0x1d2c6c78d6f141e 0xebe0088a090eaa 0x244c081882913ed 0x26b43a58a171a8a) (w 0x36444768391075e 0x271450980b100ae 0xf0c6c1819280af 0x2c400885d30e82)) (q (w 0xebe02b89fb1426 0x6342db820f0c39 0x27743a083c30326 0x15c4fd85d3075e) (w 0x15d21d7c0b10022 0x27ec1d785db0232 0x2d0430c482980ae 0x283c4ae83ff135a))) (q (q (w 0x208c1c885db0eae 0x113c2288d5f108a 0xfe43a043ff8b42 0x20a447683ff13ba) (w 0x271450983af0bb6 0xebe4fb805713f6 0x25746858675141d 0x2a5a1ffc9f30a4e)) (q (w 0xd0c1ab45db875e 0x1c8c6588db49053 0x16744fb495d8cf6 0x26441c7895d152f) (w 0x244a658c063010e 0xd0c1ab811907be 0x5c407c83a7135a 0x281c4fb4d8382d6))))))))) (q (q (q (q (q (q (q (q (w 0x21046c18a078256 0x1c8c44f88950ef6 0x87c388838f0cf6 0xd0c1c28dc69b07) (w 0x47c08c89ad1226 0x281c07c88490ef6 0x26441d5817102e6 0x1c446588a971b06)) (q (w 0xf0c2214a07843e 0x5141ba818d0812 0x32c600881710256 0x27fc3a488c1141d) (w 0x32c41d589911b1a 0x1f7c3f28a8d10ca 0xd0c1c283df06ae 0x47c08c89ad1226))) (q (q (w 0x22410f871101f2 0x258a658ca0713e6 0x1754311861d0aa2 0x514597818f1b07) (w 0x445048cb102d6 0x281c4f98089043e 0x1d245628a0e940f 0x3692658c5b70b6a)) (q (w 0x345450780150ba2 0x63c1078a090e92 0x176c4ee80111962 0x15c4fd83af142e) (w 0x2642658c0b11426 0x212419c879d18c2 0x1d246af8445141e 0xe44228844f0b42)))) (q (q (q (w 0x360a1e2c3c50786 0x277465882191412 0x2c402b89fb0bb6 0x338c0d58c8a98c3) (w 0x25843a48a0f1b4a 0x6ae0c0820f1412 0x1884375c6eb0889 0x17e420f87470786)) (q (w 0x1d245978a0f0326 0x64e008820f0356 0x1e6441183ff0c31 0x884464807702b2) (w 0x7742db85b5165e 0x27cc2d48913031e 0xf144fb41ab926e 0x6ac10c8b2f032a))) (q (q (w 0x31840c989370262 0x281c47683910022 0xebc50b85db13ba 0x284c058805713f6) (w 0x175430f4057938a 0x64e2fc861e8163 0x285a0cac07912b9 0x1ec4ae8711157e)) (q (w 0x353c4f941ab8b52 0x2820d5c3910356 0xe94151829b00a6 0x1d344ee83390442) (w 0x1ab450b8b43170a 0x6ac4c882530c7a 0x6ae4e28ab711da 0x20721d7c015196d))))) (q (q (q (q (w 0x188c2ae83ff1b76 0xf16228844f1b5e 0xf141ffcab711d9 0x16de233857a878b) (w 0x6ae4e281ab0789 0x23b4464821d0c45 0x342c03d80790a4e 0x2a5c1e2c9f31b6a)) (q (w 0x26446368871104a 0x19f433f8a0313e6 0x6ae4e281ab0ca6 0x2adc2edcdaf11d9) (w 0xe3c65d8d9e92bb 0x23b41048936940f 0x11442278d5f1546 0x8dc1be829e9547))) (q (q (w 0x218444a862f0e46 0x27dc55188431082 0x264434189c700be 0x11345018657140e) (w 0x1862630c71308a6 0x31844e3848d0a36 0x1c8a630c55d0c46 0x2644636c38f0ce2)) (q (w 0x2a8c420889518c2 0x27dc2ae86230e26 0x22c634857498c3 0x6ac4ff895d18c2) (w 0x281c5014c61938a 0x1c4c63089910ce2 0x27144ae81ab13fe 0x1c8c1c883fe98c3)))) (q (q (q (w 0x130e10f84c287ff 0x1aac03b8cb191da 0x1ed4417887b0a86 0x180425f84c10f66) (w 0x12fc1e28248897f 0x127c16485270c46 0x2094317862b1a16 0xffc44b889d10c2)) (q (w 0x257463089f30cde 0x113c0d589ff0e26 0x2714229844d0006 0x23b2001c6d5069a) (w 0xe2c1c889dd043e 0x210455189f68357 0x6ac6d08723112a 0xffe6d189dc878b))) (q (q (w 0x27140018db70789 0x365c2e98002878b 0x1dc46089f2897f 0x227c3ce815900c6) (w 0x13064e281ab03b6 0x29e43668b6317f1 0x258437d86f90d62 0x10dc1e347b59412)) (q (w 0x28244b0843d19c6 0x130439186530f6a 0x23b449b88c90262 0x277410f820f0442) (w 0x6ac1e289ff097e 0x36844e280570c2e 0x29e41e341ab8006 0xca41998ce316c6)))))) (q (q (q (q (q (w 0xf1602b8a0912c2 0x147c25fc0151b4d 0x282437d86f909f2 0x281c4c844c18b66) (w 0x1ed6329867f1406 0x1ed430883c50981 0xf164e280031b42 0x111a0cac38f0329)) (q (w 0xc94260c29b05f6 0x94c1d28d6316c6 0x27cc46481951322 0xf14310855d0ac6) (w 0x1ed40d58a0912c2 0x6564e280031b42 0xebe2a58a09075d 0x6541ff43c589de))) (q (q (w 0x29e422341958006 0x258419c83a5188a 0x16344fb46119412 0x171c1e286210bca) (w 0x264463688951082 0x27fc6d189dd0c22 0x114422781ab032a 0x6560018da1138a)) (q (w 0x27dc49b813f0b29 0x1794228844f0bee 0x12fe50484be8357 0xf1425f81ab0c41) (w 0x21144378daa8357 0x6ae2e386710356 0x18464e280030ba2 0x654308821f0bb5)))) (q (q (q (w 0x362c17a86f68bb7 0x12fc5a483eb0d96 0x1d3450b85c918b6 0x21ac430862b0d32) (w 0x114c2268a0912c2 0x184c30b89ff1b42 0x27fc4c886711b56 0x17444ff89910356)) (q (w 0x27144c885db13ba 0x5ca0d5c9ff0006 0x23b404e811f0752 0x27ca2edc9f70b42) (w 0x176e2ed8611952e 0x17445ab86cb097d 0x1a0c50485d30b8e 0x6540d585db0c2e))) (q (q (w 0x87c1ff47b58006 0x1ed44f985a911da 0x65400181ab0bb6 0x1546348bc68007) (w 0x157446084670966 0xc54b89f30cfa 0x1d2441d4003832a 0x1d2450b41958eae)) (q (w 0x283c2e981948357 0xc50781ab0006 0x6562ab8bde8007 0xffe3a48d45142d) (w 0xffe1ff875713b9 0x5543a680f91b31 0x33fc09887f10f36 0x80c47689dd126e))))) (q (q (q (q (w 0x176e0ed82130432 0xebc3dac5f10c39 0x283c2ed81950c46 0xe141a185d507fe) (w 0x65600189ad138a 0x15c1d7c5f10b71 0x21240818d6a87ff 0x87c551813f11da)) (q (w 0x17e44ee89f7126e 0x188c30c81db1682 0xffc50684bf0aae 0x271400189ad070a) (w 0x2e521ffc1951226 0x23b449b8b0d0206 0x1d1c261820f0812 0x27742fa86cb0c42))) (q (q (w 0x285c25f874d07be 0x174c2e385d1078a 0x27141c2834307fe 0x244c00189ad0e2a) (w 0x1d945514195832a 0x87c47689f71af6 0xffe3a083c90c46 0x130e28a85170e8d)) (q (w 0x13c426183af097d 0x1d0416f8a7907fe 0x277450b85d30e7a 0x65450787570e92) (w 0xe1402b8a0912c2 0xc4d68715138a 0x6ae2e981aa832b 0x18844fb85a11961)))) (q (q (q (w 0x174450b84bf0bea 0x283a1ffc5d30b8e 0xffc2e383c50356 0x18642a286108357) (w 0x2f5a1e2c5f50356 0x17c44ee84bf043e 0x16844f988ed1682 0x26b40d583850b3a)) (q (w 0x27140018195078a 0x13b42b9400393ee 0xffc2dc84be87ff 0x15c1e280030c32) (w 0x1882001c1950356 0x17543114057843e 0xe0018a12832b 0xd520d5c4ef07fd))) (q (q (w 0x2bc07243c587aa 0x210a308c55b0bb7 0x280c2c6865719d6 0x1b2c3a385e513ee) (w 0x27fc25f8a790e26 0x17742e686990d6a 0x113c3a0873f1802 0x11342288a0912c2)) (q (w 0x1be23b2ca1308a6 0x145c379482f8a8e 0x9dc344483b8df6 0x21ee36586f88d13) (w 0x1074464c4c30ded 0x258439d8c2f0652 0x1d92476c6cb1412 0x177425f88ed1b5a))))))) (q (q (q (q (q (q (w 0x27745078a170b9a 0x27ec3ac87550e96 0x36ca25fca130006 0x1d94476ca130006) (w 0x283c3ac89dd0b32 0x284c00189fb0eaa 0x113432b862a8ecb 0x1ab44ff491388a6)) (q (w 0x280c34c88611226 0x17942c6873d1086 0x1c543b28c2f1aea 0x27745078d6f135a) (w 0x113c2cc87590eaa 0x27ec2288a0912c2 0x23b425f8a130006 0x157425e400393ee))) (q (q (w 0x1d960878bc6897f 0x1b22476c8970e45 0x174c2b9491385da 0x25762e9873c926f) (w 0xce019803b02dd 0xd9a4c8c18d075d 0x23b2086c253021a 0x962476c39b10c2)) (q (w 0x1d4453849ad85b2 0x27ce53689c593de 0x27de263854b19e9 0x30043798329185d) (w 0x2a741bb49ff8d5a 0x281e2108bf09407 0x2aea507c25306c5 0x1542464a978642)))) (q (q (q (w 0x2a8e25984bd0a3a 0x192c32782ed04dd 0x2aee32f8d2c84df 0x31f25a0c70106e9) (w 0x6443b4bdf841e 0x2fe647e800f002a 0x5262dc11501ed 0x296a630c5450aa2)) (q (w 0x1c8a634c6630cea 0xdd2658c39d0e2a 0x2a3409c8cb7953a 0xf0415d4cbb9082) (w 0x33ae3a0873d05be 0x33be531800f19dd 0xa6267ac1dd1ad9 0x2b7201cc039005e))) (q (q (w 0x31e41254add8ba2 0x1f343b787b10282 0x148c36947b18fa2 0x140c2424d0b8606) (w 0x8ac11783c49a5b 0x12c39143c58e32 0x2b342c94d6382aa 0x20c26b5c47b166a)) (q (w 0x11ec53e4d6d822a 0x2244184d6f80f6 0x30366068bd49aeb 0x2562500c1271401) (w 0x1d544bf4d7b8eb2 0x12e025815a9b07 0x1bd26c5c5e50e8d 0x119c4b84d8d8aba))))) (q (q (q (q (w 0x261c35689709b1f 0x20c26c8c7110e26 0x17d44b18019001e 0x366633189749b2f) (w 0x367e3f7886f0c99 0x1c8c6d0cd6506ed 0xd8a6d1c22f045a 0x1af439f4da5851e)) (q (w 0x36ae32b89749b4f 0x36b64bf865d12e9 0x36be4a6866512e9 0x20c2590c5f91641) (w 0x20c600780150032 0x8b41bb813912d1 0x30b26d9c391045e 0x76c0aa8db581f2))) (q (q (w 0x36b26dbc5d30c46 0x168409c8db70aba 0x1fc43cd839112d2 0x255461f88e11b66) (w 0x36de6cc89649b5b 0x364439e4dad9b5a 0x36ee391875712fe 0x36b46dd85a112d1)) (q (w 0x36cc54688950ba6 0x255461f88e10722 0x1cb42e986309b5b 0x4e41bb46319b5a) (w 0x18c631889829b5b 0x25c26d9c2070885 0x30044a68d9118da 0x25fc1f983a50e7e)))) (q (q (q (w 0x169c3ac875512b2 0x2a3444a863112da 0x23844b4813906ee 0x8b44aa898306fa) (w 0xe9c6bd4d91845e 0x260c318896d1b22 0x300419c8ce89b23 0x25e411483f30882)) (q (w 0x25e41148ce71b22 0x260c318896d1af6 0x18c44b689831b06 0x33a609c8da28c63) (w 0x362a6bdc00908e5 0x87c2234d838d86 0x261c3a689829b23 0x1d244c34dbb8c62))) (q (q (w 0x25fa6e4c9830c62 0x16846744dcb8e92 0x261c4c1871112aa 0x47c5c84ce98c62) (w 0xf8c5074dcd843e 0x7b40ad4dcf874a 0x25641d2895e9ba3 0xbc6b64dd39b76)) (q (w 0xa8c14d80531ba6 0x2a5c6e4897f0cfe 0x8a41d282531b9e 0x35b66dd895912f2) (w 0xe3c674cce912d1 0x35b44a6866512aa 0x35d26e9c98312ea 0x47c10f81731a36)))))) (q (q (q (q (q (w 0x16644b2896d178a 0x260c11489690b3a 0x35d66b68dbb12b2 0x1f1c64c806302dd) (w 0x25541c789750cca 0x4ac44f811f1306 0x1c446ba8da30e46 0x25541c78631130e)) (q (w 0x25d46b6894d0cca 0x374c4704c999306 0x33a44704c999932 0x36ec4ac8c99074e) (w 0x25343328955071e 0x32664c189751ada 0x195c4aa839119d1 0x260c4ba8c9912e2))) (q (q (w 0x2d8c53c8bd09933 0x87c5e8cd2f188a 0x37244bf874b12da 0x18c44c389790452) (w 0x326447083a71306 0x241a318cdbb12b2 0x3e408c835b07be 0x254438c822b045e)) (q (w 0xe044aa435b8c62 0x25441be8b91129a 0x1a9422f4c998c62 0x8ac000862f0c5a) (w 0x18c44a887190462 0x34be32d897499d3 0x34bc4a683ab1721 0x4243c9881519d2)))) (q (q (q (w 0x241c1088c9906b2 0x8bc1ea83df12b2 0x1c6411580050002 0x53c430863112a2) (w 0x64b28b0f06b6 0x25b2002c71f1305 0x1a0c3a584bd0c2e 0x18bc4bf898308b2)) (q (w 0x16ec39c80050d36 0x8c404e8b910aea 0x2f1c4b888ad10c2 0x1c641aa837d06b6) (w 0x2c3c115863112a2 0x34bc5fa4005845e 0x4002894d0aee 0x8ac4b28bc712e2))) (q (q (w 0x18c44a887190462 0x6587835b10c2 0x260c002c38512a9 0x2532118c63112a2) (w 0x19d433d897f15ce 0x4ac0b6471f9b46 0x1c644c1859d0e3e 0x2564108863112a2)) (q (w 0x102418384448e3f 0x1f1c6ae8c550f27 0x19ec391889f0fe6 0xeac4c1894d0b3a) (w 0x18c44a887190e3e 0x241c4aa89590422 0xf141aa83c907be 0x8ac1ad80010462))))) (q (q (q (q (w 0x18c44a88719161e 0xe541e24001845e 0x368a118c63112a2 0x18c44a883830b42) (w 0x254438c89830272 0x36644c1435b8c62 0x175410c8622878b 0x25b44bf871f8aba)) (q (w 0x25944c1874b0e92 0x40c483835b078a 0x25644aa838306b2 0x8bc00088e10462) (w 0x18c44a887190456 0x1b2c4174001961e 0x8bc39983548463 0x18c44a887190456))) (q (q (w 0x25440028b0f0002 0x2cb2000c9830c62 0x195c6c7435b8aba 0xf1632989751546) (w 0xf1437c83391b5d 0x1574329874d12b2 0xf166db874b12da 0x1cce318800512a1)) (q (w 0x18842e885c71b2d 0x259410f855d0c46 0x16842ce895911c2 0x1d2c391896d0e9a) (w 0x1c644bc83c50e66 0x444b863112a2 0x36b2000c9831b96 0x2544117822d0706)))) (q (q (q (w 0xe1439143c58c62 0x227c3bd83548e67 0x20be1e48b1e902b 0x241e3a085e1120d) (w 0xd541ac83c90206 0x2b9e07c8b9692eb 0x25b44b284671a39 0x1c8c07c85990b3a)) (q (w 0x1f0c587889b150a 0x44c3822b0f7e 0x18c44a889830e2a 0x25b42e98ac89137) (w 0x2c3c44b87230b32 0x81c22283c906aa 0x44c3822b045e 0x18c44a889830e2a))) (q (q (w 0x10a44ac4ac98812 0x353a564c3071592 0x16744b689650ba6 0x2c3c44b87230b32) (w 0x260c38a8001130e 0x36ca4b2c63112a2 0xf4c4834b1f8756 0xd541e48b1f12b2)) (q (w 0x2b2462a894d12ca 0x44c3822b1136 0x18c44a889830e2a 0x4fc4958d5d0812) (w 0x226e117822d06ee 0x261c3ac8b2112d9 0x4fc49589830002 0x241e117822d06ee)))))))) (q (q (q (q (q (q (q (w 0xffc2fb85f31061 0x25e42e986230c3a 0x30043668c2e87ff 0x8a43aa897f13fe) (w 0x226c329822992f2 0x256410383ff12da 0xddc09f892b120e 0x44c3822f045a)) (q (w 0x34bc62a48319306 0x2c7c222894d060e 0x1f1c3bd83550792 0x18c44a8822b045e) (w 0x36ac391489b840e 0x20c44b8889b113e 0x81c1ff896d0b32 0x44c3890712b2))) (q (q (w 0x18c44a889830e2a 0x4fc4958d5d0812 0x2384117822d06ee 0x8a46d58970845b) (w 0x1d6439189590ca6 0x3e4616896d0b32 0x2a345878895150a 0x261c115822d0fda)) (q (w 0x25444c187150002 0x145431142298c62 0xffe10f8d69045b 0x2552114c22912a9) (w 0x8a43ef8a8d078a 0x8ac117822912ea 0x260c38a8001130e 0x260c002863112a2)))) (q (q (q (w 0x31ea000c63112a2 0x158c310400588b2 0x25a2115c21d0453 0x1df43ef40018002) (w 0xf162298626845f 0x307228ac6571841 0xcf464d46278cae 0x20c63898c6c8c63)) (q (w 0x223a086c3a90219 0x784453488f8b9a 0xba632b82e89137 0x2dba453c0171789) (w 0xe2467f48e1871a 0x24ae0f38d02920f 0x13024a6c4d313ed 0x79c6c344c18642))) (q (q (w 0x228638d88a092a3 0x292a4aac65b18a1 0x2c424acc6650ce2 0x18ba4b2c9a50116) (w 0x25a6312823f0e36 0x25b6000810118e5 0x34c24b8c01919a5 0x23b44b4497597fa)) (q (w 0xe744c948ed8cae 0x1fa24bcc7151962 0xb9c1da80e90092 0xddc13e835906aa) (w 0x1fcc3e3877b169e 0xb9e00082670686 0xb9c13e82c106a9 0x99c1a187c70ef6))))) (q (q (q (q (w 0xbbc3b5827c8583 0x2554133865b0216 0x124074876e8217 0xd643178377004e) (w 0x1ef45878861151a 0xc1a1871b0f7e 0x99c32d823f0c4a 0x741ac42e78002)) (q (w 0xc1a1877b0582 0x124c272845e8583 0x219c317862d0042 0x205c173827f0582) (w 0x196c327871b0fa2 0xd0c085862504ce 0x44aa868f047e 0x1ca42b7870e85cf))) (q (q (w 0x20b4409845e8adf 0x3232394c4e50e1f 0xb1417387290ade 0x18bc316849309ca) (w 0xc38d82c110ce 0x9f44aa868f1992 0x196c327827f0086 0x124e000862504ce)) (q (w 0x280a2b7c24706b1 0x188a394ca8d1082 0x4bc2c8476b8abe 0x1efe23d859f0ada) (w 0x1c6c1ac81170c5d 0xf431b8472822f 0x18de08f8c0b16da 0x18943f4c47b0c95)))) (q (q (q (w 0x25fe09c8156902f 0x293c65349838722 0x1ad41fe8742930f 0x1d0e097858e87fb) (w 0x4c43918d6506e9 0x27de23d85909327 0x1bfc22d869d0c55 0x33641bb49ff8e12)) (q (w 0xdda58fcb351593 0x3492590c13d0696 0x29e46b9411b8236 0x22525b7c3ef16c6) (w 0x4e44188bc58e52 0x2f52610c38f0b42 0x5ca628c11f1a46 0xe9c5004c55843e))) (q (q (w 0x11542f1857898db 0x15e2639c4c909aa 0x1d545374c7b88e6 0x29ac5e84c8d8e96) (w 0x8cc08f8c729933 0x329e13982989937 0x2e4443e810d199d 0x2912669c11f1a6a)) (q (w 0x16cc5b78ce98e92 0xfcc5248b7f148e 0x290c08f8ab706ca 0x31b4669821112de) (w 0xe9c5f34b6f874e 0x33fe3a78a6c99a7 0xfcc53886370d06 0x326a681cb6f19a6)))))) (q (q (q (q (q (w 0xfc41f98c6d1b82 0x10f414681729937 0x326c04e8cce9a3b 0xe9c68e82530542) (w 0x12345854c9b823e 0x2dfc5ae84d11617 0x2c4415d8ccf05fa 0x5bc10d805b14ce)) (q (w 0x347464d828702e6 0x47c11982531a06 0xf8c1f983ef074e 0xd9c6368cd307e2) (w 0x2f52681c3a7023e 0x2d745854d1d874e 0x135c26882bb05fa 0xf8c6398ccf16fe))) (q (q (w 0x94c1198c6d07e6 0x2b5c1448285049a 0x5bc02d81730436 0xe9c08f8d1d050e) (w 0xa161d3811f06ca 0x2dbc6468b390c6d 0x326c1498d0307e6 0xe9c68e828519a6)) (q (w 0x16642d18a1a850b 0x3c00c8888850f 0x1872144c8d5002a 0x176430f422d845a) (w 0x257c66742938aae 0x1a7c5784637822a 0x4317862d09ca 0x2c2e09f83788d3f)))) (q (q (q (w 0x2dbe09985ed0b1d 0x1cf2242c81b0909 0x5625bfc97d0d76 0x2f82636c13303ce) (w 0x45d94be18002 0x2fde0008bf69767 0x22c2451c0011145 0x413148b18002)) (q (w 0x277e00089de84c7 0x1d9a3b1c0010ec5 0x420047678002 0x1da600087688803) (w 0x1f423b7c0010edd 0x458247d18002 0x1f4e00087d2960b 0x1e023e6c0010f99))) (q (q (w 0x43c547818002 0xa9e00082a68f17 0x2bc24fec00113f9 0x46604af18002) (w 0x323e0008c8e98e7 0x13a2003c001000d 0x43ff44e98002 0x4d600081348fff)) (q (w 0x314a64dc0011a0d 0x43d84c538002 0x1ec62d985fe8003 0x33063b787b904e1) (w 0x333e4e7865713a1 0x2202681c76f0fa1 0x97c14c4d078ed2 0x28ac29d88da9a47))))) (q (q (q (q (w 0x18b427286aa9a4b 0x8fc38d862512d2 0xb6c16786f49a5f 0x1fc3b18782859f) (w 0x92c3b787b280ff 0x3c00a887c8deb 0x1bc23c1ca430032 0x13123d9c6b30aa6)) (q (w 0xf945e04d318802 0x35761cd872a9783 0x109c4728adb15f1 0x16642e988f49adb) (w 0x23d413d860e9aeb 0x1d8c2f28613101e 0x2cd436184830e8e 0x215c59089550c9e))) (q (q (w 0x225444e87f31646 0x23cc6ba8723113e 0x189432d85bb0006 0x361e133871303b6) (w 0x111437686ef0965 0x2cd46c3847511e2 0x2c8c2b8862b0c9e 0x225c44a836910c2)) (q (w 0xba439182370482 0x23cc38982671aea 0x308c48088e906fa 0x23e413b865b0c4a) (w 0x238c47e8ce71ada 0xfcc39f8699158e 0x1bb61f98c0111ee 0x19326b6c2150889)))) (q (q (q (w 0x35d659183770e16 0x361e44f88950fe6 0x2b1c2e9875511e9 0x1bb648086ed11fe) (w 0x1c8a6c7ccb912a9 0x2a8446f4d979aca 0x3666204841f11d2 0x188a6d1c23f06b1)) (q (w 0x9437a4dab843e 0x111237ac35506ae 0x346a6d6c2df05aa 0xacc2014daf874e) (w 0x1d244f84db38552 0x4742bd4db78eae 0x49c2bc4dbb88d2 0x372e1c682789b93))) (q (q (w 0xd0c1c1813906e9 0x298c19c89a09ba7 0x1a5c2ae86f09bab 0x1d2c3c14dd78d2a) (w 0x299c26b84d3099a 0x376e3a48a6a9bb3 0x377619c8a6319ba 0x298a6efc42f19b9)) (q (w 0x16843914de18e92 0xe3c5cc889e9bc7 0x10cc5f34b999062 0x4644914de5885e) (w 0xd5c66e8a6b07be 0x99c1b987ed161e 0x34d407c87150686 0x379e20489d50736))))))) (q (q (q (q (q (q (w 0x10cc6f38ddd1341 0x26ec52c842f086e 0x10bc6ee4de79bca 0x5c407881729bbb) (w 0x1fbc3e1828100c6 0x19944ea8267169e 0x200c6ee89a10736 0x10cc20483071bce)) (q (w 0x37944dd8a59086e 0x1fae3f5828081e3 0x26841c08267169e 0x194c1838063052a) (w 0x99c3f583749bbb 0x299a3f5c3430702 0x24c68840f181e2 0x379e0788433086e))) (q (q (w 0x190a688cddd1a21 0x8fc0b98a4f0076 0x1fac13e8063046e 0x1f0c6888a670cca) (w 0xe0413383750fde 0x27541a18de71342 0xc1c0788be30256 0x10dc21984090d2a)) (q (w 0xee6f289bb14b2 0x2ba2078c267169d 0x134c2668697067a 0x19946ea47eb8d2a) (w 0x4c41bc4ae98cba 0x36944d04d1184ce 0x10245868d111376 0xe4452c842f0866)))) (q (q (q (w 0x2fe420f894513aa 0x133426984d70076 0x37562d08cc69b4b 0x369454688950e46) (w 0xec5fc89d50722 0x194c26684d309ae 0x10bc34a8c030e22 0x2b7c351862c885f)) (q (w 0x1b414f8c53046e 0x298c0f2815900c6 0x9b419b83390512 0x26ec38589a104be) (w 0x2c346408d1106f2 0x225c3f9879d10c2 0xe440988723113e 0xad420f894513aa))) (q (q (w 0x1024504868b0572 0x135c01d8bf90866 0x10bc52c84cd09a6 0xae66ef8a6b0e22) (w 0xae2217c6951b71 0x2fe452c8ae91baa 0x133426984d70076 0x1674663403b94ce)) (q (w 0x1f1441284a30573 0x1fac03c815f0506 0xcf41448307144a 0x116426684d709a6) (w 0x149c31e82370c76 0x10bc34b86950de2 0x2ef2219ca671342 0x209414184a3046e))))) (q (q (q (q (w 0x128e44f889d0f8e 0x1a5438a839b1aba 0x1a5425187228d47 0x1e429d85a3180e) (w 0x2eec39f44a394ce 0x26ec251871114d6 0x1e0c29d85a30d46 0x135c26984cd056a)) (q (w 0x128e03c8a670d2a 0x29ac4dd83f30e7d 0x1a8e34a87110e2a 0x27523e2c1e502b1) (w 0x227c3e3828104ce 0x1a8c15c80790e46 0x19f451284a302be 0xa244d083070866))) (q (q (w 0x133426b84d3067a 0x289215cca6715d2 0x2574521442f885e 0x1a543a4875514d6) (w 0xae4219ca6314ce 0x1a544ae42b9949e 0x8fc68e89ba8947 0x1fae1838b99046e)) (q (w 0x16423484f701b9 0x12ec25e85d5091a 0x86c2af80990c46 0xad415783410d0e) (w 0xf7c451409989a6 0x145460588731376 0x28243458475094a 0x200a157c2670e26)))) (q (q (q (w 0x15dc04a8089021e 0x228c4334341896a 0xe9c4dd83df12d2 0x11642b884af02e6) (w 0x174c53582af0682 0x1c7c10f8aeb1246 0x251404c8dd70aba 0x16645128a430bf2)) (q (w 0x308447e87eb0b3a 0x28d44ea8c0704ce 0x282434587470bca 0x1c4c4d0865b0c52) (w 0xae434b803b14ce 0x2661338c208077 0xe3c157c2670501 0xd0607e8c8e8573))) (q (q (w 0x3372079c0f30c59 0xad615a8a6b1776 0x248a257caa518a1 0x1e0a345c9790206) (w 0x134c26685d30eaa 0x298c34a873d09ae 0x376c533803b0672 0x299c01d833914c6)) (q (w 0x10be2178a4e8077 0xa12266c47b0931 0x88431147eb9b9a 0xa0c59e83549007) (w 0x228e38d823f0686 0xa02491c1390e51 0x9e44dd4a0980ea 0x1216200848495bf)))))) (q (q (q (q (q (w 0x357a01dc03b14b1 0x163a574c3770e1a 0x57c6a64b0d827a 0x2e660878456967b) (w 0x290a5dec74d14d5 0x1d645334c038eb2 0x4e462f8d5e980f 0x2254420889f0fe6)) (q (w 0xa2e14583689843 0xb1e16382cb0c59 0x167447e809d1449 0x198c21742cb8b42) (w 0x128c521442f8cae 0x27ac3a6875914d6 0xee533803b18a7 0x2faa539c47b14e5))) (q (q (w 0x29ca5f5c4830282 0x179451a89d504ce 0x2ef2640c6970e8e 0x293a5dec69512ba) (w 0x29ca6d2ca250cfa 0x221a539c8411646 0x1b1c5784db98fa6 0x211c4348c1c9b9b)) (q (w 0x375642089f690d3 0x1ee6137876f0f71 0xd526ebc11902d9 0x1a2a6eec23f0e36) (w 0x1a2e53383c907f2 0x3374345834313a9 0x16a415a89bb14d6 0x2752345ca67144a)))) (q (q (q (w 0x209444e87230722 0x235423d80770942 0x1a8c6ec8563146a 0x1a2c51285a90a4e) (w 0x194c5338a590d06 0x1a5434b86f70de6 0x11ec51a468b8076 0x149c46a80770942)) (q (w 0x33765338a250b52 0x56411f813915bd 0x235403a81fb04fe 0x194c33e8561149e) (w 0x235653385a70722 0x102420f8d111289 0x2c8c46a8a251902 0x1fcc3ce87c71082))) (q (q (w 0x169c391889f112a 0x1bcc32986a30dee 0xe4434a86970076 0x1a2c4d0826714ce) (w 0x3622345ca5913aa 0x28d45128cdd0b3a 0x1a2c521855d0ac6 0x194c52c89d50722)) (q (w 0x1a5c37986f70d46 0x1a2e533803b0d2a 0x15ea351c4091ba5 0x1a2c4f548d58baa) (w 0x18aa345c8fd14c6 0x193a47ec62f1a1a 0x1f2c2a1426384c6 0x9a424185148a87))))) (q (q (q (w 0x299c3a6868a84d3 0x1f2c4ae8a6a8f97 0x299c3458c030d2a 0x1f3413287688d17) (w 0x1f2e1338a0284cb 0x1a2c52184a31bb5 0x4dc2004a0394ce 0x1d545014a4f825e)) (q (w 0x2ba2345c68b14ce 0x10609c80430082 0x9c6138878b0f6d 0x290a3dbc11f0d15) (w 0x280e4f58a67177a 0x314460686f31bc1 0x1a2c01d86950d2e 0x1fac31b4adf94ce))) (q (q (w 0x306c34583a715be 0x1edc69a816d029a 0xad410f83a715fe 0x290c345803b1406) (w 0x107c55089448f6f 0x158c37b4adf8812 0x299c1c28ade95d3 0x99c09f837695bf)) (q (w 0x1d1c2fc8a59128a 0x299c1c2869715be 0x28925dec9d50686 0x1d242ce8a63175e) (w 0x2ef454688950e66 0x1c5401d86950d2e 0x27542518a6b14ce 0x947)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,231979223440663917566649083371293077455485437705601028),(1,67),(2,565269),(3,19949194611137382822494212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,130868728892618215167950853),(22,515044718053547161499015979150),(25,887310291930628229),(28,6789194545579406041221),(29,1925297),(32,6937351633872806237982882082660359),(36,13208337187768711176199),(37,113944505377854945593819144),(39,128450951049373550557331463),(43,1013431975909269657),(63,178283314408939000453610389508),(76,299612623073582792313586130969),(88,1013431975908999325),(119,128149162370373057381564435),(120,93695551328666912121331753),(121,19275996696640531701629421660118761508),(133,7261357684282834028440857761620004),(134,1031423831812808851),(139,2109620692288900960889202582781972),(141,6789217058628868120709),(150,11437260579666835742739),(154,14647012062339038109700),(163,10604445847),(165,579423947584183263095757750431),(175,15099961385),(193,999920078253449373),(195,999920078253432979),(201,1013430876397371551),(202,123709018079389),(209,837758051981418645),(213,1712333),(221,66497856896837421320347788),(232,7121159369465303056526),(276,1085491220153893009),(277,1085491220153835665),(278,123709823770784),(279,11400340069371561164822),(280,1085495067438293168),(292,10773132750418941878276),(293,10773348923201055662084),(300,810742502202318980),(301,1026915284316102788),(302,1026919682631049348),(305,3991977687542609296293890848450006720660520964),(306,17613609726801645310645872814238875652),(308,108203325431501441642864647),(311,7261830578286269596025549368918022),(312,262474118076930293647676858374),(314,11678310534),(316,68915449876284992429301785),(317,1459210814321369092),(322,1008912431551160473),(323,109959283744857),(324,981897982155816976),(325,6936809037163536916628),(329,8892344075503711551645),(339,1806001728584532012),(343,732891939128536614101915607048),(346,129205569757308),(348,732897077100375133605813624840),(352,39555880051566729837314796909892382616970328309769),(355,107598678058756990325727277),(357,8670730898305182277719),(358,130870204740245898366582796),(359,8892402627796626940069),(371,7261357684282907819923501408944169),(372,36573991003988746660413476),(377,126941269622481847775969294),(399,107598678076773038438522948),(416,22972247214602081519443974),(425,11363464596172608667668),(429,1085491218744598681),(430,1080989263015518249),(438,8376892688969619483514553105850423),(471,123709823869082),(479,130870721258093759498174490),(482,222108194734179),(498,8633945525139679756445),(500,8633927506343123763357),(502,9335106447525364908189),(509,120960977199261),(510,1139543211641315501),(511,1013430876330533017),(512,1842008532686258180),(523,8633945526239057166495),(525,7121271962204766388360),(535,1058473463901921383),(537,1966315),(549,80273342496835),(554,887298196832829572),(555,896305396087570564),(559,1459208065542299652),(560,1459221259950268420),(569,1026932878649892996),(578,252563344724350999821138575364),(580,13826064583),(581,13423403142),(582,13826056326),(585,487333532955966191557898434356806246760452),(589,7121204408210355830932),(593,71032693806444541838270505),(599,8412620622303874842777),(607,8892375602350102446216),(608,70124818809619494066225312),(609,14027448510),(610,15053020595190753755202),(612,923326993851793540),(614,812120101642945084477869203524),(615,932334193106534532),(618,986377388634980484),(620,119860593524899),(623,307042983687519092713074475045),(625,107598678058756989990314020),(628,307042983687456031321362907180),(629,126941195970631135958433804),(635,887303695062114436),(643,13208337187768711651407),(648,126941269766614630185615374),(650,13208413748962578186278),(665,126035128835749417312296977),(673,2271892347914856037619194541916176),(695,762606126775057607192802918405),(728,126035018123768025208995866),(731,125908846977172),(749,62871706577752443885592712),(776,72845344589573134576918664),(787,13208413752811003355174),(792,1085473625686139025),(795,900821092691943571),(822,125351909728297),(836,128108407095337),(837,1925272),(838,13134604256868827963428),(841,1769982831532654650),(847,32519705027659348935003224510071125509804759826468),(849,11437841561061196996633),(852,13429734148748914294828),(853,13429788193594314162220),(862,1080994217999302828),(863,76171182126846890114384068),(864,1135037413527748780),(868,1648379043718479918),(873,131957436039342),(881,84931208287543697500405808),(885,72846599116807078686458016),(886,1139516820744765464),(890,3434472668208656014158568672651578567322386438),(903,262470492037476336092465086468),(911,1085491218744877213),(916,1022566885453503851782761398294),(917,113643491678306920319877161),(921,113643491678315717419524149),(929,103366625961301253300625427),(945,1751936540138848260),(946,125907571515539),(947,1769950938648330244),(948,1787965337157812228),(949,1013430875927609489),(950,129659876868988179732037639),(951,1823994134176776196),(952,3514711),(953,12654718666383810674710),(954,2089320948503085798942478038278166),(955,3514653),(956,124824616366432827151122451),(957,3547445),(958,15237262836703147900950),(959,129660319644891343849947155),(960,1751958533056086060),(961,1008926177124515936),(963,3318031),(964,3547409),(965,1769972931565568044),(966,126034501461787381667758092),(967,124826092160020613624643610),(969,869298092913451057),(973,3514649),(974,3547417),(975,3318043),(976,3416349),(977,1134991228737126452),(978,3547421),(979,3383583),(980,3514655),(981,3547423),(983,3219749),(984,1008928926910234782),(985,9335137999664684048585),(986,123709823869088),(987,15772065888),(988,487301631484059930168359232224634370834436),(989,3350823),(991,12618036865012607426579),(992,3449129),(993,3481897),(994,693273020434019437374643249160),(995,3547433),(996,126035017979635242799349786),(997,56830784621826346681037256820187799574),(998,1783483730447679532),(999,14499618272979467206722),(1000,1819512527466643500),(1001,1842030525603495980),(1002,14942340130748496445506),(1003,122407650373614628820762655),(1004,130567973429475023482552332),(1005,881448370804924729784841445381),(1008,2531609),(1009,1318510146938183532983522861252628),(1012,108202919607636519910301769),(1013,7416460413526540099737),(1017,3547447),(1018,124826092304153396034289690),(1019,15385134060406556999730),(1020,1801508028924248122),(1021,3187007),(1023,32038895686789422668677150),(1025,1013430876397641873),(1029,3547457),(1030,3187055),(1032,3219781),(1033,3252549),(1034,113945538413550667857018916),(1035,108202919607636520111628361),(1040,3449161),(1041,3481929),(1042,3514697),(1044,93091568025198314727579668),(1045,3219821),(1046,14610298737421724516418),(1047,139102985756733),(1048,13872496534515737878569),(1049,80273342496875),(1050,756685010740740136),(1051,1026900988382969956),(1052,900800198816596040),(1053,1085497268139319472),(1055,864771401797632064),(1056,3383639),(1059,732891939054749636707565772838),(1061,1134987379439861884),(1062,1080944183911415920),(1063,80273342496854),(1065,125731864331660682236395552),(1067,3514721),(1068,80273342496822),(1070,80273342496870),(1072,3416421),(1073,3449189),(1074,3481957),(1076,2231322579063421455341686649856038),(1078,3449191),(1079,3481959),(1083,684627416702812184),(1085,1085495067505451184),(1086,1008886589873487968),(1089,810728206269186100),(1092,657604719426961424),(1093,515043811359123902082040602744),(1094,15237560107816880586802),(1095,139104395944136),(1096,76473192036146037067686053),(1097,38884340957047103400135936313234882695),(1100,101167217795225),(1101,26296534901074886576562205),(1104,7221300422609028972431230869250068),(1105,2109620680803662948188856632287240),(1106,93996380831023166579408928),(1107,905324692319305875),(1108,1032473428561865710277509947433),(1110,3416445),(1111,1134992872366907445),(1112,3434472669205577010997255577311419464090288134),(1120,1085493419378811016),(1124,8892402629995583226032),(1125,8412544059460069523593),(1130,123708212748436),(1136,84628054247701536751951879),(1142,299616552156315041901262053417),(1143,119860593524856),(1150,59156568563266547544185103954687098884),(1155,11437274089915626545177),(1161,1648379043718479911),(1162,93694961046367352297766943),(1169,1022566885453503851782761398297),(1173,86441664383096057816621070),(1179,16980385988),(1180,711649014467035166),(1190,9298244508218461790415),(1192,28412155085398837223964697),(1194,13208364209366676987945),(1196,125352446599209),(1198,16980476129),(1199,1031425481885687956),(1201,1053966022829768839),(1202,7416248718502241697832),(1204,107598235332395619655786537),(1206,14942159953224739758086),(1208,8634058124478226407589),(1210,109962438058089),(1212,299612924825269208975067521044),(1213,139104127516845),(1214,1139542662422692044),(1215,693273021577830176428195479560),(1217,693282995252875096854754394120),(1219,1026940575633997924),(1224,68010194907105906859933842),(1225,20106926453279002998478375647793373209),(1238,810740302977540228),(1239,1212485),(1250,138551350984817),(1251,8892344063958369771656),(1263,3969690553638714945877731433676775144420655140),(1273,138554572800120),(1274,900818887359651892),(1275,103366958002694580072947734),(1276,931007078510614554231152771137),(1278,8052963392049588138169152433209348),(1279,107598567378292547061915721),(1280,101167217844357),(1281,15772156000),(1282,131949516365925),(1283,103366643671197),(1284,732891937394506634678946177041),(1285,138553766912117),(1286,132506252443855),(1287,1031427681110368425),(1288,125356406153333),(1290,72846488431839036399018144),(1292,1139542663026737372),(1319,15089828501747556081668),(1337,1022569908321500267456127115302),(1338,139103052955676),(1339,6936804533563372576901),(1340,1053948428495978658),(1341,1906764406486890619787100750528520),(1342,29319661174406345270697992),(1343,108313439240333),(1344,12618009843414641926169),(1345,869298094323474580),(1346,11363739315200122454036),(1347,2810185),(1348,2089320948503085798949074168365064),(1349,7261870192367526602085860060217366),(1350,3383607),(1351,1785005566613209239622736215719956),(1352,139104328909025),(1353,8781650083768622760094),(1354,8412616116501197168692),(1355,8633945523490613698722),(1356,93694038664126020943290390),(1357,10367493556174091599894),(1358,12617996333166656643094),(1359,11437260579666835972118),(1360,93694961032856553415680031),(1361,1076487868250661060),(1362,13490364549),(1363,762606125262424593148619759641),(1364,11363568183911840456729),(1365,8117252007752800960536),(1366,8744567407048492089396),(1367,833250051756654632),(1368,9297884160865784561694),(1369,833250047998459944),(1370,13208364209916567396422),(1371,14765432985),(1372,725145517147291678),(1373,13208377720165357969481),(1374,8892186424225972928654),(1375,139104396026076),(1376,8117432151737895780416),(1377,869283249036984350),(1378,1085491220154384585),(1379,139102986444981),(1380,13245014476742516326422),(1381,833250051756556328),(1382,2941271),(1383,2548021),(1384,1044961021121839240),(1385,1062975419631304873),(1386,833201119059836952),(1387,869294244422164616),(1388,833231906056503320),(1389,833265441161150488),(1390,15101173961),(1391,93700421859148141810868277),(1392,8412724170455587283040),(1393,9298185943824139755625),(1394,120960038019220),(1395,14764515349),(1396,8892402629996791070865),(1397,1085491220020011168),(1398,84122639728692),(1399,1080948033208582196),(1400,262470492037476332793191841836),(1401,9335138000211822485666),(1402,103366442524819),(1403,812120101089506725772176728081),(1404,8892199942722308997289),(1405,6936804533563641110676),(1406,1085497268139065519),(1407,869295894964723865),(1408,1022563257273840241868556894227),(1409,1013416029701980302),(1410,3189150858733424164177580376726053472253952017),(1411,2352974934330993490893130210467860),(1412,16979828884),(1413,93694961032856553415557151),(1414,103366625961301253300871187),(1415,3416373),(1416,80273342496888),(1417,120959433678995),(1418,16980025501),(1419,6641553030194527731764),(1420,725163659089330240),(1421,725165861937872960),(1422,1044936279962443912),(1423,2089338279360887753966861708214294),(1424,11437373169657520111635),(1425,3383655),(1426,2941285),(1427,13171443699621292458022),(1428,9335137999664684245168),(1429,16980385980),(1430,123709018071193),(1431,123709756276891),(1432,8892402627796627202245),(1433,1080947481573335064),(1434,13208332683068834390054),(1435,103367622126017478889357334),(1436,72845197092194933510815880),(1437,112713432014996),(1438,15100870713),(1439,89765140462371964467937312),(1440,11437508280944943357974),(1441,127558718398628),(1442,2892105),(1443,812120101089475198925517692953),(1444,9335106447525834768546),(1445,93091568025198314727579684),(1446,1139538264443166916),(1447,11437260579666835972134),(1448,11437274093764252966950),(1449,869299193499615293),(1450,1085498367650955437),(1451,623994626362167588914137268428),(1452,232759326963731764562383650841),(1453,70729281719427357939589277),(1454,623994626362167588914137006252),(1455,693273020434064477219409018897),(1456,84630747620963331917119496),(1457,8633945525140149616802),(1458,101167217877140),(1459,2695449),(1460,17281748935912820717348933904443293704),(1461,1785067471473744751977227037753366),(1462,1679508),(1463,103366515280836811043364889),(1464,58337681405931764137058449),(1465,84630304899105563357683734),(1466,93694961046367352297668639),(1467,711616573504430103),(1468,84931318724783519685705748),(1469,11437233557519181594646),(1470,84629862177247794328444950),(1471,1139542661885690029),(1472,812155162151920871509034844168),(1473,1044949476518207624),(1474,127558718095493),(1475,12617969311017995755542),(1476,66497856775239681491239059),(1477,62870636653085369849487502),(1478,99437395542479395497361416),(1479,287228385649131817761157406740),(1480,7416419872882147139732),(1481,76169411045734638519812244),(1482,93998262389909286474366996),(1483,14765162565),(1484,7342533808598675406980),(1485,107598678076773038303895588),(1486,869295894964854944),(1487,1085498367650930864),(1488,8892402626148500578480),(1489,1022571721747150195846537592854),(1490,579414276066945884368210755729),(1491,70729281737446154495590545),(1492,812122821762932697843678453768),(1493,84630304899092368748363784),(1494,62870636662092569238446216),(1496,8301940165559205372040),(1497,2150128559605231334346751075393563),(1498,66497856833787026402869393),(1499,579414276103839372515629858964),(1500,15101288596),(1501,869298644079460476),(1503,8412562077158187901096),(1504,579423947584183263095891968157),(1505,17281748995341499459303909360840900616),(1506,933435202624956471990024454166),(1507,15369576596),(1508,1085495068914524333),(1509,828754151395762311),(1510,828761847977156741),(1511,1080950779504418839),(1512,72846414577303799146496160),(1513,940872213290279999756806357052),(1514,101167217803417),(1515,1013430876196380832),(1516,1139534414541824160),(1517,596757828217290738655873466527),(1518,1085491220154278048),(1519,1013416031648350367),(1520,389300641935207681905832873525591345864708),(1521,828750302635278469),(1522,9933234309),(1523,103366442524825),(1524,105561505857633),(1525,7261949420530040947505289327067143),(1526,3088727),(1527,13909268418326325411862),(1528,855787295844065437),(1529,132505044238495),(1530,107601666485341776270606372),(1531,3166850113202627131669033295454382120826470417),(1532,981897982155882520),(1533,66497856896837421320347796),(1534,109959283810345),(1535,8301904129062719373460),(1536,139104396026044),(1538,1080973869248733255),(1539,15771377729),(1540,846777897163456533),(1541,13154820249),(1543,9298023808193663434908),(1544,105561505857649),(1545,812122821762932697843544236040),(1546,1031425481885515909),(1547,130856984756383),(1548,12885368873),(1549,10604437637),(1550,13208364209916567396390),(1551,66497856797758229383905413),(1552,933433389199257004003780124697),(1553,9335079425378516115624),(1554,812120101642945084477399400456),(1555,9298239956233342033961),(1556,900785902145167385),(1557,83570937241641),(1558,16980385940),(1559,9335106449725394895010),(1560,1135011022027219100),(1561,65976536735815),(1562,673463562728653939856134774792),(1563,12080062505),(1564,3825639465),(1565,83566709350441),(1566,138554572218433),(1567,139103321890969),(1568,1080973869852729385),(1569,1134993975838171159),(1570,8892199939423304261792),(1571,86868264411159),(1572,9335133490564545577141),(1573,8633945523490613641361),(1574,693273021061321334668216442902),(1575,693273020434023943173495128069),(1577,15772156025),(1578,8301904129062719357064),(1579,869296994543140880),(1580,11437260579666835718163),(1581,99516138307731),(1582,106115690315806),(1583,11437355158557612761110),(1584,8634089656273023344775),(1585,14765432989),(1586,108202698242201285109932073),(1587,108202698242202934377373737),(1588,131949516365897),(1589,7674777890300112208007),(1590,693273021577870709375000322056),(1591,139102046879864),(1592,16980222153),(1593,14905446628855839596585),(1594,881448370804924729788666847273),(1595,981897982156210240),(1596,93693817303195486557224967),(1597,8412706201693186064516),(1598,869298093987987615),(1599,53199119357155448965939336),(1600,7261949460125571345419613210484777),(1601,107599010140684363347304516),(1602,1802261),(1603,138546519089249),(1604,139104395690157),(1605,869298093987979421),(1606,138554572218465),(1607,2804229396311583113222),(1608,6004058762845019790684687427772454),(1609,108312969494662),(1610,812120101089506725772310945817),(1611,93693817303195487094300710),(1612,623994624701735414256933011580),(1613,28317776302989068642133190450579977017154502541316),(1614,108202698242201286787850313),(1615,869298644079050780),(1616,2454458795566284518677898422566920),(1617,881451091183166767883663024196),(1618,732891937394475107831146151941),(1619,55617081744409742328004743),(1620,732891939054749633958316810245),(1621,9297974246605583335548),(1622,84930876002923001273434120),(1623,17281748935912820717339926705188536328),(1624,13872496536165005303833),(1625,138551350992993),(1626,93693817303195486355972121),(1627,6937351635686232000508412083757078),(1628,3088743),(1629,1022566885453503855081363529753),(1630,139104395632813),(1631,130856783454367),(1632,252559716987521837668862312452),(1633,812120101569158100485777981445),(1634,1139532216391024760),(1635,119860593524822),(1636,13208332683068297371689),(1637,1085487370991116408),(1638,125357748551812),(1639,125352446599222),(1640,76473450475213402838253730),(1641,106115490029721),(1642,70730573144651400432124101),(1643,8634103167071704121492),(1644,2941239),(1645,17281282455350844531259953460212400136),(1647,129659360333134167904780296),(1648,93996048654502607250948104),(1649,8892384591956164354210),(1650,103366442524835),(1651,76473450475217251800096930),(1652,1080987064260829280),(1653,9335106464568936087714),(1654,869295895300300828),(1655,1080983771162443888),(1656,881448370804924729788667142221),(1657,13154820243),(1658,693273020434118519865450110998),(1659,16980517069),(1660,53198639737299335484866695),(1661,711616023815725079),(1662,107599010100150317097787465),(1663,131949784924257),(1664,1067478469435760772),(1665,262463237744553761983627837444),(1666,93695551342177711003418671),(1667,1652857348336697348),(1668,1765472634030112814),(1669,16108085391),(1671,72845197092193284243374244),(1672,767553956484439344097144332313),(1673,1013431975842226336),(1674,1013423729102028959),(1675,828750302635278483),(1676,14966907014),(1677,7416419879479216906373),(1678,106115020128409),(1679,8855464068462723014696),(1680,703177750449056501326776868884),(1681,6789194545579271716903),(1682,9298059812248247607377),(1683,6789122482486937452679),(1684,8892375604549595537584),(1685,828749752879423623),(1686,12027736547755672788998),(1687,60487094653075555714904357878188310569),(1688,262470492037476332790507159556),(1689,62569327548887949571621000),(1690,828750302635262087),(1691,8412544059460069523588),(1692,8855193826645483528232),(1693,7220825052424906872822396629721109),(1694,815243901531111464),(1695,1085498367919128657),(1696,103366958029716727928528918),(1697,139103590424749),(1698,16980123805),(1699,2231322579063310946033274303594518),(1700,12654934865557425012774),(1701,1802309),(1702,11274756136),(1703,15369732297),(1704,122058542817455),(1705,124523196739434889154707464),(1706,8892393620598513279152),(1707,107598678099293235598630948),(1708,1013431976714690761),(1709,1085491220154228896),(1710,113643491678306920319852585),(1711,103366404595866019574505497),(1712,8302034753246813757597),(1713,2454458795566284518677898422566932),(1714,3088695),(1715,1802373),(1716,1013431976714576025),(1717,255046176938117856474140295190),(1718,7121298999746992775313),(1719,255044967753976253774043537433),(1720,123708817047700),(1721,132506050871471),(1722,8377402722381794246931837765337110),(1723,8191210148874247463062),(1724,15200662116070236815416),(1725,1026932878649892999),(1726,120959769223301),(1727,7416419872881677353108),(1728,9335137992517187502299),(1729,12751593567),(1730,8892344075504718184593),(1731,933440038918602798459466858518),(1733,15973466207),(1734,72846562344937564032016560),(1735,13909340484167639949353),(1736,8301904132363334844569),(1737,1139543212447015076),(1738,123709823778911),(1739,11474419813180907388984),(1740,767581162075073007428059963416),(1741,130856984895678),(1742,132506252337342),(1743,11474370266987869519910),(1744,13909097263396060184598),(1745,762606126775057607192803090452),(1746,1085496718449737800),(1747,9335133490565619351724),(1748,693273021061321329719944331281),(1749,1013430876397641881),(1750,1067459227310989472),(1751,7416460411875863240837),(1752,132506051010750),(1753,864795044384989340),(1754,16980385813),(1755,138551350993009),(1756,1652879341253935148),(1757,120959769190533),(1758,93091900089111838659616788),(1759,93092785762510957781098546),(1760,70124818773587398310961287),(1761,762606125446892033885715275796),(1762,16979828889),(1763,762608847411554062319732629524),(1764,120959433875589),(1765,68915449876284992362192921),(1766,18777597050402363529304283675741339692),(1767,1031430430090764457),(1768,693273020434010430175254290440),(1769,11437373172956055117849),(1770,124825391300854247923982358),(1771,828750302903738518),(1774,93091014622876103306788905),(1777,113643491678315717352423449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742546,get4 s2742546 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742546 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc07c82cb18a9 0x2a34587889506ae 0x111c1e48adf0fda 0x128c4d083ab0892) (w 0x87c4ea83850686 0x1edc4dd87151406 0x290c3458a670076 0x363451242cb946a)) (q (w 0x1a5c32e866314c6 0x290c533803b0d2a 0xb2e52c82cb0ca6 0x299a251c6830de5) (w 0x99c52c47b798a6 0x16642f5813f0e52 0x280e44a8a670596 0x26ec3db874b0569))) (q (q (w 0x362a15ac2cb14ce 0x5043b449bb8812 0x290e60382ca944b 0xd54640823f1b49) (w 0x31f437983c914b2 0x1a5434b8adf040e 0x1fcc1a1868b0076 0x2c8c420889f0ef6)) (q (w 0x26845018945112a 0xad438a8733070a 0x275453382cb0b32 0x422219c7b70866) (w 0x1d1a084c7630f22 0x134c34b8aff0bfe 0x1804345803b09ae 0x27ac56f83ab0596)))) (q (q (q (w 0x227c3f9868b1486 0xad438a89d50e66 0x10cc53382cb0b32 0xad61368bea8077) (w 0xb2e17582ef0c99 0x9fa01dc03b1469 0xb0611f86250582 0x74a219c2111bad)) (q (w 0x10bc52c41d380b2 0xee533803b0ca6 0x10be034813702ad 0x134e0f381331ac5) (w 0x293c20084830b21 0x1a2e2fc8d8489af 0x1a562e585d918ed 0x105234bc0750505))) (q (q (w 0x86449f47918ffa 0xf4c1a947b78402 0x15742594945847e 0x27562f88bf89343) (w 0x27044db8abf1379 0x280e63a87d093d7 0x28d647386ed1205 0xf12521c01d1949)) (q (w 0x11de23b847b0faa 0x270a527c21315d5 0x1ce252cc90f07f2 0x1d02531c72707a2) (w 0xec4718903185e 0x29ae39d864094cf 0x29220ccc1990855 0x223256fc9b5158e))))) (q (q (q (q (w 0x237a5d7c3730776 0x2eec1b54bbd97be 0x2afc4eb4bdf874e 0x300e2f5894a97d7) (w 0x26b632080351359 0x301e11c83db06a5 0x1942606c13d0b21 0x4ec3bf4c5184ce)) (q (w 0x4f462c413b82ee 0x314e56389e88eff 0x1004014802104fd 0x1aec12c4c599642) (w 0x29e601d8a788d77 0x224a15dc03b0575 0xec20b48938076 0x224601d8890882f))) (q (q (w 0x2d725adc03b16b5 0xec1f64b5d8076 0xfa601d83e887db 0x2d8a35fc03b0d7d) (w 0xec1f24b638076 0x2d5e01d8b5687cb 0x52a5edc03b17b5 0xec617414b8076)) (q (w 0x2d2601d8b48985f 0x3a5d2c03b1749 0xec5d3400f8076 0x312e01d8c4a974f) (w 0x6200ac03b0029 0xec4b140198076 0x31d601d8cd092c7 0x3352640c03b19ad)))) (q (q (q (w 0xec5db4ca58076 0x334601d8ce2976f 0x339a5e8c03b17a1 0xec6754cd58076) (w 0x2a5e01d8a9699af 0x25c2630c03b18c1 0xec5e049718076 0x2ebe1a48bae8077)) (q (w 0x212a5e0c3a711d1 0xc1c13e4cdd8286 0x83c46f4ce3846e 0x220a561cac311ea) (w 0x2b7c4f24883801e 0x3c00c885895bf 0x231c6c289d699cf 0x343600c884a99d7))) (q (q (w 0x15442a28c61001e 0x6400a885c9b13 0x26c25a4d8d801e 0x375e3668b629b4b) (w 0x1102114c2210451 0xfbc53c4dd79bae 0x376e22384491bb3 0xcb45b18a790885)) (q (w 0x12fa6edcddb0642 0x220a25fc09d0d06 0x29e26efc019002a 0x37862218449065a) (w 0x19fc12786b10c85 0x227c3f98aa09bcb 0x3400988589bcf 0x2a5c21f4de9802e)))))) (q (q (q (q (q (w 0xfcc1b24deb882e 0x2be666a8af89bdb 0x37be00780191069 0xf9c53c8a97088d) (w 0x2be26f0cde107ee 0x35ca57cc3f319ca 0x37ce5a48df18846 0x18943164df586ca)) (q (w 0x37e621182ba9bef 0x3432024c04904dd 0x271a137c00f002a 0x1ab43214d0d813a) (w 0x37d45224dfb8cfe 0x37f611983669beb 0x37d66fe8df5127d 0x7626ffc6250c5d))) (q (q (w 0xaec21087471a16 0x35de2118d769c03 0x3802701c6c30e8d 0x1a0c6aa4e019aee) (w 0x37ce6f987409c0b 0x134a703cd851199 0x31406d44d38742 0xc9419782ba9c13)) (q (w 0x3836341829d1c17 0x378267ac13319e9 0x83c4994e0f8756 0x4cc0ee8d629c23) (w 0x244270ac39d1c27 0x23aa70bc21f0426 0x17c2464e19946a 0x17ec2fe8c769c37)))) (q (q (q (w 0x382c36686f69c3b 0x1cfc27783eb1692 0x6a70fc6b30e7a 0x38860078019002a) (w 0x1e0a711c7250b61 0x37d470f85fb0bfa 0x37d649f896f148a 0x38962ae86830df1)) (q (w 0x8c2549c6d31525 0x37ba713ca1d0d06 0x546734def802a 0x37ae0c08dea99cf) (w 0xcdc0594e298372 0x38a40da843f09f6 0x2732059cdeb082e 0xe446b1443f9c22))) (q (q (w 0x1a0c5518e2489f7 0x2a5c1514deb8672 0x38461298dcf0d02 0x52a714c32d082d) (w 0x21c14c4e2b952e 0xbd414c4e2d84e6 0x152c30f4e2f9692 0x38be1b08e2e9c63)) (q (w 0x75a676cced12b5 0x5145884e339a16 0x2bec0594e358286 0xaea059c3f114ee) (w 0x17644774a07940e 0xa8a2ecc5f50be2 0x357a53bc683064a 0x4e40aa4afb9a92))))) (q (q (q (q (w 0xce46eb87469a93 0x329e6538b109baf 0xc9471bc6cf0ded 0x23ba71ccb490e76) (w 0x7ec46c4e3b8bf6 0x38fe0298b109c7b 0x18f6356867f0c79 0x258c14c8e2f1aa1)) (q (w 0x1cf45a486b904e6 0x212a6a8c2530e82 0x9d2717c093010e 0x9ac3264e4180be) (w 0x1740e94e438d8e 0x39161fd88ee83a7 0x1282723c7f31681 0x306c0194e499046))) (q (q (w 0x1b341928ba08067 0x1abc23286429c97 0x17c42fa88ee9c9b 0x38ee2fe8e3a9c9f) (w 0x3122728c4211c15 0x1b345ae4e53941e 0x395e1f283f51cab 0x149c46280770941)) (q (w 0x3372462c61f1b0a 0x144c2464145828a 0x355a289c4b9097a 0xbac3ff4cdd846e) (w 0x396e2a588ee9cb3 0x38ca72ec5570c45 0x13bc26188ef165e 0x1d1c107861d0c42)))) (q (q (q (w 0x23ba597c41f0bf2 0x79c0aa4e338be2 0x8441f284489cbf 0x8cc11a829a9cc3) (w 0x120c2408d309cc7 0x399e06380e29ccb 0x39a62e485d711dd 0x3782735c75b14d9)) (q (w 0x27bc56c8e6d840e 0x39be480898504ee 0x297455a8d050d91 0x291c5ec8a289ce3) (w 0x39d609f89d89ce7 0x1ecc71d4e779292 0x1d1c3688e448f67 0x1d0435c83ed0846))) (q (q (w 0x38ea722c9850e7a 0x3916722873d0d72 0x397a5a9c40916a5 0x17f46734e5f8266) (w 0xfb43a04e798bf6 0x8cc31e89809cf7 0x112471484429cfb 0x2c8c2494e29841e)) (q (w 0x1dce3b9858e9cff 0x39fa740c0791825 0x18b4433885f0f8e 0x39fe1a18625047e) (w 0x2eba741cd4314f1 0x7ec5af4baf951a 0xe661cc8d4c96bf 0x2282458cc071161))))))) (q (q (q (q (q (q (w 0x29e2417c353105e 0x1f840ab48a18d6a 0x3a1e107892e9d0b 0x18fa744c8a10e7d) (w 0x29b235dc63b0d76 0x18fa745ca530cd6 0x28f2235c46b04ae 0x3532746c9990ce2)) (q (w 0x364c4b94e8f8736 0x194c119894f0ce2 0xd761ae8d1e9b27 0xa8268fcc411329) (w 0x28f2748cb1d152e 0x2c72334ca450cd2 0x2bf258ec967013a 0x30041f38c2f19a2))) (q (q (w 0x256433b8a5b0d5a 0x2c7257ec9770ca6 0x267258ec8e30756 0x2741504e9395fa) (w 0x3a5e60089409d2b 0x2fde0d080a917ed 0xdda74cc1331291 0x367e38086fd1b3e)) (q (w 0x3a6e4eb8c01139d 0x3a765228c011479 0x19dc13b8d931301 0x3c00a88389b27) (w 0x4cc21f4e9f8032 0x1f841a9443f8272 0x294432e8a4a9d43 0x22c617188b09d47)))) (q (q (q (w 0x2d32752c3851051 0xb44379446588ca 0xcac5d64b4d8d6a 0x37de32d8df69d4f) (w 0xd141314ea990ca 0x37e2131c70b068e 0x17dc30c4df98842 0x7e46574eab8a8a)) (q (w 0x17f474f4caf80ea 0x1a40ac4ead8bf6 0x3abe278897c80d3 0x2dfc758c3c10805) (w 0x3abc39e4b7f8e82 0x5f62d7817c9d5f 0x18722d7c6c51b99 0x8e41aa4dcd9c66))) (q (q (w 0x2060408b109d67 0x393201bc03709ed 0x196c4b444f78cfa 0x27fe33589fe92d3) (w 0x1cca3f5c3a70fd5 0x83434547338e2a 0x37b61d28dec8d17 0x3a9257cc3a515f1)) (q (w 0xb142744e4d8e2a 0x23b638988ec89d3 0x15ba5b7c56b16dd 0x16844c1456f8e36) (w 0xae633282b89307 0x34426aec7151ab9 0x113c2424d11871a 0x4ee2b6813a890b))))) (q (q (q (q (w 0x281a708c3a51c21 0xe946ed4a0787d2 0x3a0633c8e809bb7 0xb9a736c3ab1cd9) (w 0x114c23b42e78702 0x11de2d084d288a7 0x2ca269c3a51bad 0x113c73240b3874a)) (q (w 0x16be34785ae9baf 0x21a2697c65b1a5d 0x40c70a48698cb6 0x399632d8e7e9c2b) (w 0x2c12249c23f0925 0xea41b24b0583be 0x1a7e346869e9cff 0x3c240bc659102d))) (q (q (w 0x1a4422940f18702 0x2ce10080b288a7 0x3992348c5a11c29 0xe042494e158e36) (w 0x395e1fc8e568927 0x2fe24bfc07b12fd 0x34c2732c5fd0bf6 0x1be2039c53100e6)) (q (w 0x56a752c5470d9e 0x1f9275ac1f900ee 0x1f0c2494ea99d52 0x160c6284eb79646) (w 0x99c3f6886b06ee 0xde42c1864e9d73 0x2dd275dc7ed10d6 0x39443a348a5914a)))) (q (q (q (w 0x193a75ec6cb0462 0x1cc24f4ebf99b2 0x37ca039c6790932 0x7bc0aa4ec18bf2) (w 0x3b163be87949d87 0x344a6e6c22d1b99 0x39cc6e68e690bea 0x1af2734ca471452)) (q (w 0x1c2c5b54e73865a 0x2efa57dc13915f6 0x1ef46484ec787d6 0x6640e24c918e52) (w 0x1fc454687a9100a 0x64441419983c2 0x17d4441c5f112c6 0x3b2e71d8ebc9d93))) (q (q (w 0x1b3421187b30e8d 0x3b365a483648f67 0x25644cd86571339 0x26643328a3e9d9f) (w 0x197433289a29da3 0x266433b8a449da7 0x310469c8d1e9dab 0x347e6c9894e9883)) (q (w 0x34e667785c917d5 0x26de4db86571371 0x23e2570cae1147d 0x1d026c9c8f70cae) (w 0x195c4bb4ed79692 0x195c5104ed992e6 0x198c5254edb8cde 0x3a8a76ecedb143e)))))) (q (q (q (q (q (w 0x1d645224ea3940a 0x17c46774edf8eae 0x289c32e8a209dc3 0x2c3c430882e9dc7) (w 0x2a6c0aa482f847e 0x37ba097c56d025e 0x1cf254dc5cd0bba 0x22c4617497b92f6)) (q (w 0x6f2458c3c914b2 0x22c2772c0ab0246 0x274c4ab8003084e 0x33162e68cc49163) (w 0x1e62773c2f50575 0x3ad403b853d1c92 0x17342ee8e209c93 0xf2c1eb87d09d6b))) (q (q (w 0xf341ed87d08797 0x27fe4ff882c9dd3 0x12f2775c4ed08e5 0x44c5c44eed8abe) (w 0x368e38d8da29713 0x5041bb804d166d 0x3bbe2f08e7a809b 0x3612614c5a11851)) (q (w 0x6422a4ef1842e 0x11c423684d9002a 0x329665285789de7 0x3bd61ce839513dd) (w 0x3bde035847d14f5 0x127a021c0430909 0x4dc0344ef989ba 0x60e2f0818280d3)))) (q (q (q (w 0x8fc000c2390001 0x36a60fc8da88473 0x8e600183430471 0x10a77dcc2d1235) (w 0x10e2c785910bd2 0x17fa5bbc13916ed 0x100a77ec4c70996 0xc0844eff8786)) (q (w 0x2c362b68b0c8213 0x3c06087811d10f9 0x3ba206ec0bf01b9 0x22c43a04f038ede) (w 0x31e2458c98d1386 0x115449b4c798282 0x3c00c84d91e0b 0x8b44478557002a))) (q (q (w 0x3c1e2e98aeb0c46 0x20be4178ae71151 0xd4a784c0f90af5 0x1dba785c8a915ce) (w 0x3ba677480ff020e 0x1d02786c3431bb9 0x29d61e483d314ea 0x8c4787ccc50ae9)) (q (w 0x3e4402842b060e 0x103c5508b8f151a 0x3c464ec837f0d06 0x1acc1e18e3b03a9) (w 0x1d0466b8e350576 0x26146dd897b0e7a 0x17747658cc49e27 0x26143d98f131d97))))) (q (q (q (q (w 0x11d45684f138d06 0x1c6c3b8859514a6 0x2a8478887f10dfe 0x3c4c4a4840f027e) (w 0x27641bf809d0d06 0xa8c0b3857495a3 0x2afc6dd897b04ba 0x2743418231198a)) (q (w 0x3c4e71d87469e23 0x1cf278ac6b30dd2 0x89c2108f151d96 0xcec1928e0b1dde) (w 0x2b4434189851e22 0x89e53a8427069a 0x1c6c11f8ea91bb9 0x2afc39e8a530d32))) (q (q (w 0x189411f80f295a3 0x1ab4529871b0cb6 0x8c437883070d32 0x10a413e4ea98d96) (w 0x1f9458787c31d76 0x294c312823f1bba 0x332c75486530cfa 0x99c56885cd198a)) (q (w 0xd0c1bf8227134a 0x18343008a7513b2 0x28a42cd89010c0a 0x3b2e2cc8a5d0b2e) (w 0x269419c8f111bc1 0x27bc4c2890115b2 0x42e08586c89e23 0x1f7c5878b231d72)))) (q (q (q (w 0x19f4529823f1bba 0x332c2808ea90ca6 0x1b5456885cd198a 0x30dc4ec82670686) (w 0x2c941734ea9869a 0xf346008a531a5e 0x276475483c907b6 0x351449386d50e5a)) (q (w 0x22cc415880d1e22 0xd34396875d116a 0x3312415c9ef0daa 0x16c2ba82751d4a) (w 0x10f471b4d2f82de 0x20aa752cc2f0e76 0x165c514859b1d96 0x3a42415c59914ba))) (q (q (w 0x1d943408b1104e6 0x31c44be4ea9813a 0x1d041f38c2f1d52 0x12f2754c9851b76) (w 0x3a0c23386810986 0x18ac36b864c9d97 0x1fb43f7886110de 0x2fda78ac6250caa)) (q (w 0x1c6c3d088611a76 0x1f4405382cc9a77 0x2fdc1a781070ede 0x120c31588670f4a) (w 0x193432786db0dae 0xddc2088d3b10d6 0x11540738f1506f6 0x97c139845908d2)))))))) (q (q (q (q (q (q (q (w 0x148428d8305096a 0xb8c36884c30e8e 0xf246178431087a 0x189432a871b0a02) (w 0x2f82166c13f0686 0x21843d4862d048e 0x97c1bd87ed0fe2 0xb6c22082990812)) (q (w 0x1a6435e82bd05aa 0xd0c09f82cd0e7e 0x195438d8ecb1bc2 0x294c4ec834f8c4a) (w 0x3aa42ee8cc51d96 0x37844a4821b11b2 0x2b644d28e6d013a 0x261453289010006))) (q (q (w 0x27bc6a2892714da 0x3ae436d88468c9f 0x19843f28b0f0f86 0x385269dc2670686) (w 0xf24083873f0d32 0xd0c69d8ddd1b46 0x294c1a689d9186e 0x34ee6a2892714da)) (q (w 0x2c4475cc08918d5 0x119c2618bc7023a 0x33142b94f158eca 0x3c5674184671e2a) (w 0x1d6c4f7864f1a76 0x28a452e882b14da 0x182c2cd8901130a 0x181430685970b32)))) (q (q (q (w 0x3aec21488469057 0xe4c3f28b0f0f86 0x37da214c62504ce 0xfcc541484790c2) (w 0x34ee3ad89ef1507 0x2741928d2f0541 0x2b2c4d28ecd0d06 0x2fda697c9bf130a)) (q (w 0x2dd40cc8ebb0f42 0x17f44a4813f081e 0xbdc195852511b2 0x129428086f7060e) (w 0x302c662873b0956 0x2c544938a65156e 0x2d2436682e313b2 0x2a0c4f78387130a))) (q (q (w 0x189432d89d904ce 0xda20cccbc714a6 0x3aee55284ab84b6 0x1b240bc830f1b71) (w 0x32f40cc8eba9e2f 0x6665368bc704ee 0x32f451483c91d75 0x3c5c2154f1984ee)) (q (w 0x20144aa8cc9038a 0x1fc4546886f0f52 0x4fc2078b750fde 0x299417187b31292) (w 0x1ece133838714da 0x6643d98b491d75 0x2c5449380031e32 0x24044c28a8313de))))) (q (q (q (q (w 0x294c13b89d9197a 0x29745148a6d178e 0x2bb469d8a6d1a5e 0x166c48089bf1452) (w 0x18342cb85990c16 0x38620ccc82b0c0a 0x2972302c8ff0eb6 0x27bc6f081db0c9e)) (q (w 0x17ac56c89a5130a 0x39b475489490b76 0x26144f789a515b2 0x41c2b7460b829e) (w 0x15ac29a8dd70c1b 0x2cdc586858f0c1e 0x22743bd884110ae 0xe14399889f112a))) (q (q (w 0x29844eb8bcf0686 0x348a327c9470bd6 0x1d04394825d087a 0x16ec44a8dbb12f6) (w 0x2f3c32783850e66 0x1a045288a5b13ae 0x249404e834d0ca6 0x251c2f581db1a8a)) (q (w 0x378410d88d71cda 0x25f23adc3ab1302 0x193c2dd8eaf1706 0x35144928ea314a2) (w 0x6ac2b4464f94b6 0x193c2338ecb097a 0x76c10d88d70eb6 0xeac7368de1013a)))) (q (q (q (w 0x1d544c089ed1346 0x15a60cc86010c16 0x3ca305c9851e29 0x8fc38d88690dae) (w 0x2c946ab464f8c4a 0x193c36d86df12aa 0x29744ec8c3704ce 0x294c38d823f0cda)) (q (w 0xd3453689ef0c16 0xd1c647475b8ad2 0x1cfc1e4835506a6 0xba4134869909ca) (w 0x227c3bd88ed047e 0x199439188951646 0x1f2a134c7150736 0x15ca1a3c9d7179e))) (q (q (w 0x17ac1a347b38b9a 0x1ae439e4347928e 0x17f467785dd0f97 0x99c1bb812b1c02) (w 0xd1c10389d70686 0x29446a184670f66 0x22543f9884104d2 0x123c3328723113e)) (q (w 0x296c4c0839b0e2a 0x15a43ad875513da 0x1d6473543478332 0x11642dd85728ad3) (w 0x208c42884990c1e 0x164a3adc8451082 0x11ec415c75b1cea 0x14e40cc8a5d0cbe)))))) (q (q (q (q (q (w 0x76c53683471452 0x2b644f789851bc2 0x269473789490bd6 0x211a541c569029e) (w 0x2cd4327886b0dbe 0x8fc4ec8c3704ce 0x19e41a68a530e36 0x20aa423ca5d14da)) (q (w 0x14e44a485eb03c6 0x11ec6a2892714da 0x33143e5482b94ba 0x31423e5c5fd1c76) (w 0x3804361812b1592 0xd0c13387cb0e8e 0x20ac10389d9186e 0x11ec4238e831a86))) (q (q (w 0x26141a6819914ba 0x29b4541867913de 0x20ae2b483471452 0x2f3c3998bed166d) (w 0x11ec4a385eb13ae 0x26047368c6914b6 0x99c4eb4847944e 0x29ca541ca51166a)) (q (w 0x99c564cc511b06 0x11ec5418e8313ae 0x357444a8b231302 0x211c4d18c4114b6) (w 0x20ac3aa8a2713da 0xd1e2b48199068e 0xd5c15a8e431e05 0x2c3c4208b230ade)))) (q (q (q (w 0x33d409787970f2a 0x18944ec83430706 0x284c529871b0caa 0x249c0818a6d14ca) (w 0x4be4a48a5d1a8a 0x12cc551851b0e8d 0x1ecc23288ef0986 0x4bc74184670d02)) (q (w 0x7c44c289490bd6 0x1ffa097cd45124e 0x374c72187ff87b6 0x2c3c5468b2306ae) (w 0xe0c0aa87970f2a 0x1c6c08181390686 0x23ba415c6250caa 0x1d1c55184650986))) (q (q (w 0x119c34087cb0f66 0x107c4ec882b14a6 0x29b4532812f037e 0x27bc6a2892703e2) (w 0x1d6c540412f94ba 0x249c0f889490bd6 0x29b432f85391a8a 0x2e8a29cca5d08f6)) (q (w 0x1e543e588479c06 0xe0c415815514a6 0x6fc20f89d90272 0x28a432f847b0a72) (w 0x29b45328a5d025e 0x351449381f10206 0x1ca2097c90113de 0x3b140aa453984ce))))) (q (q (q (q (w 0x20ae09c834304ce 0x7c40818a5d13b2 0xe644f78d45124e 0xd1c09789a51202) (w 0x3a6a097c1990ad2 0x19141ab8cb50792 0x2a344208a81153a 0x1e5c3ca8a05161e)) (q (w 0x4cc2f58cf50d22 0x23fc081839d0e2a 0xf6c72c439994b6 0x39346e98a0586ee) (w 0x1e5c3ca8b0f151a 0xe7409c834302aa 0xe644eb8a838206 0x351449281f114c2))) (q (q (w 0x4bc3aa88ff13da 0x4be0cc8569068e 0x2afc52986590eb5 0x2104428860f0b76) (w 0x11ec46c85930a76 0x3c446f08a290436 0x109c4c282770756 0x25240f185eb029e)) (q (w 0x25521a3cd45124e 0x294c240823f0216 0x21bc3b8860b0b26 0x1dd43f787f11452) (w 0x2694133838106ee 0xd341a1813f068e 0x25242f58a5d0daa 0x368c08384928217)))) (q (q (q (w 0x1fbc58787c310de 0xd1e1c083430fda 0x45c3f287c318b1 0x2c843b381070ade) (w 0x196c312834718f2 0xe041338343047e 0x1f2c6d88cc48733 0x26941cc8a53157e)) (q (w 0x27640858e6f083e 0x109c52e8a13029e 0xd5a085cd45124e 0x104437f87d307b6) (w 0x210465d858f0826 0x33d43cb8795161e 0x4cc08183430706 0x92a3adc5eb0c17))) (q (q (w 0xd4c0cd871b0046 0xa941da83b906ae 0xddc175875b082a 0x1e845878a8d1ba6) (w 0x20ac0aa87970f2a 0x276409c83430706 0x42c480810303e2 0x22e43d787fb101a)) (q (w 0x1d7449388b51166 0x66439684271a8a 0x2974532812f0daa 0x3e458489268047) (w 0x32ec3ca8e5f19ea 0x28a2085c5eb081e 0x27dc5298dfb08ce 0xd4c554871b046e))))))) (q (q (q (q (q (q (w 0x2694587884106ae 0x3b0c41587970f2a 0x92e1a181390206 0x1b3421186b31e25) (w 0x249c2f08e7b0e7a 0x261408589490496 0x3bd44ec81fd14ea 0x294a085ca5d13de)) (q (w 0x944d28bc70926 0xd5c1aa822701f2 0x163c23d86ff1452 0x1f0c43787710b26) (w 0x1fb43f787f1161e 0x17ac0f5813f122a 0xdfc1a18a750c02 0xd5c002849883d7))) (q (q (w 0x216c42a877b1042 0x149c529860f0e36 0x1bcc37b86530cfe 0x382c15d85bb0d6a) (w 0x1d1c211842119ae 0x28a4477847b0d96 0x26143008227111e 0x38ec1bf834314ea)) (q (w 0x1667b81eb1292 0x1b2c3a38e510de5 0x2afc356867f198a 0x89e67b8e3b130a) (w 0x1b2c66285b911dd 0x1fe2125ccf70e8e 0xb0c44683bd054e 0x10241ba842b0b0e)))) (q (q (q (w 0x6840ce81750496 0x2a343bb88071a0a 0xd5c3ef87e7161e 0x297453a8a650e5a) (w 0x3c3a125c37f0686 0x39c2153c7470d96 0x210459182b51a0e 0x1264413881d0fe6)) (q (w 0x194c514845908f6 0x1bdc3798ccb0aee 0x173466286b50d96 0x108466b8e0b0576) (w 0x3fc08382a70846 0x1c6c312824b01f2 0x179c301822714a6 0x1b5400286070bd2))) (q (q (w 0xdfc1a189851426 0x24040f589491c76 0x33dc0cc8a5d0216 0x8c4f781f7025e) (w 0x1bdc2a788d8800b 0x1cfc21582d1062a 0xaec54686b5100a 0x1024211842101e2)) (q (w 0x2b4466286cb0e8e 0x26140fb8005134a 0x38ec1bf834314ea 0x42c48081eb1292) (w 0x66401189ef14ba 0x249a002c12f19ee 0x42c48080051b8a 0x27640cc812f0046))))) (q (q (q (q (w 0x19145408e96800b 0x210472683770792 0x1e5432b8b0f151a 0x7c40aa8d630f2e) (w 0xe141a187150206 0xd446b1402396ee 0x247434c865705d2 0x1c541e48c010e7e)) (q (w 0x5543f08e4c8217 0x20ec75a41eb870a 0x7de55f86ad0cfe 0xb2c20882431935) (w 0x1dec5918cbb06aa 0x32c444f88950fe6 0x7dc48e86570c4a 0x42c0f5810501fa))) (q (q (w 0x248448285eb03d2 0xe141a187150046 0xce45bb8d450006 0x1342098270844f) (w 0x32ec39483db079a 0x1e540f58a8d1082 0x17ac0f18cf50206 0xd0c52b8943123e)) (q (w 0x242a026cb77070a 0x35140268023044e 0x32c46b28cb4809b 0x8c3328267120a) (w 0x247a011c3850686 0x8c57e89430d22 0x8e6a28715009a 0x164c307849111e1)))) (q (q (q (w 0x210442b86830c56 0x225444e86f910c2 0x29e436584c3112e 0x1ad45fc87230c4a) (w 0x17346c988f70d32 0x1d04600873f0b76 0x13619c88f919ee 0x225c2c986450e65)) (q (w 0x1f7c58788410e52 0x23245fc4227870a 0x3e42ba85cd0e76 0x30bc53c86cd1c9a) (w 0xce402683c907ee 0x89c1c2871519ee 0x2f14391404d91f2 0x9c6332824b84ce))) (q (q (w 0x78c09f804d11ca 0x23e446e88df0bd6 0x35141c287150046 0x347c73e8ed88047) (w 0x238c49689090d22 0x351438a86d50046 0x300432b8a4c8047 0x7ac54183c914ae)) (q (w 0x1c5408181f11ac6 0x1b22026c139070a 0x245c71088170a02 0xa744428683111e) (w 0x3f403182370ede 0x358c0ac8355020a 0x1c5467b86d50216 0xad43bd879d0006)))))) (q (q (q (q (q (w 0x225459182cb1082 0xddc12f86251ba6 0x195c658889f0fe6 0x351419c81f7123a) (w 0x42e1a183850272 0x22f461780c51579 0x42c0ed81fb088a 0x227c3f9837704be)) (q (w 0x7dc48e86571962 0x35141c283430672 0x32c2085c139083e 0xd0c33282671b42) (w 0x42c48541f7870a 0x13448f81f71212 0x1360df8d450272 0x30bc5fc85cd0e81))) (q (q (w 0x42e47186cd0d96 0x1340858e650e8d 0x8e67b8023083e 0x1d1c2908e2d0195) (w 0xd543668305046e 0x102422083c9185e 0x1fcc3948aa104be 0x4fc1a1889f112a)) (q (w 0xeac6f0821b0672 0x1cfc4508440809b 0x130c25685648217 0x8dc37c85770546) (w 0x39341aa86cd01f2 0x42c1e48c2f0862 0x86c02687330ca6 0x33dc1d583391bc2)))) (q (q (q (w 0x1361c283430e2a 0x267c4cd8cf115e1 0x183c24086470ad6 0x164c2c7826704d6) (w 0x2184420872910ae 0x1c8c44b8895113a 0x1cfc2dd8ecf0d32 0xf6c1e687411802)) (q (w 0xc1c287150792 0x90c5e3899a854f 0x11ec4cf87d1132a 0x99c13584110ede) (w 0x1ca455082b50b26 0x22543f988411646 0xe1438a8723113e 0x3b3a161c13f0006))) (q (q (w 0x41c1618975178e 0x39341aa80f901fe 0x4fc113804d054e 0x1c5430085eb03c6) (w 0x11ca153c3850686 0x18f4019873b0946 0x3e411b85770aea 0xd0c38a8e4d06aa)) (q (w 0x2502161c3c9070a 0x194c32b86f30d5a 0xb0c58788970e66 0xce40858c2f0d9a) (w 0x2502161ccf70756 0xf6c1e68c0105ce 0x362c53943b98792 0x2f1c617893b0d9a))))) (q (q (q (q (w 0x39344a080f91802 0x3c420483b91bba 0x22543f9877b1646 0x19941338723113e) (w 0x1c5415382c3125e 0x32a153c3850686 0xc1432985211b82 0x1b3412f87330e8e)) (q (w 0x30bc2188729112e 0x42c3ef8b0f0436 0xeac19c804d1bc2 0x368c525404d870a) (w 0x295c1e48ee91802 0xd5408380008197 0x10440658ddd1c9a 0x2a8463c8b0d04c2))) (q (q (w 0x1fcc3bd88410e52 0x3a4c391889f112a 0x250c2f5804d133a 0x18041538a57188e) (w 0xc1c283430e2a 0x134138890a8003 0x247c48285eb027e 0xe1438a86010002)) (q (w 0x210459b40019a8a 0x1c8c4b3889508f6 0x39f414d8ed90d06 0x8cc36a83ab0672) (w 0x92a026c977046a 0x4fc026894f1a3e 0x44bb892d0bd6 0x1d1a000c3850e2a)))) (q (q (q (w 0x1362fd874115e6 0x2fcc67b8def1536 0x17344c340cb883e 0x92e67b87411802) (w 0x17ec7568bc7130d 0x30bc7268d7701f2 0x33dc134824b0792 0x4ac3bd841f17e6)) (q (w 0x1c8c44f87f306ee 0xe1413387150cca 0x11ec56442698686 0x1c8c44a8b2304d2) (w 0xe1438a866504ce 0x17340264269883e 0x39b406582691b1a 0x107c5f9820719ee))) (q (q (w 0x2c744a7404d8002 0x11644b986e511da 0x2afc39e8747091e 0x17342fd888f0f66) (w 0x2fcc02684d912ee 0x8c0a78001083e 0x3e4584400199ee 0x1c543488d631222)) (q (w 0xf2407c81ea8047 0x279c4f08c01178e 0x7a401186570cc6 0x137a011c13f070a) (w 0x183c315862f0b82 0x1164233852713ce 0x244425c84bb03c6 0x27846e2809d0d06))))))))) (q (q (q (q (q (q (q (q (w 0x120423d86470ad6 0x215c2c9858f08ea 0x227443088410e52 0x1cb43918897112a) (w 0x4fc2f580030daa 0xf2407c8e4c809b 0x279c4f08c01178e 0x263a134c6570cc6)) (q (w 0x1c8c02688950a72 0x89c01188eb04d2 0xe1438a85eb027e 0x1d040c584028047) (w 0x31dc2e685b912f6 0x38746f88eef17e6 0x2782026c95b19ee 0x11642938547099a))) (q (q (w 0x3e42bb82d10dee 0x22743bd88251c9a 0xf243298723113e 0x1ad4365873f169a) (w 0x10842e682bb18ee 0x38746f8804d19ae 0x256c4f48023126a 0x33dc1a683850002)) (q (w 0x40c48740018e2a 0x8e1e4835711d2 0x2b54026c691121d 0xce413b87150216) (w 0x2a7409988e8844f 0x1dec42082270046 0x1c54391889f112a 0x1b3459489ce8047)))) (q (q (q (w 0x194c32b8e9b185e 0x23a2113c3390daa 0x8e1138023073a 0x351438a804d11d1) (w 0x134332898c809b 0x255c6a285eb0046 0x34fc30740239266 0xc7a026c5bb0e76)) (q (w 0x273c34c822788b2 0x13455f873d0ae6 0x225c44e886110ae 0x23242ff42698e46) (w 0x9c63a385cd0e76 0x340412e816514ed 0x1cf42b98d670aea 0x30bc3668271157e))) (q (q (w 0x3784085843107ee 0x9a20b2c3390756 0xf9c6178cd10d9a 0x1a6411f82e884d3) (w 0x9a4600873f139e 0x594747898d0cca 0x24cc48785eb03c6 0xd3430080231bd2)) (q (w 0x44e88d450e2a 0x30bc73c8df08047 0x1d042e68ce684d3 0x107c5f98cf704d2) (w 0x270c000802312ae 0x66400287590002 0x27459c4001825e 0xeac22040058756))))) (q (q (q (q (w 0x1bfc1ab40238672 0x2c3c420858f153a 0x4be0aa87970f2a 0x9a61c28de70e65) (w 0x42a153c13f0a71 0x99c539410b8672 0x4fc5f787328587 0xef609c81f68773)) (q (w 0x12aa1e6c45d1a0d 0xf6e39f86b515f2 0xba2248c00d12a6 0xd941b4837d046e) (w 0x128e4d489d1139e 0x262c1c881651469 0x218444b88310e46 0x189434c84590c56))) (q (q (w 0x1cf42b98a11136e 0x9c44d48abf13d6 0x334415d8a790d9a 0xfdc1f389531372) (w 0x2252255c72d07e6 0xe3c41884ad854e 0x3e401b857689bf 0x89414b8d6301be)) (q (w 0x386422286f906fa 0x262c0b283390216 0x130c3a3852109be 0x377c09f81e30d96) (w 0x24345568a11136e 0x33dc6a2872d1262 0x1cfc35a8a791802 0x180425587410b9a)))) (q (q (q (w 0x14e607c8d628217 0x8dc497836903d2 0x2ddc38982e90132 0x55407c83da8b0f) (w 0xa9c50f8795154a 0x25044cd81e90eea 0xe9c70c8b770b0e 0x2be46118ecf06fa)) (q (w 0x1a64600872d0216 0x42e30084ab0e7e 0x124457c84df1a79 0x4c4a9892d12e6) (w 0x18042558c010216 0x1f6c03d84848217 0x5540ac8593161a 0x218442088f911c2))) (q (q (w 0x225c44a83a70f3a 0xe3c4188c23113e 0x1c4c280899d1d9e 0x292c6c68af903c6) (w 0x26e44a1891f188e 0x300467b8d450216 0x1cfc34c87410b9a 0x363a085c6010956)) (q (w 0x24bc3a388310d86 0x250c4a08af919aa 0x17942f58931125a 0x18042558c010216) (w 0x2f045bb8d628217 0x3e40f1871306fa 0x333c4e78af91846 0x26a42518933121e)))))) (q (q (q (q (q (w 0x42c39f86991802 0x42e6a286010956 0x1c8c38086ff0ee5 0x3b4c13382a7112a) (w 0x268c52d83db871e 0x26f46f689d7179e 0x12163aa89470bd6 0x1bfc391864514b5)) (q (w 0x1ca444e85930b1e 0x5543ca879b1082 0x275c4a381330722 0x121407c811f0c0a) (w 0x24944a381e30bd6 0x1cb46a2810b137a 0x1d543ac80010332 0x12163898d628217))) (q (q (w 0x15d447583910a71 0x1b3409f8271156e 0x263c19286570e26 0x256c5a4893509be) (w 0x1fcc4208cb68923 0x128e391889f112a 0x1a6436483cd0c55 0x71439e850f02ee)) (q (w 0x217c3d5804d038e 0xdb4136884910a2 0x11ec6b585931a8e 0x189409f81e30bd6) (w 0x27843418e94879b 0xdf41c88e19079a 0x124420482fb0946 0x195c26f898f064a)))) (q (q (q (w 0x2774300872d0e26 0x2c5448881e30bd6 0x1b341718935027e 0x27b44ad89ab1692) (w 0xe3c3ba89e0879b 0xc94378898f0cfa 0x24d409f82710986 0x173463b86ad0d9a)) (q (w 0x35044f0449199ee 0x1bcc428867d1082 0x1ab424882f5009a 0x1cb41e689e71582) (w 0x24440f185eb0c02 0x1b3449a813f162a 0x27b44ad89ab1692 0x358c56d43cd93d2))) (q (q (w 0x8dc1b4836301f2 0x124632b871305d2 0xe441b2811f1c31 0x1cb426f849106fa) (w 0x279c39f8699027e 0xf344f489ab1802 0x24440f185eb13da 0x270c49a89ab162a)) (q (w 0x1d6400081990216 0x17ec6f8410b8eaa 0xf9c4a98ddf0576 0x107c5f983f307ee) (w 0x9ec2f2860e879b 0x316436188190e8e 0x18ac15a8955166a 0x21844208b2310ae))))) (q (q (q (q (w 0x227412087f30f8e 0xba444f8897112a 0xc1c782671062 0x124631286570e26) (w 0x7d457c80cb10b2 0x377c26c8019001e 0x1a6414480151b1a 0x92c2dd85cd1d6a)) (q (w 0xf343a0873f0c62 0x107c6a28cf717e6 0x76c24889a28197 0x1af46248dad074a) (w 0x2b1c2dd83f30c52 0x1bb20faca5b0d32 0x4ac09c8e01040e 0x367c6c387228497))) (q (q (w 0xe3c133824b0513 0xaec6e789a31da6 0x296c0fa8a511a86 0x275c3a386c30da2) (w 0x17342ee8cef0bfa 0x26041f98ac70e7e 0x32e20f80cb137a 0xd8a0fac13916bd)) (q (w 0x32a125c3a5049a 0x42c3aa80010332 0xf362108bf28197 0x37c42e68c7518ee) (w 0x256c67b8e1d1be6 0x42c06589ab13da 0x32e00087590eaa 0x1e54470896d02a9)))) (q (q (q (w 0xdf41d382a71202 0x300452e88b71846 0x2be41f9875d134a 0x249c509872d084e) (w 0x276409f86d5162a 0x2f43c38c728217 0x164c0bc850b008e 0x1dc418a81c5038e)) (q (w 0x20143f8842b0f52 0x4fc13382a716ea 0x2974023c387081e 0x29941e48b4905c6) (w 0x249c0f185eb130a 0x27644f789a5162a 0xf5c6dc40bd9292 0x5e417880470d92))) (q (q (w 0x1ea44aa81c5038e 0x2dd43f787f110de 0xe1c207813f04ce 0x30042808a5314ba) (w 0x29944d280bd18de 0x249c4a481e30bd6 0x26fc4ec86d5162a 0x321472f404793de)) (q (w 0x24041c48cbb0f2a 0x71e55b89be817b 0x151c4208d411451 0x33140268e3910a2) (w 0x2c5449381e30bd6 0x1364c283eb1c16 0xbc646c80771451 0x4fc02681c70179))))))) (q (q (q (q (q (q (w 0x11c36689d9081e 0x2d244a485eb13de 0x13652e8985137e 0x26fc13b8acb17cd) (w 0x25b444286c8817b 0x35ac77b8d4704d6 0x194c3418a2908f6 0x71e31286d51426)) (q (w 0x71c37c828b06c9 0x397c30780f90a4e 0xe2465d879510a2 0x78c2f580bd1202) (w 0x103c09f8b15124e 0x31bc365850113b2 0x294c4df87410b76 0x11c0268a5d1802))) (q (q (w 0x17ac0cc810b13de 0x2c54493894903c6 0x11e0658001137e 0x3242026c11f1a75) (w 0x55430780f90dc2 0x99c153879510a2 0x17ac33089d91856 0x2b1c2dd83f303c6)) (q (w 0x66452e89a50266 0x15a44f78b15124e 0x26fc536804d0c0a 0x2f639680010196) (w 0x3a0c1708d330d09 0x224422082a314f2 0x2c4419b80830186 0xe9408a8127044a)))) (q (q (q (w 0x13405e8ded1bb6 0x27bc1f9873f18de 0x1804023856914da 0x44df8b15130a) (w 0x224a023c0cb1292 0xf3415d40bd80aa 0x38ec6f98df1198a 0x30e4c28cf7197a)) (q (w 0x14fc18c86e316bd 0x2405a80dc8217 0x315c0c4814900a2 0x11140eb81d91b5a) (w 0x42a028c8d90416 0x394a05acc2b0cc2 0x14405a89a5074a 0x1d1c09c86c31a16))) (q (q (w 0x1a642fe89d914ba 0x1cfc63785dd0986 0xfcc563841f0c0a 0x15a453689ef009a) (w 0x2c540cc872d0186 0x11c00080cb137e 0x11e68085788003 0x1361a580eb12a1)) (q (w 0x14609f813911bd 0x2d615482ad0849 0x6400781290af1 0x368a065c6b91de6) (w 0x219c3e3877b1486 0x196c11f8e151bee 0x3ae13383430e36 0x1282085cea102b5))))) (q (q (q (q (w 0x1b7c327415b971a 0x3afa0c4c26701d6 0x6665b583770e12 0x15ea0e3cafb0e1a) (w 0x3ac4e641d989ea 0x266451e828b947e 0x1a6421d8f07136a 0xe1e1be873d0e82)) (q (w 0x28fc48d83991399 0x26d44fd8999147a 0x35141c385d3079b 0x255a1c3c8b9116a) (w 0x22e445a80030732 0x24244a7897312ee 0xf3445a439992a6 0x6409443cd9172))) (q (q (w 0x1d1c10f85f107af 0x334436684471ace 0x33dc6168c2f14f2 0x257435a8a0d1a8a) (w 0xe642e9874107ce 0xe1e1c38d45079a 0x1e0c3658bf304e1 0x25742e6842d0872)) (q (w 0x1ab467b8abf0e7e 0x130c7528a1484e3 0x25bc3c182bb1d06 0x1cfc4ae85cd07ce) (w 0x1ab467b8d43157e 0xf3610f8f068733 0x1d841c382710731 0x109c36a80010e5a)))) (q (q (q (w 0xe1e2ce8a1c84e3 0x174c41743998e46 0x10941e48740884b 0x3c1eb44258ba6) (w 0x378c212889687af 0x2cf468f897311c6 0x30bc6688e36884b 0x1a6414543e787ce)) (q (w 0x1c8c2148a3e8517 0xd0c1aa8b0f112e 0x279438a83c9139a 0x10a600089b5047e) (w 0x3a34214828b0e7d 0x26d47478999147a 0xc1c44d428b8002 0x130c5f986f7127e))) (q (q (w 0x22541cc44298d96 0x2d445a68a8d0cfa 0x99c21484091d62 0x28fc76886cb139a) (w 0x17842e6891b0f06 0xa2c3568abf1802 0x2794747871519ee 0x44da8a471332)) (q (w 0x17c46c0428b84e2 0x3c12214c5d30733 0x10b600a800f0032 0x10b4248c5d31419) (w 0x3c1a214c6b30852 0x253c20184250426 0x257435a8429056e 0x9c614582711422)))))) (q (q (q (q (q (w 0x33dc24883991bbd 0x9c614585d304e2 0x1a6452e80eb13b1 0x26fc4d28b3d12ba) (w 0x1d04145827114a6 0x174c55f828b0ba6 0x26447a42718516 0x1d1c61185e5074e)) (q (w 0x28fc3c189cd0d96 0xfcc5638cd50b9a 0x33dc51e899912de 0xe666428d628517) (w 0x23d42d081ef0272 0x1c4c58a891b156e 0x10964e68a47073e 0x28fc214c2671669))) (q (q (w 0x167439188951646 0x103c452442d8e26 0x28fc0f9893f04ce 0xcac17a88d117e6) (w 0x28742a386f7060e 0x173439d8783085a 0x2d2436689cd084a 0x2c5448d896f0792)) (q (w 0xcae523839f19ee 0x10b450e811f1d75 0x27941cf8cbd139a 0x266451e8e8d0516) (w 0x10941d88c22884b 0x266414589e50656 0x9c45238a3d1d1a 0xfcc74e428b8002)))) (q (q (q (w 0x37c2195c6290daa 0x153c46844258bfa 0x10ac18383150dee 0x103c5ba8a8d100a) (w 0x99c212893f03c2 0x1e0c3668a3f139a 0x1cfc2e683c91692 0x27941cf8cf7157e)) (q (w 0x246c14586ad0656 0x44b78a471332 0x14e2145c271162a 0x1684709432b83b6) (w 0x2a346888a5c873f 0xa2c2e98ac6885b 0x45402344ab84e2 0xebc562818d0016))) (q (q (w 0x12445fc80478be2 0x3b1c67b895d1d82 0x2c5461f83b111c6 0x12ac14582710ba6) (w 0x12440238dee89bf 0x253c67b895d1d82 0x358a023c5d3162a 0x261c0f787130ce2)) (q (w 0x6341d78c771c42 0x174c58a8ec10922 0x1212285ccf7167a 0x347c4b9890903de) (w 0x3e408a850b12b6 0x3b1c59e8b15185a 0x11c242c14f0762 0x53c09c83b11d8e))))) (q (q (q (q (w 0x3b045bb450b8b42 0xfac0238957090a 0x142c2d085d30e82 0x12ac138828b09be) (w 0x23bc08a8990808f 0x33dc0618491185a 0x261476b82b3162a 0x9c414580470ba6)) (q (w 0x11c2e98abe808f 0x39b40b240478516 0x30bc3a040c392de 0x25e41a189cc82cb) (w 0x3e43a08ae10792 0x30c47a85a10aea 0x9c65638a47136a 0x24fc145c41f17e5))) (q (q (w 0x26d406188f50d22 0x178448d8a3d0e26 0x17742e6878315c2 0x11c1388af90002) (w 0x36ca061c001148e 0x32145c742719b8a 0x16e2242c7410792 0x24fc5f987830bf6)) (q (w 0x335c15d83c3090a 0x25bc4da89cd04e2 0x33dc4f28a3d0e26 0x9c655b874112f6) (w 0x1a0c36488171439 0x1ad43b386f310fe 0xaec51f826d04d6 0x10242108b4f1c16)))) (q (q (q (w 0x3fc49f842517e6 0xd0c7268915020e 0x14044b789fb0daa 0x1fcc1e983970d96) (w 0x2254591889f0ef6 0x226c75e893e8843 0x8c425d83070a36 0x2874341809d0a8e)) (q (w 0x273421087230b3a 0x1c4c4b789b5072e 0x277c215442193ca 0xf2411b870b0692) (w 0x218473f8367122a 0x225c2f6880b0fe6 0x1c4c39184a3113e 0x4fc1d48ecd05c6))) (q (q (w 0x389a242c38b081e 0xc940f084850b3a 0xea47668df5139a 0x14045708421023e) (w 0x17842e6891b0f06 0x25bc4fd86d504e2 0x78667b89e5147a 0x291c47a8c8512f1)) (q (w 0x26d41a187410792 0x9c652389cd15c2 0x4e457085a10731 0x2c5448d81ef139a) (w 0x168451e871304e2 0x291c4f288f50742 0x273409c81ea84e3 0x16844da83d30206)))))))) (q (q (q (q (q (q (w 0x1f421ccc9e503de 0x1c2c1a489df057e 0x103c4838b6f0856 0xb8c21283cb127e) (w 0x14040f78a4113f6 0x8dc1748a3e8797 0x2d2439f869906d2 0x564020896d0796)) (q (w 0x1fcc3ce88611082 0x225c44a80f91016 0x27ec3918d63113e 0x7bc1d085a10e26) (w 0x2b844b789cd0272 0x173448d87830732 0x78447a82710bc2 0x28f406189e519ee))) (q (q (w 0x30e0008a47008e 0x7862e685dd0f05 0xf047054271957e 0x1b2c37886f30986) (w 0x1ab433f82711802 0x11c000896f0186 0x20cc2d0860a8187 0x647108ce71272)) (q (w 0x258c5fc8ddf001e 0x1d1c2f285f10bf2 0x2be46a286cd083a 0x174c0b283cd19ee) (w 0xe6620e8d9a84e3 0x22e413883cb8d9e 0x1b54000872d0ec2 0x9c62e98165084e)))) (q (q (q (w 0x23c2210c1031c99 0x11a212c5a10b3a 0x255a138c0c304e2 0x3b6408189790686) (w 0x1d044a989090792 0x238c2e98af91a8a 0xf3447185a1079a 0x9c6061804704e2)) (q (w 0x23bc1e6c5f10e8d 0x59467b86cd083a 0x5941e585d3130a 0x30c13885d3130a) (w 0x1cf43598ca484e3 0x3b7439143cb911e 0x3e47268b0f112e 0x174c59583c90796))) (q (q (w 0x2e621e5c3851422 0x36ec2318c2d12c6 0x12165628d0d097e 0x33dc4ea44ab8ba6) (w 0xf2c255cac50956 0xf0c1d743cb8ba6 0x1d044bd8ddf0806 0x239c783821319ee)) (q (w 0x33dc74f44bf8ba6 0xf2c2ce84ab111e 0x339a1e5c4bf0ba6 0x23a4242888f19ee) (w 0x1a8a1e5c5d30796 0x1b3444f87470fe6 0xf0c76e82bb0e46 0xe442d085f1075e))))) (q (q (q (q (w 0x3e43378978890b 0x121465289871d3e 0x12161e485a10686 0x27d420181a51189) (w 0xebc44e83c3104a 0x26c46ef87230be2 0x1d044bd8485152a 0x168450885d319ee)) (q (w 0x7ac6ef44858722 0x30b42f883c901f2 0x76c2e98cf70e82 0x4e42428aeb158a) (w 0x31b2242c5a10ba6 0x2724675879d00ee 0x69444f893314b2 0x100c3918df1032e))) (q (q (w 0xebc1e18edd0576 0x168450886d50be2 0x12ae2e9897b0e82 0x12fe1ce83a11355) (w 0x12fc67b84ab19cd 0x6b41eb44ab8796 0x33dc3a08c2d0be2 0x12ac5758ac50ba6)) (q (w 0x174c1e5814f090a 0x69c5628c7a8797 0x136420185f1075e 0x3415b8cf70e82) (w 0xf2e2e983cb0556 0x634005811518f5 0x11dc43b43d7875e 0x1c4c33780f91272)))) (q (q (q (w 0x329400a8019023e 0x31dc4c38e9f001e 0x2c5467b8ec107ae 0xace2e98ed70566) (w 0x1c2c3128cc106ed 0x1042bc84590c56 0x56407c810101f6 0x1e743f981391ac6)) (q (w 0x210444b8861113e 0x1063898723112a 0xc9415986cd1c49 0x3082080c5d31dae) (w 0x7bc020847b081a 0x109447189670e46 0x2adc4bb8ed9158a 0x1a644ab85f10716))) (q (q (w 0x1c4c67b895d09b2 0x25844ad89731212 0x9dc1e58b150202 0x35ec2bc40418ba6) (w 0x3ac429281ad0916 0x1d1c7188cd705fe 0x1d04365897b0bea 0x4062a584c70ba6)) (q (w 0xbfc29280bd0915 0x3b043a38e310446 0x152c26884c70bea 0xc941fe8ed70d9e) (w 0xfb411140bd9dae 0x10624880408567 0x10467b888f11dd 0xf2e13880470186)))))) (q (q (w 0x2b1439e86b31c65 0x9c402085d30796 0x4021e5c0470186 0x9c402083cb130a) (w 0x2f2080c0470186 0x174c0808b15187e 0x9c40238041130a 0xaca05ec0c30796)) (q (w 0x389468683250676 0x2b14755851f0a36 0xf2c05e8aeb0e82 0x11c1388041130a) (w 0x174c55f80c30ba6 0x418186 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979337303),(1,67),(2,8892235973167320187033),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,8892199942722308874393),(21,130868728892618215167950853),(22,515044718053547161499015979150),(25,887310292266197125),(27,108313439338637),(28,6789194545579406041221),(29,68009198625294443101831325),(32,16980516951),(33,465523227572401710993564411475485031211012),(36,7261830578286269596025549368918039),(37,113944505377854945593819144),(38,28412155085388391460806675),(39,128450951049373550557331463),(40,711652309847171095),(43,1013431975909269657),(52,693273021577830168732083888135),(57,29962043701681905977858710483761782964475029241862),(63,178283314408939000453610389508),(64,5645361291824506896504),(76,299612623073582792313586130969),(88,1013431975908999325),(89,58337349278957948676317332),(90,105565935476894),(101,5132036482521614609736889760186520),(110,62870046294216368882516103),(117,32644797613768524266119209),(119,128149162370373057381564435),(120,11437445230550093045801),(121,19275996696640531701629421660118761508),(132,1033125766064871882756),(133,1785000614852978234564148115701768),(134,1031423831812808851),(139,2109620692288900960889202582781972),(141,6789217058628868120709),(150,11437260579666835742739),(151,15620214017937585642841472216059789332),(154,14647012062339038109700),(157,129660504112334830194294803),(162,9297875169613139968124),(163,10604445847),(165,68009198625294442967613599),(173,17281748995341499459411999600389832712),(175,15099961385),(178,1139531664957227170),(190,10404391531424638009371),(193,1139532766213562525),(195,999920078253432979),(196,279805884750290096022293487657),(201,1013430876397371551),(202,123709018079389),(204,17282053251296826103403107055718154262),(209,837758051981418645),(213,1712333),(221,66497856896837421320347788),(227,17282053251296826103403107054912741398),(232,7121159369465303056526),(233,8191250673024489439367),(236,130306893521044),(240,1139533865859792992),(245,2454389457624683023001919437324308),(250,5679314875989667099701046549880849),(251,299612622593791787319033012246),(275,107601666485343975495229541),(276,1085491220154163345),(277,1085491220153835665),(278,123709823770784),(279,11400340069371561164822),(280,1085495067438293168),(284,3456759799952352037430425803351889702669139972),(292,10773132750418941878276),(293,869298094323638441),(300,810742502202318980),(301,1026915284316102788),(302,1026919682631049348),(305,487301963811353665401371977905545115148292),(306,17613609726801645310645872814238875652),(308,299612924825390811113144623135),(311,1135026966690889852),(314,11678310534),(316,68915449876284992429301785),(317,1459210814321369092),(322,1008912431551160473),(323,109959283744857),(324,2454443940286366640565195148410902),(325,132505044263071),(329,8892344075503711551645),(339,8376890210369236453171560085528607),(343,732891939128536614101915607048),(346,886468435123296014099766763527),(348,89464975227449398050234376),(349,102266259734690),(352,39555880296571695595952518348562627324733364183078),(353,8376892688969730191000593328693289),(355,107598678058756990325727277),(357,13208337187768711503919),(358,3840190031152241675774756854162752165250906990419838647991189984610136726685553500177),(359,8892402627796626940069),(371,886396201694690895436865437737),(372,36573991003988746660413476),(376,900799098364567561),(377,126941269622481847775969294),(399,107598678076773038438522948),(405,3265836888893912137967804063358998),(416,22972247214602081519443974),(419,93997782959210404992327709),(423,257714893542534917099824585404403379491769783288308908135371778632708653500926799251077570577),(425,11363464596172608667668),(429,1085491218744598681),(430,1080989266169765993),(438,8376892688969619483514553105850423),(451,8265042131474249883735),(460,1071980420265418927),(463,2454458795566247625189201516109844),(471,123709823869082),(476,2454429081983027260147209089753119),(478,299612622593935903607425933337),(479,130870721258093759498174490),(482,222108194734179),(486,130856984993982),(493,326698988486439014261119292461175384825878),(498,869298643609600157),(499,626470506366834265832541364386),(500,851279847053607069),(509,120960977199261),(511,1013430876330533017),(512,1842008532686258180),(523,869299742987010207),(525,7121271962204766388360),(528,93091752492638501932867609),(530,900803496478711895),(532,108202661339699891323461673),(534,124826018373041568799252505),(535,693273021577830168731614085127),(537,869295893689606294),(543,7121168344774290382871),(549,80273342496835),(553,30226798351064124178899015),(554,887298196832829572),(555,896305396087570564),(559,1459208065542299652),(560,1459221259950268420),(562,1139538264443166921),(565,1044961021121699973),(569,1026932878649892996),(571,299616552193145467007030992916),(580,13826064583),(582,13826056326),(585,7261835529744121302002566739337220),(589,7121204408210355830932),(593,20106926453280817346578104861594148886),(598,7646723464637776317909459039232031),(599,8412620622303874842777),(608,70124818809619494066225312),(609,14027448510),(610,15053020595190753755202),(612,923326993851793540),(614,812120101642945084477869203524),(615,932334193106534532),(617,72845971855449328652198050),(618,986377388634980484),(619,67963718123630520544414784668303507460),(620,119860593524899),(625,107598678058756989990314020),(628,37480832969660160073408558),(629,126941195970631135958433804),(635,1085493418036633764),(637,2454458795566284514174298795196436),(643,13208337187768711651407),(648,126941269766614630185615374),(649,1044945627622998150),(650,13208413748962578186278),(665,126035128835749417312296977),(673,2271892347914856037619194541916176),(695,93091014604860055328292869),(727,279808000370424893023302664236),(728,126035018123768025208995866),(731,125908846977172),(748,1013432526537203832),(749,62871706577752443885592712),(774,93091014604860055328366597),(776,72845344589573134576918664),(787,13208413752811003355174),(792,1085473625686139025),(795,900821092691943571),(820,8855464099249048592480),(822,125351909728297),(836,128108407095337),(837,1085491220019667089),(838,13134604256868827963428),(840,299616552193145460409961259033),(841,1769982831532654650),(842,8302030241949530955840),(843,732891937394506634678811959313),(847,3969690555134157295794631275832246199942234148),(852,13429734148748914294828),(853,13429788193594314162220),(861,76473118411307575420452996),(862,1080994217999302828),(863,9298240004618901356740),(864,1135037413527748780),(868,1648379043718479918),(873,131957436039342),(885,72846599116807078686458016),(890,3434472668208656014158568672651578567322386438),(903,262470492037476336092465086468),(911,1085491218744877213),(916,1022566885453503851782761398294),(917,113643491678306920319877161),(921,13872496536165005320245),(929,103366625961301253300625427),(945,1751936540138848260),(946,125907571515539),(947,1769950938648330244),(948,1787965337157812228),(949,1013430875927609489),(950,129659876868988179732037639),(951,1823994134176776196),(952,3514711),(953,1906764406487333341657515841339414),(954,2089320948503085798942478038278166),(955,3514653),(956,124824616366432827151122451),(957,3547445),(958,15237262836703147900950),(959,11437373172956122243091),(960,1751958533056086060),(961,1008926177124515936),(964,3547409),(965,1769972931565568044),(966,126034501461787381667758092),(967,124826092160020613624643610),(968,14462535618802949144606),(969,869298092913451057),(973,3514649),(974,3547417),(975,3318043),(976,3416349),(977,1134991228737126452),(978,3547421),(979,3383583),(980,3514655),(981,3547423),(984,1008928926910234782),(985,16980336836),(986,123709823869088),(987,869283249305419806),(988,487301631484059930168359232224634370834436),(989,3350823),(991,12618036865012607426579),(992,3449129),(993,3481897),(994,693273020434019437374643249160),(995,3547433),(996,126035017979635242799349786),(998,1783483730447679532),(999,14499618272979467206722),(1000,1819512527466643500),(1001,1842030525603495980),(1002,14942340130748496445506),(1003,122407650373614628820762655),(1004,130567973429475023482552332),(1008,2531609),(1009,1318510146938183532983522861252628),(1012,108202919607636519910301769),(1013,905329640121639065),(1017,3547447),(1018,124826092304153396034289690),(1019,15385134060406556999730),(1023,262462633466178954350228127773),(1025,1013430876397641873),(1029,3547457),(1032,3219781),(1033,3252549),(1034,113945538413550667857018916),(1035,13208364209366677250121),(1041,3481929),(1042,3514697),(1044,93091568025198314727579668),(1046,14610298737421724516418),(1048,13872496534515737878569),(1049,80273342496875),(1050,756685010740740136),(1051,1026900988382969956),(1052,900800198816596040),(1055,864771401797632064),(1056,3383639),(1059,8377184869113396412313633347387414),(1061,1134987379439861884),(1062,1080944183911415920),(1063,80273342496854),(1065,125731864331660682236395552),(1067,3514721),(1068,80273342496822),(1070,80273342496870),(1072,3416421),(1073,3449189),(1074,3481957),(1076,272377942209133270787797884966),(1078,3449191),(1079,3481959),(1083,684627416702812184),(1085,1085495067505451184),(1086,1008886589873487968),(1089,8302039249149591191604),(1092,657604719426961424),(1093,515043811359123902082040602744),(1094,15237560107816880586802),(1095,139104395944136),(1100,101167217795225),(1101,26296534901074886576562205),(1105,2109620680803662948188856632287240),(1107,905324692319305875),(1108,1032473428561865710277509947433),(1110,3416445),(1111,1134992872366907445),(1112,419269917344508980669135684591931583791110),(1120,1085493419378811016),(1125,8412544059460069523593),(1130,123708212748436),(1143,119860593524856),(1150,59156568563266547544185103954687098884),(1161,1648379043718479911),(1162,93694961046367352297766943),(1169,1022566885453503851782761398297),(1173,86441664383096057816621070),(1179,16980385988),(1180,711649014467035166),(1186,762601591975068479025706147860),(1190,9298244508218461790415),(1194,13208364209366676987945),(1196,125352446599209),(1198,16980476129),(1199,1031425481885687956),(1201,123710025072775),(1202,7416248718502241697832),(1204,13134545706772720951337),(1206,14942159953224739758086),(1208,981897982156251301),(1210,109962438058089),(1212,299612924825269208975067521044),(1213,16980345005),(1214,1139542662422692044),(1215,5679292592766211999118377204523028),(1217,84629271876933285769805832),(1225,20106926453279002998478375647793373209),(1232,8892375602350102462660),(1238,8707894634869796700301),(1239,1212485),(1243,1026919679208005684),(1245,15972687935),(1250,138551350984817),(1251,8892344063958369771656),(1273,138554572800120),(1274,900818887359651892),(1275,103366958002694580072947734),(1276,931007078510614554231152771137),(1278,8052963392049588138169152433209348),(1279,65804006608978724842772776996427079746),(1280,101167217844357),(1281,549955457943075926825608593813626308378665),(1282,3456759796130922973976513625232776986466951190),(1283,6678505075586893078685),(1284,732891937394506634678946177041),(1285,138553766912117),(1286,132506252443855),(1287,1031427681110368425),(1288,125356406153333),(1292,1139542663026737372),(1298,119989097627488584571437060),(1306,869278299288141848),(1313,89464347826474012186419205),(1319,8892344074403931463833),(1329,114852565071885135562367005),(1331,8117436682827998396440),(1333,9335083947120890716324),(1340,106115691282594),(1341,1906764406486890619787100750528520),(1342,29319661174406345270697992),(1343,108313439240333),(1344,12618009843414641926169),(1346,11363739315200122454036),(1347,2810185),(1348,2089320948503085798949074168365064),(1349,7261870192367526602085860060217366),(1350,3383607),(1351,1785005566613209239622736215719956),(1352,139104328909025),(1353,72543740459093566361551006),(1355,869296994543542434),(1356,93694038664126020943290390),(1359,11437260579666835972118),(1360,93694961032856553415680031),(1361,1076487868250661060),(1362,13490364549),(1363,762606125262424593148619759641),(1365,8117252007752800960536),(1366,8744567407048492089396),(1367,833250051756654632),(1368,9297884160865784561694),(1369,833250047998459944),(1370,13208364209916567396422),(1371,14765432985),(1372,725145517147291678),(1373,13208377720165357969481),(1375,139104396026076),(1377,869283245211238424),(1378,1085491220154384585),(1379,139102986444981),(1382,2941271),(1383,2548021),(1385,1062975419631304873),(1387,869294244422164616),(1390,15101173961),(1391,8265132205116064530484),(1392,1026943868463816800),(1393,9298185943824139755625),(1394,120960038019220),(1395,14764515349),(1396,8892402629996791070865),(1397,1085491220020011168),(1399,1080948033208582196),(1400,262470492037476332793191841836),(1402,103366442524819),(1403,812120101089506725772176728081),(1404,1139543209829376169),(1407,869295894964723865),(1408,1022563257273840241868556894227),(1409,1013416029701980302),(1410,389300641935232441916208542080267184160785),(1411,2352974934330993490893130210467860),(1413,93694961032856553415557151),(1414,12617996333166656675859),(1415,3416373),(1416,80273342496888),(1417,120959433678995),(1418,16980025501),(1419,6641553030194527731764),(1420,725163659089330240),(1421,725165861937872960),(1422,8560158537848986337304),(1423,2089338279360887753966861708214294),(1424,11437373169657520111635),(1425,3383655),(1427,13171443699621292458022),(1429,16980385980),(1430,123709018071193),(1431,1080987618580357240),(1432,8892402627796627202245),(1433,1080947481573335064),(1434,13208332683068834390054),(1435,103367622126017478889357334),(1437,112713432014996),(1438,15100870713),(1439,89765140462371964467937312),(1440,11437508280944943357974),(1441,127558718398628),(1442,2892105),(1443,812120101089475198925517692953),(1444,1139514621721690274),(1445,93091568025198314727579684),(1447,11437260579666835972134),(1449,869291495843684413),(1450,1085498367650955437),(1451,76171219038349435975893196),(1452,232759326963731764562383650841),(1453,7121271971551219277981),(1454,76171219038349435975631020),(1455,693275741697817789794676293649),(1456,84630747620963331917119496),(1457,869298644079460514),(1458,101167217877140),(1459,2695449),(1460,17281748935912820717348933904443293704),(1461,1785067471473744751977227037753366),(1462,1679508),(1463,12617982822367774367769),(1464,58337681405931764137058449),(1465,84630304899105563357683734),(1466,93694961046367352297668639),(1467,86867257270295),(1468,84931318724783519685705748),(1469,11437233557519181594646),(1470,84629862177247794328444950),(1471,626470203545065529171561054364),(1472,812155162151920871509034844168),(1474,127558718095493),(1475,12617969311017995755542),(1476,8117414157133750182035),(1477,62870636653085369849487502),(1479,287228385649131817761157406740),(1480,7416419872882147139732),(1481,76169411045734638519812244),(1482,93998262389909286474366996),(1483,14765162565),(1485,107598678076773038303895588),(1486,869295894964854944),(1487,1085498367650930864),(1488,8892402626148500578480),(1489,1022571721747150195846537592854),(1490,58337681387915715420618897),(1491,7121289990347775279249),(1492,812122821762932697843678453768),(1493,84630304899092368748363784),(1494,62870636662092569238446216),(1495,1022573534914424097368611151910),(1496,8301940165559205372040),(1497,2150128559605231334346751075393563),(1498,66497856833787026402869393),(1499,58337718281403862839722132),(1500,15101288596),(1501,869298644079460476),(1502,68009198643308840133836824),(1503,8412562077158187901096),(1505,17281748995341499459303909360840900616),(1507,15369576596),(1508,1085495068914524333),(1509,828754151395762311),(1510,828761847977156741),(1511,1080950779504418839),(1512,8892199939423304171680),(1513,940872213290279999756806357052),(1514,101167217803417),(1515,1013430876196380832),(1516,1139534414541824160),(1517,72844901921771755551326367),(1518,1085491220154278048),(1519,58337349301477045922070652),(1520,389300641935207681905832873525591345864708),(1521,828750302635278469),(1522,9933234309),(1523,103366442524825),(1524,105561505857633),(1525,1139536614570983478),(1528,855787295844065437),(1530,107601666485341776270606372),(1531,3166850113202627106908418604445470220431294481),(1532,981897982155882520),(1533,66497856896837421320347796),(1534,109959283810345),(1535,8301904129062719373460),(1536,139104396026044),(1537,9297870650066969813079),(1538,1080973869248733255),(1539,93089354384378223936118804),(1540,846777897163456533),(1541,13154820249),(1542,103366404595866019574505491),(1543,9298023808193663434908),(1544,105561505857649),(1545,812122821762932697843544236040),(1546,1031425481885515909),(1547,130856984756383),(1548,12885368873),(1549,10604437637),(1550,13208364209916567396390),(1551,66497856797758229383905413),(1552,933433389199257004003780124697),(1553,9335079425378516115624),(1554,812120101642945084477399400456),(1555,9298239956233342033961),(1556,109957136179225),(1557,83570937241641),(1558,16980385940),(1559,1139516821281816738),(1560,1135011022027219100),(1561,65976536735815),(1562,673463562728653939856134774792),(1564,3825639465),(1565,83566709350441),(1566,138554572218433),(1567,139103321890969),(1568,1080973873006977129),(1569,1134993975838171159),(1570,8892199939423304261792),(1573,869296994543485073),(1574,693273021061321334668216442902),(1575,693273020434023943173495128069),(1576,108202919607636518030991401),(1577,1139531664151330880),(1578,8301904129062719357064),(1579,869296994543140880),(1581,99516138307731),(1582,106115690315806),(1583,11437355158557612761110),(1584,1013429776953188487),(1585,14765432989),(1586,108202698242201285109932073),(1587,108202698242202934377373737),(1588,131949516365897),(1589,7674777890300112208007),(1590,693273021577870709375000322056),(1592,16980222153),(1594,9335137971073958920354),(1595,981897982156210240),(1596,93694961005834405560000519),(1598,869298093987987615),(1599,53199119357155448965939336),(1600,1026940575633965204),(1601,107599010140684363347304516),(1602,1802261),(1603,138546519089249),(1604,139104395690157),(1605,869298093987979421),(1606,138554572218465),(1607,2804229396311583113222),(1609,108312969494662),(1610,812120101089506725772310945817),(1611,93693817303195487094300710),(1612,623994624701735414256933011580),(1613,28317776302989068642133190450579977017154502541316),(1614,108202698242201286787850313),(1615,869298644079050780),(1616,2454458795566284518677898422566920),(1617,881451091183166767883663024196),(1619,3732399174862476158170611315671160),(1620,732891939054749633958316810245),(1621,9297974246605583335548),(1622,84930876002923001273434120),(1623,17281748958198159534392938140816015377),(1624,13872496536165005303833),(1625,138551350992993),(1626,93693817303195486355972121),(1628,3088743),(1629,1022566885453503855081363529753),(1630,139104395632813),(1631,130856783454367),(1632,252559716987521837668862312452),(1633,812120101569158100485777981445),(1635,119860593524822),(1636,13208332683068297371689),(1638,125357748551812),(1640,1085473625552068770),(1641,106115490029721),(1642,9335137974922920763554),(1643,1139531664823009442),(1644,2941239),(1645,17281282455350844531259953460212400136),(1646,107600485893726007131431013),(1647,129659360333134167904780296),(1648,93996048654502607250948104),(1649,89467041542035768988737574),(1650,103366442524835),(1651,119860593524790),(1652,1080987064260829280),(1654,828761848177754140),(1655,1080983771162443888),(1657,13154820243),(1659,16980517069),(1660,53198639737299335484866695),(1661,711616023815725079),(1662,107599010100150317097787465),(1663,131949784924257),(1665,262463237744553761983627837444),(1668,1765472634030112814),(1669,16108085391),(1670,8892344063958369771673),(1671,72845197092193284243374244),(1672,93695551328666361425813529),(1673,1013431975842226336),(1674,1013423729102028959),(1675,828750302635278483),(1676,14966907014),(1677,7416419879479216906373),(1678,106115020128409),(1680,703177750449056501326776868884),(1682,9298059812248247607377),(1683,6789122482486937452679),(1684,8892375604549595537584),(1685,828749752879423623),(1686,12027736547755672788998),(1688,262470492037476332790507159556),(1690,828750302635262087),(1691,8412544059460069523588),(1692,626470203877201505787961016374),(1696,103366958029716727928528918),(1697,139103590424749),(1698,16980123805),(1700,693273021577830176428665282580),(1701,1802309),(1702,11274756136),(1703,15369732297),(1704,344403809039455978297974571732169470836871),(1705,124523196739434889154707464),(1706,8892393620598513279152),(1707,107598678099293235598630948),(1708,1013431976714690761),(1709,1085491220154228896),(1710,13872496527367905648681),(1711,103366404595866019574505497),(1712,8302034753246813757597),(1713,2454458795566284518677898422566932),(1714,3088695),(1716,1013431976714576025),(1718,7121298999746992775313),(1719,255044967753976253774043537433),(1720,123708817047700),(1721,132506050871471),(1722,8377402722381794246931837765337110),(1724,15200662116070236815416),(1726,120959769223301),(1727,7416419872881677353108),(1729,12751593567),(1730,8892344075504718184593),(1732,9298172442926567202940),(1734,119860593524838),(1736,8301904132363334844569),(1737,1026904286045216792),(1738,123709823778911),(1739,11474419813180907388984),(1740,767581162075073007428059963416),(1742,132506252337342),(1744,13909097263396060184598),(1745,93091014604860055328464916),(1746,7674750867053080813713),(1747,9335133490565619351724),(1748,693273021061361875310730199057),(1749,1013430876397641881),(1751,7416460411875863240837),(1753,864795044384989340),(1754,16980385813),(1755,138551350993009),(1758,93091900089111838659616788),(1759,93092785762510957781098546),(1761,762606125446892033885715275796),(1762,16979828889),(1763,762608847411554062319732629524),(1764,120959433875589),(1765,68915449876284992362192921),(1766,1013430876128936056),(1767,1031430430090764457),(1768,693273020434010430175254290440),(1769,11437373172956055117849),(1770,124825391300854247923982358),(1771,262474421489161483201370275844),(1772,869299744128016546),(1773,869294245227544736),(1774,93091014622876103306788905),(1775,981897982156111924),(1776,9334921797191528104096),(1778,1085493417432424617),(1780,1335350),(1781,72846082603473813640847529),(1782,1139516820744904852),(1783,981897982156013608),(1784,132506050748575),(1787,107598678076772488547999780),(1788,105014904504479),(1790,101167217795220),(1791,107598678058758090038738980),(1792,72543740305954684611584150),(1793,14899724399),(1794,8892393616748611764393),(1795,596755109204251885999418310672),(1796,53199193144132843315757192),(1798,596747854320938922644857962632),(1799,9334921788944721117337),(1800,69218419633349396719222920),(1803,1013398437112578076),(1804,684615317376630808),(1805,13826056359),(1807,9335137981519319343266),(1809,126035128804232467466305562),(1810,8892402623947866505385),(1812,68009198643313239322280095),(1813,557131355212235081883017560223),(1814,55617081744409742328144007),(1815,9297920205609078169724),(1816,8892344075504718569632),(1818,716156463525953656),(1819,8892393607403165581487),(1821,122609238007928),(1822,648584323548848153),(1823,752181411314696312),(1824,13356089511),(1825,108203030288100962167349295),(1826,9335083946568651612280),(1827,15975407323077493055510),(1828,18777455028960228871762195688397635601),(1829,8892362091551220162729),(1830,11363739317949035880468),(1831,123710025072760),(1834,76171219011325635698483372),(1835,596757225045675537248810188957),(1837,8892344073304957091960),(1838,1085491220020043936),(1839,693273021577870709375000322068),(1840,58337459990954185596313753),(1841,1044936280432255139),(1843,62871780364728738858016904),(1844,1139498674708807752),(1846,9334921788944721109145),(1849,72544293960501566989803689),(1851,86869472370711),(1856,99136086568917154631327761),(1857,1139536612759691426),(1858,93392766444402401131790344),(1859,8301904120267162320926),(1860,9335137974922920820898),(1861,1080989262948409417),(1863,92367097372725),(1864,70124818818631641123307656),(1868,711634717660880919),(1871,981897982156275784),(1873,131956697145449),(1875,72845455265533977341075592),(1879,1139542662422692049),(1880,7084410015749225414812),(1881,762606125262424593148619890729),(1883,8621046651157975999391358970568708),(1884,7674777890300112347271),(1887,11474343244840013709350),(1888,76473450434699697889493151),(1889,693273020766173422891324063764),(1891,9335079424828760301736),(1892,1013432525396541492),(1893,626466878519432732774279430280),(1895,125355600846953),(1896,1008898683628757088),(1897,1080956277666685031),(1898,8855446054064213532768),(1900,125355265302633),(1901,109959283810405),(1902,125357748330601),(1903,131956428709953),(1904,8855450587906115731568),(1905,1080973869852729416),(1906,8117414157133615865989),(1907,860289795288826018),(1908,262463237855265752723526688774),(1909,1026935627428962436),(1910,8560302670631463428232),(1912,8892344075504718160017),(1913,125908712800453),(1916,812120101089511231571163136008),(1917,1139496477564600348),(1918,123160269267102),(1919,7084401003601631346843),(1920,1008890439170834528),(1923,139104395993248),(1924,14765555733),(1925,69292256807171717672991369741520412708),(1926,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742546 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c3bd8f0906ad 0x27341c283430e66 0x1c4c3348a1d0b3a 0x1d041e48a47147a) (w 0x40c1a18978808f 0x23d44e685a1017b 0x11a061c96f1cda 0x2b7c39e84f518e2)) (q (w 0x28fa023c72d12fa 0x291c4e6838f0312 0x390c1a48d028203 0x2c8c1bb8b21056a) (w 0x225412087f31082 0x1c4c39182e9113e 0x6261338625071e 0x28fa138c11f17bd))) (q (q (w 0x23d42d081390312 0xaa415e82db04e2 0xfcc39f86990d7a 0x27ec3968101136a) (w 0x177451e86691482 0x3b7c4f28047139a 0x45238041148a 0x10e41968da68203)) (q (w 0x18c11b829f053a 0x1b5c12f84a105d2 0x11ec40b8b350db2 0x17744f28a1d0d0a) (w 0x266476f8a45008e 0x22545918a3f0202 0x19a4391889d104a 0x291c51e87130082)))) (q (q (q (w 0x39cc22041898002 0x86c46882cd0e7e 0xeac04e8de103b6 0x1a4413488f50812) (w 0x246c4b78a4113f6 0x28f438986691a8a 0x291476f89e5139a 0x1ffc6e942718002)) (q (w 0x24fc73680c311ea 0x2c8c721818904e2 0x1c8c44f88950fe6 0x351448d896f1482) (w 0x17742dd87130cd2 0x27341c281011332 0x3b7c4f2804703c2 0x18945238041148a))) (q (q (w 0x6260008a3d147e 0x102412f8ebf1541 0xcb416d84410532 0xd3c39f85810d7a) (w 0x76c10d88d1059a 0xeac04e893f1bc2 0x167447a8a1d1cda 0x28fc31281890b42)) (q (w 0x246c4b78a4113f6 0x16ec51e86691a8a 0xe1408089990bba 0x279402381e1139a) (w 0x291c0208a451dbe 0x168427d40478002 0x23d407c81db087e 0x26d41428ded1bb6))))) (q (q (q (q (w 0x27340808999008e 0x25bc3348a3d0e26 0x291c0208edf13ca 0x2e5c03940478002) (w 0x314459080f90d8a 0xd0c1338c791c9a 0x2c8c44f877b0fe6 0x1c8c44e8825112a)) (q (w 0x2734039c47b0e2a 0xf2451f8a4113f6 0x119c3d941018e82 0x16ac0808189943a) (w 0x4042ce81888203 0x1cf474786b90f06 0x266439681e115be 0x2b0c2fe8e008203))) (q (q (w 0xddc095813f127e 0x1ccc1de889f0fe6 0x99c1c7896f0686 0x71e09c81c68313) (w 0x17942fe83db127d 0x4e414486c30e8e 0x26d41f98cd311ea 0x99c1c78ed50312)) (q (w 0x6264e68999147e 0x119c5e38eb91e01 0x16842ce88f5143a 0x3b5408084c30312) (w 0x350c4b78e83148a 0x3c042ba410193ca 0xeac3d986391c5a 0xc8449f869111ea)))) (q (q (q (w 0x30bc32e87830186 0x1c5451f86b90792 0x78456f873d0e82 0x246c522896f0e5a) (w 0x30e08089e51a8a 0x1b443a385210609 0x2e8a0c4cc2f087a 0x287423d83b91b06)) (q (w 0x2a5c1e3818f0eca 0xddc12f81890882 0xeac49f8de1027e 0x28fc2688d451cda) (w 0xd0c1c2896f1d06 0x1ccc44f87f3112a 0x28144bc4189939a 0x1a4408181391ba6))) (q (q (w 0x227c3f9818911ea 0x1c541c283430e66 0x27346a2891b1482 0xe94507418993ca) (w 0x274765418f87e6 0x16842ce88f5143a 0x19740c789b50312 0x11c08080c3147e)) (q (w 0x291c5228edf13ca 0x11e020800112de 0x39341de81031215 0x40627a85728187) (w 0x174c4ae80411431 0x35a45554189808e 0x34e42f88a5b077a 0x1cb44de89a319de)))))) (q (q (q (q (q (w 0x2b1c4ae86b90c52 0x3bcc49b418f8ba6 0x7862e98d690be2 0x23a4478807311f1) (w 0x1ce00188e511f6 0x243c081842f1161 0x1dec3ce8427131a 0x2cf438a8723113e)) (q (w 0x30c081891e84e3 0x1dec03982711c9a 0x2cf438a8723113e 0x35142e987410792) (w 0x30e13381c680e7 0x262c4d489b913ea 0x1cb40c780731c32 0x31042d58427167a))) (q (q (w 0x25740f080cb1a9e 0x10942e98ac71a8a 0x1ce2e981e11a9e 0xebc55b8dc51dfd) (w 0x31da0c7c5d30e82 0x71a138ccef0eae 0x296c159c26708f6 0x268c69c88ff144e)) (q (w 0x30c4e142cd967a 0x23ac4f089e908f6 0x2cf41668757131e 0x63c6a784251882) (w 0x62435c807304e2 0x174c020895d12f6 0x16841de4073808e 0xc163688398859b)))) (q (q (q (w 0x254c4bb82cd12ad 0xc146178a67129e 0x1d043968ac707fe 0x2adc75843258ba6) (w 0x8b430c82130986 0x353c602434f8bea 0x16847698267038e 0x268c47f8beb14b6)) (q (w 0x25ec192834f167a 0x27821ccc5d30e82 0x16840e3847b1a9e 0x23ac4e1865d04ce) (w 0xe643ab89e9131e 0x1d044bd8325069e 0x11c59e85d30082 0x3aba039c18900e6))) (q (q (w 0x7862e98dab03c2 0x34c2192cf091c99 0x27dc3df8abb0ad6 0xcae19585748733) (w 0x4ac09f8b0311bd 0x1b0c68588951746 0x19d423d87470e46 0x107438a838511f2)) (q (w 0x23fc51a88e911e2 0xef6212872d14ce 0x25e407c81031df5 0x2b346af43c78686) (w 0x1c8c37e86ff0c96 0x1d1c3618ba3112a 0x254c53c89b913ea 0x25ec09c8391078e))))) (q (q (q (q (w 0x1fa21e3cac71a8a 0x25e43618b230e16 0x40c4e88747112a 0x27244878a791962) (w 0x25ec1e389571352 0x3b8a1e3cac71a8a 0xef41e383cb98d2 0x32c2f88d4f084a)) (q (w 0x2b1c1e481e11522 0x174c4ae87411a8a 0xef602380410002 0x24242d0865d0179) (w 0x25dc4c0895312ae 0xc141e48c2f14ce 0x1cb43a08d45158e 0x1041de85d307fe))) (q (q (w 0x2ccc47540bd808e 0x227c3bd8324877b 0x270c3ab89d6864b 0x20c0608060878f) (w 0x18615d84d504e6 0x122403082b11525 0x15e430f84710ace 0x61c0d381a5028e)) (q (w 0x17c44ae86b90306 0xf0c6a7897b031e 0x1862e98741075e 0x2e8c060c4091c05) (w 0x60e09c88951842 0x21bc5a080c10fd1 0x357c42488450fe6 0x60c39186fd0dfe)))) (q (q (q (w 0x289c52d8c050183 0x3020c3c3910272 0x4e462989e108f6 0x1d5c0c340c18722) (w 0x18420180c18182 0xebc1e185f100e6 0x353c21283bd0e82 0x62435c8271031e)) (q (w 0x2f42e9897b12ba 0x2f41e380470082 0x119c19240618082 0x16844de81871962) (w 0x119c23d89e080e7 0x27a465883250306 0xf2403987571356 0xe442d085f50312))) (q (q (w 0x1d04030834f077a 0x2f402385d312f6 0xef42d080c10082 0x35644bd8741069e) (w 0x18402080bd0bea 0x2f41e380470ba6 0x353c1e540618082 0x174c02080611522)) (q (w 0x1efc22f4061808e 0x18ac13682470ece 0x210443283770c5a 0xd5c3ef87e5151a) (w 0x20441c181390686 0x136c4ec871b0c4a 0x1a64509897d14a6 0x40c52e83c912ba))))))) (q (q (q (q (q (q (w 0x30bc18281e11202 0x2b1c4df8741130a 0x1ce6a289270ba6 0x1d9c3f4886f01dd) (w 0xd5c03886fd0dfe 0x9b43ca87df02ae 0x4e41a181c71746 0x2764361847b0706)) (q (w 0x1d1c0ba8a291852 0x32c2f883af1a9e 0xf244ae8a1300e6 0x40c52e897b14f2) (w 0x30bc18281e11202 0x2b1c4df8741130a 0x1ce6a289270ba6 0x197c5298d4f1451))) (q (q (w 0x297445a80730caa 0x439684270ebe 0x174c020806114da 0x36d45c74001808e) (w 0x1d041e485f91292 0x1ce529871b0ba6 0x36cc75886d30e8d 0x1d040d68578817b)) (q (w 0x1cc30f80bd0ba6 0x27bc3a0897b137e 0x131c0308eaf0002 0x174c020897d09ea) (w 0x280a039c04712ba 0x1140bc870b0ede 0xdd45ba877f1952 0x1f0449581c51682)))) (q (q (q (w 0x20243d38a8d10c2 0xc5c2158805100e 0x103c09c838903de 0x26c1918ca6808b) (w 0x88c093835f06c2 0x2c544be8bd90aea 0x174c3a08b49187e 0x36d476140bd930a)) (q (w 0x2f46148cbb0f2a 0x103c62d8045134a 0x17e44a481470322 0x29b45328a130bca) (w 0x132c52983c90d32 0xb8c1f5895d12fa 0x26142e987411692 0x27bc1c48b15124e))) (q (q (w 0x186461f89010272 0x3abc030800100e6 0x276402385d30082 0xd3c477404580c2) (w 0x174c4bd8741031e 0x17d4423879480e7 0x30a4477847b1d86 0x353c52e83af1452)) (q (w 0x2dfc20181030786 0x174c4bd8741124e 0x240409c89ef0712 0x26fc4ae86b900e6) (w 0x236410b8dcc817b 0x2a34402842b0636 0x252420781e7122a 0x26fc1a180bd1c8a))))) (q (q (q (q (w 0x1d041e4804114da 0x24044f783890ba6 0x257402286b900e6 0x2f603080470002) (w 0x3065148c290565 0x2e8c14e879516f9 0x127a065c6c305f2 0xa74031815916ce)) (q (w 0x18cc065874705ea 0x3542065c47b08b2 0x392458888d90106 0x372407c811506be) (w 0x174c3a089850af2 0x71c129825f0196 0x2974060847b134a 0x2c545a4892703de))) (q (q (w 0x26141c48139017a 0x27bc3a0804114da 0x393c6a78c291452 0x1ae403989010ba6) (w 0x11c000895d008a 0x603089d900c2 0x294c3358c711451 0x11653685d312fa)) (q (w 0x353c514865f14b9 0x11c2e98001008a 0x6020806114da 0x374a020c5510c31) (w 0x2de44bf4045972a 0x1861c680c2808f 0x3372039c3151135 0x17dc31040bd90c2)))) (q (q (q (w 0x1c344fb40c18a96 0xaca061c13f122a 0x164a065c6670b3e 0x22540c188410bca) (w 0x99c16040ef8272 0x10246c141478f8e 0x61e2cc83868307 0x62611f868d028d)) (q (w 0xb20c7c6991bed 0x3522016c0e105ba 0x11442c6419183e2 0x33944a941a5889e) (w 0x6b60378c4e834f 0x78636284811569 0x295a138c13d1449 0x3422158c68f102e))) (q (q (w 0x205c59a87cf05da 0x8423042b18562 0x3032159c4a10932 0x1f43c287670ada) (w 0xad424c84a10042 0x3ba03ec00308f6 0x3f420042c188f6 0x49405942f9820a)) (q (w 0xc5e3408b428167 0x210439486450b25 0x27a432b89e68637 0x26e433189b0864b) (w 0xd7e23d8b46869f 0x12ca1b0ce87131d 0x3ba1c3c4bd00aa 0xe440aa43bd93ea)))))) (q (q (q (q (q (w 0x358a1e3c5a10272 0x27da1ebc39d0206 0x154c00743db98be 0x1c466143eb8a8e) (w 0x4dc241859287db 0xff62b68742826f 0x100e23d87bf0f71 0x19243a385e50771)) (q (w 0xdc4328440d8d86 0x3b821b8cb231746 0x7740ac442f8bea 0xc6434b444f8266) (w 0x11c619b8b7088a3 0x28a2074c0e90211 0x3772084ca470b2e 0x100a242cda31dd2))) (q (q (w 0x3052201c8411646 0x12c3914489824e 0x122e10c861c8097 0x186a132c26104c9) (w 0x28aa248c5f30b8e 0x127e5248a551182 0x141c28287090b19 0x99409a83768957)) (q (w 0xe0c1a180fd020a 0x52c1f18cd0826b 0x159a25fcc4517b6 0x132e26584d1111e) (w 0x132c2ae8d4f1d5d 0x187410686190b92 0x4c46b144cb8b92 0xe741c288e889bf)))) (q (q (q (w 0x16e41e181a289f7 0x18743a085c9185a 0x12a0d1c4cb0b92 0x270a265c07503da) (w 0x972285c3a10722 0x143e15082990c6a 0x12a29cc7150d21 0x1ab4517404b80ee)) (q (w 0x153e03a87c48a7f 0x265c51c8671145d 0x161e6b28b4e8ad3 0xfea2e0cd9706f1) (w 0x197c26645ff8b9e 0x10861ef8420899b 0x180e0ac801d02a9 0x120e1368483038d))) (q (q (w 0x18162b0833501c9 0x15ca071c22101c5 0xf74759460b8ba2 0x18e612b8b848c37) (w 0x38a41f783e31c55 0xa0a31ec37d167a 0x191618a8079167e 0x33f44fb85ad0561)) (q (w 0x141443088411646 0x5640ad87970f2a 0x1964312859f14f6 0xf94221450588f6) (w 0xd0c02245ad8432 0xe945b18364808b 0x2a5c6e786848c93 0xe9414c829f0672))))) (q (q (q (q (w 0x198600089b28c9f 0x2622334c3391cc5 0x20fa335c0010e9a 0xea45ea468d8e9a) (w 0x19ac41f46918466 0x2614009800d002e 0x11e623c84988cd7 0x2d0c4b346978a0e)) (q (w 0x1a8e11986530cc6 0x4c0068017109d 0x1942335c66b0d6b 0x1c8a23fc26d08fe) (w 0x1a8c76c46518cca 0x8cc33e8b428d47 0x1b3e6e3801a8d7b 0x5c24d843301f2))) (q (q (w 0x19ac1d58013001a 0x1d2c4b746d191c6 0x624368894e8daf 0x1dec00089890686) (w 0x2c8c44b8861113e 0x1b463518723112a 0x5c07c81190d9d 0xae2367c013001a)) (q (w 0x20d403180f10f26 0xaac203849b02d6 0xadc009800d002e 0x1fcc3358207069a) (w 0x227c3bd86cf0f8e 0xd0c4c486a30e46 0x309441c40f191c6 0x15ec2db806308b2)))) (q (q (q (w 0x3400b85d502d6 0x1b3c07886d70026 0x1dec41286d112e6 0x2624391889f113a) (w 0x81c1a180010d46 0x261433588e3125a 0x126e38a898481e3 0x3c4368c3851309)) (q (w 0x360c2c940f18936 0x20e423d8ba30daf 0x1024133894f1722 0x21041ba83770d9e) (w 0x227c44a87f30ef6 0x2c4400087231312 0xd0c009800d002e 0x3c409586d10936))) (q (q (w 0x238c49682070d6a 0x3682370c6530cd6 0x20d4371c72304ce 0x194c37083ab1622) (w 0xd0c009800d002e 0x3c409586d10936 0x1b8633588e30d6a 0x2c4441a86a30dc5)) (q (w 0x4c00680170756 0x2222371c66b11c6 0xcdc03189811752 0xa6c748866908f6) (w 0xddc133894f163a 0x227c44e87f3104a 0x3400b86a30e46 0xadc11a82330026)))))))) (q (q (q (q (q (q (q (w 0x1b844c286e30cd6 0x126c078812b0da2 0x259a078c6b50686 0x253c5d1847b1afe) (w 0x2624133840d0d9e 0x437183770812 0x25ac0a6813f04d2 0x22540df834311c6)) (q (w 0x1c8c44f877b0fe6 0xe1400980170d46 0x1d244c4440d8e2a 0x2c4420680f08937) (w 0x3c60098017001a 0x3400b8001109d 0x151426c440d8026 0x187431085c70ba2))) (q (q (w 0x1ad62e88bd68d47 0x1a8c2fa85f109b2 0x25bc4b386a3843e 0x238c4b585990b3a) (w 0x37a44c280f10cd6 0x254c1d3889881e3 0x3c468e89528d9f 0x3c633588e30466)) (q (w 0x69c1b381250809 0x1b461c28a9e834f 0x2c3c4308b9b0add 0x1f92123c2470e36) (w 0x15be1a187df1d6e 0xadc11982ab034d 0x171c30e41a792a6 0x2c44206849a856f)))) (q (q (q (w 0x126e0098017001a 0x13662e885c709b1 0x2a62370c55f1b49 0x2b40da46e38686) (w 0x212c3a488ee8dcb 0x13242678cc70002 0x11c2376c49b09aa 0x2c8c1cc4471883e)) (q (w 0x1c142c843999082 0x1d6e0008a708e87 0xf04154841d0809 0x1d7e00089f2880b) (w 0x13c412c8031096d 0x12de35f863b05b6 0x1caa3b0c5631005 0x240a395c8f1084a))) (q (q (w 0x1cae000872b0e22 0x15da3b7c13116bd 0xe2c4e54785823a 0x1e4e07e87668f0f) (w 0x1bb2179c86d05e5 0x643d3ccef001e 0x3723d7c55118c2 0x1ac20140dd810a)) (q (w 0x1894079440380e2 0x99c5bd40f384ce 0x11e1a180468f73 0x36e072851901b5) (w 0x4e45a587e102b1 0x6462cd81908a33 0x45a3e0c5a91961 0x174472e41178c4a))))) (q (q (q (q (w 0x40c1ef83528f97 0x4141e782648fb7 0x2a145a5861b01fa 0x1c443f9877b06ee) (w 0x15e23fcc3430722 0xd1c1bb47fb8b8e 0x45a3ffc34304ce 0x16946264117847e)) (q (w 0xe9419c829a9007 0x1e1623487849013 0x2c9a406c5cf0ae9 0x196c312896904ce) (w 0x204422e856e9023 0x235222ec3431bba 0xdfc550456f8232 0x17542ba4811881e))) (q (q (w 0xd7e2cf835e9043 0x131e26384d10bc5 0x332268c46d1ae1 0x17446ef40cd8606) (w 0xc0618082ba8607 0x377a415c0090251 0x122a417c54b0aae 0x3444498448b8baa)) (q (w 0xc0241ac409083e 0xf0437d86f905be 0x183c5a28af68603 0x211e32a831e9077) (w 0x99242ac3e50889 0x130c31042658692 0x8445ce8e6090b7 0x223e18c8a08910b)))) (q (q (q (w 0x8045ed832907c9 0x154c694489196b6 0xca46178c009127 0x22863a589c09133) (w 0x1da2066c5230199 0x2702291c07100d6 0x22964de86610e92 0x20be45285c7105d)) (q (w 0x2704417874b1369 0x35b2417c9bf0cc2 0x20bc30e48a5867a 0x119c58948b18c42) (w 0x22d619e8ae89167 0x39245cc11d17c9 0x20aa072c21b067a 0xf940dd482b8022))) (q (q (w 0x27020ddc3271896 0x171c18148bd8e9a 0x1234460894c8607 0x264a462c55d0976) (w 0x4143c948c98b4e 0x12ae28184aa8f27 0xb461e082d11dcd 0x13fa06ec55501b9)) (q (w 0x40c48c4555935a 0x23fa46fc9b311e6 0x8422f48e18e92 0x85c2ea876a8043) (w 0x18fc5c2845488bf 0x2136376884c8ed7 0x260212bc76b04ae 0x2d8430f476b8936)))))) (q (q (q (q (q (w 0x278a24bc527092e 0x16a450d48ed8eae 0x30a451c8905884a 0x24263af8a38920f) (w 0x27b2486c2170161 0x28da48ecdb7187a 0x27ca476ca3911da 0x1d24524491d923a)) (q (w 0x3234495ca451243 0x2506779863a9263 0x15dc2b985cf1055 0x171c2e88dee92a3) (w 0x118c2a984bc92b7 0x25ce0818dd092c3 0x1da20fac38d03e9 0x253a0d6c1ad00d2))) (q (q (w 0x1b8c68889531a1e 0x126c4c082350466 0x25dc76c8d970262 0x3e40ee815492fb) (w 0x253c1d28dfd19da 0x1e743718d1112a6 0x198c391889f0fe6 0x25dc0988391084e)) (q (w 0x25fe00089890e22 0x25fc41c86bd12f9 0x25ac00089890e22 0x4c00680170722) (w 0x25da24dc49b1302 0x102424d80f181e2 0x29e44ab841f125a 0x25bc35188768937)))) (q (q (q (w 0x16742cc85a11072 0x34009849b12d6 0x25da24dca79002e 0x244c55a46a38cc6) (w 0x174447749138a2a 0x6040eb492d8b8e 0x1af635e876a92fb 0x1daa084c1870211)) (q (w 0x17c40d146698cd2 0x241e0a789068347 0x92a075c38101d5 0x1744020424b87de) (w 0x32e1c680ca8083 0x2512449c67d1125 0x1c6430d43938726 0xd7e333835e8c37))) (q (q (w 0x7d2180c2d10601 0xd0c24941f58b36 0x228e1c088a28927 0x1dba022c3830089) (w 0xe0422e476f871a 0x45e32d811688bb 0x27f20ddc2150375 0xc5465741a5834a)) (q (w 0xf5e38a83d6928b 0x622079c65b01e5 0x196c0a341898cb6 0x14661c18518828f) (w 0x2fda201c07b0805 0xe0411c497f83be 0x125624a84968473 0x297a1ccc59f0731))))) (q (q (q (q (w 0x295224bca2b0cc6 0x27424c0ca5f0cae 0x297a4c3c9c90cc6 0x238448149918cba) (w 0x26464c88a6e91c3 0x356a4c9c3c303ad 0x16cc575499b843e 0x35824cdc21f1336)) (q (w 0xcbc6aa499d8b96 0x2cc45ab499f8d62 0x1a8e3518966935b 0x247a4d8c54b0a49) (w 0x269a4eac9170cc6 0x303a4eeca2b0cf6 0xafc31649df8552 0xe0c38c835693d7))) (q (q (w 0x325c13e49f38686 0x1c641ef8aa684fb 0xedc1da837493eb 0x37605780dc876f) (w 0x27f62a685591d3d 0x24a2501c1130ae9 0x44d34a058002 0xade2f982b69413)) (q (w 0x18822f9ccdf0fcd 0xd9a507c61d09de 0x124a50ac237022a 0x1fb45878da3020a) (w 0xddc3f7886f0f86 0x11e2cf80469433 0x2a2a50fc5d51af9 0x227c44a87f31646)))) (q (q (q (w 0x4b41dd87f6944b 0x1e043b1834901da 0x9416488fd0f5a 0x21843128dff063e) (w 0x4b607c8bc681db 0x119c6798aa51095 0xeee2e38d4e8593 0x26443408061134d)) (q (w 0x119c2d088c1097a 0x23f653883bb1b12 0x270436884090e8d 0x34643ca8a8d0592) (w 0x12a402a89831546 0xeec6c488fd00c6 0x29c409c8467025a 0x1c8a096c4751476))) (q (q (w 0x12a64c082c981de 0x168423a812d1416 0x4b651d8a710722 0xe4450585a10951) (w 0xcac30e44a994e2 0x17c453883910b8e 0x16844c081391b12 0x1862195ca711416)) (q (w 0x23f619585c70be2 0xde45d782ef0fa1 0x99c4aa823b0b0a 0x11644d3862f0132) (w 0x25b403184b5138e 0x76c4948d631942 0x29a456286210baa 0x29543128139142e))))))) (q (q (q (q (q (q (w 0x218444f87f30906 0x1c8c44a8b23112e 0xe4450585a11302 0x292e19584a914e2) (w 0x1164343827701d9 0xf5c03184b50976 0x1fcc44b8d631942 0x3b61c88723113e)) (q (w 0x24a407681db0c41 0x4e450b8a690baa 0x29bc721832b0906 0x2c8c52a86251496) (w 0x282c2d08723112a 0x186453889810722 0x1a7411340ed8656 0x180c0318dd7096a))) (q (q (w 0x218444f879d1942 0x89e2d08723112e 0x375c00f80251305 0x1894317862b0d3a) (w 0x225c430889f0f3a 0x1a1e1c885a10e46 0x7b407c88d51251 0x1b8403188db1306)) (q (w 0x89c3438459096a 0x12a444f879d14d2 0x163c2b58b0d0656 0x1c8c44a88410272) (w 0xe4450585a11302 0x3b42f28099134e 0x9ba113ca5514e2 0x12cc23189ad0a3e)))) (q (q (q (w 0x269c1138a6f0d06 0x23f407685e50132 0x3b65388a550656 0x248c113c9bb06f1) (w 0x1c8c44f88950fe6 0xe4413382890d86 0xcae09c8a710b42 0x1fbc3e186db0571)) (q (w 0xa24195870106ee 0x19f44d38a6f04ce 0x12cc03186530d02 0x119c1dd8d89096a) (w 0x16841c8812d01da 0x3b651d813914e2 0x17ac4a58cbf1965 0xa243b986c30bca))) (q (q (w 0x3232096c6ff0e02 0xa6a195ccb31012 0x1a0419544a9952e 0x97c13389a704a6) (w 0x1c5450589c1025a 0x373c254432b9492 0x236a254c3a504a6 0x26c0ac868783f6)) (q (w 0x1e4c542469d80c6 0x7c449480b31382 0x262450b87670c06 0x252c20a87fd0722) (w 0x191c3fb46e1884e 0x15b43fe85910d26 0x4e41b786e1082a 0xdbe213826b0b36))))) (q (q (q (q (w 0x134c52a869f14dd 0x28ac4e0869d1c22 0x218423d86470dc6 0x17942f385e90fe6) (w 0x128c44f88971842 0xe444c48a170e46 0x2702323c26b0272 0x1a4e38a8a0b04a6)) (q (w 0xde41a4841f0c8d 0x227c3f9813906ea 0xdba323c3910e46 0x29521b7c5e70bd6) (w 0x183c2dd84e30b6e 0x3e403f8dd70a6a 0x28ac6b18ca10c06 0x1b842b5847b03d2))) (q (q (w 0xdbc586858f166e 0x120c09c8a1714d2 0x227c3bd826b134e 0x2254420889710c2) (w 0xe44391889d10ae 0x12a433f8c8c86df 0x262438a8a0b1382 0x323c1cc86aa89c7)) (q (w 0x18943168dff09ca 0x21e414c825314aa 0x3284301896d00c6 0x24a40f8819101f6) (w 0x2d2c4e083a50166 0x1dec4308a971296 0xecc1528411076a 0xdbc44f8897112a)))) (q (q (q (w 0x29a412f84e30e46 0x120c09c8989142e 0x1b820c8c9a70722 0xddc59085eb0692) (w 0x22543f9877b1246 0x4b41778723113e 0x120c09c81910512 0x17020c8c9a70722)) (q (w 0x4b609c8391025a 0x138c3238c030945 0xe440c8812d04be 0x297a0c8c9a70272) (w 0x1bfc38889f70002 0x1fac48142a58272 0xe444f889c11a9a 0xdbe1c58385071e))) (q (q (w 0x81c5c88dbf1381 0x32321ccc3ab0fd6 0x97c1aa82371c1a 0x1a741d9898906ee) (w 0x102c4f883991206 0xedc1ba84111296 0x1e741a4877b0fe6 0xdbc2cc8723113e)) (q (w 0x297a1aaca2b1416 0xe9414c82370322 0x240c34e83551382 0x252c4f88a970732) (w 0xdd412f84110816 0x1e743bd83b706ee 0x1664391889f0fe6 0x282c4c483490766)))))) (q (q (q (q (q (w 0xd564d38a2b06de 0x29241b7c0ed14bd 0xd564c08a2b06aa 0x12a21ccc1f107ad) (w 0x1c5450589c10cfe 0x1e8c0b943b39312 0xb9422d84e8876b 0x2954215862f0c5a)) (q (w 0x257c1e482371456 0x29bc5f38bd5138e 0x2d0438583490eae 0xe2c207837506f2) (w 0x202c42589db00ba 0x225c430889f0fe6 0x8dc5fa42e58256 0x24543858bd519e6))) (q (q (w 0x29545058a3b0716 0x252c172810d13b6 0xed40ed820902ba 0x225c430889f0fe6) (w 0x18dc717410d9382 0x99c434415d813a 0xed6056860485cb 0x29221dbc23b01e5)) (q (w 0x315448e440b991a 0x102c1d486371c5e 0x1fac48e445b94e2 0x174462445b88b6) (w 0x167451586831a1a 0x5744c0810d0e46 0xe2c50587591492 0xea41a689f112be)))) (q (q (q (w 0x276c60d845b14e2 0xa140ae8c54821b 0x28040a2445b8752 0x4361d4845b021a) (w 0x2d941e189df0575 0x5ba07bc0f715ea 0x4344c480f71c5e 0x2ffc14240f78752)) (q (w 0x3de1d4810d01ee 0x310c1c7877514bd 0x16640448a2b13b6 0x28a086c94b0bd6) (w 0x1224086884b0eca 0x2ffc52489a71196 0x5b4103821b02de 0x3264537410d81ee))) (q (q (w 0x29c2142c9890eaa 0x2f1c257410d821a 0x16ec41d445b81ee 0x34946058ab708b2) (w 0x166422d8a2b13ba 0x236c4a585eb14e2 0x87c10d82071492 0x116e07b89a703b6)) (q (w 0x3bcc2a680c901c1 0xa1452440c98b8e 0x33cc19380370192 0x2f3442580a3156e) (w 0x2eec69a80f71196 0x116c0b98cd307de 0x3265e68144806f 0x229c68d8d351095))))) (q (q (q (q (w 0xa1401b8a70850b 0x6d201bc0f708b6 0x35e06b8c4b030a 0x6d64d3866514bd) (w 0xadc596854b04dd 0xe9c48e82090f96 0x12261d3891c88b7 0x128a257c5c7156d)) (q (w 0x252c621840f1b2a 0x276c1d3845b13e2 0x2b8c2768a0b06fa 0x118c515859d09a2) (w 0x174451d811f0af6 0x3dc69b44e394e2 0x28ec23784e31042 0x47c2e884d10af6))) (q (q (w 0xbd617a833e88df 0x1bdc37c86330d81 0x2d42bb82f509c7 0x17d4365822b0e8e) (w 0x116c24482f58a96 0x9bc08f83a70752 0x116e52484af08de 0x9bc08f82f51239)) (q (w 0x29240df84af08de 0x824064816c85eb 0x32622d8a49023e 0xbd410f8bb710b5) (w 0x9bc08f89890bea 0x116c52484af08de 0x5ca064c0c91296 0x3dc51d415d82ba)))) (q (q (q (w 0x292455b85d50192 0xea40ae40c9823e 0x2a2452f40f7823e 0x252c2f5859708b2) (w 0x212c0a28a3b19e6 0x4ac0318bcd1456 0x5b469a8173050a 0x3dc4d380c9023e)) (q (w 0x27c43ac8a7081ef 0x3dc0aec3a7028b 0x57406440f78192 0x8440868a3a82bb) (w 0x322086c11f01ee 0x57408680c9828a 0x2b5c01b8a3a821b 0x5840b1811f0192))) (q (q (w 0x297a01bc0f7021a 0x1a4c5a140c984ce 0xb8427e86c081ef 0x148c77c84a0821b) (w 0x1b2443f88810f9e 0x1f2c76488b0828b 0x58633088bc82bb 0xdd2142c749137d)) (q (w 0xb865468841170e 0x2d5a17ac53d02b5 0x19ec64a445b8a3a 0x5860b089be88df) (w 0x19844e082851379 0x12262d089b2850b 0x4cc1fe86031bad 0x13a62f581e91502))))))))) (q (q (q (q (q (q (q (q (w 0x228227ec1330b25 0x165e4df89b50cc2 0x5844d5415d82ba 0xe441a783bc82c3) (w 0xef64dc89a9137e 0x1c4c4e08aad12b9 0x17062cb89bf0e22 0x26da244c489137d)) (q (w 0xd3e4df834f1a9e 0x2b1456e8a0d1105 0x165c1a78723077a 0x17044d489bf0722) (w 0x262a1a7c4890daa 0xef43f98e25106a 0x2d543298723113e 0x17d43a38a790666))) (q (q (w 0xd3c41783030d96 0x5844a989b31372 0x26a44df83910b2e 0xc0e24486d50b82) (w 0xc0c4738b1702b9 0x165c3008161084e 0x1dc0f28ca082bb 0x17e410180b082c3)) (q (w 0x5760ae82848607 0xfcc44c8bbf19a1 0x335422042858672 0xe9c1f9896b050a) (w 0x1fcc3e3827c850b 0x6ac663427d84c2 0x2f720d5c62307fe 0x1d2451b834f8bea)))) (q (q (q (w 0x174c2e88a3b198e 0x171c3da41ab8356 0x28b40d5c1ab077b 0x3e408b4287850e) (w 0x2afc2ba8459145e 0x3aa08bc5cd0f66 0x2afc39e8a2f0d32 0xf9e1f3873e87ff)) (q (w 0x1a6435680eb145d 0x45c663854707ce 0x272c4cb8a310686 0xa147078cf702ba) (w 0x1d2c3aa8a3b146e 0x1c844b581ab145a 0xe9c5e84117850e 0x28ec7838a2c8357))) (q (q (w 0x278c476874d0eb2 0x17d46634117822e 0x2bac143c6210b8e 0x28b4483855d0f96) (w 0x122608b88f30b4e 0x2f642e9822d198d 0x28dc3a48a3b0346 0x169c4838a2d0912)) (q (w 0x331a08bc11711e6 0x188c11684f10346 0x28ec51685d312ba 0x122651b87550e92) (w 0x1bc4278c6cb198d 0x1ab42ae85c90bae 0x198c5178a1b157e 0x38c22cbc6530cae))))) (q (q (q (q (w 0xb4437b45c18bea 0x17d4365854b0e8e 0x30042e485d7198e 0x18164b58abf0d5a) (w 0x12220d5c1ab02b9 0x1ed4663462f9cba 0x18be244862f0b82 0x13bc319c5c7198d)) (q (w 0x174414346478a96 0xa1e244862f0c8e 0x8c43a3841919a1 0x224a20cc5f50d96) (w 0x24f227bc4f719c6 0x18be204841f1a22 0x171c323c5f11ad1 0x1a7e5b1815c8cc3))) (q (q (w 0x107453c8c2f1911 0x161c39946ab92d6 0x23cc60082788b0f 0x3bca13cc28507e6) (w 0x1bdc53585b30986 0x2d2c36682370e8e 0x2afc60083c9185e 0x62451786ad1132)) (q (w 0x22543bd88611646 0x1c54399889f112e 0x25ac1c7827902ba 0x265c4e58a310cca) (w 0x14fc37941898d56 0x237c4bc86530cae 0xf2461783f90d9a 0x5744e584450686)))) (q (q (q (w 0x383c57c833911e6 0x28ec3558a310312 0x28b43ac874b13c6 0x122408b896b050e) (w 0x1b341e68cc6822f 0x5941828cf7083a 0xf5a0b2c96b0ba6 0x39320c4c5a70262)) (q (w 0xa16433877b190a 0x272c1428d4b063d 0x1a6451883c90cae 0x28bc0ae873d0e82) (w 0xa165638abf1422 0x8c0ae818911e5 0x246408b81db15f2 0x1cec145893d1a8a))) (q (q (w 0xf9c3568a2f0cae 0x17742e68cc70986 0x59451682851462 0x9e40ae402392d6) (w 0x8c4cb838f01d6 0xf9c34c86ad145e 0x5945168a310986 0x17742e68cc712d6)) (q (w 0x10c47444023850a 0x272c08b896b0046 0x265c01c850e8047 0x97c1338063185a) (w 0x1e6c4ae8cb502a2 0x39343ef87e7151a 0x28c40ae88df0686 0x10f421d83f307ee)))))) (q (q (q (q (q (w 0xe4410c81db0792 0x109c58c88f30262 0x272c08b820f127a 0x8c51b8755145a) (w 0x28dc3aa8a2d1656 0x9542b440238046 0x10840ae83630496 0x358c0aa8797161e)) (q (w 0xe609883910e22 0x272c03a8ce10c5d 0x1adc3198ac482cb 0x389470286cb0e8a) (w 0x241c5188165132e 0x233c3a48a370072 0x10dc21a84310442 0x4c41c8896b14f2))) (q (q (w 0x2464107893d1396 0x2c644798a2d0432 0x8c51d84270e96 0x237a01cc11703b6) (w 0x10d401c80f906ca 0x8642138b190862 0x8c51d874b145a 0x171c2784039822e)) (q (w 0x59656280410e8e 0x17d42bd8463198d 0x6260b285f10c26 0x198c0b0424b920e) (w 0x92c0c48a1b04ab 0x1d2451b871101f2 0xe4401c8221119e 0x28b4107893d0262)))) (q (q (q (w 0x28ec3a58b1911e6 0x62608b84270046 0xe4450d890704a9 0x373c0ae424b8262) (w 0x267c72584210576 0x1e5c4cb8a2f161e 0x55432986650cae 0x28dc0ed896b1ac6)) (q (w 0xe4410c89190e92 0x233c12581890262 0x28b4107893d0442 0x109c3a58b1911e6) (w 0x8c51d8711022e 0x9e62ae8dea84ab 0x1e2c3268cc91a11 0x104c38582bf145e))) (q (q (w 0xae413f84f70822 0x2c8c3e18d11196a 0x5443ca8799151a 0x9e44cb807504ce) (w 0x17c42fa8cc708c6 0x92c12a871d02ca 0x28cc1c881310312 0x1d2451b871103b6)) (q (w 0x24f42138b1911e6 0x28b411088cf041e 0x45c0118a3b0e96 0x29c3c640398072) (w 0x1a9c163823b0622 0xe44e5416590c2 0x33dc51d40399462 0xe447689e30e9a))))) (q (q (q (q (w 0x17c42e485b88313 0x1d1c374873c84ab 0x367466385f10b92 0x9e41688b2a84f3) (w 0x1d64516896b0312 0x23b44f1874d1476 0x59c1d841898072 0x3cc11b8c2306d2)) (q (w 0x1814517873f0d32 0x331a079c9971462 0x3b046ce85c90bae 0x9e665e896b1bf2) (w 0x1164479811f0af5 0x2a34430862b1a22 0x257440288070d32 0x3cc1e4842b0ba6))) (q (q (w 0x1c4c3c381db132e 0x45c51886250b2e 0x24f42078605145e 0x28ec3ac8a2d04f2) (w 0xe44f188ed0e9a 0x9fe5068cc681e7 0x218431584590f66 0x1a641e4842b100e)) (q (w 0x76c2e9895d1656 0x18942cb87130f0e 0x181451781171462 0x1d3451d8759145a) (w 0x387c01c88ed13c6 0x24f4207896b01e6 0x28ec3ac8a2d04f2 0xe44f188ed0e9a)))) (q (q (q (w 0x174c0d1827e81e7 0x28b44b58e1f0347 0x23b43a68a3b0eb2 0x9e60ae803913c6) (w 0x1b3437b86b30345 0x8741d88ec718ea 0x265c18a88cf0ac6 0x18144b580f304f2)) (q (w 0x28b40ae8189022e 0x278c3a68a3b0eb2 0x3ce4e5803911da 0x36741e18255198d) (w 0x33dc4bd8cd70576 0x23b44b585d31656 0x1d3451d8759145a 0x233a0d1c03913c6))) (q (q (w 0x3894479893d0496 0x265c1098203042e 0x174c59583ff1b66 0xd340d186cd1396) (w 0x1c4c518818901e6 0x28ec5168605145e 0x278c476874d0eb2 0x57201cc1170072)) (q (w 0xbf43a340f387e6 0x179420483631776 0x4e412f892306f2 0x45e44f87f3112a) (w 0x1a0451582c114bd 0x16844c481170952 0xe9401b89030722 0x16841c8872304a6))))))) (q (q (q (q (q (q (w 0x45e00080371206 0x14c425811512bd 0x194c31c84a90546 0x94c6e78a97022e) (w 0x45e1d280011312 0x2d8c3248af51955 0xd8a0c4c3a51312 0x8dc14c832116c6)) (q (w 0x227c3ce81910d3a 0x3b44c08a490e46 0x9dc09c8391022e 0xdc48185a11312) (w 0x297c4ed83a50002 0x1a0425441918002 0x44c481911416 0x128436c864a8323))) (q (q (w 0x357c422882310de 0x193c53789db00c6 0x1bf437f86930766 0xdc48185a11312) (w 0x644515847b092e 0x276a0d1c00114be 0x51208bc001022e 0xfb42b5876913fe)) (q (w 0x164c2c887bf0a1a 0x21844208ba3104a 0x9ac44b8895113a 0xe4424181c70e46) (w 0x45c52a89db0272 0x28ac24b847b0346 0x285c5348a5f0322 0x401b89030b42)))) (q (q (q (w 0x282c4c087228323 0xa9418b8a2a8347 0x22740d18253022e 0xf1c3ca879b1082) (w 0x11c407c88db03da 0xe942d08b630c92 0x24a401b89030722 0x2ce00089890166)) (q (w 0x97c5b5847b14bd 0x45c38086ff0322 0x240c1c881390b42 0x252a125c001006e) (w 0x240c1c8839f0166 0x3e44c08a0b006e 0x262432481251252 0x285442640b38002))) (q (q (w 0x292450085eb0dc2 0x2c842f280ed09a6 0x248c515835506f2 0x11ec3f9879d0ef6) (w 0x71c241889f112a 0x16844c489810346 0x97c52f83a504ee 0xdc48183910272)) (q (w 0xbec13982e30002 0x1a0407b41a38322 0x68c08b824b1456 0x384451540f78002) (w 0x62405980530496 0x644000898901ee 0x32aa029c00113b6 0x2d0439140b3822a))))) (q (q (q (q (w 0x1e543cd8a8d113a 0x45e2d08a3a81ef 0x2cc1b3803d0aed 0x10541a48376807b) (w 0x10c2f58267025a 0x1bc09c838d0b1e 0x210449188010b0a 0x28ea021c96d0fe6)) (q (w 0x229c5158a5f0196 0xdc481803d1096 0x28ea01ec9a713b6 0x45c481406f8272) (w 0x3241bb40b3806e 0x297a0c4ca8d022f 0x3ec02141918196 0x358c177889f112a))) (q (q (w 0x4b414487231942 0x285c13380610656 0x6445158139071a 0x297c021ca4903e2) (w 0xdc48181b5134e 0xdc1b7890280c3 0xfc0598a3b00c2 0xf621389db007a)) (q (w 0xf4030c1911455 0x240c4ed8a3b134e 0x4941b2403d806e 0xf601e8c9f1252) (w 0x32843ca87010311 0x236c09880750a9e 0x76c10082151296 0x1e52059c5a7071a)))) (q (q (q (w 0x169c1c68b5f0312 0xdc0378902825b 0x3284380812c80df 0x1d42d3838d00de) (w 0x292401b890303f6 0xcf4222406f91b6 0x2cc64f806f0816 0x276c0da89291492)) (q (w 0x1be4d380371206 0x18c51583b511b5 0x3dc0ac88030ede 0x107c4a5813103d2) (w 0xe344c48a6f14f2 0x240c49480b30b4e 0x1bc3aa8409006e 0x6d44d389db1492))) (q (q (w 0x252c2a788da80df 0x262453c841f015a 0x6f41c6840901ee 0x4e410c81250baa) (w 0xdc4818a3b0b42 0x312c53f85788167 0x4b616985d50302 0x61405889631095)) (q (w 0x3b940578c4b01b2 0x4b44a5854f11b6 0x6f40dc8989088a 0x45a06cc2190baa) (w 0x2a3444e87230e02 0x2cc06c87950f36 0x1bc51d81390b42 0xe3464f8929024a)))))) (q (q (q (q (q (w 0x6d401b8903134e 0x3b4021406f93b6 0x168406584831456 0x109c52f838d1476) (w 0x6d403780371206 0x10e53889a713b6 0x1be1f281bb1c11 0x2ce6fc85fd03ad)) (q (w 0x312c198841712f9 0x3b61a5826481b3 0x213208bc0891a4d 0x344c677412d8286) (w 0x99c50c4143885e 0x61629a860e8303 0x240a0c4c1e502a1 0xe0c0c041918002))) (q (q (w 0x451b41818686 0x6e62d08a368347 0x1794310855f11ad 0x7ac18d81db03da) (w 0x10841ef87df12f2 0x4e41a183850206 0x18742a8842e8377 0x249410c85d50c46)) (q (w 0x28dc6468a450376 0x296c0d18a6f0372 0x1fe20dcca6d144e 0x323453641bb847e) (w 0x171c6b441a38346 0x92e33088fe83d7 0x50e52286b50285 0x68c522821f0496)))) (q (q (q (w 0x68e51381b911fe 0x47c0dcc5d115c9 0x229c69a884c8497 0x87c68d8aef0fd6) (w 0x50a12ac15d074e 0x50e5138601077a 0xd74132c0751941 0x1dac5e386491346)) (q (w 0x9fe24384b284f3 0x15c41cf884d0ca6 0x168413c80f9022a 0x33bc3888305146e) (w 0x174c30b85c714de 0x251c10c892503b6 0x2a9411088d7041e 0x3a8c1cf427995ba))) (q (q (w 0x2b1c07c8a0b146e 0x249413c85751a9e 0x57410789470432 0x83c4a381310722) (w 0x68c0a1825511fe 0x32320a1ca6d144e 0x50c5228a370002 0x2ac037414394da)) (q (w 0x1754501406f8122 0x2ae0a189d68123 0x188a0a1c4f90d81 0x38a0d1c6210b66) (w 0x83c0c940e3867a 0x33441f28bfa8327 0xf212ac2010652 0x240a01eca3b00a6))))) (q (q (q (q (w 0x40114053806e 0x9e60008a2c8047 0x82142c4e50681 0x861748dff09ca) (w 0xa1e1ab80fd0de9 0xa967728b890dd9 0xae611f8b0f1e15 0x5b2163c2df0d81)) (q (w 0x3b41bc412d825a 0x1872168c00306ea 0xb4e4888e170d2a 0x1dec13e8c790909) (w 0x8fc1a180030fe6 0x2e9c6ec8ba484fb 0xbee62d815c85c7 0x4b217ec2371695))) (q (q (w 0x4b61028d2b0236 0x75a08fc11f02b9 0x1b92062c0c50846 0x5fc0628a0707d2) (w 0x4e467d40c58222 0x6400a87a68223 0xc4654682d0840b 0x812092c12502b9)) (q (w 0x2a3a18bc5cd0bba 0x1f844f9431f8706 0x5f2195c38302aa 0x6942b687790382) (w 0x1e7c023823d0472 0xc3e687d1026a 0x9846e988410b3e 0xd0c09c8a8d06ee)))) (q (q (q (w 0x3a144fa40478706 0x77419541358206 0x1c6430d804682fb 0x11e1c1834313ea) (w 0x5720d2c4690a25 0x3046f741c187e2 0x24bc1b082b70f96 0x74c24640c1884e)) (q (w 0x390c66c8cb483a7 0x1954641433184d6 0xd2e00089968683 0x26944cb874b1411) (w 0x85419e85da86ab 0xdbe6688c8a86bb 0xece038810502ad 0x256a1dac749134d))) (q (q (w 0x188431183bd8bea 0x26941a583b4878f 0x1d841de8620876b 0xd544cc85630442) (w 0x37ba1dec3b51346 0xf1c2a5895b0f6a 0x4c40b043e78f96 0x35344c6897507e3)) (q (w 0xd2c4d387110182 0x23942d483bd1186 0xed44d183e7043e 0x26944ca83551332) (w 0x268c10f83e68183 0xef61aa8999076a 0x5721e3c55d078d 0x137c16d83e79812)))))))) (q (q (q (q (q (q (w 0x10c421a86f704d2 0x194c2048a79086e 0x157420c8d9d0d96 0x3b3a1f9c5a103b6) (w 0x6e407c839f1a9e 0x256c56285f11bde 0x269c388899707e6 0xd8410c890b0696)) (q (w 0x26341de88e5078e 0x26641da89a30182 0x109c4a78d4d06aa 0x1c6441440c1934a) (w 0xd860bc878e86ab 0x3063a680c1131d 0x2694060834b134d 0xd2e1d3815c8183))) (q (q (w 0x572126c24d02b9 0xd940ae436786ce 0xe9e1f1815c86cb 0x5721dac3ef02b9) (w 0xdac0ae436986d2 0x4a61a6812886d7 0x572090c12102b9 0x49c0ae4115822a)) (q (w 0xe961d2815c824f 0x5721d4c3a902b9 0xd34203425184a2 0x94e129815c877b) (w 0x9621d6c34d0759 0xd3412e4259869a 0xf1e55b815c84bb 0x5721f1c3e902b9)))) (q (q (q (w 0x2e4c0ae43e99816 0xfce5d2815c87df 0x27e21fbc34d1861 0x229c0ae43f9869a) (w 0x101e552815c87ff 0x572205cbd102b9 0x2f540ae441599aa 0x46e08d815c8833)) (q (w 0x572211c63702b9 0xd8c0ae442f9b5e 0x10c6503815c86c7 0x1aea234cdfd02b9) (w 0x11ac0ae4471869a 0x1216669815c88d7 0x572244c63902b9 0x12fc0ae44a98c7a))) (q (q (w 0x134e324815c897f 0x572272c69102b9 0xd3425b44f197ce 0x13de69b815c896f) (w 0x57227cc80902b9 0x2bd40ae450f99e6 0x95e12b815c8a7f 0x15522a8cbc902b9)) (q (w 0xd344a84555869a 0xd361a6882a8ad3 0x572257c4af02b9 0x372c0ae4037806e) (w 0x14e029815c8af3 0x57201ec03d02b9 0x10c0ae424b8496 0xb8e171815c8087))))) (q (q (q (q (w 0x572096c12d02b9 0x318c0ae40c5818a 0x161601c8a3882bb 0x1dac19383e501ad) (w 0x1dc4b940d7867a 0x173c2ef8204864f 0x1bec27686428b2f 0x30b453845c98d5e)) (q (w 0x175c396891c8baf 0x177649685748bb7 0x104c3f3877712fd 0xf7c081804513e6) (w 0xc6403a82ae8bfb 0x134c3e38b3d134a 0x195442385fd10ce 0x29744ec8a3908b2))) (q (q (w 0x16ec11088d90aee 0x15146ac83050c42 0x249c4a485dd0a02 0x1a6c2ed848b165e) (w 0x29b47278a530e2e 0x24043b58a651426 0xabe5e381b90bae 0x10c2182c5450f5d)) (q (w 0x95a1f1c3e3176a 0x143c25984bd00aa 0x2c44093857684af 0x2a1c26644318a1e) (w 0x13a62cd84e889a7 0x3bc2217c21f085d 0x29c22a2c5f10b96 0x175e00085cb8ea6)))) (q (q (q (w 0x13dc2edc3391c09 0x27b221dc6210876 0x80c14940ab8156 0xdcc3858c648bbb) (w 0x227c44a87f31646 0xb1616289ea86e7 0xdda0d5c21b0355 0x31da2fec343070a)) (q (w 0x46a302c5d10b8e 0x99c1b9411b843a 0x10247018c5086e7 0xdce44a83731646) (w 0xab446c8c5718fd 0x18be19484408c57 0xfae33e83eb0979 0x124a319cc1b17c5))) (q (q (w 0xd0c6d18969004e 0xbb41778586804f 0x126c3a342ef870a 0x2a141428dfe8927) (w 0x189432b87130c5a 0x169c2ae8a2c850b 0x12fa2c3c8f3120a 0x4645e344bf841e)) (q (w 0x18e600080388c6f 0x292231ec0011471 0x19261ea88af0baa 0x2472325c001098d) (w 0xd544ec464f884e 0x33fc523469186fa 0x1a563a58ce88d27 0x17446308c6b0409)))))) (q (q (q (q (q (w 0x2246a784670776 0x1a663c28765109a 0x1a6401c80011261 0x291c18b8c868d3b) (w 0x1a7451c864b14da 0xc5e31b8d4f0d32 0x12f4259808908ad 0x1e143b28b108c97)) (q (w 0x99c09f877c8d33 0x1a444ec87df0686 0xdf40b381d31292 0xf7c51c8a5d01f2) (w 0xd520b3c92714e2 0xd0c133813f045e 0xf7c4a489d91872 0x106c5f441d3924e))) (q (q (w 0x3e44d2816703a6 0x29c451c8a5d148e 0x59c0028be882cf 0x17402f8a4714e2) (w 0x12e42d985b50b9a 0xfa434c8089002a 0x353c2778bc70c6e 0x19f432585470aba)) (q (w 0x1af423387650f0a 0x1d344f24167862e 0x14659849f03a7 0x17342ae848f0c52) (w 0x192c2a384ef002a 0x353c35e87650f0a 0xc5c33e84b900be 0x160b384670112)))) (q (q (q (w 0x6d4328837313b5 0x3043a5859914be 0x3a3c23a87150072 0x1f7c54685fc845f) (w 0x24fc1338e4d027e 0x1d344f281d1139a 0x127c51f891b07be 0x141178a2d1332)) (q (w 0x16d42e6805d00b2 0x22400a84b90b66 0x3e431b848f0c52 0x15746a784ef178e) (w 0x1e1433e864b0a8e 0x59c18b86bd0eca 0x11c2002c46707d2 0x135425c85e3013a))) (q (q (w 0x13bc2ae800508ae 0x1e1418b867d0c96 0x1d941f486371a9e 0x2502002c4670d7a) (w 0x32ca02cc5e30d5a 0xe74085405d8926 0x23d41ef81ed0b42 0x28b4524891b11a2)) (q (w 0x276202ec23700ba 0x7c438c83df0a32 0x291c4938a390b36 0x8dc02e890114e2) (w 0x145698b430dce 0x15842ae80630cfa 0xbc04f84671bca 0x16cc2e68bc701f2))))) (w 0x15742b0854700b2 0x119c25c84b309de 0x2ec67d000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,67),(2,15369576601),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,3969973671392906908725544295314732710537494537),(17,16980123769),(19,59490174111854413818046196602341072937),(21,130868728892618215167950853),(22,515044718533180521813973803150),(25,887310292266197125),(27,138548733771828),(28,991318),(29,68009198625294443101831325),(30,9298028309041088766004),(32,123709957972169),(33,1135013220244750388),(34,287228385538451353318900047892),(35,562197647966791730944219014152751562432537),(36,7261830578286269596025549368918039),(37,20106926453279003404306732623341977617),(38,28412155085388391460806675),(39,128450951049373550557331463),(40,711652309847171095),(41,138546787024920),(43,1013431975909269657),(44,4888635187877549298316761127026844),(46,596756318093092442988474318901),(48,76169705891845308068208665),(52,693273021577830168732083888135),(55,36557847126317503377209228138770473093),(57,215421213909605466986906886161),(62,32704913009175648984887211630271354934821810012176),(63,178283314408939000453610389508),(64,5645361291824506896504),(72,15100780691),(76,299612623073582792313586130969),(85,131948912115776),(88,1013431975908999325),(89,62568257574689527112614030),(90,105565935476894),(94,126036604642849102045700197),(96,1376296),(97,56830784621824533255351301282092998687),(98,549694344842077496786124152884),(100,1134975279509610535),(101,3800421132487614603289),(102,131402243891334),(107,477898356035339983554323030153),(108,4503172830366779974592985813885070),(109,7637744768020833730696),(110,61964864567030738534408327),(113,72846082603469412171366536),(114,72845455346594921403482248),(116,1033125767164584837124),(117,3984960646211910934569),(118,262463237633895815541051154436),(119,7646725943237937982810621129187353),(120,1335320),(121,139101174472756),(123,695758875921746175213257023510),(128,15906603213),(132,123158724812887),(134,138554371768461),(136,86865109786647),(138,10000425012),(139,7416419867934277705863),(141,8301863579623105798196),(143,10268876852),(144,86321663090740),(146,10537312308),(147,10000310324),(148,5756068780064155664437),(150,72542338294853338922098740),(151,15620214017937585642841472216059789332),(154,2535519094830290084594336280002568),(155,103366958029716727928135687),(157,129660504112334830194294803),(161,1135037413527888044),(162,245448970716099484315695084093870213472595122262843410),(163,71951726661730808367842515239909629993),(165,68009198625294442967613599),(173,17281748995341499459411999600389832712),(174,14765236276),(175,15099961385),(176,20106926453279003404306732073586180113),(178,69288544868722721246115820953237954577),(190,20770972434753861260879126160298131476),(192,31133566345106709893292054),(193,7449862207),(194,871539107576435633693263134737),(195,1008916275814670423),(196,693263348105098293408602136584),(199,107603142224867123278454820),(200,83571205922840),(201,1013430876397641887),(202,123709018079389),(204,17282053251296826103403107055718154262),(209,123709756670112),(210,1044945623596449925),(211,1135012671562997812),(213,8892199927326797078580),(214,540414923435370218672915406966763999666194),(218,1134999473396588649),(220,123708817088660),(221,589389831148933593887071727187271079895062),(224,106115556941876),(227,2109625641027444592700574591664153),(233,1008911878036856928),(236,130306893521044),(240,108203030288100962368938063),(245,1013431976647467161),(250,84628386433217748785111057),(251,299612622593791787319033012246),(258,131956026753228),(275,93700532098185601403371542),(276,1085491220154163345),(277,1085491220153835665),(278,123709823770784),(280,1085495067438293168),(284,421967749017621098016838501415330152333316),(291,1032474637598514405937420337157),(292,10773132750418941878276),(293,1013422629590343732),(294,95119098552372),(296,92919806599220),(297,125905424130100),(298,596753596976872535763031662740),(299,594281345004065825439253545012),(300,774711505958502453),(301,1026915284316102788),(302,1026915284114505781),(305,487301963811353665401371977905545115148292),(306,20106926453279002777049880122806681617),(308,299612924825390811113144623135),(311,1135026966690889852),(312,14647106643980540108804),(314,11678310534),(316,16980377696),(317,1459210814321369092),(318,71946615464798615456273562756710735901),(319,8560226112736668975239),(322,484613268227680699450930671332025167978502),(323,3434472668208656014158568672651578567322443782),(324,2454443940286366640565195148410902),(325,132505044263071),(329,8892344075503711551645),(338,544750442702763470776028938353),(339,8376890210369236453171560085528607),(343,8855450575807863488632),(344,59485224696296771090072243376925253698),(345,6653432566578965880628686281580614),(346,886468435123296014099766763527),(347,123709756276895),(348,1032508487521463617753536962601),(349,102266259734690),(352,7646725943237937982812270396629017),(353,8376892688969730191000593328693289),(354,107598678058756990325628973),(355,1135037413527748797),(356,20106926453283537429672242175283748889),(357,13208337187768711503919),(358,36573806464465124410597401),(359,8892402627796626940069),(360,6287809439160762819127105703559172),(361,68010268635538704740909084),(368,1022565072027804383796517068822),(369,7121271963854503551028),(370,272377942209133271887645114409),(371,886396201694690895436865437737),(372,36573991003988746660413476),(375,36574101688949639504896047),(376,900799098364567561),(377,108505150873358752861700110),(378,153824911597242194917143757599635736240136),(380,15089733919008555704326),(381,84672462872628),(382,93093376058321316486766645),(384,8892375593003582464162),(385,123709018071197),(386,1080987620258488521),(392,8376897628336884872793672586018820),(397,8376895164849698054275101964558358),(399,217896187293811511616619069460),(402,1026926276277772352),(403,693273021061321341265084882961),(405,2535519096039289704697708442468372),(408,18777455066105985320142322010513727513),(416,13134644792563942072388),(419,93997782959210404992327709),(421,106115288473652),(422,702645114753835061),(423,132506252337312),(425,11363464596172608667668),(426,93091900066591641499508756),(429,1085491218744598681),(430,72845455400660107969831048),(431,99135717629532080812924953),(432,1022575346974888866813080494109),(433,103366442385460),(434,103366442254388),(435,101166076821556),(436,103365100077108),(437,846777896022474804),(438,8376892688969619483514553105850423),(439,72844901921772855062945949),(440,8376907544552654404374835960995895),(441,933473888841552015773007274025),(451,1044949476249731207),(457,93091014645392451370721300),(460,299612925157436703089996537878),(463,2454458795566247625189201516109844),(466,106115288604724),(467,106115557187636),(468,101716168220724),(470,105565532782645),(471,123709823869082),(473,693273021061321341264816422917),(474,106115557072948),(475,2353026940205645760928668862226473),(476,2454429081983027260147209089753119),(477,125909182669001),(478,9298010295745312423989),(479,130870721258093759498174490),(482,222108194734179),(483,14765203508),(485,131954818097257),(486,130856984993982),(491,299612924825237672231394549782),(493,56830784621824533255351299632825557014),(497,4462560964904438174258791158259764),(498,869298643609600157),(499,846777896021688341),(500,13154590772),(501,72846230222462399590498437),(502,812120101569158100485778120709),(503,76169411045734636842025012),(504,20106926453279003404306745268128391185),(505,58337681387905269925814324),(507,1135011021691519029),(508,931007076333876228937145131061),(509,120960977199261),(510,12617996333166656430099),(511,905324691446718516),(512,1842008532686258180),(513,68623504908040331697814292930874253321),(514,1135012122142826652),(515,13489971252),(517,8892199939422029086772),(518,2072739),(522,9335137974922920607796),(523,869299742987010207),(524,101166076862516),(525,7121271962204766388360),(528,93091900341310668878880793),(529,900821091886456884),(530,900803496478711895),(532,108202661339699891323461673),(534,124826018373041568799252505),(535,8301940162807540523060),(536,107761133092916),(537,869295893689606294),(541,2687561060864875426203736482876651545591578676),(543,7121168344774290382871),(549,80273342496835),(551,693273021577830163234324422664),(552,732894659248524227467590967313),(553,30226798351064124178899015),(554,887298196832829572),(555,896305396087570564),(557,623994626140779625236309573831),(558,255046176163273525740431646761),(559,123708548292753),(560,1459221259950268420),(562,1139538264443166921),(564,101166009712692),(565,1044961021121306676),(567,812125239024240087946303447065),(569,1026932878649892996),(571,299616552193145467007030992916),(572,812120101642945080629511397444),(575,108202919607636518232317959),(577,257522661258232974810745610247),(578,106115489800244),(580,127558717841460),(581,123709957873821),(582,13826056326),(584,1013430326641557663),(586,46527543944344748528967622551826276372),(587,1135017065582633065),(589,106115691282553),(593,20106926453280817346578104861594148886),(596,8301904116968493359156),(597,886468435123296014099766976591),(598,7646723464637776317909459039232031),(599,123709756219444),(603,41875550220003123045443992933459337269),(607,72846082535910471099473972),(608,70124818809619494066225312),(609,14027448510),(610,15053020595190753755202),(611,1135030266232430748),(612,923326993851793540),(613,20106926453279002777049878473539223569),(614,812122821726039217393512292420),(615,932334193106534532),(616,125909182554260),(617,849261022904600625640486019140),(618,986377388634980484),(619,67963718123630520544414784668303507460),(620,123709890871459),(623,20106926453279002777112930517992546324),(625,623994626362050479928582209708),(626,92919672545332),(628,465552803077886753028389880931784568594457),(629,126941195970631135958433804),(632,103366442295348),(635,8412544052311901634612),(636,72846340790319256964464692),(637,83571004350517),(638,103366625961301252495368217),(642,1393949038524403711302006833300558317315342344),(643,13208337187768711651407),(645,105561236906009),(647,13154541620),(648,126941269766614630185615374),(649,1044945627622998150),(650,13208413748962578186278),(657,14647043593583743614985),(665,126035128835749417312296977),(668,36573843357952170841579545),(671,103366442246196),(673,2271892347914856037619194541916176),(674,1085491219952541841),(679,693273020434064476669653205009),(680,1085495068914458676),(682,584376917663376681140430897205),(692,986396080735313973),(695,123708212748441),(700,68912350773723970624888857),(706,86),(707,8892271979421128925270),(715,131956228079773),(726,68009198652320438912565405),(727,279808000370424893023302664236),(728,126035018123768025208995866),(731,125908846977172),(736,1085491220020060320),(740,8892375604549393973412),(741,138546518958145),(747,65977207939137),(748,1013432526537203832),(749,8892393616748611903657),(750,8892344075503711543453),(761,93391585744695292663595016),(766,11437526291494960676886),(767,14698143901),(769,84628054252200188107210757),(770,1013431426019229760),(773,15101173956),(774,93091014604860055328366597),(776,72845344589573134576918664),(781,93091900048575593386975273),(787,13208413752811003355174),(789,477897147109520365625875038224),(791,8892199942722308997295),(792,1085473625686139025),(793,828750302970847365),(796,2072697),(798,2072696),(802,17281444722055918590855415388765945873),(803,1013430877135839385),(804,9298154361448183603253),(807,16913399873),(808,113643491678315167663718441),(816,123709756547225),(820,1044941228771451043),(821,1573027),(822,125351909728297),(835,9297807599672186118169),(836,128108407095337),(837,1085491220019667089),(838,7084207323526202368121),(840,93094113968649647132418068),(841,131956428742776),(842,131956428742777),(843,7261914758208941001894139792007236),(847,869298643609600052),(849,109962102513769),(852,13429734148748914294828),(858,123708817088672),(862,15369576611),(863,9298240004618901356740),(864,1135037413527748780),(868,1648379043718479918),(871,106113812078644),(872,11437526295343385714710),(873,131957436039342),(875,103370167839746747055783958),(881,11437260579116945711126),(885,72846599116807078686458016),(886,80273342496881),(890,3434472668208656014158568672651578567322386438),(903,262470492037476336092465086468),(911,1085491218744877213),(916,1022566885453503851782761398294),(917,930991361441941879978006487064),(921,13872496536165005320245),(929,12618126937555850543126),(941,8322482263),(943,131954281218135),(944,1085491220019945617),(945,1751936540138848260),(948,1787965337157812228),(950,129659876868988179732037639),(952,3514711),(957,3547445),(959,11437373172956122243091),(960,1751958533056086060),(961,1008926177124515936),(964,3547409),(965,1769972931565568044),(968,14462535618802949144606),(973,3514649),(974,3547417),(976,3416349),(978,3547421),(980,3514655),(981,3547423),(984,1008928926910234782),(985,16980336836),(987,869283249305419806),(988,93695551301644764466978838),(989,3350823),(991,12618036865012607426579),(992,13872496536163998670873),(993,3481897),(994,693273020434019437374643249160),(995,3547433),(996,126035017979635242799349786),(997,132506252320928),(998,1783483730447679532),(1000,1819512527466643500),(1001,1842030525603495980),(1002,14942340130748496445506),(1003,122407650373614628820762655),(1004,130567973429475023482552332),(1005,93091900048575592447320089),(1009,1318510146938183532983522861252628),(1012,108202919607636519910301769),(1017,3547447),(1018,124826092304153396034289690),(1019,15385134060406556999730),(1021,123709756571796),(1023,255046175536016669390665916438),(1029,3547457),(1030,14698127508),(1032,11437373174605322559519),(1033,3252549),(1034,113945538413550667857018916),(1035,13208364209366677250121),(1041,3481929),(1042,3514697),(1046,14610298737421724516418),(1048,13872496534515737878569),(1049,80273342496875),(1051,1026900988382969956),(1052,900800198816596040),(1055,864771401797632064),(1056,3383639),(1061,1134987379439861884),(1062,131951194325124),(1063,80273342496854),(1065,125731864331660682236395552),(1066,58337681351883070110957725),(1067,3514721),(1068,80273342496822),(1070,80273342496870),(1072,3416421),(1073,3449189),(1074,3481957),(1078,3449191),(1079,3481959),(1083,684627416702812184),(1085,1085495067505451184),(1086,1008886589873487968),(1090,7121271971551219261593),(1092,657604719426961424),(1093,515043811359123902082040602744),(1094,15237560107816880586802),(1095,732894659248524227467725185041),(1096,8892199939422029078685),(1101,26296534901074886576562205),(1105,257522055762161382530610438152),(1106,8892199942722308776081),(1108,1032473428561865710277509947433),(1110,3416445),(1111,1134992872366907445),(1113,1031445274437066899),(1114,8892402629996791210129),(1116,10268778629),(1120,1085493419378811016),(1124,20106926453281723081572508563436462105),(1136,1135039057694236696),(1143,119860593524856),(1155,13422501913),(1156,16107700344),(1158,1013431975908974737),(1161,7424248316578778289887558092046406),(1162,93694961046367352297766943),(1166,16913400000),(1168,1135030259520774240),(1173,1135039062526074976),(1174,123709890871416),(1179,16980385988),(1180,711649014467035166),(1186,2109588495873798739760253547741201),(1190,9298244508218461790415),(1194,13208364209366676987945),(1196,125352446599209),(1200,1085495067304075400),(1201,123710025072775),(1202,7416248718502241697832),(1206,14942159953224739758086),(1208,981897982156251301),(1212,299612924825269208975067521044),(1215,386578382959305066761281567924922548912145),(1216,1135032458745421929),(1217,84629271876933285769805832),(1219,109959283810358),(1224,1135039055815188585),(1225,67102393602643073474748558),(1229,8892344073854175944857),(1230,8302034752697057943709),(1232,8892375602350102462660),(1238,76171219038349435975893189),(1239,1212485),(1240,72846562295392469364818062),(1250,138551350984817),(1258,900805695502098460),(1273,93091900066591091609247764),(1274,93091900048575593386844185),(1275,103366958002694580072947734),(1278,8302016732800453058632),(1282,85770229178396),(1285,138553766912117),(1286,132506252443855),(1287,123709957972128),(1295,123708548292741),(1298,933438225492831269580582469654),(1306,869278299288141848),(1313,89464347826474012186419205),(1319,8892344074403931463833),(1329,114852565071885135562367005),(1340,106115691282594),(1341,1906764406486890619787100750528520),(1342,29319661174406345270697992),(1344,12618009843414641926169),(1350,3383607),(1352,139104328909025),(1360,93694961032856553415680031),(1361,1076487868250661060),(1367,833250051756654632),(1368,9297884160865784561694),(1369,833250047998459944),(1372,725145517147291678),(1377,869283245211238424),(1378,1085491220154384585),(1383,2548021),(1390,15101173961),(1392,1026943868463816800),(1395,14764515349),(1397,1085491220020011168),(1400,262470492037476332793191841836),(1403,812120101089506725772176728081),(1407,869295894964723865),(1408,1022563257273840241868556894227),(1409,1013416029701980302),(1410,389300641935232441916208542080267184160785),(1411,2352974934330993490893130210467860),(1413,93694961032856553415557151),(1414,12617996333166656675859),(1415,3416373),(1416,80273342496888),(1421,725165861937872960),(1423,2089338279360887753966861708214294),(1425,3383655),(1430,123709018071193),(1431,1080987618580357240),(1434,13208332683068834390054),(1437,112713432014996),(1438,15100870713),(1441,127558718398628),(1445,93091568025198314727579684),(1447,11437260579666835972134),(1449,869291495843684413),(1452,232759326963731764562383650841),(1453,7121271971551219277981),(1454,76171219038349435975631020),(1460,17281748935912820717348933904443293704),(1462,1679508),(1463,12617982822367774367769),(1465,84630304899105563357683734),(1467,86867257270295),(1472,812155162151920871509034844168),(1477,62870636653085369849487502),(1479,287228385649131817761157406740),(1480,7416419872882147139732),(1483,14765162565),(1487,1085498367650930864),(1488,8892402626148500578480),(1489,1022571721747150195846537592854),(1491,7121289990347775279249),(1492,812122821762932697843678453768),(1493,84630304899092368748363784),(1494,62870636662092569238446216),(1496,8301940165559205372040),(1497,2150128559605231334346751075393563),(1500,15101288596),(1502,68009198643308840133836824),(1505,17281748995341499459303909360840900616),(1507,15369576596),(1509,828754151395762311),(1511,1080950779504418839),(1513,940872213290279999756806357052),(1517,72844901921771755551326367),(1518,1085491220154278048),(1520,389300641935207681905832873525591345864708),(1524,105561505857633),(1528,855787295844065437),(1532,981897982155882520),(1534,109959283810345),(1538,1080973869248733255),(1539,93089354384378223936118804),(1544,105561505857649),(1545,812122821762932697843544236040),(1547,130856984756383),(1548,12885368873),(1550,13208364209916567396390),(1551,66497856797758229383905413),(1555,9298239956233342033961),(1556,109957136179225),(1557,83570937241641),(1558,16980385940),(1561,65976536735815),(1562,673463562728653939856134774792),(1565,83566709350441),(1569,1134993975838171159),(1573,869296994543485073),(1576,108202919607636518030991401),(1578,8301904129062719357064),(1582,106115690315806),(1586,108202698242201285109932073),(1587,108202698242202934377373737),(1589,7674777890300112208007),(1590,693273021577870709375000322056),(1595,981897982156210240),(1598,869298093987987615),(1600,1026940575633965204),(1603,138546519089249),(1605,869298093987979421),(1606,138554572218465),(1609,108312969494662),(1613,28317776302989068642133190450579977017154502541316),(1614,108202698242201286787850313),(1616,2454458795566284518677898422566920),(1617,881451091183166767883663024196),(1620,732891939054749633958316810245),(1622,84930876002923001273434120),(1624,13872496536165005303833),(1625,138551350992993),(1626,93693817303195486355972121),(1628,3088743),(1632,252559716987521837668862312452),(1636,13208332683068297371689),(1638,125357748551812),(1640,1085473625552068770),(1644,2941239),(1645,17281282455350844531259953460212400136),(1651,119860593524790),(1660,53198639737299335484866695),(1662,107599010100150317097787465),(1663,131949784924257),(1669,16108085391),(1672,93695551328666361425813529),(1674,1013423729102028959),(1675,828750302635278483),(1676,14966907014),(1680,703177750449056501326776868884),(1682,9298059812248247607377),(1686,12027736547755672788998),(1688,262470492037476332790507159556),(1690,828750302635262087),(1696,103366958029716727928528918),(1698,16980123805),(1701,1802309),(1702,11274756136),(1703,15369732297),(1705,124523196739434889154707464),(1706,8892393620598513279152),(1707,107598678099293235598630948),(1709,1085491220154228896),(1710,13872496527367905648681),(1711,103366404595866019574505497),(1713,2454458795566284518677898422566932),(1716,1013431976714576025),(1719,255044967753976253774043537433),(1721,132506050871471),(1722,8377402722381794246931837765337110),(1724,15200662116070236815416),(1730,8892344075504718184593),(1734,119860593524838),(1736,8301904132363334844569),(1737,1026904286045216792),(1740,767581162075073007428059963416),(1742,132506252337342),(1748,693273021061361875310730199057),(1749,1013430876397641881),(1755,138551350993009),(1758,93091900089111838659616788),(1761,762606125446892033885715275796),(1769,11437373172956055117849),(1770,124825391300854247923982358),(1771,262474421489161483201370275844),(1784,132506050748575),(1787,107598678076772488547999780),(1795,596755109204251885999418310672),(1803,1013398437112578076),(1805,13826056359),(1809,126035128804232467466305562),(1810,8892402623947866505385),(1818,716156463525953656),(1819,8892393607403165581487),(1821,122609238007928),(1822,648584323548848153),(1823,752181411314696312),(1824,13356089511),(1825,108203030288100962167349295),(1827,15975407323077493055510),(1830,11363739317949035880468),(1831,123710025072760),(1834,76171219011325635698483372),(1835,596757225045675537248810188957),(1837,8892344073304957091960),(1839,693273021577870709375000322068),(1843,62871780364728738858016904),(1844,1139498674708807752),(1851,86869472370711),(1856,99136086568917154631327761),(1861,1080989262948409417),(1868,711634717660880919),(1871,981897982156275784),(1875,72845455265533977341075592),(1896,1008898683628757088),(1901,109959283810405),(1902,125357748330601),(1909,1026935627428962436),(1910,8560302670631463428232),(1912,8892344075504718160017),(1913,125908712800453),(1918,123160269267102),(1924,14765555733),(1926,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742546 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4044c4c70919 0x42e01c860100ba 0x1720b3c5d304f1 0x22608581670112) (w 0x64146851d0df1 0xc416d812904b2 0x119c31f863b178e 0xeec2ae867d000a)) (q (w 0x17404488c10ba2 0x42e0178bc68113 0xb3c12c828d1c49 0x129c08584c70a3a) (w 0x19f42338513091a 0x22451c800100ba 0x17633e84670c7e 0x1402e834d178d))) (q (q (w 0x9fa02ec4670ae6 0x2c42044c0150a8e 0x27c14884491966 0x2d0c31d85610dde) (w 0x115c43e84b90966 0x2f1c08981b1035e 0x17842ea80050d7a 0x353c2ef85cf0112)) (q (w 0x59e233867d00ba 0x173c0b3810b07d5 0x176233805d1a9e 0x42e02e8125178d) (w 0x12cc2b9855d00b1 0x1af422b84c9099e 0x119c02e850f0cfa 0x154c1c340598216)))) (q (q (q (w 0x119c02c80898112 0x16633e805d08d6 0x240a0b3c3a31a99 0x161a0d7c8f50e96) (w 0x4444e541b18b42 0x74c524411196ee 0x8be53c874683a3 0x29c4523875313de)) (q (w 0x269c0b3894484ff 0x14c4f888db036a 0x8dc2cc874b0086 0x3b4438884ca8087) (w 0x292448d88d11332 0x10c01c416782ce 0x9fc0d781b102ce 0x18ec2a882530dce))) (q (q (w 0x16cc1c385611686 0x13545e3857301f2 0x11ac02c83bb0f66 0x1af402e850f0216) (w 0x10e33e800508ce 0xcaa02cc6871205 0xf7c081805d8272 0x117c46c410b83e2)) (q (w 0x7bc0fc8a47124e 0x1448089ef03fa 0xc140ed819482cf 0x6560218a470776) (w 0x59c5238043165d 0x65449381dd1292 0x8120cac0051202 0x76c02180dd07f6))))) (q (q (q (q (w 0x7a44a481fb11b2 0x24040ca81f1124e 0x1bc15241af800a 0x38ec06c406f909a) (w 0x6bc2a480d99116 0x1af403780bf01ba 0x59c0ed804314da 0x7a44a481fb11b2)) (q (w 0x24040ca81f1124e 0x31c06c406f800a 0x1bc2cb85df0a92 0x59c0ed80430d7a) (w 0x7a44a481fb11b2 0x24040ca81f1124e 0x18ac059406f800a 0x5fc0b381db0d7a))) (q (q (w 0x1bc4598597018e 0x236402181f1124e 0x6540f4894903f6 0x1112059c0051202) (w 0x3845c581b3082e 0x152406380b301ae 0x1bc08988b30b2e 0x7c446c8949124e)) (q (w 0x59c0ca81fb03d2 0x240402186bd03b6 0x1784643406f800a 0x1754523804314da) (w 0x2fe3a7875a8167 0x29b405f822d148d 0x2ce0598a390086 0x16da063c0bf1471)))) (q (q (q (w 0x35e02180b30b2e 0x119c23284b71685 0x188c52340d98086 0x155435c8a710e9e) (w 0x15423380d90962 0x48c5368b110116 0x10c05985971166 0x81202ac0d7024a)) (q (w 0x1423380550ad2 0x35c0918b11024a 0x10c05985971166 0x2ce05f8a4680ab) (w 0x29b206bc0431211 0x37602180d9818e 0x35c02a8219148e 0x99c656815080ab))) (q (q (w 0x236418c89d90272 0x95c0428a5d0ca6 0xbc0948965109a 0x29b423386bd01f2) (w 0x18c03780051202 0x10c1dd830500aa 0xabc06e8a471472 0x3745238043000a)) (q (w 0x27c34086be805f 0x440058043019e 0xbc49b800515ba 0x2e06e8a4708ce) (w 0x884017ce4f0c41 0x2c46c875113de 0x10c1dd830514da 0x119c49b8a7115ba)))))) (q (q (q (q (q (w 0x2762005c0dd148e 0x30ac4d240558706 0x1be00580050d02 0x2c0028c2b12c9) (w 0x21402a850e810b 0x119c0378b430062 0x2e00580051202 0x12d449684870861)) (q (w 0x119c02183bb060a 0x3745238d4f0016 0x102402289d88063 0x40c38c83df0e8e) (w 0x249c538851b0a3a 0x353c2ea85d3125a 0xeec18284b51472 0x24040218467148e))) (q (q (w 0x2e018800b000a 0x1562cd8b6f09d1 0x29c4005804319fd 0x29b4063800a80df) (w 0x1c546e1400b8086 0x1a7c375861e810b 0x28a46a08a38813f 0x3761d580c081af)) (q (w 0x386031807902e2 0x1612089c0230c79 0x11ec62841238002 0x6562088aa082cf) (w 0x30404780831621 0x150c40982b2835f 0x10c47841b1905a 0x3020d9cd930cc6)))) (q (q (q (w 0x7041b541b58546 0x94e12980c084af 0xda13fc3290891 0xffc0a642918d2a) (w 0x1b3c25f42a38696 0x2132151c34b0546 0x10bc0b682a307fe 0xd2c10f8b911a6a)) (q (w 0x3bcc2a6802c8547 0x106412d857716da 0xfcc17f811b095e 0x53400b869f1896) (w 0x12141d383b50382 0x87c1a5816d1a6a 0xcf40e78446805b 0x5b4016812d0452))) (q (q (w 0x28a016c21f0696 0xd2c62a88b91a6a 0xb6151802d043e 0x52c08dc4230299) (w 0x4b61da8233051a 0x52e33484c10d3d 0x105a08dc34b0235 0xa54223811b09ca)) (q (w 0x5cc0b6812d0296 0x87c1da834b1a6a 0xb624282a3005a 0x1be426180430ac9) (w 0x6ac3668b5d173e 0x3cc1da869f14f2 0x3c4668802d090a 0x46e24283a7029e))))) (q (q (q (q (w 0x4b626187b1078d 0x1bdc360863506cd 0x1b346b98efd025a 0x3cc1da869f14f2) (w 0x2bfc08d802d090a 0x12141d38cd10696 0x99c144411b8d9e 0x46c0798290825b)) (q (w 0xdc349802d090a 0x121408d802d01e6 0x46e0218a1c805b 0x45a0a5c00b14a5) (w 0x21c0604117840e 0xb608f802c810f 0x1bda019c03308e5 0xa7c060414d8d62))) (q (q (w 0x73e23d8a3e8357 0x16342f28373147d 0x2254420867b039e 0x8ce1c2859d1aba) (w 0x1c240e78c65147d 0x357444a8b230466 0x1ca20e7c67b0b3a 0x29e42224233827e)) (q (w 0x9601280e8851b 0x3a632f867514b9 0xa4613c874d1491 0x240214ac55f13f9) (w 0x240214fc94903ce 0x25da0f7c92703de 0x115406088390196 0xa9628f84d88547)))) (q (q (q (w 0x10e421d8aeb0dee 0x3e427b83690762 0x2cf4650898303b6 0x16842ae8139029e) (w 0xa943b042b38d7a 0x69a114c8b50452 0x1d444482290762 0x227c3ce81bb0566)) (q (w 0x20dc36086711062 0x1c442d086bd08c6 0x3042258833109a 0x53c22a82ab1926) (w 0x213c15181390e5a 0x11520d3c455130a 0xe446bc41bb8cd6 0x11ec3618b111746))) (q (q (w 0xce442e86f70cb2 0x1c5c2cf81a70272 0x21dc4ab884f109a 0x442581bb1b56) (w 0x13d42368839106e 0x1154279846309da 0x151400d4229909e 0x18c0508ef3026a)) (q (w 0xa741be83430d96 0x19fc33484f90df2 0x324c247859f08e6 0x213c49c81330452) (w 0x64c42c81a70672 0x44c4258455046a 0xa8e4268dab10ee 0x259c02186c10bb5))))))) (q (q (q (q (q (q (w 0x21dc42c81a70546 0x1154155884d1b56 0xa8e089884b0452 0x1b2c310843709c5) (w 0xa8c26c85f51b3a 0x213411484550556 0x19fc14e42a38226 0x53c0d380a10672)) (q (w 0x158c23980f110b2 0x8d464982a30aba 0x212c426822908aa 0x21f20d3c1bb0226) (w 0x2c440d381bb8e96 0x8a62068988834f 0x212a0d3c455034e 0x30211ac84f0002))) (q (q (w 0x157418242a38d06 0xaae0168a34854b 0x78205fc755017d 0x158c07141e18caa) (w 0xace1c08f0c81c7 0x18ba167c55b06b9 0x16a423742ff883a 0xb961c082e4860b)) (q (w 0xfe2042c3970109 0x169c1cc43178e2a 0xb0e33382c28653 0x3121a5c44d0e1d) (w 0xe040a340c5802e 0xd7632b8912828f 0x137a0b2c71702c9 0x16a41f843998722)))) (q (q (q (w 0x9e1c080268747 0x8e20ffc1ff07c5 0x16a40b04239847a 0xcb619680c082c3) (w 0x302197c32f0181 0xc84060424d849a 0xcde19b80c08643 0x30219cc3390181)) (q (w 0xe9406043a78cfe 0xcee19d80c0874b 0x302191c3230181 0x25c060428f851e) (w 0x26e04d80c0812f 0x30204ec09d0181 0x23c06040938126 0x20e04180c0811f))) (q (q (w 0x302045c08b0181 0xa5c060425184a2 0x9ce13980c0852f 0x302127c24f0181) (w 0xa6c06043a98752 0xa6614c80c08537 0x302150c2a10181 0x9dc12d40c1853a)) (q (w 0x96613b825884b7 0xec214ec277067d 0x9dc051433f84ee 0x9de13b83ac8147) (w 0x8d20a2c68f0289 0x1d2c11a43ab8e9a 0xec60218838875b 0x19421ddc2530c7d))))) (q (q (q (q (w 0xb434643e38b52 0x27415184b887d7 0xfce1d3863e87e3 0x2c421fcc14f01e1) (w 0x1dec5a543fb8e9a 0x37444243ff913e 0x108e1d6887c881b 0x112422383c10779)) (q (w 0xce40dd856f043e 0x93c3a6883f01ba 0x1cb40d3884d07e6 0xce434643c1846a) (w 0x21621f9c235109a 0x24e2217c40904d2 0x213c2ce842f083e 0x20fc06e821f088e))) (q (q (w 0xeb443e83f30756 0x115c1f888390cde 0x21341e0883707f2 0xec441b43ab834e) (w 0xec642686710cf6 0x98a1e0c68d0469 0xd4c1ab8c07047a 0x6c2bb83df01f2)) (q (w 0x2c8c1d6887d0ade 0x227c44a847b0ef6 0x20e42ce872310ba 0x2134419844b0086) (w 0xe6c11a8711034e 0x8f642783ab0762 0x1c8c44f827d10b1 0xe6c38888330b3a)))) (q (q (q (w 0x20dc42783ab0762 0x69c2b7801b047a 0x99c2fe4263846a 0x2cb449c885d027e) (w 0x20e44cd82a510b2 0xf04427884d04c6 0x8d40dd8a8d0756 0x6c1ef8b4a84c7)) (q (w 0x1d2c43e856f10b2 0x20dc11f82630fbe 0x69c1d5839b047a 0x8d41f582350e22) (w 0x98e1d383ba847b 0x15ca11ec23d1621 0x4ba13ec1a70baa 0x17e449c813303ba))) (q (q (w 0x40c2f2884f0b42 0x8d41ef823d10ee 0x9f400d8b11073a 0x2222097c23d10ee) (w 0x7b43318621052a 0xd0c02e897903b6 0x2c442d0885d10b2 0x15ec08183df0b8e)) (q (w 0x4bc24581290036 0x8f443b81a7046a 0xfec41f401b909e 0x2c4421182350036) (w 0x2c4432b885c8037 0x15ac64e82b08253 0x210409c8d5f0b26 0x4be3128b2308f6)))))) (q (q (q (q (q (w 0xd742b584d7110d 0x11ec59185a10562 0x141c13ec8410f7e 0xfb409784030942) (w 0x1bb4225847b19fa 0x2094591889710c2 0x225442e8625113a 0x21dc2d081290e46)) (q (w 0x213c11a8711047a 0x26840dd412f9622 0x20e415181a708ea 0x2c4411a812f109a) (w 0x4a4391885d01de 0x1c4411e88770b42 0x2164588884f046a 0x253424689a0825f))) (q (q (w 0xa560c183788377 0x26613389550132 0x2c8c44f87f310ba 0x16840948723112a) (w 0x4bc58882350e22 0x213c42c8139106e 0x262094c23d10ee 0xe4442c40998272)) (q (w 0x2c4411e88770252 0x2164065885c8253 0x4a402182631072 0x8f443b801b109e) (w 0x282a094c84d034e 0xf2097c7230046 0x32e431341a7874a 0x8d65058a550e46)))) (q (q (q (w 0xe741d0803d13e1 0x97c119403d86fa 0xce415180c113b6 0x98c04c89da84c7) (w 0x20646598021046e 0x7409b83fd0802 0x17ac6508d6300c6 0x29540998a1703d2)) (q (w 0x225c430889f0fe6 0x1c8c44a8b231082 0x282c4c085a1007a 0x9ba00eca2b0086) (w 0x1f2c0d186210a42 0x1d446d822101c6 0x9ba010c55d00c6 0x2ac468a84910f96))) (q (q (w 0x1e74010844f1296 0x29544948831113e 0x109c021871f0aba 0x1845248a710b42) (w 0x14c51d89db007a 0xd62010ca71034e 0x7e0828157003e 0x186197824f0181)) (q (w 0x36f2131c3a50881 0x240d2435387aa 0x27415184ba8013 0x241c23d84fc834b) (w 0x190a1abca291472 0x1bea1acc6af08da 0x2ea21d5c339074e 0xeb651488d905e2))))) (q (q (q (q (w 0x2e8c2f286c3045d 0x11ec4c2813309fa 0x1abc1d5422f9082 0x3a6453d43ab8aae) (w 0x24221d8c5e50bf2 0xd412c43bb884e 0xd632084ff05b2 0x272c4e88d411391)) (q (w 0x95e092825684b3 0xd62ab86af0069 0xf062e385d117f1 0xfae59d880d0f05) (w 0xfaa1f9c5a11459 0x3740b943eb8232 0x2743a689e51636 0xfe613c8a490232))) (q (q (w 0x1cd42fe8acf0565 0x27340758267027e 0x1d24522828b127e 0xfe43a689e5147e) (w 0x29245168005147a 0x74a1f5c3eb04f2 0x9e452483eb005a 0x28b21f9c3f311ea)) (q (w 0x31920c3c3f3030e 0x2a3459183770b06 0x61c52343f384ce 0x177c236857a830f) (w 0x123c0848a2c87f3 0xacc1f987de87f7 0xfce32d86250686 0x1451e839b139a)))) (q (q (q (w 0xfec50e8a3f145a 0x61c48d8a4907be 0x291a0c3ca4704f2 0xb44f282918522) (w 0x9e44954187830e 0x2d3a211ca4707f7 0x273460e838519b2 0x110437984090d86)) (q (w 0x97412f82d705b6 0x2b8400482a1036a 0x108c19c82a3147e 0x424002809d147a) (w 0x61c06e802d145a 0x61e14889e5148e 0x23d451685a1148d 0xcbc0da4187830e))) (q (q (w 0xe1401689e48523 0x9e40e8438b8716 0x10be3c5879083a3 0x28f400281cf1439) (w 0x1dec3e389cd004e 0x2c8c44b8861113e 0xb41cd8651112a 0x29243888a3f030e)) (q (w 0x2482013ca4704f2 0xdc20e7ca4704f2 0xe2c1ba84090dae 0x210444f87f30686) (w 0x61c5238733112a 0xdd651f847b005a 0x2914218c33915fd 0x14570443981ba)))))))) (q (q (q (q (q (q (q (w 0x8dc40a443b948e 0xe2c1a1873307be 0xa8c4e6891b036a 0x10ec21183eb0672) (w 0x1c440c38a1d013a 0xb452382791492 0xdd21c5c02701ba 0x10e449f89cd027e)) (q (w 0xe2c33180270daa 0x73c5228a47147e 0x291c13c8a4903a6 0x73e0418cf8804f) (w 0x18b20e9c7bf0a45 0xdd638c86a70486 0x22b431683510e71 0x1c2438286ff10c2))) (q (q (w 0x198c08d8a4486a3 0x46e51f8ae10cba 0xa8c1ee82fd0181 0x287407e80631936) (w 0x5841cc8ca10822 0x111446881db0f6e 0xce412f82eb114a 0x7dc2fe801f0812)) (q (w 0x1c4452089fb0dc6 0x27d448d879d0fe6 0x61c399889f0ef6 0xe620b0c343070a) (w 0x76c49f824d07ce 0x98c205841f0936 0x61c4b78339074a 0x1ca20fbc02d11ea)))) (q (q (q (w 0x99c09687f3052a 0x1c8c0fb889f112a 0x273409c839102c2 0x23d451f8711030e) (w 0x395434f4161804e 0x395c48d8421076a 0x28f404c83390546 0x2c8c23d8a1d0086)) (q (w 0x225407787f30ef6 0x25bc1c88723113e 0x23d451f8711030e 0x27345248161004e) (w 0xfec08d8279145a 0x2c8c0a3411b83a2 0x240a0a3c89f112a 0xa8411b80dd050a))) (q (q (w 0x9c444041618182 0xbbc28486c90b0a 0x97c11a85fd0a2a 0x2184591860d02c2) (w 0x225c44a87f30ef6 0xd0c1c28733113e 0x22c247803f142e 0x295432b83390546)) (q (w 0x7de2cc803883a3 0x5844a5825f1969 0x1dec43089031916 0x225c2068e570fe6) (w 0x7443998929113e 0xce401f82290cae 0x295404582a3091e 0x69c4ed83850686))))) (q (q (q (q (w 0x8ca0b0c04314be 0xa844a5825f0bd6 0x3bc0c8808715fe 0x276c1c28733112a) (w 0x3be331858508f6 0x276c0e8c2c10071 0xdf406e87231206 0x69c38a80ef046b)) (q (w 0x58451586630672 0x1d2c3aa8cb303ee 0x28ac331823481df 0x1d5465981f702c2) (w 0xee44ed42358e96 0x16140d3847b0bd6 0x9c60b08a2b0cc6 0xf4081804b11b5))) (q (q (w 0x240c49481db0416 0x2bfc44881a7088e 0x8d4138894b083e 0x198c07783a71416) (w 0x58451583390452 0x1d2c3aa8cb303ee 0x14a01ec74b14be 0x51c3f98b230132)) (q (w 0xe3c418889f112a 0x276c025c71314d2 0xdcc2f282c281df 0xaac3998895028f) (w 0x11ec4ed838f0196 0x3bc52a80431456 0x1d2c65985850b32 0x3ba01ec03d0cca)))) (q (q (q (w 0xf452f41618b32 0xf608d86390e96 0x51e44a847b028d 0x12c515804314a9) (w 0x199432889db028e 0x297c1cd87150b32 0x32c4ed404b8556 0x1614025814794be)) (q (w 0x46c3a586391966 0x10c0b08a548097 0x16140258a5f1456 0x12e08d874b0c72) (w 0x1f041ce85a703a1 0x297c4ed874b1456 0x5863a586530546 0x7464c08043092d))) (q (q (w 0x26020fbc1390071 0x564031827500c2 0x252c3f888c90f36 0x126c20f841d0dc6) (w 0xe7438a85a70812 0x2952030c9db0686 0x1dc5158043050a 0x229406088db046e)) (q (w 0x9b43bd886107ca 0x227c44b892900c6 0x32c41948ca10512 0x1b3452f827503a2) (w 0x169c19c82290d86 0x8d64ed839d0e2a 0x74400e82c11961 0x17ec4a5858514be)))))) (q (q (q (q (q (w 0x2e7c3a384c304de 0xce403082350df2 0x764ed839d0b4e 0x9bc1f286cd173d) (w 0x252c14585ff0c62 0x7c402c81e91252 0x5844ed81f7003a 0x12c0a783390452)) (q (w 0x1d2c31c8cb3007a 0x12c3a581a70236 0x7608d86391966 0x9a202cc3f705fd) (w 0x276c4a5859903a2 0xce406e8aff0072 0x110465984090e96 0x7448180dd0556))) (q (q (w 0x1d2c659804b0672 0xe2030c6390236 0x227441284a108f6 0x25c69289db0e66) (w 0x28ac2d18a5f00c6 0x9d414c41618e96 0x16432982a302c2 0x8a419c840d01ba)) (q (w 0x5820fbccb30e96 0x7dc0da809d03a2 0x32cc06e83390e96 0xe141ff873283ef) (w 0xa8c51585a313b6 0x8d611b87150ca6 0x8d40b082750541 0x37402c81d10792)))) (q (q (q (w 0x7dc1148339081a 0x12c00e82ab1206 0x18e46598061007a 0x9720b0c11b0e96) (w 0x584021809d0012 0xf240fb82d7046a 0x12c481803d00c2 0x32cc3a5801d0556)) (q (w 0x323200ec6390236 0x1d5400e89ed0046 0x1bea00ec11b0eb2 0x8e1d386b1065e) (w 0x18642938d4b0931 0x252c13489da807b 0x152c6ce8b2d0812 0xf42e385d104de))) (q (q (w 0x297c23d801d123a 0x167418b889d104a 0x18e43a680370072 0x9bc779860a8097) (w 0x7402585f50be2 0xefa025c6390e9a 0x1241a281790e86 0xc4c3dd87d30186)) (q (w 0x1a2421588871296 0x25340f9835d165a 0x9bc50285010a96 0x171c2e885d50c92) (w 0x1d1c46d8409007a 0x36dc48e86010456 0xe5c23d8a69003a 0x210444f87f31016))))) (q (q (q (q (w 0xbb4312889d104a 0x295440b86c3166a 0xc5c44a8b230096 0xe401b84970b3a) (w 0x18e43a68a5f1456 0x116478480848093 0xac41098697140a 0x15ac26d85d10f96)) (q (w 0x17c42c6826f0e1a 0x189402485e50bea 0x2c8c412804b14aa 0x225444e877b1082) (w 0x167423d8317113e 0x297c5158497006e 0x18e46db891d0e9a 0xde001801d0072))) (q (q (w 0x3e43bd8e4d1385 0x7401e8575104e 0x155c63b84af07be 0x2474506861905a6) (w 0x18e44f889e1003a 0x167413489c2807b 0x94c180836a8093 0x270a025cab3074e)) (q (w 0x12c0af865106e6 0x53c0788049023e 0x1c4401c847b0b3a 0x24744f4866313e2) (w 0x18e459689350812 0x198c024404b803a 0x1264f4840913c2 0x1241f48ab30065)))) (q (q (q (w 0x24d4025894d0d12 0x17442a58d9d165a 0x7448e803d0c0a 0xe423d859d0c72) (w 0xdc4f089e90cc6 0xf677985728067 0x11ec2ce83b91385 0x27844f486630072)) (q (w 0xcc2fc89350bca 0x18141e38037003a 0x7401b80330bea 0x252c34588da8067) (w 0x1fcc3ce89151b52 0x1c0437f85911092 0x7409c82c10e46 0x297c01c847b123a))) (q (q (w 0xde1d086390e9a 0x367442484091c8d 0x174437f826f0b22 0xb0401b87230b8e) (w 0x11ec48e801d0272 0x18e43a68a5f0072 0x125c0c889db0742 0x109431c874d1456)) (q (w 0x1c8a01bc0390066 0x198c4e1850b0582 0x1284255827c8093 0x100c4128cfd07da) (w 0x227443088411646 0x198c23d8897112a 0x1c44024404b8c4a 0x27844f889e911d6))))))) (q (q (q (q (q (q (w 0x18e40198425006e 0x3bc01c40338072 0x25341518a5514be 0x1d3456285c704de) (w 0x247401980430082 0x22a201bc01d0c72 0x1f8c40380f9135e 0x8fc46d83150856)) (q (w 0x240c029822b0c92 0xa8c0af80370b42 0x9bc6ce894d0812 0x10431085c703b6) (w 0x157401c8601158a 0x1d3452a81d1003a 0x18e448e80330086 0x22bc5c789da806f))) (q (q (w 0x11dc4818053149e 0x9bc2e881b901f2 0x17e42fa85f11296 0xe43a681d1006e) (w 0xcc0218a0b003a 0x2c2a01bc639123a 0xd6c49a89c304ce 0x57c6ce840913d2)) (q (w 0x10c302894d0546 0x23ac04c89c28093 0x22543f98b230092 0x282c01c8651113e) (w 0xa8c0af89e913ce 0xdc5628605129a 0x18e448e80330086 0xfcc4e14049803a)))) (q (q (q (w 0x27a44f8806187be 0x57c2ea891113ce 0x2b14302894d0546 0x247401c80490086) (w 0xdc00e86390066 0x26617b829c810b 0x12940a189b10dee 0x8ac04283e9016a)) (q (w 0x1242d088eb06b6 0x3674365894d0546 0x157401c8ac50c0a 0x24740198043003a) (w 0x6ea024c0370c72 0xae2042c0430112 0x194417488970e6a 0x22611f801d02be))) (q (q (w 0x168447580611c2d 0x27c450580390112 0x10c4f3832513d2 0xa8c0af860515d6) (w 0xdc63b8463010a 0xcc02485f10bea 0x18600e8639123a 0x494475839f1221)) (q (w 0xa8c0af80610496 0x6e423180f9010a 0x17d42f8893518ee 0xdc19280490bf2) (w 0xe401980431416 0xce31c891d003a 0x18e405587491455 0xb8a01bc033084e))))) (q (q (q (q (w 0x18e447040498442 0x4ac20483da80c3 0x128410280e10986 0x283c29385c700fa) (w 0x87c0a786210c3a 0x310c2c9407d88f6 0x209403e85e50bf2 0x22743f988411646)) (q (w 0xe14399889f112a 0x167452f89db08f6 0x7401986390072 0x17e45e78592810b) (w 0x2c8c412807d0bca 0x225444e87f31082 0x30141c28733113e 0x2143a48a5b13ae))) (q (q (w 0xcc00e80390b3a 0x276a03ec3cb006e 0x275a042ca5f0582 0x2143a48a5b0582) (w 0x13ec2d480391962 0xdc31c807d00c2 0xe44164407d8796 0x1c4452d89d7180a)) (q (w 0x16a401c81a70e92 0xcc03e802d00c2 0x1f61e580370c72 0x1ee41b985f91885) (w 0x57c52f89db08f6 0x2f3a042c89f0fe6 0x30143dc83730bf2 0x2143a48a5b13ae)))) (q (q (q (w 0x16746ae889f0fe6 0xf2c01b86390072 0x21600e807d02be 0x1d2452d80cb13ad) (w 0xb40308039028e 0xcc31c807d010a 0x87c2244037806e 0x3746c8407d81ba)) (q (w 0x6400a801a810b 0x8641494089801e 0x23e4210891e8187 0x53434440dd94be) (w 0x3862a586cb0df2 0x1f2c330834f0111 0x243a077c02d043e 0x44438585ff13ea))) (q (q (w 0x1d1c3618ba30fd2 0x273c1d580890be2 0x27244e8804b08f6 0xc36a89db11d2) (w 0x2c8c44f877b1b3a 0xe42128723112a 0xcc01b80ef09f6 0x3c638a801d0c72)) (q (w 0xf241de82bd0de9 0x1445de85ff0316 0xdc45d18aa10efe 0xd0c478847b102e) (w 0x4465918841056a 0x245c08dc21910a9 0xb0451589670842 0xcc19c86390222)))))) (q (q (q (q (q (w 0x1fcc44a8715084a 0x171c1d7889f0ef6 0x17c43a386c31ae6 0x7401b8d9d0112) (w 0x25dc08d80dc8223 0x2242f88d730222 0x367401983390c72 0x227c3bd801d006e)) (q (w 0x23c421089168223 0x1b0c5d1847b1456 0x18e400e87470186 0x51e21280370066) (w 0x288c478801f1bad 0x164c2c7847b0ad6 0x1e740a385e5161a 0x2254420889f0ef6))) (q (q (w 0xd0c38a84250e46 0xa5c308401f89b6 0x111c22288d31cae 0x3744a182190746) (w 0x7c510897711f2 0x155c1d5819300a2 0x1dec07881110ba2 0xce40018723113e)) (q (w 0x13ec38a8039084a 0x18e4019803701de 0x7b4703401f803a 0x4e4081832b03b6) (w 0xf7c21281b30cc6 0x76c6c288d281e3 0x40c09a832b00ee 0x3c451088f90272)))) (q (q (q (w 0x35cc08d89d507be 0xd0c04485c70be2 0x3b7435189870756 0xce46ce801f03a2) (w 0x3bc27d8039084a 0x7431c8033006e 0x1794245890e803f 0x2ddc62e82590a72)) (q (w 0x1fcc4208d991ba6 0x74391889f112a 0x13ec38a8039084a 0x3c6019841f0812) (w 0x70c3eb80b90fa1 0x1cdc0f287d9038a 0x24ec46683cf0e6a 0x6cc33182871446))) (q (q (w 0x1f12088c715006e 0x23e44a188d300ee 0x344088411b9442 0x7940ac81c300ca) (w 0x6cc331893b119a 0x171c1d781750236 0x1164587879b0f52 0x1fb43f887f30112)) (q (w 0x149c2a585630c86 0x93c01186b10da2 0x3b6c1a180510756 0x194c4c381d11dba) (w 0x126c20f82bd01e2 0xc27d801f0812 0xcc01b80ef084a 0x7e01c801d0c72))))) (q (q (q (q (w 0x13d43ce8bab0af5 0x96467386f71092 0x17942f886130c2a 0x1a7c03b86cd1ae6) (w 0x27244ab88c716ee 0x83c0ed8d9d11d2 0x40437b40658442 0x35cc2f8861517f2)) (q (w 0x238c1e0869f0d9a 0x2db474f40d19b3a 0x1a7c1608d730be2 0x3e43ce84690236) (w 0x10943918d63113e 0x8840ed80371b3a 0x74019820f00a2 0x9cc05041018722))) (q (q (w 0x122434f829b036a 0x194c76e86a304a6 0x88403280d10202 0x109419c8263088e) (w 0xe400e803701de 0x7c0d38711074a 0xd8a032c0330c72 0x126c1da80a1849a)) (q (w 0xcc00f83a500ca 0x1f2c3308088803f 0xc9c4874065843e 0x16ac2f8899d0362) (w 0x274c00186d50c02 0x2242e880348203 0x137429384ab0202 0xd7c4e784a108b2)))) (q (q (q (w 0x2744025807b08f6 0x18e44ed88e91392 0x227c3ce80030daa 0x209444a8b231082) (w 0x1942128723113a 0x1c5401c8033006e 0x7400f815f17fa 0x23e40b388f0806b)) (q (w 0x17fc20889428203 0x295c51080dd008e 0x4041668dd314be 0x18e42f887470d86) (w 0x2c8c44f877b0fe6 0x1942128723112a 0x1c5401980371b3a 0x37600e815f17fa))) (q (q (w 0x23e44a18195008d 0x1ee452f8a571442 0x17442ab819300a2 0x1dec01a80dd0112) (w 0x1c8c44f88950fe6 0x18e46ce8065084a 0x57c01c80370066 0x1c5400f8bfd003a)) (q (w 0xccc0708064806b 0x7401a849b01e2 0x7c5fe80370066 0x1fec07c8494806b) (w 0x11e22c85c70be2 0x2ddc2a78b6f0361 0x339c2e881931266 0x137429384ab008e))))))))) (q (q (q (q (q (q (q (q (w 0x2c8c412835f060a 0x2274025879d1082 0xf8c23d889f112a 0x23a44e489d10e22) (w 0x18e430089d313b6 0x57c00180370daa 0x109400f8bfd003a 0xe40198035005a)) (q (w 0xdcc2fc8050808f 0x1cac133847b144a 0x740af88f911e2 0x1b0c1e6404b97fa) (w 0x57c065812d1d3e 0x4e400e80371b3a 0x1d1c0ed809e80cb 0x171c2f88ca11ae6))) (q (q (w 0x25dc6c6871100f6 0x18e40328a5f1442 0x36742128bfd02be 0x12c09c801d006e) (w 0x12b2032c033005a 0x1c443a387230bca 0x4b4515893b0d86 0x740af86390196)) (q (w 0x70422240898272 0x76c0ee833d123e 0x1ec1d18ca111a6 0x297c51089430e22) (w 0x17442ab81930112 0x11c025813900ca 0x57c01b86391b3a 0x109400f8bfd003a)))) (q (q (q (w 0xe40198035005a 0x2a343888d7880cb 0x99c06583791456 0x247c0618d8c8113) (w 0x128c22781a30bca 0x1c4403d82210ac6 0x297c51089430236 0x12c02880f70112)) (q (w 0x107c19980e1008e 0x109403284090936 0x57c5fe8035005a 0x18e400e8039003e) (w 0x4a200fc0370066 0x3e00c8015001e 0x171c00740158a96 0x15c3e5861d0a96))) (q (q (w 0x17dc0074019843e 0x171c1524035856e 0x3a01bc6210c3a 0x1ad401b85f50be2) (w 0x12e00f801d008f 0x252c49489910a71 0x18e405580610e92 0x83c10c848f084e)) (q (w 0xe4019804b043e 0x2b1202bc01d003e 0x118c00785c70be2 0xce411886f91546) (w 0x7402b855d0546 0x243a032c01f0066 0x22647489330a72 0x237447c87ff11ed))))) (q (q (q (q (w 0xb341eb891e813f 0x224028809f0b42 0x15c01c804312b2 0x76c00f806502be) (w 0x12c10f820f0432 0x282025c01d0066 0x2a8c23186c1058e 0x157437c8043074a)) (q (w 0x2ac15183391aaa 0x18e400e81a70e92 0x109c00f848f0096 0x3245b440578066) (w 0x309c099807513b6 0x19dc2d08ab111b6 0x180405580610e92 0xb424784270c72))) (q (q (w 0x57c00f80390096 0xcc11081db00ae 0x10fc1324061803a 0x180447488c70b42) (w 0x57c01c804b005a 0x7411081db00ae 0x1840218a0b0066 0x8ca032c639003e)) (q (w 0x225436187f3044e 0x57c0978289113e 0xe402880610086 0xcc107804b005a) (w 0x7c023806504ce 0x16c2044c057003a 0x12045788bb30b7a 0x1c1c38684db0b2a)))) (q (q (q (w 0xddc00784130822 0x1dc42f285f106f2 0x21c456287f302ca 0x19341e0887310d6) (w 0x23ec0af86c30d96 0x10c47b862504ce 0xb1c16d8362813f 0x10c56280410286)) (q (w 0x126c06884408083 0x17d42f8800f0d6e 0xb431c86f70082 0x1842ae80330096) (w 0x10600e801f008e 0x17c456e89710ae5 0x36743a383630782 0xb40208437087a))) (q (q (w 0x11c030804b0066 0x3a020c01f003a 0x36743a385f115ba 0x28421a80408143) (w 0x2b0c46e88bb013e 0x84110821911f2 0x14400186390c02 0x10c02b895900ca)) (q (w 0x12c016803900c2 0xcc00f8047041e 0x22445f4021803a 0x1684650807511a6) (w 0x256403280510042 0x57c01c804b005a 0x88410781db00ae 0x1840218a0b0066)))))) (q (q (q (q (q (w 0x18e400f801d008e 0x21c049801a803b 0xb5416d81b4803f 0x9e0138a2c8043) (w 0x1724007854b10f5 0xa42019c3a704a6 0xc842d64039849a 0x326a020c219088e)) (q (w 0x17ec112404b86ea 0x1be45d0800f0ac2 0x1b346b98b5d173e 0x8c4205869f080a) (w 0xed40e080f3005a 0x48460f836880a3 0x104420987cc80af 0xd24217406185a2))) (q (q (w 0x20b2032c37906ee 0xb447440878e4a 0xd0c30d40899386 0x279c01688f6813f) (w 0x20c047884c8187 0x6dc0bf801a8193 0x177c0578083011e 0x4a200dc33b0c22)) (q (w 0x3600b800d0026 0x2582009c11d0479 0x294a00bc2a3013a 0x52c5144083874e) (w 0x23e52e80e90caa 0x2be2a68559001d 0x80c2e085dd001d 0xf3c2098af081a3)))) (q (q (q (w 0x131417c832b063e 0xf7419540dd8262 0x4c426280dd05f2 0x18c16782f081bb) (w 0x177c2e7800e81c3 0xf3c1ee87cc81e3 0xe0c2f9835481ef 0x29e2080c3df0206)) (q (w 0x3415d4111801a 0x48600684168237 0x1a7a096c00d16b5 0x341f24147801a) (w 0x5860068bda829b 0x33420b2c00d174d 0x342054167801a 0x646006841482ff))) (q (q (w 0x395a01dc00d0075 0x3425441a7801a 0x6ce00688908363 0xdba0dbc00d04a9) (w 0x340ff41bb801a 0x746006828c8387 0x142020c00d0081 0x342064051801a)) (q (w 0x36006804883e7 0x402024c0750311 0xcdc14c40758262 0x7de29484788313) (w 0x110a0ffc04314a5 0x4b4100832d0242 0x80e2e8800e8243 0x54a102c09b1dd9))))) (q (q (q (q (w 0x83e46c82f103da 0xd2a112c75b1471 0xbc43e242278052 0x6f43cd80ad11b2) (w 0x25241fa87f101f2 0x107c0888dd3008a 0x4e41c189070812 0x40c0be42299472)) (q (w 0x73c0d483f682fb 0x3d40a48445075a 0x2c0c0eb8321103a 0x1b0c68586d31746) (w 0x107c0c98c170986 0x1cb448389491572 0x29b432f847b044a 0x24044ec80cb0272))) (q (q (w 0x291c51c8a5d1452 0xcdc2b340f593de 0x27d20a4c4c3088a 0x1b0c4938ba30fbe) (w 0x3d420f8c170baa 0x89448389ef1292 0x28a452e865f08f6 0x276409c83830686)) (q (w 0x28e405f8a471202 0x2b9c266419394da 0x2e8c3ef881d13e6 0x8a429387470d86) (w 0x249c10c85d50162 0x11ec38c890702fa 0x4e45148a6d0cbe 0x74c25041a99472)))) (q (q (q (w 0xb843f8881d0ee2 0x14c40a484091ba6 0x2bc410c80b109b6 0xf3c1ee80f7124e) (w 0x17bc0d483c907be 0x284c2f281930bda 0x4e411289ef14ca 0x241c0e3826b0196)) (q (w 0x197c480838308f6 0x291c4ec8a5d1452 0x3de5368a39017e 0x17544a485f901e9) (w 0x21243bd89f5124e 0x297409c80f701ae 0x8944808383120e 0x2fc52389d90686))) (q (q (w 0x294a07aca6d1472 0x393c3e684d10486 0x1da407a81a9032a 0x27cc5a580f901fa) (w 0xcdc10a84450792 0x27d41d68409124e 0x1dec4118dd30766 0x212442287f30f3a)) (q (w 0x2fc52380f701ae 0x1c644f78a651426 0x32c09c8343044a 0x241c0e3826b0906) (w 0x24041c18a3908f6 0x29745148a6d0cbe 0x4ec02540f593b2 0x1f9c2088a8d10ca))))))) (q (q (q (q (q (q (w 0x11403687df0fca 0x23641ef810113ea 0x88407c8331124e 0xabc0ed8ab90432) (w 0x189405f8a47008e 0x284c037808f14a6 0xd0c4f78a6d14ca 0x1c6439681390706)) (q (w 0x3d451c8a5d044a 0x14b428840459202 0x1b1424085ef0176 0xeec02289d88097) (w 0x1e543868dd4808b 0xb845a989f280df 0x55c3cb8795161e 0x1bc09a40bb8706))) (q (q (w 0x28a451c82f1041e 0x1a2a037c103120e 0x1740f88a47125a 0x28e408183df00de) (w 0x24041c18907008a 0x29ec00d8e3c80df 0x305c2f280f9148e 0x3843668df10176)) (q (w 0x17fc64588ef029a 0xce403789270402 0x240448383830196 0xa2c5148a3908f6) (w 0x29c44ec841f008a 0x6e4f78a5d0c7a 0x240400d813913b1 0x42c3ad401b9472)))) (q (q (q (w 0x1be51c859b13b2 0x107c02281a70889 0x10c03789270402 0xce400d82a31202) (w 0x294a037c04513de 0x114021806f0302 0x24044ec81390036 0x11a037ca5d1472)) (q (w 0x6fc0378a471572 0x14a4698401b8036 0x183c0bd817709c2 0xf7c2e1819d0342) (w 0x1ac038800114e2 0x2994509810302a6 0x24040f4859b0266 0x28e400d89490bd6))) (q (q (w 0x90c04180c080d7 0xf7438c8b4b046e 0x3f46a28c9b14e2 0xecc12f826b00c6) (w 0x6545ac8a7d02aa 0x299450983430706 0x24040f4859b0266 0x11ec00d89490bd6)) (q (w 0x1144f783391472 0x1ae035892713b2 0x21440358c3b1add 0x1fcc3ce877b0f4a) (w 0x29741ab88491082 0x6c4a485eb1202 0x91a035ca291472 0x37464d86a5020a))))) (q (q (q (q (w 0xff413583750902 0x65454082b516de 0x210459182330636 0x1e5c3ca8861151a) (w 0x17ac0f4859b0266 0x1be31283830686 0x1fc1a8853510a5 0xad42c785bf0d4a)) (q (w 0x2104591831b00aa 0x3f430181590bd6 0xe0c2cd806f02aa 0x1fa038c1e90266) (w 0x15409b85bf030a 0x4cc30181590bd6 0x2d2a02ac1e90b36 0x104c64d83dd0486))) (q (q (w 0x21243f981951ba6 0x1c43ef885100aa 0x1bc0aa860301fa 0x10c529871b044a) (w 0x299450983430706 0x7a42cd8133008a 0x123c00d89491202 0x276451c8a5d00d6)) (q (w 0x294c0c089d880ab 0x4cc0228a5d0086 0x28e400d89491202 0x5f202ac05500d6) (w 0x208c5c0406b87be 0x56405d879901f2 0x2c4778852705e2 0x28a423d80450baa)))) (q (q (q (w 0x1ac49382190706 0x6c4a48a390266 0x27bc480811314e2 0xec2037c055148e) (w 0x1140378e4f01c2 0x249c1c18a2908f6 0x252451c813300d6 0x291c0898a710036)) (q (w 0x1be48089ef00aa 0x1ac49385d50ec1 0x44c5388a390266 0x1bc0f288d913de) (w 0x291c00d89491202 0x29744ec804500aa 0x1be02289ef0672 0x2764038c0cb14b9))) (q (q (w 0x1bc51489011472 0x1ac38f892680df 0x6c4a48133008a 0x44c53889011472) (w 0x1bc4f78055148e 0x390425d406b93b2 0x276403a80630182 0x1b0415482db03ba)) (q (w 0x6c4a48aa308c6 0x249c021811314e2 0xce437c8d550e3e 0x27bc02a8a470aba) (w 0x1ac61480450546 0x24b2037c9011472 0x8843b080370a42 0x12403188d901c6)))))) (q (q (q (q (q (w 0x1f6c3f3879b02a2 0x7740378c3b047e 0x1c7c52989270206 0x29c40358c290086) (w 0x4cc02a8a470226 0x28e44f7801b1292 0x172a00dc0451202 0x15600d80378c7a)) (q (w 0x6c01bc037148d 0x40c02e89d880d7 0x241c51c892703de 0x6c11283d51202) (w 0x17542ff80d080bb 0x1d6035804500df 0x276203fc05d0bca 0x31b43ca8a8d1022))) (q (q (w 0x6c4808395120e 0x158c48640839472 0x1fc4a4808305e2 0x1ac480804500ba) (w 0x17e403a407f8bca 0x29ea03ac05d00d6 0x252414f81331866 0x28a41ca8a3900ea)) (q (w 0x1fc00d8901120e 0x1fe72780b080eb 0xcec02e82170c22 0x18c178807b0ac6) (w 0x2404514806b00ea 0x63c37b405d808a 0x29743f2830710ca 0xa8c11f83930fc6)))) (q (q (q (w 0x1754562406b8812 0x1ee151820480eb 0x1b2c6ce806b1299 0x6c1e981ef072a) (w 0x1c642ae89270206 0x10c529863d14e2 0x291c022805d1202 0x34645d8406b80aa)) (q (w 0x1f9c3cd815100c6 0x4cc03d834d0726 0x252411184630372 0x24b456285f91c9e) (w 0x10c529804700d6 0x7bc0818055148e 0x109c0228a39124e 0x174480801b072a))) (q (q (w 0x25245c789d880d7 0x154523855d0606 0x28e4112871907aa 0x1ac02e801b008a) (w 0x6e472780748037 0x6c07c8055148e 0x6e022805d00d6 0x106c0b9811d1c69)) (q (w 0x99c0cc4045840e 0x53202ac3430702 0x17609681210642 0x342c19689930779) (w 0x1d1c57f805d0886 0x6a02ec41f040e 0xb74088406b8862 0x86c0b280e5088e))))) (q (q (q (q (w 0x183c293853b11b2 0x297406b884110a2 0x28e40848a290672 0x35c52e40758c02) (w 0x14ec30788511082 0x78c03a809711b2 0x424514801b0b86 0x1ac4a485eb0c02)) (q (w 0xce40f9406b9472 0x6c035892700eb 0xfc42b885b880d7 0x16c02f818d02de) (w 0x11043a282750022 0xab401082d70de6 0x5c477800904ba 0x2740da82a10016))) (q (q (w 0x16415183390462 0x274022801b00ea 0x6c55780d900d6 0x26112872d13de) (w 0x11ec333805513b1 0x4245148a3914ba 0x7fa008c6011472 0x1fb458780218566)) (q (w 0x441be89d90f72 0x52a02cca5d00ab 0x2bfc4ec830705ca 0x2974008801b00b2) (w 0x252420f87470d86 0x16651c85e50bd6 0x28e415387df0041 0xd1c0a540218702)))) (q (q (q (w 0x249c4ec83810f72 0x4452e80550366 0x27640108a5c80ab 0x4402c80551292) (w 0x38d468b8b108043 0x81c0228117012a 0x27641c083f2808b 0x2c5298a3914ba)) (q (w 0x2406c80110042 0x10c406c400993de 0x39dc4f7801b155e 0x354a010c0091472) (w 0x1e423d86670586 0xfe434440558a76 0x31f40a686cd173e 0x4642ff81b711de))) (q (q (w 0x81c2dd85c3124e 0x139c26240598516 0x290c0128401033e 0x20943488b4b0932) (w 0x21c43e3877b0f4a 0x199c1338c5110e6 0x1d1c52e81750d86 0x162c303860903aa)) (q (w 0x284c2f285e70bd2 0xdf4095814f14ca 0x1c641038141027a 0x276409f8949083e) (w 0x1ce2012ca390036 0x118435481f7010e 0x7542da8b9680b7 0x14bc71d88ef0932)))))))) (q (q (q (q (w 0x2994509805b09b6 0x1d8c3b4880f10ea 0x1a4404f80f91486 0x22ac3de87df103a) (w 0x199c13382c308ba 0x1640128a5d08f6 0x36436a828b083e 0x18045098a290212)) (q (w 0x4f41be80210256 0x4fc4a482070282 0x27bc51c800913b2 0x9611287190036) (w 0x2c8c446858918c9 0x189432d87df0e5e 0x1c641a182b301d6 0x9406c8a5d03fe))) (q (q (w 0x2451c89d9044a 0x179402a40258042 0x23641e18a5d03aa 0x107c0b0833d02ce) (w 0x4fc4a4820715fe 0x424514812b0036 0x3644ec86011472 0x94010800913de)) (q (w 0x28e40228e768043 0x6c00480250042 0x98411c400993de 0x1e418c82830502) (w 0x2fc40dd40218cf2 0x17ac4a48025883e 0x236402a8a5c808b 0x4fc00840558c62)))) (q (w 0x276402280551292 0xf7c49380d900ea 0x28e45148109044a 0xf244f786010036) (w 0x118012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,67),(2,15369576601),(3,19949194611137382822494212),(4,540485285893865525),(5,15369576568),(6,1013416031379660852),(7,14631420108),(8,900785902681849909),(9,84122639941766),(10,1085491219885859020),(11,1085480223628271656),(12,1085491220154163353),(13,10201530421),(14,121),(15,689131016530862120),(16,28319894887400870456380068835865293345088476430353),(17,1085493418237730856),(18,1085473625686139037),(19,15033639008),(21,130868728892618215167950853),(22,12953264180),(23,1013424279059169400),(24,125907571245108),(25,72846230253996941488062504),(26,1013432525396377759),(27,15033368641),(28,72846340749789057327202344),(29,8301904129064263073949),(30,125908847116494),(32,8301904132363334688808),(33,16175112393),(34,596745436543032601192554029143),(35,15101141152),(36,693263348474060198129959075857),(37,126941380487615317379637265),(38,28412155085388391460806675),(39,128450951049373550557331463),(40,596757224049551357269031387188),(41,138546787024920),(43,8117414157133615767604),(46,5111761498441582189940782865489960),(48,65803073600790683045885125252559847428),(50,51509734930556729171439779872749371414),(52,693273021577830168732083888135),(55,1085491220153884829),(56,4427610430993739358233),(57,215421213909605466986906886161),(58,1085473623605714984),(61,8892344063958235357224),(62,8301904131263286157352),(63,8301971694052716028024),(64,5645361291824506896504),(66,8301904132362797785128),(68,35187996393496),(69,110510113611816),(71,8053989481),(72,15100780691),(73,84121834528808),(75,84122371432488),(76,7084346956006177234985),(77,110510650499112),(78,110511187370024),(80,1085498367181136062),(81,7379346223155702169641),(85,131948912115776),(87,123709689569425),(89,123153356300375),(90,105565935476894),(94,126036604642849102045700197),(96,8560081975006121230376),(97,1026875694917255192),(98,67101286662874168533590068),(99,8053989473),(100,1080944184649654312),(102,131402243891334),(107,103370536815168864700268566),(108,16107110497),(109,7637744768020833730696),(116,7584161865),(118,262463237633895815541051154436),(119,132506252222617),(120,14832746653),(121,139101174472756),(134,138554371768461),(136,12953575596),(137,2072769),(138,10000425012),(141,12483674284),(143,10268876852),(145,253),(146,10537312308),(147,10000310324),(148,9798992004),(151,113647439628334009493946424),(157,129660504112334830194294803),(161,1135037413527888044),(162,29962032558117280240548112107304732894605932175378),(163,106115557081140),(173,17281748995341499459411999600389832712),(174,14765236276),(175,15099961385),(191,1085473625417711668),(193,7449862207),(195,15033172057),(196,58337459945912690623447080),(200,1139543209829457972),(209,123709756670112),(210,8892267502764704342056),(213,8560118003803140194344),(214,540414923435370218672915406966763999666194),(215,657605269384003624),(216,1013416029701218356),(218,8560118009300698333224),(219,72845898068465885511917716),(220,123708817088660),(224,106115556941876),(225,66497340261900917880791092),(227,2109625641027444592700574591664153),(232,869298093988085920),(236,130306893521044),(240,13208377720165559361615),(245,1013431976647467161),(247,702645112807104545),(249,869291495643095080),(250,84628386433217748785111057),(257,123709890969806),(263,5679569908563938991852242396692500),(274,1015928),(275,32039854985043498058162213),(277,1085491220153835665),(278,123709823770784),(279,562178541267660241610316195631656933253145),(292,10773132750418941878276),(293,1013422629590343732),(296,90718635196456),(297,125905154768936),(299,869295894159401012),(301,1026915284114505769),(302,1026915284114505781),(305,7121298999746991915048),(315,105565531840553),(317,1459210814321369092),(319,8892199941622528860320),(325,132505044263071),(327,128104984256552),(332,6789194543930004275240),(333,8560118009300832780328),(337,132506789158952),(338,123709689569481),(339,8376890210369236453171560085528607),(343,8855450575807863488632),(344,59485224696296771090072243376925253698),(347,123709756276895),(354,107598678058756990325628973),(355,1135037413527748797),(357,13208337187768711503919),(368,1022565072027804383796517068822),(371,886396201694690895436865437737),(376,900799098364567561),(377,108505150873358752861700110),(378,153824911597242194917143757599635736240136),(381,84672462872628),(392,8376897628336884872793672586018820),(401,97318524297256),(406,106114751766568),(411,106114751537192),(412,132504104607784),(413,132503030603816),(415,105565532651561),(416,13134644792563942072388),(421,32039854985043498058162180),(423,132506252337312),(425,11363757335096324431892),(426,93091900066591641499508756),(428,1085495068914720932),(429,1085491218744598681),(432,1022575346974888866813080494109),(434,103366442254388),(435,101166076821556),(436,103365100077108),(437,846777896022474804),(438,8376892688969619483514553105850423),(451,1044949476249731207),(466,106115287646248),(467,132506789388328),(468,101715093651496),(470,6653125569539219284832937056976921),(471,123709823869082),(474,106115557072948),(475,2353026940205645760928668862226473),(477,16107110465),(482,222108194734179),(500,13154590772),(502,812120101569158100485778120709),(503,76169411045734636842025012),(512,1842008532686258180),(515,13489971252),(524,101166076862516),(532,108202661339699891323461673),(534,124826018373041568799252505),(537,869295893689606294),(552,732894659248524227467590967313),(553,30226798351064124178899015),(557,623994626140779625236309573831),(575,108202919607636518232317959),(577,257522661258232974810745610247),(580,127558717841460),(582,13826056326),(599,123709756219444),(609,14027448510),(610,15053020595190753755202),(616,125909182554260),(617,849261022904600625640486019140),(629,126941195970631135958433804),(632,103366442295348),(638,103366625961301252495368217),(642,1393949038524403711302006833300558317315342344),(643,13208337187768711651407),(665,126035128835749417312296977),(671,103366442246196),(680,1085495068914458676),(695,123708212748441),(700,68912350773723970624888857),(706,86),(727,279808000370424893023302664236),(747,65977207939137),(748,1013432526537203832),(767,14698143901),(769,84628054252200188107210757),(792,1085473625686139025),(793,828750302970847365),(802,17281444722055918590855415388765945873),(803,1013430877135839385),(807,16913399873),(816,123709756547225),(822,125351909728297),(837,1085491220019667089),(840,93094113968649647132418068),(864,1135037413527748780),(868,1648379043718479918),(890,3434472668208656014158568672651578567322386438),(943,131954281218135),(948,1787965337157812228),(950,129659876868988179732037639),(952,3514711),(960,1751958533056086060),(964,3547409),(965,1769972931565568044),(976,3416349),(978,3547421),(980,3514655),(981,3547423),(988,93695551301644764466978838),(991,12618036865012607426579),(993,3481897),(996,126035017979635242799349786),(997,132506252320928),(1001,1842030525603495980),(1002,14942340130748496445506),(1012,108202919607636519910301769),(1017,3547447),(1018,124826092304153396034289690),(1019,15385134060406556999730),(1032,11437373174605322559519),(1035,13208364209366677250121),(1041,3481929),(1056,3383639),(1067,3514721),(1072,3416421),(1073,3449189),(1078,3449191),(1079,3481959),(1095,732894659248524227467725185041),(1101,26296534901074886576562205),(1105,257522055762161382530610438152),(1110,3416445),(1116,10268778629),(1143,119860593524856),(1155,13422501913),(1156,16107700344),(1166,16913400000),(1174,123709890871416),(1190,9298244508218461790415),(1194,13208364209366676987945),(1201,123710025072775),(1206,14942159953224739758086),(1215,386578382959305066761281567924922548912145),(1238,76171219038349435975893189),(1240,72846562295392469364818062),(1250,138551350984817),(1275,103366958002694580072947734),(1295,123708548292741),(1319,8892344074403931463833),(1329,114852565071885135562367005),(1344,12618009843414641926169),(1350,3383607),(1352,139104328909025),(1360,93694961032856553415680031),(1367,833250051756654632),(1372,725145517147291678),(1378,1085491220154384585),(1400,262470492037476332793191841836),(1403,812120101089506725772176728081),(1408,1022563257273840241868556894227),(1410,389300641935232441916208542080267184160785),(1411,2352974934330993490893130210467860),(1415,3416373),(1423,2089338279360887753966861708214294),(1425,3383655),(1430,123709018071193),(1431,1080987618580357240),(1434,13208332683068834390054),(1445,93091568025198314727579684),(1463,12617982822367774367769),(1465,84630304899105563357683734),(1489,1022571721747150195846537592854),(1494,62870636662092569238446216),(1497,2150128559605231334346751075393563),(1500,15101288596),(1505,17281748995341499459303909360840900616),(1509,828754151395762311),(1513,940872213290279999756806357052),(1518,1085491220154278048),(1520,389300641935207681905832873525591345864708),(1524,105561505857633),(1544,105561505857649),(1545,812122821762932697843544236040),(1548,12885368873),(1556,109957136179225),(1558,16980385940),(1561,65976536735815),(1562,673463562728653939856134774792),(1578,8301904129062719357064),(1587,108202698242202934377373737),(1589,7674777890300112208007),(1598,869298093987987615),(1600,1026940575633965204),(1617,881451091183166767883663024196),(1620,732891939054749633958316810245),(1632,252559716987521837668862312452),(1636,13208332683068297371689),(1638,125357748551812),(1644,2941239),(1645,17281282455350844531259953460212400136),(1662,107599010100150317097787465),(1663,131949784924257),(1672,93695551328666361425813529),(1680,703177750449056501326776868884),(1686,12027736547755672788998),(1701,1802309),(1707,107598678099293235598630948),(1709,1085491220154228896),(1716,1013431976714576025),(1722,8377402722381794246931837765337110),(1730,8892344075504718184593),(1742,132506252337342),(1748,693273021061361875310730199057),(1749,1013430876397641881),(1784,132506050748575),(1787,107598678076772488547999780),(1805,13826056359),(1809,126035128804232467466305562),(1819,8892393607403165581487),(1823,752181411314696312),(1825,108203030288100962167349295),(1831,123710025072760),(1837,8892344073304957091960),(1839,693273021577870709375000322068),(1843,62871780364728738858016904),(1844,1139498674708807752),(1856,99136086568917154631327761),(1861,1080989262948409417),(1875,72845455265533977341075592),(1909,1026935627428962436),(1912,8892344075504718160017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742546 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe041738cd90f71 0xa2c07881b680ab 0x15452e405998fa 0x294c02c8949027e) (w 0x1d451c800b0232 0x249c00d821113b2 0x8941ef83cf07ba 0x241e4801101b2)) (q (w 0x43c009400993de 0x4604680808017 0x2651c85d70011 0x2c00f8bcb0531) (w 0xb5c0884013821e 0x87c042807d0026 0x1562fc805c8027 0x10402cc32d0221))) (q (q (w 0x3a4609405b83e6 0x5ec711405d903e 0x134c4fb405f8bda 0x2e4660406b94ba) (w 0x34c3f480a5016e 0x1e24591837b01aa 0x304c413881d0fe6 0x1ce45e986dd0dbe)) (q (w 0x22b403587050e12 0x77c09f8a1300ba 0x11fc052840080bb 0x20743c48b2301aa) (w 0x114c1e2849d104e 0x1b7c35087d5098a 0x1fdc39c8bd30dba 0x1ae0ef88ad00be)))) (q (q (q (w 0xa6c3298c330939 0x1fb440f837b04be 0x1b6c61a85ae80eb 0x20743c48b230fd2) (w 0x3a423d849d104e 0x1ac381872714ba 0x77c5328a1300be 0x2c143d5882680d7)) (q (w 0x1ce436e86a1093a 0x1ac382857f0afa 0x116402e8075115a 0x149c28085770b76) (w 0x23bc07388d91ad2 0x7c04b8e4f005e 0x134415e866100c6 0x102408882d718aa))) (q (q (w 0x284c042807d0026 0x1c6410f834314ca 0xf7c51c89d9027e 0x6c55780551292) (w 0x27bc0898a7114da 0x1763148009148e 0x87c323822d0079 0x1744261802e807b)) (q (w 0xcb4088803d125a 0x27bc00d821f00ba 0x6aa01ec009148e 0x2f2c196825d0d0a) (w 0x43c0058013003e 0x87c6d58eeb0af6 0x291c4f7801b155e 0xcb4009400b8012))))) (q (q (q (q (w 0xbc2618111199a 0xf4005892d0ba2 0x15410f8a290c66 0x291c4f78aaf0226) (w 0x11c493801b0012 0x2452389ef043e 0x6c557805b0036 0x3bc0048a4713de)) (q (w 0x27bc0048a470036 0x393a009c3bb0017 0x7e30e862309da 0x2cb43e582b71cb5) (w 0x291c009803d8412 0x13a02ac01b0012 0x2dc033804f84be 0xe9c37a80c108fa))) (q (q (w 0x1c9c3e4405b8c52 0x294c2998af11766 0xc2c2f685ef00b6 0x5ac10e88d917c2) (w 0x291c00d8a651426 0x103c00983430012 0x1ea418387ef027e 0x41c07f80f90fe2)) (q (w 0x2d2c15f823706a6 0xdfc40887ed161e 0xf4c0008a710e32 0x28e44ec800b1136) (w 0x11f405b804e80bb 0x18a41d386f50536 0x5a45ee892c809f 0x1794666804f0aea)))) (q (q (q (w 0x24c04b88d917c2 0xd0c5328a1300c6 0x245238a290026 0xc1c09f840f0036) (w 0x3e43f887a90fde 0x8dc1a9810701fe 0x1fb45878b4b057e 0x29c438c837f1022)) (q (w 0x252444d83d30002 0x28e44ec800b00aa 0x294c58f8a5c809f 0x236414c805b04be) (w 0x6c509821d02c6 0x4c1a18009148e 0x2d2c11b87ef027e 0x28e440887ed161e))) (q (q (w 0x16e4ec800b06fe 0x188430e854b1259 0x17402d87cb1c9e 0x2d2c07f82bf009e) (w 0x29c4587871906a6 0x226c00087ed060e 0xf4c02a89491022 0x2764005837f1472)) (q (w 0x245238a290026 0x175400f856e809f 0x16e4938213003f 0x24523801b009e) (w 0x30428e8e1a809f 0x41838237135a 0xdfc1e9889b1696 0x17640887ed161e)))))) (q (q (q (q (q (w 0x174493821300fd 0x10c00b8a530e36 0x2742ae84bd034a 0x6c02780130546) (w 0x1544a48009148e 0x2e51c89d90016 0x2972009c5591b55 0x1a443ef8a8d0f72)) (q (w 0x2cbc4a4813f02be 0x29c41ef8a3913b2 0x291c00582770226 0x22e405140178012) (w 0x13e00d800b019e 0x18843a385171259 0x4a02ac21f1ad2 0x2ee405740138ba2))) (q (q (w 0x17610f8013005e 0x19e24e858117c1 0x116441187a91d02 0xaf42bb87ef0fe2) (w 0x15420481111542 0x228c52984d112c6 0x236418c853d009e 0x41c0b5806300ba)) (q (w 0x284c1ef801701f2 0x29b433c815f14ca 0x44c538821f1452 0x9dc5978949027e) (w 0x6c0048a470016 0x249a00bca3913b2 0x87c00b801f803e 0x24523800b04ee)))) (q (q (q (w 0x4ec01040178036 0x1f9c46c8a8d0f86 0x4420887df0fca 0x1c641ef8b0706aa) (w 0x252449380f9021e 0x10cc0b8816d14e2 0x299410f8113165e 0xd0c005815f1472)) (q (w 0x6c0048a4714da 0x28a44ec80171212 0x393c00988d88023 0x1f0c09d80550042) (w 0x1f9c2048411151a 0xd5458387df0fca 0x57c00d8a3914ca 0xf7c38c83430016))) (q (q (w 0x24523811314e2 0x1ea40338af6802f 0x11643f787f11046 0x4442bb8aa1057a) (w 0x134472780550812 0xc6429e88a314a6 0x299450988d900f2 0x2c33c815f1472)) (q (w 0x3e40898a7107be 0x2cbc4a48017020e 0x29b40048a470036 0x7ac05740179452) (w 0x87c009802f1c9e 0x4c00b801e8027 0x24523801b043e 0x2424008812b13b2))))) (q (q (q (q (w 0x252403988d88023 0x6c51c8209043a 0x5e0058009148e 0x87c3e58e4f0031) (w 0x393c11588d88033 0x5c44d87cb062a 0xf44a4800b1472 0x24523801913de)) (q (w 0x291c00d805b0036 0x4600889d90012 0x8743e58e4f0455 0x44c4f7401791b2) (w 0x39a44e2401994e2 0x442478209165e 0x29b40048a470036 0x27bc10f8046803f))) (q (q (w 0x6c51c89d91136 0x860088009148e 0x236418c801f1292 0x7e4938a6d0016) (w 0x39a453880131821 0x291c00d801f043a 0x29b4008848f0012 0x4c10980468027)) (q (w 0x4400d8009148e 0x27bc18a80208027 0xd6c4a4800b043e 0x291c00d80110026) (w 0x4402389270012 0x6c00b8009148e 0x2e0048a470026 0x84c52785d91ab5)))) (q (q (q (w 0x291c00880130016 0x61a004c01b0012 0x2f74007400b8b36 0x463e582b7006a) (w 0x4e2f385e90561 0x1232008c2090021 0x5200bc4b3070e 0xc8c5d640158aae)) (q (w 0x2600e80088037 0x80a00fc5f900dd 0x10c562894d0b8e 0x171469040218546) (w 0x1f2c0d1800e805f 0x36c0784035869e 0x10e0568335037a 0x13e10e85630069))) (q (q (w 0x276202ac01d0449 0xea41b3405b8712 0x1760048253023e 0x27ba033c01d1201) (w 0x1754116406b803a 0x1d4c013406f8426 0x99c3338cda80e7 0x29741ec8079062a)) (q (w 0xd3c49388d903b6 0x393c48e806f0456 0x1cc25784d111de 0x47c02a872d081e) (w 0xb44f780051452 0xb45f440058012 0x9e01380550012 0x2524013803d0ebd))))))) (q (q (q (q (q (q (w 0x17400e8a39000a 0x6a002c009005a 0x175406281c30192 0x2410685f9024a) (w 0x15ac2de805e8037 0x160028066804f 0xb460c825306cd 0x24002837d023e)) (q (w 0x4541b3400580ce 0x241d28256807b 0x6e057801a80bb 0xda02fc75300a9) (w 0x2401e4037803a 0x6d471f829a807b 0xf41d383390912 0x1be0048253074a))) (q (q (w 0x291c01b89ef19fe 0x46a039c01d00aa 0x23bc1d7818b0aa2 0x393c6ce8df1125a) (w 0x24204840f1292 0x76c5b9836880eb 0x24b46c283af0786 0x1b2c72780330236)) (q (w 0x158c01186f90d9a 0x1e546d488d90676 0x4e4514847b05c2 0x1401885851852) (w 0xe9c129835900ea 0x2974004801d00e6 0x742138909003a 0xeb403181888047)))) (q (q (q (w 0xe943ca881d02b2 0x60c06b40338012 0xcc42082e11746 0x297423d81c704be) (w 0x30a409c8a2901d2 0xcdc0d782988067 0x7b40e388d904be 0x3a452e803308f6)) (q (w 0x1bc01e892714da 0x8c4f783a500ba 0xc451485851852 0x240028253003a) (w 0x28a403885848047 0x8c00e80310067 0xdaa011c009000a 0x207407c822f076a))) (q (q (w 0xbc41d6853d1786 0x6c4006894911b2 0x11ec1be874f148e 0x3201ec0091452) (w 0x2364523800d8012 0x4e401e81ed03e2 0x29744938a39120e 0x1bc02e8a6d01d2)) (q (w 0xc451489ef04a6 0xdf41c88389071a 0x2402a80050046 0x1400e89d8800b) (w 0x242ea815c800b 0xc65468d748047 0x7a446c86311291 0x241b2405d83f6))))) (q (q (q (q (w 0x1c6004836880df 0x492039c00906d5 0x2408a40758012 0x1f6004812680f3) (w 0x3ca03fc0090491 0x240a340818012 0x21600483e88107 0x101a043c00907dd)) (q (w 0x24003408d8012 0x24e004817e800f 0x106204ac0090321 0x2417d40978012) (w 0x27e00484f0813b 0x15e2051c0090a7d 0x2402940ad8012 0x2be004824a80a7))) (q (q (w 0x47a058c009095d 0x240e040bb8012 0xb6004802c817f 0xe92060c0090751) (w 0x2412840c58012 0x32e00482628193 0xe2028c00900a1 0x2406140398012)) (q (w 0x22600480888187 0x1ba004c00900ad 0x745234057817e 0x10402c844880df) (w 0x4a2020c0bf0432 0x32a02cc07900fa 0x1ca03cc0810672 0x1f6094807d0192)))) (q (q (q (w 0x1f202bc07500ad 0x31402b407d8146 0xf841e887d280af 0x28e162831c8103) (w 0x3a064c4870251 0x7452940cf88b6 0x2fc13f803a81a3 0xee19c80c50432)) (q (w 0x2403882d904b5 0x260028075037a 0x20c21e82c71c6d 0x33c0d24071800a) (w 0x16a067c0b1015e 0x1574067405b8742 0x2402067c0050546 0x74069c9ef005a))) (q (q (w 0x35e00e8a6c81ab 0x1fe3c087ad00fd 0x2206cc0c11201 0x2605f85d50432) (w 0x34200bc463002d 0x48c02940d1800a 0x27e060809e80a7 0x37a060c75300dd)) (q (w 0x26b437d80cd021a 0x88c04d807b0676 0x1ee002855d0546 0x76204dc72d0c9d) (w 0x1416382df0286 0x143658c80819b 0x1bc067891c81b7 0x2404396842700be)))))) (q (q (q (q (q (w 0x25a067c055003a 0x36c37886f7051e 0x240405880d9002a 0x1bc04f80cd123a) (w 0x1cb421380bb00be 0x74067890100aa 0xabc4b1802080bf 0x24403a81290372)) (q (w 0x118c1c34091943e 0xa8c023807b1c9e 0x109c04d855d0042 0x247203dc72d0122) (w 0x291a048c5f90042 0x1ee0a7875300f6 0x1ec3a98091148d 0x17c02a872d084e))) (q (q (w 0x1794026407b803a 0x65c2ea80071de2 0x10ac3ee80a2800f 0x1c49383d912da) (w 0x55446c875f0ea2 0x1e5442f86031b52 0x1d4c1708a47100a 0xc21381e7081e)) (q (w 0x120c02a87170c4a 0x11ec0e3826b0272 0x161402f805b1852 0x34403d8a290cb2) (w 0x1412003c01d13b2 0x19640fc807705ea 0x7c00d404d88f6 0x7f40f78a470bfe)))) (q (q (q (w 0x18c733401b829e 0x1a2c282820d125a 0x1d4452385630676 0x236400d85d70ebe) (w 0x30a40038949009a 0x16c09c807b1452 0x161400e89d900be 0x109c00180d100aa)) (q (w 0x1c00e8a5c800f 0x7841138d56800f 0x44200dc69b0682 0x1f4065808b0072) (w 0x31419c82a300a2 0x2ac00e89ef1452 0x74063401f800e 0x1e200fc01f0073))) (q (q (w 0x4c1b6404d812a 0x207c40e85331646 0xbc429d85050942 0x4e42d2848f11b2) (w 0x1423d8a530cb2 0x183c29482b08027 0x9c437885119fa 0x210c422884110c2)) (q (w 0x82c4a485eb1502 0x189432c847b0026 0x170c0ed85a514a6 0x1345388a5d000a) (w 0x24c51c8057124e 0x27bc4ec8a6d018a 0xc003801d01a6 0x5a009c01f0072))))) (q (q (q (q (w 0xa8c2ae8e4f0bea 0x1c4f7804d0042 0xdb428682b0802f 0x11ec32c8b231746) (w 0x9b405b876c803f 0xac426288710802 0xfb425080fb0a56 0x7c3ca881d041e)) (q (w 0x236453280270a66 0x294c32c82f10262 0x7e0028a2908f6 0x205c283826b0289) (w 0x12845b787bf166a 0x7c40f884310d6 0x28e4483847b0a0a 0x5c51482f10cb2))) (q (q (w 0x249c52e81310c4a 0x6401d81db1572 0x291c0628093001a 0x34c4f789d914da) (w 0xc003801d14a6 0x13aa00bc0050026 0x1a842e280a90a6e 0x866a58340803f)) (q (w 0xe630b8c6b1259 0x29c20081770335 0xee57884c507c2 0xbc53183e100fd) (w 0x12a017c0290b8a 0xa400d834b10da 0xd0434d87171aae 0x104c05c82f28037)))) (q (q (q (w 0x390c13586c7061a 0x355c017801a8053 0x218445680270682 0x6e34d87170f42) (w 0xd0422c80390041 0x860028a2914a6 0xac0cd82451765 0x1e940f680a500da)) (q (w 0x10441a48360804f 0x25fc39880270076 0x7b400f84c50102 0xe42b9401f8f4a) (w 0x16f42f687f4804f 0x7c2b5872502f6 0x217c431802708b2 0x21ac0f0802110ce))) (q (q (w 0x23c31280290036 0x16401f808b14ba 0xabc55c8a3901f2 0x1b540018a29008e) (w 0x27645298a65002e 0x23640f68019029e 0x10449380d3001a 0x27bc0628013148e)) (q (w 0x6e002801d000e 0x56c40f80bd0079 0x1a6c38b847b075a 0x3a2c24781ed14a6) (w 0x236403b853d0daa 0x15b4580401f800a 0x4e400f8a5c8043 0x6c2478a39120e)))))))) (q (q (q (q (q (w 0x3400c8041124e 0x27bc4ec8a47018a 0x4c00b801d01a6 0xb2c0324007800e) (w 0x36003826706f2 0x4e02980c100d5 0x35200bc0bf0049 0x1492009c013084e)) (q (w 0x1b0425286f70132 0x1b2c4a680b5010a 0xb4027835b1b3a 0x2bc00785f5054a) (w 0x30b400280070162 0x745148a6d0176 0x1024050400f8026 0x3c033401b8d86))) (q (q (w 0x82c7538082801f 0x2b44e5401f8c62 0x9e0038005004b 0x742014c00f0bae) (w 0x18c10a833d0086 0xe340fa815911b2 0x2fc02e80750272 0xa9c52e402b800e)) (q (w 0x25240158795005f 0xe3405f8017008a 0xa9c42f4017800e 0x1a9c11d8a5d1bee) (w 0x140038a530e2e 0x150432d8ca28057 0x1c24696827b0a06 0x215c27e858f0c1e)))) (q (q (q (w 0x1fb43f888610ee2 0x29942f5802b00c2 0x20f40078139071a 0x140038a530e2e) (w 0xac00f89488057 0x206440d875d0b86 0x15840d68401116e 0x236407d896d00c6)) (q (w 0x1a4301815502b2 0x7c409c838d03ea 0x3c4f78017124e 0x17ac0174017800e) (w 0xeda00fc007071a 0x189400682c50d4e 0x1c5c00f8a5d0cb6 0x2a34591800114e2))) (q (q (w 0x5c3cb879510c2 0xc1c681390052 0x294c532800f004e 0x29b44ec8005000e) (w 0x7400780270016 0x28a2000c01d148e 0x60008003803a 0x71443f81790f15)) (q (w 0x255466485810d92 0x1fc443787a918ce 0x297432d8d110fde 0x294c532830f0612) (w 0x14003840f0272 0x10ac21688048017 0x57c4a4840f0016 0x29c41ec804703b6))))) (q (q (q (q (w 0x2e00389270246 0x26c404e808d0191 0x1b2c0e581cd0392 0x17e4562892d1b3a) (w 0x21c6ce400d808e 0x6e47278ac5125a 0x397c2168794802f 0x2c207801701f2)) (q (w 0x2764091800d1292 0xcfc0118585003a 0x40af800f029e 0x2e06b8007084e) (w 0x10dc37b82db00e5 0x1b2c0388111086a 0x393c562892d1b3a 0x36023855d0372))) (q (q (w 0x2a34018801b1a21 0x3407c80490f2a 0x297446c865b04ce 0x27bc09c872d0442) (w 0x27645298ab90032 0x2ac2c28047003a 0x57c300800f0016 0xc00280070002)) (q (w 0x1c01989d88003 0x2e00e848f0007 0xc42006c0010026 0x1914402823b0482) (w 0x103c49383d90856 0x84c3398315027e 0x29c446c894903b6 0xd45328a5313b2)))) (q (q (q (w 0x13c0088c2d002a 0x1c0af80bb0162 0x161400e8901000a 0x1aa007c00d0002) (w 0x10a447c4011805a 0x167409788951646 0x14003867302be 0x44475858501a6)) (q (w 0x3c00280c30112 0x2006c00d0002 0x606b800d0016 0x2e002866d000d) (w 0x740028a9114e1 0x1d4400080370daa 0x3e06a800d8002 0x14003802500dd))) (q (q (w 0x4400e80b28023 0x1da2008c00f0002 0x8ec07680610042 0x1f0c228888f1952) (w 0x27643ca8799151a 0x4cc01f83190092 0x2ae407c805911b2 0x2c02382af0442)) (q (w 0x294c532815f0c02 0x28e400489271426 0x53c008800d13de 0x7400086d5001e) (w 0x740018005000e 0x1e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h106 h108 h122 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742546 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z806,Z4088,Z806,Z806⟩,Z1546,Z2435⟩,⟨⟨Z172,Z3821,Z172,Z172⟩,Z1014,Z1782,Z2689⟩,⟨⟨Z470,(R Z3937 u124 124),Z470,Z470⟩,(R u85 Z1170 85),Z1958,(R u57 Z2918 57)⟩,⟨⟨Z647,Z4010,Z647,Z647⟩,Z1396,Z2175,Z3347⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,(R Z4107 u115 115),Z823,Z823⟩,(R u127 Z1595 127),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,Z1040,Z1843,Z2767⟩,⟨⟨Z502,Z3955,Z502,Z502⟩,Z1213,(R u101 Z1999 101),(R u64 Z3071 64)⟩,⟨⟨Z697,Z4029,Z697,Z697⟩,Z1413,Z2233,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z899,Z4135,Z899,Z899⟩,(R Z1654 u128 128),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z332,Z3899,Z332,Z332⟩,(R u21 Z1078 21),(R u37 Z1878 37),Z2804⟩,⟨⟨Z532,Z3973,Z532,Z532⟩,Z1231,Z2034,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z740,Z4048,Z740,Z740⟩,(R u85 Z1475 85),Z2344,Z3510⟩⟩,⟨⟨⟨Z139,Z3776,Z139,Z139⟩,⟨Z941,Z4154,Z941,Z941⟩,(R Z1737 u42 42),Z2654⟩,⟨⟨Z403,Z3920,Z403,Z403⟩,(R u85 Z1112 85),(R u37 Z1909 37),(R u64 Z2879 64)⟩,⟨⟨Z596,Z3991,Z596,Z596⟩,Z1331,Z2056,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨Z780,Z4067,Z780,Z780⟩,Z1520,(R u106 Z2374 106),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,Z4092,Z810,Z810⟩,Z1553,(R u64 Z2445 64)⟩,⟨⟨Z176,Z3830,Z176,Z176⟩,Z1019,(R (R Z1812 u107 107) u115 115),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R Z481 u42 42),Z3942,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1187,(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨Z656,Z4014,Z656,Z656⟩,Z1400,Z2185,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z830,(R Z4111 u124 124),Z830,Z830⟩,(R u64 Z1615 64),Z2541⟩,⟨⟨Z262,Z3872,Z262,Z262⟩,(R u85 Z1060 85),Z1854,Z2776⟩,⟨⟨Z506,Z3959,Z506,Z506⟩,Z1217,Z2016,(R u57 Z3124 57)⟩,⟨⟨Z705,(R Z4034 u91 91),Z705,Z705⟩,Z1434,Z2243,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z904,Z4139,Z904,Z904⟩,(R Z1658 u128 128),Z2613⟩,⟨⟨Z336,Z3904,Z336,Z336⟩,(R u21 Z1083 21),(R u101 Z1890 101),(R Z2830 u63 63)⟩,⟨⟨(R (R Z562 u91 91) u107 107),(R Z3978 u124 124),(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,(R u57 Z1248 57),Z2044,(R u64 Z3275 64)⟩,⟨⟨Z753,(R Z4053 u91 91),Z753,Z753⟩,Z1500,Z2358,Z3517⟩⟩,⟨⟨⟨Z149,Z3784,Z149,Z149⟩,⟨Z946,Z4158,Z946,Z946⟩,(R u106 Z1753 106),Z2658⟩,⟨⟨(R u1 Z408 1),(R Z3924 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u37 Z1913 37),Z2889⟩,⟨⟨Z608,(R Z3997 u107 107),Z608,Z608⟩,(R (R Z1339 u89 89) u122 122),Z2061,Z3321⟩,⟨⟨Z784,(R Z4072 u115 115),Z784,Z784⟩,Z1532,Z2387,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z815,Z4096,Z815,Z815⟩,Z1565,Z2463⟩,⟨⟨Z180,Z3841,Z180,Z180⟩,Z1029,Z1819,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z491,Z3946,Z491,Z491⟩,Z1194,Z1983,(R u57 Z2947 57)⟩,⟨⟨(R Z668 u69 69),Z4020,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1404,(R Z2194 u59 59),Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4126 u107 107) u115 115),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1635,Z2567⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,(R u85 Z1065 85),Z1863,Z2792⟩,⟨⟨Z518,Z3964,Z518,Z518⟩,Z1222,Z2023,(R u64 Z3161 64)⟩,⟨⟨Z716,Z4038,Z716,Z716⟩,(R (R Z1445 u91 91) u124 124),Z2299,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z4144,Z923,Z923⟩,(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59)⟩,⟨⟨Z354,Z3909,Z354,Z354⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u127 Z2852 127)⟩,⟨⟨Z586,Z3983,Z586,Z586⟩,Z1305,Z2048,(R u64 Z3279 64)⟩,⟨⟨Z771,(R (R Z4058 u91 91) u115 115),Z771,Z771⟩,Z1510,(R u106 Z2366 106),Z3524⟩⟩,⟨⟨⟨Z156,Z3791,Z156,Z156⟩,⟨Z959,(R Z4165 u124 124),Z959,Z959⟩,(R u106 Z1758 106),Z2662⟩,⟨⟨(R u65 Z434 65),Z3928,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1145 21),(R u101 Z1934 101),(R Z2906 u128 128)⟩,⟨⟨(R Z616 u108 108),Z4001,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1358,(R u106 Z2161 106),Z3327⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,Z1538,(R u127 Z2411 127),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z819,Z4100,Z819,Z819⟩,(R u127 Z1583 127),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z185,Z3861,Z185,Z185⟩,Z1036,Z1839,Z2753⟩,⟨⟨(R u106 Z498 106),(R Z3951 u107 107),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1201,(R u101 Z1988 101),(R u57 Z2953 57)⟩,⟨⟨Z677,Z4025,Z677,Z677⟩,Z1408,Z2229,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R (R Z4130 u107 107) u124 124),Z894,Z894⟩,Z1643,Z2586⟩,⟨⟨Z308,Z3892,Z308,Z308⟩,(R u85 Z1073 85),(R Z1868 u108 108),Z2796⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,Z1226,Z2028,Z3183⟩,⟨⟨Z720,(R Z4043 u115 115),Z720,Z720⟩,(R u21 Z1461 21),(R (R Z2325 u105 105) u125 125),Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,(R Z4149 u115 115),Z930,Z930⟩,Z1712,Z2650⟩,⟨⟨Z395,(R Z3915 u124 124),Z395,Z395⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u64 Z2867 64)⟩,⟨⟨Z590,Z3987,Z590,Z590⟩,Z1312,Z2052,(R u64 Z3283 64)⟩,⟨⟨Z775,(R (R Z4062 u91 91) u124 124),Z775,Z775⟩,Z1516,Z2370,Z3539⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,Z995,Z1771,Z2666⟩,⟨⟨Z459,(R Z3933 u115 115),Z459,Z459⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R Z2910 u128 128)⟩,⟨⟨Z621,Z4006,Z621,Z621⟩,(R Z1366 u59 59),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3338⟩,⟨⟨Z794,(R Z4084 u107 107),Z794,Z794⟩,Z1542,(R u127 Z2418 127),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z807,(R Z4089 u115 115),Z807,Z807⟩,Z1547,(R u64 Z2438 64)⟩,⟨⟨Z173,Z3823,Z173,Z173⟩,Z1015,Z1785,Z2692⟩,⟨⟨Z471,Z3938,Z471,Z471⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨⟨Z648,(R Z4011 u124 124),Z648,Z648⟩,Z1397,Z2179,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z824,Z4108,Z824,Z824⟩,(R u127 Z1599 127),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z190,Z3867,Z190,Z190⟩,Z1041,Z1844,Z2768⟩,⟨⟨(R u106 Z503 106),Z3956,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1214,(R u101 Z2000 101),(R Z3076 u59 59)⟩,⟨⟨Z698,Z4030,Z698,Z698⟩,Z1414,Z2240,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,Z4136,Z901,Z901⟩,(R Z1655 u128 128),(R Z2593 u122 122)⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,(R u21 Z1079 21),(R u37 Z1882 37),Z2806⟩,⟨⟨Z539,(R Z3974 u115 115),Z539,Z539⟩,(R u57 Z1239 57),Z2035,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z745,(R Z4050 u91 91),Z745,Z745⟩,(R u85 Z1481 85),Z2345,Z3512⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z943,Z4155,Z943,Z943⟩,(R u106 Z1749 106),Z2655⟩,⟨⟨Z404,Z3921,Z404,Z404⟩,Z1129,(R u37 Z1910 37),Z2882⟩,⟨⟨Z597,Z3992,Z597,Z597⟩,(R (R Z1336 u89 89) u122 122),Z2057,Z3317⟩,⟨⟨Z781,(R Z4069 u107 107),Z781,Z781⟩,Z1527,Z2379,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4093,Z811,Z811⟩,Z1554,(R u64 Z2447 64)⟩,⟨⟨Z177,Z3832,Z177,Z177⟩,Z1026,(R (R Z1815 u107 107) u115 115),Z2700⟩,⟨⟨(R Z484 u42 42),Z3943,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1190,(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨Z660,Z4017,Z660,Z660⟩,Z1401,Z2188,Z3401⟩⟩,⟨⟨⟨Z61,Z3663,Z61,Z61⟩,⟨(R u21 (R u1 Z836 1) 21),Z4112,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1627,Z2562⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,(R u85 Z1061 85),Z1856,Z2777⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,Z1218,Z2018,(R Z3129 u63 63)⟩,⟨⟨Z707,Z4035,Z707,Z707⟩,Z1437,Z2276,Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z906,(R Z4141 u115 115),Z906,Z906⟩,Z1659,(R Z2615 u59 59)⟩,⟨⟨(R Z348 u69 69),Z3905,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1891 101),(R u127 Z2840 127)⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z3979,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R u57 Z1251 57),Z2045,(R u64 Z3276 64)⟩,⟨⟨Z756,(R (R Z4055 u91 91) u107 107),Z756,Z756⟩,Z1503,Z2359,Z3519⟩⟩,⟨⟨⟨Z150,Z3786,Z150,Z150⟩,⟨Z954,Z4159,Z954,Z954⟩,Z1754,Z2659⟩,⟨⟨(R u1 Z411 1),Z3925,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1140 21),Z1931,Z2895⟩,⟨⟨(R Z613 u108 108),(R Z3998 u107 107),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1340 u122 122),(R u57 Z2076 57),Z3322⟩,⟨⟨Z787,Z4074,Z787,Z787⟩,Z1533,Z2389,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z816,(R Z4097 u124 124),Z816,Z816⟩,Z1570,Z2465⟩,⟨⟨Z181,Z3854,Z181,Z181⟩,Z1031,Z1822,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z492 106),Z3947,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1196,(R u101 Z1985 101),(R u57 Z2948 57)⟩,⟨⟨(R Z669 u69 69),Z4021,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1405,(R Z2195 u59 59),Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4127 u107 107),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1637,Z2579⟩,⟨⟨(R Z296 u69 69),Z3887,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R Z1865 u108 108),Z2793⟩,⟨⟨Z519,(R Z3965 u91 91),Z519,Z519⟩,Z1223,Z2024,(R u64 Z3162 64)⟩,⟨⟨Z717,(R Z4040 u107 107),Z717,Z717⟩,Z1447,(R u101 Z2304 101),Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,(R Z4145 u124 124),Z924,Z924⟩,(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨Z378,(R Z3911 u115 115),Z378,Z378⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R Z2855 u115 115)⟩,⟨⟨Z587,Z3984,Z587,Z587⟩,Z1309,Z2049,(R u64 Z3280 64)⟩,⟨⟨Z772,(R Z4059 u91 91),Z772,Z772⟩,Z1512,(R u106 Z2367 106),Z3525⟩⟩,⟨⟨⟨Z157,Z3792,Z157,Z157⟩,Z968,Z1761,Z2663⟩,⟨⟨(R u65 Z437 65),(R Z3930 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1154,(R u101 Z1936 101),(R Z2907 u128 128)⟩,⟨⟨(R Z617 u108 108),Z4002,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1363 u59 59),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3328⟩,⟨⟨Z791,Z4079,Z791,Z791⟩,Z1539,Z2412,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z820,(R Z4104 u107 107),Z820,Z820⟩,Z1587,(R Z2483 u108 108)⟩,⟨⟨Z186,Z3862,Z186,Z186⟩,Z1037,Z1840,Z2764⟩,⟨⟨Z499,Z3952,Z499,Z499⟩,Z1202,(R u101 Z1995 101),(R u57 Z2955 57)⟩,⟨⟨Z692,Z4026,Z692,Z692⟩,Z1409,Z2230,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z896,(R Z4131 u107 107),Z896,Z896⟩,Z1644,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z309,Z3895,Z309,Z309⟩,(R u85 (R Z1075 u69 69) 85),(R Z1869 u108 108),Z2797⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,Z1227,Z2029,Z3204⟩,⟨⟨Z721,Z4045,Z721,Z721⟩,(R u21 Z1462 21),Z2329,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,(R Z4150 u115 115),Z932,Z932⟩,Z1724,Z2651⟩,⟨⟨Z400,Z3916,Z400,Z400⟩,(R u85 Z1109 85),Z1905,(R u64 Z2868 64)⟩,⟨⟨Z591,Z3988,Z591,Z591⟩,Z1313,Z2053,(R u64 Z3284 64)⟩,⟨⟨Z777,(R Z4063 u91 91),Z777,Z777⟩,Z1517,Z2371,Z3546⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,Z1001,Z1773,Z2667⟩,⟨⟨Z460,Z3934,Z460,Z460⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R Z2911 u128 128)⟩,⟨⟨Z622,Z4007,Z622,Z622⟩,(R Z1367 u59 59),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3339⟩,⟨⟨Z795,Z4085,Z795,Z795⟩,Z1543,(R u127 Z2424 127),Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z4090 u115 115),Z808,Z808⟩,Z1550,(R u64 Z2441 64)⟩,⟨⟨Z174,Z3824,Z174,Z174⟩,Z1016,Z1788,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z473,Z3940,Z473,Z473⟩,Z1180,(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨Z650,(R Z4012 u124 124),Z650,Z650⟩,Z1398,Z2181,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z825,Z4109,Z825,Z825⟩,(R Z1600 u91 91),(R u57 Z2490 57)⟩,⟨⟨Z258,Z3868,Z258,Z258⟩,(R u21 Z1046 21),Z1847,Z2770⟩,⟨⟨(R u106 Z504 106),Z3957,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1215,Z2009,(R u57 Z3111 57)⟩,⟨⟨Z700,(R Z4031 u124 124),Z700,Z700⟩,Z1431,Z2241,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z902,Z4137,Z902,Z902⟩,(R Z1656 u128 128),Z2604⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),Z2812⟩,⟨⟨Z543,Z3976,Z543,Z543⟩,(R u57 Z1242 57),Z2042,(R u127 Z3257 127)⟩,⟨⟨Z747,(R Z4051 u91 91),Z747,Z747⟩,(R u85 Z1487 85),Z2349,Z3514⟩⟩,⟨⟨⟨Z146,Z3780,Z146,Z146⟩,⟨Z944,(R Z4156 u124 124),Z944,Z944⟩,Z1750,Z2656⟩,⟨⟨Z405,Z3922,Z405,Z405⟩,(R u21 Z1130 21),(R u37 Z1911 37),Z2886⟩,⟨⟨Z602,Z3993,Z602,Z602⟩,(R (R Z1337 u89 89) u122 122),Z2059,Z3318⟩,⟨⟨Z782,Z4070,Z782,Z782⟩,Z1529,Z2382,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z4094,Z812,Z812⟩,Z1558,(R u64 Z2454 64)⟩,⟨⟨Z178,Z3833,Z178,Z178⟩,Z1027,(R (R Z1817 u107 107) u115 115),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,Z1192,(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨(R Z665 u69 69),(R Z4018 u91 91),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1402,(R Z2191 u59 59),Z3407⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4124 u107 107),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1633,Z2563⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,(R u85 Z1062 85),Z1857,Z2790⟩,⟨⟨Z515,Z3962,Z515,Z515⟩,Z1219,Z2021,Z3158⟩,⟨⟨Z709,Z4036,Z709,Z709⟩,(R (R Z1442 u91 91) u124 124),(R u37 Z2287 37),Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z920,Z4142,Z920,Z920⟩,(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59)⟩,⟨⟨(R Z352 u69 69),Z3906,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1102,(R u101 Z1892 101),(R u127 Z2841 127)⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z3981,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,Z1288,Z2046,(R u64 Z3277 64)⟩,⟨⟨Z758,(R Z4056 u91 91),Z758,Z758⟩,Z1506,(R u106 Z2361 106),Z3521⟩⟩,⟨⟨⟨Z152,Z3787,Z152,Z152⟩,⟨Z956,(R Z4162 u124 124),Z956,Z956⟩,(R u106 Z1755 106),Z2660⟩,⟨⟨(R u1 Z415 1),Z3926,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1142 21),(R u101 Z1932 101),Z2898⟩,⟨⟨(R Z614 u108 108),Z3999,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1349,(R u57 Z2080 57),Z3323⟩,⟨⟨Z788,Z4075,Z788,Z788⟩,Z1536,Z2395,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z817,(R Z4098 u124 124),Z817,Z817⟩,(R Z1577 u63 63),Z2470⟩,⟨⟨Z182,Z3858,Z182,Z182⟩,Z1034,Z1829,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u106 Z495 106),Z3948,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1199,(R u101 Z1986 101),(R u57 Z2950 57)⟩,⟨⟨(R Z670 u69 69),Z4022,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1406,(R Z2196 u59 59),Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4128 u107 107),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1638,Z2580⟩,⟨⟨(R Z298 u69 69),Z3888,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R Z1866 u108 108),Z2794⟩,⟨⟨Z520,Z3966,Z520,Z520⟩,Z1224,Z2026,(R u64 Z3173 64)⟩,⟨⟨Z718,Z4041,Z718,Z718⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4146,Z927,Z927⟩,(R u101 (R u65 Z1692 65) 101),Z2648⟩,⟨⟨Z379,Z3913,Z379,Z379⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z2859⟩,⟨⟨Z588,(R Z3985 u91 91),Z588,Z588⟩,Z1310,Z2050,(R u64 Z3281 64)⟩,⟨⟨Z773,(R Z4060 u91 91),Z773,Z773⟩,Z1513,(R u106 Z2368 106),Z3528⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,(R (R Z988 u91 91) u115 115),Z1765,Z2664⟩,⟨⟨(R u65 Z443 65),Z3931,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),(R u101 Z1937 101),Z2908⟩,⟨⟨Z618,(R Z4003 u115 115),Z618,Z618⟩,(R Z1364 u59 59),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3335⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,Z1540,(R u127 Z2416 127),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,Z4105,Z821,Z821⟩,(R u127 Z1588 127),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z187,Z3863,Z187,Z187⟩,Z1038,Z1841,Z2765⟩,⟨⟨(R u106 Z500 106),Z3953,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1205,(R u101 Z1996 101),(R u64 Z3069 64)⟩,⟨⟨Z694,(R Z4027 u115 115),Z694,Z694⟩,Z1410,Z2231,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z4133,Z897,Z897⟩,Z1646,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z323 u5 5),Z3896,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1076,(R Z1870 u108 108),Z2802⟩,⟨⟨Z528,(R Z3971 u107 107),Z528,Z528⟩,Z1228,Z2030,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z723,Z4046,Z723,Z723⟩,(R u21 Z1467 21),Z2339,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,(R (R Z4151 u115 115) u124 124),Z934,Z934⟩,Z1728,Z2652⟩,⟨⟨Z401,Z3918,Z401,Z401⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R u64 Z2870 64)⟩,⟨⟨Z592,Z3989,Z592,Z592⟩,Z1314,Z2054,(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨Z778,Z4065,Z778,Z778⟩,Z1518,(R u106 Z2372 106),Z3550⟩⟩,⟨⟨⟨Z162,Z3818,Z162,Z162⟩,Z1011,Z1774,Z2685⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R u57 Z2916 57)⟩,⟨⟨(R Z642 u5 5),Z4008,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1394,Z2171,Z3341⟩,⟨⟨Z796,Z4086,Z796,Z796⟩,Z1544,(R u127 Z2428 127),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z809,Z4091,Z809,Z809⟩,Z1551,(R u64 Z2443 64)⟩,⟨⟨Z175,Z3825,Z175,Z175⟩,Z1018,Z1798,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z476,Z3941,Z476,Z476⟩,Z1182,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z651,Z4013,Z651,Z651⟩,Z1399,Z2183,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z827,Z4110,Z827,Z827⟩,Z1606,Z2511⟩,⟨⟨Z261,Z3870,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),Z1851,Z2771⟩,⟨⟨(R u106 Z505 106),(R Z3958 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1216,Z2011,(R u57 Z3112 57)⟩,⟨⟨Z703,Z4032,Z703,Z703⟩,Z1432,Z2242,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z903,(R Z4138 u124 124),Z903,Z903⟩,(R Z1657 u128 128),Z2610⟩,⟨⟨Z335,(R Z3902 u91 91),Z335,Z335⟩,(R u21 Z1081 21),(R u101 Z1889 101),Z2813⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z3977,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R u57 Z1245 57),Z2043,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z749,(R Z4052 u91 91),Z749,Z749⟩,(R (R Z1496 u89 89) u125 125),(R u106 Z2356 106),Z3515⟩⟩,⟨⟨⟨Z148,Z3783,Z148,Z148⟩,⟨Z945,(R Z4157 u124 124),Z945,Z945⟩,(R u106 Z1752 106),Z2657⟩,⟨⟨Z406,Z3923,Z406,Z406⟩,(R u21 Z1131 21),(R u37 Z1912 37),Z2888⟩,⟨⟨Z603,Z3994,Z603,Z603⟩,(R (R Z1338 u89 89) u122 122),Z2060,Z3319⟩,⟨⟨Z783,Z4071,Z783,Z783⟩,Z1530,Z2383,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,Z4095,Z813,Z813⟩,Z1559,Z2457⟩,⟨⟨Z179,Z3835,Z179,Z179⟩,Z1028,Z1818,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u106 Z489 106),(R Z3945 u91 91),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1193,(R u37 Z1974 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z666 u69 69),Z4019,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1403,(R Z2193 u59 59),Z3408⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4125 u107 107),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1634,Z2565⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,(R u85 Z1064 85),Z1860,Z2791⟩,⟨⟨Z516,Z3963,Z516,Z516⟩,Z1221,Z2022,(R u64 Z3160 64)⟩,⟨⟨Z710,Z4037,Z710,Z710⟩,(R (R Z1444 u91 91) u124 124),(R u37 Z2291 37),Z3489⟩⟩,⟨⟨⟨Z113,Z3756,Z113,Z113⟩,⟨Z922,Z4143,Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59)⟩,⟨⟨Z353,(R Z3908 u107 107),Z353,Z353⟩,(R u85 Z1103 85),(R u101 Z1894 101),Z2842⟩,⟨⟨Z565,Z3982,Z565,Z565⟩,Z1302,Z2047,(R u64 Z3278 64)⟩,⟨⟨Z769,(R Z4057 u91 91),Z769,Z769⟩,Z1507,(R u106 Z2362 106),Z3522⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,⟨Z957,Z4163,Z957,Z957⟩,(R u106 Z1756 106),Z2661⟩,⟨⟨Z429,Z3927,Z429,Z429⟩,(R u21 Z1144 21),(R u101 Z1933 101),Z2901⟩,⟨⟨(R Z615 u108 108),Z4000,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1352,(R u57 Z2083 57),Z3325⟩,⟨⟨Z789,(R Z4076 u124 124),Z789,Z789⟩,Z1537,Z2400,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z818,Z4099,Z818,Z818⟩,Z1582,Z2476⟩,⟨⟨Z184,Z3859,Z184,Z184⟩,Z1035,Z1831,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z3949,Z497,Z497⟩,Z1200,(R u101 Z1987 101),(R u57 Z2951 57)⟩,⟨⟨Z671,(R Z4024 u107 107),Z671,Z671⟩,Z1407,Z2228,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R Z4129 u107 107),Z883,Z883⟩,Z1640,Z2583⟩,⟨⟨Z305,Z3891,Z305,Z305⟩,(R u85 Z1069 85),Z1867,Z2795⟩,⟨⟨Z521,Z3967,Z521,Z521⟩,Z1225,Z2027,(R u64 Z3174 64)⟩,⟨⟨Z719,Z4042,Z719,Z719⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,(R Z4148 u115 115),Z929,Z929⟩,(R u101 (R u65 Z1698 65) 101),Z2649⟩,⟨⟨Z391,Z3914,Z391,Z391⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u64 Z2861 64)⟩,⟨⟨Z589,(R Z3986 u91 91),Z589,Z589⟩,Z1311,Z2051,(R u64 Z3282 64)⟩,⟨⟨Z774,(R Z4061 u91 91),Z774,Z774⟩,Z1514,Z2369,Z3534⟩⟩,⟨⟨⟨Z159,Z3811,Z159,Z159⟩,Z989,Z1770,Z2665⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3932,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1158 85),(R u101 Z1938 101),(R Z2909 u128 128)⟩,⟨⟨Z619,(R Z4004 u115 115),Z619,Z619⟩,(R Z1365 u59 59),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3337⟩,⟨⟨Z793,(R Z4083 u107 107),Z793,Z793⟩,Z1541,Z2417,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,Z4106,Z822,Z822⟩,(R u127 Z1589 127),(R Z2485 u128 128)⟩,⟨⟨Z188,Z3864,Z188,Z188⟩,Z1039,Z1842,Z2766⟩,⟨⟨(R u106 Z501 106),(R Z3954 u115 115),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1206,(R u101 Z1998 101),(R u64 Z3070 64)⟩,⟨⟨Z695,Z4028,Z695,Z695⟩,Z1412,Z2232,Z3447⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨Z898,(R Z4134 u115 115),Z898,Z898⟩,Z1653,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,(R u21 Z1077 21),(R u37 Z1874 37),Z2803⟩,⟨⟨Z531,Z3972,Z531,Z531⟩,Z1229,Z2031,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z724,(R Z4047 u124 124),Z724,Z724⟩,Z1470,Z2343,Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R Z4152 u115 115),Z936,Z936⟩,(R Z1734 u42 42),Z2653⟩,⟨⟨Z402,Z3919,Z402,Z402⟩,(R u85 Z1111 85),(R u37 Z1908 37),(R u64 Z2874 64)⟩,⟨⟨Z593,Z3990,Z593,Z593⟩,Z1326,Z2055,(R u64 (R Z3287 u63 63) 64)⟩,⟨⟨Z779,Z4066,Z779,Z779⟩,Z1519,(R u106 Z2373 106),Z3563⟩⟩,⟨⟨⟨Z164,Z3820,Z164,Z164⟩,Z1013,Z1775,Z2686⟩,⟨⟨Z465,Z3936,Z465,Z465⟩,(R u85 Z1169 85),Z1957,(R u57 Z2917 57)⟩,⟨⟨Z645,Z4009,Z645,Z645⟩,Z1395,Z2172,Z3345⟩,⟨⟨Z805,Z4087,Z805,Z805⟩,Z1545,(R Z2430 u107 107),Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
