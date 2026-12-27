import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2703291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (lf 1368227) (lf 14027432133) (lf 68727060930661)) (node (node (lf 110512261111943) (lf 10469965852) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 102762974726248130400632852) (lf 8389566565)) (node (node (lf 117108257235091) (lf 11275321384) (lf 117108257235091) (lf 117108257235091)) (lf 8120606745) (lf 51132995575837) (lf 3522841)) (node (node (lf 981886983818403986) (lf 16107044950) (lf 981886983818403986) (lf 981886983818403986)) (lf 46734143692805) (lf 8302034753247350751392) (lf 3473749))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 7449731087) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 131951999451166) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 12617969311018801217558) (lf 14020088513050675347516)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 139103322218653) (lf 3375401)) (node (node (lf 8117414157133615890572) (lf 15301804132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 47834058006599) (lf 129757943210180) (lf 3440993))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 62128917192781) (lf 1974385)) (node (node (lf 82209907429036952849055752) (lf 1335382) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91882494582086001678942224) (lf 53332287332377) (lf 1720444884832075838)) (node (node (lf 1253401) (lf 983107) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 69825364451415) (lf 3227961)) (node (node (lf 2214846493) (lf 16107110512) (lf 2214846493) (lf 2214846493)) (lf 99135754527523827993837576) (lf 57731273498697) (lf 3178861))) (node (node (node (lf 11208417415) (lf 10201579544) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 123709085556881) (lf 9445818464106941382832)) (node (node (lf 84672462880915) (lf 1032227) (lf 84672462880915) (lf 84672462880915)) (lf 33538661720085) (lf 14967087323) (lf 3326211)) (node (node (lf 972861642219094152) (lf 13422805064) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228358177) (lf 12986944728738600452128) (lf 3424585)) (node (lf 88521357598865) (lf 1679555) (lf 132506789388489) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (lf 55528894341157) (lf 13758931085) (lf 68727060930605)) (node (node (lf 110511187370117) (lf 92369580261406) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 121510330671253) (lf 7852564533)) (node (node (lf 86321931657349) (lf 116560312827956) (lf 86321931657349) (lf 86321931657349)) (lf 8120508441) (lf 105181121531399715726917660) (lf 3375389)) (node (node (lf 51129505521685) (lf 125359358771296) (lf 51129505521685) (lf 51129505521685)) (lf 97926681079912863791333380) (lf 9445746396616225063072) (lf 3408215))) (node (node (node (lf 1409392645) (lf 9664380944) (lf 1409392645) (lf 1409392645)) (lf 11745435815) (lf 14966972615) (lf 1957999)) (node (node (lf 43432789811215) (lf 11274616867) (lf 43432789811215) (lf 43432789811215)) (lf 16040583343) (lf 53332287348821) (lf 141304224653501)) (node (node (lf 47830836371475) (lf 1597526) (lf 47830836371475) (lf 47830836371475)) (lf 4094074925) (lf 8265136760400524181660) (lf 3326251)) (node (node (lf 86441664369572614550798350) (lf 1925222) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 56629748359175) (lf 61029942616135) (lf 3539297))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 7674566190327676371080) (lf 15302156388) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 123709622493385) (lf 141304224686305)) (node (node (lf 88520954929301) (lf 1032259) (lf 88520954929301) (lf 88520954929301)) (lf 851282596235411612) (lf 69825364418591) (lf 3375425)) (node (node (lf 53328528793617) (lf 1032312) (lf 53328528793617) (lf 53328528793617)) (lf 119310502109321) (lf 62129454243881) (lf 3244399))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 132506252353681) (lf 958547)) (node (node (lf 46731190509587) (lf 13087604776) (lf 46731190509587) (lf 46731190509587)) (lf 12617949332) (lf 68725987057755) (lf 3547567)) (node (node (lf 17044376608787) (lf 14227914836) (lf 17044376608787) (lf 17044376608787)) (lf 1441185969645944864) (lf 141302345490649) (lf 3195211)) (node (lf 123705863938201) (lf 1794255) (lf 131957033566408) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 5436465223) (lf 110016824881924623630630988)) (node (node (lf 110512261177481) (lf 109961766567966) (lf 110512261177481) (lf 110512261177481)) (lf 3288719375) (lf 120960574849172) (lf 1693419988130267224)) (node (node (lf 117108257235077) (lf 12080431156) (lf 117108257235077) (lf 117108257235077)) (lf 4094124083) (lf 123709890977949) (lf 3440927)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 117111478853765) (lf 59930162520133) (lf 3539287))) (node (node (node (lf 9463472261) (lf 15771762704) (lf 9463472261) (lf 9463472261)) (lf 783718705347707014) (lf 8781650092566125265038) (lf 69826572574799)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 7583703087) (lf 53332287348809) (lf 140754468831420)) (node (node (lf 87421443301523) (lf 15302418532) (lf 87421443301523) (lf 87421443301523)) (lf 8389107757) (lf 1826911) (lf 3244337)) (node (node (lf 87421577519247) (lf 1032294) (lf 87421577519247) (lf 87421577519247)) (lf 113812943986823) (lf 61029808136231) (lf 3424613))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 1044928033423917192) (lf 132505178595529) (lf 13577312604388730732592)) (node (node (lf 7674638256168252833928) (lf 1335403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026328720) (lf 123159866671304) (lf 3162371)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 8523341871) (lf 123710025097375) (lf 3506497)) (node (lf 53328528777233) (lf 8560226109437932765320) (lf 66528037642341) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 3020201997) (lf 5839167571) (lf 811091)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 1564839) (lf 68725718605853) (lf 3178773)) (node (node (lf 10404369013426366930962) (lf 14228062292) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 680003) (lf 123709890961569) (lf 3342667)) (node (lf 1008894837821505688) (lf 1053962173398220994) (lf 1925227) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 86871082516496) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 6375989319) (lf 139104396091621)) (node (node (lf 42333143965709) (lf 125354929586206) (lf 42333143965709) (lf 42333143965709)) (lf 7449600047) (lf 47834326425623) (lf 8523833435)) (node (node (lf 117110136348821) (lf 12080578612) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 139103322218709) (lf 3211559)) (node (node (lf 6936696433977169445004) (lf 15301656676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8412634141899923931268) (lf 107598678058756990325784612) (lf 3211615))) (node (node (node (lf 10000375941) (lf 9664708624) (lf 10000375941) (lf 10000375941)) (lf 2751782921) (lf 44535523123217) (lf 110620845065368920025317422)) (node (node (lf 927837191354318991) (lf 13423108168) (lf 927837191354318991) (lf 927837191354318991)) (lf 7583703085) (lf 48934106505241) (lf 69827243663455)) (node (node (lf 10268893319) (lf 1597547) (lf 10268893319) (lf 10268893319)) (lf 68723570745373) (lf 69825498701911) (lf 3375413)) (node (node (lf 8191210140627843072142) (lf 16912449643) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1646665) (lf 13208364209916567142438) (lf 3408231))) (node (node (node (lf 10134560903) (lf 15771828248) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 132505178595473) (lf 141303419117745)) (node (node (lf 3422724115) (lf 983075) (lf 3422724115) (lf 3422724115)) (lf 3557187621) (lf 1794139) (lf 3252619)) (node (node (lf 119307817394313) (lf 15772221512) (lf 119307817394313) (lf 119307817394313)) (lf 12819226783) (lf 122610177917086) (lf 3227973)) (node (lf 6509830161) (lf 647245) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 10469818396) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 51133264076869) (lf 8389599349)) (node (node (lf 46732801122309) (lf 15771959336) (lf 46732801122309) (lf 46732801122309)) (lf 434201) (lf 68725987057741) (lf 3277079)) (node (node (lf 102814874558611) (lf 15301640278) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 123709622460577) (lf 3293521)) (node (lf 319523) (lf 6241755205) (lf 1007723) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 1351717) (lf 14832771277) (lf 62129722662989)) (node (node (lf 84122371432581) (lf 138548935098396) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 102762974708232082422267924) (lf 8389566549)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 335897) (lf 68725718556701) (lf 3277083)) (node (node (lf 1286173) (lf 983126) (lf 1286173) (lf 1286173)) (lf 55530236715013) (lf 9445746397716005191840) (lf 3490133))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (lf 8412526040113556504708) (lf 100949364644900102929432590) (lf 8855504637150434525356)) (node (node (lf 918828892453707908) (lf 10604183582) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 12617996333166656798742) (lf 14020088513050675216444)) (node (node (lf 47830433718291) (lf 14227767363) (lf 47830433718291) (lf 47830433718291)) (lf 8389107771) (lf 139103053717709) (lf 3195179)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 56630151028807) (lf 129757943210148) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289447) (lf 62128917192777) (lf 62129856946281)) (node (node (lf 97317584773263) (lf 15033172003) (lf 97317584773263) (lf 97317584773263)) (lf 97318524493969) (lf 66526426865737) (lf 1720444884831944766)) (node (node (lf 18143619768341) (lf 1597560) (lf 18143619768341) (lf 18143619768341)) (lf 139100905971885) (lf 52232909938719) (lf 3309881)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 99135754527527676485877768) (lf 57731273498665) (lf 3195245))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 1335422) (lf 1220629) (lf 1220629)) (lf 93091568025196665124454420) (lf 122060556427418) (lf 3350935)) (node (node (lf 972865490711134344) (lf 14227783764) (lf 972865490711134344) (lf 972865490711134344)) (lf 516145) (lf 12986944728738332016672) (lf 3457353)) (node (lf 123705863954585) (lf 1794253) (lf 132506789388457) (lf 3506547)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404677) (lf 15906611405) (lf 62129722466349)) (node (node (lf 110512261111941) (lf 98966650126366) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 120960776315076) (lf 7852433461)) (node (node (lf 99516339658901) (lf 12080300084) (lf 99516339658901) (lf 99516339658901)) (lf 1405189057927249944) (lf 105181121517887267174711324) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 15033221216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 97926681115943859833552900) (lf 6913040483) (lf 3424599))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 16040714439) (lf 69826572574823)) (node (node (lf 87420906365063) (lf 11275624488) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 48934106603593) (lf 141304224522429)) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (lf 4094074909) (lf 9298167940976811344028) (lf 3391789)) (node (node (lf 86441664369572614550765582) (lf 16107044966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 56630687948871) (lf 61029942616103) (lf 3309923))) (node (node (node (lf 2617319431) (lf 109961363914776) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 101553310987325458780586000) (lf 13577312605488510992464)) (node (node (lf 7674638247921714299016) (lf 835619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 123709622493337) (lf 17249042672)) (node (node (lf 84122774184073) (lf 1597566) (lf 84122774184073) (lf 84122774184073)) (lf 1135011022429847708) (lf 69825364353055) (lf 3408193)) (node (node (lf 6509830175) (lf 16912466044) (lf 6509830175) (lf 6509830175)) (lf 128107668906121) (lf 66527500755017) (lf 3260783))) (node (node (node (lf 40133852209159) (lf 10469531676) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 8855446076609906966728) (lf 1007715)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 12148048020) (lf 53332555816989) (lf 3383707)) (node (node (lf 32437673631771) (lf 14227955796) (lf 32437673631771) (lf 32437673631771)) (lf 1597507) (lf 141302345490593) (lf 3244363)) (node (lf 123705863938193) (lf 1925327) (lf 131957033566376) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 110512261243017) (lf 116558836432926) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 990910679573102740) (lf 8523849851)) (node (node (lf 117110136316053) (lf 12080472116) (lf 117110136316053) (lf 117110136316053)) (lf 4228341811) (lf 139103053766869) (lf 3522847)) (node (node (lf 103914386186381) (lf 15033368672) (lf 103914386186381) (lf 103914386186381)) (lf 125907571875973) (lf 59930430971973) (lf 3178845))) (node (node (node (lf 10000343173) (lf 131951059927056) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 1712209) (lf 69826572574767)) (node (node (lf 113811198713999) (lf 1335363) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 66526963769431) (lf 140754468700348)) (node (node (lf 10268893331) (lf 835651) (lf 10268893331) (lf 10268893331)) (lf 8389107741) (lf 53332690034775) (lf 3195187)) (node (node (lf 7010483411371519295630) (lf 16108052592) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 113263121064130) (lf 13208364209916567371846) (lf 3457381))) (node (node (node (lf 4764917767) (lf 125354526933016) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 114912858284177) (lf 141303419347177)) (node (node (lf 1204243) (lf 1925283) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 123159866671256) (lf 3187075)) (node (node (lf 88520954912905) (lf 125357748158536) (lf 88520954912905) (lf 88520954912905)) (lf 8523341855) (lf 123160269373646) (lf 3522881)) (node (lf 6509830173) (lf 8560262138234951729288) (lf 62129454227529) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 10469687324) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 6107619411) (lf 811059)) (node (node (lf 29139004465157) (lf 125355600674856) (lf 29139004465157) (lf 29139004465157)) (lf 1368215) (lf 53332555767885) (lf 3326229)) (node (node (lf 87421711769747) (lf 138552693194836) (lf 87421711769747) (lf 87421711769747)) (lf 811075) (lf 123709890896033) (lf 3359055)) (node (lf 1008894837821505680) (lf 5436448837) (lf 893035) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 7449731143) (lf 132507057823917)) (node (node (lf 86321394720901) (lf 10604036126) (lf 86321394720901) (lf 86321394720901)) (lf 7449468943) (lf 52232641372183) (lf 8523833403)) (node (node (lf 117110136283269) (lf 138550545711156) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 123709890928797) (lf 3227943)) (node (node (lf 8117288054694580748428) (lf 15301697636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8412670170696942895236) (lf 107598678076773038304034852) (lf 3318163))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 3288670217) (lf 62128917192783) (lf 110621361578709332567638062)) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 66526426882073) (lf 69827243663423)) (node (node (lf 10671546515) (lf 1925315) (lf 10671546515) (lf 10671546515)) (lf 103916399665309) (lf 53332690001951) (lf 3391797)) (node (node (lf 8191210140077751713934) (lf 16913358972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535120453701) (lf 1908841) (lf 3424615))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 123709085556937) (lf 9445818464107210014928)) (node (node (lf 3422740499) (lf 1335416) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 6376104027) (lf 3260675)) (node (node (lf 720660063086346376) (lf 131954818023496) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015844126878) (lf 1843297) (lf 3211591)) (node (lf 88521357631641) (lf 745549) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 110510650499207) (lf 10469859356) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 51132995510293) (lf 8121131109)) (node (node (lf 83417800140907063963435012) (lf 131952670539816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 991285) (lf 53332555702301) (lf 3293463)) (node (node (lf 102815008776339) (lf 835670) (lf 102815008776339) (lf 102815008776339)) (lf 46734412161093) (lf 141302345441441) (lf 3375445)) (node (lf 417827) (lf 7315497029) (lf 1941739) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (lf 55528357437477) (lf 15906513101) (lf 62129722662957)) (node (node (lf 110510650499205) (lf 10470015004) (lf 110510650499205) (lf 110510650499205)) (lf 12684992653) (lf 102762974726246480931749908) (lf 8389566517)) (node (node (lf 117108525670547) (lf 13087703092) (lf 117108525670547) (lf 117108525670547)) (lf 991273) (lf 68725718491165) (lf 3293467)) (node (node (lf 51129237069845) (lf 16912449622) (lf 51129237069845) (lf 51129237069845)) (lf 55531042086981) (lf 9445746397716005126304) (lf 3539285))) (node (node (node (lf 2483101701) (lf 109960827043856) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 17043571204103) (lf 138549069316126) (lf 17043571204103) (lf 17043571204103)) (lf 16040452263) (lf 12617996332616565440534) (lf 14020088513050138345532)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 139103053717661) (lf 3244331)) (node (node (lf 52229017165847) (lf 15301853284) (lf 52229017165847) (lf 52229017165847)) (lf 56630687899719) (lf 127558718357668) (lf 3490145))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 53331750363153) (lf 62129856946257)) (node (node (lf 114910844690577) (lf 15033720928) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849705) (lf 66526963769417) (lf 1720444884026638398)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 139100905971869) (lf 69825364418639) (lf 3391803)) (node (node (lf 2214846489) (lf 16107159664) (lf 2214846489) (lf 2214846489)) (lf 99135754527527676485861384) (lf 66528037642343) (lf 3309933))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 123709085524113) (lf 1007733)) (node (node (lf 46730922074131) (lf 98967321215016) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 1810525) (lf 3416479)) (node (node (lf 972865490711117960) (lf 123159530176596) (lf 972865490711117960) (lf 972865490711117960)) (lf 516129) (lf 12986944727638820388896) (lf 3490121)) (node (lf 123705863954577) (lf 1925325) (lf 128108474212521) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 15906480269) (lf 68726792429645)) (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 120960776315028) (lf 8121131097)) (node (node (lf 117108525703317) (lf 123157382692916) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 123709890978005) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 15033262176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3473751))) (node (node (node (lf 4630683653) (lf 125353990062096) (lf 4630683653) (lf 4630683653)) (lf 11342766215) (lf 13893165199) (lf 62129856897103)) (node (node (lf 113809185431687) (lf 12080021539) (lf 113809185431687) (lf 113809185431687)) (lf 3288719401) (lf 66526426882133) (lf 139104127525053)) (node (node (lf 10256524826167014998022) (lf 15033983072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8389107765) (lf 9298167940976811278492) (lf 3522861)) (node (node (lf 105014166282395) (lf 983142) (lf 105014166282395) (lf 105014166282395)) (lf 56630687883271) (lf 57731273252903) (lf 3375461))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (lf 1044931881915957412) (lf 101553901283135817486237712) (lf 13577312605488510992432)) (node (node (lf 7674638256168252850316) (lf 1335398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 119311307448473) (lf 17249042656)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 105785658228184424664121374) (lf 3440961)) (node (lf 2214830105) (lf 8560262142083443769540) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 13087506460) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 8855378520966094717072) (lf 1007699)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 68725718605909) (lf 3293449)) (node (node (lf 50029859676187) (lf 15772319828) (lf 50029859676187) (lf 50029859676187)) (lf 565315) (lf 123709890961617) (lf 3260747)) (node (lf 123705863905425) (lf 1794243) (lf 128108407095464) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 7379454313395251101828) (lf 10603905054) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154436111) (lf 52232775721031) (lf 8389615707)) (node (node (lf 99516339626117) (lf 15772057652) (lf 99516339626117) (lf 99516339626117)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3227941)) (node (node (lf 121508719730843) (lf 138553498501216) (lf 121508719730843) (lf 121508719730843)) (lf 125908377247941) (lf 107598678076773038304280644) (lf 3195229))) (node (node (node (lf 11074084997) (lf 9664659472) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 113810124955783) (lf 1597603) (lf 113810124955783) (lf 113810124955783)) (lf 3288703017) (lf 53332287348761) (lf 139104060407996)) (node (node (lf 87421443301511) (lf 1597542) (lf 87421443301511) (lf 87421443301511)) (lf 68723570810925) (lf 69825498701915) (lf 3227955)) (node (node (lf 8191075032088930599054) (lf 983147) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 109964519030918) (lf 13208364209916567371814) (lf 3506533))) (node (node (node (lf 4765048839) (lf 10201382936) (lf 4765048839) (lf 4765048839)) (lf 1044931881915941000) (lf 132506252353743) (lf 141303419347153)) (node (node (lf 1543675923) (lf 16107044899) (lf 1543675923) (lf 1543675923)) (lf 11289668610479358230546) (lf 119311240331416) (lf 3195139)) (node (node (lf 119307817394325) (lf 13422608456) (lf 119307817394325) (lf 119307817394325)) (lf 69823216705567) (lf 123160269373598) (lf 3547567)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 66527500738633) (lf 3441009))) (node (node (node (lf 79790579942186610048679940) (lf 123155772080156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 5839151123) (lf 679987)) (node (node (lf 46731190509573) (lf 11275124776) (lf 46731190509573) (lf 46731190509573)) (lf 12752044182) (lf 68725987057749) (lf 3211543)) (node (node (lf 102815008792731) (lf 14228111444) (lf 102815008792731) (lf 102815008792731)) (lf 1614019) (lf 141302345474209) (lf 3178833)) (node (lf 1335331) (lf 6241787981) (lf 909419) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 92368640737296) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 5302181903) (lf 139104396091597)) (node (node (lf 95118293082253) (lf 10604077086) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 12617996333166656897094) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 12080627764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104466222637210) (lf 139103322218701) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 15772450916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8412670172895966150788) (lf 128108474179749) (lf 3375457))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (lf 89464347790445215167578120) (lf 53331750395977) (lf 132507191861423)) (node (node (lf 44533509398543) (lf 14228414548) (lf 44533509398543) (lf 44533509398543)) (lf 7583703081) (lf 53332287332425) (lf 69826438225983)) (node (node (lf 10671546503) (lf 16107044931) (lf 10671546503) (lf 10671546503)) (lf 139100906021045) (lf 69825498701903) (lf 3506485)) (node (node (lf 1318945) (lf 1032299) (lf 1318945) (lf 1318945)) (lf 44535120437257) (lf 62129454243941) (lf 3457383))) (node (node (node (lf 13355786375) (lf 10201530392) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 132505178579145) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 4094074901) (lf 8255152219) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 13422755912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 516157) (lf 12986944728738600517712) (lf 3227975)) (node (lf 88521357631633) (lf 12175328519692063703106) (lf 62129453998121) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 15771861020) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 102762974726248130400632900) (lf 8121131093)) (node (node (lf 86321931657363) (lf 11275272232) (lf 86321931657363) (lf 86321931657363)) (lf 3557105689) (lf 68725987057693) (lf 3326231)) (node (node (lf 120407194820755) (lf 876630) (lf 120407194820755) (lf 120407194820755)) (lf 55530505183301) (lf 141302345375905) (lf 3391829)) (node (lf 811043) (lf 7315628109) (lf 1958123) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (lf 55528088969221) (lf 14832738501) (lf 68727060930637)) (node (node (lf 92919001325701) (lf 10940039198) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 102762974726248130400518164) (lf 7852564565)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 991257) (lf 105180088500219139439820828) (lf 3326235)) (node (node (lf 33537319477269) (lf 1032278) (lf 33537319477269) (lf 33537319477269)) (lf 55531042021381) (lf 9445746397715736690848) (lf 3359063))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 10846892702916925472774) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 25840603766799) (lf 10604232734) (lf 25840603766799) (lf 25840603766799)) (lf 12819226767) (lf 1777753) (lf 14020088509751603462204)) (node (node (lf 47830433718279) (lf 704579) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3309867)) (node (node (lf 86441664369572614550798358) (lf 876646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 47833655336967) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (lf 128104984289445) (lf 62127843385361) (lf 62129856716849)) (node (node (lf 6493974569610265067656) (lf 15301640227) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 66526426767385) (lf 14093884496544365527102)) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100905906333) (lf 52232641437727) (lf 3350935)) (node (node (lf 2214846481) (lf 16912449656) (lf 2214846481) (lf 2214846481)) (lf 128107668906183) (lf 62129454243913) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 132505178546321) (lf 958563)) (node (node (lf 29139004465171) (lf 11274838056) (lf 29139004465171) (lf 29139004465171)) (lf 12617949348) (lf 53332555817045) (lf 3449251)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 499761) (lf 123710025212065) (lf 3162443)) (node (lf 88521223381137) (lf 1695939) (lf 132506789159081) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 1695823) (lf 68726792429613)) (node (node (lf 110511187435657) (lf 13087522846) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 118761551593620) (lf 8121032793)) (node (node (lf 99516071190661) (lf 125356405981236) (lf 99516071190661) (lf 99516071190661)) (lf 4228358203) (lf 139103322218715) (lf 3359007)) (node (node (lf 103914654638235) (lf 15772418144) (lf 103914654638235) (lf 103914654638235)) (lf 125908377215173) (lf 1876069) (lf 3490135))) (node (node (node (lf 4630814725) (lf 9664512016) (lf 4630814725) (lf 4630814725)) (lf 11745419399) (lf 16040714383) (lf 62129856897071)) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (lf 3288719377) (lf 48934106603545) (lf 140754468831452)) (node (node (lf 10256777027746147745798) (lf 15301640259) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4094009373) (lf 9298167940976408625308) (lf 3211569)) (node (node (lf 122608365609119) (lf 16912449638) (lf 122608365609119) (lf 122608365609119)) (lf 98531217785703672605851654) (lf 61029808365639) (lf 3391845))) (node (node (node (lf 2617368583) (lf 10201251864) (lf 2617368583) (lf 2617368583)) (lf 8560081976655523119240) (lf 123709085573321) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850312) (lf 1925155) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 123709622395033) (lf 17248944352)) (node (node (lf 88520954929289) (lf 13422477384) (lf 88520954929289) (lf 88520954929289)) (lf 8523341883) (lf 123710025195679) (lf 3473729)) (node (lf 2214830097) (lf 7969930299079227113608) (lf 57731273269289) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 8855446076609906966672) (lf 1007667)) (node (node (lf 46730922074117) (lf 11274993704) (lf 46730922074117) (lf 46730922074117)) (lf 103366241058964) (lf 51133398294557) (lf 3457297)) (node (node (lf 32437673615379) (lf 131955623329876) (lf 32437673615379) (lf 32437673615379)) (lf 581699) (lf 141302345474265) (lf 3293515)) (node (lf 725166411895472272) (lf 1925339) (lf 131957033337000) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 5436465167) (lf 110016824868412175078228012)) (node (node (lf 24740957921293) (lf 123155906297886) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 48934106488855) (lf 8389615675)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 123709890928845) (lf 3326245)) (node (node (lf 121508719763613) (lf 15033417824) (lf 121508719763613) (lf 121508719763613)) (lf 125908377182341) (lf 107598678076773038304280612) (lf 3277149))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (lf 2751782949) (lf 62127843434569) (lf 69826438291503)) (node (node (lf 927837190414786694) (lf 13422362659) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288702993) (lf 66526426882121) (lf 1153060608667254972)) (node (node (lf 10671562903) (lf 1925187) (lf 10671562903) (lf 10671562903)) (lf 68723570810909) (lf 53332690001999) (lf 3309875)) (node (node (lf 8191210140627843104918) (lf 1925240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 113263053914246) (lf 13208337187768711561254) (lf 3359079))) (node (node (node (lf 9597689991) (lf 10201423896) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 123709085573265) (lf 141303419347121)) (node (node (lf 1812111379) (lf 16107462768) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 123159866572952) (lf 3227907)) (node (node (lf 119307280490633) (lf 13422649416) (lf 119307280490633) (lf 119307280490633)) (lf 12819325087) (lf 123160269275294) (lf 3178821)) (node (lf 6509830169) (lf 8560262142083443753096) (lf 66527500738601) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 125354795368476) (lf 84122371432583) (lf 84122371432583)) (lf 90673421238059478307602444) (lf 1744981) (lf 13651140117477859147826)) (node (node (lf 46732801187861) (lf 11275165736) (lf 46732801187861) (lf 46732801187861)) (lf 434217) (lf 53332555767837) (lf 3227927)) (node (node (lf 120407194837147) (lf 15033172054) (lf 120407194837147) (lf 120407194837147)) (lf 1630403) (lf 141302345441489) (lf 3211601)) (node (lf 303139) (lf 7315529805) (lf 876643) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 98965710602256) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 7449862223) (lf 139104396091565)) (node (node (lf 112710479126669) (lf 15771877406) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 12617996333166656897046) (lf 14020088513050675347548)) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1548349) (lf 123709890863261) (lf 3326247)) (node (node (lf 8117414155484147122316) (lf 131956697071716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1630279) (lf 130307497435301) (lf 3408225))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 44535388905489) (lf 131407344681134)) (node (node (lf 44533509398541) (lf 704547) (lf 44533509398541) (lf 44533509398541)) (lf 7583703057) (lf 66526963769429) (lf 1720444884832075870)) (node (node (lf 711652314142883974) (lf 16107724912) (lf 711652314142883974) (lf 711652314142883974)) (lf 139100906021021) (lf 69825498701855) (lf 3522869)) (node (node (lf 18144022470673) (lf 1925246) (lf 18144022470673) (lf 18144022470673)) (lf 99135754527527676485877828) (lf 66527500755045) (lf 3506535))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (lf 3557072917) (lf 6241869851) (lf 3318163)) (node (node (lf 972865490711134356) (lf 138551887888456) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228358193) (lf 12986944728738600517664) (lf 3375433)) (node (lf 123705863954589) (lf 1695949) (lf 66527500509225) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 12684992677) (lf 102762089264516544363790356) (lf 8121131061)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 8120606761) (lf 68725718556749) (lf 3424537)) (node (node (lf 981886983952629915) (lf 1925206) (lf 981886983952629915) (lf 981886983952629915)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3424597)) (node (lf 1351843) (lf 6241755149) (lf 1941613) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27361d284b10939 0x273e1d585370939 0x27464b184b312c9 0x274425f84ad12ed) (w 0x1dc041801e93a3 0x86c1a082ee93a7 0x854177421b822a 0x1a4c36149d5822a)) (q (w 0x2766238849e93af 0x7a4edc66d0d85 0x1eba4eec07f0112 0x27863e989df8ffa) (w 0x1d7c4f1c8090f0d 0x279e3fe87fa93cb 0x157c34f89e98f3e 0x1024203819e93d7))) (q (q (w 0x27b631586c0833f 0xfc405180ad0195 0x186401f8398815b 0x27be357848b091a) (w 0x1f441a82bb11f9 0x153c1f849f180ee 0x12ac24049f38aa2 0x43c00f49f588e2)) (q (w 0x202440349f781fe 0x1b0c4fdc7f913f3 0x27f634985490d46 0x27fe08d8391091d) (w 0x1a7c3e9c9e70fa5 0x18644874a018c96 0x58a501c9171236 0x162c2d94a0583c6)))) (q (q (q (w 0x25742668970940f 0x2572505c85d1413 0x2174506c993099e 0x241c2668908941f) (w 0x201c40487e69423 0x2856089848c9427 0x1e1c50bc8090ef5 0x286e33385b29433)) (q (w 0x1da250ec7fd0e95 0x132c4784a1f8fee 0x20243ce4a2191da 0x120a512c8071447) (w 0x28a624e8a279432 0x28ae238867d095a 0x1f7637587dd0ced 0x228a516c4b30ac5))) (q (q (w 0x13344b24a2f83c6 0x132c4a64a3192a2 0x253a518ca31099e 0x1e32519c977099e) (w 0x1df251ac7bd0fb2 0x28e63cf8a378ffa 0x1e1a51dc6190b41 0x28f624e8a239446)) (q (w 0x1dfa3d2c7a70f49 0x12143858a3f8fda 0x19b435f4485831a 0x122a520c49d0e17) (w 0x133c4cb4a43871a 0x133c44b4a4592c2 0x12a423f4a479122 0x26741324a4988e2))))) (q (q (q (q (w 0x292e0ff8211042e 0x2622526c8090e91 0x1bd40964a4f8b7e 0x21a4089887094a3) (w 0x29561c6849294a7 0x162252bc1db0369 0x133c43a4a5988c6 0x44c4724a5b90de)) (q (w 0x44c4834a5d91da 0x20243e84a5f929a 0x2464089897094c3 0x2996335859894c7) (w 0x58236fc6df0df5 0x44c4ba46fb8226 0x27843284a67923a 0x245c089896e94d3))) (q (q (w 0x1c9c3cd876e94d7 0xba2536c25707ba 0x10845204a6f820e 0x19a42434a41883a) (w 0x1b8c394447f88fe 0x194128448784ae 0x29c611682f48e53 0x1aca539c22d00cd)) (q (w 0x76c0ae4a75868a 0x1bde3f286f694ef 0x294c085810d1211 0x29e6292848c94a7) (w 0x10061e9840107a9 0x99237ec6e30df9 0x1ff439d4a7b84f2 0x236c4a1801e8e77)))) (q (q (q (w 0x187630e86b694fb 0x29fe3c187a70e79 0x120c3d987d90f01 0xd141744a818b32) (w 0xbd2542c1191507 0x29344034a878452 0x1e0e3d38782949b 0x225a2b5c56b0d65)) (q (w 0x942544c1e903b6 0x1faa545c1ff0402 0x28dc3f44a8d8fda 0x2a4640487b6951f) (w 0x196a549c6990d85 0x2a5636484630c32 0x2a5e54585e711ad 0x201a54cc72704ad))) (q (q (w 0x2a6e3608a6194c2 0x18fa54ec52114e9 0x101c1f84a9f8856 0x161c2c4842909c2) (w 0x2a86547869089c3 0x2a8e30f82cb0cc5 0x7a552c9db093d 0x7a447c887111e)) (q (w 0x128a553c1390266 0x252c5534aa98966 0x2ab63f687fe9557 0x23b2557c4fd0d45) (w 0x582558c8eb097a 0x4240b24ab381c6 0x2ade1c785a4956b 0x18e41ee8a1f0f8d)))))) (q (q (q (q (q (w 0x2ae63f6878a943f 0x2af624e8abb901a 0x1e8455fc7ed0ec1 0x2b0e2b183c31583) (w 0x1c94562c7e50dad 0xa0c3124ac78016 0x952564c5a10b4a 0x2b2e312827d0506)) (q (w 0x2b3619e834304c9 0xf740058ac50ed5 0x1b943fd86a2958b 0x27a64f486a2959f) (w 0x165a568c7e50ed5 0x14e424e4ad38cd6 0xcfc1a3826495ab 0x2b5e51286c2867f))) (q (q (w 0x2b661a9853f0ac6 0x1652370c6e30dc1 0x1ebc23e86e38ce2 0x1fe256dc6e50efa) (w 0x1e9c3c74add93c6 0x2b8608182e895bf 0x2a0a571c1031505 0xd844eb4ae5822a)) (q (w 0x1fe4406855f0d46 0x1e2c37586e70f3a 0x1a4c238849d0f0e 0x1a7a1b0c4f50d06) (w 0x3dc24046eb8d26 0x157a573c68b09ee 0x11c42404a3d947a 0x27a64f4855e95d3)))) (q (q (q (w 0x9f6330827d0cb5 0x189a575ca230abd 0x1a8213ec65b04fa 0x1e9c3b24aed8c12) (w 0x1c0637487008ecb 0x11f2577c4490ac5 0x28fc3ff4af186fe 0x1b6436b800a95e7)) (q (w 0x1b9c3bf84808daf 0x120450c8ad48db3 0x5d40db46e788e2 0xd8629c836095eb) (w 0x2bde483837f121d 0x1b0257cc3fb0d3d 0x1ba439f4afb869a 0x1cfe56382568dd3))) (q (q (w 0xefa563c21d05cd 0x1c9412b4afd8886 0x2bfe57984808e4b 0x19ac2ca4b018d3e) (w 0x1dae3b583dc9607 0xcee1a0833b04c9 0x1fec23e866d0d45 0x1f5a372c6e50efa)) (q (w 0x1e8e3d187fb8fb2 0x1664582c20305dd 0xf41744b078ce2 0x2c2e13f82e89613) (w 0x6823b1c7d90ec5 0x19bc3614b0d8136 0x1b4c368800a961f 0x1b4e27b855e8da3))))) (q (q (q (q (w 0x7a37fc7ed0dfd 0x2b52571cae315ca 0x2b52575c53915d6 0x28743be4b1188e2) (w 0x2c4e1cb85a4943b 0x158a58ac09d0199 0xb340664b179446 0x23bc29c89009633)) (q (w 0x2c760b980e09637 0x20c0644105820a 0x2c860e58888963f 0x1b0a591c08d019d) (w 0x180434f4b2586a6 0x2ca655c849c964f 0x2c7a595c2a3018d 0xa8c05b4b1f8136))) (q (q (w 0x2cb60498164816f 0xda2597c1210941 0x9fc1a54b31857e 0x2c8e1678b2284ff) (w 0x2cce35f8a610c99 0x1eb259ac5ff0c99 0x15245924b379012 0x2ce657986a2964b)) (q (w 0xcdc07b850313ea 0x2a6c3264b3b8d0a 0x16cc33586c69537 0x128433885b28d8f) (w 0x2cfe28c848a967b 0x33a5a0c4470785 0x18ac35f4b43815e 0x2d1e2818480968b)))) (q (q (q (w 0x2d260b5816d14d9 0x19325a5cb37100d 0x193a5a6c8090fa2 0x20325a7c6bf14c2) (w 0x96c1ad4b518fda 0x2ab43d8425b84b2 0x2c2658482e68f63 0x28664ec8a190901)) (q (w 0x120a5a9c701028d 0x2bfc3514b558d0e 0x2d5e3498aff8a06 0x28d42504b598d06) (w 0x3b45ac4b5b8b72 0x37401e8a7c96bb 0x165a5afc2e905ce 0x29b25b0c5b7046e))) (q (q (w 0x62a5b1c6350c6e 0x19c42db4b6582d6 0x27964f283c096cf 0x19343eac7ed0fa9) (w 0xbaa5b4c5b50f76 0x2dae0878165006a 0x16ca4f0c9e10c99 0x116c2c44b6d8cd6)) (q (w 0x2d443dd4b6f8a3a 0x285e50b880696a3 0x222a5a7c693169d 0x27ce482891513e6) (w 0x2ad25b8c7d90f79 0x29c5a44b738112 0x294053873e96eb 0x69c0d5816b02d2))))))) (q (q (q (q (q (q (w 0x180435040a7837e 0x272c2a488a496ef 0x1f643d94b79930a 0x58c019815e8f67) (w 0xba418b827e96f7 0x3fc4e9427f85d6 0x2df60f6816302be 0x1aca3b0c7d50ec1)) (q (w 0x2ab43f54b7f89ca 0x19e434986910d46 0x2e064f187e6955b 0x12dc1d286910946) (w 0x2e1650986909707 0x11c43488b81093d 0xde41e74b87895a 0x2e2e5c289d69713))) (q (q (w 0xbba5c6c3790b31 0x2c125c7c033006a 0x2a3c2404b9181c6 0x19f44b94a8f8d22) (w 0x18643584b938cf2 0x2e5e35889ba972b 0x2e664c083a512b5 0x12842cc8b370f0d)) (q (w 0x2cde2c583a506fe 0x220253dc29f14f5 0x1a0c071810b168e 0x1ff43be8b469737) (w 0x1a442a487e910c6 0x19f423884ad1716 0x2e76089848e8efb 0x19825cfc549170d)))) (q (q (q (w 0x2a5d0c5e108c6 0x25c5a446e18dc2 0x62e0df818b031a 0x4dc44f8b9f12fd) (w 0x2e1c4c24ba38242 0x2e96090813716f2 0x4cc4fb89d302c9 0x6e24e9cb7d0272)) (q (w 0x2ac0674ba7815e 0x201c59289829753 0xd4c1b487491012 0x27245d5c8a30d26) (w 0x220419981e3037a 0xd4c4fe4bad83d2 0x2ec628186a2975f 0x2b125d9c25f0695))) (q (q (w 0x80c1754ac582da 0x2ede10f82ea976b 0x2ee64a18b6b154d 0x260c4fa86931671) (w 0x257459cc5031392 0x298c4ee88810d06 0x58c071810b01fe 0xb5c18f8bb902be)) (q (w 0x2e3c0b24bb99286 0x2eee09c8aa713ee 0x1a0c4ae83331671 0x3fc53189dd1102) (w 0x57c0b180e30216 0xb5c5d68bb91776 0x5a45624b399286 0x6ac0d38385014a))))) (q (q (q (q (w 0x1fb43d687110b32 0x1e2c2c5840f1012 0x12944d683b70f0e 0x26d423183cf073e) (w 0x11c446c89411286 0x69a207c6871306 0x1c44241847d030a 0x1e2c40487ed0ef6)) (q (w 0x12ac1bf849f0f0e 0xf5a3c5c68708e2 0x2574231840f0b76 0x1232207c9830f16) (w 0x25c13b4ac58a32 0x1c3c39580a70c0a 0x1d243a588090ffa 0x152420789c106d2))) (q (q (w 0x23644a089b506a6 0x26844b880979306 0x2edc1018041158a 0x4e455382eb0042) (w 0x250c0908149029e 0x22040f188a3037a 0x103e0f6883503d2 0x7c02e80570861)) (q (w 0x5fc1f880e10c7a 0x147428785730ace 0x1b12395c6190d5e 0x29363158369149a) (w 0xbac01a872b0441 0x9940f481e302c2 0x1eb43df8b608e57 0x1e1c3c788090f4e)))) (q (q (q (w 0xda23c7c58b0b86 0x165c3d787fd0e96 0x1a1c2c585c306a6 0x95c23c8b648f4f) (w 0x1c243d687270b2a 0x1edc36e88090f36 0x81c10285b70016 0x127409487a7046e)) (q (w 0x197c2ff878f094a 0x11c4022854908c6 0x1a1c2c585c3073e 0x17b422a8660840b) (w 0x8cc4d082050766 0x23644a08943136a 0x260c2a48a4d1382 0x197a102c353135a))) (q (q (w 0x81430c86af0ae6 0xa7c15482a700ce 0x27dc531822f05ea 0x270439580e302a6) (w 0x26b44c18549149a 0xa2c4e48353081e 0xc7c1a1833d04ca 0x250c4db82d70466)) (q (w 0x228c0de8b39138e 0x8160f4888103c6 0x882103c61f0d61 0x8de1738207172a) (w 0x15243268a610d89 0x260c2ff85c90c56 0x8dc4e086b1135a 0x2724451823306a6)))))) (q (q (q (q (q (w 0x78c10282e9021e 0x62a102cb39138e 0x10fc21c858909ca 0x1c243af83c30866) (w 0x152424e87871012 0x99414583591146 0x26d418f8343067a 0x62e46c8941136e)) (q (w 0x18ac32787610785 0x18644e0840f888e 0xb9c35882830442 0x173c23884ab0316) (w 0x27244d68983074a 0x277402d895d05ea 0x298c03488351102 0x38c08580ff13ee))) (q (q (w 0x2a9c0af816316fa 0x2ce44e3820516d6 0x62e4a182d70466 0xaec41a81ed13a5) (w 0x16d20c5c9430316 0x2a845a342058b16 0x10e633e8471095a 0x1faa21fcb0b05d5)) (q (w 0x1fa434844798faa 0x62e182818a8e13 0x1c9e2a483531499 0x1cae5b585750919) (w 0x8943b0c34d05e9 0x19323c7c6c50f0f 0xc7c58247a78c56 0x20d415d80968f5f)))) (q (q (q (w 0x80c020831f1102 0x6f40f481ed029e 0x4845b582eb05d2 0x2a9c5db89a10042) (w 0x228c4a1813913ee 0x27dc3954097826e 0x25c404b89c88e57 0x250c09c8aa70e56)) (q (w 0x271c36489c0812f 0x26b418f8bab0e4e 0x78c45181bd05d2 0x2d32395c9c902be) (w 0x1b1435a88070bfe 0x1c9c31585c9063e 0xd4c2a486c91382 0x271c1998baa8b93))) (q (q (w 0x78c2ba88a30b92 0x1cac0858881039e 0x25c5be88350576 0xda22e4c9ad1286) (w 0x271c1998b9b143a 0xd3420789c10d92 0xbd425585cf074a 0x1a44ee805b12ba)) (q (w 0x3fc4d685c902c6 0xb5c531847113ee 0x1cac0858881039e 0x25c5be88350576) (w 0x2e244ae40979286 0x260c04b89c88b93 0x2eba04bc18b060a 0x62e19985030d06))))) (q (q (q (q (w 0x1cae2818333175d 0x1d4a3eac57502c9 0x204c1b487538eaa 0x201e1a983688fd7) (w 0xd6417a82a30371 0x19424eec1e313a7 0x162c2db4a1d888e 0x1e2a582c3a514c3)) (q (w 0xd4c44089a10382 0x228c5718bb70a92 0x4dc09c814d154e 0x56a553c9430242) (w 0x17b401a86610af2 0x197a2bcc4cf0442 0x18642b6c6af0ada 0xa9414e85798af2))) (q (q (w 0xa7c154857895c7 0x56a2bccae305ea 0x12740348549145e 0x1f64390878d047a) (w 0x16e43db87bd1012 0x228c0e08726847b 0x89417a872186b2 0x1ef615e862b047a)) (q (w 0x1ef44e086c90af1 0x2b344d683a50b9e 0xba44408203063e 0x8cc541843f05d6) (w 0x27245538471094e 0x25c44c189c7136e 0x5042ad8a0f0996 0x1ef6356865e8af3)))) (q (q (q (w 0xecc21284290b0a 0xa9c14f82a900ce 0x1b24566822f05ea 0x26b211bc6c9046e) (w 0x2b3411782f50e42 0x27d2390c9b7063e 0x20243c087b71436 0x19343eb87d10fb2)) (q (w 0x13942ff83a50c56 0x27d635986b1135a 0x8943358afb05e9 0x203c3db85b90b66) (w 0x1f5c3e887d91012 0x17fc1d2862b0c9a 0x27d42b786b5135a 0x270415e85dd0e42))) (q (q (w 0x55c4fb8881046e 0x38c0aa810b021e 0x271c4e48aa70af2 0x250c4db84cf0466) (w 0x25c40a0855b141e 0x127a11bc9830996 0x1a4c2a48b251576 0x4dc45189c90af3)) (q (w 0x11c411b87218242 0x129c4c184cb12e2 0x20d23dbc305012e 0x78c0f68bab0576) (w 0x2eaa15dc31f037a 0x9941ac88a3038e 0x1dc17a8835062e 0xc7c4db89f100b6)))))))) (q (q (q (q (q (q (q (w 0xa8c15382f48faf 0xd2c1638193019a 0x11a4070831904ca 0xd43eb809514fa) (w 0x26dc11982bb02b6 0xba4175843f0d3a 0x10cc2a48b4e9287 0xd640c980cd1146)) (q (w 0x9941a582a714f6 0x384112831905ea 0x18ac04a8a7d047a 0x1f5c15e85dd074a) (w 0x56c4e089ad006a 0x80c4e482bb1286 0x8cc21f82eb05d2 0x133c253869d136e))) (q (q (w 0x11c40a0855b141e 0x132c4b882371306 0x64e34986a2812b 0x140c3f687ff1392) (w 0x2e6c440877f0666 0x1a0c3db80950216 0x25c44c18471046e 0x25c25384cb060a)) (q (w 0x18ac1d28b5a812b 0x123c1c78220812f 0x11c45ae423785d6 0xaee25c895c847b) (w 0x27622eecb510d89 0x1fb43dd477f8956 0x1eee181885c8f6f 0x236a04ac095060a)))) (q (q (q (w 0x2e1a04ac095060a 0x19e45c547d78cfa 0x27c62388a189287 0x12724fac037091d) (w 0x152459449f7874a 0xbdc48c4a19901a 0x25618280951437 0xd4c34987eb1649)) (q (w 0x1c4e3aa87128fd7 0x2462553c13702bd 0x2172571c8450612 0xbf657182ff05fa) (w 0xf3a571c6931649 0x4840a784a1073e 0xf74568875895f7 0x146450a4ad18712))) (q (q (w 0x268a594c4cb1617 0x2da59cc95f06fe 0x17f431f40b780be 0xede1bb83b68c7f) (w 0xe721d9c3770765 0xdd41cc439d86ea 0xe6e1ba839a8733 0xed2118c2010461)) (q (w 0x17ec31143b586ee 0x18962fd86248c47 0x882313c5fb0c4d 0x7fc111422183fe) (w 0x2a7e2fe8a9e8447 0x184253dc1ff14f5 0x17cc30b46118be6 0x18562f986148c2f))))) (q (q (q (q (w 0x89a309c5f30c25 0x7ec16a422783f2 0xb561b6838a83f7 0xeba1c4c36d0711) (w 0x7dc107438b86de 0xebe2fa863a841f 0x163231cc5f50c71 0x238c555458d8bee)) (q (w 0x2aae2548b108c77 0x2c12588c1e7163d 0x1a0c5a34b058b82 0x13861ba84e0963f) (w 0x2b2a373c4a90dcd 0x12bc11e4acb8bf6 0x2d1e33e8b9e847b 0x29024f7c3ed13dd))) (q (q (w 0x12a41b04a418a8a 0x2c063418b0086c3 0x25a5a6c67d1745 0x17d45b140978b8e) (w 0x103e2e3840e969f 0x2b25adc67d1749 0x1b7400540ad8032 0x1b5636a800a8dbb)) (q (w 0x95a005c6db0015 0x1cb413b42578e46 0x1b6e39a81fa84ef 0x7ea391c73303f5) (w 0x1d1418a41fb8e6e 0x1cb63b383dc862b 0xf72399c76907b9 0x1dbc1ee47358eda)))) (q (q (q (w 0xf763b883dc8e6f 0x1632211c7730845 0x1f7c33b458d8f56 0x1d9e3f086768e8b) (w 0x1c3a33bc7e30ced 0x2024211470f9012 0xc563fe83148847 0x1bba3a2c7fd0e89)) (q (w 0x1fb43b346ef8fb2 0x1c363aa870c8ecf 0x1cb213bc75504ed 0x1fdc3ca472d8fea) (w 0x1da63fb87c28eab 0x95a36ac7f70da9 0x1fdc39142578fee 0x1cce3fb87328e47))) (q (q (w 0x1c6a38ac7e50e29 0x1f943a0471b8fca 0x1d663f287588e83 0x1b6a3aec7e50eb9) (w 0x1f343e546db8fca 0x2e3e6800a8edb 0x1bb239ac7cd0e69 0x1e6c38246ed8f36)) (q (w 0x1dbe3cd87788e0b 0x1cda36ec79b0db9 0x1d1c38b47378f36 0x1c1e3a387068e2f) (w 0x1bca38fc7470e3d 0x24ec00f46f38e8e 0xf9e1f3801e8e8f 0x7a1bac375003d)))))) (q (q (q (q (q (w 0x24e400f47719162 0xdae1b5801e8ee7 0x7a1bbc377003d 0xfb400f43e187c2) (w 0x1de6474801e87db 0x7a3cac931003d 0x249400f479b9242 0x1f0e4a3801e8f57)) (q (w 0x7a3e5c94b003d 0x24a400f47cd927e 0x1f7e49a801e8fb3 0x7a3f0c849003d) (w 0x241400f47e3925a 0x1fb6411801e8fcb 0xfc200fc86d003d 0x22d41f8401d803a))) (q (q (w 0x4e00983f08feb 0x1fd200cc01907e1 0x234c3a343f191a6 0x7d60fa87708e8f) (w 0xdaa3b8c8d10ee5 0x7f42c6436b9166 0x1dce45587788b1b 0x1e6a3bcc8c90f29)) (q (w 0x22f43d547959172 0x1eae46f87c28f37 0x1f323e1c8e30f95 0x23043ec47cb91ae) (w 0x1f6646687de8f9b 0x1f8a3efc8410fc1 0x22bc3f247e1918a 0x1f9640d87ec8fc7)))) (q (q (q (w 0x27ba00fc865003d 0x72c56c47ed87c6 0x1fde2e58b828feb 0x2cda056c00d0159) (w 0xd411047fd8b82 0x29f2404c2eb087e 0x26dc0098019003a 0x118c1c983d69037)) (q (w 0x4cc1ba48238bc2 0x4cc53e48498272 0x1a045bb486d8272 0x22d610b82ea9163) (w 0x1e3e315878f0409 0x2872468c29f05a1 0xf52469c2bf0c02 0x2532474c4630bce))) (q (q (w 0x259a482c4ad096e 0x29b2490c67d0cf6 0x16642f9826d07f6 0xe9448849258b2e) (w 0x1b5a496c9071253 0x127c2518475074e 0x151c2a187369263 0x245c3158910926b)) (q (w 0x26941bf89609273 0x21241bb83d29277 0xbaa49fc1330272 0x17544d24947842a) (w 0x1754448494b92c2 0x17544a649ef9132 0x12b44ec4a1d92ce 0x16fc2e889aa95b3))))) (q (q (q (q (w 0xcb41998868966f 0x19e433d89a296bb 0x19ec33f890e96c3 0x241c2ea890e96c7) (w 0x268c2ea895e96cb 0x69c5ba81aa96ef 0x1dca5bac1ab0152 0x1f8a5bec1390266)) (q (w 0x12425c1c1390266 0x19ac34f4b8786f2 0x1a044ef89e70b2e 0x2e2e10185989713) (w 0x11fc23e80e3160d 0xa0c3114b078d0e 0x28dc4ef8b068c47 0xb9c2058622960f))) (q (q (w 0x2a4a311c6b10d66 0x11041ee4a938a6a 0x1f1430b443b8876 0x28942af44418e6e) (w 0x139c29a8a931737 0x2e8e29a855e973f 0x276c2404ba589ce 0x1e7c3ce8a3713f2)) (q (w 0x13ac5d14bab8abe 0x2eb613c82209747 0x812204c4090145 0xec41e74bb98c56) (w 0x2ef608c848c9777 0x148c5214bbf8a4a 0x162c31585b29783 0x26c04280d09787)))) (q (q (q (w 0x1ee03d8ba8810b 0x2ea635a84e50901 0x31e055809d018d 0x231a1aac3550d85) (w 0x2f160fb81fd0b2e 0x69a5e3c20305cd 0x16525e4c8130e26 0xdcc49789450c02)) (q (w 0x1a4c4584bcb86da 0x2f3e34b86a2979b 0x1ec53e4bd1864e 0xa4c360407b810a) (w 0xdb423e4085851e 0x1f0430a4bd386e2 0x9b45eac5f30e5a 0x1dd6396877497af))) (q (q (w 0x17dc2cb4bd9889a 0xc4c36d872497b7 0x17f41528acc8db7 0x162c3a242a58402) (w 0x18341c28ada97bb 0x2f3e1918bce95b7 0x8125efc0530b6d 0x1fba5f0c293051a)) (q (w 0x107c2d947b38f66 0x1445ef4be38832 0x2f962c5859497bf 0x1afa5ebc3fd17ad) (w 0x1b0a5f3c5f90bea 0x6aa5f4c34f0d36 0x1652147c28f0522 0x162c5ef429187fa))))))) (q (q (q (q (q (q (w 0x2fb623383d097d7 0xf0a5f7c5ff0d5d 0x17cc5ed407380e6 0x183c13586a097b7) (w 0x2fc658186a084d7 0x1f725f9c04106e9 0x187c1104bf58b16 0x7400c877897ef)) (q (w 0x1d943f84bf98026 0x1b0a5fec3c517f7 0x7fc5f94bff869a 0x300634d86c097e7) (w 0x332601cb710fdd 0x184a602c0b108b2 0x198a603c7370f8a 0xcc439f4c098bfe))) (q (q (w 0xab415a8a988e7f 0x4c00c87cc855b 0xf1215ac97f003a 0x1ea560c5631582) (w 0x10fc11b407b83ba 0x29b2605c9ff020e 0xd5c1324c0d97d2 0x30461c183c0981f)) (q (w 0x304e228845d1035 0x123424784070731 0x3e0078107182b 0x164e23e85930d3d) (w 0x272a5cdcb9b13ad 0x81a60bc8a50a7e 0x157a103c265159a 0x1a4c4f44bd797ae)))) (q (q (q (w 0x2fca60dc53f1833 0x14d439b4c1d8032 0x1f743bd45358a7a 0x308627a8baa983f) (w 0x308e583831f0dc9 0x309608c811b003d 0x1a7a613c2c70199 0x41c6124c298d2a)) (q (w 0x30ae083848e984b 0x157c616ca390901 0x157c51286be985f 0x13942198560944b) (w 0x1a4c35f4c31879e 0xb1c05780cc9867 0x46419d82e8986b 0x2c245fb82e6986f))) (q (q (w 0x1c5c1074bf78d62 0xdf430685949873 0x2f4c4914c3b8d02 0x2f8e5f18562987b) (w 0x1ed63da878308f9 0x30fe20a84110b65 0x1f1c1d74be397c6 0xdb41df891e9883)) (q (w 0x1a046114c4386de 0x33c01880cc9847 0x83e139820e8063 0x11fe1c380ef08fd) (w 0x14aa622ca8d0d21 0x8da295c52f07c6 0x23cc4758bb7099a 0x1a442df85cb087e))))) (q (q (q (q (w 0x23ba297c1131156 0x1e943f84c478a76 0x27fc1c782209893 0x23ac5ce82eb087e) (w 0x12c442188ed14ba 0xb5c25384b50952 0x11c429788ec93ff 0x2ebc47f4c4b8cd2)) (q (w 0x16841748619063e 0x11f4240837901c6 0x313e0858a82989b 0x13d427b88ff10ce) (w 0x23b447988fb189a 0x14bc2dd85bf0b8a 0x23d46258a3f0d22 0x27fc54681251086))) (q (q (w 0xe3c266848e989b 0x23cc4768a5d18a3 0x23ac626867b0cfa 0x210c47a8c4b139a) (w 0x2a344ff82d7024a 0xc1c4214c539572 0x4b24ffc9ff1896 0x3540058c558df2)) (q (w 0x23b423e8481005a 0x239c45481410a5e 0x2c2c476400b91ea 0x16d2297c4a7095a) (w 0xbd447a82250b8a 0xd341a98889026a 0x2a4435f86c50cd6 0x18ac47a4b0b93f2)))) (q (q (q (w 0x3fc3b987e71616 0x2fda585cb0905d2 0x2c2c47d86c9172a 0x1b4e25f86d29617) (w 0x297458588f103a6 0x1fc43d282d705d2 0x2732585cc4f10ce 0x18a435f88f50cda)) (q (w 0x23ec40e82c70cba 0x110c222859f0b3a 0x10447588ef0442 0x10cc50a8491099a) (w 0x278c2af856309ca 0x1fc43d287e713f2 0x23ac1c8823697ef 0x2fdc25384c5173a))) (q (q (w 0x2c2c1a18acd05d6 0x297447688ab11f2 0x313c43381d30da6 0x2fde16b87f10f4a) (w 0x16541348385169d 0x197c47985ff0b2e 0x16a447584631742 0x23bc297849d074a)) (q (w 0x1aec34c83690556 0x239c454866b0cda 0x1fa44ef87f30ea6 0x1f9c4fc8be913c6) (w 0x23b433e8b0b063e 0x2e8631486c91652 0x133c5b7801d0301 0x6cc47585510a9e)))))) (q (q (q (q (q (w 0x127415183a50372 0x4dc297847105ea 0xd4c44488ef03c6 0x278c5d086c3069a) (w 0xcf462787e713f2 0x23b447c8b0b159a 0x2e8645586c91652 0x118c2da85bb0cc1)) (q (w 0x23ac11282a5053a 0x19ac1a683a505ea 0x1afc362849d0242 0x23b45d0847113b2) (w 0x2a444f186c91652 0x23e456687e713f2 0x23bc29788f51156 0x48417a42a59616))) (q (q (w 0x127c5d0c2251617 0x19ac336834d0b6a 0x18ac2e286bf0d8a 0x23bc29782a511f6) (w 0x27e454889e311ea 0xba2152c8fd0fce 0x113c2c34c578216 0x1a4c5004c598aa2)) (q (w 0x1a4c5994a018c56 0xd9c3264b338c56 0xeda62dc6011162 0x1a4c54d4c5d8852) (w 0x11c45474a9b8c02 0x1fc3b94a8f895a 0x317e0af816301fe 0x3186044810f02c9)))) (q (q (q (w 0x23946308b7d18be 0x317e47e84cf05f6 0x23b2631c2fb11c9 0x15d42498901168e) (w 0x189e34e86270cbe 0x23fc36487bd0afd 0xf7c214842b0c4e 0xf5c1e785bb076e)) (q (w 0xaac15f88fb08c6 0x1d4c403462791de 0x118c57d87911202 0xbac0208627063e) (w 0x10fc1748b7d176e 0x23f42568121029e 0x78c44481ed103a 0x2b144768471037a))) (q (q (w 0x23bc0a48139099e 0x2bee5a389008f7b 0x23b43de88fb0ba2 0x78c44488fd158a) (w 0x23cc4778121099e 0x1ef60a48b7d176e 0x1ef447f87eb1201 0x23bc020831f0c4e)) (q (w 0xbac21f82e9176e 0x5245be8139029e 0x7b440e88fd0242 0x133c0de81e31112) (w 0x23b42728a148293 0xccc477872b175e 0x23f433c814f9202 0x78c44481e910ce))))) (q (q (q (q (w 0x15aa313c8e5099e 0x1b2435845678ace 0x16fc47d88f30c32 0x297433e86910b8a) (w 0x2a522b5c8e505d2 0xbd447d88f30552 0x8bc2dd85c50b7e 0x43c33e87730d22)) (q (w 0x1cae4728a5d01fe 0x18643dec6c90d5d 0x143c2e288fb152b 0x38433e817f0d22) (w 0x202411b877311da 0x1cac0b0808900fe 0x15ac1a18acd067a 0x23bc2a4852f054a))) (q (q (w 0x23f445588f911ea 0x6f40f1888903d2 0x23fc4728149099e 0x23f417d89010c4e) (w 0x15243c5414998be 0x152415286908a5f 0x23bc33e84c30b96 0x23b448088fd11ea)) (q (w 0x6f40f188891652 0x189e2e586908ad7 0x23f433e82a511ea 0x24042a484ab054b) (w 0x288452e815e8e57 0x1ad42728a8e8f17 0xb9c141867d0b96 0x2b3413288fd11ea)))) (q (q (q (w 0x23e417a835906ae 0x8746074b479156 0x298429888f30372 0x1f9c4f18a91093a) (w 0x23f433e85cb0d22 0x2b3447a82e7074a 0x2d1c112822f00be 0x38c07f810f0ee6)) (q (w 0x12ac23888ab11f2 0x156c16b856b0f16 0x2b3429889d2843b 0x222410e82e9054a) (w 0x240445588f90e56 0x15ac3c588ef0956 0x1272117c55b05ae 0x1f9c0dc89e30a62))) (q (q (w 0x20743488359015e 0x19f42e583a51112 0x23f447a81c1039e 0xba45418acd10ce) (w 0x12ac23888ab11f2 0xb5c2b5878b11de 0x2222152c22f0ab6 0x42c10e88670382)) (q (w 0x23ac477822f054a 0xd4c297421d8292 0x219c47989010382 0x2b945db88ef1442) (w 0x2df4444810f16d6 0x15ac10e8121026e 0x8760a488eb0ab6 0x23f2117c6190d5d))))))))) (q (q (q (q (q (q (q (q (w 0x87447282a585f6 0x140c5568900843b 0x172c47a452f8986 0x23f4395c52f0ad7) (w 0x219c199814911d6 0x2b9610e88ff03d2 0xbec33c814f11c9 0x7a443381e31112)) (q (w 0x2b94510821d11fe 0x5920a7c8fd0ab6 0x2b964728a5d1012 0x57c0908afb11dd) (w 0x175429788670216 0x2e3c5be4afb91d6 0x219c085815f02ca 0x2a9a5a3c31f0666))) (q (q (w 0x2bec43388890216 0x23945728b470a5e 0x14be47588f30baa 0x2a9e09b880902b5) (w 0x2a9c4448ae31201 0x28dc4fc848301c6 0x11c434887e90fce 0x129c51088ef06fe)) (q (w 0x156c47985d50a5e 0x14be472867911d6 0x2b8c29889d31111 0x1f9c4f189f9093a) (w 0x11c41d285cb0d22 0x130c48088ef11ea 0xba45be833b0f16 0x22ac47c810b176e)))) (q (q (q (w 0x1e2e47286790ab6 0x56c12f805b0461 0x9fc5be834b05ea 0x97e5db843f05d2) (w 0xccc12f872b14b9 0x2394297878b10ce 0x23fc0a488eb05f6 0x52647e814f043a)) (q (w 0x103a0a7c4c30d21 0xe94561421d874a 0x103e336849e84bf 0x14be2af8a23093d) (w 0x158a395c3a51479 0xb8a3c5c6911892 0x2b3c4054a2181c6 0x13f419b89d70d26))) (q (q (w 0x2a9e2ec86909447 0x1e2e2ec84430f15 0x424567c08302c9 0x70c0e48867103a) (w 0x6f45be81371112 0x2bee27b8baa95cb 0x2224238853b0a5d 0x48409b8ae511de)) (q (w 0x20240b04ae5897e 0x2d1e15288e50216 0x2b945b5c4f511fd 0x23c45a388fd1506) (w 0x239408588ed0292 0x2edc5be4ae5854a 0xa94472810b168f 0x306c4804ae595ca))))) (q (q (q (q (w 0xba447f831f09ea 0x23f425f867d1506 0x2b940af81db1112 0x23b40a488f103b2) (w 0x2b9615288e50216 0x14ec1a28b6b0a5d 0x23bc17481cb08e2 0x1dcc55881311112)) (q (w 0x48402c808f0106 0x20740f3815f02ca 0x524478810b15ca 0x2ac647682a511ca) (w 0x4c409a80830ee5 0x2b960f0815f02ca 0x7845b5c13502c5 0xe8c2d94c0f80ee))) (q (q (w 0x18ac3624c1b8c5a 0x31961a9853f18bf 0x2b9408780ff0ee5 0x2a340054ae5981e) (w 0x1e7c3d08053146e 0x11c43698a3d0a5e 0x12fc27b88ef1636 0x14ba005c1a30cfa)) (q (w 0x1b4c23887a118a6 0x2224623890111de 0x239447e84bf0016 0x74c47684f7054a) (w 0x2ac4433814911e2 0x2224572881c8017 0x2b62558c1c303a2 0x4d444488ef0a76)))) (q (q (q (w 0x27fc3954ad98242 0x23bc58d88f517ee 0x23ac47e84c51202 0x219c02082371562) (w 0x2efc175843f09ca 0x23c44558b9d142a 0x239400581130292 0x1ec4353472b854a)) (q (w 0x57c02c816493ff 0x23d42e58aac9563 0x23ac47e84c51202 0x139418f8041046e) (w 0x285417482eb087e 0x52447888ab173a 0xa94472800b0226 0x23c2005c72b11fe))) (q (q (w 0x2c8211bc1491636 0x524478852f026e 0x13344768471094e 0x8dc090800b11de) (w 0x23ea11bc08902b6 0x23cc0f985d108ce 0x60c0968bb70346 0xf4437a86f101f6)) (q (w 0x3542dd86d50da2 0x11f4240869106f2 0xe7c0298a37151a 0x157c51e879f0f42) (w 0x50447388a90a5e 0x23b4238867d094e 0x23f416b88ef099a 0x840a488f10016)))))) (q (q (q (q (q (w 0x2c6c11b81bd0112 0x219a11bc14911e2 0x13d427b88ff1506 0x5244788237054b) (w 0x8de00584cd11da 0x2c26682a511d9 0xf42152c14911e2 0x16ec1bc872b8866)) (q (w 0x1e743eb847d0aba 0x1e244f1853b146e 0x4d40318ad91112 0x19f403f815b0242) (w 0xf641c548ab88e2 0x23ec2e885c50712 0x68c0c181f308ce 0x1bc43ab812d01f6))) (q (q (w 0x1b441e886f50eb6 0xb406a85bb0daa 0x11f4240869106f2 0xe7c0298a37151a) (w 0x157c51e879f0f42 0x23c447388a90a5e 0x6f4238867d0772 0x23b4253814102b2)) (q (w 0x56647788fd099a 0x1bd40968c4d1201 0x11f4240802d0daa 0x1e7c3d08053146e) (w 0x764297855f147a 0x1dcc04780d3103a 0x2c6c0ac88ab02b6 0x22a411b82a516fa)))) (q (q (q (w 0x19f4253814111ce 0x23bc26688ed08e2 0x23c400588fd05ae 0x2c6c2af41598292) (w 0x120451b879f03a6 0x23c4085886709ee 0x11c447e867d0292 0x38c26688ed11de)) (q (w 0x56600584a702b2 0x1ad211bca3715cd 0x56463142a58c42 0x2d9c4e6415991fa) (w 0x278c54882250713 0xd3409087e705ea 0x19e44a187f70d22 0x16621ecc3a50b96))) (q (q (w 0x28dc4ef848305be 0x14ec2b1481d8d0e 0x1a1c57848678396 0x23b640e87889157) (w 0x2c0a4847709a1 0x2d1c17a48fb82b2 0x1b0c4798225069a 0x1994333867b0b6e)) (q (w 0x2b7c3488b711022 0xe944e68bf70f1a 0x2c6c47a89010b96 0x2b663f3869091e7) (w 0xbec4728a5d11e5 0x52447888fb11fa 0x564475800b094e 0x2fdc62588f491e7))))) (q (q (q (q (w 0xbec4728b1b1202 0x52447888f311fa 0x23ce477800b094e 0x240247dc9e3093d) (w 0x23bc58d88f507b2 0x23ac00584a711fa 0x23c447988ff02b2 0x19b447d400b8292)) (q (w 0x5262b187f50f3a 0x2c421830711f9 0x566219865e8017 0x157a3fac3a50945) (w 0x49c37048eb95ae 0x1dac1ee89310246 0x108e520842291df 0x27e44f186310742))) (q (q (w 0x23d651a85b291e7 0xde424548fb8946 0x29761bf8a809483 0x2b5e343858b0b82) (w 0x2b96264838f0915 0x2cf2578c06f0439 0x193a58dc9e31522 0x8c2590c5810866)) (q (w 0xd045634b3d853a 0x2d1e18f8bc6958f 0x2eda04bc471012d 0x16f42cb4b67822a) (w 0x1ecc3484b7d8b16 0x24bc2e88bcb0f67 0x122c01f848c977f 0x2ad60438ab4978f)))) (q (q (q (w 0x2f2e27a868317a5 0x14e427b81d30abd 0x132c50a4bf78952 0x45c1c88492988f) (w 0xdbc2ec8afc822f 0xe3c48f4afd86da 0x85c1774c4b925e 0x314e17d8902989b)) (q (w 0x12dc4918a55123d 0xf02631c4a7095a 0x4c1b54bfb97f6 0x14644914c67803a) (w 0x31a633c867d128a 0x123a635c09302c1 0x2340ad4c6d871e 0x157a638c1e118df))) (q (q (w 0x18642d14c738396 0x31de29c856298eb 0x248a63cc1131205 0x13345ce4c7b9456) (w 0x29e60868a7898fb 0x17643b287f10d21 0x300c2d94afd95fa 0x38c0898c7a98ff)) (q (w 0x3206241892298f7 0x319a641c5bf0d21 0x1892633c9370032 0x2fec34842898512) (w 0x2bb2312c36d06de 0x111c3274aed8662 0x4041b54bfb857e 0x32162868bc7091a))))))) (q (q (q (q (q (q (w 0x2022643cabf0e99 0x8cc2f64c898126 0x1f4043836a8bdb 0x32362ea86909917) (w 0x120a640c1131901 0x22d2647ca371566 0x240c6458c9181fe 0x324e18282fb11ce)) (q (w 0x223264ac46307ad 0xf5a64bc92b0a76 0x12dc495891f089e 0x14e44a44c998966) (w 0x85c63d82ea9937 0x240c64d830511ce 0x249c1b6836f05f6 0x52e0a5848e98f7))) (q (q (w 0x247a63dcc7b1255 0x17142e5893d1046 0x278c3f386911266 0x4e409984a106d6) (w 0x208e1b8836f0242 0x120c17d8c791245 0x38c1b683710ef6 0x326e2a4894898f3)) (q (w 0x223463c89e3093a 0xdbc4118161140a 0x208e63d892706e2 0xdb41b880e31901) (w 0x208e649882298f3 0x31b2640c5cb1265 0x2b942b983d702a6 0x57c08083e682a7)))) (q (q (q (w 0x32640a5808900fe 0x12dc48f81531166 0x249c41184ad1246 0x404636414b98f6) (w 0x4e403f81628ae7 0x44428b8c629933 0x3264642836b18ce 0x247c0a9814b0ae6)) (q (w 0x208c25684b71246 0x240a0a5c92718f6 0x19f433f8923173a 0x53a0a5c9410296) (w 0x1a4647414f8cfa 0xdc40a786250fd2 0x54e261867d06da 0x52c2f2830511cd))) (q (q (w 0x111c41048239282 0x24ac3b281ed1886 0x19fc3488afd0fe2 0x44c645890302c6) (w 0x54c491848f0202 0x16ec32085ef123e 0x325c24e45ef9282 0x20844f181ed03c2)) (q (w 0x1a403887e702c6 0x240c33f86250d22 0xdbc0a98923173a 0x178c47384b706e2) (w 0x52c2dd85ef127a 0x2504411891f096e 0x4445db4153924e 0x19f433f89231206))))) (q (q (q (q (w 0x278c3f386910bdf 0x4e409984a106d6 0x247c25b81530242 0xdc41b789271046) (w 0x52e4a0814b0b76 0x12840a9c9e315b1 0x208e267891e9043 0x25144358a8318a5)) (q (w 0x30f45e584f715fb 0x133c266892b1246 0x28dc0a68c81123e 0x249c1b884a10f12) (w 0x17bc090836f094e 0x1a4409c813306d6 0xdc425089e30fce 0x4841b784a7124e))) (q (q (w 0x4e4099836b0bde 0x53a0a6c14b1282 0xdcc1b7862b18fe 0x1bb438e45ef8b96) (w 0x85c629407580ea 0x239c2f186ed84a2 0x2a442db82250472 0x53c31287e700d2)) (q (w 0x19f42e5837306de 0x129c4a485ef127a 0x19945ff82f48473 0x20442db8691044a) (w 0x278c56f8b710fce 0x252456a85390f1a 0x248c265892b124e 0xdc41b785cb0472)))) (q (q (q (w 0x252211cc4a706e6 0xdc41b785ef95aa 0x13dc0718afc97ff 0x28dc61e84831796) (w 0x248c33e8bff0f12 0x133c266892b124e 0xdb41b88239123e 0x24cc0a6814b094e)) (q (w 0x278c2f7414b9282 0x2b64259837106de 0x19ec25989330b7e 0x52c4978941029b) (w 0x17be60186908473 0xf5a11cc239124d 0x239c2318afd8126 0x17542eb893d123e))) (q (q (w 0x24ac0a5892f0ba2 0x25025e5c9410472 0x16ec5e54c0385f6 0x31e45da85989797) (w 0xdcc1b68a3713be 0x52c49789410cf6 0x19ec3848c031206 0x30f60a5892f1282)) (q (w 0x249a631c11305d5 0x31e64a08c67895a 0x129c63c8b9d1245 0x2f2a63ccc031206) (w 0x52c49785d51046 0x30f44a082391256 0x27f44a2414b98f2 0x2b1449384e518d2)))))) (q (q (q (q (q (w 0x25244468353188e 0xc7c424815f03c6 0x44c63182e90082 0x58211cc14b1166) (w 0x248a411c037007e 0x314c253823918ce 0x24ac25989268473 0x250211cc9410472)) (q (w 0x1bec4814945860a 0x2ffa37dc2fb1926 0x85c6314bcb8472 0x240c49788e717ff) (w 0x1a4417d867b060a 0x249c5e589e30fce 0x2f2e11c84cb1256 0x24bc631867b1715))) (q (q (w 0xdb417d86fb1206 0x1c225c5cbcb06e6 0x2e2c49789df0cf6 0x250411c8bcb0df6) (w 0x32042df8c4a8df7 0x1bec0a589411266 0x19ec2ea88208df7 0x48411c837106de)) (q (w 0x247c1cb892f124e 0x22cc37d88490722 0x239a37dc9410296 0x3fc1754709928a) (w 0xdac6488c529043 0x2f2e04981629717 0x300c4814c3d899e 0x239c5c589409807)))) (q (q (q (w 0xbac6294b8b928a 0x25040a5803f0082 0x8b403e86ec9897 0x25144738c4b1716) (w 0x111c03a46ed9282 0x16dc621862f044e 0x1fc454887650b66 0x24cc0a786250fce)) (q (w 0x178c2f2893d123e 0x24002836f0466 0x19f411c814106e6 0x16ec37d89231282) (w 0x249a002c7090dda 0x144978941029a 0x3dc17589028013 0x7a451b886b0906))) (q (q (w 0xfc25081650f12 0x21244938bf3006e 0xdbc09081390266 0x52c1b683711166) (w 0x248c4a0867d0472 0x2449584cf0df6 0x1d66448160806f 0xdb41b78c9b1455)) (q (w 0x1fc502888d124e 0x1d407180ff06d6 0xdc41189411246 0x1bec004892b099e) (w 0x26601814b000a 0xbec47389471205 0xe6c01f8941060a 0x52c37d80050012))))) (q (q (q (q (w 0x260f4815a800b 0xde0028307108d 0x1e6a0a5c08104a1 0x25b400c8013003a) (w 0x3fc087879a829b 0x3f4084879a8473 0xdc610b82e686d7 0xe721cdc3ab1555)) (q (w 0x27aa376c03f0912 0x1bee34184f50d26 0x16cc2db8297044d 0x18043d985948e13) (w 0x1a4c51247b38cf6 0x171c60d486b89ea 0x7640e58818911b 0x239e19f86b49167))) (q (q (w 0x247e07580f90dc1 0x4c00c801d0fbd 0x41c070492f90b2 0x2b3415282649267) (w 0x60249ec35906ae 0x116c00c431b8636 0x17644d5445b889e 0xc5c13249458b96)) (q (w 0x1acc35782871457 0x2e2e259855e850f 0x300e01e80330495 0x2aba18dc31b0369) (w 0x592557c693066e 0x158a60dc093099a 0x13420e4c4450392 0x23e0ad815f011e)))) (q (q (q (w 0x231a521c5171485 0x17342df88a9116a 0x1ff623887fc9887 0xe945828a350945) (w 0x13f419989e89897 0x319e0878bb698a7 0x16da634c27b0495 0x31e60fe81f9074a)) (q (w 0x16d263dc3331559 0x32064658c7f8c56 0xc7c24884e51559 0x2352642c11305d2) (w 0x46c4a34c7f98fe 0x322e63c88be9913 0x22a2647c307107d 0xdfc2cc4c93860a))) (q (q (w 0x1f9c5488c80992f 0x2a446454c9b8d22 0x19ec26286910fce 0x179c46388b71196) (w 0x322e46c85bb0bc6 0x16ec0fe81f91901 0x1a443f78b7111aa 0x322c46c85bb11c2)) (q (w 0x236425988be9903 0x85c6318c8e993b 0x3274640867b118e 0x326c4704c8191b2) (w 0x320445d867d097e 0x7f40fc8c8b11aa 0x236464985bb11b2 0x232c58288be91ab)))))))) (q (q (q (q (q (q (q (w 0x178c2f388c7116e 0x32063f38a9103f2 0x7d2645c10f128d 0x17a264dc1390266) (w 0x129c26786911902 0x924463867b02c2 0x326c2dd82eb116a 0x230c04a88a91916)) (q (w 0x2364183883f11aa 0x32045488c7e8493 0x232c25686910fce 0x44c45d867d117e) (w 0x20fc45488e10492 0x23544618307012a 0x23640fe81f90b76 0x277c2ff8bc48493))) (q (q (w 0x1a4427287e90d6a 0x16fc3be8a8f11ba 0x85c53d88c706ae 0x94c128834d05ca) (w 0x12b4116807d05ea 0x43c45d81f50cfa 0x38c08980ff0216 0x238412488d9119e)) (q (w 0x230a0fac8cb117e 0x133c0de843318ee 0x1d40ad83d1094e 0xde445b839f0126) (w 0x1e942cc8c790b6e 0x1f9c3f889df1522 0x7f40fb81f90fd2 0x310c45f88e10492)))) (q (q (q (w 0x22d4463867b1196 0x22da0fbc8d903ea 0x236425384b700ea 0x19ec0fb8691117e) (w 0x7d445a8c43118e 0x326a0fac8cb11b2 0x236464781f51916 0x854019825083eb)) (q (w 0x23640fa8c9283ef 0x7e6231865c83eb 0x1ad20fec70b093d 0xc72124c5ff063e) (w 0xfec1df45e981be 0x17762ee85b48e17 0x1df634985390d7d 0x2ba241fc6130d41))) (q (q (w 0x1fa40a748a989ea 0x22de1bf85d51846 0x56a45dc2fb11b1 0x296245fc13900fa) (w 0x133c59648c3899e 0x56c04984d0918f 0x5ec07048cb82be 0x23561618b42919f)) (q (w 0x2b1246cc09302b9 0x109c2c448dd8996 0x296634c874491c3 0x1622285c3f50a15) (w 0x22b2574c4630992 0x2aca0fac1f51176 0x2d445a248ad80d2 0x1600288469177))))) (q (q (q (q (w 0xa221b9c3730b19 0x101c3764289881a 0x8e60898238880f 0x2982206c4cd0ae5) (w 0x16fc10245738b7e 0x1bb62df8bea8b1b 0x2b123f6c5130fd9 0x16f45e148478992)) (q (w 0x234e2e988d294c3 0x9aa559c01b1815 0x1a14557426b8d02 0x1ff625587fc955f) (w 0x1102372c6830dc9 0x1a0c56d44418be6 0x15ae2ef856a95b7 0x25a2efcb61177d))) (q (q (w 0x17443d940978956 0x2cb63408bf08f67 0x23ca3c5c4c50f15 0x14e40a448f38a8a) (w 0x22de26188b68293 0x155a1ecc4b707b1 0x2a2aac55507d2 0x1a1c3fe4557860a)) (q (w 0x2b6e27f8ada8ffb 0x288a547c67d151d 0x10dc4794a238d0a 0x23f40408a7c886f) (w 0x139c27983dc91e7 0x2efe00e8c1c9687 0x16225e1c52514e9 0x48c2504bc588ca)))) (q (q (q (w 0x2fc61d284b908ea 0x19d43518af3163d 0x16ca605c6830cde 0x308e2c58c1d874a) (w 0x1ada5fcc99d17f1 0x15fa621c61f0686 0x16e263bc4630992 0xe9c31584a100a2)) (q (w 0xf7439b86e106e6 0x2a444f18671086e 0x12c1134c7983ea 0x1f4116825098ff) (w 0x1a4462485649903 0x54006811e9893 0x1ccc3cc854c991f 0x1e664a489bd0a9b))) (q (q (w 0x602649c3a50941 0x6060dc81bb03b6 0x28dc27f8af908f9 0xb439f41bb93ce) (w 0x28dc240847d0d46 0x3ea39fc1f513ce 0x326e0fa86d10de2 0x261a567c10f159d)) (q (w 0x229a64ec53f0a76 0x327664e88950a72 0x22c25fecbfd0d21 0x27fc5be4ad395a6) (w 0x12cc262894e93ff 0x23864708582898b 0x193a64fc5210d69 0x1102146c28d052e)))))) (q (q (q (q (q (w 0x1106325864f04da 0x28aa650c3310d45 0x66c0ce82a7050a 0x3a515c1b714ae) (w 0x29b252bc107116a 0x16642cb83fb0c0a 0x150435f43fb83ea 0x7940da4ca38d32)) (q (w 0x2545e5800a836b 0x15145364ca5899e 0x4a653c1f50a82 0x157a654c46108ae) (w 0x29a655c56307ea 0x7d45a440a783ea 0x2d3e0fa8b4e9693 0x1b42492c1f51249))) (q (q (w 0x7d436a46d183ea 0x1b860fa86e08dab 0x1b7236bc1f50dad 0x7d454c46dd83ea) (w 0x2dd60fa8b749533 0x1c92243c1f5090d 0x7d412b472583ea 0x24c60fa893084af)) (q (w 0x29b2606c1f51819 0x7d436d4a6d83ea 0xab60fa82ac8db7 0x247a477c1f511dd) (w 0x27344c141f583ea 0xadc2268639123f 0x1ccc53687770f8e 0x158c6558647082a)))) (q (q (q (w 0x191e14980050bea 0x186430f80410445 0x179c32e825507ae 0x32b625489828c3f) (w 0x122c5e3810106e9 0x304c1168513091a 0x2a5c2f3861f04a6 0x94a30fc9c10126)) (q (w 0x260a54bc07d045a 0x187c657c95d0962 0x31944d6461f894e 0x32b44b8861f1963) (w 0x275c314885d138e 0x14fc1a986c50556 0x32d612d82229967 0x1d2c1b48cb30c8d))) (q (q (w 0x1cf439d89e30f4a 0x1b144ed81cb0e72 0x14fc361869b1526 0x29344d6464786a6) (w 0x16541fe85608e73 0x824536837d087a 0x25744d086350c6e 0x27042f385e3135a)) (q (w 0x1d444ef87a50e72 0x16ec2fa83690e96 0x14fc65981c887fb 0x1e744f1891e8e73) (w 0x1ce64d6895d0e72 0x276c4e082c10bce 0xa4c2fa82570e5e 0x14fc361869b0d8a))))) (q (q (q (q (w 0xff41348cb106a6 0x1a6c3358a930d8a 0x2c32382e3000a 0xbec17c82d705ee) (w 0x14fc58786c30cca 0x20d21fec3530396 0x95404680930e72 0x14fc1a989db0556)) (q (w 0x9c4536473990ba 0x11142b080c107fe 0x306034809312ba 0x9c607e810914f9) (w 0xffe0b0816303e6 0xe7c4b8839107a5 0x24fc24f84a50952 0x1cee2ad83ff0242))) (q (q (w 0x14c094802f0dad 0x2b5424f84830ed6 0x1cec2538a0b1956 0x2a2c48f895d1306) (w 0x68c31a86370182 0x320400285f50a7e 0x2ee05d820310ba 0x20d404682cf04a9)) (q (w 0x26b431580bb1382 0x278c51b86ef0f4a 0x1d243a5874f0ea2 0x21741fe873906d2) (w 0x2c32382e30406 0xb5c17d82f905ee 0x1b1458789db0396 0x1b0c34d86651526)))) (q (q (q (w 0x25c205dc3530a7e 0x129c25e84e5091a 0x257422281c90ac2 0x3060468093106a) (w 0x69c0d4804d0dc1 0x39e079818501ce 0x5c40d3804d0351 0x39c28580eb03ea)) (q (w 0xf7439687070f26 0x157c2b18cab082a 0x1e943a4870f0bea 0x30c424940f38ea2) (w 0x25744b8839f0722 0x260c25884a9094a 0x129c0b0812110da 0x1d443d280c101e6))) (q (q (w 0x32b44b840f381c6 0x2940d443fd8c3e 0x29638286dd02e2 0x79c39282b71069) (w 0x484095815b0dae 0x12f64408983093e 0x1c4c15b80a51531 0x30404687a9106a)) (q (w 0x3dc07580f9097a 0x4ba052c0e30396 0x10840268639139a 0x1f3c36f81a70352) (w 0x3842438a9902ce 0x257438980d3056e 0x1ea453e886d106a 0x21c03e808d0126))))))) (q (q (q (q (q (w 0x21742fa81cb0182 0x127c4c1404d8526 0x27344d640c18242 0x3040b089831416) (w 0x32c41fe80a5009a 0x3cc1b482ab0526 0x2ae417d885d138e 0x18a44ed81cb05ae)) (q (w 0x2a4c4eb86c50bea 0x1405d80e30d36 0xd4c29f86c305f2 0x260c09581a6809b) (w 0x142c07581f502e2 0xf743c9870301ce 0x32ac20a872d0e6a 0xbec659855f0ac6))) (q (q (w 0x1d3438887a106d2 0xb5c17c8005009a 0x275c36285f50396 0x14fc361869b1526) (w 0x2a026c0bb06a6 0x13602680a585ee 0x89a05dc6dd1531 0x2f7c060c6dd0e3a)) (q (w 0x13c06040e781aa 0x69c0d580d7009f 0x29b2060c5ab01ce 0x32ac06bcbd9056e) (w 0x89412540e78ac6 0x4be16982e281e7 0xa4e4af8445106d 0x24c1c8886d02c1)))) (q (q (q (w 0x4342498caf07fb 0x220427284f512e2 0x21743428aaf0326 0x4041fe4487894e) (w 0xf5c2548bf312e2 0x24c25384251306 0x2fcc09983fe87fb 0xff41ea83d308a6)) (q (w 0xff604984a70ab6 0x5842aa80df09c5 0x2efc2b0813309ca 0xf4c200843317e6) (w 0xff41db855b07aa 0x129c657809304aa 0xaac42e8a97136e 0x120c0fa83dc87fb))) (q (q (w 0x2aac238839b075a 0x282c1bc868b173e 0x260c1db83d507a2 0x26b41dc89b5000a) (w 0x271c473888083eb 0xe7427a84f70b3e 0xf442668a0b0082 0xee427289b707aa)) (q (w 0x5821ffc85d0126 0x48433a86691442 0x2aac2518ad51412 0xf7c1ff839f1306) (w 0x2a2c101822903ea 0xee4049825504a6 0x32a0fac85d152e 0x239c32e80a3085e))))) (q (q (q (q (w 0x1a82051c3df0c32 0x1b3434286931812 0x28c11140cb938e 0x16641dd85b68147) (w 0x277c34485c10b16 0xffe40687b71016 0x1864051863f0cb9 0xffc4d082130432)) (q (w 0x89411489ad0196 0x9541298a8b0406 0x110c41a89c1011a 0x10cc0fa895d0392) (w 0x157c2b18cab09ca 0x156c0d182d707fa 0x279c51b86e90a7e 0x1e944068ab91016))) (q (q (w 0x2941b482ab1022 0xbe417d885d136e 0xd4c02688130ea6 0x110c4e040a38396) (w 0x32e2f285e312ba 0x1cbc060812f04ad 0xe0c1dd82c10b66 0x2f842cb859904da)) (q (w 0x11144d6858b07fe 0x1ba4389853f0886 0x1edc40589df1026 0x1a242dd89b5101a) (w 0x2df2060c0cb1342 0x179c4d689c10c92 0x202c4ef80c112ba 0x30606589a10d12)))) (q (q (q (w 0x92c4e082251771 0x16ec04985e7135a 0x1a5c0b78314825f 0x16543b482570c2a) (w 0xeec39787310dae 0x2f842db82c10752 0x26b4125858b044a 0x111421e8835011a)) (q (w 0x834097895d0886 0x30410182d904d2 0x277c06589a10d12 0xaac40687b71016) (w 0x165a060c5bb136a 0x4bc2c5820317de 0x26844d686cf0d12 0x271c65785e50bce))) (q (q (w 0x158c2b0848709ca 0x217405185bb0182 0xbe417b80a5000a 0x1e941b482ab05f6) (w 0x1d4c4ef89e70f6e 0x204c405880d1022 0x14fc2ad8353009a 0x1864367404d8396)) (w 0x51c6b50d66 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,8301741982433502462088),(5,1376296),(7,8412688192242479177875),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,7674638256168252850309),(27,991299),(38,572010483016966175),(39,19948973304261589441044484),(57,812120101089506725772310945817),(58,68916741616796746657218708),(61,515043811359123902082040602744),(66,1720444884831576111),(71,67707668038566549719777425),(74,1843241),(75,314470925933311842184455307286),(81,1139536614840303804),(82,1376309),(83,389300641935207681905832873525591345864708),(86,38884340957047103400135936313234882695),(91,113260906021007),(93,262463237744553761983627837444),(99,435807185773826451725500874887),(107,152464114477142015958780081212700852887598),(115,263407902779857504551511256948619044009373004806340640),(121,792726454156722215),(130,959354142341644435),(139,8117540287063193264261),(164,314466089676631058704939343894),(165,8560194566646207381639),(166,981901280825409620),(167,1693419987324805193),(169,1544801200427040856),(172,9445818464107209556049),(192,4503234731298638596562915014361230),(197,4686035992510107738141),(201,14020097521899197399100),(207,7564052382712138514580),(218,68010268423848631332905102),(221,1032479776197398126353701290061),(251,8560104494653659848837),(252,72846562344937564032016560),(253,1819486138784964626),(254,945889557857576023181557948438),(258,13208364209916567396390),(259,633901773564589914151189856418),(263,10773389459995748507652),(269,99517413433477),(270,2576145825245727513670405222178824),(272,1026915284316102788),(273,1026919682631049348),(275,1324083581899038726),(279,1153060609002873052),(280,95668787273862),(283,126034095759538893072277533),(284,815235655193903188),(286,38388006850642804537008153),(292,139102985756733),(301,12819210398),(303,17282053273581863094946689592389271560),(309,14020088513049668231213),(312,707149264137011320),(315,130870204740245898366582796),(318,5192920853161189796119410466488524),(319,1135012121605800084),(323,77380587561800836117282978),(324,138554573168781),(326,13577312602188096593959),(327,86441664311034065799340054),(328,881448370657337264750505599044),(329,9298059812248247607377),(338,1139536614571606189),(342,1819512527466668073),(346,119860593524822),(349,900785902145167385),(362,11953940565911115702276),(382,12080840745),(394,126035017979635242799349786),(397,4503234731599910820776388678795406),(413,8633927506343123763357),(415,9335106447525364908189),(426,14093884496543291498527),(432,4686035998007800537158),(437,7822126636516986896468),(440,125906699329705),(441,222108194734179),(442,887298196832829572),(443,896305396087570564),(452,59489889652982095774036266286032928806),(453,12027736546106405347334),(460,1026932878649892996),(461,103367843513969610435764303),(462,1026937276964839556),(471,13503584177088541343790),(473,13826064583),(474,13423403142),(475,13826056326),(492,314474553374925536918040666185),(494,15053020595190753755202),(496,923326993851793540),(499,932334193106534532),(502,986377388634980484),(504,119860593524899),(509,32519705027659348935003224510071125509804759826468),(515,125359158239381),(516,887303695062114436),(518,1031441426146336915),(519,12618126940854452674582),(529,562209947727087625842204203496954823041094),(539,124826276857160326758129737),(540,37783396443445195127889940),(541,123314603042287727034376258),(543,12148121748),(544,500916249433740747871160036878566971506754),(557,8634089656273023344775),(572,3088753),(575,102762421323925919113617413),(578,19275672131039408277628379748389519372),(610,109959283744857),(624,633896030576569881606447734944),(645,105181121517887267174752284),(661,1135030266232471708),(663,240188780772721991280060792854),(666,122408425186410819356295234),(678,2555846082366163931527589801771038),(682,15034212510),(683,1376377),(691,1139534415749677217),(693,92367097765961),(694,633901773564607956040443175088),(697,13208413748962578186278),(700,38388006855147505152417814),(710,13208413752811003355174),(713,517285692445250616277695290870702271012946),(740,65289668996512139671306309),(750,314470019275912684102266372134),(751,9298185900392691990595),(756,855787295843983507),(758,128108407095337),(759,1616858794464968792),(776,13429788193594314358860),(777,13429734148748914294828),(778,13429788193594314162220),(779,13429788191944442740780),(782,9445872508950931939516),(785,9445872508401712857269),(786,36574286156390377808486408),(787,13872496542763081990217),(796,13503521126143398363182),(797,84122774044798),(799,16040706222),(827,15790962430028167135282),(867,7748766872050519959116362566647870),(872,1751936540138848260),(873,106389936675054051691593757),(874,1769950938648330244),(875,1787965337157812228),(876,127243722573444371188432916),(877,32038858743756181790359570),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,107598678076773038304157764),(882,126035128795223068785541180),(883,314471832406338143370275766292),(884,3547445),(885,14020097521899197530204),(886,13208413748962577801223),(889,3350805),(891,3252503),(893,314474552895283167754157989920),(894,3350807),(895,3449113),(896,3547417),(899,3350811),(900,886453928013460644046087454726),(901,812121612837113087063264665670),(902,3547421),(905,3547423),(906,3252517),(907,3350821),(909,3252519),(911,3350823),(912,46246984079985756242370642),(913,1769946542883889170),(914,1783483730447679532),(915,314470925933311828438882189343),(916,8560185559446818193543),(917,8560194582591139020881),(918,14352044320389790793794),(921,14499618272979467206722),(922,14794766178158820032578),(923,14942340130748496445506),(927,312047864918742110069964463629549589350593176681988102),(928,3252537),(930,15385134060406556999730),(931,129202415255684),(937,3547457),(938,3219805),(940,3252549),(942,3252551),(944,11141300287),(945,3481929),(946,3514697),(947,15532708012996233412658),(949,14610298737421724516418),(950,3285359),(951,3318097),(952,80273342496875),(953,756685010740740136),(954,12433582936723997425730),(956,1026900988382969956),(958,14093884498193632993367),(959,12617996332616766791702),(961,3514709),(963,10066845735),(965,36574286196927723666481184),(967,7748766879002470651731933452345438),(970,900800198816596040),(972,38084705520614419095715870),(973,954843394345042004),(977,3023201),(978,3514721),(979,111225861386506744800010288),(981,1134987379439861884),(983,99515734925349),(984,3121509),(985,37783396483985289228517444),(986,107900909459610304393134148),(987,3449191),(989,10201530409),(990,1139543212715417820),(993,80273342496894),(997,1080944183911415920),(998,80273342496854),(1001,3121521),(1002,77681785940487368946647176),(1003,4464580491881843695638),(1004,80273342496870),(1006,15237560107816880586802),(1007,684627416702812184),(1008,1008886589873487968),(1009,810728206269186100),(1010,657604719426961424),(1013,38388006850629059836379167),(1014,77380587593325485431103688),(1018,103366958029716727928528918),(1019,36574286151890077655572502),(1021,3481969),(1022,31133566489239492302766102),(1027,11806488197315359408159),(1028,1026920232118288521),(1037,119860593524856),(1038,8458022326779910829354518493823029),(1040,99516809420947),(1041,972885831676248197),(1055,63145712906401119509957550316957696044),(1059,1139534415078695060),(1060,887298197302730884),(1075,12986944725439730024479),(1077,314474552969070144048996196384),(1078,84122774044792),(1094,13208377720165357969481),(1095,711649014467035166),(1108,841837009926003066741935742996),(1109,102762421323925919114084425),(1110,972861642218053641),(1112,14020088513050473963580),(1113,86871083065377),(1114,125906229469332),(1115,54708505568571483967103049),(1117,13245334269153927553118),(1119,761196308224704647),(1121,77380144799410671112683673),(1123,8301940149613870915732),(1125,67707668079102794858152084),(1127,842260551560233107),(1128,1080968925809049744),(1129,13577366650332836864017),(1130,62870599741582824055120008),(1132,65289410611503914898604180),(1134,1139534415078301844),(1136,9445746396616225054880),(1140,72846082639502610793832584),(1141,314473645795076575262272897056),(1142,6957124016109687217982421898657845),(1143,3813571724292565620351950381252244871923834884),(1145,7416248718502241697832),(1146,12654961887705280823366),(1149,2231322579063310946033274303594518),(1154,954873080286224471),(1168,125358553636981),(1170,3969690553638714945877731433676775144420655140),(1172,810695766582026292),(1174,900818887359651892),(1175,981897982155882520),(1176,8052963392049588138169152433209348),(1177,959366236768223379),(1178,122407650373614628820762655),(1180,1080962875139153972),(1181,1026930674659663941),(1182,626468390488449557598181802143),(1183,574469467638996422422275620996),(1185,38388007003775639510253630),(1186,131949516365897),(1187,99517144924293),(1189,1026930674659958889),(1254,103366958043230825345597513),(1255,103366958043227526810714191),(1256,123159530381401),(1257,999895335282401430),(1258,846776247090651269),(1259,1720444885033271358),(1260,12617996333166656921622),(1261,1720444882952806462),(1262,8302034728504513470614),(1263,3416421),(1264,13171484235866900856880),(1265,3383639),(1266,103669226351078687398985736),(1267,3416445),(1268,2535603292888472296343975930331168),(1269,2535603292888878138225496202870816),(1270,14093884496544566927422),(1271,8412616104406569263134),(1272,287230502265566441726428758036),(1273,8302039248048467902494),(1274,972894627433619589),(1275,103366958029716727928602697),(1276,3383679),(1277,3137917),(1278,314474553190408551085338230815),(1279,2535588436701712375976671587041316),(1280,2576175539736601708340871393149008),(1281,8744567407048492089396),(1282,8302007698110253547656),(1283,13208364209916567396422),(1284,977365239832674376),(1285,977347095474798616),(1286,977365239832772680),(1287,977347096280104984),(1288,8006697660041149349940),(1289,3137913),(1290,990910679572979865),(1291,3137877),(1292,115759333097460067172139039),(1293,12080578601),(1294,8412670170691841892436),(1295,2271904730338006202848682145497134),(1297,38388006895683748747452445),(1298,314473646274705433077383626784),(1299,103669669072943054303297556),(1300,2352992273350557568511282491457556),(1301,318541185977412686956187226029941211709588),(1302,106389936675054051826204704),(1303,1013398437113036830),(1304,977365238222061640),(1305,977365238222078024),(1306,2941271),(1307,3416405),(1308,2892117),(1309,1139543212447015108),(1310,240188780772721991280061104160),(1311,3449173),(1312,120960776314949),(1313,1013428677710029001),(1314,977365240235425864),(1315,8006598580850152505374),(1316,102762273749972779681742868),(1317,6863004042621361627236),(1318,314470925933343354736590848032),(1319,8412724170455587283040),(1320,14462382474972792766470),(1321,689132662241525788),(1322,8117540287063462060180),(1323,7969952816526467080339),(1324,126035202690291252641546290),(1325,8006589573650897764380),(1326,19275915559573569796066474858685693972),(1327,7379386762146062336052),(1328,13208440776058035019846),(1329,689132664657707060),(1330,107598936367218867256721444),(1331,689132665060360244),(1332,13171484234767120597040),(1333,8855126288044705611828),(1334,262470492037476332793191841836),(1335,117110606307475),(1336,104464947265671),(1337,7305671843998910709895),(1338,1153060607593193629),(1339,65287861030954679275782280),(1340,1139529467276009625),(1341,1053947328648847525),(1342,80273342496888),(1343,2793781),(1344,19275915559573569796066474858350149652),(1345,139100368904340),(1346,139102516584605),(1347,104465350074518),(1348,725165861937872926),(1349,127554691555464),(1350,3449209),(1351,4464580490782332067860),(1352,3383655),(1353,1720444883154198590),(1354,1139543212245655772),(1355,1044931881915850887),(1356,1819512527466643500),(1357,314474553079809160784839688240),(1358,1153060607928737949),(1359,16040648878),(1360,1535794001172299864),(1361,77380587593332631719485609),(1362,945889557857503962288917823510),(1363,13872496542763753078857),(1364,103367622126017478889357334),(1365,12618144956902162473030),(1366,38388007003775639376035900),(1368,972865490711117959),(1369,7969952817076222886035),(1370,7969754636151019479173),(1371,1044961021927170212),(1372,3449175),(1373,3137879),(1374,14130629347210840129606),(1375,3449161),(1376,2109610787560398836092709978243080),(1377,2109610787560398836092710112460808),(1378,1139534415280119956),(1379,125906229502109),(1380,76171182126846890114384068),(1381,76171182140357687318487176),(1382,9335106447525834768546),(1383,7969808679346279424133),(1384,2150183033198643116711202311913476),(1385,63145550647122476797166260155119534116),(1386,103367843486943064869191750),(1387,255046176716743414041964478484),(1388,1855549574715605080),(1389,126035128849273411341033549),(1390,3121495),(1391,3514711),(1392,103366241001619),(1393,1720444885033213983),(1394,1031448024491663561),(1395,102762273731957281459183645),(1396,77380144799410671918325920),(1397,314466089824209518745889587232),(1398,14020088513050675388461),(1399,106389641527148872540094481),(1400,2576145825245727513670405222244369),(1401,3121493),(1402,67102393593621030745907350),(1403,8412616116498780954676),(1404,114852565098911131373248581),(1405,21103847432788343701251629107351101460),(1406,70125667467947571225632921),(1407,2535603292888140214412753074626580),(1408,309521886043754414385807376404),(1409,107598936367221066481573956),(1410,13208332683068834390054),(1411,8458230324885248585012813404741700),(1412,12617949317),(1413,12752044055),(1414,66497856775238581375606917),(1415,1720444882952634419),(1416,7674552683927042113669),(1417,1044961021926867077),(1418,62870636653085369849487502),(1419,12654903335411560087584),(1420,72845455256526777146785932),(1421,1022571721747150195846537592854),(1422,716158662482231443),(1423,102763306749625409193877524),(1424,61149051897978828111922237476950573104),(1425,72845455238512379174199438),(1426,1720444884831887391),(1427,114852565098911132782731356),(1428,1139534415078531225),(1429,53199193175658590463164552),(1430,940942028867007175288410374204),(1431,12618253038345417015366),(1432,11806425148020893155345),(1433,314474553079800153585719427120),(1434,13577871053491706593328),(1435,131949516365925),(1436,9298185943824139460677),(1437,37783433260371048564957213),(1438,97318054715526),(1439,1139534415280120004),(1440,812122821762932697843678453768),(1441,123314344747336099095494722),(1442,14093884496544566927454),(1443,12147204133),(1444,2150128559605231334346751075393563),(1445,3137893),(1446,71030037286159389979115605),(1447,314470321470415540720478142508),(1448,3137895),(1449,130869466744369514490789896),(1450,102762421305909871135719444),(1451,2576175539735679267542296971943956),(1452,314474552157359355011298205716),(1453,76167972019519914704175189),(1454,98966516506685),(1455,846776245882503288),(1456,138553766912117),(1457,125356406153333),(1458,8412616116501197168692),(1459,125906229371013),(1460,279807698323500495343442067494),(1461,7969714103204348756103),(1462,13208422760010325221446),(1463,77380587521266241387438240),(1464,3481959),(1465,7969898751339095335045),(1466,3189150858733424164177580376726053472253952017),(1467,9298185943824139755625),(1468,138549069316191),(1469,972865490711134341),(1470,107598678099293235598630948),(1471,140754468438109),(1472,3088727),(1473,810732055700734004),(1474,1724945185521860696),(1475,120960574455877),(1476,126035128867289459990429732),(1477,106389936675054052161806368),(1478,107601666485341776270606372),(1479,103366240837765),(1480,103366240018453),(1481,138552693170293),(1482,1153060609002873020),(1483,1153051262751047804),(1484,1080973869248733255),(1485,314474552489441286234153926688),(1486,972894630655205529),(1487,38386973850990726257033248),(1488,12751003671),(1489,106390158035981287140098077),(1490,106390158035981287140532256),(1491,67102393539577835217404049),(1492,6896645734235006202061941484699668),(1493,21103847432788343848839105142306635796),(1494,1026918033095172228),(1495,38388006981251043833643039),(1496,114852565098911130903347229),(1497,1135011021691650204),(1498,12147916837),(1499,125906229297285),(1501,65289669037080275546341511),(1502,990910679572979869),(1504,1139529467276402889),(1505,1153060607123431581),(1506,77379554481080115246923921),(1507,120960776315013),(1508,115758115495227372037423126),(1509,7969898756287098986646),(1510,14020097521898996146236),(1511,1711436585662906427),(1512,14020088509750529450013),(1513,12544308438262711230531),(1514,307042983687519092713074475052),(1515,3925099953606785422212565201455916912747094048),(1517,13134604256868827963428),(1518,126035018222853264996188210),(1519,13208337187768711176199),(1521,7261974179330826700152283356323872),(1522,107598678076773038438522948),(1523,210015244607582),(1524,210015244501051),(1525,13208337187768912502791),(1526,72846340826363998915141768),(1527,140754468700269),(1528,12618036865012607426579),(1529,108312969494662),(1530,124826092403238635821482034),(1531,12987079838376353505309),(1532,1026940575633997924),(1533,13577312605488242302993),(1534,299616552193149978855814496264),(1535,1031441424804290713),(1536,1720444884026376251),(1537,792726454291046533),(1538,72845418376549429549342860),(1539,2271899778577775274351287710793772),(1541,309512818362206001125778497556),(1542,63473212927221098099327446318045315116),(1543,972864940955279495),(1544,812120101569158100485777981445),(1545,1085487370991116408),(1546,8412688192242478907524),(1547,1134993975838253151),(1548,2576175539736011349473519827648544),(1549,7859218291844841676948),(1550,108202919607636519910301769),(1551,12581228961202705154098),(1552,21104030021517404974869058380454166548),(1553,108202919607636520111628361),(1554,959366236432547868),(1555,72845455265533976401526924),(1556,14020088509751603462235),(1557,972894630655205523),(1558,106691983639995675218427924),(1559,2352999702804366491168061698342932),(1561,1720444885033402462),(1562,72845455265533977341075596),(1563,8634035592734180655261),(1564,15089670863666976956420),(1565,107599010100150317097787465),(1566,8301940149613870915734),(1567,13208337187768711651407),(1568,14462814868921438027822),(1569,9445872508950931742893),(1570,1896081971361939544),(1571,1013430876733087897),(1572,299616552193190517850537328672),(1573,255046176938117856474140295190),(1574,1031427680908943508),(1575,139100368904345),(1576,1031441426146336916),(1577,309521886338924840862032855069),(1578,14757530380152145592326),(1579,103366241001625),(1580,77379554463060768935116959),(1581,940945655644529074519124279397),(1582,14966907014),(1583,14093884491596093440062),(1584,7969898762884168753285),(1585,117110136406169),(1586,14093884491596093464607),(1587,125906229338245),(1588,6973648475517619568776),(1589,7969898756286629200020),(1590,1031443076219478164),(1591,6235720156976914792593),(1592,6235715653377287422097),(1593,12986944728738600517663),(1594,1139543212447015076),(1595,77380144799411771899814089),(1596,2531777676515951593358448545334017656392408331189215182852),(1597,38388007003775639376035869),(1598,959377234703327385),(1599,1324083581899038729),(1600,1044928033289609351),(1601,13872496542763082096728),(1602,4320638572782744282642930532679768),(1603,2695489),(1604,117110136447109),(1605,99517144965253),(1606,13872496542762947772489),(1607,954862087519248519),(1608,1031423831812808851),(1609,103366958002694580072947734),(1610,72846340934460285912645768),(1611,881448370657337264749968695332),(1612,972888031169290375),(1613,163423802254450952530827460612),(1614,10603995231),(1615,1139540463197847709),(1616,14020088513050675216429),(1617,1720444884026613847),(1618,1013420427815624854),(1619,2576128491667288936085707345477676),(1620,8634089656273022886021),(1621,12986944728738331992096),(1626,8412575584107504058500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703291,get4 s2703291 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703291 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30614182790cb9 0x162c31585bd0bb9 0x4be04681628197 0x1c6c113416f83ce) (w 0x5bc41a41c98e4a 0x2eaa0b7c88110ba 0x30ba0fac5390952 0x58a12bc53309ce)) (q (w 0x2ad44368a7d00fa 0x9e62c58a5c84db 0x7400980190fc1 0x1b841ee4283931e) (w 0xb662598ad48583 0xea63d086691889 0x139427a86b510bd 0x94c01a824c87fb))) (q (q (w 0x100625b849c87ff 0x276217ec2fd0015 0x1e4c2834453895e 0x104c32544878e5a) (w 0x1f9c4fc86310d7e 0x100225ec7ef0ff6 0x2942283c5450742 0x35464d45618daa)) (q (w 0x14dc299876a8b3f 0x253c26189628c3f 0xdec16044c3920a 0x44426684928c63) (w 0x49424f46478722 0x17ec35846498a92 0x1a2608982e88ceb 0x1bbe3b5875d0715)))) (q (q (q (w 0x38c085843910f9 0x58c06e81648e07 0x4cc09c87468e0b 0x1c4634989ec8e1f) (w 0x112a392c62b1535 0x14e42a283f70eea 0x1e9c0fe864f1946 0x112e49b85f10c56)) (q (w 0x2982304c60914d9 0x4440b2472f873e 0x1ce61d283be8e63 0x56a39dc113118d) (w 0x43c3a3473d8212 0x17c0c0474b81fe 0x2a02fc01500c2 0x1ad44dd4061812a))) (q (q (w 0x155c4db418189ca 0x1d4617d89148e9f 0x9844ce8a4b0b45 0x21623b4c5fb04c6) (w 0x4dc5024775860e 0x20de04984cf0f9f 0x1da2473c30710b2 0xbec34889150cf6)) (q (w 0x1b3c3888b96920b 0x76441882cf1366 0x247e4d485fb131e 0x30742d9849b0895) (w 0x18ac4f686c50cd6 0x20c416789b30b8a 0x2a444f189a90556 0x239c4ac444b93f2))))) (q (q (q (q (w 0x25b41ad847104f2 0x38c089820305ea 0xb9c33d85bf0e1e 0x21643b48b0905d2) (w 0x98417d8307122a 0xc7c4bf89a904c6 0x2e2c4eb818091cf 0x239c4c7891f0a72)) (q (w 0x6064bf85fb063e 0x42c0ad824505d5 0x21f442c8915026e 0x73c0ea82fb113e) (w 0x6041b481bd038e 0x1d4c4fc82ab0896 0x1fec3f887a50fe6 0xbd20c0c97f0fde))) (q (q (w 0x227c3ba8245826e 0x6060c0834d06a6 0x241448a85bf0ed1 0x2ea2473c9a905f6) (w 0xccc4b689bb08e2 0xba443e80e30226 0x247e18f85fb18ae 0x239c3f38181137d)) (q (w 0x239e03183b68303 0x9be13782750b2d 0x12dc42c809312b1 0x23a2510c97f0976) (w 0x5840f682d111ce 0x25b44ac81130e76 0x12cc25684b7131e 0x2884183885912fe)))) (q (q (q (w 0x129c1f5826104ba 0x1c920c0c7510302 0x6044db47258b7a 0xbac085834a8303) (w 0x976131825d05ce 0x2c7c2818c0b183d 0xcc4536473b8666 0x6060c0874e91cf)) (q (w 0x31c21c4c3a50711 0x1a7a3a7c0fd0262 0x21f234ac69509da 0xd142258369039e) (w 0x28dc3fd825d123e 0x1fbc1a682e70ea6 0xbd43f987e90fce 0x19f42568b4d0d22))) (q (q (w 0x245442c8c6312da 0x155c17d8307048e 0x26dc0c085bb0556 0xe220c0c97f137e) (w 0x23a2123c9e31522 0x8fc2d3444b8992 0x1da43a842438486 0x1da62e685bf11f2)) (q (w 0x133c4bf83a512b1 0x8b43a582ea90fb 0xc1c11f891510b2 0x6060c0855705f6) (w 0x8fe27a84a90abd 0x1a820c0c181136d 0x13a45a748598d26 0x27343388c1c91f3)))))) (q (q (q (q (q (w 0x1df44068ab90f6e 0x14e42ae491f8a72 0x294622184b11443 0x22c4326835f13d9) (w 0x2dc44f387d1101e 0x18ac30087b91522 0xd34122435f8d26 0x18143018a6c94bb)) (q (w 0x2abe57988aa9537 0x307258fcabd1689 0x2c7c40686710f6e 0x2e5e1d2862b168a) (w 0x94a5d4c37f0905 0x13d445b4bb980d2 0xf6629c83d8916f 0x2efe2cc820f0b29))) (q (q (w 0x14f629e86350d7d 0x1daa082c13b0209 0xac2cc4bd98a8a 0xdf4148856497c3) (w 0xd3c600437d887a 0x17ec1a28c9e9803 0x302e23285809813 0x1b5a60fc2bd0ca1)) (q (w 0x49c3704c3188ea 0x1a4c5a24c458246 0xb4e1698314993f 0x181c34f83f50c95) (w 0x1fbc3fd87e913ce 0xd441a78a98862b 0x1dd63ba89b69533 0x2dc3a58c710461)))) (q (q (q (w 0x98417a81b900be 0x4dc1f783eb04c6 0x22d44ce405f8eea 0x89411685730e96) (w 0x6ea05bc775136e 0x12b40dd4cad88e2 0x25b20ddc67908e2 0x1dd44db81130e06)) (q (w 0x8943b089ec8e07 0x21f460e85b90cd6 0x1dd426789590c56 0x21f6111824a8ec3) (w 0x17ec2fe86c90ad9 0x1c7c113456d8302 0xf7458286ed052e 0x1a4c0dd8a4b0d82))) (q (q (w 0xd342b689bb04ba 0x10044d982f50a82 0xe943b08c93016e 0x2a444fc89a90a0e) (w 0x11c43f487e713c6 0x25644b6814f169a 0x98425384cf0996 0x1dd449b85f104c6)) (q (w 0x1f43a540b7936e 0x53e3ba815f02c6 0x1d2c0ddc0e10e8d 0xd6c0bf82f5045a) (w 0x322c387814f03c6 0xfbc13182611812 0x5fc0dd425d8eea 0x78c0f4807d010e))))) (q (q (q (q (w 0xfbc131814f02c2 0x32244b6414f8eea 0x1dd44db8b4d0e1e 0x53c38189ba8377) (w 0x25fc0dd80b704ba 0x26dc3a88061012a 0x256205bc9bf131e 0x17142e589b303f2)) (q (w 0x26dc0c085fb0bfa 0x26a405b85bb131e 0x28b40ec8830816f 0x2dc4db843308ce) (w 0x19ac2da414f8cba 0x26a40fcc62b168a 0x2dc29c8245044a 0x9763ba89f91522))) (q (q (w 0x9741a68c5f1351 0x9764fc80b70a72 0x17ec2fe85e7029d 0xe244d4414f8302) (w 0x278c05b8245044a 0x26a20c0c7751522 0x6041a689db139a 0x9744d9814f12b2)) (q (w 0x27e44f180b70a72 0x53e3f887a50fce 0x20c4577825d0f39 0x1dd402f81bd03c2) (w 0x156c2a989b70966 0x26fc29c83ef07d6 0x1f9a02fc34d016e 0x12cc33f869104ba)))) (q (q (q (w 0x6064db80b7137e 0x14a433d8a4b18c5 0x19d43578691068a 0x9843678557029e) (w 0x17ec1f783e504c6 0x26ec320855b0eea 0x26dc259805f1286 0x245405b89bf0a72)) (q (w 0x178c4ce405f8302 0x53c348867b120a 0x26fc4db84b30aae 0x17e02f89b3016e) (w 0x1d1c541817f01c1 0x26ec1168c8b0e96 0xd4c0dd894305ea 0x98c130835b0aae))) (q (q (w 0x26dc259877507de 0x227c05b89bf0a72 0x17e4db875100be 0x25fa05bc0870e79) (w 0x4440b0405f80be 0x16ec3b489a8829f 0x167a02fc9b700be 0xeb4250417f80a6)) (q (w 0x2a720c0cc450dc2 0xa4423e41bb8d92 0x1e5c284425d870a 0x2ac1db42618e6a) (w 0x98e1e880cf085a 0x2e2c20884e70ed5 0x11c4516849d1956 0x183c3504291895a))))))) (q (q (q (q (q (q (w 0xc4e18981fa86b7 0x20fa1c4c7930a11 0x1cb453687c10d2e 0xe26396838909da) (w 0x7ea1f2c3090015 0x32b41ee43eb8dba 0xfbe2a085450d26 0xe2a1adc33106b5)) (q (w 0x1b843ae80db17ea 0x1a4c20d83dd0ed6 0x100602989f91866 0x1eaa11ac2350409) (w 0x1784331442d80fe 0xc8c1c445098c32 0xb021c4c4ed14da 0xf32294c3810742))) (q (q (w 0x29d436786550ca6 0xd142ad84e507fa 0x13d442f84f71076 0x15b6627888487fb) (w 0x2b4437e80030259 0x139c1fc80051686 0x17ee62788628be3 0x7e60fc878718bd)) (q (w 0x3d427785010581 0x78c0f688188bfb 0x198e2b688608ca7 0xd5233ac37b07b9) (w 0x1a641ee43558d36 0x1a5e36286c30836 0xeac3158ca315a1 0x106c1304703874a)))) (q (q (q (w 0x1c3e36186c50d32 0x1afc189841b0e6d 0xc4e5f3866f161e 0xc3e34d830f0d85) (w 0x57a337c3730fb9 0x13b43b5469b899e 0x17842d3473d89fe 0x10740d447478c32)) (q (w 0x6160c481850bfa 0x5fa0c4c67508f9 0x278c23e849d005a 0x1f5c3f487e7146e) (w 0x12b4238867d0d22 0xe9c294417f800a 0x78c431441d86f6 0x243436489168a53))) (q (q (w 0x1ae4315866e8ceb 0x1d2e09c87aa8cdf 0x1a6a3a8c42b0cb5 0x3a42fe469b83c6) (w 0x1d7601183c48bfb 0x2b2132c05f04c9 0x17c27040ad80be 0xcfe02f833e89c3)) (q (w 0x2b2219dc05f0675 0x17c13e476180be 0x1da602f8a7a84fb 0x4a3bac05f1599) (w 0x17c00c401380be 0x7602f801c8033 0x30da103c05f040d 0x17c49e479380be))))) (q (q (q (q (w 0xa1e02f82868f2f 0x32a222dc05f08b5 0x17c515483180be 0x1d761fa875c80bf) (w 0x74c1ee83f30ac9 0xb40028c9b0dc2 0x227e1198556907f 0x241600280d50ac1)) (q (w 0x1bcc64980d501f5 0xb400283dd15a2 0x24de00987e2922b 0x29b249ec13d05e9) (w 0x2f3c2568ca1195a 0x167a4acc67d13ce 0x1a9a4b6c0050256 0x120a3d7cb890f5e))) (q (q (w 0x2d6c34d497f8bfa 0x217c4ca8b7912be 0x263e00e87aa8d37 0x3941c2818107b9) (w 0x11fc240847d17a6 0x11fe256867d08e2 0x3d407483ad0dad 0x278c240876b0942)) (q (w 0x1fa43f38a3715b6 0x2676256867d08e2 0x1a443f489e70f5d 0x28dc45547af8c02) (w 0x24c2f38c949353 0x5841cf8b2e9367 0x26de267809311d2 0x118c64a84070afd)))) (q (q (q (w 0x178c2d249bb8bce 0x6449b49bf842e 0x7fc1754937803a 0x84c30d85a69457) (w 0x162c2cb461b8bc6 0x2d418d81b894eb 0xc1c41e431b826a 0x2a765ef870894f7)) (q (w 0x2b2610b85e50b49 0x3a44ce86ed107d 0x232c0ed89b1110a 0x327445a8137134a) (w 0xb5c4e5890110c2 0x38c2ad889f08ee 0x1e943f38a91151e 0x2f4c238847d0fe2))) (q (q (w 0x19f434887e9146e 0x14dc2998307095a 0x267617d891c907f 0x644c7483f907e) (w 0x133c46c498f8026 0x2b36183886091b3 0x265c4b089b71389 0x20fc23888ab0f5e)) (q (w 0x1fa451b8a8f01c6 0x19f434887e713c6 0x26945668557095a 0x2a3c0718557116a) (w 0x20fe0f488c68f5f 0xc1c4dbc2fb1089 0x2c3e183884495b7 0x1ebe17d87af1239)))))) (q (q (q (q (q (w 0x23a2597c0e3151d 0x272a5a6c4cf0126 0x18642d347af8f5e 0xe9c2504b798bc6) (w 0x21fc1a28c4c97a7 0x78c4634bf5933e 0x30de0498a049813 0x32a64318c0910dd)) (q (w 0x16624d9c4cf1365 0x133c4dd4caf8b16 0x32741ac82449377 0x28ac3ba89010452) (w 0x227c54780e305d2 0x24ec52280749963 0x2a844d2847d1156 0x12b433e8471116a))) (q (q (w 0x322c31d8b2f1277 0x1ebc5668cb10aae 0x2a862f185a08f5f 0x14a6544852910e9) (w 0x2472544c08d02c9 0x257a3d7c2fb0f5e 0x2cbe47f8995118e 0x94a658cca910e9)) (q (w 0x942659c2cf0bce 0x166a65bc2170bca 0xc1c4284cb98c02 0x32f618387de9977) (w 0x32fe04984cf02c1 0x29c2660c33f0d65 0xb2c1324a718272 0x179c1278cc3858a)))) (q (q (q (w 0x302e2678c0a849f 0x9925e9c12b17a5 0x2b1c662c35906ae 0x281c11289a505ea) (w 0x229c09089b10b72 0x106420f85470942 0x162c3844cc791c6 0x2f4c4d883a51993)) (q (w 0x231c45a8961134a 0x1c6c43081e90216 0x331c3cc873d060e 0x1a443f389e31522) (w 0x12b433e8471123a 0x252444f890109b6 0x221427a899709fe 0x26c23ccc7af0a06))) (q (q (w 0xe0436b81291926 0x11c42568bd31292 0x1e6617d8798998f 0x2b3427b856d1339) (w 0x332e3d787991396 0x17f465f8bd312c1 0x2524256847101c6 0x113c15380b897a7)) (q (w 0x269205cc3cf00ce 0xe7c384858b196e 0x1141168a710172 0x24c65f80ff0f86) (w 0xde46638a4512c2 0x1f9c51b8a910906 0x12b433e84710fd2 0x240431d89b1132e))))) (q (q (q (q (w 0x32fa65bc8a7113e 0x1a424ddc0931376 0x19f45e98ccd996e 0x2404645863b095a) (w 0x151c3b581ed113e 0x229c49a871d09b6 0x1404665899703c6 0x2b343cc89cb0ada)) (q (w 0x19f40a989490f5e 0x331c4b04935895a 0x32dc51b8c0b0906 0x12b433e84710fd2) (w 0x1a440d1871b132e 0x19f43b5854d17a6 0x136c2728531095a 0x140466589971292))) (q (q (w 0x322c31d87af0ada 0x240456687991396 0x1dd226dc935113e 0x8941b8824506b2) (w 0x238c50385b9134a 0x107c2a388a70bde 0x26c4256867d0832 0x136a20cc89f1202)) (q (w 0x12b433e841902a6 0x26743cc89cb159a 0x291461b89608833 0x3e4482441f932e) (w 0x2e2c0e9817e89b7 0x12b433e84710902 0x15362f383d082ff 0x157c3ccc1bd1195)))) (q (q (q (w 0x2a3c3f880e30f4a 0x12b433e84770d22 0x1ebe3eb81210ab6 0x1fa451b82fb02fd) (w 0x19f434887f10f4a 0x844173417f895a 0x764233881e926b 0x6400f4bd387a2)) (q (w 0x2622605c013003a 0x17a61bc90d116a 0x1dd43594cb782e6 0x40c08a87de998f) (w 0x32443f24ccb9076 0x1f40468087105a 0x1f40b987e2999f 0x22bc0ad805f010e))) (q (q (w 0x33462678a0480bf 0x334e4af83a5135d 0x2e063488b810939 0x11c41d0841d12fd) (w 0x25fe27784ad0cfa 0x1eba66acc3d12bd 0x2f2c4b04cd789ea 0xe944d84a45948a)) (q (w 0x32fc24e896119b3 0x265c3f3812113c6 0x11c466b86910fae 0x2b3420c84ad0cfa) (w 0x336e071889f1202 0x50420c817f1275 0x2404645863b01c6 0x258249dcacd113e)))))))) (q (q (q (q (q (q (q (w 0x1eb465f89e313ee 0x11ec27b8599132e 0x80c4d8858b1276 0x322c17589a50c76) (w 0x336c4e58663116a 0x12b433e847101c6 0x240456681410832 0x1eb65478663913e)) (q (w 0x272a49dc1210fad 0x240466b84f70ada 0x1c74666456d913e 0x12741d587370ed6) (w 0x2524256867d08e2 0x7b420f89b10cc6 0x13bc4b08cbf021e 0x29140f488850a02))) (q (q (w 0x265c44f89011276 0x1eb420c8acd0ada 0x54e256867d02a6 0x26c40a983a51701) (w 0x1064256867d08e2 0x1794395886682a7 0x54c4ce44198be2 0x311420883dc82a7)) (q (w 0x3bc2b18ba51956 0x50e1b785390286 0x12b433e8c4507dd 0x15b6116893c883f) (w 0x2a1a331c31d04c9 0x1eb63ba872b998a 0xb145dc49018686 0x62249dc1470452)))) (q (q (q (w 0x56a0c4c5fd0dc2 0x32da4a4c07d026a 0x3a40c44a458262 0x178c111418981ea) (w 0x32625c0c24b04a6 0xe043184ba5899e 0x4ec09e87e08c63 0x251c174843f0f5a)) (q (w 0x14e465d4bb9918a 0x3bc3704cb782a6 0x3640fd4cbb81ca 0x2f3c37585910fba) (w 0x19f4016847b15a2 0x1f7a0fdc7370d26 0x251c3ec4591928e 0x3940778181179f))) (q (q (w 0x278c25684710b22 0xc1c2c8418186de 0x164609e813b0aae 0x16642ca802b041d) (w 0x83e42988550b16 0x77c0ce89d30675 0x60443c88cd02e6 0x83c65d8045075a)) (q (w 0x7ec23e84e50a06 0x28dc3f3889f08e2 0x150429889e713be 0x1a4c6568cb70a8a) (w 0x1fa41b783ef0e2e 0x19f425681530d22 0xba20c0c557116a 0x336e4e98ccd8676))))) (q (q (q (q (w 0xc1c420883b03be 0x32dc29881810872 0x11c43f389e30942 0x164433e84ad0d22) (w 0x266465d8ba88303 0x60464983a710aa 0xfbc2ab8a37116a 0x1f9c4f184a106de)) (q (w 0x54c34887e908e2 0x152453d867d095a 0x4ec3ef418182a6 0x33142b68a870b23) (w 0x251c174843f0eea 0x21e253dc84110be 0x21da5d4c9af1506 0x20f265dc9a31506))) (q (q (w 0x33761838a7b94f6 0x54c2a485570302 0x83e38b820e8303 0x11c400283ef03f6) (w 0x279c4ef87e7113e 0x1fa465685450a82 0x1a4c33e84ad0d22 0xdc20f471782a6)) (q (w 0x1a443f4871701de 0x22d40a984ad0cfa 0x83a01bc5570302 0x1442983ef06fe) (w 0x1a443f489df113e 0x83e256867d02a6 0x5140778625083d 0x1a443f48037041e)))) (q (q (q (w 0x22d4256867d02a6 0x332201bc5570302 0x51642988550dda 0x67417781751495) (w 0x22640ef89d30676 0x5d645a8a2b10ee 0x1c7c0a2841f070e 0x10e4272836d07de)) (q (w 0x11c401b8a8f0906 0x2a443f48a37113e 0x12b433e86910fce 0x32dc0a985490a62) (w 0x60409088b50936 0x15242ab8cdd0aae 0x18dc1c4403782a6 0x2b2442941818e22))) (q (q (w 0x1b8442583dd070a 0x6761bc802d0c62 0x83e662833b1269 0x4f40ef838993a6) (w 0x20f4665883b0ada 0x10e4183884110a2 0x38c2a485390a62 0x18ac42d441f82a6)) (q (w 0x8a4113824f0b1a 0x2c2419e87750516 0x34c08e82150066 0x212c420838b0dc2) (w 0x1cdc38e83dd15a2 0xce1b687330eb6 0x374127c90106e1 0x841c3811d10a6)))))) (q (q (q (q (q (w 0x21522c6c84108ee 0x15142a08033075a 0x189464988548c4b 0x12b423884770942) (w 0x20f42c68a9113c6 0x93c0a246258a92 0x217c31281210936 0x2a4444f8841107a)) (q (w 0x150439b871d0a92 0xc1c1b681530a8a 0x1f9c20f82610306 0x150454783f90a72) (w 0x38c241836d0a8a 0x1a443f48a3708e2 0xdc33e84ad02a6 0x18cc36040378aae))) (q (q (w 0xdfc54c8613028b 0x7ec65089590dd6 0x27e44f3847108f6 0x12b465687370f8a) (w 0x254a0fdc6930cfa 0xe2a127cc37118e 0x1e00380d917ba 0x40158caf0715)) (q (w 0x22d4127800701f6 0x2f3a003c14113be 0x29143ec436d81a6 0x8443c889b119a) (w 0x324c45f836d01f6 0x14c44f184a1000e 0x1514399875b0d26 0x14a42a08141000a)))) (q (q (q (w 0x3ea003c5390a92 0x1c06a812d0002 0x7ec23e84e50a06 0x155c51b87e708e2) (w 0x32b42a285410a92 0xfbc37e86f30d26 0x1fa401b8141000a 0x19f425681530d22)) (q (w 0x226409b81748003 0xdfc003c8b5186e 0x262c463895482eb 0x21c3ca436d8a52) (w 0xe2e4658cbf02b6 0x4dc44b88c71121 0xeb437080d30716 0x22fc003838706da))) (q (q (w 0x11c423b84a102ea 0x14a40a08005095a 0x1e5400d8a44800f 0x1f40ba8ca91122) (w 0x232c65f815b010e 0x139429480070242 0x454784830872 0x28dc238847707de)) (q (w 0x1a443f389e30fd2 0x14e429884ad0cfa 0x142ab81530a92 0x17ea000c0370282) (w 0x56c003cb5b026e 0x1fc43b283c500d2 0x5d6256867d0d22 0x5d45978c4f1961))))) (q (q (q (q (w 0x227c294826107ea 0xf020bac141000a 0x278c1d384a10092 0xe2e3f887650fce) (w 0x4cc54383591135 0xe9e02283ad0fb2 0xd6444b8cbf1121 0xe9c2508121150e)) (q (w 0x28ac4a382e90eea 0x17f41c5869b074f 0x278c238847b02ea 0x12b433e86910fce) (w 0x15142a085490a72 0x504002855702a6 0x32ea1f7c001006e 0x1ae42208bf5137e))) (q (q (w 0x12843ee8cd30776 0x1bc407d80d501b2 0x1cdc396891506e6 0x278c1dc837b06fe) (w 0x15043f787fb0fce 0x50400285570a8a 0xb41bc8001006e 0x1fa451b83ef08fa)) (q (w 0x19f423881530d22 0x32a446540d9895a 0x36434d8007189e 0x152429c84770a52) (w 0x155c01b814102a6 0x1dd417440078002 0x22640f189d301b3 0x28ac45a8c371672)))) (q (q (q (w 0x1074250812101f7 0x1f9c4f183b906fe 0x15042a485390a62 0xdc0a080050aae) (w 0x28dc1f7847d0002 0x11c40a986910fd2 0x1c07484ad0cfa 0x30dc0f18898883f)) (q (w 0x1b841ee8385049e 0x12b423888b5074e 0x107c34d8141000a 0x11f4016800701d2) (w 0x1fa451b847107de 0x19f434887e713c6 0x15042a48539095a 0xdc0a081530a8a))) (q (q (w 0x2262003c0010aae 0xee445a80fb026e 0x331412240fb86fe 0x4cc09c888e849f) (w 0x93c44b8891197e 0xba421f87750452 0x1a6c1d3ca2b128e 0x4003848301f6)) (q (w 0x1a443f48a3708e2 0x14e429884ad0cfa 0xdc0a081530a92 0xdfc0c040018aae) (w 0x21bc43c86c104ce 0x29c45d2834d198a 0x21d44318865003e 0x279c34984390a52))))))) (q (q (q (q (q (q (w 0x50400287e713f2 0x28dc238848307f2 0x19f425686910fd2 0xdc2003c153151e) (w 0x23344d780fb8eea 0x9ec66241819332 0x1f4538822d0496 0x268c3d5821706e2)) (q (w 0x84466243ef91be 0x107e3ba8a7105ce 0x43c07f88c90ef2 0x307433589ec8873) (w 0x914315834d0bf7 0x2de43ba820111ae 0x60421c821706e2 0x60607f810f07de))) (q (q (w 0x604100c359150d 0xa7c1254181826e 0x29c411682458eea 0x223c10b837100fa) (w 0x60445288871132 0xdfc0c0c10f01fe 0xde43f389f91522 0x28dc23880e30906)) (q (w 0x19f425686910fd2 0x26540f18cd487df 0x107e00b841e8873 0x1f842fec09319a1) (w 0xd6420f46138f2a 0x4dc21c861314e2 0x29841978616883f 0x226c1cf83690f4e)))) (q (q (q (w 0x22841a680b9057e 0x4e40de81ed0ca6 0x32644d98a71045a 0x2244523888f0126) (w 0xfbc309c41f112e 0x1cdc3e2800704c2 0x2a3c241837907f2 0x38c08580ff021e)) (q (w 0x1fcc3a984710002 0x1f9c54887e9146e 0x19f434887ef0ff6 0x15042a48539095a) (w 0x142ab81530a8a 0x2622000c0370282 0x2f2a01bc953197e 0xfbe294886f14b6))) (q (q (w 0xd4437b873d0e7d 0x2b8c3498943025a 0xdbc4fc8be90fd2 0x278c238849d00a6) (w 0x12b433e86910fce 0x166a30bc1530fae 0xa641b986390c8a 0x137465187dd0d2e)) (q (w 0xf14391876d07b6 0x1bf436f847d02ea 0x8c01586f50df2 0x1584096838101ea) (w 0x1d943f489df146e 0x27e45f485570fe2 0x12741d2805306de 0x141c3eb80d50c2e))))) (q (q (q (q (w 0x1a443f389e308e2 0x5040a984ad0cfa 0x1d7438741758002 0x18c40c4847d0b3e) (w 0x5d459283530d32 0x1d944fc87e9146e 0x1274029836f0fe2 0x141c3eb80d50c2e)) (q (w 0x1a443f389e308e2 0x5040a984ad0cfa 0x299466741758002 0x2b040968445164a) (w 0x5840de80230056 0x232c2cf847b0dfa 0x2fdc0bf8b4309a2 0x11dc06a81750ab6))) (q (q (w 0x1e944fc87e913be 0x14c1b781210fe2 0x50400087d7093a 0x11c428383b90aae) (w 0x19f434887e713c6 0x1de2011c153095a 0x56c4a48087116a 0x22d444c417583c6)) (q (w 0x4842b080d302ea 0x25fc38741758282 0xdce57183530252 0x14c1b78c3702ea) (w 0x156c3cc8a2c82eb 0xe041bf83bb02ea 0x8c547848307f2 0x27e43f48a3708ee)))) (q (q (q (w 0x11c424e87f10f4a 0x19f434887e713c6 0x43eb8121095a 0x602011c55702a6) (w 0x141c4fc8a91000e 0x3fc08587e713c6 0x120c1bf8379021e 0x1fa451b847101c6)) (q (w 0x19f425681530d22 0x14c1b789f906e6 0x1f5c3f389e3093a 0x28dc238848307f2) (w 0x19f425686910fd2 0x1e0a980e3151e 0x1c66b88670301 0x120c1bc837f0776))) (q (q (w 0x1fa451b802301c6 0x1fc43d289f91522 0x278c2388001093a 0x19f40a986910fce) (w 0x185a003c557095a 0x2a0c1b68b2f0756 0x158407a83ef0a52 0x14c1b78121113e)) (q (w 0x1f9c4f18471093a 0x504256867d0d22 0xda011c7d701aa 0xb45f04037916a) (w 0xdc12e83dd0dc2 0x19ac34c86c50836 0x28dc0118b2506a6 0x155c4fc87e913be)))))) (q (q (q (q (q (w 0x1274029836f0242 0x1a443f389e308e2 0x35400384ad0cfa 0x8e0a980010fae) (w 0xda418f8c4d1975 0x6a42cc80bd02eb 0xd4c0b8844d0cd6 0x1c1c3bb8c65164a)) (q (w 0x2d0c39986ef025a 0x28b414884110dee 0x167c23d81bd0056 0x335c27984e71196) (w 0x8c2ad8bf702fe 0x1c4c3a9847701aa 0x1e943f489df0fe6 0x4844fc8be90fe2))) (q (q (w 0x11c424e805306de 0x19f434887e713c6 0x54c00087d7095a 0x8e00385570282) (w 0xdbc33e84ed0801 0xe9c21c88a482ff 0xdb637086968303 0x5fc0c083530252)) (q (w 0x4844fc8037070e 0x12b424e805306de 0xde1fc89e308e2 0x2d3c073826f06d1) (w 0x5fe2c586c50c6e 0xd4435d82270409 0x60462f817e8303 0x17c406d858b0e8a)))) (q (q (q (w 0x139c1fc89df025a 0x18dc07381748303 0x31941a986c502fe 0x1bdc38d86ef0302) (w 0x6f451682910822 0x2fdc66b84e71196 0x120c1fc80370ab6 0x227c23b8023151e)) (q (w 0x277c51b87f30ea6 0x1fc43d28a910fd2 0xdbc09089f917d2 0x278c238849d00a6) (w 0x12b433e86910fce 0x5040a980010fae 0x1cb2011c0070aae 0x107c3e0889b0756))) (q (q (w 0x140c277836f0c26 0x2a443f9875307de 0x1a443f787fb0fce 0xde256867d02a6) (w 0x33545cc8a9512a5 0x179454b40e7899e 0x5d64a889890fc2 0x20ca073c0e702c5)) (q (w 0x39c0f68825169a 0xadc0ba8ccf073e 0x2d3c19783690556 0x1b84377838718be) (w 0x1c3c34b841b0382 0xd4c09486990d8a 0x1d4c01b8ae3164a 0x4844fc8be90fe6))))) (q (q (q (q (w 0x11c424e805306de 0x19f434887e713c6 0x13940a987d7095a 0x153201bc3f906f2) (w 0xa1c43f86b50caa 0xd341538c5f0eea 0x24c5388a7310f2 0x21bc4328883003e)) (q (w 0xde401b8bf719ae 0x43c547848309ca 0x8c071810b01fe 0x27e43f48a37000e) (w 0x4842ab87f10f4a 0x424e839f0fae 0x1a443f389e308e2 0x1e256867d02a6))) (q (q (w 0x13b41ee80ef1889 0xdbc3498cad0c2e 0x11f43f389e3093a 0x28dc238848301aa) (w 0x19f425686910fd2 0x2152011c1530fae 0x11c424e83a5060e 0x19f434887e713c6)) (q (w 0xde0038001095a 0x27e4619841b0045 0x1f9c4f18471093a 0x12b433e81530d22) (w 0x120c0718cdc8047 0x1a443f48a3708e2 0x972073c67d095a 0x3be4ef8a370b16)))) (q (q (q (w 0x61442a88530e1e 0x22d4073830706a6 0x27e42ab87f30e26 0x278c24e805306de) (w 0x38c23e80070fce 0x28dc238848301aa 0x19f425686910fd2 0x401181530fae)) (q (w 0x20ec541885e81cf 0x8c0738bf70286 0x1fa451b848301c6 0x12743eb87f10f4a) (w 0x1f9c4f184710002 0x12b433e81530d22 0x11ec39f40e7800e 0x36c189417581aa))) (q (q (w 0x13b437785af0e8a 0xd4420d8175151e 0x1a4c4a18c33195a 0xdbc4fc8be90fd2) (w 0x278c238849d00a6 0x12b433e86910fce 0x11fa0bac1530fae 0x32ec1d5858b14b2)) (q (w 0x19f423888b51752 0x1f9c4f187e9146e 0x38c029890501da 0x1a641d5819c830b) (w 0x27e41838b2510aa 0x19f40a986910fce 0x6120cec36f095a 0x14c0ce802d08f6))))))))) (q (q (q (q (q (q (q (q (w 0x3544f18471093a 0x19f434887e70fae 0xb41f58153095a 0x27e45f4855701aa) (w 0x11c424e805306de 0x19f434887e713c6 0x1c0a987d7095a 0x401b80e702ea)) (q (w 0x1c66e8556830b 0x39c000803702ea 0x16341a28370833b 0xe1c42f883d10a6) (w 0xc1c2b0425d860e 0x12b424e805306de 0xa1e3f389e308e2 0x1c2ab825d0339))) (q (q (w 0x1f5c01b8175050e 0x12b433e86910002 0x8bc429419d81ce 0x1b8442d83870d92) (w 0x217c42a869718be 0x674183835310a2 0x1274029836f13f2 0x1a443f389e308e2)) (q (w 0x1c3eb84ad0cfa 0x1394000803702ea 0x54c0c28a8f07f2 0x1a64019419d81ce) (w 0x162c42d87450376 0x85c3a340338f1e 0xcc381885310b6 0x21544258a7b0756)))) (q (q (q (w 0x4a406d885110be 0x11dc0ce80030246 0x27e454887e9113e 0x14c1b781210aae) (w 0x1f9c4f18471093a 0x1f5c256867d0d22 0xdc0ba8379000e 0x61454783f90002)) (q (w 0x212a001c0e702a6 0x11c424e839f07fa 0x19f434887e713c6 0x11dc2ad84d3095a) (w 0x6145478003060e 0x1c01b80e706f2 0x4dc02f40018002 0x24b41df400391ca))) (q (q (w 0xc26a85810866 0xe2c0c4886903be 0x1fc43b284770772 0x1504298889f1206) (w 0x222c29c890d0a8a 0x120c07180010a92 0x1fa451b847d09ca 0x19f423881530d22)) (q (w 0x30245874003895a 0x120c0718003120e 0x1a443f48a3708e2 0x227c47284ad0cfa) (w 0x15244458539121a 0x2a82001c00102a6 0xf0c22389171406 0x21c3f180d3083a))))) (q (q (q (q (w 0x56c45f881f00d2 0x1fa407181fb18e2 0x1a443f887650fce 0x150448184ad0cfa) (w 0xdfc57b83790a8a 0x24340f18c3d120e 0x152444581370a72 0x444f88e502a6)) (q (w 0x186c49c40078006 0x29c41a68cc50d82 0x17c08480fd0fc6 0x22bc349850310d2) (w 0x1612019c4e5026e 0xf0c21984470cea 0x21c3f180d3083a 0x56c45f881f00d2))) (q (q (w 0x30f4483890318e2 0xde09b890d03c6 0x19d463c8bdf1221 0x1241e184330b0a) (w 0x1fc43b28a910c62 0xe04000890d1206 0x278c250837f06f6 0x19f40a986910fce)) (q (w 0x90a024c471095a 0xb24326824f0bfe 0x10cc40f80d10556 0x245c337844117f6) (w 0x21c01c803d16f2 0x12406980db0fc6 0xdc647892d0942 0xcc48d82610306)))) (q (q (q (w 0x1cdc0038a8f09ca 0x241c57b837b06fe 0x11dc09b81e3187a 0x1f9c4fc89e308e2) (w 0x1fbc3fd87f10eca 0x240c256867d0d22 0x14c4457889f11ca 0x14e448685450a82)) (q (w 0x40a985491116 0x4587800306f2 0x1e33586c28007 0x278c24e80011251) (w 0x12b434884710fce 0x28a019c0030cfa 0x2f44878277063e 0x6a40bf8611169e))) (q (q (w 0x207c1a98c650d8a 0xa43e28171025a 0x1c1c37e81e70056 0x28b4434859f0e6e) (w 0x2fdc27984e71686 0x244448681bd0736 0x241c0498cbf02b6 0x1c4c3a981410066)) (q (w 0x1fc43d289df0fe6 0x2fa444f88e51206 0x1274029812113f2 0x35407187e713c6) (w 0x11f427287d70906 0x54c34887e9146e 0x246c256867d08e2 0x2c3c00080030046)))))) (q (q (q (q (q (w 0x1ebc48640238002 0x2394071847b197e 0xa63eb8121113e 0x1e3c65184330881) (w 0x133c48b8939079e 0x24440498903169a 0x179c5e981808067 0x1e3c37089170252)) (q (w 0x1fcc3a987e9070e 0x14c5f487f10f4a 0x1bf438f80930282 0xfe4019890d1686) (w 0x1fec1bc83b902ea 0xeac54889f90fde 0x1f5c090839f1222 0x24b40148a8f1206))) (q (q (w 0x1f9c4f18471093a 0x2394256867d0d22 0x40018023113e 0x1064487403782a6) (w 0xfe4019890d006e 0x24441d58029151e 0x27e454881410126 0x1fbc3fd87f10f4a)) (q (w 0x1f5c029839f0242 0x24b41dc817506f2 0x1f9c4f18471093a 0x12b433e81530d22) (w 0x8c000889f11ca 0xbec0008b0f0006 0x3dc294815a8003 0x2bd4132400381c6)))) (q (q (q (w 0x18cc3264023998a 0x3e436b873c8053 0xce241847d01d6 0xde1d289e50939) (w 0x2a5c024c3570ed1 0x1daa02fca711902 0x2362051c2270e36 0xfd41df40bd83d2)) (q (w 0x2a4460e89a681a7 0x17dc2fa86910fce 0x36e00084ad0cfa 0x227441b830710ad) (w 0x1afc29c8549131a 0x19f434887e713f2 0x23dc2fa85f9095a 0x406d8957113e))) (q (q (w 0x20fa000c001137a 0x2f6c4cd40db8216 0x2462073c203042e 0x7a409b89d3199a) (w 0x2abc4d041239146 0x140c19988b50326 0x50450788811232 0x4dc0f1815e825b)) (q (w 0x5c609688a302a7 0x5d60ff82eb115d 0x264c0ba812302e1 0x4f409d8a7c8247) (w 0x24644a38cdb02e3 0x14c40bfc17503be 0x21720c0c00101c6 0x6040c2c88101da))))) (q (q (q (q (w 0x14e42a481231146 0x11c400080e30a62 0x48e29c80011326 0x22920bfc00102fd) (w 0x26520c0c88b1506 0x5fc48681899772 0x27743ba417f8302 0xba44e3818502e2)) (q (w 0x38c175821501c6 0x38c0ba89191146 0x24340c488968303 0x1524091817f0302) (w 0x14c407180010a72 0x5fe00089c88247 0x10a0c0c37907a1 0x1e8c32740438512))) (q (q (w 0x48e091817e8313 0xac4ef8caf1359 0x4944b6880b070e 0x26842388579164a) (w 0x271c3498183116a 0x67600080e31506 0xba421f872b0675 0x5d4451894702e2)) (q (w 0x4071819d02eb 0x7ee645886c833b 0x15c42ca8bef138d 0x5844ef812d0af6) (w 0x1274034878902b6 0x25741d2837f006e 0x26b42c5855b197e 0x44d0847103f6)))) (q (q (q (w 0xd4c34b412d916a 0x3bc4fc89050dc2 0x1e7c3ce8a3d00a6 0x6f45fb84f70a5e) (w 0x26b409688cb1326 0x3b407a80e903f6 0x26840ce8881030a 0x423884771282)) (q (w 0x48e07188b50246 0x1e944ec81430939 0x2462096c47115be 0x48e0bf80010246) (w 0x1524034837f006d 0x231c0ba815b12ba 0x22d44d0847103d2 0x228a0a1c001135a))) (q (q (w 0x6f40ed81f506a6 0x50c4c988cb09ea 0x2a0c4e3847703f6 0x4942bc41438002) (w 0x50c42e8175033b 0x48c2388a83138e 0xe242b641438002 0x152445181df02e2)) (q (w 0x9820bac8db0a62 0x1b1421084df07f2 0x20440d581a70906 0xd4c0e28713146e) (w 0x1e443c48adf0af2 0x5c44f884531146 0x9764a084710242 0x2702107c359041d))))))) (q (q (q (q (q (q (w 0x6ec5b8881103f2 0x114c4e3878d15be 0x83c4518125033a 0x5d412e82f5135a) (w 0x446d84710ab6 0x17220bac22d0306 0x10cc0a38483077a 0x1e240a48701146e)) (q (w 0x18c22988a30f22 0x11c4090817100b2 0x29d212ec1d70a72 0x1e244d0820313be) (w 0x114c1b882e70bfe 0x139409283450d6a 0x30840fa88a3138e 0xbd44d6834d041e))) (q (q (w 0x134c29c81d704ba 0x29f411681751326 0x42c081811510ba 0x236c09184770286) (w 0x2ed413c41438002 0x22d44d08cbf12ba 0x423881fb135a 0x2fdc27b8c2c82eb)) (q (w 0x1a4c39d420f88e2 0xba421f87ac84bb 0x26b42c5825d138e 0x22d44d088db02e2) (w 0x19ac492425d928e 0x2c941aa86c50842 0x277c40883690356 0x80c14587530e26)))) (q (q (q (w 0x1e443c48adf063e 0xba4175877509de 0x4944e389f108a6 0x228c2a483530316) (w 0x5d442e81cd04ba 0x250423888b51342 0x2204107899311b6 0x31a417341758002)) (q (w 0xb94122425d8422 0x165c5a58c5e848b 0x1acc2ff86c91382 0x188a130c58b0d6a) (w 0x9841bc89b30aea 0x9e4540895d187a 0xb9c4d082030b16 0x62c4e3824506e2))) (q (q (w 0x97466288a30a92 0x1f4538822d069a 0x43c07f8a7d135a 0x264c46d847103f6) (w 0x2bfa13bc001041e 0x51a143c6930666 0x2a4437f85b518fe 0x2d4a144c7490e9a)) (q (w 0x19345b487db18fe 0xa241b48a990c0a 0x1cdc38d862b0b16 0x26424242898ed6) (w 0xa2204cc501070a 0xa22148c5410a8a 0x27c447d84ef0756 0x26842c580990522))))) (q (q (q (q (w 0x18ac578895d0bca 0x330c16189c1106a 0x7dc60189ad0556 0x1dd419e828b0452) (w 0x4840b88b09063e 0x73446d89410466 0xa1c4e3827710ba 0x198a144c00108e2)) (q (w 0x84406f8cc5150e 0x240458482e7023a 0x9dc46d84770512 0x11c44408287138e) (w 0x11c16042878002 0x1b1401381690842 0x51c0d381ab0906 0x1c043898a371022))) (q (q (w 0x13bc3c8878915be 0x4944f884530a02 0xa1c451854906a6 0x5d413b885d039a) (w 0x48c23881431102 0x44e480011282 0x3409c811c808f 0x1dd413f412381ba)) (q (w 0x2864571414385d2 0x40238918828f 0x15d44dd8622808f 0x159c10189a104c2) (w 0x8b412282e706e2 0x26b407f8a7d14e2 0x322c4368c3d197e 0x15241a9818b138e)))) (q (q (q (w 0x20dc451809311b6 0x272400080db1102 0x21744c9895d0002 0x12bc25584a90002) (w 0x11e00080471232 0x26b44e08af11069 0x300c2f182ab0586 0x37442e811d03ee)) (q (w 0x5d611488b503f6 0xe942a48abd1649 0x5d448089ad1146 0x236c1b88775068a) (w 0x23cc06e82f482eb 0x7dc1268251053e 0x85c45a82330bca 0x5d44e441f78452))) (q (q (w 0xdc43ba81f712ba 0x1a1c46d89c71342 0x11c400086650d06 0x7dc3ba417588ee) (w 0x271c4d0895d06e2 0x5d425581f791b6 0x246434386830002 0x22c2023c001008e)) (q (w 0x24465941758fa6 0x4c409a8a7c83f7 0x115c230881a848b 0x14ec0e5852e84c3) (w 0xb14115825284ef 0x78c6308244850f 0x25742ad885d141e 0x206a144c95d0bfa)))))) (q (q (q (q (q (w 0x6ec4e342918aa2 0xa260a082888377 0x1ab4162863d0cbd 0x1f453e43138eea) (w 0x3be077879e86e7 0x25240ad808714f9 0x31e03c80c68703 0x168a1c4c62b16d9)) (q (w 0x1ca21c5c6190bc6 0xe6e0498b4d0bce 0xe7421483e30ab1 0x26cc5a684630afe) (w 0x14741ce43a78d92 0x3ea1d3c9b3074e 0x3ee1288255053a 0xeee10b80930bca))) (q (q (w 0x2c9a1decaaf0d45 0x1f43d543c59606 0xcec17743cf810e 0x1ed42cc42ef8216) (w 0x28e445543db8d0e 0x2fea1f7c4f717ee 0x2a2c07d43fd8fa2 0xafc39340fb842e)) (q (w 0x21604280288803 0x27b21edc38507b5 0x193220ccc931576 0xd444eb441b84d2) (w 0x31e16480c6883f 0x72210c6070c11 0x1aca214c5110a3e 0x204436344398d92)))) (q (q (q (w 0x12743c68adf16e2 0x111e1d585450c6a 0x48409289011145 0x1154189445391b6) (w 0x11ee07f8a7c8627 0x26b223fc2170715 0x12864ae8485874a 0x134e287851d126d)) (q (w 0x220226ac2f910b9 0x30f445181e90316 0x21b40b144df8bfa 0x283404981e9156a) (w 0x31ba273c95d0ab6 0x234c241883501c6 0x11c427381e906fe 0x1fec3ff8a3f0d16))) (q (q (w 0xac401444ef9002 0xf5c21283b68053 0xe94530450187a6 0x153603e87788a0f) (w 0x156646d8a450701 0x179410c83930b4d 0x15bc2b48a448acf 0x77c46d815f0702)) (q (w 0xe0607180f110ba 0x8641c980430acd 0xd3433584188087 0x8945b882f5183a) (w 0x11c464980970f1a 0xe4c28040978c56 0x24c2f2886d0272 0x12bc26f885c8833))))) (q (q (q (q (w 0x22022b8c4ab12ba 0x2f607180f7017a 0x86610c83930b49 0x15ee1128b051359) (w 0x2762226c1d90899 0x13d429c819315ba 0x1ffc26d86d88b1b 0xd84026819300a6)) (q (w 0x13d4196868b08e2 0x14ec63944db8b1a 0x166e47689cc8b1b 0x16d634580f7041d) (w 0x11c41bf8a271399 0x13fc2768a6c8b93 0x1df43228b0089ff 0x157427a84710d26))) (q (q (w 0x1dec51b89f90f3e 0x17c627a84710902 0x17c22fcc66b11e9 0x20440fc45f18a72) (w 0x18263c68adf16e2 0x48409b85791145 0x268413c89ac8c23 0x94c12585e30406)) (q (w 0x29c411683571986 0x56c00180fd14fa 0x7a405b88db0d16 0x2c7213cc8a31326) (w 0x9e403e8a7d01fa 0x264c0f480b712ba 0x13bc45842799146 0x257459d8881065a)))) (q (q (q (w 0x1a4c238861109be 0x20d43fd8bfa86af 0x18ac4f682c9101e 0x331410989ad0496) (w 0x29f4538822d069a 0x2dc46d815b01fa 0x8744d644ef9382 0x1a40468835057e)) (q (w 0xd5c4d084ef043b 0x7a445182791382 0x137c4ae8b3b1102 0x1a4c4c984710c22) (w 0xca13cc001138e 0x2ae424e83a1083a 0x202c40684ed146e 0x15245d781290256))) (q (q (w 0x257413c857915c6 0x1a2c238861109be 0x11c4e3832d1282 0x21744e480011326) (w 0x13844d940338002 0x272213cc463169a 0xcc196868b09b6 0xbe40238001138e)) (q (w 0x4dc2b84033808e 0x12a44c984af10ba 0x27221abc9c71392 0x228c27388810316) (w 0x12a44c989c706ae 0xcc257885d0956 0x4e43ca40338002 0x18ac61143578266)))))))) (q (q (q (q (q (w 0x136e38d861e883b 0xb061d683ab0581 0xe0607b83811101 0x1dec548841d1359) (w 0x11c409b83810906 0x27044e4837f0d16 0x2d4462f44df8002 0x15241a989ad083a)) (q (w 0x27244e084df1146 0xcc02389930d92 0xda20ec00112ba 0xdfc23885c9115a) (w 0x4dc00089ad0a72 0x1344000895d1392 0x166a26fc4770ab6 0x11c23889ad0b16))) (q (q (w 0x14ec000895d06fe 0x107434584df1146 0x442e8001008e 0x1e2411b8880883b) (w 0x484122877f156a 0xcfc152423788e2 0x274c2b788db0046 0xa960f181370ad2)) (q (w 0x19ac1128a5d13d9 0x2a444fc8c1d0b72 0x92a26fc62b074a 0x23412782130592) (w 0x188414286b489c3 0x47c06f81b7198a 0x2cd412140398072 0x138401c80d10556)))) (q (q (q (w 0xde441a808d18e2 0x1dec3e8848317f6 0x26b431582a509be 0x11dc2bb856f0ad2) (w 0x27044e488db08e2 0x78c09b80010d92 0xe410e8a048073 0x1a2c16b81370702)) (q (w 0x436489c11392 0xe94304849c8073 0x6de4e089c9135a 0x2b7c4088c5f1359) (w 0x6dc090877f043b 0xe4451854906a6 0x11c436489c91382 0x111458b40398002))) (q (q (w 0x26b40b789cd03b2 0x14e423881370b6a 0x442e80391326 0x28f427286b482df) (w 0xc7c30c89ad074a 0x25740e5804d0d9e 0x90e4c984710a72 0xe4268816f1146)) (q (w 0x11dc000885d12ba 0xf0201cc0011392 0xe44d04025804a 0x420e80470066) (w 0xd4c2a4821c8073 0x20d4195840082df 0x7a40f689ad1102 0x30f4142c1bd043b))))) (q (q (q (w 0x15240b789d90242 0x270402388371146 0xcc364816f8002 0x3f402f8a7c854b) (w 0x4dc0ed88cb016e 0x105c14d8c0c80bf 0x1c4c40881ab0d8a 0x27641fa879115be)) (q (w 0x14e4238814904ee 0x9de1a981cb173e 0x29f45388cb51901 0x232c05b829b81fa) (w 0x67c1ce438180be 0x196466183d102f2 0x236c640825514fa 0xf6a0bcc5e70126))) (q (w 0x8942ee8b4f09e6 0x80c111825b05ea 0x2d3a0cfc58b0b1e 0xe7c2ee8a3d09e6) (w 0x67c1288179044a 0x44a0847108ee 0x179c29c858f0126 0xbcc58b173e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,378854991757508693059210297365),(2,548888),(3,1720444883288440894),(4,8301741982433502462088),(5,1376296),(7,8412688192242479177875),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,549697972062271710891632468118),(18,812120101089475198925517660165),(20,13577375657532561621039),(24,7674638256168252850309),(25,9297920179767735935061),(27,2109625642840870292186154297491464),(28,5213074495235220507948857883795480),(33,623994323798522638502382862469),(35,6235476935654773530676),(36,105015240073375),(38,572010483016966175),(39,19948973304261589441044484),(47,574471885896495549798564438136),(48,1843368),(57,812120101089506725772310945817),(58,68916741616796746657218708),(61,515043811359123902082040602744),(66,945897415875457571913424764975),(71,67707668038566549719777425),(74,1843241),(75,24925601066792721129321789952751116310),(76,19275854672725841474703588600423022609),(81,2150158270771006118235230095859718),(82,1376309),(83,389300641935207681905832873525591345864708),(86,4422080338314117699579800034803847),(91,6235720159176139391109),(92,2509127872200584590782962731572205651737247879),(93,262463237744553761983627837444),(94,4564039863800179826269199249350677),(96,8892402627796626940069),(99,52292277418492987725455495),(101,38387564200851427920691238),(105,812120101274010197505650245700),(107,152464114477142015958780081212700852887598),(108,1139510223205318804),(109,8301940156211544694937),(115,107601076428255733926944872),(119,7159977823614025662048645591744589),(121,792726454156722215),(125,9335097462316812542088),(130,117108659953811),(139,8117540287063193264261),(145,954848893044170887),(150,71282427402458385694621018403612336149),(151,7969754636150751019153),(161,7047471483357987307668),(162,14093884496544566591535),(163,38388006855147505152737311),(164,314466089676631058704939343894),(165,8560194566646207381639),(166,981901280825409620),(167,7969952790685863182469),(169,1013428674085724308),(172,9445818464107209556049),(183,326708460858665175997127807147410450997333),(184,87421308928120),(186,13614260143428863828028),(188,261789089734920739871148647083053355644048697914421240289252962777974522477374624119422025760),(191,69276212584533),(192,8560226109437932273733),(194,702645112807268373),(196,13023910283276955811888),(197,4686035992510107738141),(201,14020097521899197399100),(206,38388006855147505152417817),(218,68010268423848631332905102),(219,4868149723159798450422766197424201),(221,8892344052960501661816),(228,32038674249289998237229062),(250,2576153251072722070489298540691476),(251,6678482531197658103880),(252,945894394409481280728995782750),(253,1085478022457639057),(254,945889557857576023181557948438),(256,96218610131094),(258,13208364209916567396390),(259,77380587593307341140115618),(263,314471832406320128971765948436),(268,1044961021121601669),(269,99517413433477),(270,37387803228244986688184489953768767519),(272,1026915284316102788),(273,1026919682631049348),(275,1324083581899038726),(279,1153060609002873052),(280,95668787273862),(282,886398317425758372751909134373),(283,161645827971019584084415367998021725031876787788390453),(284,815235655193903188),(286,38388006850642804537008153),(287,106390084249006641502658592),(289,2865990161820204197721203105724293415669506079),(290,716156463525953656),(291,1022569908321500267456127115302),(292,139102985756733),(295,774710406245769369),(299,2352999701897524548000900513529876),(301,12819210398),(302,815246651652620424),(303,17282053273581863094946689592389271560),(304,1013429776952729720),(305,4706034071859284608583636526178440),(306,102266259734690),(309,14020088513049668231213),(310,65288229979349151573491832),(311,107598678058756990325727277),(312,707149264137011320),(315,21103644608690493758924481743485657110),(316,633898146196754203357199204505),(318,633901471333153050184327495884),(319,1135012121605800084),(321,1008926177124515936),(322,4563940823760374351585020746309663),(323,8892375574860163776647),(324,68008755835873332403568712),(326,13577312602188096593959),(327,86441664311034065799340054),(328,8302039255746660786296),(329,9298059812248247607377),(333,38552236712861689983560958324094566520),(338,349847661809288991512637280452770689376341),(342,1819512527466668073),(346,119860593524822),(349,900785902145167385),(352,2150190460839210870385628521054212),(361,126035017979635242799374362),(362,11953940565911115702276),(364,103367843595034403728408646),(375,6678505071188846551193),(382,12080971928),(391,1720444882952626235),(393,42540427911502140972838929594485907618),(394,933444573054567718107344601165),(397,4503234736435614099234905578946695),(413,851279847053607069),(415,1139514621251829917),(426,1720444882952609823),(427,900804048248143944),(429,14020088513050675290157),(431,108505778346419773464436837),(432,4686035998007800537158),(437,7822126636516986896468),(438,519972560299795231398191772130995999916036),(440,125906699329705),(441,6235688627930359955576),(442,887298196832829572),(443,896305396087570564),(446,484620578880247944351011280773931703279648),(448,315819924044295456398918173216129407959160),(452,108203546882508916916019270),(453,1139543212245196964),(460,1026932878649892996),(461,72846082571931021915398279),(467,344405802942309273555682191685990996975748),(468,1589837195895308371),(471,13503584177088541343790),(473,13826064583),(474,13423403142),(475,13826056326),(477,76473007604734096521314457),(478,20771662175343573903664473109309235260),(482,63145550647122476797166260155119796292),(487,9297920205609078169724),(492,38388007003775089955758153),(494,15053020595190753755202),(496,923326993851793540),(498,11275280409),(499,932334193106534532),(501,19949416080169151068422148),(502,986377388634980484),(503,2576116112871395935128463233064989),(504,119860593524899),(509,32519705027659348935003224510071125509804759826468),(510,15200626083974682845201),(511,1044931881915957381),(515,125359158239381),(516,887303695062114436),(518,1031441426146336915),(519,12618126940854452674582),(524,69218973071693806881136760),(525,111225344864161882049978405),(527,1720444885033271343),(528,2535581007852476998544656895000622),(529,562209947727087625842204203496954823041094),(532,1013431426018943123),(534,76169742915970285777748092),(539,124826276857160326758129737),(540,1139543211977179324),(541,123314603042287727034376258),(543,12148121748),(544,500916249433740747871160036878566971506754),(547,314468205850222213968555532350),(549,72846082625991811911721096),(550,831929559901757939104627621921),(553,626454788301861739323881365527),(557,1013429776953188487),(572,3088753),(573,6678410487348455309432),(575,1139543212245295273),(578,65976536735815),(579,2150173130585465956269840052797468),(592,109959216554055),(606,113945944521174806136946767),(609,116561655308377),(610,109959283744857),(617,9335065932723052249140),(618,10201530421),(621,89162190343223924555874370),(623,8377028877486731218235860271685705),(624,69217238920121043337289873),(639,2535563671855448907461402672087084),(640,8560262138234817020038),(643,108203546837467422882717769),(644,77380587593330982452273328),(645,105181121517887267174752284),(660,725163659088871452),(661,1135030266232471708),(663,240188780772721991280060792854),(666,122408425186410819356295234),(670,14093884496543895789647),(678,68915007406661793318207588),(682,15034212510),(683,1376377),(684,36890539431616315018588797104796369016),(688,19948382936384840604368900),(691,1062975419631083653),(693,92367097765961),(694,104464947339399),(697,13208413748962578186278),(700,38388006855147505152417814),(701,13208620923891286204489),(710,12986944727638820446239),(712,5866749245605119295512),(713,517285692445250616277695290870702271012946),(719,163423802254450953630540414980),(730,38386973837479377619034141),(751,9298185900392691990595),(756,855787295843983507),(758,128108407095337),(759,1616858794464968792),(760,2576175539736601658792478325252116),(764,12655020437799038672966),(765,63477898215838766420811390550945636414),(766,8301940149613803806870),(772,103670923627195846659727454),(778,13429788193594314162220),(782,9445872508950931939516),(783,119687567288493311217205314),(787,13872496542763081990217),(797,84122774044798),(799,16040706222),(803,990909029500002437),(804,103367843446410118131081241),(809,1013398437112299536),(827,15790962430028167135282),(836,117110606307481),(842,14020088509751603454037),(867,7748766872050519959116362566647870),(872,1751936540138848260),(873,106389936675054051691593757),(874,1769950938648330244),(875,1787965337157812228),(877,32038858743756181790359570),(878,1823994134176776196),(880,1842008532686258180),(881,107598678076773038304157764),(882,126035128795223068785541180),(883,314471832406338143370275766292),(884,3547445),(885,14020097521899197530204),(893,314474552895283167754157989920),(896,3547417),(898,972865490711109768),(900,886453928013460644046087454726),(901,812121612837113087063264665670),(902,3547421),(904,14093884498193834369086),(905,3547423),(906,3252517),(909,3252519),(911,3350823),(912,46246984079985756242370642),(914,38388006967746293205024816),(915,314470925933311828438882189343),(918,14352044320389790793794),(919,13208765042928458195045),(920,7969952794534355206277),(921,14499618272979467206722),(922,14794766178158820032578),(923,14942340130748496445506),(924,812120101642945084477869203524),(926,119688268305299409180672066),(928,3252537),(930,15385134060406556999730),(933,9297848146915528573052),(935,6235715655576511996049),(936,77380144848956864553672903),(937,3547457),(938,3219805),(940,3252549),(944,9298240004618901356740),(945,3481929),(946,3514697),(947,15532708012996233412658),(948,105015844151461),(949,14610298737421724516418),(951,3318097),(952,80273342496875),(953,756685010740740136),(954,1139514621721690274),(956,1026900988382969956),(958,14093884498193632993367),(961,3514709),(963,10066845735),(965,36574286196927723666481184),(969,959366238110498973),(970,900800198816596040),(971,76473007690307987804799135),(973,954843394345042004),(978,3514721),(979,111225861386506744800010288),(981,1134987379439861884),(984,3121509),(985,37783396483985289228517444),(987,3449191),(989,10201530409),(990,1139543212715417820),(993,80273342496894),(997,1080944183911415920),(998,80273342496854),(999,1013428674085724296),(1002,77681785940487368946647176),(1004,80273342496870),(1007,684627416702812184),(1008,1008886589873487968),(1009,810728206269186100),(1010,657604719426961424),(1013,38388006850629059836379167),(1014,77380587593325485431103688),(1018,103366958029716727928528918),(1019,36574286151890077655572502),(1021,3481969),(1022,31133566489239492302766102),(1027,11806488197315359408159),(1028,1026920232118288521),(1037,119860593524856),(1038,8458022326779910829354518493823029),(1040,99516809420947),(1041,972885831676248197),(1048,1013429776952729733),(1051,1013420428419653785),(1059,1139534415078695060),(1060,887298197302730884),(1068,14020097521899197530172),(1077,314474552969070144048996196384),(1078,84122774044792),(1086,564555066070044689668406050948),(1094,13208377720165357969481),(1095,711649014467035166),(1108,841837009926003066741935742996),(1112,14020088513050473963580),(1113,86871083065377),(1114,125906229469332),(1115,54708505568571484302647369),(1117,13245334269153927553118),(1119,761196308224704647),(1121,77380144799410671112683673),(1123,8301940149613870915732),(1125,67707668079102794858152084),(1127,842260551560233107),(1128,1080968925809049744),(1130,62870599741582824055120008),(1134,1139534415078301844),(1136,9445746396616225054880),(1139,2535563670948496279326199804018734),(1140,72846082639502610793832584),(1141,314473645795076575262272897056),(1143,3813571724292565620351950381252244871923834884),(1145,7416248718502241697832),(1148,21104030009139818081447655068085469228),(1152,76471531775129609670221974),(1167,314474552969101674194794111049),(1168,125358553636981),(1170,3969690553638714945877731433676775144420655140),(1174,900818887359651892),(1175,981897982155882520),(1176,8052963392049588138169152433209348),(1177,959366236768223379),(1179,981897982156111924),(1180,1080962875139153972),(1181,46527868487643610572625837251860021268),(1182,104464746012807),(1183,574469467638996422422275620996),(1185,38388007003775639510253630),(1186,131949516365897),(1187,99517144924293),(1189,1026930674659958889),(1223,1135026966690889852),(1230,12080627833),(1236,126034243351507530727178313),(1241,8892344063958235553945),(1243,98966248038424),(1245,5192893614550836934599659501068438),(1254,103366958043230825345597513),(1255,103366958043227526810714191),(1256,123159530381401),(1257,999895335282401430),(1258,846776247090651269),(1259,1720444885033271358),(1260,12617996333166656921622),(1261,1720444882952806462),(1263,3416421),(1264,13171484235866900856880),(1265,3383639),(1267,3416445),(1268,2535603292888472296343975930331168),(1269,2535603292888878138225496202870816),(1270,14093884496544566927422),(1271,8412616104406569263134),(1272,287230502265566441726428758036),(1273,8302039248048467902494),(1274,972894627433619589),(1275,103366958029716727928602697),(1276,3383679),(1277,3137917),(1278,314474553190408551085338230815),(1279,2535588436701712375976671587041316),(1280,2576175539736601708340871393149008),(1282,8302007698110253547656),(1283,13208364209916567396422),(1284,977365239832674376),(1285,977347095474798616),(1286,977365239832772680),(1287,977347096280104984),(1288,8006697660041149349940),(1289,3137913),(1290,990910679572979865),(1291,3137877),(1293,12080578601),(1294,8412670170691841892436),(1295,2271904730338006202848682145497134),(1296,106390158035981836896362576),(1297,38388006895683748747452445),(1298,314473646274705433077383626784),(1300,2352992273350557568511282491457556),(1301,12148039828),(1302,106389936675054051826204704),(1303,1013398437113036830),(1304,977365238222061640),(1305,977365238222078024),(1306,2941271),(1307,3416405),(1309,1139543212447015108),(1310,240188780772721991280061104160),(1312,120960776314949),(1313,1013428677710029001),(1316,102762273749972779681742868),(1318,314470925933343354736590848032),(1319,8412724170455587283040),(1320,106390158108042179981795401),(1321,689132662241525788),(1322,8117540287063462060180),(1323,7969952816526467080339),(1326,91270136668223),(1327,7379386762146062336052),(1328,13208440776058035019846),(1329,689132664657707060),(1331,689132665060360244),(1332,13171484234767120597040),(1333,8855126288044705611828),(1334,262470492037476332793191841836),(1335,117110606307475),(1336,104464947290247),(1337,7305671843998910709895),(1339,65287861030954679275782280),(1340,1139529467276009625),(1341,54710129021687399526416408),(1342,80273342496888),(1343,2793781),(1344,19275915559573569796066474858350149652),(1345,139100368904340),(1346,139102516584605),(1347,104465350074518),(1348,7969754636150751002769),(1349,127554691555464),(1350,3449209),(1352,3383655),(1353,1720444883154198590),(1354,1139543212245655772),(1355,1044931881915850887),(1356,1819524075560099884),(1357,2292182188181463838263381710028846),(1358,886453928013460644046087454743),(1359,16040648878),(1361,77380587593332631719485609),(1362,945889557857503962288917823510),(1363,13872496542763753078857),(1364,103367622126017478889357334),(1365,12618144956902162473030),(1366,38388007003775639376035900),(1368,972865490711117959),(1369,7969952817076222886035),(1371,1044961021927170212),(1372,3449175),(1373,3137879),(1374,14130629347210840129606),(1375,3449161),(1377,2109610787560398836092710112460808),(1378,1139534415280119956),(1379,125906229502109),(1381,76171182140357687318487176),(1382,10201579641),(1383,7969808679346279424133),(1385,63145550647122476797166260155119534116),(1386,103367843486943064869191750),(1387,255046176716743414041964478484),(1388,1855549574715605080),(1389,12080840825),(1391,3514711),(1392,103366241001619),(1393,1720444885033213983),(1394,1031448024491663561),(1395,102762273731957281459183645),(1396,77380144799410671918325920),(1397,314466089824209518745889587232),(1398,14020088513050675388461),(1399,106389641527148872540094481),(1400,2576145825245727513670405222244369),(1401,3121493),(1404,114852565098911131373248581),(1405,21103847432788343701251629107351101460),(1406,70125667467947571225632921),(1408,309521886043754414385807376404),(1410,13208332683068834390054),(1411,8458230324885248585012813404741700),(1412,12617949317),(1413,12752044055),(1414,66497856775238581375606917),(1415,98966248038452),(1416,7674552683927042113669),(1417,1044961021926867077),(1418,62870636653085369849487502),(1420,72845455256526777146785932),(1421,1022571721747150195846537592854),(1422,716158662482231443),(1423,2576168111189302633407583976308806),(1424,61149051897978828111922237476950573104),(1425,72845455238512379174199438),(1426,1720444884831887391),(1428,1139534415078531225),(1429,53199193175658590463164552),(1430,940942028867007175288410374204),(1432,11806425148020893155345),(1433,314474553079800153585719427120),(1435,131949516365925),(1437,37783433260371048564957213),(1438,97318054715526),(1439,1139534415280120004),(1440,812122821762932697843678453768),(1441,123314344747336099095494722),(1442,14093884496544566927454),(1443,12147204133),(1444,2150128559605231334346751075393563),(1446,8892344063958369771673),(1447,314470321470415540720478142508),(1448,3137895),(1450,102762421305909871135719444),(1451,2576175539735679267542296971943956),(1452,314474552157359355011298205716),(1454,98966516506685),(1455,846776245882503288),(1456,138553766912117),(1457,125356406153333),(1458,8412616116501197168692),(1459,125906229371013),(1461,7969714103204348756103),(1463,77380587521266241387438240),(1464,3481959),(1465,7969898751339095335045),(1466,3189150858733424164177580376726053472253952017),(1467,9298185943824139755625),(1468,9335137994714465509540),(1469,972865490711134341),(1470,107598678099293235598630948),(1471,140754468438109),(1472,596741507091464576815783280772),(1473,810732055700734004),(1474,1724945185521860696),(1475,120960574455877),(1476,126035128867289459990429732),(1477,106389936675054052161806368),(1478,107601666485341776270606372),(1479,103366240837765),(1480,103366240018453),(1481,138552693170293),(1482,1153060609002873020),(1483,2576168111189339567431426643779657),(1485,314474552489441286234153926688),(1486,972894630655205529),(1487,38386973850990726257033248),(1488,12751003671),(1489,106390158035981287140098077),(1490,1013420427815624839),(1491,67102393539577835217404049),(1492,815232904736849948),(1493,21103847432788343848839105142306635796),(1494,1026918033095172228),(1495,38388006981251043833643039),(1496,114852565098911130903347229),(1497,1135011021691650204),(1499,125906229297285),(1501,65289669037080275546341511),(1502,990910679572979869),(1503,59156568563266547544185103954687098884),(1504,1139529467276402889),(1505,1153060607123431581),(1506,77379554481080115246923921),(1507,120960776315013),(1508,115758115495227372037423126),(1509,7969898756287098986646),(1510,14020097521898996146236),(1512,14020088509750529450013),(1514,307042983687519092713074475052),(1515,3925099953606785422212565201455916912747094048),(1516,980486898419931577271290789954),(1517,13134604256868827963428),(1519,13208337187768711176199),(1521,7261974179330826700152283356323872),(1522,107598678076773038438522948),(1523,210015244607582),(1524,210015244501051),(1525,13208337187768912502791),(1526,72846340826363998915141768),(1528,12618036865012607426579),(1529,108312969494662),(1531,12987079838376353505309),(1532,1026940575633997924),(1533,13577312605488242302993),(1534,299616552193149978855814496264),(1535,1031441424804290713),(1536,210015244632123),(1538,72845418376549429549342860),(1539,2271899778577775274351287710793772),(1541,981897982155915292),(1543,972864940955279495),(1544,812120101569158100485777981445),(1545,1085487370991116408),(1546,8412688192242478907524),(1547,1134993975838253151),(1548,2576175539736011349473519827648544),(1549,7859218291844841676948),(1550,108202919607636519910301769),(1551,13577312604388730732585),(1553,108202919607636520111628361),(1554,959366236432547868),(1555,72845455265533976401526924),(1556,14020088509751603462235),(1557,972894630655205523),(1559,2352999702804366491168061698342932),(1560,14647106653327127003140),(1561,1720444885033402462),(1562,72845455265533977341075596),(1563,8264902534729476866100),(1564,15089670863666976956420),(1565,107599010100150317097787465),(1566,8301940149613870915734),(1567,13208337187768711651407),(1568,14462814868921438027822),(1569,9445872508950931742893),(1571,1013430876733087897),(1572,299616552193190517850537328672),(1573,255046176938117856474140295190),(1575,139100368904345),(1576,1031441426146336916),(1577,309521886338924840862032855069),(1578,14757530380152145592326),(1579,103366241001625),(1580,77379554463060768935116959),(1581,940945655644529074519124279397),(1582,14966907014),(1583,14093884491596093440062),(1584,7969898762884168753285),(1585,117110136406169),(1586,14093884491596093464607),(1587,125906229338245),(1589,7969898756286629200020),(1590,1031443076219478164),(1592,6235715653377287422097),(1594,1139543212447015076),(1595,77380144799411771899814089),(1597,38388007003775639376035869),(1598,959377234703327385),(1599,1324083581899038729),(1600,1044928033289609351),(1601,13872496542763082096728),(1602,4320638572782744282642930532679768),(1603,2695489),(1604,117110136447109),(1605,99517144965253),(1606,13872496542762947772489),(1607,954862087519248519),(1608,1031423831812808851),(1609,103366958002694580072947734),(1610,72846340934460285912645768),(1611,881448370657337264749968695332),(1612,972888031169290375),(1613,163423802254450952530827460612),(1614,10603995231),(1615,14093884498193834369118),(1616,14020088513050675216429),(1617,1720444884026613847),(1618,1013420427815624854),(1619,2576128491667288936085707345477676),(1621,12986944728738331992096),(1623,107598678058758090038738980),(1628,881451091183207301929778053156),(1629,8412530530516292370460),(1630,684627416702812281),(1631,8301940149613401129108),(1632,9445872497402972487837),(1633,1085469776657326242),(1634,105014904504479),(1635,9445872497403442348194),(1636,886453928013460645695354896390),(1637,6678405983748827086872),(1644,69275071619143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2703291 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0c1ee80ef0abd 0x5540bc80210dc2 0x1a2c23889ad088e 0xd4c0e58b9f0a72) (w 0x4a40958321063e 0xca413b81210702 0x250402f88a3009a 0x16d444086cf0bce)) (q (w 0xb5c2c782a51326 0x3be23b8001008e 0x3bc0b081090535 0x13419482770242) (w 0xb5c23b805f1146 0x22042c780931282 0x402389930b6a 0x3be15286cf0bce))) (q (q (w 0x28a20aac4cf0831 0x15240bcc39f06f2 0x15f445183d507ae 0x55405e8c3d0bfa) (w 0x24c3458471099e 0x304c0c0419f8bca 0x28dc272851508fa 0x157c575839f0f3e)) (q (w 0x13418f86b509ca 0x11dc02f88a30396 0x1794049868b08e2 0x16d444086190a72) (w 0x67c36781819326 0xcc02380ef1342 0x217401c817f0002 0xb0c13240398002)))) (q (q (q (w 0x324c4d640ef8592 0x11c17c803882ff 0xb7c3fe89ac8073 0x228c09b85588537) (w 0x148429889c90a92 0xa6c50742a583d2 0x220429081e90b06 0xe4019804701ee)) (q (w 0x44c9853110ba 0x228c2a489c88537 0x1dec4f1817e85bf 0x11c44ae837f0906) (w 0xbce1798250873b 0x26ec4d9886d0082 0x163c1ce80930bce 0x25c4d6439d8a62))) (q (q (w 0x228c4ae8137012f 0xe744e0854902de 0x4023868b0072 0x19cc171439d9392) (w 0x2172171c68b1502 0xa6c0008993073a 0x143c28e881a8537 0x3dc1528880873b)) (q (w 0xf6e00082a581c6 0x228c41a82c9049d 0xaac1b481a5039e 0xcac17182030496) (w 0xd342c285211102 0xf0417a843300d2 0x2a443b1857b077e 0x1dec3c087530dd2))))) (q (q (q (q (w 0x25741bf84830f0a 0x236c3458471187a 0x126c09085310002 0x29fc17141a587b6) (w 0x1b841c3820d0906 0x151c095812907ba 0x228c19580990a86 0x7b40f18881106a)) (q (w 0x1a2c23881bd03d2 0x264a1fac0011282 0x696000885d034a 0x160c62c850f1035) (w 0x10064ae8a0f16de 0xa6c1ed83f50349 0xe401980471326 0x27220d2c00110ba))) (q (q (w 0x69414dc0010a72 0x68c09b8002834b 0x1a401b89ac87b7 0x257423883db07eb) (w 0x22040f480e3118e 0xf6e000899301ee 0x1e2423880071039 0xdfc4ec8adf1022)) (q (w 0xdfc1ed88a306a6 0x38c4e488c712ba 0x11c07b888103d2 0x69442e80011326) (w 0x26cc0b740078002 0xde41bf895d02df 0x27643c48a370906 0x1a2c00084711392)))) (q (q (q (w 0x21740d28007008e 0x2dba003c0011326 0xf6e4c9895d141e 0x69423883f502b5) (w 0x3dc44081e901c6 0x48405e895d06fe 0x11c42e8993000e 0x121424e43f58002)) (q (w 0xdfc241877b13c6 0x8341b6441788e2 0x278c4fc82e3093a 0x120c3c2877b0dd2) (w 0x2504023868b08e2 0x5ba106c0011392 0xcac04c820d06f2 0x4ac0948881106a))) (q (q (w 0x6f40f481ed06a6 0x257441b8c3d1146 0x11c3458471082e 0x26600089c90242) (w 0x5be62c854f1035 0x264c0d2809910b9 0x1e1fa80070002 0x266026832904ed)) (q (w 0x232c09b820d9146 0x11c2ad894108ee 0x76c10642778002 0x27242da88811282) (w 0x26b430489c0841b 0x21b426883810bce 0x9dc07e810904da 0x27642da8881041a)))))) (q (q (q (q (q (w 0xb5c00084771392 0x21742ad858f008e 0x9b600381a50002 0x76c45182dd0099) (w 0x232c4e485b51102 0x11dc16ec0e304ef 0x402381210ab6 0xb5c2f3838085c7)) (q (w 0x1f40b184d10b1e 0x2dc46580fd14fa 0x11c4e485b51102 0xdb623b855b0002) (w 0x1c7c2ff8029044d 0x12042728b430d6e 0x203c19f8a370ff6 0x317c06582a71016))) (q (q (w 0xf1c1a689cf00ce 0xe04538822d0c12 0xcc345823308e2 0x11401c88db1282) (w 0x1f40b184d1135a 0x156c46580fd14fa 0x16d444080b708ee 0x163c02382d71392)) (q (w 0xa6000836d1382 0xd4c18f8b7f1755 0x6f40ed88a3009a 0x16d444082e30052) (w 0xcc023868b1392 0x9b409080390002 0x442e81a5000e 0xcc1528046800f)))) (q (q (q (w 0xa6000899310ba 0x27020d2c13705bd 0x139404bc22f012e 0x5fc3c48a370902) (w 0x257400084711392 0xb7a0bfc001187a 0x11c345817f03c6 0x1c4d0885d0072)) (q (w 0xa40d280330002 0xa6000899310ba 0x1f441df837b0881 0x26b426f862b0ebe) (w 0x16142198a951382 0x27244d089410d3a 0x10bc0dc417f8002 0x1154551865b198a))) (q (q (w 0x26b20d2c5e30c32 0x1dec0d289c109be 0x143c28e84811036 0x1504451817f09ca) (w 0x11c44e485450a92 0x257429889a111b6 0x28ba0bfc001187a 0xa944e4817f0a92)) (q (w 0x126c09080010d16 0x21740f1840082ff 0x5fc014426d9326 0x1c42e8039008e) (w 0xa600089930066 0x27241a9862b0d8d 0x14841d28a951382 0x3dc0b28881141e))))) (q (q (q (q (w 0x21744d6899301c6 0xd4c62f417f8002 0x2a544e089c9054b 0x2b7c40889f109ca) (w 0x7a444042df93b2 0x204416f80f702fe 0x27643c68adf16e2 0x21b44518087135a)) (q (w 0x21744c9868b026e 0x148404b417f8002 0x272407b8881012f 0x44c9883712ba) (w 0x139411781b685bf 0x20dc4ae82df13e2 0x44c9868b08e2 0x220404b895c85bf))) (q (q (w 0x25e00080f7017a 0x8bc4e082a51359 0x204404b89f109ca 0x434589d915be) (w 0x5fc16f88a31392 0x25e000885d1326 0x148424080f71101 0x1e243578a3709ca)) (q (w 0x18644d683a5093a 0x11c441b895d036e 0x293205ec0010d16 0x20d4195817f857e) (w 0x7a40f689ad1102 0x6dc4ae8c3d037a 0xe944ae42df9382 0x278c5a689ad093a)))) (q (q (q (w 0x120432d877b0856 0x220440d80f708aa 0x1394290850f0a3a 0xb7c2f18619152a) (w 0x228c345847106a6 0x4844e48001017a 0x44c9885d012e 0x9b41ed816e812f)) (q (w 0x21740f1895d141e 0xa404b40bd9326 0x1c4d08039008e 0xa6c014c0010066) (w 0x17940db895c812f 0x5be09b805f0bc6 0x14bc0fa812105b9 0xd4c18f86b309ca))) (q (q (w 0x5bc45181cb009a 0x11c423b85b51102 0xe401980470d16 0xa42ad80071342) (w 0x2724000885d012e 0x179410c40078002 0x11c17c80068053 0x6240ec8aee800f)) (q (w 0x1272019c449057e 0x18ac1d28b1f0bf2 0x25e272822e8073 0x5be0ff838b11ad) (w 0x7e20c4c78315cd 0x2a444fc849f0242 0x285c36241b793c6 0x7e627b888083eb))))))) (q (q (q (q (q (q (w 0x169210cc07f14f9 0x2622117c393043e 0x2a2a136c8f10bae 0x270214dc8b90126) (w 0x118c28442dd8b7a 0x4c00c879485bf 0x17144cc42e3803a 0x8a45c0436d933e)) (q (w 0xcfe19f8347058a 0x196a10cc0890431 0x286c00543478c7a 0xe064f08b7c86f7) (w 0xe2e22785510afd 0xe4e61786651449 0xd221edcb8302c5 0x14845e24349862e))) (q (q (w 0x71c5078881106a 0x25740de81c50382 0x42458643f59326 0x107603b8a7c8803) (w 0xdaa01dc03b0811 0x19e4375436b821a 0xb7e36482de8813 0x1e9a217c0051935)) (q (w 0x19e455344418b8a 0xd7e2de835e888f 0x167a242c0050ac1 0x1a0465c449b800a) (w 0x10e045804289bf 0x52213cc4cf04f1 0x12a410741498396 0x5600a831a841f)))) (q (q (q (w 0x2a6a18dc5f30841 0xdbc16044218be6 0x95e23982568583 0x2bc21b7c5c7172d) (w 0x28ac0a144e78972 0xe62e380388287 0xe02189c6c90625 0x6fc5ba43818b7a)) (q (w 0x13b625c88ee837f 0xe9a1fdcbdb07f5 0x170461143a7899e 0x31e0ee80c689df) (w 0x95a00ac3e90029 0xdfc5aa42578952 0x14562388c2e8a13 0x266443c8687041d))) (q (q (w 0x143c2bf45439316 0x76c44745478a9e 0x114431e86608ab3 0x12041b281f48ac3) (w 0x152415241f58726 0xa462a7829086cb 0x27222b4c4d51231 0x264c02f88810b6a)) (q (w 0x1c2dd891908ee 0x15be2b4837b136a 0x206a2b8c5c11359 0x143c28e8291034a) (w 0x171c4e08a950d92 0x25742b889a1135a 0x4dc2b781e3106e 0xdec003856911b6))))) (q (q (q (q (w 0xe1c16041a5936a 0x28dc55c848315aa 0x2d3c362880b101a 0x250404c8129135a) (w 0xca412b8353136a 0x30bc279804d0642 0x27242a484710396 0x16f44d642578d16)) (q (w 0x264a190c9c10583 0x694451891904ae 0x2d340bc89b284af 0x2574190817988e2) (w 0x24643458257082e 0x26d41bd80070ad2 0x69445189c90a92 0x1b3c0c0824284af))) (q (q (w 0x2eac18f84e50d66 0x1a2c4c981cb009a 0xdec2b483530a92 0x228c4e482571342) (w 0x12020c0c919034a 0x27dc3c48a37012e 0x1b240bc895d135a 0x15a42a4868b08e2)) (q (w 0x272412b89a106f6 0x60448c81a51146 0x67c1fa821c812f 0x156c1dc8155187a) (w 0x26b20aac9c91382 0x27040aa895d0072 0x95c4d08181012e 0x246423889c90a92)))) (q (q (q (w 0x694451856906f6 0x5562e389ac812f 0x25744e085e11475 0xde44d689cd0c56) (w 0x268451b89e31492 0x1a1c1c9879f0f3a 0x83c27b81d317ee 0x25c2388c4f1102)) (q (w 0x33020c0c9c90a72 0xa1c35a82530cae 0x2b844798a7d045a 0x2204272834513aa) (w 0x7dc343820f185e 0x236c238869d0772 0x1c2dd80970a72 0x105a0cfc9b511fa))) (q (q (w 0x7e457541a58d0e 0x26841b884a1068a 0x14e4238895d034a 0x60442e81d71392) (w 0xc840fb41a5812e 0x1c0d283b9033e 0x21743dd81d711fa 0x26d434e89930302)) (q (w 0x6ea0c0c9c9012e 0x1840c0419f8d3a 0x81c2f4811c834b 0x114c54382e91612) (w 0x7e642e88db0242 0x10e4380893b0ee9 0x27c424f84e50f22 0x179c04b88db08e2)))))) (q (q (q (q (q (w 0x7e466288a2843b 0x6ec551821d024a 0x11dc34e81a50bce 0x118c364809711b6) (w 0x6ee42e86870302 0x21740e6819f1101 0xb141ff817083f3 0x236c3ba89010452)) (q (w 0x37c18e8206843b 0x2c245af811d150e 0x33142b6821d05d2 0x67c0d285e71546) (w 0x7e40dd85491146 0x25c4e488db08ee 0x37e0c084630d92 0x228c2a4817900c1))) (q (q (w 0x1a1c06f8141017a 0xee4364855b1392 0x1dd45ca40df8302 0x18642f0865b0542) (w 0x118c06f89a105be 0x604364809711b6 0x26d42b8800681bf 0x37c4ae818100c2)) (q (w 0x2a54189839c81bf 0x26840d288db06e2 0x37e0c0809701be 0x26d40d282c1000d) (w 0x23f208ec0df1382 0x2e9c01141798606 0x7dc0304023998a 0x60404b869d0772)))) (q (q (q (w 0x5540034097823a 0x27040c089b500c2 0x25e04b895d01be 0x54c5bd8c9908f5) (w 0x37e267813703c6 0x25c25480611325 0x32c15580f2823b 0x3ce19589ad0e4e)) (q (w 0xd4c1fa8881007a 0x5943828271023e 0x152448c8093174a 0x25744c982791382) (w 0x217408e84a708ee 0x12a405e88a31392 0x60604b84ab095e 0xe9c02082f31045))) (q (q (w 0x67e04985e71366 0xafc0d2c7271359 0x20d4195819f1382 0x6f40f481ed1102) (w 0x11dc05e88a30302 0x4742548993094e 0x12bc42e84ab12ba 0x163c48c89c9012e)) (q (w 0xf40e080f2817b 0x1c14138811f1102 0x24640498ba502ca 0x20dc45183530a92) (w 0x246441b88a3050a 0x11dc05e86c91382 0x264c257885d094e 0x25c255895d0952))))) (q (q (q (q (w 0x30f201ec9c9023a 0x47401e89a10832 0x12a44c984ab12ba 0x25c25384af10ba) (w 0x18643a883b6817b 0x1b242f288e908c6 0x323c4d6817f1382 0xd4c1958419197e)) (q (w 0x228c44088350a92 0x6f40f181e903da 0x246401e89a1017a 0x12a44c984a708ee) (w 0x12ac4ae811d0126 0x272404b84af10ba 0x26b41d382dc807b 0xa2402389a11916))) (q (q (w 0x11dc01e82d70776 0x12bc42e88db136a 0x12ac4ae84a91326 0x23f201ec11d012e) (w 0xab41b440978f76 0x121436e835306aa 0x14bc3a989f900a6 0xc7c3d4879d15d6)) (q (w 0x3a45fb81d309ee 0x313c44082e901ea 0x26d401e80e308e2 0x50425485391282) (w 0x264c4e4809706f6 0x26a44cc40bd91fa 0x28f42af83a50f3e 0x2f2079c4a908e2)))) (q (q (q (w 0xeb424240bd80c2 0x14e42388ad513b2 0x27e42d486c4823b 0x3ca08fc79d15d6) (w 0x11a079c1d309ee 0x21ec43c88770b82 0x21e2079c53901e6 0x228a0bfc85501da)) (q (w 0x48413b405f80be 0x3c442e80e308ee 0x26402f41819326 0x250423b89c90302) (w 0x26d405e80070b76 0x217407b88811326 0x17e01e891901e2 0xf40718a830309))) (q (q (w 0x330c1148252833f 0x6ee174833d0eea 0x38c0cf81f78126 0x1c2dd88db007a) (w 0x17c4ae89b5017a 0x22d416089a0833f 0x38c02f819f1382 0x26d405e8007007a)) (q (w 0x228c11b88ca80bf 0x60429c8099041a 0x25044da80e31392 0x11dc1dc84d11326) (w 0x2f401e80f110ba 0xfbc440409980be 0x11c423f89a11506 0x264c05e803d01c6)))))))) (q (q (q (q (q (q (q (w 0x272404c891900be 0x6060aa89c08133 0x2f4003805f0132 0x2a544d0405f936a) (w 0x257429089ad0b82 0x26d400381e9118e 0x2f402f80f71102 0xf4078885d01c6)) (q (w 0x2640c0895c8133 0x3dc44081e9118e 0x1c02f80f110ba 0xf407180bd136a) (w 0x38c54140999232 0x2572078c099007a 0x16ec2b888db03ee 0x26844da800701c6))) (q (q (w 0x3c40c280bd08fe 0x21b20c0c099007a 0x32fc0cfc2eb042a 0x6044e0815512ba) (w 0x17c04c80f1030a 0x2f401e80e3000e 0x67c48c4007936a 0x32fc0f4888101ee)) (q (w 0x21744c9895d118e 0x1c25784a90956 0x1e01e80e3017a 0xf644485d71131) (w 0x17e42185cd10a9 0x26c204cc557000d 0x244205ec9a50b7e 0xbec078c90f0b7e)))) (q (q (q (w 0x606527898a82ab 0x243a0cfc2fb000d 0x55400041f785f6 0x67c48e41f9800e) (w 0x8362d4849c840f 0x13940fa85a90dcd 0x83c434833f0d6a 0x19040b7867d08e2)) (q (w 0x2114049890d0a72 0x81c30c8567060e 0x172c48384ad03f2 0x67c00380011222) (w 0x278c08e41f58132 0x2fdc07a80e90f3a 0x21140d181db10d2 0x14e408f855e81d3))) (q (q (w 0x1ad419f886881eb 0xd4c07a84e509ee 0x232c0de80e91116 0x2e0c04981f501c6) (w 0x11c423b8307108a 0x12b4103864102de 0x172c4838567121a 0x67c00380011222)) (q (w 0x3a604c81f90c32 0x134c2158b4d161d 0x241c231865b152a 0x1b240cf89110b96) (w 0x16ec0fc861901d2 0x3a604c80070002 0x3d642985bf10a9 0x1c08ec0bd0001))))) (q (q (q (q (w 0x150c2df8876823f 0x83c18380f5189e 0x1c00081810cfa 0x3b42df8cba833f) (w 0x5fe07180f502fe 0x2341ab81f31195 0x9040bf824f0126 0x10fc17581bb01e6)) (q (w 0x38c4a38a831456 0x16ec23b869d033e 0x47c07482d70132 0x11fc00380010302) (w 0x2332079c0e90132 0x3d208fc8c90b7e 0x1c000817f860e 0xe9c2ea8356833f))) (q (q (w 0x4cc09c81370ef2 0x17542df895483eb 0x254c2e5899883f3 0x17f41d341f983f2) (w 0x67c64581f503f2 0x264003800108ee 0xa6a079c0f301d2 0x67e2dd88c90baa)) (q (w 0x264074847f01e5 0x3ce59b836c81d3 0x7d6003800101d2 0x81e48b85c51221) (w 0x1c074800105f6 0x87610b85a4841f 0x8de42d809312b5 0x17144aa809310a9)))) (q (q (q (w 0x16ec07d8307046e 0x251410781f50132 0x1e00380e90002 0x2664ad85c512a9) (w 0x512074c6c9132d 0x20c4064414586a2 0x6e20d8c1770362 0x206a0fac5510162)) (q (w 0x992107c5130a46 0x77c0d84237853e 0x152420741b18136 0x12ec15d4241964a) (w 0x6400e83748487 0x95e1cb839507e2 0xf0213bc1210f0d 0x2b6c48c427987e6))) (q (q (w 0xa26210864c850b 0x4ae36b812b1261 0x225a150c4cb0919 0xab609081370482) (w 0xaee08081110fc1 0x322160c25b11a1 0x21c1b942dd8156 0xfc41ba8b3e85bf)) (q (w 0x117c00c8013003a 0x230c2c488e10fda 0xbce36484cb0a32 0x122a189c399167d) (w 0x138c40d431d8a26 0x17fc1bc8be48643 0xcfe22c865e8653 0x1be41a806f12b9)))))) (q (q (q (q (q (w 0x3312056c05d0159 0x12dc4a843459886 0x264c18288f086db 0xdee17d890c86e7) (w 0xe4e28985230505 0xe7642a84ef1095 0xeee25d84b71095 0xfbe28c8c471599)) (q (w 0x1234080839b06ed 0x13245a686470446 0x10c405683b487e3 0xed61f7899c815b) (w 0xc4e28c8bc70625 0xfa41ef80b30159 0x2ce2668bc0815b 0xdb204cc9450131))) (q (q (w 0x13ec2b2436d8966 0xab403a43ef887a 0x28f21f9c4cd0226 0xea6259855f0752) (w 0x20521fac2c704c9 0x6da1ffc83b03a2 0xe2207cb450cda 0x122a01cc36f0cda)) (q (w 0x12421b7c38f099a 0x12640fe44178226 0x278c3158a61036e 0x4aa0dbc9f91522) (w 0x56a094c9310252 0xeac503412b80ee 0x43424941fd8c5a 0x10c636887568833)))) (q (q (q (w 0xe943388a9d0945 0x13ac5c5443993ee 0x276c4fb443d8a66 0x157c275843a88a7) (w 0x1d54285443b8ac6 0x273421c84730e32 0x1daa23dca9113c6 0x19b4239871b0a7a)) (q (w 0x2a444f189cd0872 0x20ba241c9f917ce 0x121644d813718e2 0x31c20ddc1130375) (w 0x1266412886f021a 0x4dc24c84cd1795 0x245c2668a148933 0x21240b044a192b6))) (q (q (w 0x31c2279c49309a7 0x205c43184f7826e 0x2354058863e8a17 0x19740f0808d1646) (w 0x143e08684f68163 0x444080822d003d 0x218c40b850b09c2 0x17941eb44e190ca)) (q (w 0x14861c784cd0126 0x8cc48e84831221 0x19ac59289b08a7b 0x10e44cc83830b32) (w 0xf743b5871f0252 0x504002823301ce 0x27dc4cc40e78406 0x39c094c6690cf6))))) (q (q (q (q (w 0x4a6094869081cf 0x318c07389df0fd2 0x278c54889f90a7a 0xbec0a080050aae) (w 0x12cc2b184351956 0x307459283ae81cf 0x1e3456f8b711022 0x1ccc3e38999139a)) (q (w 0x28ac06c899b0516 0x19a45b1867b0226 0x1f9c34886650cce 0x32ac0a0800501ce) (w 0x12cc2b184350886 0x2c945d4891c81cf 0x1c34e89f908f6 0x2a1443b447b8466))) (q (q (w 0x1f9c3488b630cf6 0x13ac26e8a5308f6 0xbec2ab800701ce 0x39e259855f0ac6) (w 0xf7438f84391221 0x50400282331226 0x10e223dca9113c6 0x227444d83dd0e3e)) (q (w 0x36412c8229049e 0x8cc23d81131456 0x2a444f18141000a 0x27dc52984848873) (w 0x278c21c847309d6 0x13dc44c4439800e 0x2d8c33d8113105a 0x39c21c87e70d22)))) (q (q (q (w 0x157c6558435088a 0xbec2ab84b30ac6 0x278c546812881cf 0x12cc073879d0f42) (w 0x222c27b881e81cf 0x294c2858129950a 0x72c0e981d905f6 0x39e2ab800701ce)) (q (w 0x10e64f189f908a5 0x19943348abd0d85 0xd4c21c87e70d22 0x11fc4968911123a) (w 0x114e17d83b90966 0x11ee48b8a6b1169 0x12745ff82fb1259 0x19a42b1879d13c6))) (q (q (w 0x121623d878b0886 0x12cc00382fb08a6 0x114e07383b90aae 0x91c21c822514b9) (w 0x2c616780b089bb 0x158c2198445103e 0x244448e84dd0f3a 0x178c30c847f1116)) (q (w 0xbec24282fb0966 0x155c259800708a6 0x72c229c0e70772 0x294c09484e088ff) (w 0x11fc0e981d905f6 0x155c00380e708a6 0x4a6059893681cf 0x484229c4cd18d5))))))) (q (q (q (q (q (q (w 0x2d8c24f89530226 0xda223fc6690cf6 0x162c5f18355124a 0x25544b08891069a) (w 0x93c17a843d0406 0x21bc18f835718c6 0x322412c828b0452 0x297c06c8a8505d2)) (q (w 0x1c4a988b9120e 0x2a4417d8141000a 0x277c3f9875313f2 0x1a443f887a50fd2) (w 0x155c07389e308fe 0x30c40f43558966 0x92c5ea8a730892 0x1c241018273073e))) (q (q (w 0xde438f85990b2a 0x122c022822d07ba 0x1f8c21e858b17c6 0x58c0808a531222) (w 0x22bc4878b8309e6 0x50400282331226 0x1e943f489df05f6 0x133425986910fe2)) (q (w 0x133450a86470126 0x1e942b18cab06aa 0x2a4423f86910fe2 0x12cc003869d13c6) (w 0x13ca061c0e70aae 0x44c26680930c8e 0x19ec5b188c912a6 0x12cc06187e70d22)))) (q (q (q (w 0x1a42061c0e70aae 0x1e844f18a8d08fe 0x30c2728b8b0f3a 0x30e07385570966) (w 0x9ce4838a5f1169 0xf4c07d84250251 0x14841c785e5063a 0x30c13984cd0126)) (q (w 0x39c2ab800705f6 0x7c0e1888e8187 0x44408681371932 0x24c60d81630e0a) (w 0x2242094c1bd099a 0x72c0e981d90932 0x39c0618129037a 0x13bc4d340c38aae))) (q (q (w 0xa5c62040e78bea 0x39c2778b050e66 0xefc01382d48253 0x136c63f41c38786) (w 0x162c31783c306fa 0x110c1d284ef160a 0x4a42c5837c84e7 0x50400286411362)) (q (w 0x271413989b08253 0x2a443b287a50252 0x1fa43f387f113be 0x26f44d2867b0d22) (w 0x142ab82330966 0x14cc29b85390282 0x1d6430f41298186 0x31241df83f90386))))) (q (q (q (q (w 0x12cc34887f10eca 0x1114058883884e7 0x26c41d282730866 0x1400385e30c32) (w 0x14e44de858f0282 0x110c4e240b1993a 0x1400380b104e6 0x33644de858f0282)) (q (w 0x299c45a40b18a72 0x4a4058867f123a 0x30c29c8557000e 0x221428788388163) (w 0x155c64e81d303b2 0x2c605880c30a72 0x4dc0b082fb14cd 0x32744b084cd0126))) (q (q (w 0x1c06185390162 0x179407d40b18aae 0x120c27d83a88187 0x1f7a094c4b3074a) (w 0x2a1c11680d9020e 0x9ce644884105ea 0x90441e856d0b21 0x278c64482730242)) (q (w 0xcbc1b4427393f2 0x158c65580d7169e 0x1fcc3f887530f4a 0x19944e786370d22) (w 0x1b0c54989db0d8a 0x2fa40948273069a 0x8cc25989e313f2 0x2a1441d8857000a)))) (q (q (q (w 0xbec42288610aae 0xdc42540d78162 0x3ec1bc838f00d2 0x214c10b85e316f2) (w 0x1f9c34886690cf6 0xbec42284b301ae 0x2154058885b0aae 0x6dc56c40378162)) (q (w 0x24406188530cf6 0x18ac4258033102a 0x1a42019c4b30072 0xcc42a40d78cf6) (w 0xbec4228861006e 0x2b6a019c0b10aae 0x14e443040378162 0xda019c0b10066))) (q (q (w 0xcc0e9883b150a 0x27e420740338162 0xce1838032806f 0x1f9a058ccc50ad9) (w 0x27e455240fb806e 0x171442d412993c6 0x2cc00c41b790aa 0xc741e98425076e)) (q (w 0xe3c26680930a42 0x3cc04c81b705ab 0xb2c111432f8b76 0xca1aaca971902) (w 0x155c04981bb02aa 0xcc08f81f90b76 0x331208fc03302fe 0x172c483415584ba)))))) (q (q (q (q (q (w 0xcc17d817f9222 0x6ec16a8ada8377 0x155c08f80330b76 0x330c114824c8377) (w 0x85c1b8833d0eea 0x155c08f816f0376 0x47e32080330b76 0x81a0b7c24f03e5)) (q (w 0xcbc1c7821d0602 0x16ec2ab80f30132 0x1062019c11f0066 0x19b44fb4099899a) (w 0x27e44f18b250a92 0x6ee2648bc0823f 0xf3210ec547125d 0x218202ec3d700ba))) (q (q (w 0x234443e430194ce 0xeec2f7839c86af 0x1af43fb437d8cf6 0x28a1cec67b09de) (w 0x28e325828d0c06 0x179c2b083931429 0x36416289511462 0x93a146c8c50226)) (q (w 0x47c5828897044a 0x44c06c8259051a 0x1f9c54882fb121a 0xcc46280070d22) (w 0xd5415d43a98cf6 0x179c462864709e6 0x122426942bb8126 0xe4c22883d70722)))) (q (q (q (w 0x12dc146837a86ab 0x262400389970752 0xd6444b428d8066 0x3644a88a87023e) (w 0xbec486811307e6 0x1f9c4f189f9055a 0x262433d88c50d22 0x3a6019828d01d2)) (q (w 0x13ca146c8c506a9 0x191c15d82ad8226 0xdb42f38093051a 0xcc46280e9094e) (w 0x25441f9837a81d3 0x3a44c889970a0e 0x2a444f1855710a2 0x19ec34887e713f2))) (q (q (w 0x3a601981811312 0x4e409983e70725 0x44c644816109e6 0xdb4049837b118a) (w 0xcc42880e9094e 0x141c44840e98aae 0x872146c8a1114e 0x6ec26484630716)) (q (w 0x87608d87de8377 0xaee63b8c5d1699 0x22445828ba10739 0x1a443f38a910576) (w 0xd4c44c8a710cf6 0x2ca44834355869a 0xbec24e839f169a 0x278c2a4811f13b6))))) (q (q (q (q (w 0xc4a1bdc7e713f2 0x10e4298857f08be 0x132c36485191122 0xfc2189c2f303c6) (w 0x179c2318b291546 0x1f9c1bd88870626 0x78c36485190aae 0x311c5b1431385e6)) (q (w 0x155c1aa83130d22 0xbcc0f186c90a32 0xd5662389068627 0xfc21bdc51905f6) (w 0xaec55180171652 0x1b2428c85e708c6 0xc4c25b837b0577 0xca41e643138aae))) (q (q (w 0x179c23187bd073e 0x276c425849d0992 0x14641a98549023e 0x9ca194c9f913c6) (w 0x6ea1a2c841068a 0x26da0ddc6c90a32 0x277c194883d068a 0x146434887e90fce)) (q (w 0x7ea194c67b0d92 0x2a1466381ef0452 0xeec57481bb15b6 0xc4c42988410652) (w 0x14642ab86c9076a 0x311c48e41bb81d2 0x218407482fb0a32 0x724134844083df)))) (q (q (q (w 0x12820fdc42107f6 0x27e41b2811f05f6 0x1e5428387ca84d3 0x2dec0b1810100fa) (w 0xa340f1813702a6 0xbec445428d8996 0x20dc44384f30226 0x9a414680930c8e)) (q (w 0x132c34887e71522 0x297c0a942698cf6 0x404423428d9122 0xa343238837111e) (w 0xd341a982fb14e2 0x146413484b70996 0x7b41ab4313800e 0x2e0c17a8c3d04b6))) (q (q (w 0x28ac27943298126 0x24c32383290226 0x1284065822506aa 0x14640d1854905f6) (w 0x222a194c4b70996 0x191c41b8887055a 0xca417d828d0126 0x1c13484b70626)) (q (w 0x7da134c4cb0a32 0x24c32384f30226 0x7de46484cb12a6 0x2dec0b181010a99) (w 0x22640f1813702a6 0x7dc25b80390a92 0x14642658269133e 0xfec104884483ef))))))))) (q (q (q (q (q (q (q (q (w 0xd3c1a882730392 0x215c0028233069a 0xda412484408413 0x6f40f28815057e) (w 0x82462f85310b02 0xeb441e80a30866 0x7f410283651946 0x2a444fc87fb14c2)) (q (w 0x1f9c3f7875313be 0x8cc34887f30fd2 0x19ec42b8519000a 0x7ea051c62b0b16) (w 0x69c14a816d02d6 0x2a1441d81c10356 0x7f456d83ad092e 0x277c3db87fb14c2))) (q (q (w 0x202c406880f0e26 0x15241b280cb1026 0x215c002823306a6 0x7ee2c5867b10b6) (w 0x20411681550ad9 0x322453d81070fbe 0x28c0fd883d15b6 0x216c315837d0992)) (q (w 0x7bc0fb88531082 0x3a42ab869d0376 0x7e415d80f48147 0x155c07480a301e6) (w 0x3a60368c108147 0x49e09383ad0945 0x2a52051c3070145 0x179416a41bb8a32)))) (q (q (q (w 0x7de15c864c83df 0x110207dc0fb0d21 0x1c6415c87330c16 0x16e402882270392) (w 0x2a441d284371636 0xd3c4fc862b1946 0xb5442841fb86a2 0xcbc2e581bb12a2)) (q (w 0x44c61b41fd8b76 0xbec2c78851121a 0x81601985570146 0x2b12104cb511839) (w 0x7ea124c4cb0602 0x199c2fb869108f2 0x18ac25b8a91183a 0x194c1b18b2083f7))) (q (q (w 0x18ac0fd87d117f6 0x12dc01c85490a62 0x2a444fc85fa83f7 0x8244f642698c56) (w 0x1f9c34886650cce 0x11ec31581fb04d2 0x7bc1248355096e 0x1411980070996)) (q (w 0x146401981fd05f6 0x155c05182050376 0x1524058883c83df 0xd0c3ef88610072) (w 0x22d46448371020e 0x211457283bb1096 0x6ec0f7884110b6 0x155c17d82050a32))))) (q (q (q (q (w 0x2442051c3070146 0x215428c82fb188e 0xc1c05180331316 0x264c258895c8067) (w 0x6ee29c80388163 0x7be0e981d9102d 0xbbc1618b2b0495 0x79c008809b042a)) (q (w 0x2240a741fb811a 0x81608d8bb683fb 0x1272104c33713d1 0x92661f84130ce2) (w 0x29c41168155191d 0x9ce0ec856282ab 0xa3648480071215 0xab601980070f35))) (q (q (w 0x6c00880171182 0xad4003814c8577 0x1a9433286a68587 0xc4e2e3873885df) (w 0x85c6338c810f29 0xca62dd81f91922 0xcbe1988323194d 0x277c3db82350b2d)) (q (w 0x18ac599880b101a 0x1804340858b193e 0x129c3488a0a846b 0x87e10f8b12868b) (w 0xd2a0bdc17b0695 0xf721a5c1950632 0x294c174435589d2 0xd5e16b831f0666)))) (q (q (q (w 0x1321bdc32b0099 0x1114561437d865a 0x6ee25881ba8717 0xe4e239854113ed) (w 0xe763df876501d1 0xea6003803312c9 0x84c062810d02dd 0x320454b8c9902c2)) (q (w 0xf4c280806500c6 0x24c2f2838f0a42 0x242c019828c82df 0x34e1fc80d2851b) (w 0x7fc17d8c63115d 0xed6000879b03ff 0x22f214dc29b0aad 0xa6c2f2819f0002))) (q (q (w 0x67e1dc855703fe 0x67c3ca85cb0769 0x233400b80110036 0xefa0cfc8db1082) (w 0x1f320ffcc3f0746 0x5c008801b033e 0xa6e2f08ab6833f 0x8d21d1c337003d)) (q (w 0xc1c0cf42358b86 0xede2748c28876b 0x19321f8c51b0925 0x16f4315869302ea) (w 0xc1c53e41758c02 0x6c00b819f07e7 0xbec53e40118022 0x17443b08bf8802f)))))) (q (q (q (q (q (w 0x1d821fdc6410b76 0x3094248440f8bca 0xbba20cc4e509fa 0xbbe3008b89168e) (w 0x19043b084378ef2 0xa0c20c87e913ce 0x1dc4023879b0992 0x1f8c1fd84a70d22)) (q (w 0x1eac33c8375002e 0xb8c53e82b5055a 0x441f083e707da 0x11042f284368883) (w 0xa0c3f489e70832 0xb8c25384c90d22 0x11c3cd87ab0cf2 0xdd453e82ad07f6))) (q (q (w 0xfb41f083e7056a 0x5c3f187710022 0xbbe4f382ee886f 0x1fa4177840f17f1) (w 0x1f7c27284bb0d22 0x1e6c21b8b9d0916 0xfec3d580470cf2 0x1dc43208a7d055a)) (q (w 0xfb417182b506ea 0x1f8c00883e107ce 0xc243ef42ef802e 0x1dcc1ba8b9d0613) (w 0xc221fdc0010f36 0xf9c1f682e3099a 0xbbc3b9801107c2 0xbbc00b87e307f6)))) (q (q (q (w 0xf9c15a80010f36 0xb8e00883ed07c2 0x129c25d8b9d125d 0xfb4171881a8613) (w 0xb8e00883e107ce 0x1dcc17185db1035 0xf841f383ed05de 0x18ac60e42e38022)) (q (w 0xce40428a6c85df 0x21628284f1064e 0x1f0a193c3f30fbd 0x111c3f887a514a2) (w 0xad425b82ad0f56 0x441f683e107ce 0x124219cc2e314fa 0x139427e8c0b06d6))) (q (q (w 0x43cd83750672 0xad415687ab0bb2 0x441f683e107ce 0xce619382e314fa) (w 0xce414184cb0915 0x1764000879b064e 0xf9c15a8a7d05c6 0x441ba83ed07c2)) (q (w 0x146c1d186a286d7 0x2e743f1836b09ca 0xdd419c82830996 0x1764000879b0cf2) (w 0x1eac22387e913ce 0xf9c15a84b7055a 0x29f400883ed07c2 0xfc2141c32705c6))))) (q (q (q (q (w 0x1a4c3e142e38996 0x29f415687ab0506 0xfb41f083e7056a 0x78c00a42838022) (w 0x1a0c4e340158aa2 0x8b412542ad800e 0xce6088848e864f 0x102425e80851161)) (q (w 0x1fa44f386010d26 0x1fbc3fd87e713f2 0x38c57d8872810b 0x5821b5c2e918ae) (w 0x2a5c17285e709a2 0xdac18b8cc3064e 0x331464e88950396 0x1f4538834d04ba))) (q (q (w 0x25dc4608139045a 0x21ca1b5c98712c6 0x1fc40c787a50da6 0x232c2df869101c2) (w 0x8543e6813312f6 0x27444bb82e905d6 0x22d44bc89630cfa 0x242c64e88950396)) (q (w 0x155c183884f05f6 0x13d463d418f92ee 0x76c4c285bf10e6 0x80446580d912f6) (w 0x22d44bc818f026e 0xc1c42785571182 0x258c4bb82fb1216 0x43c3e640d993a2)))) (q (q (q (w 0x213c06c818f81fe 0x36617d890b060e 0x32743f389f918bd 0x9742e28cc50d22) (w 0xdac1a6898112f6 0x364116807d14e2 0x213c17d890b1182 0x27444bb8557060e)) (q (w 0x3664c389630cfa 0x97609981390f99 0xecc21280ad03e5 0xaa44c28a73189e) (w 0x9943b48943054e 0x155464e84a7099a 0x93c0b0834d062e 0x8b403e8a71117e))) (q (q (w 0x84417489771182 0x25ec2df898718c6 0x22d44bc8c8904ba 0x2a4c5eb40ad8226) (w 0xda42cb8be318ca 0x277c54889f90f4a 0x1fa43f387f10ea6 0x19ec34889430fe6)) (q (w 0xa9e0e585bf0b16 0xa9c25380750989 0x8041a68c9d112a 0x24cc18c8265150e) (w 0x9744bd80ad0f9a 0x8444bc831f130e 0x322445a82e90406 0x25dc06c811318c6))))))) (q (q (q (q (q (q (w 0xbec48589271182 0x2b62ab8307109e 0x130c007807d0f99 0x129c172807502c2) (w 0x64a06cc215042e 0x166428183330f62 0x26cc1d38379130a 0xa9e4b18979130e)) (q (w 0x261435a85750d61 0xafc1c087250bfe 0xd3415389810c56 0x20a43e6883714e2) (w 0x32fc43981ed01fe 0x1a2426180db194a 0x9744bd858b01b2 0x80c10b821512f2))) (q (q (w 0x242c183884f0aae 0x1a344c380ad05f6 0xb0419340d98d1e 0x3fc3e68a710736) (w 0x9746528cbf03da 0x130c6458093106e 0x213c2ab80d918c6 0x2b417d890b060e)) (q (w 0x26085800881b3 0x330c14f80ef05a1 0xc9c0aa825b062e 0x230407f87cd14e2) (w 0x2417582e718c6 0x20843e640db84ba 0x36e64580db00fa 0xdfc4b184cb091d)))) (q (q (q (w 0x24c3e6894f01fe 0x85410b897900fa 0xdfc4b140ef86f2 0x5562ad84cb1466) (w 0x26cc05c872f1301 0x8b45388c97129e 0x44c0f687cd12c6 0x584502816301fe)) (q (w 0x16641bc80ef02aa 0x1fa43f389df1522 0x25ec2df858b0d22 0x8544bc825d0cf6) (w 0x36406d8203042e 0x213c17d890b130e 0x2b60568557060e 0x2e603e80870f99))) (q (q (w 0x30206cc5d70d21 0x2722060c259153e 0xa0401d40db860e 0x13942c688a681df) (w 0xde41128417049e 0x2a443d28599160a 0x1f9c3f8899713be 0x162c34884cb0fd2)) (q (w 0x252c4d884b7182a 0x269431d845312c2 0xc0410b8211042a 0x238c2ab82fb123a) (w 0xcc4e586790406 0x21844e48975130e 0xe4419c40db81b6 0x93e08682e282ab))))) (q (q (q (q (w 0x1232140c1070919 0x24b450342a78a36 0xe541c6890f16ca 0x1fc3f142c19222) (w 0xf7c1f4852c85a3 0xc0629c8c1885c7 0x139427e8a530919 0x294c150432788ee)) (q (w 0x118422b89368543 0x426084815c8673 0xdae22a845f126d 0x207c1c0c2bf09cd) (w 0xe8e290890e8737 0xe9e27a86830a29 0x250a1efc4b31219 0x1ac36b43f186a6))) (q (q (w 0x118c103406d80da 0x176448b43f382fe 0x448443fb920e 0x1096265840f9216) (w 0x276401680530935 0x278c240847d093a 0x15743cf879d146e 0x247448584710a72)) (q (w 0x246c33c84e50866 0x60c48684bf051a 0xa342958b0f0282 0xfea016c3f31212) (w 0x143449b836b089e 0x5ba1fdc02d0806 0x17344728adb1422 0x11dc457891101e2)))) (q (q (q (w 0x5fc1dc802d07f6 0x3c6000890a805b 0x242a1fdc4b31215 0x113c4838437896e) (w 0x2434201850d126e 0x103e016840f07f6 0x329a1b5c50d06d5 0x2d14303864f0566)) (q (w 0x245c49c8bd1103e 0x14341b588690672 0x9d4510890d0a36 0x27e43d287fb0812) (w 0x1f9c3f887ef13ce 0x1a4c55686910fd2 0x242c0008909123a 0x19e40168911081e))) (q (q (w 0x244c481828d1236 0xb648c84e50866 0x246213ac601183d 0xdbc14242b3860e) (w 0xfa4016855b08d6 0xf6a1b5c64107c6 0x132c0f6808d178e 0x11b448c806115b6)) (q (w 0x243c1b5890d15ca 0xfa4484802d0c02 0x24721b5c3e30c82 0x10cc2e286791402) (w 0x29a21b5c91906d6 0x1a043008be5057e 0x2b94232890f103e 0x1324520802d0866)))))) (q (q (q (q (q (w 0x122a1edc5c5005a 0x30e2207c691094e 0x194401783dd0572 0x2f9461d888d04ea) (w 0x277c54887fb16fa 0x18043f487e70fde 0x10dc348402f8b16 0x240c487802f04eb)) (q (w 0x171426c84331226 0xbe1ed89070cf2 0x4ba13ac275120d 0x2b6c5c184cb03da) (w 0x12dc1df412f80c2 0x11b41cb812e877f 0x24641f1864107d2 0x24641ed802f1212))) (q (q (w 0x1ac218412f9212 0x34c1e181c3004e 0x242c4968bf10626 0x122c2538425108a) (w 0x1fc44f18765025e 0xbc2c782750fce 0x10cc48183db120e 0x246433c85c5005a)) (q (w 0x1eca017c90906d6 0x243c2c5890b0966 0xa1404c8379071e 0x243423584fd10d2) (w 0xb41b58919005e 0x19041f183e91212 0x2661468918805f 0x2bf2017c02f1236)))) (q (q (q (w 0xb42c1412f8bce 0x30c43b5402d8b0e 0x9d629c8635139a 0x155a142c11113e9) (w 0x294c53b4313811a 0x145c49b436b90d2 0xa6418788e6872f 0xc3e34986c31866)) (q (w 0xe5a1f1c67910b1 0x1a1410443978a1a 0x2cb2104c69309fa 0x14221f4c9df13ce) (w 0x28dc1bf86010dc6 0x2d44530443193be 0x104412442a5854a 0x4e4099879a8493))) (q (q (w 0x259c4908c828823 0xc5c13d8236886f 0x9ee0e98c52846f 0xe0c2398beb04e9) (w 0x30ec2cc89f70946 0x20344ef8ab90f6e 0x162c34085391016 0xc5e2e0891f074a)) (q (w 0x11cc13a83830049 0x13bc2518c3b00a2 0xc5c2e08b0513ee 0x202c4ef8539074a) (w 0x20343db8abf1572 0x2aac1a240258b16 0x2ae454685b10b56 0x35418883ea84eb))))) (q (q (q (q (w 0x1d9c35182e10056 0x276427a83ad0902 0x141a285b308e2 0x28dc29c84a70d26) (w 0x2ae4546880b13ce 0xae40682750f6e 0x16fc2d68aab1415 0xc4416d83ea85c3)) (q (w 0x1d9c351838701aa 0x13d41d685990902 0x16cc015847113b2 0x1413a82e1068a) (w 0x14e425386810d26 0x202c4f389df146e 0x20343db8ab9151a 0x61c217402b8b16))) (q (q (w 0x1a8c06a82db070e 0xeb4240876708fa 0x11c411f89d909ea 0x129c34083450b6e) (w 0x2a3440589e7146e 0x1e9440687b71572 0x164a0c3c58b1022 0x16fc505847109ea)) (q (w 0x1a04349802b030e 0x279c51b8539094e 0x39c012402b9016 0x1edc25380050056) (w 0x1a041db4025901a 0x12743388a9c8057 0x39e54889e30946 0x1f2a0c3c4b717f9)))) (q (q (q (w 0x153c0da42758506 0xccc41d41b582ee 0xeec263894e8507 0x217216dc2431306) (w 0x45413a42e18aae 0x71c44b43118206 0x95c2d043179056 0xd16212891884af)) (q (w 0x2424078c0f11231 0x25c400389828707 0x876083821c870f 0xf5a0fec4cd03f9) (w 0x4aa1c6c38d08ba 0xfdc385412b826a 0x1fa44f380d30812 0x19e434887f10eca))) (q (q (w 0xab633e82ac81a7 0xb6a058c36d0161 0x44c10e42db8282 0xede0f38400843b) (w 0x290a0fac1e503e9 0x1a0c34a43eb8992 0x35e2e880d68803 0x362177c5c705dd)) (q (w 0x77401140d98cf6 0x7762e382688047 0x5ba134c4a9074d 0x12a4096416f899a) (w 0x2162e88084825b 0x241a187cbe7061d 0x172c4d743298652 0x32043ec43a792be)))))))) (q (q (q (q (q (w 0x7e46488c67042e 0x16ec19485cb1222 0x4840f48ca483f3 0x11c40c5857910d2) (w 0x222c48e80071236 0xcec04082868653 0x172c42a42879996 0xbec0fc83071096)) (q (w 0x226c2df889883f3 0x26bc2df89a2884b 0x10bc0a380bc885f 0x3cc5a6839f084a) (w 0x7e441b84ad08e2 0x2f6000800700c2 0x324410b8c8106ed 0x2d3413a40f398ce))) (q (q (w 0x324410b80f31902 0x20dc05e832918ce 0x67c17d85bb095a 0x403081f9060e) (w 0x2d5c143883a817b 0x38c0db831f10c2 0x1842dd88b506e2 0x3d456d8307033e)) (q (w 0xc1c0fc80bd10be 0x12b423882ad000e 0x30ca05ec0610002 0x4c13a40f3841a) (w 0x8360bb817303f3 0x2eca143c4fd13f9 0x51418d425984b2 0x1a4c2a2854107c6)))) (q (q (q (w 0x1f9c4fc87e913ce 0xc6e0038966828b 0x25a2194c469184d 0x30ca212c0070066) (w 0x220a209c4150826 0x1422051c8710146 0x2a22220c4710956 0x224084444383da)) (q (w 0x5dc28884e28213 0x11262868ae4888f 0x19fc5b082171235 0x115618389c6889f) (w 0x324410b8c810f55 0x23fc17d891b18ce 0x16ec4d7842f0b9a 0x271c22a885f0002))) (q (q (w 0x10b6044842c885f 0x251c22fc1330e95 0xc6412c826488d7 0x11e60708a6f087e) (w 0x251c13f8a710f55 0x25cc23588df08f2 0x11ee2ab846b885e 0x2ddc0ca8b87030d)) (q (w 0x2b84070829316c2 0x155c1e7808d1922 0x61e034895f08f6 0x65604180770f55) (w 0x18223dc50d188d 0x132c08982a708d6 0x117a235c995130a 0x44c0af8165050a))))) (q (q (q (q (w 0x114c559842c88bf 0x11e2216c11302c2 0x11e61408a6f032e 0x44c52b83cf02c1) (w 0x13142b5825e879f 0x26bc14989c7130a 0x1a423c8195182e 0x10b44af83cf02c2)) (q (w 0x6f4235811311be 0x2fcc247419588be 0x44c099813918c6 0x271a0cac137032a) (w 0x44c0b0842d030e 0x61e4c2819508d6 0x10e412382771551 0x6561d2853913c6))) (q (q (w 0x1f9c348844f0aad 0x272c4d783a7032a 0x2614266895f094e 0x61c4e3846b18c6) (w 0x4ae0f0812a830f 0x97e4b9842f1309 0x80c4ff4187830e 0x180417482eb063e)) (q (w 0x36403083de84ef 0x9bc1f140d991ca 0x9be4f389df0c1e 0x1a42149c539083d) (w 0xd3458543a7840e 0x19e425b89430fee 0x16dc112828d1236 0xf3e2e58671074a)))) (q (q (q (w 0x1ccc03682790785 0x1b61d787c70f92 0x1ac36a871918fd 0x7fc1e18073004e) (w 0x244c1e7806d082a 0x11d423984b71206 0xe942db85b3052e 0x3152013c5cb0ce2)) (q (w 0x34c31a8b250e6a 0x19b425b83a50b96 0xfd2035c47508e6 0x10ac13e406d859a) (w 0x72c29f88ea80e7 0x16a443541ff86a6 0x2c6213cc53906c2 0x10d42b1409d813a))) (q (q (w 0x72c13c891c84fb 0x2f4256842f121a 0x2444485828d0706 0xe0a14bc4771232) (w 0x246448884770b8a 0x3bc3a78bf2859b 0x2ac068825504c6 0x7842338b23059e)) (q (w 0x9e448542638126 0x98c40f81d9123a 0x246c41b890d07f6 0x5fc2e6809911ca) (w 0xb3448b80f10b76 0xa5c44589111232 0x4cc91915b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,378854991757508693059210297365),(2,548888),(3,16979255381),(4,8301850071023783952520),(5,1376296),(7,8412688192242479177875),(8,163),(9,119860593524869),(10,8301967165713808564359),(11,80273342496821),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,67101729398243836627697809),(18,7768700182563646550120300613918744),(19,3992279870912466167651308618905966601438658585),(20,125907571646597),(21,14020088505353087230043),(22,77379554490087313092378676),(23,66196400173633820154298420),(24,7674638256168252850309),(25,139102516093015),(27,1022576860013929463193736511575),(28,38387564200847579227545673),(29,108313439338637),(30,8412471989218493407262),(33,76171182104311845520310405),(35,6235476935654773530676),(36,105015240073375),(38,572010483016966175),(39,19948973304261589441044484),(46,8560262142083443753095),(47,756688308402987032),(48,1843368),(53,285857938298934920414805048608279954421905477261778950),(54,1085469776657268881),(55,900799098364567561),(57,5192920853160968408155732638793927),(58,68916741616796746657218708),(61,515043811359123902082040602744),(66,7646782895130054720405976321114141),(71,67707668038566549719777425),(74,1843241),(75,11275534456),(76,12080291892),(78,72845455256526777952116878),(81,47152682302493003382161436),(82,1376309),(83,389300641935207681905832873525591345864708),(86,991318),(88,123158724812887),(89,1139527817472057497),(91,6235720159176139391109),(92,761192459464155222),(93,262463237744553761983627837444),(94,123703179010133),(96,8892375593004119204005),(97,9335083936124767641736),(99,6383334645262242160775),(101,38387564200851427920691238),(105,314474553374930035568724746310),(107,1693419987928916056),(108,113645668628312942491394100),(109,11073994836),(111,8301940156210873573496),(115,8377363106487111451338147499655208),(116,812120101569158100485778120709),(119,108312969576589),(121,63477573697288734587071501997991190610),(122,1026904286045216792),(125,2576165636216287407283723330846807),(130,117108659953811),(132,65289410570969868984828037),(139,8117540287063193264261),(142,1026889992393908309),(143,124826276812124330484375583),(145,954848893044170887),(147,103366958029716727928135687),(148,124826276771591933837950998),(149,716156463324733575),(150,8701468188776658409987367395074069),(151,72845750562080486868721817),(161,860287046308298900),(162,62642445476905408269516210730084827194),(163,38388006855147505152737311),(164,38386973837479377283309590),(165,8560194566646207381639),(166,981901280825409620),(167,7969952790685863182469),(169,1013428674085724308),(170,972894630990520453),(172,9445818464107209556049),(183,69219268273659775022284953),(184,87421308928120),(186,38388006967746293205008432),(188,11275272217),(189,76169300279688057769386131),(191,900818889641631796),(192,1026943868463816800),(194,702645112807268373),(195,138550613057660),(196,129660873218382780596396061),(197,4686035992510107738141),(199,815235655193903190),(201,14020097521899197399100),(202,8376949639651961801713997119676489),(206,38388006855147505152417817),(207,1335320),(210,314473041922431035514128957471),(216,557121078272726585324201902213),(218,68010157743385838343037070),(219,1080947481573662744),(221,4685981958111478079561),(223,389300641935232441916208542080267184160785),(225,54504919585414888494128214616442478662),(228,32038674249289998237229062),(238,124826276857168573095288894),(247,85771571437601),(250,8301967182756440096913),(251,13577312605488510992429),(252,8855419053362740609158),(253,6678482549341814923397),(254,959377231817392261),(255,4686022487209253994527),(256,96218610131094),(258,125908377051269),(259,1080962874736451636),(260,314474552489441284032781615133),(262,72543150154257864512987270),(263,1139532216055480440),(268,905307647540011128),(269,99517413433477),(270,959366236432547864),(271,1044961021927006341),(272,1026915284316102788),(273,1026919682631049348),(275,1324083581899038726),(279,1044961021121699973),(280,95668787273862),(282,38388006967746293205286953),(283,105016045478050),(284,815235655193903188),(286,38388006850642804537008153),(287,106390084249006641502658592),(288,115465033918149040544145430),(289,109957136179225),(290,716156463525953656),(291,1022569908321500267456127115302),(292,886468435123296014099766976591),(295,1013427027301343385),(299,8707908163813171175630),(300,138551150108828),(301,12819210398),(302,84122774044758),(303,16913170556),(304,1013429776952729720),(306,102266259734690),(308,37782510954693660795731988),(309,14020088513049668231213),(310,8412724196295184293984),(311,8458079279276121550873565743300653),(312,707149264137011320),(313,12986944728738332016657),(314,131951194325124),(315,448179029088841898906429988956),(316,2576175536411686719970773903777824),(317,37783433390982036238041117),(318,106389051217824415813804064),(319,1135012121605800084),(320,990910679572979859),(321,702645113142616088),(322,972894627769163909),(323,2576175539736011317931827882352669),(324,500914421684384458613345004665379018375214),(326,139100301500468),(327,86441664311034065799340054),(328,1013432525396369528),(329,14093884498192760496175),(333,1085493418573504676),(336,68010194880066162186944540),(338,38387564200851427920756767),(339,1013428677709635732),(342,7852449877),(345,12080021529),(346,119860593524822),(349,16979878009),(352,7261630062528750666899470517198900),(353,1139530566720929996),(360,60755163952632667999076404),(361,126035017979635242799374362),(362,76473118411316922678583449),(364,103367843595034403728408646),(365,13422501913),(366,62870046294216368882516103),(367,761192459464155256),(368,11275534360),(369,1135030266232430748),(375,108203546837467422681391177),(377,9335137992516583030937),(382,12080971928),(384,2576175539736011340464121482543136),(388,4422092718320006588958124689530967),(391,7748194943147316844747545991725117),(392,1080963426908545158),(393,84122371432569),(394,933444573054567718107344601165),(395,1008893187614048289),(397,1139536064278200407),(398,1139531116745236676),(400,8191345273908451557496),(403,65289853261284844677865524),(404,72846082454832482526281868),(407,2576175536713622981926657091674158),(412,8302016732799110881332),(413,851279847053607069),(415,77380144857966262764306577),(418,8302012213254752632884),(419,77380144848956864553672879),(420,860291444757594268),(421,1135028614817218715),(426,1010196854899879905402200621122),(427,815235653582880829),(429,14020088513050675290157),(431,13245334270803194994789),(432,4686035998007800537158),(434,14093884491596093382687),(437,4381446180863350257454351313698844),(438,1008916275814670423),(439,1031445275242733721),(440,125906699329705),(441,15033761888),(442,887298196832829572),(443,896305396087570564),(445,572010482547023901),(446,572025878662783007),(448,38387564200843729929707537),(451,16980279416),(452,108203546882508916916019270),(453,2109610787560398804565860903165960),(454,72846340893926240267346056),(457,103367843513966311968006217),(459,8302030245798761365556),(460,1026932878649892996),(461,3651190293776179066673406109188121),(462,888872384004851677529523822597),(465,527425328294593816307279102004),(467,113647882291644984172675124),(468,1139533859148005463),(473,13826064583),(474,1335417),(475,8117414155484079988869),(477,900803496478711895),(478,20771662175343573903664473109309235260),(479,812125239614567427350892953668),(482,63145550647122476797166260155119796292),(492,38388007003775089955758153),(493,37388858052216028316335347375669043252),(494,15053020595190753755202),(496,923326993851793540),(497,14020097521899533074492),(498,11275280409),(499,932334193106534532),(500,126035128867289459990233148),(501,123709353992393),(502,986377388634980484),(503,106389051190796770332639261),(504,38388007003775639510253599),(505,8301976184455586193460),(509,810714459890458676),(510,15200626083974682845201),(511,5756068777312087449624),(512,1711436585126027349),(515,125359158239381),(516,14020097521899533074524),(518,1031441426146336915),(519,113647144570542055515652200),(520,954847243776589908),(521,1720444885033164879),(523,990909029164687513),(524,64382531833381105919860829),(525,111225344864161882049978405),(526,5645361291824506896504),(528,279807395833728110513388732462),(529,562209947727087625842204203496954823041094),(530,139096341921879),(532,1013431426018943123),(535,138546787311701),(536,69288544868725441439903952752473612308),(539,113647439713902402346877012),(540,1022576859644949537476464681022),(541,67797767473017683897890856354648948765),(542,106389936675052402558369821),(543,12148121748),(544,12544240881519320178708),(545,8302007703607811670161),(547,1013431976647188637),(548,1031448024424554697),(549,72846082625991811911721096),(550,831929559901757939104627621921),(553,7859218291844371890324),(554,16912449561),(557,1013429776953188487),(573,1013430326977274009),(579,2150173130585465956269840052797468),(606,113945944521174806136946767),(609,116561655308377),(618,10201530421),(623,107599010140684363212816420),(630,465523892125557326400555437718122614956036),(631,13208364209366677250121),(633,544758907138869153593524551812),(639,2535563671855448907461402672087084),(640,8560262138234817020038),(643,108203546837467422882717769),(645,51082871952001188873076752),(656,8449568166842304110745),(660,725163659088871452),(663,240188780772721991280060792854),(666,122408425186410819356295234),(683,1376377),(684,48665057206258985411313694),(694,104464947339399),(696,65977744924745),(697,13208413748962578186278),(700,38388006855147505152417814),(751,9298185900392691990595),(758,128108407095337),(760,2576175539736601658792478325252116),(778,13429788193594314162220),(782,9445872508950931939516),(787,13872496542763081990217),(804,103367843446410118131081241),(827,15790962430028167135282),(836,117110606307481),(875,1787965337157812228),(877,32038858743756181790359570),(882,126035128795223068785541180),(893,314474552895283167754157989920),(898,972865490711109768),(900,886453928013460644046087454726),(902,3547421),(904,14093884498193834369086),(905,3547423),(906,3252517),(909,3252519),(911,3350823),(912,46246984079985756242370642),(914,38388006967746293205024816),(915,314470925933311828438882189343),(918,14352044320389790793794),(920,7969952794534355206277),(923,14942340130748496445506),(926,119688268305299409180672066),(928,3252537),(930,15385134060406556999730),(937,3547457),(946,3514697),(949,14610298737421724516418),(951,3318097),(954,1139514621721690274),(956,1026900988382969956),(958,14093884498193632993367),(961,3514709),(969,959366238110498973),(970,900800198816596040),(971,76473007690307987804799135),(973,954843394345042004),(978,3514721),(981,1134987379439861884),(987,3449191),(989,10201530409),(993,80273342496894),(998,80273342496854),(999,1013428674085724296),(1002,77681785940487368946647176),(1007,684627416702812184),(1008,1008886589873487968),(1009,810728206269186100),(1010,657604719426961424),(1013,38388006850629059836379167),(1018,103366958029716727928528918),(1019,36574286151890077655572502),(1021,3481969),(1027,11806488197315359408159),(1028,1026920232118288521),(1037,119860593524856),(1041,972885831676248197),(1059,1139534415078695060),(1060,887298197302730884),(1077,314474552969070144048996196384),(1078,84122774044792),(1095,711649014467035166),(1108,841837009926003066741935742996),(1113,86871083065377),(1114,125906229469332),(1115,54708505568571484302647369),(1117,13245334269153927553118),(1119,761196308224704647),(1127,842260551560233107),(1134,1139534415078301844),(1141,314473645795076575262272897056),(1145,7416248718502241697832),(1148,21104030009139818081447655068085469228),(1167,314474552969101674194794111049),(1168,125358553636981),(1174,900818887359651892),(1177,959366236768223379),(1180,1080962875139153972),(1182,104464746012807),(1183,574469467638996422422275620996),(1185,38388007003775639510253630),(1187,99517144924293),(1223,1135026966690889852),(1255,103366958043227526810714191),(1256,123159530381401),(1257,999895335282401430),(1259,1720444885033271358),(1263,3416421),(1265,3383639),(1267,3416445),(1268,2535603292888472296343975930331168),(1269,2535603292888878138225496202870816),(1271,8412616104406569263134),(1273,8302039248048467902494),(1275,103366958029716727928602697),(1276,3383679),(1277,3137917),(1282,8302007698110253547656),(1283,13208364209916567396422),(1284,977365239832674376),(1285,977347095474798616),(1286,977365239832772680),(1288,8006697660041149349940),(1289,3137913),(1290,990910679572979865),(1294,8412670170691841892436),(1295,2271904730338006202848682145497134),(1297,38388006895683748747452445),(1302,106389936675054051826204704),(1304,977365238222061640),(1306,2941271),(1310,240188780772721991280061104160),(1321,689132662241525788),(1322,8117540287063462060180),(1328,13208440776058035019846),(1329,689132664657707060),(1334,262470492037476332793191841836),(1335,117110606307475),(1336,104464947290247),(1337,7305671843998910709895),(1340,1139529467276009625),(1342,80273342496888),(1346,139102516584605),(1347,104465350074518),(1350,3449209),(1352,3383655),(1354,1139543212245655772),(1356,1819524075560099884),(1366,38388007003775639376035900),(1368,972865490711117959),(1371,1044961021927170212),(1372,3449175),(1373,3137879),(1375,3449161),(1377,2109610787560398836092710112460808),(1378,1139534415280119956),(1379,125906229502109),(1381,76171182140357687318487176),(1383,7969808679346279424133),(1385,63145550647122476797166260155119534116),(1387,255046176716743414041964478484),(1389,12080840825),(1391,3514711),(1392,103366241001619),(1393,1720444885033213983),(1397,314466089824209518745889587232),(1398,14020088513050675388461),(1401,3121493),(1404,114852565098911131373248581),(1408,309521886043754414385807376404),(1410,13208332683068834390054),(1411,8458230324885248585012813404741700),(1412,12617949317),(1416,7674552683927042113669),(1418,62870636653085369849487502),(1422,716158662482231443),(1426,1720444884831887391),(1432,11806425148020893155345),(1433,314474553079800153585719427120),(1437,37783433260371048564957213),(1438,97318054715526),(1439,1139534415280120004),(1440,812122821762932697843678453768),(1442,14093884496544566927454),(1444,2150128559605231334346751075393563),(1446,8892344063958369771673),(1447,314470321470415540720478142508),(1452,314474552157359355011298205716),(1454,98966516506685),(1459,125906229371013),(1461,7969714103204348756103),(1464,3481959),(1465,7969898751339095335045),(1473,810732055700734004),(1474,1724945185521860696),(1477,106389936675054052161806368),(1478,107601666485341776270606372),(1479,103366240837765),(1480,103366240018453),(1481,138552693170293),(1485,314474552489441286234153926688),(1486,972894630655205529),(1489,106390158035981287140098077),(1490,1013420427815624839),(1494,1026918033095172228),(1495,38388006981251043833643039),(1496,114852565098911130903347229),(1499,125906229297285),(1501,65289669037080275546341511),(1502,990910679572979869),(1503,59156568563266547544185103954687098884),(1505,1153060607123431581),(1507,120960776315013),(1508,115758115495227372037423126),(1510,14020097521898996146236),(1516,980486898419931577271290789954),(1519,13208337187768711176199),(1522,107598678076773038438522948),(1526,72846340826363998915141768),(1528,12618036865012607426579),(1529,108312969494662),(1533,13577312605488242302993),(1536,210015244632123),(1538,72845418376549429549342860),(1539,2271899778577775274351287710793772),(1541,981897982155915292),(1543,972864940955279495),(1545,1085487370991116408),(1546,8412688192242478907524),(1557,972894630655205523),(1561,1720444885033402462),(1562,72845455265533977341075596),(1571,1013430876733087897),(1572,299616552193190517850537328672),(1573,255046176938117856474140295190),(1575,139100368904345),(1576,1031441426146336916),(1581,940945655644529074519124279397),(1583,14093884491596093440062),(1584,7969898762884168753285),(1585,117110136406169),(1587,125906229338245),(1590,1031443076219478164),(1592,6235715653377287422097),(1594,1139543212447015076),(1598,959377234703327385),(1599,1324083581899038729),(1600,1044928033289609351),(1602,4320638572782744282642930532679768),(1603,2695489),(1604,117110136447109),(1606,13872496542762947772489),(1610,72846340934460285912645768),(1615,14093884498193834369118),(1616,14020088513050675216429),(1619,2576128491667288936085707345477676),(1621,12986944728738331992096),(1623,107598678058758090038738980),(1630,684627416702812281),(1631,8301940149613401129108),(1634,105014904504479),(1635,9445872497403442348194),(1636,886453928013460645695354896390),(1637,6678405983748827086872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2703291 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c19c839b1089 0xb41ed802f068a 0x242c28d81df0b0a 0x2464484828d1236) (w 0x5141a781dc805f 0x12dc31380390fce 0x78c56d40f18cf2 0x3c448384c9005a)) (q (w 0x242c481802f16ba 0x2464484828d1236 0x1edc160840e805b 0x2d141cb880d151a) (w 0xb4298855113e6 0x1a4c33c890b1222 0x24e410389171236 0x2464484828d0d96))) (q (q (w 0x284c1d3402d8346 0x246433c83fb0efa 0xf6c1d1402f9272 0x279c3fd890718b6) (w 0x202c40784b70aae 0xd942a488451286 0xb4445830706a6 0x81c49c802f121a)) (q (w 0x1a4c4858911122e 0x2464484828d1236 0x32040608222805b 0x2d3429081010fc6) (w 0x155c65f81fd0bce 0x118c04c89091232 0x12dc4228907005f 0x30648c890b0976)))) (q (q (q (w 0x1a440bf802f15b5 0xa3448d86790182 0x2f7c035402f9232 0x1fdc4fb8671004e) (w 0x12dc33c89031226 0x1c463f40279232 0x70c1e1881f160a 0x78c2c0843308d2)) (q (w 0x13941598845068a 0x1cb40c9871d0eae 0x14c42a0832f0e6e 0x24b425b80d3004e) (w 0x240c489890702fe 0x2b8c44586410cf2 0x242c48c828d1236 0x244431a86370132))) (q (q (w 0xdac08482d0804f 0x21a40ed8909099a 0xb64028806a8183 0x1fdc3f389e3048e) (w 0x241c0bf892d0c4e 0x2b8c44581050182 0x240c18388451222 0x14e413d88691226)) (q (w 0xfec34986791216 0x264484828d1236 0x114c0bf40519232 0x246c33c86910aae) (w 0x1ae48c83fb051a 0x1f9c4fc80511865 0x211413d8a5300d6 0x242c1fd83070a72))))) (q (q (q (q (w 0xa3448d86930cf2 0x14648c80991212 0x21a428d82a115b5 0x242448c8051121a) (w 0xfac013406b8132 0x1d9454889e30582 0x2114265848b0fe2 0x242c3f389f90566)) (q (w 0x1ac199819309ca 0xbc3f489e70cf2 0x246c0168051121a 0x2644848919051a) (w 0x241c49683be804f 0x1604219846307e6 0x122c1bc802713e6 0xacc42284cb03c6))) (q (q (w 0x1ac199819309ca 0x27e43b28ae31116 0x1fa43f387f113ce 0xb4028890d005e) (w 0xa3448d86791216 0x9e48c80991212 0xe44487812f01b1 0x2a34483846318da)) (q (w 0x2b8c2a4880d0fee 0x132c5c1888b0222 0x19e44858911026e 0x264484828d1236) (w 0x2b6c01381211232 0x10c487402d9232 0x279c3fd890718b6 0x202c40787f70aae)))) (q (q (q (w 0x222c08883650a92 0xacc42281371706 0xb448b82071272 0x1a4c33c890b1222) (w 0x264484828d1236 0xb601381211232 0x222c08b84e503fd 0x2e0c43489071422)) (q (w 0x211413d87f7026e 0x24341fd83070a72 0x1a4c0138121005a 0x242c146891b0cf2) (w 0x26448489191222 0xfdc34f4027923a 0x128a016c4f90aba 0xfe457c402f824a))) (q (q (w 0x146019831a8087 0x2d12035c4b70d21 0x54414240998712 0x9601289d68183) (w 0x9d206cc07f16d5 0x1202078c0d90262 0x14e4134410989ea 0xa6402980ba825f)) (q (w 0x3e44758335064a 0xc04435852f01d6 0x14e40978aeb0d26 0x14e27a84710d16) (w 0x14e4297866d11d5 0x3ae2a784468177 0x3e6019800712dd 0x133c089851714a9)))))) (q (q (q (q (q (w 0x5fe1d883cc828b 0x25d20e1c0f91385 0x21c20efc987017a 0x532103c873017a) (w 0xbd20a6c2b5017a 0x25a2131c05b00b2 0x217a134c97b017a 0x10944bd4285830e)) (q (w 0xa5e1d48976851b 0x23e214cc05112f1 0x1c4bb42a189f2 0xad623885788567) (w 0xb06438800710e5 0x17c20e8c1d10411 0x279c56942cd8d06 0xb46300868113be))) (q (q (w 0xb66341868112cd 0x1a0c23884a90211 0xf12084c007085e 0x180434089df13ce) (w 0xc9634183bc8637 0xfa2159c2b312c9 0x9a197c60106fe 0x3b458042e985d2)) (q (w 0xccc11e40ed8a06 0x7e600c81f8847b 0xcd628f84290a22 0x11b20fcc01d03f1) (w 0x34106819b0136 0x137c18f8b908337 0x1a1c4ef832f0862 0x2f32106c5d306fe)))) (q (q (q (w 0xce664f832f93f6 0x3ca1a2c2bf100d 0x1402079c9e313f2 0x149408b436b8722) (w 0xe0e3448026822f 0x9a1c4c419004d 0x106c2cb43979612 0x464013439b8c0a)) (q (w 0x9de13b80268233 0x9a1d1c53704f9 0xcc4b5410b8216 0xccc4c743a79372) (w 0xd0401343a99816 0x84610880268683 0x9a173c2e7004d 0x86c01342eb85d6))) (q (q (w 0x44e08980268437 0x9a176c2ed004d 0x40c0134115822a 0x3fe07f80268207) (w 0x9a083c107004d 0x46c013410f821e 0x85610a80268237 0x9a19ec33d004d)) (q (w 0xb5c1114217842e 0xb9617280268447 0x9a1a1c343004d 0xcec01343af942a) (w 0xef65c780268677 0x9a1dfcb9d004d 0x9fc01343c5887e 0xf3e3ba802684ff))))) (q (q (q (q (w 0x9a1edcbb7004d 0x2c1c01343df928e 0xfae45a802687d3 0x9a1f9c809004d) (w 0x1e4c013400f801e 0xfde630802687eb 0x9a1fccac7004d 0x311c01343fb98fa)) (q (w 0x10565b38026881f 0x9a11cc239004d 0x321401344198f2e 0x107e64480268837) (w 0x9a212cc63004d 0x24cc013407580ea 0x10ae56780268853 0xbf2216cbc3004d))) (q (q (w 0x319c01342fd85ae 0x10d645b80268863 0x9a21fcc4f004d 0x50c01344479996) (w 0x113e57080268287 0x9a1b8c371004d 0x37c0134453950a 0x8be117802681bf)) (q (w 0x9a22fc2d715b5 0xb5c1a4446b998e 0x30e061802685af 0x9a0fdc1fb004d) (w 0x87c013434986ae 0x260048026843f 0x9a140c281004d 0xc240134357882e)))) (q (q (q (w 0x105e61580268613 0x9a236ca6f004d 0xc44013421d843a 0x81610280268623) (w 0x9a23ac47b004d 0xa140134187830e 0x63e0c78026850b 0x9a0a2c145004d)) (q (w 0x2ef4013420d841a 0x11e65c28c32804f 0x11ee01980071125 0xce43158495140d) (w 0x29b41c2831a88fb 0x18044f3840109fe 0xa7415180ce8637 0xa9a0f5c33b03d6))) (q (q (w 0x19b413d429d8996 0x90445142a38cd2 0x27e44f1812102e2 0xa9e33d8c8c8483) (w 0xe21c2c007085d 0xcdc5d844018956 0x81c44043378d06 0x179410b85a6840f)) (q (w 0xcbe1978710885f 0x314223fc0ad1305 0x44c0b04481821a 0x116c5dd81f88907) (w 0xdbc1c784490a2e 0x554206827500fe 0x31412941f9899a 0x18c032846f02c6))))))) (q (q (q (q (q (q (w 0x14841e982e30806 0x7e403f85e505aa 0x13340aa840d04ea 0x1961c7848106de) (w 0xe3c26680a5077d 0x1fc1bb406580ca 0x29203fc3d7079a 0x1fc23183bf02de)) (q (w 0x103426681550bc2 0x1960328011071e 0x1fe296861904ad 0xbec052c06509a9) (w 0x64228817e818b 0x31408c8c6c82df 0x122c231807e82ff 0xddc1f083e7079a))) (q (q (w 0x31420b85e10022 0x17203fc17f071e 0xe3c03f816f08ba 0x1fe2f080c5045e) (w 0xffc25986791891 0x213c428885f00be 0x2adc10b809707ca 0x139402e843308ce)) (q (w 0x112418e83ed0916 0x105c0bf822f00fe 0x1941c78011018a 0x19422f405d8bc2) (w 0x1fe016830e80bf 0x85c04bc3e505c1 0xe3c2d2805f00ca 0x85c0bc405f8bc2)))) (q (q (q (w 0x17c505829b018b 0x5be23b83b900ba 0x5fe3558347079d 0x11dc1dc82f91415) (w 0x1760b7805d00be 0x19442e85e502f1 0x217418188f280bf 0xbe420b416f80ca)) (q (w 0x17c55b803502de 0x7e6032885d071e 0x19404582fd043d 0x41c1f58178843f) (w 0xf2c10f816f014a 0x5be032885d03f2 0x122c1e380c50b49 0x316032885d071e))) (q (q (w 0x10bc06184051595 0xf440bc805d071e 0x19442e838f00be 0x1eea02fc0c502de) (w 0x102c56540c580ca 0x23f42f2842f0186 0x1741c7805f018a 0x296052805f82de)) (q (w 0xe2061c44504e5 0x1540e440c58972 0x5be0c5838480ab 0xc6a033c0b500cd) (w 0xac415c80b58646 0x147430e41799016 0x25743fa89828317 0x87e28c86b283f3))))) (q (q (q (q (w 0x2172117c1e305e5 0xee405884b911ba 0xb5c10f4257870e 0x29f40308a7104b6) (w 0x103c12b81110202 0x8bc36482f303d2 0x2c428c84b910ba 0x26b210fc3870772)) (q (w 0x1d244e4822f83ba 0x6f40f688351662 0x29c416f834d02c6 0x29f4436821f1382) (w 0x220419581110202 0x217428c840f021a 0x129c1dc80b10972 0xee40588061070e))) (q (q (w 0x2c2218834843f 0xe1a12bc2bd057e 0xee4058821f158a 0x109c588421f894e) (w 0x5dc0b9855314fa 0x1d20bbc1b30372 0x22ec53040758226 0x113c1cb8a7c8373)) (q (w 0x15b446d82010676 0x5c408a83de8403 0xa442542018402 0x213400085cb01ea) (w 0x2182014c855083e 0x22a43c188030326 0x2f4256885109ea 0xbd2139c67d070a)))) (q (q (q (w 0x874116824d046e 0xc7c0718273109a 0xdc41f582170bc6 0x3322139c2fb1082) (w 0x151454887370e3a 0x250c06987e709e2 0xeec1d28c8d155a 0x8dc12685e71096)) (q (w 0x20ec17a8861069a 0x4641728045045a 0x215c4208005043a 0x214c33d8855060a) (w 0x4426803310be 0xbec04b827301ea 0x9a14dc31f109e 0x2ebc4a184e5094e))) (q (q (w 0x9fc662883d0a92 0xcc42f8841069a 0xbec000884d078a 0x1f7c18c8428804f) (w 0xbd4543822d04ca 0xa6c1e28861004e 0x19ec0148841063e 0x3d4000884d10a6)) (q (w 0xbec427809704e6 0x277c5c6848a804f 0x250c272880b094e 0x20f42a48baf15c6) (w 0xbd4199834d198a 0x464116883b10c2 0xba41018211043a 0xcc42f802705ce)))))) (q (q (q (q (q (w 0x19ec2c58001109a 0x213c139885301ea 0xbec04b884110aa 0x212c1dd8c8c804f) (w 0x20344288a8d0896 0x21841a98ae3050e 0x18c02c883b107a 0x87408c885f027a)) (q (w 0x9c17d80970066 0x3d400040298cf6 0x464141802880c7 0xa6019885f05f6) (w 0x214c031884d05d2 0x2b417d809706e2 0x18e03180ac84e7 0x1a42141c0330159))) (q (q (w 0x123454684a701ea 0x2ebc57184e5101a 0x19ec18f80f590c2 0xa4139828310be) (w 0x4ec41e8853109e 0x18c426841f0fbe 0xa1e013809705f6 0xa1c09e80f51079)) (q (w 0xa0c42f884f0052 0x214c33d8063109a 0xa6139831f004e 0x166116805904a1) (w 0x1643ef803f0b49 0xfac10b85e301ba 0xbec04b80270052 0x213400080ac804f)))) (q (q (q (w 0x1232014c027036e 0xfac429827709ca 0x1fa43488855094e 0x80c33d885f05a2) (w 0xbac429831f0506 0x6dc42d83eb05d2 0x25c17d8029004e 0x2f344fd8ae2807f)) (q (w 0xd7c23e869080b3 0x18e1998679010a 0x1cdc5768a990e21 0x15042a289e713f2) (w 0x3ec3f487e7062a 0x18ac34986790d22 0xeec2f2814a810b 0x18c4298217010a))) (q (q (w 0xcc42f885510c2 0x464116883b109e 0x6dc014803f043a 0x25c17d802710b6) (w 0x329a014c857000a 0x327c18a8c0106a2 0x1f9c4fc862b0e22 0x1a4c3f489e715da)) (q (w 0x18d42a28422807f 0x18e4fc89e30826 0x2a042c4b7054d 0x13945d7409786e2) (w 0x129c01c8a0c81bb 0x40416f806081eb 0x20d20a5c16302be 0x4840a581ed17f6))))) (q (q (q (q (w 0x1fec1778671094a 0x20344078ab90f6e 0x87c4b889c7193e 0xe41d284010b8e) (w 0x26b42ad80f50c56 0xe64c189c910ba 0x132c4c182b512e1 0x2a40d440f5894e)) (q (w 0x2f2436140a98a96 0x6a612a800a8297 0xbaa0dbc2170015 0x10ac41a421781fe) (w 0x29e38980a6843b 0x3c2052c0a51341 0x173400040f187ee 0x1f603e800a84ab))) (q (q (w 0x2a139c10d0539 0x144c00c425184a2 0x17644d642778a46 0x7ec44742878b8e) (w 0x70440c41fb90c6 0x2f4451429b839e 0x29f214ec8951126 0x93c208421d843a)) (q (w 0x4cc09c801f1092 0x1f840e9801e849f 0x74c0e58862856b 0x7c0e0888e8573) (w 0x225215ec10f01fe 0xa72168c893017a 0xa7626582070382 0x223c0e780831031)))) (q (q (q (w 0x20c40b42d590c6 0xb540e081c7003e 0x57c55881650266 0xa6c103401f837a) (w 0xaf4091816300ee 0x6f414e801f0226 0x20d405e8826803f 0x81c0e781239052)) (q (w 0x98c1ac81430226 0x2d6203bc01f00ee 0xa76238829b8666 0x48c0558a7300c1) (w 0x56c0898207039e 0x545d283b300ee 0x5600f8137037a 0x63c03bc0bd1035))) (q (q (w 0x8e41f083e707da 0x5040cf810f01fe 0x48c6388060831f 0x54c2658207039e) (w 0x7c09b8015031e 0x2f445f879a802b 0x6f403080b9016e 0x2c740a984cb0012)) (q (w 0x7e00a81370216 0x2de13183c51989 0x29f405cc03505d5 0x2458e801f016e) (w 0x42c0a0819f026e 0x27bc0234009802a 0x22744518893112a 0xfac0468123038e)))))))) (q (q (q (q (q (q (q (w 0x57c26784cb0012 0x1840de80150216 0xf9c1f68076803f 0x10c423f824f07c2) (w 0x4cc09c8141033e 0x228c0e3821c808f 0x2f41274077837a 0x71c168418f84ba)) (q (w 0x63c04180c10246 0x4e4099815100ee 0x60c0a0819f003e 0xfc200fc009002a) (w 0x2f44498a1d0a92 0x10fc0c381df015a 0x60c0ad80470012 0x59426784cb094e))) (q (q (w 0x5408581bd003e 0x228c07a89c8808f 0x56c0b28121008e 0x42c0c38009003e) (w 0x260de8015087e 0x228c00481cb1325 0x72c4474015826e 0x22cc18b401f8fc2)) (q (w 0x9b44a18186808f 0xf7c14b854906a6 0x43c0e5899712ee 0x10ac00a84a70862) (w 0x4e4099801f008e 0x1de0de8009026e 0x224c2128bf30835 0x7ec0c3803d0002)))) (q (q (q (w 0x225c44a81d308f6 0x129c00a8077114e 0x7c21880470856 0x6f409b81390266) (w 0x2e40ad40158012 0x7e00a81bd021e 0x56c05b8b1d0fc1 0xf60a0819f0216)) (q (w 0x73c4158c7106e5 0x5400f803d10ea 0x61a03bc009037a 0x25941598977053a) (w 0x3fc15a8c0f094e 0x20ac03b80e30226 0x265c01e8875039e 0x5400481bd112e))) (q (q (w 0x3cc3bd403d803e 0x423885390212 0x21e452980e310e6 0xb040c388810216) (w 0x221415a8c0f094e 0x44c07f82b903de 0x74c00f80090216 0x142c2ab888080ef)) (q (w 0xf403b81d903a6 0x20941ec88288173 0x56c0ec8313105e 0x57c266843f030e) (w 0x109423b80db037a 0xf403b80150172 0xd64057817681e7 0x3cc4518835016e))))) (q (q (q (q (w 0x240a0819f07ea 0x1dc0de815b03b2 0x3ce05c8015007a 0x11c05b8b1d0fc9) (w 0x56c05c80f3011e 0x6f401e81d900ee 0x540048141033e 0x2341b9401f803e)) (q (w 0x11c43a810b02b6 0x7c0d181c10396 0x260de8009002a 0x640c8846105b9) (w 0xbc402d81f50366 0x66200ac0ab01d6 0x7e04d83bd0362 0x2401ec3070051))) (q (q (w 0x264c0eb885c808f 0x66a03bc009008e 0x115c2308465066a 0x45404d80310652) (w 0xfcc0644031815e 0x80408a83db0136 0x2bc075817104c2 0x45400f408f86b2)) (q (w 0x23c46d833b02e2 0x228c0e2885c803f 0x11c0de8077003e 0xf7c030401f8012) (w 0x4f409d84470fbe 0x2440a81c7107a 0x18600f80770306 0x184047c1d51069)))) (q (q (q (w 0x23a00fc047003e 0x11c004885d008e 0x11c004885c80c3 0xa4404f82dc811f) (w 0x274662802304c6 0x8e23488db0156 0x3ac61a809f1035 0xbd40fa82010462)) (q (w 0x29f204dc02308d2 0x331419d821b089e 0x8c04d809d86b2 0x236c04e402391b6) (w 0x2c740188a7c8137 0xbd41008231167a 0x8e01183110136 0x98c00a81eb05d1))) (q (q (w 0x2eb4173401585ea 0xcec1fc80c7162a 0x98400a8359198a 0x8c00680ab036a) (w 0x23c0e288a311b6 0x11c03b801f00c2 0x73442e4015837a 0x2400a80471102)) (q (w 0x56364818a8013 0xdd446d83b506e9 0x1eac15d88da803f 0xfb4019881a8047) (w 0x1eac01183e107ce 0x179c00540318f9a 0x1861c283a6808f 0x87a00dc01b0045)))))) (q (q (q (q (q (w 0xd841c24023896e 0x23e1c280a280ef 0xe1204dc13b1639 0x13340aa409d825e) (w 0x28e59d8384813f 0xd6a05bc23f0709 0x12c41d140b98d02 0x32611e8384818f)) (q (w 0xd22075c67908f1 0x19ec13740f3865a 0x4262fa8a1e81eb 0xd12087c5f3180d) (w 0x19403a4123838e 0x4b629c812c80eb 0xe12097c4a904f1 0x1ab40bf405380a6))) (q (q (w 0x18e1d580628277 0x62207dc5c501f5 0xcdc40184710952 0x2a0a8c3850d26) (w 0xb2c00541558592 0x5fe108800a82ef 0x2a0c1c5e30015 0xb3c00541898bca)) (q (w 0x63e162800a8317 0x2a046c08d0015 0x24c00540918122 0x21e043800a8127) (w 0x2a03cc0790015 0x85400540818102 0x666114800a8323 0x2a0cdc22b0015)))) (q (q (q (w 0x22c00541b18426 0x6d6116800a8117 0x2a0e2c24d0015 0x94c00541cd8496) (w 0x73e11982308017 0x17aa0eac2330441 0xfb416141df8466 0xc400d83e107ce)) (q (w 0x6dc2d2401b8f56 0x11c0488bec8063 0x16ec01887788123 0x19e400f8691010a) (w 0x64c3e141eb8036 0x279c1ab84e50cf2 0x1e5418281eb0fd2 0xc24089848f099a))) (q (q (w 0x67c1f683e707c2 0x7c3e6801b0282 0x6c23b80f305f6 0x1a4c0ff85588327) (w 0x24405087c30342 0x6dc3bc84350f2a 0xea408582ed02fe 0xddc00f8275063e)) (q (w 0xfb41f0852707ce 0x6c34e8141033e 0x64c3cd87e1097e 0x1f340ec83008143) (w 0x9d404887e50f86 0xddc00d8679003e 0x1e6c25f8141033e 0x60c01840918326))))) (q (q (q (q (w 0x24421a87948063 0x64c3cd87e10142 0x7c01887790036 0xf840c9814d04ea) (w 0x5040cf83e707da 0x13d40a687e0803f 0x6c0c9879b003e 0x67c1f383ed07c2)) (q (w 0x29f417d83050282 0x7e53e8cbd0037 0x39a018c3c503a9 0x24c0054091874a) (w 0x53604982508143 0x281a0c9c1b5003d 0x63c132419f8c6a 0xa7c17a41a182ee))) (q (q (w 0x1efc04c41eb8332 0x13341b540999022 0x11c1ea41ef801a 0xe9401741f58126) (w 0x7ee4ae898305b6 0x257441a806f1681 0x272439388a28403 0xbd40e681710556)) (q (w 0x332108c1b504c6 0x7a02bc0d100ae 0x33638281630272 0x34642f80331099) (w 0x7a109c0331299 0x264a098c1350262 0xbec2414135860a 0x86e0da800a842b)))) (q (q (q (w 0x23140f7893f0429 0x64421242158126 0x57c04681f2843b 0x21c0a741f382c2) (w 0x87e08989d0829f 0x4e44e8821d003d 0x129c10f81610266 0xdb209cc2fb060a)) (q (w 0x87e4bb89d100ca 0x1092110c7310199 0x4e44c94229836e 0x214418389928273) (w 0xbaa09cc1390457 0x87c4c9422d836e 0x87e18188511312 0x22408980310849))) (q (q (w 0x264c05889d105fe 0xc0c42889770272 0x264a018c21f0b1e 0x2264bb88510976) (w 0xc404480930161 0x852018c13912ee 0x25944a88a31008e 0x262417d82288113)) (q (w 0xf0c0d081588273 0x18a45a7804b061a 0x2c1427780b91992 0x4e4025c3a50d26) (w 0x231419983e30bfe 0x2a443f489e712ca 0x1c7c36687f10eca 0x18c4f1839307ba))))))) (q (q (q (q (q (q (w 0x4d404483a501a6 0x2634495803f1322 0xc433c86910fce 0x264c14b89950002) (w 0x17fc025810e8173 0x2e424384091942 0xe4c06983dd0e3e 0x1a4c4628089074a)) (q (w 0x278c3f489e70002 0x1fc43b280631522 0xfc4c886cd0fce 0x263401886911256) (w 0x264c14b89950cf2 0xc414d404b826a 0x11c44c98297132a 0x38c07b822c8113))) (q (q (w 0x254403289650112 0x12c2e681810b96 0xbec08540899326 0x2e417d822c8173) (w 0x6042e6808910ea 0x265c4c589930096 0x6a2044c22b0097 0x66c02d826502fe)) (q (w 0x6400e801e80b7 0x16c0e240138026 0x18840d885a28033 0x1f40438016803b) (w 0x16e0bf82e6802f 0x1e60da80790399 0x25da02dc34300b5 0x2dcc066404b8096)))) (q (q (q (w 0x2e626781e90126 0x2812066c1d30879 0x34e26781e301e2 0x4a078c04b10a1) (w 0x44400d410f8a26 0x11c049838c8037 0x4d60c182228223 0xa1c2de80a512b9)) (q (w 0x96c16b40a5935a 0x26bc27a89688273 0x20d4037838a82b3 0x44132406f92ba) (w 0x686008833a8303 0xfd210ac011079d 0x4420c421f8022 0x8c60088cc48457))) (q (q (w 0x13ca119c01108d5 0x4411b423d8022 0x1b6008806c846f 0x6209dc0110275) (w 0x2fcc64a40118022 0x11c00f808b0352 0x6a608080168033 0x58c0af80fd002d)) (q (w 0x19b456f89ce847f 0x14e41d581b90132 0xeac2a281b88133 0x2aec64f41b98d26) (w 0x12bc23885490c92 0x119c0c5807a8497 0x19e1d8806680f7 0x2341db886d02b5))))) (q (q (q (q (w 0x93e00b815a849b 0x94e1d285cf1585 0x260c12ec1bb1359 0x27244e0826192ba) (w 0x6e080801a84cb 0x234067815b0156 0xaac41a843303c2 0x1e741b480c30ac6)) (q (w 0x272429c84390e92 0x2ae2ad80b112ba 0x6045f98101119d 0x186400e8c750b42) (w 0x91c58285bb1342 0x6640da82251522 0x56a00ec13705ea 0x20d40f0808d0036))) (q (q (w 0x6d400e879d0186 0x26b4055834d05ea 0x228c4b889c7026e 0xcac1bd81510412) (w 0x25744e4853903a6 0x9942ad89830162 0x414127401d89aa 0x2ae086813703b6)) (q (w 0x30c41a81e70499 0x271c18f879d0a4a 0x228c1be804d023e 0x1dc4b8810d0156) (w 0x25744e48539074a 0x13542ad89830162 0x764d6801d1102 0x136038844504a5)))) (q (q (q (w 0x107200ec2f70039 0x76402640718106 0x2ce05983208107 0x83c17a81af035a) (w 0x29f44e381b500ce 0x584440810103a2 0x282405581fd0442 0x25040ec805312e2)) (q (w 0x260c4e48539136a 0x4dc00e80930772 0x3f403d40ab89aa 0xb340a889c11102) (w 0x58c0718a09070a 0x2ac41a81e102b6 0xee44e48983026e 0x1ee26a801d0126))) (q (q (w 0x149408681170479 0x271c44089711412 0x72c1be837b00a6 0x2504049807b1146) (w 0x272426a8983136a 0x572029c01d0772 0x2824082810d0432 0x76c09b83b912e2)) (q (w 0x14e17b805280f7 0x288c4e382770165 0xbd41a681af035a 0x40453e81b500ce) (w 0x24c0a7816102c6 0x25c4253801d0a72 0x4dc4c180530952 0x13544e4837b1146)))))) (q (q (q (q (q (w 0x29e44e3406785ee 0x220403d88a306fa 0x129c254897100ce 0x260c4e4801d00a6) (w 0xa8c51e401d89aa 0x882029c1d309fa 0x132c0f181530352 0x27241a9822e80cf)) (q (w 0x25744e087491306 0x744c980671146 0x48c4e4407b89aa 0x220419589c100f6) (w 0x13544b880671146 0x272203dc01d1326 0x20d2055c9c70fd6 0x132c11081ed00f6))) (q (q (w 0x744c984d512e2 0x95c56280aa80f7 0x70403d80170202 0x27044c188810656) (w 0x25c403388a30996 0x1ee26a801d1326 0x8fc1108133002d 0x25c4265807b03d2)) (q (w 0x1ee26a801d1326 0x11c407b8b591391 0xe14196895d0956 0xff2055c98300f6) (w 0x26b441a862b03ba 0x9440e685bb02aa 0x2bcc22040b38362 0x8c405989a1179a)))) (q (q (q (w 0x9c40da82f5069a 0xe14196815b0006 0x744c981e91306 0x2ce26a81370346) (w 0x2cc00b81570135 0x264c0f48137047e 0xe2059c4d5003a 0x272405988a30a92)) (q (w 0x744c984d50282 0x2ac440895d1306 0x228a01cc9c100f6 0x20d415f81bd034a) (w 0x2724267822103da 0x27044c180670656 0xe405c88810126 0x1ee26a801d1326))) (q (q (w 0x228c055c16f1391 0x220426780930f9e 0x744c980390172 0x1ec4b8898309aa) (w 0x60c00a83988073 0xbd40058b3f0272 0x53c0b0801b036a 0x132c11081e900ce)) (q (w 0x840538790802b 0x54090886d03f2 0x1d241b482ab056e 0xd4c2a489ad0872) (w 0x26d44a080231392 0x19c45180391306 0xcac0f68835037a 0x132c11081e91102))))) (q (q (q (q (w 0x257426a801d1326 0x73409a800a802b 0x272412d87eb0556 0xbd445180391306) (w 0x53c0b0801b036a 0x220419581bd00ce 0x264c265822103d2 0x6fa010c4d5003a)) (q (w 0x204c28282b70e26 0x2b8c2a48baf0fd6 0x8409089c906a6 0xcac00a89c70d0a) (w 0x7b40f488351102 0x26d44a08221037a 0x19c45184cb1306 0x5626a801d1326))) (q (q (w 0x1c4c05482d314d9 0x13c428282af056e 0x1a4c3f588131016 0x71c1a98ae3175e) (w 0x22044e4832d0d0a 0x57c4e3816703d2 0x4cc41a8ac501c2 0x5400b808d0202)) (q (w 0x250426580671146 0x744c98983136a 0x2b5c4d0401589aa 0x5dc0e682030362) (w 0x9c40da82f50462 0x14a4001888102b6 0x1a4c0a380a31146 0x12ac1c28471003a)))) (q (q (q (w 0x26b41d2801512e2 0x25744c184d50072 0x11c426a87211392 0x544b884ab070a) (w 0x382001c98312ba 0x228c440817304e2 0x11c434981470146 0x544b884ab070a)) (q (w 0x4cc4d683a500fa 0x260c26a8003002e 0x88a001c9c912ba 0x6d40a682f504b6) (w 0x5bc4b8805d0036 0x2e444089831392 0x208c0b087cf1146 0x135404984cf192a))) (q (q (w 0xc023801d1326 0x2ac4b840158072 0x228c00a886d0722 0x2e43e78c951102) (w 0xc2678093008e 0x264c26a89830072 0x744c98095003a 0x5628c83868007)) (q (w 0x5e0458081003d 0xc200dc13d003d 0x11342ae401d896a 0xe17d80028043) (w 0x263201cc28d135d 0x1cda02ec5f50efa 0xfbc5d1853504fa 0x148c087406783a6))))))))) (q (q (q (q (q (q (q (q (w 0x22e030897c80f7 0x2364a783851299 0xd52051c213129d 0x9242b140a789f2) (w 0x18345f240a98a6e 0xe1406840438086 0x12cc2e581948157 0x944024800a8167)) (q (w 0xe4c5a7404985ea 0xc11440c389de 0xc1418186819f 0xda411d83c081a3) (w 0xd4c08f87490ebe 0x206a07bc5cf074a 0x301453e81b302fa 0x8ac09580af03c2))) (q (q (w 0xe5407780f71146 0x2574067849106f2 0xc7c4d68009087e 0x10c44368425042a) (w 0xcf4036811300ca 0xcfa057c0030706 0x2bc03d86ab0c7a 0xcf4041883500da)) (q (w 0x12c41c189ad042a 0x33c032861912ba 0x2702036c0030a72 0x1b4032895d04ba) (w 0x12a032c9831392 0x3440678065012a 0xa4032c003030e 0x4453e406d860e)))) (q (q (q (w 0x85419e8107031e 0x25c1168183040a 0x17c4ae81bb1382 0x274a008c003036e) (w 0x794102821502e2 0x14c42a488a3012e 0x26b41c080c5106a 0x2a544e0805f12ba)) (q (w 0x42057c0030a32 0x271c032885d0606 0x2ba008c06d1306 0x260c0088993012a) (w 0x1b44e3806510ba 0x4603689ad1392 0x196001810705d5 0x1c7c08485cb0121))) (q (q (w 0xa4c02e80a709d2 0x1df4016855f018e 0x12dc33c855b0a72 0x1f9c4fc87e913ce) (w 0x17634987f10f4a 0x1b618280cf0051 0x714128823704c5 0xc1c0364091836a)) (q (w 0x19842ce835680db 0x94c07084330696 0x56c163806900e2 0x20d444081e7043e) (w 0x20c02989c10c52 0x1b3429c81bb123e 0xe9404a80890162 0x173c4e480091306))))) (q (q (q (q (w 0xe0c436822d078a 0x217408984250862 0x17c4ae80110d3a 0x46001806d135a) (w 0x20d41008c871661 0x8441a6823700f2 0x2442dd81831382 0x25c032831f14fa)) (q (w 0x8141818009036e 0x260c1d2801105b6 0x1b44d6805f12ba 0x1b6c33b40118006) (w 0x4b419885af06a2 0x1dc5cd886b01ca 0x1a4c29c809d0602 0x11c40eb86830982))) (q (q (w 0xc1a040538006 0x19600182e680bf 0xba2036c00305d5 0xc17640718006) (w 0x20e001811880ef 0x41a053c00301fd 0xc08d40af8006 0x31e001830a818b)) (q (w 0x298a067c003075d 0xc0d040d18006 0x39600183c481c3 0x852077c00304fd) (w 0xc1f440f78006 0x3e001800e81fb 0x87a07fc0030db5 0xc1fb41018006)))) (q (q (q (w 0x4260018396820f 0x1052086c00307f5 0xc212410f8006 0x4660018428822f) (w 0x10c208dc0030859 0xc21f41238006 0x4b600181428257 0x8ca06fc00301bd)) (q (w 0xc22941338006 0x4e60018382826b 0xd5a09ec0030501 0xc19341438006) (w 0x53e0018388829b 0x2efa0a8c00308d9 0xc14241558006 0x516001814482af))) (q (q (w 0x40a0aec00308e9 0xc11c41038006 0x58e001840e82c3 0x44a085c0030215) (w 0xc18841138006 0x5ce001820c82cf 0x4ea08ac0030229 0xc0db413b8006)) (q (w 0x61e001819082fb 0x1d2004c0030011 0xc0bf40758006 0x646001821682ff) (w 0x8b204bc003012d 0xc02d41958006 0x34e00180d280b7 0x57a001c0030439)))))) (q (q (q (q (q (w 0x41c098801f014e 0x2c7400f40a781b2 0x7a06cc10b048a 0x24c0694107822a) (w 0x97a069c85d1146 0x60c0484115870e 0x25bc42681610343 0x65404b817d0022)) (q (w 0x68c1c2847e8347 0x6941838114834b 0x64400f41a58022 0x21840c8c17d0246) (w 0x3c42dd809d0122 0x25c0be80bd0002 0x6a623f819501c6 0x21744e081a10321))) (q (q (w 0x68c0d4809702fa 0xc1c4b841a18012 0x6820d1c1a10022 0x2744e441ad860e) (w 0x38c0d7c9831326 0x68c0d68009032a 0x6ce25789828363 0x6540878103003d)) (q (w 0x81c14d89c8836f 0x11c40c18091036e 0x5f400889831382 0x6940ca80e3012e) (w 0x68c0d681b30362 0x7ac0e641838342 0x48c0c8841100fa 0xf40cc817d0022)))) (q (q (q (w 0x4404b80f712e2 0x6440c480908343 0xfc035803d129a 0x25c44ba85c51726) (w 0x248c4b5809702fa 0x6844b9896912c6 0x45201fc0110306 0xfc0088385015a)) (q (w 0x2418381a880d7 0x38c0d78091807e 0x2b601f8009032a 0x6d410882370399) (w 0x5f4091819100fa 0x240c18097063e 0x4560488983135a 0x3840b383590421))) (q (q (w 0x92c10388a3021e 0x6540be80110192 0x60c3208097063e 0x2b4035803f0012) (w 0x45442e8983135a 0xfe04889c90122 0x44035c30512e1 0xc141c34091807e)) (q (w 0x25e01f801104be 0x25c42e689d11285 0x20443d280b712d2 0xfc008835315c6) (w 0x3c423f853b0012 0x26c412a89c8815b 0x460088975007e 0x25423f8097015a))))) (q (q (q (q (w 0xc7c0384097807e 0xc0c04b40ad81c6 0x95442e4097807e 0x2572064c03f10aa) (w 0x12a401888a301be 0x27a2018c4ad0956 0x14e404e84f5015a 0x2202056c3850d26)) (q (w 0x38c08580df8536 0x73c06c825881e3 0x56c118826305ea 0x78c078807101ca) (w 0x12c05e88a310da 0x25c004803f015a 0xab42388007070a 0x32401880110246))) (q (q (w 0x1e23f80970122 0x1a008c18501bd 0x4ea003c03f0606 0x42400f403188b2) (w 0x31400f403f82a2 0x61c036404b815e 0xfa048c0c500db 0xfe0cc81b501ee)) (q (w 0x25e02d823105ea 0x1da056c31f01f9 0x54400f80c5030e 0x2be081810680ef) (w 0xccc19240c580e2 0x2b605686e48193 0x4a067c4cd019d 0x304c1ea801380e6)))) (q (q (q (w 0x1c02380930222 0x2f94105861480e7 0xf441bc8155195e 0x1c6c3e080e7073e) (w 0x1dac39684330e2a 0x32ac51680470126 0x1e9405480a3019a 0x277c4f18a910166)) (q (w 0x162c3f487e70fe2 0xe1429c85bf086e 0x2407c808b0966 0x4ac16080510cf6) (w 0x2ac01c80070066 0x1d0a028c157000a 0x10e4063879d00ce 0x26b41a984a71412))) (q (q (w 0x21b404b88a303e6 0x34409580031102 0x1444da885d12e2 0x11fc29c8157070a) (w 0x11c0504051800a 0x2860cc818f0117 0x1c1ec810112a6 0x1dbc0108b8a8147)) (q (w 0xb454c82a10186 0x3d44f18a910f4a 0xd3c2fa863513ce 0x3ac3f487e70fe2) (w 0x16fc2c586911286 0x19e425986930a72 0xb609780008043 0xb442980a312cd))))))) (q (q (q (q (q (q (w 0x844cf88770012 0x19e429c827b000a 0x8600386930966 0xa9a016c0071331) (w 0x22c4aa84b300ba 0x240808199031e 0x9ec01688791356 0x1a4c25986790a72)) (q (w 0x2e6c1ae830080bb 0x12cc34e853902b2 0xa402e80090cf2 0x3052010c0050042) (w 0xbd4045834d004a 0xc29c8199031e 0x64a012c0070226 0x4b418c82f50232))) (q (q (w 0x21b401281810202 0x44c001813901ca 0x183c07f8744804b 0x14bc06a879f0c6e) (w 0x2dc43586fb1736 0x11c427a84a9013a 0x14e42c5802512e2 0x1a0442e89b50d26)) (q (w 0x26b400380091342 0x11fc02880211382 0x6641ac82f48043 0x1460da893c804b) (w 0x1ad404086570015 0x11c07b813300ee 0x204354807680bb 0xaa4005865d0cc2)))) (q (q (q (w 0x276023805d031e 0xec037818b00ad 0x122c1d285c1003e 0x27426b895d001e) (w 0x268400e814105ea 0x16c1c38091026a 0x2ec21984e5000e 0x7c41a681250292)) (q (w 0x14e404b82f51146 0x4d40eb801d0282 0xee23f8387007e 0x12c09e83c90921) (w 0x63c0058081002e 0x1c2202bc04700ba 0x4fc38e8b71008a 0xe942e080670f1a))) (q (q (w 0x135c4ae81f9001e 0x1e742af84e500ae 0xec090824102e2 0x740a085390b16) (w 0x75c4d089b51282 0xfc09a88810122 0x26b4003847f070e 0x8418389c1138e)) (q (w 0xee1838020801f 0x20424683c9029d 0x63c0cc80470016 0x135c246400b89ca) (w 0xc7c18084e50016 0x11fc041810100e2 0x13d402989ac8017 0x9ec440800b12e2))))) (q (q (q (q (w 0x26844e0868103ae 0x3c349803b136a 0x14e40108141003a 0x2c2005c00708fe) (w 0x3e08b8041021a 0x20d40a1803100f5 0x257409c804d0bda 0x27c4d680070066)) (q (w 0x3940ea8041001e 0x21740688009022e 0x14e40ab80331382 0x1c23f83850016) (w 0xe14035800b0606 0x2f1a007c47f0016 0x3940ea8b73032e 0x11dc0688139022e))) (q (q (w 0x4dc03a4021800e 0x13f41998baf1146 0x217434080211102 0x129c05884b31342) (w 0x53a010c00708fe 0x754180800d0082 0x2408b80e501e6 0x268442e868101a2)) (q (w 0x11dc23f8021060a 0xc0c007800b000e 0x864268400d8016 0x4dc0af815b0136) (w 0x9ec451888103b6 0x13d425480f103fe 0xc144b8885d08e2 0xb64349847f0a72)))) (q (q (q (w 0x3c0068303000e 0x2ac42e400b8016 0x3e0e189c0801b 0x7cc4d681bb1415) (w 0x4ac019886d012e 0x2c00681570226 0x8623f8091070a 0x1c4d082991345)) (q (w 0x203455c81268063 0xee0658c5f044e 0xec1a783630511 0x1c7c27281330516) (w 0x1f4421d8ba30abe 0x18ac01b80990f3a 0x26b400485390b7a 0x46c4a089b51102))) (q (q (w 0x8400e84550066 0xc400586410d9e 0x7bc4ae402188fe 0x1c32081bb03be) (w 0x3940ea8035135a 0x55c08981170066 0x841818007001a 0xe2010c47f0016)) (q (w 0x25c4259892101f6 0x11fc29c83850042 0x3ea010c0070016 0x268401684b30cf2) (w 0x1d2016c0070a72 0x12cc42e800310da 0x1fa001c4a70162 0x27e43d28bcd0056)))))) (q (q (q (q (q (w 0x1f9c3f884bd13ce 0xae06b85d10fd2 0x1a0400286930a72 0x13340a640358c02) (w 0x2174004826113d6 0x1a043008003006a 0x2c23f8539005a 0x2682001c0210d26)) (q (w 0xaa016c007060e 0x1a4c34e85390bbe 0xae00386010d02 0x1c418f83391359) (w 0xac13d88810106 0xc00e802d0d02 0x1a4c005847f0a72 0xc144d040038042))) (q (q (w 0x12cc01a401d800e 0x14e400e8235135a 0x2c23f80030606 0x27444b840038042) (w 0x2437d401d8952 0x190c37d402d92e2 0x259c004800110d6 0x600385391342)) (q (w 0x4300802b0059 0x14e40108003003a 0x11fa000c00b08fe 0x25e2000c0010112) (w 0x21c0984003800e 0x2262005c15f02ca 0x54c19984e5175e 0x44c139887702c6)))) (q (q (q (w 0xc433c88530996 0xc00080bd12ce 0x6c0124003800e 0x6e0488101020a) (w 0x2684001c3070005 0x19ec021401d800e 0x12c42340218b7e 0x9e013885c8057)) (q (w 0x78c26581130015 0x1c402881608017 0x97c02d80f70462 0x2572016c137004a) (w 0x5bc44080b90ae2 0x217400e80011146 0x140c064403588fe 0xac0cd8056806f))) (q (q (w 0x25a015c6c90266 0x20c440403b82e2 0xfe18f833300e2 0x1060da80810091) (w 0x7c072817b0231 0x10e04880770096 0x5c2024c0510189 0x2bc070802500da)) (q (w 0x192012c0510092 0x94118817f00be 0x57c0608c148093 0x44c0f18165014e) (w 0x4a2025c0070996 0x3322026c3530a92 0xcc00a4053873a 0x15e0068157019e))))) (q (q (q (q (w 0x132442e815d00e5 0x51400981f480b7 0x118c02d803d02ba 0x1c2648095008e) (w 0x24c3ea80ce8027 0x4c01384c90226 0x4e04a80570d3a 0x305201bc037040d)) (q (w 0x4c01381130996 0x4e00380950122 0x10a015c0150055 0x24400d81710082) (w 0x6400b821a8083 0x1fac27282ab027a 0xfc02088a3175e 0x132401589c70d02))) (q (q (w 0x2404a801d008e 0x423f8013060e 0x6ac0b4804e802f 0x3a43c88713034e) (w 0x17041d281fb1896 0x4944ae82431282 0xd4c026875f135a 0x228c1458549024a)) (q (w 0x46c01d81331102 0x2400e86c9002a 0x90c18380950122 0x11fc0008013002e) (w 0xe845a48486802b 0x1a84147802f0c1a 0x1fe413587131572 0x52c409880d08e6)))) (q (q (q (w 0x6740268baf0fd6 0x1524092835315c6 0x1a4c23f80010ab6 0x13b200cc01d0d02) (w 0x2ae43db80e9033e 0x275c21c880d0ebe 0x11fc1d2801d0b82 0x1c6c02986d68057)) (q (w 0x2f64015402f8b82 0xae23f84f10a0a 0xda40c680bf0785 0x1ffc3a9870d157e) (w 0x2fc2020c6a3100a 0x1c6c0178cc9146a 0x1a441a80410056 0x5dc07181cd00f2))) (q (q (w 0x3bc2e083a502fe 0x1444d6834d0462 0x22040218045036a 0x64451801b02e2) (w 0x271c3498681007e 0x5c121895d002a 0x4c18389b51282 0x11fc00e84770122)) (q (w 0x4e0048001012a 0x4cc07b840700e1 0x5600381570d92 0x22c112857312d1) (w 0x1fac40682ab0f6e 0x7405e889315c6 0x7d41cf800908fe 0x25404987cf08c6)))))))) (q (q (q (q (q (w 0x228a00bc001099e 0xccc00b897102de 0x1f3c64a80a1002a 0x2e42678093040e) (w 0x404a847f008e 0xe200ac0270026 0x8c04287e7023e 0x23401689711126)) (q (w 0x11fc00e838502ae 0x58200bc001012a 0x8c466480e5008a 0x8943b582f50e36) (w 0x15cc03180210726 0x2f43498095074a 0x1fa44f389df0002 0x1a443f38a9113c6))) (q (q (w 0x4dc23f801d0d02 0x27e4592889304d2 0x25ac4a686910fce 0x11fc05e8a1d0986) (w 0x7434086930002 0x1cf40564019800e 0x2b8c0a3880b0742 0x404a88a3006a)) (q (w 0xdfc25589b5000a 0x8623f8471003a 0x1f400f809b006d 0x4dc0f1815b010e) (w 0x1d0423880f10042 0x257406389710956 0x5400b86930032 0x11fc00e8005004e)))) (q (q (q (w 0x160098001012a 0x440ce80491145 0x25c41c28471095e 0x4c0028141060e) (w 0x16000809508fe 0x58c07980dd1141 0x7433d800f0096 0x44e080bd12de)) (q (w 0x270401e800508fe 0xd9c1974005800a 0x5d2007c0050e4a 0xd74002800f06c6) (w 0x5ac0e4400f801e 0x6ac0d3839b052a 0x125c38989df0ff6 0x202c40780cb075a))) (q (q (w 0xd4c07d82a51026 0xb423d854906ca 0xcc095808f012a 0x405e8157001a) (w 0x18ac2e8867b00c2 0x24018858b000a 0x4601c830708fe 0x2c07980591135)) (q (w 0x25423f80bd000a 0xc007803d0002 0xc00782690022 0x2001c0010022) (w 0x7dc02a400b82c6 0x5b40b582950842 0x1c4c3fd81a70356 0x32c409880f0756))))) (q (q (q (q (w 0x2943158365054a 0x25044da8005135a 0x4d444080091342 0x3409283530a92) (w 0xec45185190016 0x271c1c289710122 0x1c23f80030002 0xcba004c001012a)) (q (w 0x10c4d68051069a 0x164451801b02e2 0x268423f8005007e 0x244004869d0006) (w 0x5e4599400b800e 0x26d42a48339168a 0x6e430086931282 0x26842de800908fe))) (q (q (w 0x3600380050006 0x99c40582b10169 0x8c4388832f0e4a 0x3b41038025069a) (w 0x3445180d3095e 0x190400081b90b7a 0x18043498941136a 0x11c44d080050012)) (q (w 0x11fc001800b12e2 0x3600189ad000e 0x5cc3dc85071359 0x25c4006895d0956) (w 0xc4d0847f0016 0x25400380050012 0x36c08b40018002 0xe00084770052)))) (q (w 0x11fc001811d12e9 0x27241838001000e 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  intro h28 h32 h64 h91 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2703291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z2764⟩,⟨⟨Z177,(R Z3958 u124 124),Z177,Z177⟩,(R u85 Z1108 85),Z2140,(R u57 Z2951 57)⟩,⟨⟨Z489,(R Z4033 u127 127),Z489,Z489⟩,(R u28 Z1410 28),Z2347,Z3439⟩,⟨⟨(R Z669 u69 69),(R Z4129 u107 107),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1727,Z2483,Z3712⟩⟩,⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z932,(R u37 Z1974 37),Z2797⟩,⟨⟨(R Z296 u69 69),Z3977,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),(R Z2194 u59 59),(R Z3180 u64 64)⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,(R u32 Z1501 32),Z2371,Z3508⟩,⟨⟨Z723,(R Z4145 u124 124),Z723,Z723⟩,Z1770,(R (R Z2588 u113 113) u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3921,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,Z2025,Z2859⟩,⟨⟨Z379,(R Z3998 u107 107),Z379,Z379⟩,Z1205,Z2236,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z565,(R Z4097 u124 124),Z565,Z565⟩,Z1543,Z2394,Z3583⟩,⟨⟨(R u32 Z780 32),(R Z4162 u124 124),(R u32 Z780 32),(R u32 Z780 32)⟩,Z1842,Z2650,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3939 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),Z2052,Z2910⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4015 u127 127),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1305,(R u101 Z2304 101),Z3327⟩,⟨⟨(R Z615 u92 92),(R Z4113 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u32 Z1609 32),(R Z2459 u64 64),Z3654⟩,⟨Z808,(R u101 Z1890 101),Z2685,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,Z901,(R u101 Z1938 101),Z2768⟩,⟨⟨Z182,Z3963,Z182,Z182⟩,(R u85 Z1112 85),Z2161,(R u57 Z2955 57)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u28 Z1414 28),Z2353,Z3451⟩,⟨⟨Z684,Z4133,Z684,Z684⟩,Z1735,Z2487,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3908 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z967 91),(R u101 Z1995 101),Z2806⟩,⟨⟨Z309,Z3981,Z309,Z309⟩,(R u85 Z1170 85),Z2224,Z3199⟩,⟨⟨Z525,(R Z4084 u107 107),Z525,Z525⟩,(R u32 Z1511 32),Z2377,Z3525⟩,⟨⟨Z748,(R Z4149 u115 115),Z748,Z748⟩,Z1775,Z2600,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,Z2031,Z2875⟩,⟨⟨Z401,Z4002,Z401,Z401⟩,Z1220,Z2260,Z3304⟩,⟨⟨Z592,(R Z4101 u127 127),Z592,Z592⟩,(R Z1547 u96 96),Z2401,Z3614⟩,⟨⟨Z786,(R (R Z4166 u124 124) u127 127),Z786,Z786⟩,Z1859,Z2654,Z3821⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u21 Z1077 21),Z2057,(R u57 Z2917 57)⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2332,Z3339⟩,⟨⟨Z619,(R Z4117 u115 115),Z619,Z619⟩,(R (R u32 Z1630 32) u64 64),Z2467,Z3663⟩,⟨Z816,(R u101 Z1895 101),(R (R Z2694 u115 115) u124 124),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,(R u37 Z1959 37),Z2774⟩,⟨⟨Z186,Z3969,Z186,Z186⟩,(R u21 Z1132 21),(R (R Z2168 u105 105) u122 122),(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z500,(R Z4043 u115 115),Z500,Z500⟩,(R u21 Z1452 21),Z2359,Z3463⟩,⟨⟨Z702,Z4137,Z702,Z702⟩,Z1753,Z2547,Z3724⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3913,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u115 115),Z2009,Z2814⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,(R u32 Z1191 32),Z2228,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z539,Z4088,Z539,Z539⟩,(R u32 Z1515 32),Z2382,Z3547⟩,⟨⟨Z761,(R (R Z4153 u115 115) u127 127),Z761,Z761⟩,Z1798,Z2613,Z3778⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u92 92),Z2043,(R Z2885 u64 64)⟩,⟨⟨Z405,Z4007,Z405,Z405⟩,(R Z1232 u96 96),(R (R Z2270 u107 107) u124 124),Z3317⟩,⟨⟨Z600,Z4105,Z600,Z600⟩,(R u32 Z1562 32),Z2417,Z3618⟩,⟨Z792,Z1867,Z2658,Z3826⟩⟩,⟨⟨⟨Z160,Z3950,Z160,Z160⟩,(R u21 Z1082 21),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z475,Z4025,Z475,Z475⟩,(R u123 (R u91 Z1385 91) 123),Z2339,Z3412⟩,⟨⟨(R Z643 u5 5),(R Z4121 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2474,Z3670⟩,⟨(R Z826 u96 96),(R u101 (R Z1904 u69 69) 101),Z2700,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3897,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R u37 Z1969 37),Z2790⟩,⟨⟨Z262,Z3973,Z262,Z262⟩,(R u21 Z1144 21),Z2185,(R u57 Z3117 57)⟩,⟨⟨Z504,(R Z4047 u124 124),Z504,Z504⟩,(R u85 Z1481 85),Z2367,Z3500⟩,⟨⟨Z718,(R Z4141 u115 115),Z718,Z718⟩,Z1761,Z2565,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3917 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u28 Z997 28),Z2018,Z2829⟩,⟨⟨(R Z350 u69 69),Z3994,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1197 32),Z2232,Z3225⟩,⟨⟨(R u91 Z546 91),Z4093,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1520,Z2388,Z3563⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1818,(R Z2619 u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z2047,Z2905⟩,⟨⟨(R u1 Z414 1),(R Z4011 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u28 Z1290 28),Z2276,Z3322⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,(R u91 Z1596 91),(R (R Z2434 u107 107) u127 127),Z3635⟩,⟨(R u32 Z797 32),(R u37 Z1873 37),Z2664,Z3830⟩⟩,⟨⟨⟨Z173,(R Z3954 u115 115),Z173,Z173⟩,(R u85 Z1103 85),Z2128,(R u57 Z2947 57)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,(R u32 (R u28 Z1406 28) 32),Z2343,Z3427⟩,⟨⟨Z650,(R Z4125 u107 107),Z650,Z650⟩,Z1712,Z2479,Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,(R u101 Z1933 101),Z2765⟩,⟨⟨Z178,Z3959,Z178,Z178⟩,(R u85 Z1109 85),Z2141,(R u57 Z2952 57)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,(R u32 (R u28 Z1411 28) 32),Z2348,Z3446⟩,⟨⟨Z671,(R (R Z4130 u107 107) u124 124),Z671,Z671⟩,Z1728,Z2484,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3905,(R u1 Z37 1),(R u1 Z37 1)⟩,Z934,Z1983,Z2802⟩,⟨⟨(R Z298 u69 69),(R Z3978 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R Z2195 u59 59),(R Z3181 u64 64)⟩,⟨⟨Z516,Z4081,Z516,Z516⟩,(R u32 Z1504 32),Z2372,Z3519⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,Z1771,(R (R Z2589 u113 113) u122 122),Z3761⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,Z1022,Z2028,Z2860⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,Z1214,Z2237,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z566,(R Z4098 u124 124),Z566,Z566⟩,Z1544,Z2395,Z3586⟩,⟨⟨Z781,Z4163,Z781,Z781⟩,Z1843,Z2651,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),Z2054,Z2911⟩,⟨⟨Z459,(R Z4016 u127 127),Z459,Z459⟩,Z1313,(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨(R Z616 u92 92),(R Z4114 u107 107),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u32 (R u28 Z1611 28) 32),(R Z2460 u64 64),Z3656⟩,⟨Z810,(R u101 Z1891 101),Z2686,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,(R u101 Z1939 101),Z2769⟩,⟨⟨Z183,Z3964,Z183,Z183⟩,Z1129,(R (R Z2164 u105 105) u122 122),(R u57 Z2956 57)⟩,⟨⟨Z497,(R Z4040 u107 107),Z497,Z497⟩,(R u28 (R Z1418 u27 27) 28),Z2354,Z3454⟩,⟨⟨Z694,(R Z4134 u115 115),Z694,Z694⟩,Z1737,(R u57 Z2490 57),Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u101 Z1996 101),Z2811⟩,⟨⟨Z331,Z3982,Z331,Z331⟩,Z1182,Z2225,Z3200⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,(R u32 Z1512 32),Z2378,Z3528⟩,⟨⟨Z749,(R Z4150 u115 115),Z749,Z749⟩,Z1782,Z2601,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1036 u92 92),Z2033,(R Z2880 u64 64)⟩,⟨⟨Z402,(R Z4003 u115 115),Z402,Z402⟩,Z1221,Z2262,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨Z593,(R Z4102 u127 127),Z593,Z593⟩,(R Z1550 u96 96),Z2402,Z3615⟩,⟨⟨(R u32 Z787 32),(R Z4167 u127 127),(R u32 Z787 32),(R u32 Z787 32)⟩,Z1864,Z2655,Z3822⟩⟩,⟨⟨⟨Z150,Z3947,Z150,Z150⟩,(R u21 Z1078 21),Z2058,(R u57 Z2923 57)⟩,⟨⟨Z469,Z4022,Z469,Z469⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2333,Z3341⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1659,Z2471,Z3665⟩,⟨Z818,(R u101 Z1896 101),(R (R Z2695 u115 115) u124 124),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u37 Z1960 37),Z2776⟩,⟨⟨Z187,Z3970,Z187,Z187⟩,(R u21 Z1133 21),(R Z2169 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,(R u21 Z1458 21),Z2361,Z3467⟩,⟨⟨Z705,(R Z4138 u124 124),Z705,Z705⟩,Z1754,Z2553,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,Z2011,Z2815⟩,⟨⟨Z336,Z3991,Z336,Z336⟩,Z1192,Z2229,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u91 Z541 91),(R Z4089 u115 115),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u32 Z1516 32),Z2383,Z3555⟩,⟨⟨Z771,Z4155,Z771,Z771⟩,(R (R Z1812 u107 107) u115 115),(R Z2615 u59 59),Z3780⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1040 u92 92),Z2044,Z2896⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,(R u57 Z1242 57),(R (R Z2272 u107 107) u124 124),Z3318⟩,⟨⟨Z602,Z4106,Z602,Z602⟩,(R u32 Z1563 32),(R (R Z2429 u107 107) u127 127),Z3619⟩,⟨(R u32 Z793 32),Z1868,Z2659,Z3827⟩⟩,⟨⟨⟨Z161,(R Z3951 u107 107),Z161,Z161⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z476,Z4026,Z476,Z476⟩,(R u123 (R u91 Z1387 91) 123),Z2340,Z3420⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,(R u37 (R u1 Z1678 1) 37),Z2476,Z3680⟩,⟨(R Z827 u96 96),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u37 Z1970 37),Z2792⟩,⟨⟨Z284,(R Z3974 u115 115),Z284,Z284⟩,(R u21 Z1145 21),Z2188,(R u57 Z3118 57)⟩,⟨⟨Z505,Z4048,Z505,Z505⟩,(R u85 Z1487 85),Z2368,Z3501⟩,⟨⟨Z719,Z4142,Z719,Z719⟩,Z1762,Z2567,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1006 28),Z2019,Z2830⟩,⟨⟨Z353,Z3995,Z353,Z353⟩,(R u32 Z1199 32),Z2233,Z3226⟩,⟨⟨(R u91 Z550 91),Z4094,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1532,Z2389,Z3564⟩,⟨⟨Z776,Z4159,Z776,Z776⟩,Z1819,Z2647,Z3787⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z2048,Z2906⟩,⟨⟨(R u1 Z420 1),(R Z4012 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1294,(R u37 Z2278 37),Z3323⟩,⟨⟨(R Z612 u92 92),Z4110,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1603 u96 96) u127 127),Z2435,Z3644⟩,⟨Z804,(R u37 Z1875 37),Z2665,Z3832⟩⟩,⟨⟨⟨Z174,Z3955,Z174,Z174⟩,(R u85 Z1104 85),Z2135,(R u57 Z2948 57)⟩,⟨⟨Z480,Z4030,Z480,Z480⟩,(R u32 (R u28 Z1407 28) 32),Z2344,Z3428⟩,⟨⟨Z656,(R (R Z4126 u107 107) u115 115),Z656,Z656⟩,Z1723,Z2480,Z3707⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,Z896,(R u101 Z1934 101),Z2766⟩,⟨⟨Z180,(R Z3960 u127 127),Z180,Z180⟩,(R u85 Z1110 85),Z2142,(R u57 Z2953 57)⟩,⟨⟨Z492,Z4037,Z492,Z492⟩,(R u32 (R u28 Z1412 28) 32),Z2349,Z3447⟩,⟨⟨Z678,(R Z4131 u107 107),Z678,Z678⟩,Z1729,Z2485,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,(R u101 Z1985 101),Z2803⟩,⟨⟨Z305,Z3979,Z305,Z305⟩,(R u85 Z1168 85),(R Z2196 u59 59),(R Z3182 u64 64)⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,Z1507,Z2374,Z3521⟩,⟨⟨Z731,(R Z4147 u127 127),Z731,Z731⟩,Z1773,(R (R Z2591 u113 113) u122 122),Z3762⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z1027,Z2029,Z2862⟩,⟨⟨Z399,Z4000,Z399,Z399⟩,Z1215,Z2240,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,Z1545,Z2399,Z3591⟩,⟨⟨(R u32 Z783 32),(R Z4164 u127 127),(R u32 Z783 32),(R u32 Z783 32)⟩,Z1844,Z2652,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2055,(R u57 Z2915 57)⟩,⟨⟨Z463,Z4017,Z463,Z463⟩,Z1331,Z2329,Z3331⟩,⟨⟨(R Z617 u92 92),Z4115,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u32 (R u28 Z1612 28) 32),(R Z2461 u64 64),Z3658⟩,⟨Z812,(R u101 Z1892 101),Z2689,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u101 Z1941 101),Z2770⟩,⟨⟨Z184,Z3967,Z184,Z184⟩,(R u21 Z1130 21),(R (R Z2166 u105 105) u122 122),(R u28 Z3068 28)⟩,⟨⟨Z498,Z4041,Z498,Z498⟩,Z1447,Z2356,Z3458⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,Z1749,Z2511,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z970 91),(R u101 Z1997 101),Z2812⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,(R u32 Z1187 32),Z2226,Z3204⟩,⟨⟨(R Z533 u27 27),Z4086,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u32 Z1513 32),Z2379,Z3534⟩,⟨⟨Z753,(R (R Z4151 u115 115) u124 124),Z753,Z753⟩,Z1785,Z2604,Z3775⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1037 u92 92),Z2034,(R Z2881 u64 64)⟩,⟨⟨Z403,(R Z4004 u115 115),Z403,Z403⟩,Z1224,Z2264,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z595,Z4103,Z595,Z595⟩,Z1553,Z2406,Z3616⟩,⟨(R u32 Z789 32),Z1865,Z2656,Z3823⟩⟩,⟨⟨⟨Z156,Z3948,Z156,Z156⟩,(R u21 Z1080 21),Z2060,(R u57 Z2924 57)⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,(R (R Z1339 u89 89) u122 122),Z2335,Z3357⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3666⟩,⟨Z821,(R u101 Z1898 101),(R (R Z2697 u115 115) u124 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u37 Z1961 37),Z2777⟩,⟨⟨Z190,(R Z3971 u107 107),Z190,Z190⟩,(R u21 Z1141 21),Z2175,(R u57 Z3111 57)⟩,⟨⟨Z502,Z4045,Z502,Z502⟩,Z1470,Z2365,Z3491⟩,⟨⟨Z707,Z4139,Z707,Z707⟩,Z1755,Z2562,Z3743⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3915 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,Z2016,Z2823⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,(R u32 Z1193 32),Z2230,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z543,(R Z4090 u115 115),Z543,Z543⟩,Z1518,Z2385,Z3557⟩,⟨⟨Z772,(R Z4156 u124 124),Z772,Z772⟩,(R (R Z1815 u107 107) u115 115),(R Z2616 u59 59),Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3933 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u92 92),Z2045,Z2899⟩,⟨⟨(R u1 Z408 1),Z4009,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1256 u27 27),(R (R Z2273 u107 107) u124 124),Z3319⟩,⟨⟨Z604,(R Z4107 u115 115),Z604,Z604⟩,Z1569,(R (R Z2431 u107 107) u127 127),Z3620⟩,⟨(R u32 Z794 32),Z1869,Z2661,Z3828⟩⟩,⟨⟨⟨Z162,Z3952,Z162,Z162⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z477,(R Z4027 u115 115),Z477,Z477⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2341,Z3424⟩,⟨⟨Z647,(R Z4123 u127 127),Z647,Z647⟩,(R u101 (R u65 Z1692 65) 101),Z2477,Z3689⟩,⟨Z830,(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,(R u37 Z1971 37),Z2793⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,(R u85 Z1156 85),(R Z2191 u59 59),Z3158⟩,⟨⟨Z507,(R Z4049 u127 127),Z507,Z507⟩,(R (R Z1496 u89 89) u125 125),Z2369,Z3505⟩,⟨⟨Z720,Z4143,Z720,Z720⟩,Z1763,Z2583,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1012,Z2022,Z2842⟩,⟨⟨Z363,Z3996,Z363,Z363⟩,(R u32 Z1200 32),Z2234,Z3231⟩,⟨⟨(R u91 Z555 91),Z4095,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1533,Z2390,Z3569⟩,⟨⟨Z777,(R Z4160 u127 127),Z777,Z777⟩,Z1831,Z2648,Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3937 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z2049,Z2908⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 Z1300 28),(R u37 Z2284 37),Z3325⟩,⟨⟨Z613,(R Z4111 u124 124),Z613,Z613⟩,(R u32 (R u28 Z1607 28) 32),(R Z2456 u64 64),Z3645⟩,⟨Z805,(R u37 (R Z1888 u5 5) 37),Z2666,Z3833⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,(R u85 Z1106 85),Z2138,(R u57 Z2949 57)⟩,⟨⟨Z486,(R Z4031 u124 124),Z486,Z486⟩,(R u28 Z1408 28),Z2345,Z3430⟩,⟨⟨Z657,(R Z4127 u107 107),Z657,Z657⟩,Z1724,Z2481,Z3708⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,Z899,(R u101 Z1936 101),Z2767⟩,⟨⟨Z181,Z3962,Z181,Z181⟩,(R u85 Z1111 85),Z2143,(R u57 Z2954 57)⟩,⟨⟨Z495,Z4038,Z495,Z495⟩,(R u32 (R u28 Z1413 28) 32),Z2351,Z3449⟩,⟨⟨Z683,(R (R Z4132 u107 107) u127 127),Z683,Z683⟩,Z1732,Z2486,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z957 u27 27),(R u101 Z1986 101),Z2804⟩,⟨⟨Z308,(R Z3980 u127 127),Z308,Z308⟩,(R u85 Z1169 85),Z2223,(R Z3184 u64 64)⟩,⟨⟨Z521,(R Z4083 u107 107),Z521,Z521⟩,Z1510,Z2376,Z3524⟩,⟨⟨Z747,(R Z4148 u115 115),Z747,Z747⟩,Z1774,(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3926,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1028,Z2030,Z2869⟩,⟨⟨Z400,Z4001,Z400,Z400⟩,Z1218,Z2243,(R Z3237 u59 59)⟩,⟨⟨Z587,Z4100,Z587,Z587⟩,Z1546,Z2400,Z3613⟩,⟨⟨(R u32 Z785 32),(R Z4165 u124 124),(R u32 Z785 32),(R u32 Z785 32)⟩,Z1852,Z2653,Z3820⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,Z1076,Z2056,(R u57 Z2916 57)⟩,⟨⟨Z465,Z4020,Z465,Z465⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2330,Z3333⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,(R u32 (R u28 Z1617 28) 32),Z2465,Z3661⟩,⟨Z814,(R u101 Z1894 101),Z2692,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,Z1958,Z2771⟩,⟨⟨Z185,Z3968,Z185,Z185⟩,(R u21 Z1131 21),(R (R Z2167 u105 105) u122 122),(R u28 Z3072 28)⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,(R u21 Z1449 21),Z2358,Z3460⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,Z1752,Z2541,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3911 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z979 91),(R u101 Z2000 101),Z2813⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,(R u32 Z1190 32),Z2227,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z536 u27 27),Z4087,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u32 Z1514 32),Z2381,Z3546⟩,⟨⟨Z760,(R Z4152 u115 115),Z760,Z760⟩,Z1788,Z2606,Z3776⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3930 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z2042,(R Z2884 u64 64)⟩,⟨⟨Z404,Z4006,Z404,Z404⟩,Z1227,Z2267,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z596,(R Z4104 u107 107),Z596,Z596⟩,(R u32 Z1557 32),Z2412,Z3617⟩,⟨(R u32 Z791 32),Z1866,Z2657,Z3825⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,(R u21 Z1081 21),Z2061,(R u57 Z2925 57)⟩,⟨⟨Z474,(R Z4024 u107 107),Z474,Z474⟩,(R (R Z1340 u92 92) u122 122),Z2336,Z3395⟩,⟨⟨Z630,Z4120,Z630,Z630⟩,(R u37 (R u1 Z1672 1) 37),Z2473,Z3668⟩,⟨(R Z824 u96 96),(R u101 Z1901 101),(R (R Z2698 u115 115) u124 124),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u37 Z1962 37),Z2778⟩,⟨⟨Z261,Z3972,Z261,Z261⟩,(R u21 Z1142 21),Z2179,(R u57 Z3112 57)⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,(R u85 Z1475 85),Z2366,Z3496⟩,⟨⟨Z713,(R Z4140 u127 127),Z713,Z713⟩,Z1758,Z2563,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z991 28),Z2017,Z2824⟩,⟨⟨(R Z349 u69 69),Z3993,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1196 32),Z2231,(R Z3210 u122 122)⟩,⟨⟨(R u91 Z544 91),Z4092,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1519,Z2387,Z3560⟩,⟨⟨Z773,(R Z4157 u124 124),Z773,Z773⟩,(R (R Z1817 u107 107) u115 115),(R Z2618 u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z2900⟩,⟨⟨(R u1 Z411 1),Z4010,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R (R Z2274 u107 107) u124 124),Z3321⟩,⟨⟨Z606,Z4108,Z606,Z606⟩,(R u91 Z1591 91),(R (R Z2433 u107 107) u127 127),Z3632⟩,⟨(R u32 Z796 32),Z1870,Z2662,Z3829⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,Z1102,Z2117,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R u32 (R u28 Z1405 28) 32),Z2342,Z3425⟩,⟨⟨Z648,(R Z4124 u107 107),Z648,Z648⟩,(R u101 (R u65 Z1698 65) 101),Z2478,Z3690⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,(R u37 Z1972 37),Z2794⟩,⟨⟨Z288,Z3976,Z288,Z288⟩,(R u85 Z1157 85),(R Z2193 u59 59),(R Z3179 u64 64)⟩,⟨⟨Z510,Z4079,Z510,Z510⟩,Z1500,Z2370,Z3506⟩,⟨⟨Z722,Z4144,Z722,Z722⟩,Z1765,Z2586,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,Z2024,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z369,(R Z3997 u107 107),Z369,Z369⟩,(R u32 Z1202 32),Z2235,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z560 u107 107),Z4096,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1536,Z2392,Z3570⟩,⟨⟨Z779,(R Z4161 u127 127),Z779,Z779⟩,Z1839,Z2649,Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),Z2051,Z2909⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1302 28),(R u37 Z2285 37),Z3326⟩,⟨⟨(R Z614 u92 92),Z4112,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u32 Z1608 32),(R Z2458 u64 64),Z3652⟩,⟨Z807,(R u101 Z1889 101),Z2667,Z3835⟩⟩,⟨⟨⟨Z176,Z3957,Z176,Z176⟩,(R u85 Z1107 85),Z2139,(R u57 Z2950 57)⟩,⟨⟨Z488,Z4032,Z488,Z488⟩,(R u28 Z1409 28),Z2346,Z3434⟩,⟨⟨(R Z668 u69 69),(R Z4128 u107 107),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1726,Z2482,Z3710⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1914 37),Z2753,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
