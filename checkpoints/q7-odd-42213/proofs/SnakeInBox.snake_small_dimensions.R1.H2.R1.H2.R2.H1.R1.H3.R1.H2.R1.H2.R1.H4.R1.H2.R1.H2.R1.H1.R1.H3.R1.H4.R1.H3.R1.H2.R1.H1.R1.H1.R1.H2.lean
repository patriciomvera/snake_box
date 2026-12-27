import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2752638 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 92484965266054652776169490) (lf 1062977070777794724) (lf 12214255651)) (node (lf 113810124955783) (lf 55530236715013) (lf 110621361578709332567638062) (lf 16107044931)) (node (lf 100615985488007) (lf 14966989007) (lf 8389501021) (lf 100615985488007)) (node (lf 55528088969221) (lf 48933972287513) (lf 3473751) (lf 55528088969221))) (node (node (lf 11074084997) (lf 3691307031) (lf 66527500755017) (lf 16643981347)) (node (lf 1220629) (lf 47833655336967) (lf 1085498367919390896) (lf 123159530176596)) (node (lf 17044376608787) (lf 123709085524113) (lf 991345) (lf 17044376608787)) (node (lf 100617059377319) (lf 139103053766813) (lf 3178861) (lf 100617059377319))) (node (node (lf 13356032135) (lf 3691323417) (lf 136905372803301) (lf 15771959336)) (node (lf 86321931657349) (lf 99135754527527676485877828) (lf 1859763) (lf 131956428636256)) (node (lf 103914654638229) (lf 102762974726248130400632900) (lf 3375385) (lf 103914654638229)) (node (lf 1044928033423917192) (lf 123710025195679) (lf 10200834072) (lf 1044928033423917192))) (node (node (lf 110512261177481) (lf 139100905971885) (lf 1925347) (lf 12080627764)) (node (lf 47832446984211) (lf 1794255) (lf 16712130775) (lf 16108052592)) (node (lf 123705863954585) (lf 103367511405016791359471638) (lf 3408201) (lf 123705863954585)) (node (lf 1433647) (lf 6913040483) (lf 123155772080156) (lf 1433647)))) (node (node (node (lf 1597573) (lf 12550856883) (lf 108203214782563847118569510) (lf 14227767331)) (node (lf 1187857) (lf 125907840344261) (lf 1974385) (lf 16913031292)) (node (lf 1253401) (lf 16040714383) (lf 139104999932092) (lf 1253401)) (node (lf 99517145063557) (lf 6376104027) (lf 3318163) (lf 99517145063557))) (node (node (lf 13221666949) (lf 135801968320663) (lf 66527500738633) (lf 1032227)) (node (lf 15944596496389) (lf 127007486189767) (lf 1007715) (lf 138552693194836)) (node (lf 120407194837147) (lf 5839167571) (lf 3187075) (lf 120407194837147)) (node (lf 127005875314855) (lf 139103322218653) (lf 3473779) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 991285) (lf 136904835899561) (lf 11275321384)) (node (lf 117110136316053) (lf 128107132035271) (lf 8121131093) (lf 126459138850916)) (node (lf 1288046537603203086) (lf 102762974726246480931749908) (lf 3440925) (lf 1288046537603203086)) (node (lf 1433773) (lf 1004422578034032798) (lf 109961363914776) (lf 1433773))) (node (node (lf 15944059559941) (lf 105015911309471) (lf 139104396091621) (lf 117659958689846)) (node (lf 84022336846697872777953286) (lf 14027432133) (lf 16577650871) (lf 1925246)) (node (lf 123705863905425) (lf 1108007568553951430) (lf 3244363) (lf 123705863905425)) (node (lf 16040468655) (lf 107598678076773038304280644) (lf 138548935098396) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 11363716796102272647188) (lf 9076843046387410583718) (lf 15033172003)) (node (lf 7674638256168252833928) (lf 125908377247941) (lf 132507192107241) (lf 125357748158536)) (node (lf 88520954929289) (lf 44535388905489) (lf 1040509) (lf 88520954929289)) (node (lf 125906229436549) (lf 1810525) (lf 3424613) (lf 125906229436549))) (node (node (lf 2617434119) (lf 1107986125593821334) (lf 66527500509225) (lf 11274838056)) (node (lf 46731190509573) (lf 118211393151111) (lf 2056439) (lf 131955757547606)) (node (lf 981886983952629915) (lf 14698586323) (lf 3293443) (lf 981886983952629915)) (node (lf 1384489) (lf 1826911) (lf 3416479) (lf 1384489))) (node (node (lf 92919001325703) (lf 991257) (lf 132506789159081) (lf 117659824472116)) (node (lf 6641530511650192507012) (lf 1044945627757707400) (lf 7852433461) (lf 138553766936676)) (node (lf 88521357615247) (lf 117112082825364) (lf 3309863) (lf 88521357615247)) (node (lf 1053944579064430754) (lf 123710025113761) (lf 10201423896) (lf 1053944579064430754))) (node (node (lf 918828892453707908) (lf 1630403) (lf 139104127590573) (lf 131953610063926)) (node (lf 87421443301511) (lf 13758931085) (lf 2040054) (lf 138555109113976)) (node (lf 319523) (lf 1108007568553853078) (lf 3391829) (lf 319523)) (node (lf 16040583343) (lf 130307497681061) (lf 123155906297886) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 99517749035156) (lf 66527500755045) (lf 15435874339)) (node (lf 10403094675) (lf 8412670172895966150788) (lf 132507057856689) (lf 136352864600136)) (node (lf 87971199107220) (lf 132506252353743) (lf 8389599329) (lf 87971199107220)) (node (lf 1368103) (lf 123709890978005) (lf 3359079) (lf 1368103))) (node (node (lf 11208302727) (lf 8120623157) (lf 132506789404873) (lf 117659019165736)) (node (lf 99516071190675) (lf 8486430125394151096454) (lf 2056419) (lf 125359358771296)) (node (lf 1279072873654468628) (lf 8043744303020015894674) (lf 3547567) (lf 1279072873654468628)) (node (lf 97318121824421) (lf 52232641437727) (lf 100065222246416) (lf 97318121824421))) (node (node (lf 92919001325701) (lf 12819325083) (lf 909419) (lf 12080472116)) (node (lf 47830433718291) (lf 1695949) (lf 8523800663) (lf 136354877866086)) (node (lf 8191210140627843072142) (lf 52232641372183) (lf 3522869) (lf 8191210140627843072142)) (node (lf 12684992677) (lf 1013431976714698912) (lf 92369446043676) (lf 12684992677))) (node (node (lf 96216999387271) (lf 46734412161093) (lf 69826572574823) (lf 14228676692)) (node (lf 118207768879239) (lf 6376005711) (lf 8523833435) (lf 118207768879239)) (node (lf 1466531) (lf 48934106603545) (lf 3539285) (lf 1466531)) (node (lf 132503030833321) (lf 130307497435301) (lf 11274616867) (lf 132503030833321))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 108203214782563847118798918) (lf 12215148598)) (node (lf 113811198828687) (lf 55531042086981) (lf 132507192058063) (lf 16107724912)) (node (lf 118208171532423) (lf 14966972615) (lf 139104127525053) (lf 118208171532423)) (node (lf 55528894275589) (lf 53332287234073) (lf 3490135) (lf 55528894275589))) (node (node (lf 13221568645) (lf 11437512780695877238806) (lf 66527500754985) (lf 16644333688)) (node (lf 15944596496403) (lf 56630687948871) (lf 1085498367650955440) (lf 15772319828)) (node (lf 32437673631771) (lf 132506252353681) (lf 991329) (lf 32437673631771)) (node (lf 96218610196615) (lf 139103322218709) (lf 3309935) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 8120623129) (lf 132506789388489) (lf 131952670539816)) (node (lf 99516339658901) (lf 99135754527523827993837576) (lf 1728691) (lf 136354475212896)) (node (lf 8117288054694580748428) (lf 102762089264516544363790356) (lf 3408153) (lf 8117288054694580748428)) (node (lf 1044931881915957384) (lf 123710025162959) (lf 92369177608216) (lf 1044931881915957384))) (node (node (lf 110512261243017) (lf 139100905971869) (lf 1941613) (lf 13087719478)) (node (lf 47830836371463) (lf 1794243) (lf 16712130743) (lf 16643981419)) (node (lf 123705863954577) (lf 103367511432038939215052822) (lf 3457353) (lf 123705863954577)) (node (lf 7449468967) (lf 15504023779) (lf 10469859356) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 9076870068535266394310) (lf 14228414548)) (node (lf 7674638247921714299016) (lf 125908377215173) (lf 7584211053) (lf 1032259)) (node (lf 1677910025) (lf 8781650092566125265038) (lf 139104060407996) (lf 1677910025)) (node (lf 125906229469349) (lf 6376087579) (lf 3514795) (lf 125906229469349))) (node (node (lf 13221798021) (lf 855784546461073558) (lf 66527500738601) (lf 1335422)) (node (lf 46731190542357) (lf 113812943986823) (lf 811091) (lf 14228111444)) (node (lf 120407194820755) (lf 6107619411) (lf 3195139) (lf 120407194820755)) (node (lf 100617059360903) (lf 139103053717709) (lf 3252619) (lf 100617059360903))) (node (node (lf 40134926016521) (lf 8120606745) (lf 128108474212521) (lf 100067638165556)) (node (lf 99516339626117) (lf 114912455614601) (lf 8389566565) (lf 15301697636)) (node (lf 1288081172555055126) (lf 121510330671253) (lf 3522845) (lf 1288081172555055126)) (node (lf 1532077) (lf 1843297) (lf 117657945423896) (lf 1532077))) (node (node (lf 24740957921293) (lf 105015642808479) (lf 139104396091597) (lf 123157516910646)) (node (lf 87421443301523) (lf 15906513101) (lf 2039929) (lf 136355548954736)) (node (lf 725166411895472272) (lf 999917328870719638) (lf 3293515) (lf 725166411895472272)) (node (lf 12819226791) (lf 107598678076773038304280612) (lf 10470015004) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 103915996881045) (lf 9076870068535266164902) (lf 15033720928)) (node (lf 1543675923) (lf 125908377182341) (lf 132507192107217) (lf 126457259802696)) (node (lf 88520954912905) (lf 62128917192777) (lf 1040505) (lf 88520954912905)) (node (lf 6641602578041397330052) (lf 51133398294557) (lf 3457381) (lf 6641602578041397330052))) (node (node (lf 4764917767) (lf 1107989974220062870) (lf 132506789404901) (lf 13087604776)) (node (lf 46732801187861) (lf 127008023044231) (lf 2023651) (lf 136353804124246)) (node (lf 981886983818403986) (lf 14295916691) (lf 3326211) (lf 981886983818403986)) (node (lf 2751782949) (lf 69825498701911) (lf 3383707) (lf 2751782949))) (node (node (lf 110511187370119) (lf 12819341499) (lf 136904835670185) (lf 123157382692916)) (node (lf 7822122132367603810436) (lf 1044949476249747592) (lf 2023543) (lf 15301853284)) (node (lf 105014166282395) (lf 990909030104334484) (lf 3309867) (lf 105014166282395)) (node (lf 11879686309) (lf 123709890896033) (lf 131951596797976) (lf 11879686309))) (node (node (lf 1171471) (lf 1728707) (lf 8855504637150434525356) (lf 136351656640566)) (node (lf 100615985504407) (lf 15906611405) (lf 16712122600) (lf 16644030584)) (node (lf 811043) (lf 53332287348821) (lf 3424597) (lf 811043)) (node (lf 8781505959783715618958) (lf 130307766132933) (lf 131951999451166) (lf 8781505959783715618958)))) (node (node (node (lf 78582687194285503361908741) (lf 846776247694688404) (lf 57731273498697) (lf 1925283)) (node (lf 10403111059) (lf 1630279) (lf 132507057660081) (lf 138551887888456)) (node (lf 84122707067016) (lf 123709085556937) (lf 1024121) (lf 84122707067016)) (node (lf 56628540153895) (lf 139103322218715) (lf 3408231) (lf 56628540153895))) (node (node (lf 13355786375) (lf 450601) (lf 132506789404841) (lf 123156577386536)) (node (lf 117108257235091) (lf 8486466154191170060422) (lf 2056403) (lf 126458870415456)) (node (lf 1279072873654419468) (lf 1744981) (lf 3293455) (lf 1279072873654419468)) (node (lf 128104447385737) (lf 69825364418591) (lf 136349106503696) (lf 128104447385737))) (node (node (lf 110511187370117) (lf 9224227824150620029082) (lf 876643) (lf 131953475846196)) (node (lf 47830836387863) (lf 1679555) (lf 7986798679) (lf 138553901154406)) (node (lf 8191210140077751713934) (lf 103367511432038939215151174) (lf 3506487) (lf 8191210140077751713934)) (node (lf 15906218149) (lf 123709957996704) (lf 98966515908636) (lf 15906218149))) (node (node (lf 113809185431687) (lf 55530505183301) (lf 62129856897103) (lf 14362894422)) (node (lf 118209782161559) (lf 6375989319) (lf 16980599003) (lf 118209782161559)) (node (lf 1859747) (lf 53332287348809) (lf 3359063) (lf 1859747)) (node (lf 132503030800529) (lf 1062977070778040516) (lf 11275624488) (lf 132503030800529))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 108203214782563847118798886) (lf 1597603)) (node (lf 927837190414786694) (lf 55531042021381) (lf 132507192058031) (lf 16643981379)) (node (lf 118209782145159) (lf 16040714439) (lf 139105000063196) (lf 118209782145159)) (node (lf 99517413531813) (lf 66526426767385) (lf 3539287) (lf 99517413531813))) (node (node (lf 13221601413) (lf 100617327796375) (lf 57731273269289) (lf 16912449571)) (node (lf 46731190509587) (lf 56630687883271) (lf 1085497268139327664) (lf 131955623329876)) (node (lf 50029859676187) (lf 8855378520966094717072) (lf 925793) (lf 50029859676187)) (node (lf 127005338443943) (lf 139103322218701) (lf 3482023) (lf 127005338443943))) (node (node (lf 1122313) (lf 434217) (lf 132506789388457) (lf 136350717116456)) (node (lf 99516071190661) (lf 99135754527527676485877768) (lf 1126035161941164210) (lf 138553498501216)) (node (lf 8117414157133615939732) (lf 102762974726248130400632852) (lf 3522841) (lf 8117414157133615939732)) (node (lf 1044931881915941000) (lf 123710025162911) (lf 98966247473176) (lf 1044931881915941000))) (node (node (lf 7379454313395251101828) (lf 139100905906333) (lf 68727060930661) (lf 109963377180726)) (node (lf 47832447049751) (lf 1053962173398220994) (lf 16577781975) (lf 16644923512)) (node (lf 123705863938201) (lf 103367511432038389123694614) (lf 3490121) (lf 123705863938201)) (node (lf 11879702695) (lf 8634112179769926238370) (lf 131951865233436) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 1482805) (lf 9076870068535266394278) (lf 14362001443)) (node (lf 7674638256168252850316) (lf 117111478853765) (lf 62129856946257) (lf 1597566)) (node (lf 10330573011789929414664) (lf 1712209) (lf 8523833455) (lf 10330573011789929414664)) (node (lf 125905424130181) (lf 14967087323) (lf 3375461) (lf 125905424130181))) (node (node (lf 1105927) (lf 1107989974220161190) (lf 57731139051561) (lf 98967321215016)) (node (lf 46730922074117) (lf 118210990497927) (lf 811059) (lf 123159664394326)) (node (lf 120409073901723) (lf 5839151123) (lf 3227907) (lf 120409073901723)) (node (lf 127005875364007) (lf 139103053717661) (lf 3449251) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 335897) (lf 136905372803273) (lf 12080144436)) (node (lf 117110136348821) (lf 1044949476249747652) (lf 8389566549) (lf 131956697071716)) (node (lf 1288081172555022350) (lf 120960574963908) (lf 3440927) (lf 1288081172555022350)) (node (lf 1532079) (lf 6510338141) (lf 123155503644696) (lf 1532079))) (node (node (lf 42333143965709) (lf 105015844126878) (lf 139104396091565) (lf 125356540198966)) (node (lf 100615582834835) (lf 14832738501) (lf 16712122600) (lf 138554572243056)) (node (lf 1335331) (lf 1108007568553951382) (lf 3342667) (lf 1335331)) (node (lf 16040452263) (lf 107598678058756990325784612) (lf 92369580261406) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 103366241173668) (lf 1908841) (lf 15301640227)) (node (lf 1812127763) (lf 7822338331541218279556) (lf 132507192107185) (lf 13422649416)) (node (lf 720660063086346376) (lf 123709085573321) (lf 1040497) (lf 720660063086346376)) (node (lf 8412490009117514285188) (lf 53332555767837) (lf 3506533) (lf 8412490009117514285188))) (node (node (lf 9597689991) (lf 450613) (lf 128108608659625) (lf 109962437656616)) (node (lf 46732801122309) (lf 8486466157489772093634) (lf 2023635) (lf 138552827412566)) (node (lf 51129237069845) (lf 14698602707) (lf 3350935) (lf 51129237069845)) (node (lf 22542605918217) (lf 52232909938719) (lf 3408255) (lf 22542605918217))) (node (node (lf 110512261111943) (lf 12685107379) (lf 9150634525732254580904) (lf 125356405981236)) (node (lf 7822230220957683957892) (lf 1044949476249731208) (lf 8121147479) (lf 15435915366)) (node (lf 8191075032088930599054) (lf 120960574849172) (lf 3309875) (lf 8191075032088930599054)) (node (lf 12685025453) (lf 123709958095056) (lf 136349643374616) (lf 12685025453))) (node (node (lf 17043571204103) (lf 1859779) (lf 9298240007368015970476) (lf 138550679928886)) (node (lf 118208171548823) (lf 8707854109071898083468) (lf 2040040) (lf 16912466044)) (node (lf 1351843) (lf 48934106603593) (lf 3473749) (lf 1351843)) (node (lf 132503030849705) (lf 130307766132901) (lf 136350046027806) (lf 132503030849705)))) (node (node (node (lf 9463472261) (lf 103366241058964) (lf 57731273498665) (lf 16107044899)) (node (lf 14161207443) (lf 56630151028807) (lf 1085498367919587536) (lf 13422805064)) (node (lf 87971199107208) (lf 132506252353741) (lf 1024113) (lf 87971199107208)) (node (lf 56628540137479) (lf 123709890977949) (lf 3457383) (lf 56628540137479))) (node (node (lf 11208417415) (lf 450585) (lf 136904835915945) (lf 125355600674856)) (node (lf 99516339626131) (lf 8486466157489704943750) (lf 2056371) (lf 15033262176)) (node (lf 88521223397525) (lf 51133264076869) (lf 3178773) (lf 88521223397525)) (node (lf 792726454291169416) (lf 105785658228184424664121374) (lf 9664708624) (lf 792726454291169416))) (node (node (lf 110512261111941) (lf 139100906021045) (lf 1941739) (lf 136351522422836)) (node (lf 47832447000599) (lf 1794253) (lf 7986667575) (lf 15436071014)) (node (lf 88521357631641) (lf 103366625961301253300994070) (lf 3547567) (lf 88521357631641)) (node (lf 12684992653) (lf 123709823778976) (lf 100066027552796) (lf 12684992653))) (node (node (lf 96217938927759) (lf 55531042054213) (lf 62129856897071) (lf 15033172035)) (node (lf 100615985488019) (lf 7449862223) (lf 16980598971) (lf 100615985488019)) (node (lf 1351717) (lf 48934106505241) (lf 3408215) (lf 1351717)) (node (lf 1466419) (lf 1062977070778040484) (lf 12080021539) (lf 1466419))))) (node (node (node (node (lf 1335429) (lf 12148170899) (lf 108203214755541699262988326) (lf 13422362659)) (node (lf 927837191354310790) (lf 117111747322053) (lf 132507191861423) (lf 16644595832)) (node (lf 7896026205551422750854) (lf 16040845519) (lf 139105000063164) (lf 7896026205551422750854)) (node (lf 125905692598437) (lf 1794139) (lf 3211615) (lf 125905692598437))) (node (node (lf 11074183301) (lf 105015642742935) (lf 62129454227529) (lf 16912769148)) (node (lf 46732801122323) (lf 118211393167559) (lf 974931) (lf 136353669906516)) (node (lf 87421711769747) (lf 1728595) (lf 3162371) (lf 87421711769747)) (node (lf 100616656707719) (lf 123709890863261) (lf 3391859) (lf 100616656707719))) (node (node (lf 40133852209157) (lf 434201) (lf 136904835899593) (lf 138549740404776)) (node (lf 117108257235077) (lf 114912455614661) (lf 8121131109) (lf 15033417824)) (node (lf 1302559) (lf 102762974708232082422267924) (lf 3375389) (lf 1302559)) (node (lf 10994736881380318609442) (lf 123710025097375) (lf 100065759117336) (lf 10994736881380318609442))) (node (node (lf 1155085) (lf 851282596235411612) (lf 110016824881924623630434348) (lf 116560447045686)) (node (lf 47832446984199) (lf 1679437) (lf 16577781943) (lf 1032299)) (node (lf 123705863938193) (lf 122609976533143) (lf 3195211) (lf 123705863938193)) (node (lf 12819243183) (lf 1876069) (lf 136349911810076) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 29140480991253) (lf 8781695141208057757862) (lf 14362632278)) (node (lf 7674638256168252850312) (lf 125907571875973) (lf 7584211025) (lf 123158724870216)) (node (lf 88520954929301) (lf 44535523123217) (lf 14093884496544902529118) (lf 88520954929301)) (node (lf 125906229502117) (lf 9224371956933029675162) (lf 3391845) (lf 125906229502117))) (node (node (lf 2617368583) (lf 1107989974220161174) (lf 66528037642281) (lf 100066832859176)) (node (lf 46732801155093) (lf 127007083520135) (lf 111830139851395718072385586) (lf 15772336214)) (node (lf 837756402579759250) (lf 14430150867) (lf 3252619) (lf 837756402579759250)) (node (lf 8486322024707295297670) (lf 139103053652125) (lf 3219847) (lf 8486322024707295297670))) (node (node (lf 110510650499207) (lf 991273) (lf 136905372803241) (lf 109963242962996)) (node (lf 117110136283269) (lf 936859236700815496) (lf 7852564565) (lf 136354743648356)) (node (lf 88521357615255) (lf 120960574963860) (lf 3522847) (lf 88521357615255)) (node (lf 1532067) (lf 123710025212065) (lf 125354526933016) (lf 1532067))) (node (node (lf 774704907479523460) (lf 1614019) (lf 139104127590605) (lf 126456051843126)) (node (lf 118207768879251) (lf 15906480325) (lf 16712122600) (lf 16107159664)) (node (lf 303139) (lf 1108003719927611542) (lf 3375445) (lf 303139)) (node (lf 12819226767) (lf 107598678076773038304034852) (lf 100066161770526) (lf 12819226767)))) (node (node (node (lf 1089541) (lf 103366241173652) (lf 62129454243941) (lf 15302156388)) (node (lf 10134659219) (lf 8412634141899923931268) (lf 132507057856721) (lf 131954818023496)) (node (lf 720660063086346376) (lf 132505178595529) (lf 1040481) (lf 720660063086346376)) (node (lf 8412526040113556504708) (lf 51132995575837) (lf 3539301) (lf 8412526040113556504708))) (node (node (lf 10134560903) (lf 3691421737) (lf 136905372803303) (lf 116559507521576)) (node (lf 83417800140907063963435012) (lf 7896134315035445444742) (lf 2023603) (lf 14362329174)) (node (lf 1279038238836817932) (lf 14430134419) (lf 3522821) (lf 1279038238836817932)) (node (lf 2751782921) (lf 69825364418639) (lf 3506559) (lf 2751782921))) (node (node (lf 84122371432581) (lf 12685107355) (lf 893035) (lf 126455917625396)) (node (lf 1237015) (lf 12175328519692063703106) (lf 8523800679) (lf 131956831289446)) (node (lf 8191210140627843104918) (lf 1761367) (lf 3506485) (lf 8191210140627843104918)) (node (lf 15906250925) (lf 123709958095008) (lf 10201579544) (lf 15906250925))) (node (node (lf 9961593105863934074886) (lf 1613893) (lf 1957999) (lf 12214845494)) (node (lf 100615582834823) (lf 1695823) (lf 2056315) (lf 100615582834823)) (node (lf 1368227) (lf 66526426882133) (lf 3490133) (lf 1368227)) (node (lf 132503030849681) (lf 128108474179749) (lf 10604232734) (lf 132503030849681)))) (node (node (node (lf 10000343173) (lf 1499191) (lf 62129454243913) (lf 16107462768)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 1085498367919587504) (lf 117661971955796)) (node (lf 87971199090824) (lf 132506252353737) (lf 1024097) (lf 87971199090824)) (node (lf 88858040197222780681601030) (lf 139103053766869) (lf 3506535) (lf 88858040197222780681601030))) (node (node (lf 13355901063) (lf 991287) (lf 128108608430249) (lf 126455112319016)) (node (lf 117110136283283) (lf 1646665) (lf 1859795) (lf 15772418144)) (node (lf 103914654638235) (lf 51132995510293) (lf 3211543) (lf 103914654638235)) (node (lf 1044931881915957412) (lf 123710025195735) (lf 85772107743256) (lf 1044931881915957412))) (node (node (lf 92919001391241) (lf 139100906021021) (lf 1958123) (lf 138550545711156)) (node (lf 47830836371475) (lf 1695939) (lf 16712130791) (lf 16107044971)) (node (lf 123705863954589) (lf 103367511432038939215151126) (lf 3375433) (lf 123705863954589)) (node (lf 15906349229) (lf 1859683) (lf 109961632350236) (lf 15906349229))) (node (node (lf 113811198713999) (lf 46734143692805) (lf 69826438291535) (lf 15033983072)) (node (lf 118209782145171) (lf 14027448519) (lf 2072701) (lf 118209782145171)) (node (lf 55528357437477) (lf 66526426882073) (lf 3424599) (lf 55528357437477)) (node (lf 3691421747) (lf 1044961022799544484) (lf 12080930868) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bde127823f0c5d 0x13602680570029 0x15e11584b70465 0xd7a115c203045d) (w 0x16c00a42338652 0x16c42c7405380a6 0xd8c253835c8df3 0xd8e2d9857a86bb)) (q (w 0x130420644a78abe 0x1ec04546fb896e 0xa5a03dc2e500e2 0xd341a784690052) (w 0x1bf619884fb0a0a 0x4f609e8099025d 0x141437fc4bb069d 0x2e406280148e03))) (q (q (w 0x3ac07880148e07 0xdac25a83708e0b 0xa9e1e182a706d7 0x196c32f84690ca9) (w 0x1c1e258850486e3 0x100a384c1610239 0x3241a7470b87c2 0x1c3427a86a68e1b)) (q (w 0x1c4622984f48e1f 0x1c4e32e864f0c5a 0x1c562bd85b30add 0xd0e194835b0686) (w 0xd1a38bc31f07a9 0x1c6e1ad87198e2a 0x1c7619484c906ee 0x160238fc1610be9)))) (q (q (q (w 0x1992390c59d0b4a 0x1c8e31786730e22 0x15ca392c5b10ae1 0x4ec1a485490b5a) (w 0xa1e143834c8693 0x1c72156c2ad06d5 0x14fc074457389aa 0x14fe22684f481d3)) (q (w 0x55238ec4b7042d 0xc7c1ee415d82ba 0x1ca627086b68e4f 0x1cae31b80c90c59) (w 0x1cb632580c90ccd 0x1a9a397c4e309e5 0x142a398c65d0192 0x32408d473388d2))) (q (q (w 0x198406486aa8e6b 0x154c2c4856a8e6f 0x13c239cc1c705ae 0x69c118473b89c2) (w 0x1cfe27184f08e7b 0x15a3a0c0410381 0x98c2844743834e 0x1d1e26c86f28e8b)) (q (w 0x523a4c4fd03a1 0x142a3a5c6230d0e 0xebe1d7874d88d6 0x155e2bb858b0aad) (w 0x1d3e2c985a50ae9 0x523a8c3ed068e 0x98c10b47538416 0x1d5e0d080568eab))))) (q (q (q (q (w 0x15da3acc5170bad 0x5dc0e045778b16 0x16cc2cc475b82ea 0x8c23afc58d0ebb) (w 0x101a3b0c4b50986 0x13ec1c7475f8ebe 0x1d961d283d48ec7 0x1bcc3b3c5150dd5)) (q (w 0x1dae1d487448ed3 0x139c15787530461 0xbb417242af8352 0xf6c1ee8303071a) (w 0x11b40fc84a4871b 0x1db627482308ea7 0x523aac2030ea9 0x19dc3b7c0f701da))) (q (q (w 0x137c27647718d1a 0x1dd62d5852c8ee7 0x1dde12e826103a1 0xb5c00087750ad1) (w 0x1de610182188eeb 0x1dee2b885b10ac1 0x11bc1fe477d8582 0x97c13281d088df)) (q (w 0x99629a853284bf 0x85c13481d903a1 0x14ce101822b0432 0x156c29ac58b0b05) (w 0x2f605e87548ab7 0x1d523bfc20903a1 0x13741ad40cb8196 0x162c2b247818652)))) (q (q (q (w 0x151629c85448acb 0x176a3c1c27d0681 0x14b400045db8156 0x9f432a452f8a5e) (w 0x9f433247858c9e 0x1dfc11747878cda 0x8523bfc177035a 0x6940e847898406)) (q (w 0x14e629c85588f17 0xb022acc56905ad 0x1bba3c6c27d084e 0x1be42b0478f8a4a) (w 0x1e460ec82168ac3 0x176a2b1c5a50ac5 0x1dec1a345db815e 0x1e4e23883fc8ef7))) (q (q (w 0x149e29485270001 0x14a611e824d0c5d 0x1aaa3cac5170f1d 0x145c32447978a2e) (w 0x1e6e14983fe8f33 0x1e7628f85250dd9 0x17b23cfc02b0029 0x23a2f7c5ef0476)) (q (w 0x18c08f405f80be 0x1e8e06b83608f43 0x1374111855b06c1 0x17e0fd805e8447) (w 0x16322adc51d0d81 0x12a428747a58b66 0xeec1ae44a98806 0x100a287c37d053e)))))) (q (q (q (q (q (w 0x1772255c3610956 0xfd410a47a78156 0x13c425884b70a0e 0x49439c43f589ea) (w 0x10dc27747398246 0x72c136443789be 0x3fc3a547a98392 0x8cc38a83448f57)) (q (w 0x1ebe26783468f5b 0x72c10281950429 0x1ec62d8859a8397 0x1ece01f80410461) (w 0x1e2404b80270e95 0xfaa3dac203042e 0x4e23dbc4070366 0xac0ca47b98246))) (q (q (w 0x129e25382c28f77 0x8623dec0390239 0x1efe062811f0042 0x101a382c1610e0a) (w 0x160c256858b0b3e 0x88e26d83610446 0x1f061d2831b07b9 0x141a3e1c74f07d1)) (q (w 0x16942ce47c588c6 0x15c63d885708b3b 0xca43c28375068d 0xc641ed47b1857e) (w 0xc641e183da8f8f 0xe400f80648f93 0x19608e81190462 0x4623e5c5a50b25)))) (q (q (q (w 0x1323e6c11d003e 0x5a408e81190172 0x1f3e25e8216809b 0xd1c1c880a10a12) (w 0x1f141f747d18682 0x87410b817d097a 0xd5404e879e87df 0x11a4283409d869e)) (q (w 0x1ac414f86968f3f 0xfb43d2857a8f8b 0xf8414f827d06c2 0x1f4e06483508f4b) (w 0x23eac4c10429 0x1ac39c426584ca 0x9b2035c1390276 0x1444379473984a6))) (q (q (w 0x49609287748faf 0x4923bac1910431 0x52c14180750242 0x16342a683ed029a) (w 0xf8417b85b30b5a 0x1b6415e857b0afe 0xb5414d843906ca 0x1a1c371831f059e)) (q (w 0x1acc19486210d0a 0x4d40a54125899e 0x15bc2a683470682 0x15ec2bf85b30b5a) (w 0xca41ba827d06be 0x105416a414b899e 0x52c34c831f024a 0xe8c04e41258d66))))) (q (q (q (q (w 0xeec0928766813b 0x1b3c35386b309b2 0x1dd40be802b013a 0x3ec3b78219002e) (w 0x35c087811101ee 0x5842fa82030d0e 0x5a42dd81650bce 0x8ac0f58230802f)) (q (w 0xd4185409d8406 0x27c24380150076 0xf4c1e7813105ca 0x11a428283a50736) (w 0x46c10c8021032a 0xd60e8816502c2 0x162c2c6859f0f6d 0x10742bd85830b66))) (q (q (w 0x1b409b412587c2 0x15a410082d70246 0x14b42c485ab0aaa 0x1a400d41238a62) (w 0x12bc0918001050a 0x12a40db850d08fe 0x15242d48537080e 0x16942ae859b0b6a)) (q (w 0x164c2cb85b10b5a 0x8ec1f5858f0b22 0x6e26783e1083a 0xfa40e3833d0f71) (w 0x16242a3858d0aa6 0x42cc85310b66 0x6cc0c0817f080e 0xd941ad80df0036)))) (q (q (q (w 0x11ac1728387024a 0xc7c15584a108c6 0xa6c194802d0776 0x6e26783e1083a) (w 0xad422a83190945 0x1b8c0d886cf0036 0x188434286870dca 0x1b6435985150dd6)) (q (w 0x14141e984a08037 0x7bc021801b08d2 0x6ac02b81e703e2 0x28408987030e62) (w 0x13a428a86eb006a 0x12c425a84d309ce 0x7843798017013a 0x6c4130825d03a2))) (q (q (w 0x80c34386e5041a 0x1f5c378823b0ce6 0x5942f381610bea 0x141a00bc1690b76) (w 0x1ea4236822b0962 0x13f404e81d08037 0x11a428380358962 0x80c10a801b032a)) (q (w 0x1bcc37281b10ece 0x5c10b80c5021e 0x8ec339820302c2 0x1aa00bc7d70de2) (w 0xc4418783dd0722 0x151c2af82c5061a 0xeec1ad857b0b66 0x7440f0826b0bea))))))) (q (q (q (q (q (q (w 0x1b94371826104ba 0x1d9a00dc6210d0a 0x141c0ed819508d2 0xca41ba801b042a) (w 0x1b64359829f084a 0x134c27384e90de6 0x1a6403280570962 0x16ec2f380530072)) (q (w 0x2e43818731008a 0x47402680a10186 0x5c3df876f0232 0x8340d887d70de2) (w 0x8ec33982030d0e 0x8ac04e8738802f 0x10e3c882188037 0x41a00bc24f002d))) (q (q (w 0xd92029c0050006 0x145433840658a6a 0x41e0ca844100d7 0x1992089c2190086) (w 0x1104226866d0296 0x30c39685dd00d6 0x17bc1dd80530226 0x198c33486770e0a)) (q (w 0x8340d880d70476 0x134c25b873b09ea 0x44e00b84f109c6 0x8640218021020d) (w 0x1dec16141078236 0xa7c1ba804b0247 0x19b43328787099e 0xca420a8441089a)))) (q (q (q (w 0x41c050872d00d6 0x19dc337804d0b72 0x44c11d86630cd2 0x13c425b84df09c6) (w 0x6c400b84f50e76 0x8ec3394017841a 0xf84203404b849e 0x14cc00d404d853e)) (q (w 0x1ae1018217013a 0x1a62026c4db0099 0xf4116410786fa 0x8ec39f85c6807b) (w 0x5c127824d0baa 0x44e1ba8232802f 0x8ec311873f0c05 0xd3a00bc017049e))) (q (q (w 0xca43d641258746 0x4de14f835a8263 0x5c0d5c2450cb9 0x153a0d9c73f049e) (w 0x8ec32541b78aba 0x5e12280170366 0x1bba0d9c4d50e8d 0x8620e3c5130a42)) (q (w 0x130c23684690f76 0xe8c38683550e02 0xfe423941eb8192 0x130c17782190086) (w 0xe8c38683550e02 0x117438041f18192 0x7ac06483a303e2 0x1a6c13e86d083d7))))) (q (q (q (q (w 0x80613882bc83e3 0xf92155c2710571 0x9c415b42b584ea 0xae61398338856f) (w 0xa5214cc26f0531 0x9bc14b429584de 0x6be0bb81ae852f 0x11ca15dc2710575)) (q (w 0x117423a42bd88ba 0x6560ba8194859f 0x65a0c9c1750325 0x138c115419782ea) (w 0xc4627084ec861f 0x67a19cc45708cd 0x1164240419f82e2 0xd963158770867b))) (q (q (w 0x143a026c41b0099 0x9bc1c6438781b6 0xf3e273877e871b 0x1bf20e5c1cf0395) (w 0x9c415743d385c6 0xf9626b84a8855f 0x1ea1fcc09d0a65 0x136c3d2407b801e)) (q (w 0x11562988000883b 0xb5a000c52b0001 0x15ac16b445d8ace 0xb5e2b682d688cf) (w 0x11ce2d885a7095d 0x223ac55d0a95 0x16bc22e40018b5e 0x12062c4853a88bb)))) (q (q (q (w 0x119a22ac58908a9 0xb7c00a44678b12 0x9ce139801485bf 0x52137c26f0029) (w 0x9d400a427184e2 0xb6e16d801484eb 0x52171c2e30029 0x19e400a44a98c66)) (q (w 0x143e3448014895f 0x52295c68d0029 0x19ec00a452d8d06 0x5633f80148a63) (w 0xb92009c01305c9 0x2417245338c0a 0x3e00782e48013 0xad2172c61b0a65))) (q (q (w 0x5ec13a42b582f6 0x12a62fd84a884eb 0x143a257c60b095d 0x18ac295450f8c4e) (w 0x14b630f852c8a57 0x52298c60f0a61 0xf3c02b40158c26 0xf4e16e83d2879f)) (q (w 0x107203dc00300f5 0x840ca441d8836 0x1d2a299c2190086 0x1b94004800f0026) (w 0x14ee37c83ea8a6f 0x151e07b80ed0e95 0x10460d484e70821 0x152615e81df0a11)))))) (q (q (q (q (q (w 0xb4e18f845105a5 0x152e327829f0cad 0x119e1dc83b508cd 0x1536369827d0d39) (w 0x80c2a7c1890431 0x1a7421486d28aa7 0x157628986f48aab 0x1524282455f8a36)) (q (w 0x159e18c83d48a93 0x15a607b80ed0951 0x814013c0270429 0x76c15e41cb8396) (w 0x141c284821505e6 0x1d22179c4b1096e 0x75e285850903ae 0x72e10281cb042d))) (q (q (w 0x1c22b5c4fd0a11 0xeac14342f185e2 0x28e0518454850f 0x1ba4004800f0a55) (w 0xf8423c84028757 0x40e08182ac8adb 0xce2156c1050f55 0x7b43bb43398b42)) (q (w 0x101a0f6c17708be 0xfa2018c0310066 0x118c282403387c2 0x115c22d83e888bf) (w 0x12140d6840c8af7 0x240078530835b 0x22a2bfc6af0026 0x145c3794087810e)))) (q (q (q (w 0xb0a2c4c5230b07 0x13ec29b42818502 0x163e1d785368b17 0xd3c1a882ed052d) (w 0x164e27e85068b23 0x7443bb846d0a0d 0x168628b86768b33 0xeaa2d2c009052d)) (q (w 0x15ea1d5c6e90026 0x98c1d7457b8df2 0x5e40ba8214875f 0x16a637c83e88b4f) (w 0x1b84009800f0a59 0x16b605f82708b57 0xd4215ac4610569 0x9c10b4461817e))) (q (q (w 0x16be28b86b6804f 0x16c62ca85770681 0xada2d9c4c90261 0xd9e01f830306ce) (w 0x234047801d00e1 0x2360618216803b 0x23e1e3831507b5 0x55c0aa81ef0109)) (q (w 0x190a042c2e10782 0x145432445b58a2a 0x177629f85b98c86 0x16e02d80c5023d) (w 0x177637b85dd0c89 0x1cfc32285130c91 0x180e28886488bdf 0x1772302c5130c89))))) (q (q (q (q (w 0x71c32245dd8bde 0x76c0ca83f508d2 0x274136822e83b7 0xfd610184b109fa) (w 0x43c1fa81db0a0d 0x80c10b8789004e 0x13640a541db82c2 0x1dd431c863d0776)) (q (w 0x35c087856901f6 0x138c302410f8406 0x1924087809d0bdf 0x76c3bb81eb0c6e) (w 0x5840b285ed0bb2 0x1312087c5fb0c82 0xe6c1f881db8572 0x141c28480b90396))) (q (q (w 0x6c035826d0f12 0x17ec320809d045e 0xcec2f783f50406 0x6e3248357028e) (w 0x12a20a3c72b0231 0x1efc08e80b90072 0x1904274823100d6 0x8c201cc2030bf6)) (q (w 0x12a43de82030bde 0x72e08780b9018a 0x17b40e585ef07f1 0x19242fd86410036) (w 0x43c0a380390c72 0x6e2ee8635041a 0x43c00d87bf0ad1 0x6e2ee86350406)))) (q (q (q (w 0x141201cc3a306a9 0x924322410f88d2 0x6e00d862d0e7e 0x16d20a3c4410c85) (w 0x72e1ee8505092e 0x1d741b082210099 0x133c1a0856f06c6 0x16e4220863d04fa)) (q (w 0xdd414f81cb0722 0x18e431f86370652 0x7ac25884d30c92 0x13c427a873b09be) (w 0x1bdc11a86450c5a 0x18bc2ee86350bf6 0x51c31e41cb8036 0x3941dd814b0a2a))) (q (q (w 0x134c32486390c6e 0x13c427a873b03d6 0x1bdc11a86450c5a 0x5840b285ed0bb2) (w 0x17ec00d862f0396 0x191a00dc5dd0c6a 0xada00dc01b0c06 0x3ec1b6414785fe)) (q (w 0x11ec14e84028397 0x6c3cc863a8443 0xac1fb81948037 0x44e1b1811284db) (w 0xff214ec4cf0f05 0x110427742b987c6 0x138c01e830e87e3 0x1d74026403d8406)))))))) (q (q (q (q (q (q (q (w 0xd743908402861f 0x11a438383f087eb 0x11ee197834c87f3 0x1d42021c04304d9) (w 0xf8420d826d84fa 0xa2c1a644a9899e 0xd8c3ae84aa89a7 0x15a61d1850a8957)) (q (w 0xd1a2dcc31f0949 0x42c1b045d98f86 0x15d41b185630586 0x42e19483470ade) (w 0x944322873f0a51 0xf6a00dc01b0b86 0x1c641b043db863e 0xd34014834e8b87))) (q (q (w 0x17b622384ec8bbb 0x1a2a2f7c16507ad 0xc8c1ec46038a26 0x182e154840a8c0b) (w 0xd42309c0630235 0x145c345461b8516 0xc0c1b746278cfa 0x13841b6462f86da)) (q (w 0xd3c17683508c67 0x2460fd80908c6f 0x18e61b4803f06d9 0x18e2158c2b106d5) (w 0xff231cc4e1065e 0x137c278463d88d2 0x190622084f48c7f 0x40a321c13f0a11)))) (q (q (q (w 0xcdc04f4103878a 0x27e07780b9040e 0xac22c9c4690b25 0xffa158c3c301f2) (w 0xefc3b1466387c6 0x19ee0b083c88cf3 0xb3a33ec5150d15 0x113c27642cf83be)) (q (w 0x113c33e86808cff 0x1a1400b863109ea 0x113418846038c06 0x14ce03185328c63) (w 0x1cca301c6030c4d 0x121c24f462784c6 0x1a0619a836c8cfb 0x702341c31f05a9))) (q (q (w 0xe4422f46878352 0x83c239445f87d2 0x1a3622684f28d13 0x8c2357c3a30699) (w 0x32410c46d18352 0x8c014811a8def 0x1bf620a84f48047 0x1c0e0c580b90431)) (q (w 0x46a382c0630239 0x62c3bc45338a66 0x1cae28e86a88e33 0x3c0048013095d) (w 0x81410a44af8d46 0x7d424f46a38316 0x127e285825f090a 0x6960d281f50385))))) (q (q (q (q (w 0xa62396c4e70459 0xb0a1a5c0290696 0x1cc6026829f036a 0x7640c9c02b0325) (w 0x67a0ecc3fd07f6 0x78e201840703c6 0x8823a3c3e30821 0x2d41324221883e)) (q (w 0xcd433c40a7814e 0x96409946798736 0xc5418d800e8267 0x1d8e12981d08e93) (w 0x16ae37080090b55 0xdaa099c13302a9 0x10d43a3415581f6 0x1dbe1d986288e8f))) (q (q (w 0xd7220ec3290839 0xd7614f804d0e42 0x114c21e86070c32 0x145430e477182e2) (w 0x1dfe0ea81bc8ef7 0x189631285110c51 0x5c426d829f080d 0x33c2a7440782e6)) (q (w 0x1cf6082873c8a9f 0x5cc0b7827d07d9 0x1e0e289862882df 0x18822a9c0c50aa5) (w 0x7c0e047918a26 0x1e0c31047998312 0x18823d2c73f0f07 0x1eae31485130e76)))) (q (q (q (w 0x11e4303844d0c39 0x5cc0b88405080e 0x133c0b74173882a 0x7ac30a86070c12) (w 0x5b42278441089a 0x166c37c877b082a 0x137c314861902e6 0x183426e84f109ea)) (q (w 0x1e0c3d286010f56 0x1e9411e860082db 0xd720b6c16d0b82 0x137c31486190766) (w 0x1dbc3b8416f82e2 0x13d20b7c16f09de 0x5bc30a81738892 0xe0c3d2860101ba))) (q (q (w 0x18320f5c16d0c22 0x181a0f5c1eb0e76 0x1cd20f5c1eb0e22 0x1e341628609008a) (w 0xc4c06b859f0aca 0xdec0b7804d053e 0x181c30a86190c3a 0x114c224843d089e)) (q (w 0x5b43088171082a 0x7ac2e0873b0c1a 0x63c3c9416f89ea 0x1e9411d860082e3) (w 0x18420b7c16f0bf2 0x5bc310816d0a46 0x5be04c825a82db 0x18920c7c2ef0529)))))) (q (q (q (q (q (w 0x12dc37b416d82da 0x14408a41eb89e6 0x8d42fe42c581ee 0x1d3c14e416d82da) (w 0x1cfc0b686008627 0x45e031811682db 0x11ca180c30107b9 0x5b43c8437b89f2)) (q (w 0x113c188416d8c52 0x101601582948707 0x101e235831d0949 0x18ca1a5c2ed0695) (w 0x13a439e4479865e 0x69621d81a489f3 0x15b21cfc39f07a5 0xdd420e43d3882e))) (q (q (w 0x15b626a85b2883b 0x127a255c4db0955 0xdf4085449f8876 0x103c25984128217) (w 0x93e127801a881f 0xf4a209c2070e05 0x133c20e43d389ae 0x15b61bb856c883b)) (q (w 0x15632280550e95 0x28e0b680a90145 0x1d12054c3a90c4d 0x3361d680cd0dfe) (w 0x1d121d6c689068d 0x13121d0c4fb0742 0x15c402644c5856a 0x1f2c39883ec8b67)))) (q (q (q (w 0x15bc2ba875d0ac6 0xf841ba8329053a 0xbbc28545c1899e 0x1f4c02186f68bf3) (w 0x32427884b5096e 0xff417684048087 0xfe623483f907f6 0xdf419680d906c1)) (q (w 0x1cba06cc4db053e 0xfdc14b432d889e 0x1b621fbc6370056 0x100a2fec4d509b6) (w 0x18061f08403853e 0x181e23682610a15 0x182602881a70381 0x183607c80ef0a55))) (q (q (w 0x352308c42b0c91 0xef206ac00b0006 0xd821dec45d0b0e 0x16b222ec4db053e) (w 0x14f405b4587819e 0x46205bc16d0a4e 0xd4a08cc0ef0172 0x68c0de453d852e)) (q (w 0xc0618083d68347 0x37407080e7016d 0xc741d383d88b5b 0x186610182168c2b) (w 0x5140f781dd0ec5 0x50e0ab815d0286 0x51600b87050035 0x55e2a484710a09))))) (q (q (q (q (w 0x20aec16d0a4d 0x5b4132400182da 0x7be0b6852e83bb 0x29a132c16d08a9) (w 0x69c0e140a782da 0x91400d416d80a2 0x9942a8819e88ab 0x1b5a018c0930062)) (q (w 0x113c21e84530f8a 0x6a421a840c8127 0x6840e8426587c6 0x12c425e84fd0462) (w 0x14be39786768a4f 0x1b72136c3e104d9 0x1e3c36344df89be 0x145428b86c08c3b))) (q (q (w 0x77416b461d8c3a 0xbb617685f88c43 0x17e60e18021037d 0x1a9a312c4bd0a09) (w 0x1e2a1c0c3850702 0x3a21c2c40f02ee 0x73413340018002 0x3143ba40e98392)) (q (w 0x9e613c86208393 0xd52313c4e70da1 0xd4a063c28d018e 0x139c1324355819e) (w 0x18a601d82b684cb 0x13d2319c0fb0461 0x64c1fd4689888e 0x30408a419387fa)))) (q (q (q (w 0x1b4600b801a8183 0x156237bc5130dd1 0x7bc05b8393072e 0x1bfe28b86e8816f) (w 0x1aba21ec43d0ee5 0xcbc2ee4703865e 0x1d841b647318746 0x1cd628986e486db)) (q (w 0x1cf603180f30e11 0x1b923a2c0f300ad 0x1802372c6f709ea 0x1afa246c78d091a) (w 0x1b8235fc6d10dfe 0x1b9435f844f0a2a 0x12dc10a46bf8dd2 0x1ba435f87348dc3))) (q (q (w 0x10602082aa8d7f 0x1172372c4250b81 0x158416046e986c6 0x1140e1456187d2) (w 0x9ee13d85608def 0x30237fc03f056d 0x5f40de40c180b2 0x146c37a47358332)) (q (w 0x1d8e28986608ec3 0x1dbe23484430949 0x1b9a3b8c0c30ea9 0x1dc433b47738a26) (w 0x1afc01a47758bd6 0xe4c1cb8620806b 0xea42ef40b18162 0xea42f145df8d1e))))))) (q (q (q (q (q (q (w 0x148c36345e38d7a 0x18ac01a86768ef7 0x1e0e0e38607021e 0xfea3c5c3050939) (w 0x294058478d8972 0x74635f81d0814b 0xe3203dc6bf00f5 0x1afc1e7438d8d7e)) (q (w 0x97e35f825e879f 0x1aa3bbc6bf0eed 0x1afc004406b8d7e 0x75e35f81d68013) (w 0x4a007c6bf001d 0x1afc2cc40138d7e 0x169635f85a48b33 0x1d2224fc6bf093d))) (q (q (w 0x1afc0a147498d7e 0xe1635f83848287 0x15a293c6bf0a4d 0x6c412746bf8202) (w 0x198412585d6849f 0xbec17c82c08497 0x1c5638a845c85f3 0x1e3e03184510d05)) (q (w 0xb4c08d829b0f45 0xd2c1ea479180c6 0x1a0e228831f0d06 0x3c4040813302b1) (w 0x192c05785c68103 0x198e21a86628267 0x1e8e2e680af0ca5 0x175a3d2c06305a5)))) (q (q (q (w 0x11a420047ab84a2 0x8fc2e34401888a 0x1d542f547ad84a2 0xd823aac0a10156) (w 0x93c32442a18542 0x1ee603187088f6f 0x5e60bc81750431 0x7ba3ddc23f0ced)) (q (w 0xe2c2ac83bd0242 0x5a419180908243 0xd04299854c8123 0x15343c881c68717) (w 0x15d41b187cb07da 0x1b4c1f0838b0ade 0xca410c871902fa 0x1b1c1bb84d50992))) (q (q (w 0xe2e10186270dba 0xee41b080950001 0x1a4036812105f6 0x4ec03380910b7a) (w 0x14423a83630272 0x15e42b781c7005a 0x28405c83450a56 0x1dd436383650716)) (q (w 0x87c29187b70aa6 0x1eac08486030f76 0xddc26a84c90652 0x2bc32d40018abe) (w 0x2cc2e240678ba6 0x173a034c5db0b7e 0x1982048c655015e 0x600080958492))))) (q (q (q (q (w 0x146c3624121879a 0x4ee0c586628273 0x4d407180750291 0x3dc3a14075814a) (w 0x7d40fc81d0826b 0xa8607182a08293 0x7421e6c18b0f11 0x1b72134c26b04d2)) (q (w 0xd8422e829b0e8e 0x9fc2a681ef01be 0xddc15082bf0d16 0x1a720f7c32909aa) (w 0x28405286130542 0x1a2c1bb84d50652 0x18c34186128543 0x100c2b8834688eb))) (q (q (w 0xcf423a869d0a9a 0x1ddc36981e107c2 0x181c2938509021e 0xca41508521038e) (w 0xec41bb84d50992 0x189c36e862b0722 0x1924101855306ca 0x168c1dc8677049e)) (q (w 0x1b1c0b085f708ce 0x1bd43ba83970242 0x1a2c00087ab0a36 0x43c23a854c867b) (w 0x181c03a8527068e 0x15f40db8725038e 0x16f41dc833d0b0a 0xca40b081690bee)))) (q (q (q (w 0xe441d883770992 0x1b1c000862b0d16 0x154c1b287750242 0x192428d86f50cee) (w 0xd1a03ac7ab049e 0xa7c0f7830d0efa 0xa840a2869d07b2 0x13241948559077a)) (q (w 0xe241c883b106ee 0xe5c09086c70d16 0x189c36e80010eea 0x146c37a855306ca) (w 0x93c32482030f56 0x1dda0f7c0750cee 0x6641e6874504d6 0x18ac38584090da6))) (q (q (w 0x1a742a682f884d7 0x167c2b281450f06 0xbf41dc85f704d6 0x1b1c1bb84d505f6) (w 0x154c1b286270dba 0x19dc12786490406 0xb04087854c84d7 0x181c14f830d0a4e)) (q (w 0x5140e3869d07b2 0x9ac0f785810ac6 0xd9431386dd00ea 0xec41bb82030aa6) (w 0x1eac33b862b0722 0x93c324851b0dea 0x25409086c70002 0x1d612185d68003)))))) (q (q (q (q (q (w 0x48634e829b0f49 0x1daa000c23f0001 0x236131808d097a 0x50a0a2c7a70b8d) (w 0x11442514127824e 0x82c31341ef863e 0x9ae1ca85ea8487 0xe2a150c2030c4d)) (q (w 0x154c1b280a10a46 0x1eac12786490cee 0x4dc34e42c1847e 0xfb42c6861306c6) (w 0x1b741f082c1067e 0x1b4c1b2817d0542 0x80c38c85530432 0xca4050823f0cee))) (q (q (w 0x41bb84d50992 0xb0612786490f56 0x1b741ad829f0241 0x15bc0e382a106c6) (w 0x15b41a286c701ae 0x135426483290a46 0x19243d5800106ee 0x8fc33b82c1049e)) (q (w 0xbee2a983648243 0xbf633b824f0c92 0x14641ca87750de9 0xa6c3d281c6867b) (w 0xddc26a832906b6 0x1b1c12786490d3a 0x43d5823f067a 0x1e3c0e3433f8242)))) (q (q (q (w 0x15f4392834704ee 0x1324194869d067e 0xb04127864906ee 0x8fc090833d0d8e) (w 0x10040e341218f56 0x9dc2a6818b0abe 0x48415f829f0ae6 0x19dc17e82a10dba)) (q (w 0x192400082c1047e 0x1042000c7ab049e 0x10fc090c6270982 0x60008094849f) (w 0x1afa160c46307d5 0x9a43ab42fd834e 0x1bda19ec2610eee 0xcfe08681a103ea))) (q (q (w 0xd9602880f10229 0x9e2093c0eb024d 0x9a43a2427984fe 0x1ddc0f381bc84ff) (w 0xe2618c83d886ef 0xe2e14f84a706b5 0x1e32090c43b0241 0xe56087844508d2)) (q (w 0x45a127c2af049d 0x144c000411782ca 0x3f43a540018ee6 0x1c8402640fd8202) (w 0x2ac2ea410188ba 0x2ac2e642af8bce 0x1dfc37043bd8bc2 0x84c1bb4401830a))))) (q (q (q (q (w 0xa0c036834886ef 0x18a40e1406d872e 0x19542d987b08507 0x15404b80568693) (w 0x1e640df81c103ce 0x62c38c81b10896 0x112439740558342 0x1543bb44098da6)) (q (w 0x1bc43678699079a 0x61c3c940558c46 0x3ac078874a88cf 0x5f4050875081d7) (w 0x1032078c215042e 0xe7429b440d890a 0x11440fa81c4873b 0x58402d80ea88eb))) (q (q (w 0x163a02dc6990baa 0x1d32075c4fb078e 0xf0403e85370eee 0x1814191805f078e) (w 0x16c3dc405f8c46 0xf1c29b405b8d32 0x1dac07583d680fb 0x3ae0af86f104c6)) (q (w 0x1b6420e87350201 0x129e0fa8329034a 0x12141c281470945 0x5f40dd841d0db2) (w 0x1d2c10380b90432 0x7d4253805900a2 0x188c1ab877704ba 0xf1c1c441478d32)))) (q (q (q (w 0x13ec2358537097b 0x181c0a385090a16 0x1d2a260c1610e4e 0x2e406282130346) (w 0x4ac04241a3822a 0x14dc0dd8406810b 0x81c05c80850432 0x68c02c80510e96)) (q (w 0x584311877703ea 0x11ac29b40858de2 0x214284850b09f6 0x2160b086f1097a) (w 0x51c10281b90429 0x1d4c1c284a3081e 0xa6c36c843b0906 0x15bc1b1836108ba))) (q (q (w 0xc641ed8699053a 0xe6c1d28537078e 0x68e0b083290982 0x21202dc10900b5) (w 0x17e0b086f100be 0x7d4042c4870941 0x1d2a0dcc7770a06 0x20605c80c50102)) (q (w 0xf1c18c81b907de 0x17c1cd83a50a6e 0x1bc40b0808d0c46 0x7bc0f681c2811b) (w 0x51c0fa806308a2 0xa720a3c6230eee 0x1d2a1edc3290e2a 0xd961b2811500b2))))))))) (q (q (q (q (q (q (q (q (w 0x1326234844507f9 0x742238c47103a1 0x11443a044d58f26 0x1bca28cc0630f4a) (w 0xb741e445338a2a 0xc7c1ea82990606 0xa622acc78f0f4a 0x15663c78559074a)) (q (w 0x1ddc35187d509a9 0x13560e081c503ca 0x15b60c580630896 0x14ba2b9c44f09e9) (w 0x19ec1ea452f889e 0xb6416e82eb07ba 0x1c222c7c5490a0a 0xb0c06b85f3008a))) (q (q (w 0x9f414f845d07a6 0x1d3c3e845a38652 0x2da1f7c4cf07de 0xb0c14e82f90032) (w 0xd8c2b285770f02 0x384073858d0b2a 0xa7c136841d07da 0x9f4267832907c2)) (q (w 0x133c2d883ec8033 0x62c3ad84d4816f 0x11be237829485f3 0x1a742b985150d2d) (w 0x15de26785d889ab 0x12c43b581450215 0x171c13e84cf0cfe 0x10f4337829f09b6)))) (q (q (q (w 0x16c613183ee8217 0x12320a2c0a1028a 0x15bc2ba875d0ac6 0x19c40a28577068e) (w 0x136c1f0829f0216 0x133c194843d0cde 0x98c3e7410b84fa 0xa40c741458ed6)) (q (w 0x12dc10c83ff07fa 0x67411140298966 0x6140e8418f854a 0x67610b821d040a) (w 0x8161fe8289059d 0xd02111c7c30681 0xf4c1c884cf0ae2 0x196c2c786550f0a))) (q (q (w 0x15cc25886610892 0xca41ab84f109ea 0x1c4421e854b0cae 0x133c22f8340854b) (w 0x14dc24381ee859f 0x13ec235814903a2 0x188c284850b09fa 0xd06228831f0ea6)) (q (w 0xa52075c3a901d5 0xfec1fe82e9031a 0xba622485050972 0x14d42ce85b707c9) (w 0xedc23f835b0b02 0x9e42bb42a38546 0x37c07186990162 0xa641f081470f1e))))) (q (q (q (q (w 0x43c231846b0d9e 0x17d401a85090a0a 0xa8c375805f0c0e 0x17f436c86f30a2a) (w 0x179c2a383930542 0x1f5c37887710aa6 0x188c194833b0722 0x43eb40b18002)) (q (w 0xf8413e80b684f3 0x1c6410c86cf02fa 0x9f41a140b78406 0x17d41e683bb0d9e) (w 0x8c4200827f06ee 0x1d2c09a81a700a2 0xa7c05b80a10172 0x1b6410186230652))) (q (q (w 0x42a985470542 0x16c1f38558816f 0x1bac05b80550d32 0x154c0d986f30a2a) (w 0x1b0c05882790de2 0xd5c19d86730baa 0x1bba058c6030002 0x144428e8677065a)) (q (w 0x4d628e85d2816f 0x1cfc14cc5730ce1 0xdde39f86768687 0x2c41a183938a2a) (w 0x35c01b84a68163 0xd4367869903a2 0x2a43a5834109fa 0x32c05e82630ed6)))) (q (q (q (w 0x1502054c6070c46 0x10ec08686d90dd2 0x2f60de81bf008a 0x1b641ef84e70819) (w 0x129c13687510376 0x5f40c586cf04fa 0x1ddc0a481a1017a 0x4311832904ba)) (q (w 0x34c04b80348197 0x80c30c80270a12 0x36c19e85f484db 0x1b3a1a1c62301ae) (w 0x32c05e84cf0316 0x68412e81490652 0x41a186230eee 0xf8429d8542817b))) (q (q (w 0x11423186d9021a 0x70c2dc848502fa 0x133c22881ef037e 0xd0c05e80550d32) (w 0x9743bb81490342 0x181c05482af04da 0x42419d85150dd6 0x1bcc00086f10c46)) (q (w 0xf8416040558002 0x15d436c85070f96 0x25c1a282a1006a 0x5f40c280d3099e) (w 0x18643c480270d9e 0x80c311833b079a 0xc640dc40a9855e 0x2a43798767017b)))))) (q (q (q (q (q (w 0xea41cd83a50a6e 0x9e437880550722 0xca433986230d86 0x2dc02ac1090002) (w 0x2de29786708153 0x27405580d70b85 0x3c413187770bca 0x1b3426783e104fa)) (q (w 0x187c36b80930d2e 0xd5c26c85150dda 0x80c196843d0652 0x1cbc229844909c6) (w 0x32e13186f48127 0xf84065854d01e1 0x1124101843d0dba 0x32e267872f08a6))) (q (q (w 0x122c2b7875d0e15 0xf840558577068e 0x7c42f4829f09b6 0x133c194869b0db6) (w 0x1d74245860081e3 0xf842b785770373 0x1a742a6834709b6 0x133c19487550dba)) (q (w 0xca437780cb01e2 0x114c21e8449065a 0x24e04984090e5e 0x11240c5802909e5) (w 0x1994085866d0197 0x24c33586750e22 0x2c408480550152 0x15643b440558676)))) (q (q (q (w 0x1f5c37885530ada 0x1754361869900b6 0x1c8a049c6730c46 0xdd404984f109c6) (w 0xd5c19d805506f2 0x160a02ac1b10002 0xcb43ca40938002 0x145c05b40a98126)) (q (w 0x24c05480b18a4a 0x14042d4405580aa 0x13041c881a28153 0x3c61308146816f) (w 0x8cc2be87250fa2 0xca405b85f50776 0xe4418940b7899e 0x3942fa805f011a))) (q (q (w 0x133c13e80b701ae 0x437884dd0652 0x1640288274811b 0x104c22282f90992) (w 0x234379410b8316 0x4378810b0d9e 0x51e11e85d4811b 0x2360008699011a)) (q (w 0x3c41a0834b07dd 0x9dc36785f501ca 0xca43c7810b00b6 0xd02078c2bf0002) (w 0x68e37882630752 0x1b0c04680f1028d 0x8a046c0010de2 0x16c029c55900a6))))) (q (q (q (q (w 0x175434c878f0216 0xcec046837906ea 0x1bc4361821f06ae 0x9e400087690002) (w 0xe9c1ce408d80aa 0x7c606185b081e3 0x232136c1f50945 0x1bb2046c0010b06)) (q (w 0x9e628885150ae6 0x113c377851d0de9 0x9e613c82c189ea 0x232054c0a90af9) (w 0x158c2d143138ae6 0x15bc2ba83630eba 0xe441ed829d01ca 0xdd4224858f0d9a))) (q (q (w 0x13c434b84f50962 0xc4c30e86d70e22 0x9e421e832906ae 0xcb628a8055011a) (w 0xcb42b9823d0ba5 0xcb602a808d0a2a 0xa7411181b90add 0xf841ba858f0722)) (q (w 0x153434e84b1099e 0xd5c27886dd0da6 0x1124229861d0652 0x6e621e86ef09ea) (w 0x9e40dc823d0bad 0x154196831309ba 0x147c37a4055811a 0xf6c054845c8373)))) (q (q (q (w 0x15cc32e40a987c2 0x1982111c0550002 0xa7632982798a2e 0x88c32d85150cc1) (w 0x1c941d6405580aa 0xca422e841d0afa 0xf8413e837509a2 0xd1c10783ec8447)) (q (w 0x134439286f908e6 0x5b42fc874a841f 0x9fc31381f90416 0x5b60d4862301e6) (w 0x1bec18281490505 0x6a431381210412 0xb5417f820084ff 0x49c1b2428385a2))) (q (q (w 0xc6c29b41278c46 0x1a1c14142d1862a 0x151c07b818d051e 0x179a141c0630896) (w 0x45e05080b3022e 0x1b6217fc4b307fd 0xc4e0cc81a9009a 0x6ba196c7b304e1)) (q (w 0x10d434341af83ca 0xd2e105874a83cb 0x41b2c5110de1 0x1e3a1cec0010de6) (w 0xe3618f87a5071a 0xf6409483190a6d 0x59430a86230286 0x50e18e83dc8253))))))) (q (q (q (q (q (q (w 0xe721d3c7d70de1 0x144433b439d8ae6 0x144428e86ee875b 0x1bd21e9c39d076f) (w 0xf4c1edc6ed0a2a 0x145c0dc439d873a 0x5dc0df43d38d8a 0x1c44348417782ea)) (q (w 0xd2c313417382e6 0x9dc38d40c18182 0x1d1c36c434b8536 0xd861b0845d0536) (w 0xeec2fa80f3024d 0x5941d483b10de6 0x17d41dd86f2824f 0x1b6421d816d07bf))) (q (q (w 0xd1c2b7836308ba 0xf96194869904fa 0xf961f2873d07bd 0x13443a884ad0421) (w 0x179c1d485ee8803 0x17541ce80550166 0x436183b10813 0xe6c1d28536881b)) (q (w 0x10d600085328827 0x15426883e50ed1 0x103400086c30baa 0x117e11a867287cb) (w 0xf96000805507ca 0x3942fa81290ed1 0x179c1d481270ce6 0xec400080a10166)))) (q (q (q (w 0x155c200412781ae 0x7741428183068e 0xee407180df05ae 0x16ec2fa806d076a) (w 0x5940b481610bce 0x434284d10652 0x149c129850680db 0x7040fc81490932)) (q (w 0x1bac200817d037a 0xb0c21a8057008a 0x14e43ae85630626 0xd1c2bc856f0aea) (w 0xca4382869904fa 0xd6406b862309a2 0x42ea86c3024e 0x23c1cd853680af))) (q (q (w 0x37e34c87c107ae 0x49c036805708bd 0xe7402a86c307ca 0x1bca02bc0010baa) (w 0x15e00080570766 0x1b600084090d85 0x114060838b0db1 0x17e424a840e808b)) (q (w 0x10ec24f854706ce 0x88a060c6230182 0xf8414f83f50a1a 0x145437580c10db2) (w 0xb143d086990626 0x16042ce82350ce6 0x2840d986f30466 0x179c0b2839d0752))))) (q (q (q (q (w 0x436180550166 0x402b85d500da 0x38e3c7876680db 0xd1c13b827d0d32) (w 0x1bcc119857d0e4a 0x134400083290366 0x1f0434c412780aa 0x10fc34341838d86)) (q (w 0x1754036812683bb 0x1b600086c300ae 0x11616280450229 0x1e0416b837b0af9) (w 0x1b641f0829f0546 0x14dc173846b093e 0x1bac25e81290782 0x39c2fa80a70a2a))) (q (q (w 0x11433981ff01ca 0x134419481b30de6 0x28402b86230d0a 0x179c0b2839d0752) (w 0x45c34c827d0166 0x1754361806d01ae 0x1d9a053c00100aa 0xa6c14f86d90242)) (q (w 0xd1c2b7836306b6 0x1bcc0d9832904fa 0xa6c3d28766822b 0xd1c2b7836306b6) (w 0x6cc02a84d10652 0x38a090c0010de6 0x45434c812104ee 0x1bcc06b805509a2)))) (q (q (q (w 0xf0429b40e38002 0x38c22f408f811e 0x1b0c02b85d500aa 0x24c053806d0002) (w 0x19cc07983de80af 0xe543b3406d846a 0x29e13b83910127 0x15f43928347068a)) (q (w 0xca40d986f306c2 0x19cc38286990002 0x5841ef40e38002 0x175402a84d101c6) (w 0xe7400080570d9e 0x154206806d046a 0x1b600086c30baa 0x12f4087831d0b15))) (q (q (w 0x1bcc36783d90ece 0xc240ac40e38002 0xc643a9849d04d2 0x1d9c090c44508d2) (w 0x38c1cd83a50a6e 0x188c37983bb0bea 0x38e00083b10d9e 0x1bcc07183bb0e3d)) (q (w 0x38e06b80010ce6 0x1b0c2ea816101bd 0x1b411a80e281bf 0xe7402b85d500aa) (w 0x1322036c0010d86 0x47a071c10f0972 0x47e00085d50142 0x4c41c880e30ed1)))))) (q (q (q (q (q (w 0x47c0b285e6824f 0x7942fe81270166 0x13442a38059031a 0x42ea86730d86) (w 0x24e13b8092823f 0x29e09880a7068d 0xea40b280930089 0x2cc08b85e70d32)) (q (w 0x433983290142 0x15f439280a709b2 0x134419484d90466 0x1b0c08f86f30002) (w 0x149a022c0010baa 0x11a428280e3030e 0xd6c14f86988127 0x120c1b187a50db2))) (q (q (w 0xd1424e856f060a 0x179c29b80b30632 0xe441d4839b074a 0x1d9c22284690126) (w 0x188c268832909b2 0x11406b86f30002 0x436185d50ce6 0x37c0c1808e808b)) (q (w 0x1b0c2ea81610d32 0x1b411a8044811f 0xe7402b86cf00aa 0x437985170002) (w 0xf040a18536808b 0x1f1a02bc3d7097a 0xe6c1d28537078e 0x91c022405780ae)))) (q (q (q (w 0x8d414c404580aa 0x145402280550e7e 0xf9c258858e80db 0x5cc278868f0bbe) (w 0x1be416740a78e22 0x88c2be84f70e4a 0x9f426d832908ba 0x13dc16740df87c2)) (q (w 0x45e39286f9041e 0x134385847d0061 0xf8406f81170b36 0xa7c26d832904fa) (w 0xddc0224031816a 0x137c278406d80da 0x15411a806c816b 0x5d4264861e81bf))) (q (q (w 0x47e13e83ee822f 0xafc32a87850b81 0x19542678348824f 0x66c06e81008253) (w 0x50e32b864b0c9e 0x566365827d0aed 0x193a0b9c4db0805 0xffa0c1c65b0a7e)) (q (w 0x185a0c3c28f0322 0x5ec2fd842b0c7a 0x9fa0f2c41502ea 0x6a40e180630222) (w 0x1844369411182ee 0xa3c0c6866282ef 0x7fe20b86ea831b 0x187a107c31f0edd))))) (q (q (q (q (w 0x79621781b103ca 0x52412a82530e59 0x12e423385268447 0x95624183aa8467) (w 0x6b4285846d03a1 0x6b628484b909fa 0x60a142c4830c15 0x12720c1c489048a)) (q (w 0x60c0d5428f890e 0x12cc0ec879e8307 0x13b422084690962 0x74c1fe41ab8882) (w 0x60c00d41938326 0x74e1e383d48307 0x1be40ae833907d1 0x166c07380e1072e))) (q (q (w 0x4a402681010b5a 0xf840cd817f0302 0x195c0a181270032 0x10b439f864b086e) (w 0x193432a8785099e 0x13fc19482450cb2 0x660c182bf0912 0xfec1fe82ed0809)) (q (w 0x1104234879f0972 0x6c0d58018809b 0x3862c186c28033 0x6432e82450c89) (w 0x49e21982b88033 0x74a094c5170d71 0x9a41e74143862a 0x5fe27e847082bb)))) (q (q (q (w 0x196a0c0c4550cc1 0x14540c041838a2a 0x6622a80190cb6 0x142a0c0c2eb0a91) (w 0x5fe12f850902fe 0x99a09bc4db026d 0x60428241ab84a6 0x5fe1d4817e8303)) (q (w 0x722012c02505e1 0x5ec08b41c98406 0x5ee21c8284822f 0xdb20e9c4db0c01) (w 0x169c0ce41d989d2 0x39e073818e833b 0xfe20c7c4d70545 0x5e403542858882))) (q (q (w 0x5e626d83f480d7 0x20213fc43b04fd 0x14fc15e408185c2 0x177414b850903be) (w 0xd3417784f507e6 0x12c41d18505096a 0x106c0e9429989e2 0xa8e13e86e483a7)) (q (w 0x19da040c0c30101 0x9f43d742b98476 0xae615c8648857b 0x48c2b781b5061d) (w 0x48e26782bd0952 0x1c72167c4890c39 0xa1216bc2630186 0xaf2142c3f10966)))))))) (q (q (q (q (q (q (q (w 0xae2173c3290b66 0xe4c33842b98e7e 0xbae11d86650a7e 0xbaa177c5170d75) (w 0x14fc2da42eb8e7e 0xbae15c82eb0c6a 0xca425481b505cd 0x4a413e8122836b)) (q (w 0x1cbc20a82ef053e 0xcec15f82850652 0x6d41c54123886e 0x1e1c33783b3085a) (w 0x10dc091866b0cda 0x1364194833b050a 0x4a2091c61d057e 0xb5c2778415023e))) (q (q (w 0xa1419482630186 0x48a061c33b057e 0xbac00d823b0da2 0x1a5406f411f8572) (w 0x48e27a841508a6 0x116c0ac41b5823e 0x37a0acc0df08ae 0xae637380b50836)) (q (w 0xb5e17481f50949 0xca420a844902b1 0xb9e11a85c482b3 0x47c0da815909e9) (w 0x56615c86d2823f 0x1a3c0dac53f0c39 0x47c368837306ea 0xdd438885c88573)))) (q (q (q (w 0x1c4426a42e986f2 0xae408f82eb86ea 0x47c3618583023f 0x1f61e0807c8573) (w 0x1974123c2470ba9 0x1baa178c11f05df 0x106c21386d902da 0x119c0ae416d882a)) (q (w 0x48429b415d87c6 0x43c1cd83a500fa 0x57436c841f0dd6 0x1a640b686cf0466) (w 0x3cc15c81610e7a 0x11420a82f10c46 0x117c08f86e30032 0x1b0a090c11f0cba))) (q (q (w 0xd2c3c7415d8a2e 0x44a0b6c3290f4a 0xaf408a856f01ae 0x1d9a089c1b30652) (w 0xae4089869902da 0xbc432e84d10ce6 0x1bcc1dd81b30032 0x45608f81210bea)) (q (w 0x1d1c13f83050dfd 0x9dc1ca423384ca 0x1c941a283470722 0x8cc36c81370afa) (w 0xca41ab816d0d32 0xeec0d984d10c46 0x1b3c00c82f10ce6 0x17d43798235022a))))) (q (q (q (q (w 0xae408f865d0242 0x45608f86f30ece 0x3aa089c4cf0225 0x1b4415c40eb89fe) (w 0x16640b780d28243 0xd43ab8619004e 0x80c31180d70686 0xcfc3bb41378baa)) (q (w 0xe442c283410a8a 0x188c194813106be 0x4c62288115023e 0x36c09b82690be9) (w 0x11440d187530262 0x188c19d84ff0242 0xc7c33981b3022a 0x47c2ea84cf0572))) (q (q (w 0x7d42fc80fc8263 0x188c3bb833d0342 0x26412d8598826f 0x1ed406980350eae) (w 0xbf409b8619004e 0x484228875304d2 0x4c41dd85f501d6 0x80c37986230676)) (q (w 0xc7c08a811f0ce6 0x5b436840998572 0x42404785f50776 0x6cc37984cf0132) (w 0xae415f83cb023e 0x74425c81708133 0x7a43bb85930f3e 0x83c2348443093a)))) (q (q (q (w 0x188c18f80990d9e 0x26615c8115023e 0x17d407e8137004d 0x44c36c83bb0542) (w 0x1b8c02284150836 0x454101811f0de6 0x1a6415c86730da2 0x104a04cc11f0132)) (q (w 0x62c1e680e3017a 0x26436781210c46 0xae408f8673022a 0x26608f86f30ece) (w 0x1912069c11f028e 0x26410f80eb8096 0xeec2fa40fd823e 0x6cc379816d00b6))) (q (q (w 0x1bac07e815d057e 0x34c08f86f3022a 0x47c3798515099e 0x1b3c2b680ea81fb) (w 0x34c311811501fa 0x34e04c821f023e 0xbb424e84850eed 0xfec0c88295063a)) (q (w 0x11a421983e3024e 0x204136819c81d7 0x14dc18c80bd0906 0x17c1d2839b00fa) (w 0x39436c85f502c2 0x9f420d80b701ae 0x188c27f810b0d9e 0x17e3718045082a)))))) (q (q (q (q (q (w 0xf8c09d805908dd 0x1b3c36c818b05f2 0x17c3758427083e 0x1b442ea8045082a) (w 0x34c34c82b9047a 0xcec37981b30132 0x20608a811f0dc6 0x74417084fd03b5)) (q (w 0xad410082250452 0x8c0ee81c108ea 0x1d4c01580050006 0xb4c18f878f0ab2) (w 0x19cc3b3806308a2 0xcec1ab808f046a 0x4841b986c30c46 0xde42ea83750d32))) (q (q (w 0x47c32e86f30102 0xa0c382400387ce 0x48400186cf08be 0xde42ea83750d32) (w 0x47c32e83570102 0x23e0c6824e8047 0xc7c234878b0401 0x1454375844b05a6)) (q (w 0xa0c30980d5011e 0x8c0b282350ce6 0xd5c32e80030d9e 0xdcc36186230676) (w 0xdd434c812100c6 0x1bcc04083790baa 0x14c3c74003823e 0x15b402d87670047)))) (q (q (q (w 0xd5c19d83750d32 0x1b0c1bc85d50006 0x484311808106e6 0x7fa029c11f0de6) (w 0x151c15086d90ab2 0x23436780530aa6 0xd5c001856d00b6 0x175431186e30676)) (q (w 0x1a641b986c306f2 0x48408f808106ea 0x138c346861c8007 0x20628b83aa80a7) (w 0x2b430185ad0b41 0x145c2f5408f8156 0xdcc2e640998156 0xac16a40ab86f2))) (q (q (w 0x86c23681950042 0x12dc18b879f0a0e 0xe8427680810962 0x98c050844d075e) (w 0x863ac861d0132 0x14c01085290b99 0x8605580030032 0x1b74029c19b0201)) (q (w 0x145c324869d0da6 0x13421b808f0b42 0x26413183290676 0x2ac3ac8795041a) (w 0x14c35d40818e7e 0xcec02684370d72 0x37430e868f0652 0xef431d866b04c6))))) (q (q (q (q (w 0x6439f80810b9a 0x8600180ab0042 0x1a7436e841d0da5 0x5f421b83f10a2e) (w 0x138c03580d70ef2 0x1ae2026c0a10c3a 0x13640e483bb0296 0x1b1c2f080150be2)) (q (w 0x3dc079804d0d1e 0x1dc403580d701da 0x6d400180a10032 0x1a3a026c02109c6) (w 0x9aa029c37306ea 0x1b4c21282a303e2 0x10dc14286dd0a9a 0x187434e83290676))) (q (q (w 0x20628b80530c92 0xa8c073818f0149 0x1aec35c85e1084a 0xcec21b82850186) (w 0x1af434786030652 0x1b1c335861d00a6 0x6402680810c76 0xc01081b500a6)) (q (w 0x15a00cc6d101c2 0x10dc32b402182c2 0x154213841b00ce 0x13600c80030cb2) (w 0x1e8c3ac80af04f1 0x1c4400c40538006 0x193c026809080af 0x13600180af00ae)))) (q (q (q (w 0x13fc033837105ad 0x5fc1f383a90676 0x198428a80690bfe 0x15420a8057009a) (w 0x14c00c80af0cb2 0xb9c099404d8006 0x174406f84150e5e 0xba402680030032)) (q (w 0x107c377404d8032 0x2d40ac80df050a 0x6434e833b0dce 0x2c4335405380ae) (w 0xc436a40558e5e 0x113c03681290dbe 0x48c02a84150892 0x10f430181b10006))) (q (q (w 0xa7402982350032 0x37c2f1858e8063 0x105422484b10166 0x15cc27a84f1054a) (w 0xc1ab80310796 0x29a018c019009a 0xdd42b987130166 0xd5c026803106e6)) (q (w 0xc600c81b10006 0x166a026c1230031 0x74c267827d0af6 0x37c22c86d50d96) (w 0x10f402684f5082a 0xc419d87110196 0xc600c82eb0032 0x1ddc0a481a10385))))))) (q (q (q (q (q (w 0x382026c61904ba 0x126c1ec40538062 0x6a42a380c10bf2 0x594311849f04fe) (w 0xac2a340558752 0x1b3c049839501c6 0xb1402a86d90836 0x1a641d484150c46)) (q (w 0xd5c22f81650f42 0x2cc2f386e3008a 0x1754050801900a6 0x1d9c0188003015e) (w 0xc437980310cba 0xc050814480ab 0x8a02bc05500a6 0x1a6402d8063009a))) (q (q (w 0xa82026c10b0c46 0x17c05b867301ae 0x1b6413e86f30366 0x1054029804d0836) (w 0x1141ab833b0142 0x6408586cf0dc6 0x1540018057055e 0x11601887690062)) (q (w 0x23420a804d0ed1 0x5942f380b30cba 0x175436186990f42 0x1141bc837306ea) (w 0x28400c80310dc6 0xe19d83570006 0x6600185130ef6 0xc000851302ed)))) (q (q (q (w 0x192421186dc8063 0x1360f285fa808b 0x10c434e820f0ef5 0x420a81930c92) (w 0x14e23483e30006 0x12c427d817b0755 0x14e029803080ab 0x1274282839b04a9)) (q (w 0x3ac144831f00aa 0x1141f1805307f6 0x402684150676 0x6401884690006) (w 0xc0e380030a26 0x11604a80028063 0x13636984190db9 0x112029c1610719))) (q (q (w 0xbea022c0030a26 0x1eac0014055843e 0x402682a100aa 0x15602280310006) (w 0x15e3bb856b03a1 0x156001851300a9 0x16e21484190d25 0x16c34884210d91)) (q (w 0xc02a87ac80b7 0xeac15487a480bf 0x41cd83a50aaa 0x17c00c80310006) (w 0x14418c82b680c7 0x6941c281ef0946 0x15c0e681f5090a 0xd5c31580630c0e))))) (q (q (q (w 0x640018001082a 0x144c022803100be 0x14c01140638006 0x8c031805a8047) (w 0xcec1ab805500be 0x6401880030002 0x4c00482748003 0x12e43cf80bd001e)) (q (w 0x38c264839b074a 0x64000818b022e 0x71c0188489008a 0x12042a840018006) (w 0x660f381d08007 0x12ec27d82870a6d 0xb5419882d08047 0xc6146805d0bba))) (q (q (w 0x11613a82710821 0x9ba029c37f020d 0xa44172800f0026 0x9cc1a940558526) (w 0x3c00485a50026 0x3b4121405b85ca 0x3c004804480bb 0xc041cf831d05ca)) (q (w 0x10ec1d1838d07ba 0x88c088404580ba 0x10ec0d48045035a 0x1aba022c4e70746) (w 0x4c172827304de 0xe7c18e800f0012 0xe8c39383dd0602 0xbb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,2416911),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1008886589873487968),(11,1843241),(12,860289795288826018),(13,1376296),(14,515044718053547161499015979150),(16,76473708761177071163744376),(17,76473819473160116897390712),(18,108313439338637),(19,103366241173637),(20,74659729681894429093699748),(24,5030612053894037561679027683500152),(25,107598678076773038438522948),(26,76473819180408546650243222),(28,1139534415078654100),(30,1121500773102297223),(32,1035941177416278183),(33,9187528004530670469273),(34,42041723999408752656519910348373115033),(37,16644489257),(38,1035953267077488745),(41,1117002664724062233),(42,1031444175731146949),(43,9335043392732535292066),(45,564567156877952006079993413780),(46,1139543211977121952),(50,129661648008656573673553942),(53,1107986125795016852),(58,83571340419127),(61,4422080338314117699579800034803847),(62,9150598493085333971064),(66,8892393607403165581487),(67,4219251282054889266484086431613062),(74,12080627833),(78,1107986125795221654),(79,968373436022988947),(81,14942159953224739758086),(84,1393954483208468545276599381456186535232176150),(99,990909029500002437),(102,139102516584605),(108,12618036865012607426579),(112,16644833400),(116,103915929854108),(120,9150598491985956544632),(129,1013428127148531847),(135,1139548160853319900),(139,1139536611148849264),(140,968373436425642131),(146,1139534415078768788),(147,1085497268072390820),(154,131951596904472),(155,42041866001036893701632496304359989368),(156,138553498476640),(158,837758051981418645),(161,1013430876330598559),(164,1085469776657326242),(170,999917328065290393),(171,9335178533160036696237),(174,136354475270264),(185,108202919607636519910301769),(188,2231322579063310946033274303594518),(192,9335178533160573698257),(193,131953475969076),(195,8560320698774204096645),(203,1026919682631049348),(207,10846928735012546469894),(213,860291444757594268),(215,1035927981732978822),(217,16643973207),(219,3547423),(220,16912466017),(227,1966201),(229,9076798001593969991833),(232,102266259734690),(235,9335043396581027332258),(236,999917327058518166),(241,59488916131983744046680402108340305926),(245,9187523500931043066009),(246,1139542110049312935),(247,8892402623947866505385),(256,1035945575865442438),(258,5111761501465225093724939937620132),(272,108203214796074095909396553),(277,1107989974220185750),(291,136349643374645),(293,98966248079481),(303,1139514621251829917),(308,860288145685758111),(311,887298196832829572),(312,896305396087570564),(316,12080390196),(317,19275996696640531701773554442796867654),(320,812120101569158100485777981445),(322,9335174030110769184968),(323,1139527817807634633),(327,8892393620597372477615),(331,1026932878649892996),(332,139104932864213),(339,1013428127551529110),(341,1035941177416278150),(342,9150553435095270719608),(344,1013428127551135879),(349,1035945575462789254),(352,138555176591486),(359,1835121),(365,923326993851793540),(367,932334193106534532),(369,986377388634980484),(375,136351522685048),(377,9335165022361691324597),(383,1112516666678870180),(392,16712007895),(393,7261716711681375559422779744510025),(406,74356280534697629862477956),(416,5132063720829440823392013173203064),(417,42041865872276319979451679392716234775),(426,8117526774614708363397),(430,255046176938117856474140295190),(433,3383639),(434,138555109138552),(437,122060220711062),(443,16711139382),(448,1117009261793714201),(449,136905372655785),(451,103367843513964111937658905),(452,8892344075504718569632),(458,9335137994716076343465),(463,1139543211574468808),(467,16913465464),(469,119860593524862),(470,12214837302),(475,1966205),(486,1031427681043259561),(489,16913268860),(493,16913399932),(504,136905708413157),(507,70427788251393435828002964),(515,9335137996365679403184),(521,9335169517714511872120),(542,16711999657),(554,1376309),(558,103366958002694580072947734),(559,136351656640565),(560,959382182505652371),(563,9335097462319832473769),(572,1121518367436087446),(573,120960709206212),(597,1022571721747150195846537592854),(599,981901280825409620),(610,9224480048822248685746),(617,1031445275242807497),(636,968374537145360519),(647,1134987379439861884),(652,72846082571931021915398279),(661,80273342496894),(662,1080944183911415920),(664,963850593599782998),(667,1117012568181407864),(668,3547445),(670,564567156693471053444235296900),(671,16712081609),(674,3547417),(679,959366238378991749),(685,131956428742752),(686,16912449657),(687,2064505),(688,19275996696640531701773554442528407620),(690,3514697),(691,1085491220154384591),(692,1139540463198052540),(697,16712081577),(703,981902380337037398),(707,7859209291242790887558),(708,2031713),(712,8412674679794329354372),(718,3481959),(725,1080983771162443888),(727,14362091606),(750,120960574963845),(758,136905708314825),(766,136354877857879),(771,1139543211641315501),(772,8560113501852780404871),(774,968358042658701438),(781,1031441426750709908),(782,1966304),(784,262470492037476332790507159556),(786,139104060407987),(791,1108003719927685270),(792,136905372655817),(793,9076766458802244731033),(795,117112082899092),(796,1121518367436087431),(798,9335137996365948010660),(799,2040039),(800,16712081637),(801,9335178522160960610459),(828,1139534415481462938),(830,8892393620597305114799),(832,1108007568822427798),(836,16711983305),(855,1139534415078768836),(872,1843368),(880,135802303979684),(894,2039913),(896,1139540462862508180),(897,1139534415213011140),(899,139104798736604),(902,990909030104211609),(903,70125815050896362154426452),(904,16711753897),(907,1085491220154384585),(915,1085491220020011168),(916,136905774579798),(917,138552693104724),(920,1139534415213011077),(921,1139543212245614780),(923,689132665060360244),(924,105016045453470),(925,2040023),(927,2039991),(932,1013429776953188487),(933,1116972980930379896),(934,1139543211641512124),(937,9335137996364538290345),(942,3383655),(943,107900983300638041969311782),(944,16912466041),(945,12080586804),(946,1139534415682732237),(947,136355549012088),(948,16644964472),(950,968374537145335958),(955,1139514621721690274),(956,100617461989524),(957,15033417849),(964,103366375415972),(970,1966177),(971,14227873876),(973,8560320698775009263749),(974,16913399905),(975,1139548160853319868),(978,8892344063958369771673),(980,12819210398),(981,10201579641),(996,1085491219684516000),(998,87971199107205),(1001,959382182505652377),(1002,124807187701924),(1003,16644022392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752638,get4 s2752638 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752638 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x13d202fc2970d5d 0xec03d40438086 0x19e25c879e80c7 0x16242b9845504f1) (w 0xe5427d805480d3 0x1a430e406d821e 0x10c2eb40698796 0x1624120837680f7)) (q (w 0x1624034807b0c92 0x1e542c485730a2e 0x1ee28986c680d3 0x1b44040c0690d86) (w 0x20c1e3815a811b 0x13c03c808a811f 0xa1c03e816b03ee 0xc7c1d1834d004a))) (q (q (w 0x961d187270e2e 0x119c0a4867d03a1 0x111423484b909fa 0x1c04235805a809f) (w 0x8e4330405b873e 0x22e18e83d480f3 0x5841cf83ab0792 0x802048c3a300ba)) (q (w 0x65c33b80450c12 0x11443d280c70ea6 0x1e42eb8091063e 0x18ac12883a306ae) (w 0x1405f853c808b 0x32402d4005825e 0x1eaa02dc7ab0746 0x101c1d583310e1a)))) (q (q (q (w 0x15c0fa805b08a2 0x11431583a30c0e 0x2ec28c8270808b 0xf240cb8331069e) (w 0x16e0b087a5018e 0xa5a022c5130089 0x32401c84c30a9e 0xaea01cc3a30e1a)) (q (w 0x1eaa031c30b00c6 0x1e616c80950072 0x75c048c25f02d5 0x7bc3d281f503f6) (w 0x50c18383030c56 0xe8c03c87270e2e 0xe8c2ee805e80f3 0x114289807880bf))) (q (q (w 0xf240458536808b 0x861d18021073e 0x1e61ab839f0791 0x22e1ab802105dd) (w 0x154402480a30219 0x8f400e819f0b76 0x6dc0a68073005e 0xe1c1ae85850a8a)) (q (w 0x1a140d8843b0db2 0x5e200ec0db0bce 0xd0c3394073853e 0xf8414f817901ba) (w 0x105421d84770db2 0xc7420385690942 0xec403c807d08d6 0x175402986990d9e))))) (q (q (q (q (w 0x15c0fa83570042 0x11404586070c46 0x1e604680810746 0x13ec1988005071d) (w 0xf8403940058a6e 0x105421d84770db2 0x11ac18e84070942 0x17d41dd80db000a)) (q (w 0x33402986990d9e 0x188c02b81f5039a 0x19ca002c3a30c0e 0x7cc0d08073847a) (w 0x1ca049c15102a6 0xf6424b8099826e 0x188c02b81f50126 0x124404c40a38c0e))) (q (q (w 0xe3c28285090146 0x2661d184fb0662 0x9dc17a835500dd 0x1242cf85650586) (w 0x16ec1f0829f02e6 0x12ec23b81630db2 0x12841ec84150876 0x11ac18e84070a0a)) (q (w 0x1e400280990a6e 0x334303805703ea 0x842ea80530116 0xe8c1ab86990de6) (w 0x20402286cf0c46 0x1840434005811a 0x3440b5800b03f6 0x50418f805b01d2)))) (q (q (q (w 0x2fc012874a8043 0x1c401080570e1a 0x1f4198834f0282 0x1d4c282846b0a6e) (w 0x114438b80230062 0x1418f87270682 0x11431183a306ae 0x167a002c08d0102)) (q (w 0x8bc18980d700ca 0x8d414f8673045a 0x8e20580218db2 0x6ac011843b0041) (w 0x12fc282850908da 0x12d425d84c3064e 0xe8c02e816500be 0x91c32e86990d9e))) (q (q (w 0xb641d883070606 0xe8c1ea81b30cba 0x20402280050632 0xc0f14021811a) (w 0x8f40a6802f00ee 0x5ac0db859d0112 0x741ae85850b02 0xf1c2fa80db070e)) (q (w 0xbdc16c81b10762 0x17f420a85d50632 0x10ec36c829f07c2 0xb6403f80628007) (w 0x9a4039401d85c2 0xc2c15d803f011e 0x740b580830126 0x10ec37980030712)))))) (q (q (q (q (q (w 0x7d424380530946 0xe402b85d503c2 0x1a6401080cd0c0e 0x1b3c31183a306ae) (w 0xc6416c808d008a 0x242001c081000a 0x7bc3d281f503f6 0x1c5c0a183070606)) (q (w 0x1400187270682 0xe8c04680450c46 0x13c03640038102 0xe8c0018117021e) (w 0xe244808d0102 0xcac3104005838e 0x7622e80d90442 0xe00180050ed1))) (q (q (w 0x16034823b0c75 0x12010c73f0cd5 0xc01080030ae6 0xc14c861d00d2) (w 0xc3cb86a08007 0x144c35540058002 0xc011c6a70043 0x181c02b40258002)) (q (w 0x1a9428a86aa805f 0x1636880048063 0x9400285730061 0x175a001c0010006) (w 0x11c14040058e6e 0x73c0e6802e804b 0x95c09f812e8063 0x142401cc14f0136)))) (q (q (q (w 0x6040c3874a807f 0x11618f81030592 0xb74170839f0649 0xc7c2698180808f) (w 0x11e1cd84fb008e 0x14240ab804504cd 0x4b4340836b0966 0xb7433c803f0256)) (q (w 0xc7c1eb815f09f6 0x11a022c39b07aa 0x12635380478662 0x106c1f084630ac1) (w 0x141436c84cf04fa 0x43c272829b0d9e 0xc94340836b0702 0x19e4022814f0d32))) (q (q (w 0x12419d80010d66 0x13ec16e82e10baa 0x58c0b083d5061a 0x13d2022c39b07ae) (w 0xb741708325092e 0x13e27d839b0a0a 0x138439485150d61 0x14e18f81810bda)) (q (w 0x13e27d839b009e 0x58c1ea80450006 0x1ac2022c39b07ae 0x64417140578a42) (w 0xb2434082ff02ea 0x15c081836b058e 0x114001831f0302 0x99c0a7812b07aa))))) (q (q (q (q (w 0x77c1eb815f025a 0x13ec1cd85090a0a 0x17612885ca80b7 0xaac0f9800d03a1) (w 0x1a041b584e50082 0x126c249805d05c2 0x54c0a8805b064a 0xb74170812d029e)) (q (w 0x58c0b080450006 0x14240ef83d507ae 0x10627d839b0a0a 0xc020867900b9) (w 0xe6c1eb8161008a 0x4fc33c80568083 0xc7c00084fb0a12 0xf5c1ea832102d6))) (q (q (w 0x46a022c0410736 0xb2c2848257027a 0x13ec33c803f06d6 0xe6c1eb83d50082) (w 0x4022805700b7 0x1161cd83d5063e 0x4bc1b5800b0555 0x2e28482570072)) (q (w 0x4bc01885130129 0x2c27286810136 0xc940b280410cf2 0xb841ea83d702d2) (w 0x11416e839b09f6 0xe628986b68063 0x19e2018c0010062 0xe6c27d83d70c86)))) (q (q (q (w 0x17c000805c80bf 0xc402083d702d6 0xc61cd83d50646 0x1a0202bc00100ad) (w 0x2e00584e5007e 0x59c02b803f8cf2 0xb840228031064a 0xf5c1ea84fb05ba)) (q (w 0x2a018c0410736 0xe6c1eb84fb05c2 0x2e02f86790082 0x1ada022c323009d) (w 0x114027c6b10a2a 0xe6c1ea800b0d66 0x5aa022c0310002 0x1acc33c8509027e))) (q (q (w 0x13ec022832100a6 0x1041cd83d507ae 0x1aca022c0310002 0xf5427d805300b6) (w 0xe6c02280310002 0x1acc2b986d080a7 0x5a40298325007e 0x4018804502ca)) (q (w 0xf5c27d82dd05c2 0xc6020839b07aa 0x4f201fc0030d3d 0xcc4092838f04ae) (w 0x142401f839b09f6 0xe6c1eb84fb0016 0x99a005c0310082 0x124223816b0e1e))))))) (q (q (q (q (q (q (w 0x55c0c085090642 0xc7c27d839b05ba 0xe3c12b813f0042 0xc84023804107ae) (w 0x14241ea800b0062 0xfa010c4fb0736 0xc840238021066a 0xc41cd83d50016)) (q (w 0x86001860e8017 0x12ba018c27d0065 0x2a019c57f0002 0x3fc137400b877e) (w 0x14442874041820a 0x11e289852a808b 0x12633480010ccd 0x49a029c0030ca1))) (q (q (w 0x144c315405788d2 0x17631b829680b7 0x7202fc5150a55 0x7626d83630eba) (w 0x17a030c0030de1 0x1d2400985ab0012 0x1743e940638636 0x19625a84f080bb)) (q (w 0x62427a845300ba 0x1aac39b80430316 0x1942c840438cc2 0x9ea02ec4f508a6) (w 0x1594012801d091e 0xfac2c685950956 0xbcc37a84cb08ca 0xa7c1be80dd0dde)))) (q (q (q (w 0x1a7435b8677089e 0x1cec39f84f109ea 0x14ac01686fd0e22 0xf8402e80bf0426) (w 0x1a2c373843d0dba 0x62c369818902fa 0x10c2eb86610d56 0xc0dc401d8de6)) (q (w 0x175a016c6c7004b 0x10c00e8649049a 0xfdc1a8401d8de6 0x17605082108087) (w 0x1cec35b80030581 0x7600e84550de6 0x157c39983a30d8d 0x1aac10981c70b12))) (q (q (w 0x1b1a032c01d09d6 0x19412540698b12 0x92439b4065803a 0x1d82032c01d00ca) (w 0x19400e806d824a 0x1622032c6ab065e 0x1b1c037c01d09d6 0x1b44363406580ca)) (q (w 0xcbc036406f80de 0x2ec125406d8ef6 0xdbc159852b0b0e 0xac197862b09ca) (w 0x7f402e407180da 0x8e4295867709f2 0x5f42eb80050176 0x1b401586d3098e))))) (q (q (q (q (w 0x1aac00e806500de 0xfb42cb853904a2 0x1c436e804d07c2 0x9dc36984c702fa) (w 0x136355801d00ca 0x10430680750ced 0x74315802b009a 0x10628d801c8057)) (q (w 0x10437a870300d1 0x1aac00e802b09d6 0x10619984608057 0xac35b80030abd) (w 0x1104188401d803a 0x9e400b86528057 0x19841c18182809b 0x197c029804d0c5a))) (q (q (w 0x14e27481ca809b 0x1d8c32e85110099 0xcbc1b4404d8cc2 0x3fc118405d89c2) (w 0x9c2032c4e90416 0x17431c8479012e 0x94c0ea801880bb 0x1a62ae86f08033)) (q (w 0x1b61ff879b04dd 0x1b40c8805f0a59 0x1a9c00086b280bf 0x9628b802480db) (w 0x157a018c4cf0061 0x15cc1ed406f8002 0x134a038c0170c8e 0x1bc203ac3310732)))) (q (q (q (w 0x1be1e9807100de 0x1a6034807107a5 0x80c06280b90659 0x1e6101876c80ef) (w 0x1aa03ec5110d6d 0x1bc354407f896a 0xc35640818d6a 0x1c603886c48107)) (q (w 0x1cec35840878ab6 0x22e28886ee8113 0x1c2046c0030d89 0xb435b408f8a22) (w 0x1ab4001808e805b 0x15602a847a811f 0x159a013c0270099 0xc743b240918786))) (q (q (w 0x256103804c8127 0x13204bc1850099 0x8640264099842a 0x286115804c8137) (w 0x132051c2170099 0x87402640a58192 0x2ae05c804c814f 0x132056c0bf0099)) (q (w 0x33c02640af818a 0x2ce0c4804c8163 0x13205ac2030099 0x84c02640b78316) (w 0x2ee130804c8173 0x13205ec7890099 0x1ddc02640bf8ef2 0x1ae035804c8183)))))) (q (q (q (q (q (w 0x13204ec09d0099 0x7b402640c38faa 0xf601e804c818b 0x13204fc09f0099) (w 0x46402640c783d6 0x32e2c3804c8193 0x132066c6e10099 0xf340264035806a)) (q (w 0xa6014804c819f 0x132068c20d0355 0x104026402f805e 0x17e02f804c8083) (w 0x13203cc0790099 0x1fc026407780ee 0x18e18a8062809b 0x32c02f84bf0c35))) (q (q (w 0x10416682d50076 0x106000806e8077 0x13602980fb0099 0xf72029c4b70135) (w 0x13c202fc7c90826 0x15cc027405380a6 0x10a027c6b30da2 0x1ab2021c053096a)) (q (w 0xe4027c04f0b5e 0x1fe04a80a280df 0x4e2051c5230e95 0xa3c06040838106) (w 0x34e00186b28197 0x1d3206ac5110081 0xefc29b40d9874a 0x37601c86b281b7)))) (q (q (q (w 0xc2067c0cf0035 0x435b40318836 0x13ac02740018d56 0x38e0e2801a81bf) (w 0x26a05bc0b70035 0x1fa072c0ab012a 0x3ec04e407f8156 0x3bc07c874a81cf)) (q (w 0x146028801a81d3 0x1b0a075c1c10035 0x144403440838106 0x1cec02d874a81db) (w 0x112077c26f00b7 0x18ac07785310006 0xc298404584de 0x143c02d802081df))) (q (q (w 0x5439d80a28043 0x3bc28780450e06 0x1cec29b40158a1e 0xb8c00a8033008e) (w 0x8416f82db0a1e 0xce18f8062802b 0x82022c00301bd 0x140c06540218022)) (q (w 0xca41ba80a8808f 0x9f402084cd0836 0x18e227801a80b7 0x6a051c1f90035) (w 0x112400d4097812e 0x32e229801a8153 0x6a077c4450035 0x10ec00d40f38896))))) (q (q (q (q (w 0x3e60fa801a81ef 0x6a02cc0590035 0x68400d40b38166 0x4060d4801a81fb) (w 0x6a081c1bb0035 0x6fc00d4107834e 0x42e0de801a8213 0x13d200dc1c30035)) (q (w 0x144400a406380c6 0x13a431940158a56 0x28c07c81d0821b 0x36e1e180da8147) (w 0x4c00780090029 0x3e02880148013 0x1b02009c04500e1 0x824051411180c6))) (q (q (w 0x13d200dc10d0036 0x10e27880a50086 0x28e05780b3014d 0x1b1a052c0cb09e9) (w 0x18c430e408f811e 0xb3c088408f811e 0x38c0d780ea815f 0x3ae05484ee8197)) (q (w 0x23c06a80430d41 0x23e05782450d8e 0x52057c0b7017d 0x14402c810301ca) (w 0xd5c047808281ab 0x8b400c81088107 0x1c0068020811f 0x1ee291807a8043)))) (q (q (q (w 0x40e1d2839b0011 0x92433b80e7005d 0xeac2358707047e 0x13fc010807b0016) (w 0x24428980030072 0xe403d82510bae 0x132017c5130006 0x19dc274815500ee)) (q (w 0x13fc010823f0492 0xe408183c30a26 0x144c3d5807b0006 0x18f2017c1c7005e) (w 0x3bc05b804700ce 0x157a010c4ff0042 0x16400a402f805e 0x25c05e403980a2))) (q (q (w 0x41c0828078808f 0x11e05d8046809b 0x52033c0830d59 0x1e0088007001a) (w 0x42a006c0f901c5 0x1732008c2270032 0x3ec0ec401980ce 0x1de07d80a080cf)) (q (w 0x40400d80650071 0x8ba00dc00701ee 0x1384075403989d2 0xf5c18e80da80f3) (w 0x5941d3805f80be 0x20e3d480d080f7 0x24c00580910011 0x189401c845e8123)))))))) (q (q (q (q (q (q (w 0x3ec22f403988d6 0x36404180390127 0xe604883c501b6 0xf0c02a40a18ece) (w 0x1c0e84055877e 0x2f600380c08177 0x17201ac0070069 0x1c01d405d800e)) (q (w 0x4600380108077 0x242003c007011d 0x1bca047c3a300aa 0x28612383a30142) (w 0xf8420d875f0061 0x1e7c28386cf08c6 0xa6c0cc822f0106 0x19c0b084bb0986))) (q (q (w 0xf0c3e4862f02aa 0x1a9c26b80390826 0x1a643b480a10de6 0x38407d84e90db2) (w 0xe9c12382350ce6 0xe620980388063 0x91c018801b08bd 0x1da200dc2450ed2)) (q (w 0x91c04982a70072 0x1bcc1b2801b01c2 0x1ec3e480f08037 0x6c07081650ed2) (w 0x17200dc73b048e 0x49439883a300aa 0x1aca018c32f0c3a 0xe63eb801b00c2)))) (q (q (q (w 0x15601c801b0089 0x154043405d8f3a 0x4a02ac05d0072 0x17601c80138036) (w 0xedc01c83cb0025 0x138c075401380aa 0x6c06f803880ab 0x43c25c863c8037)) (q (w 0x6e012801a80c3 0x4e01c80630025 0x17411b873f0759 0xbc00d80130072) (w 0x6e28b80708027 0x1624361808f0ed1 0xc2012c069005e 0x9603480250056))) (q (q (w 0x4c05b80ef00c1 0x1bc401280d28063 0x1bd400d8039805e 0x6e0128039008a) (w 0x147c00d40258a22 0x11601786f28073 0x2b404d405d804a 0x172030c013012a)) (q (w 0x19e00d83b70056 0x17403dc0a909e9 0x19c03e801a8107 0xec03a803280cf) (w 0x4c02e828b088e 0x175c00e80c68067 0x4c02e833b0882 0xcc021805c8077))))) (q (q (q (q (w 0xe400c81350026 0xec03383570036 0x9040414019804a 0xeb400d40198032) (w 0x138c1f840198032 0x6c1db801900ba 0x5402c80ca8033 0x14400680bc8037)) (q (w 0x15c31e801b0186 0x4c05b80e501de 0x6414286a4801b 0x13a00dc68900d2) (w 0x6c02080258e76 0x149428f858909d6 0xce02080de8037 0x6435286410045))) (q (q (w 0x40c18c80208047 0x6c00685cd0062 0x4c04c400d8026 0xc6009809a8043) (w 0x2aa01cc013014d 0x4c056403b8026 0x14600980b08087 0x2e202bc0130169)) (q (w 0x4c05f40598026 0x19e00980bc80bb 0x31203ac0130139 0x4c01e407d8026) (w 0x9e0098026807b 0x31a041c013013d 0x4c06440878026 0x24e00980cc811f)))) (q (q (q (w 0x1aa01ac0130069 0x4c014406b8026 0x1600980048053 0x2da029c01300a5) (w 0x4c03f40958026 0x26600980b280ff 0x39a04bc013012d 0x4c06a409b8026)) (q (w 0x27e00980ce813b 0x28a050c013015d 0x4c02340a38026 0x136009804c808f) (w 0x1baa009c01300ed 0x1a403d800d005e 0x1bc39d804a801b 0x3600680230082))) (q (q (w 0xbc28886410de5 0x81417f4041801a 0x104045404b8126 0x3aa006c23d001a) (w 0x25400c80298052 0x19ca020c53f01de 0x34338802b005e 0x12428886748057)) (q (w 0x19dc00680190056 0xae28a800d801a 0x12a024c0710de1 0x3cc04a80eb0966) (w 0x204019806c8097 0xbc01586f280d3 0x6c01586c680db 0x402580288037)))))) (q (q (q (q (q (w 0x25403680a900f2 0xac00684890032 0xca000c01b002e 0x3f4003400d8a3a) (w 0x18f403384b3000f 0x6435286a901de 0x404f809500ae 0x3bc00380668037)) (q (w 0x25402b86eb0de2 0xbc02a8001013e 0x1a2003c00109d2 0x6c0038029805e) (w 0xbc3eb80078032 0x6c020808a8037 0x7c0084007800e 0x3f403a822d055a))) (q (q (w 0x15c01786f100ce 0x13a4050809f012a 0x154003851d0002 0x6401f801b8002) (w 0xae00380190e56 0xac00d80190051 0x6c28e80068037 0x6e017815c800f)) (q (w 0x1e0038017008a 0x1474014402b8e76 0x8c28880328053 0x8e28a80070056) (w 0x427183f10ddd 0x1aaa000c0070046 0x200cc0190046 0xac0038019001a)))) (q (q (q (w 0x10c02880148003 0x14404c8030800f 0x96404b80ba8033 0x5401d80830072) (w 0x41c00340238146 0x1cec00d402b8462 0x6e00d84eb009e 0x6a003c03d000d)) (q (w 0x1aa00dc517011a 0x6a015c0570056 0xac400a401b8a22 0x364051807f0012) (w 0x1f3400740098016 0x58407a808f023a 0x140c18c80848017 0x46a007c0670206))) (q (q (w 0x42c04c805901d2 0x101c250809d00fa 0x24406d83d108d6 0x19c07c800f00be) (w 0x2639d86eb0012 0x19401a81010989 0x9c00a833701fe 0x15c274804d008e)) (q (w 0x242ea400f8002 0x3b400d8017005e 0x26c39c80228013 0x4e02684e90026) (w 0x264018801f0215 0x3e407e8075055a 0x15c024800f00ce 0xf2c00b851109d2))))) (q (q (q (q (w 0x2412880730036 0x13ac012400981ba 0x19c2004c009001f 0x5c0058013047e) (w 0x2e00486b10036 0x2400582510ba5 0x2c04486ea8017 0xc02440098012)) (q (w 0xbc288801b0796 0x114001c5150012 0x5401b80108013 0x2e02b80610042) (w 0xc19d801d010d 0x4e03180088023 0x46a007c00f0011 0x3400185d7000a))) (q (q (w 0x3c1ab80090dde 0x14a006c0030026 0xc004801d000a 0x16c052869c800b) (w 0x1b7400680d7000a 0x3c36980090c7e 0x1aaa000c0030002 0x404e80110052)) (q (w 0x4c377800f06ae 0x600180090bae 0xc000823d0ced 0x2439d80328003) (w 0x1740058006800b 0x1aac00e802b0032 0x2400084e300ae 0x1bbc28e80050006)))) (q (w 0x22000c0030026 0x5c001802d0e76 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h108 h122 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u64 (R u32 (R u28 Z1613 28) 32) 64)
  have u30 := (R u64 (R u32 (R u28 Z1619 28) 32) 64)
  have u16 := (R u64 (R u32 (R u28 Z1625 28) 32) 64)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752638 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1256,(R Z2593 u122 122),Z3985⟩,⟨Z344,Z1728,Z2830,Z4095⟩,⟨Z555,(R u101 Z1986 101),(R u64 Z3172 64),Z555⟩,⟨Z899,Z2238,Z3721,Z899⟩⟩,⟨⟨(R u65 Z64 65),(R u28 Z1349 28),Z2655,Z4011⟩,⟨Z459,Z1774,(R Z2909 u128 128),Z4115⟩,⟨Z619,Z2055,(R u64 (R u32 Z3282 32) 64),Z619⟩,⟨Z967,Z2365,Z3810,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1402 28),Z2684,Z4029⟩,⟨Z496,Z1839,(R u121 Z2943 121),Z4137⟩,⟨Z709,Z2138,Z3432,Z709⟩,⟨(R Z1039 u92 92),Z2412,Z3920,(R Z1039 u92 92)⟩⟩,⟨⟨Z186,Z1544,(R u101 (R u85 Z2745 85) 101),(R Z4049 u127 127)⟩,⟨Z528,(R u101 Z1895 101),(R u121 Z3028 121),Z4155⟩,⟨Z810,Z2194,Z3653,Z810⟩,⟨Z1129,(R u57 Z2490 57),Z3952,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1274 121),Z2619,Z3995⟩,⟨Z353,Z1750,Z2859,Z4100⟩,⟨Z565,(R u101 Z2000 101),(R (R Z3207 u122 122) u128 128),Z565⟩,⟨Z923,(R u37 Z2278 37),Z3756,Z923⟩⟩,⟨⟨(R u65 Z70 65),Z1387,Z2661,(R Z4015 u127 127)⟩,⟨Z470,Z1797,(R u57 Z2923 57),Z4122⟩,⟨Z648,(R u57 Z2067 57),Z3318,Z648⟩,⟨Z971,Z2371,Z3839,Z971⟩⟩,⟨⟨Z159,(R u32 (R u28 Z1407 28) 32),Z2688,(R Z4033 u127 127)⟩,⟨Z501,Z1850,(R u57 Z2949 57),Z4141⟩,⟨(R (R Z745 u16 16) u31 31),Z2142,Z3454,(R (R Z745 u16 16) u31 31)⟩,⟨(R u85 Z1060 85),(R Z2434 u127 127),Z3928,(R u85 Z1060 85)⟩⟩,⟨⟨Z258,Z1591,Z2790,Z4055⟩,⟨Z533,(R u101 Z1932 101),(R u121 Z3041 121),(R Z4161 u127 127)⟩,⟨Z821,(R Z2217 u108 108),Z3665,Z821⟩,⟨(R u85 Z1159 85),Z2562,Z3959,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1313 u30 30),Z2644,Z3999⟩,⟨Z405,Z1755,Z2886,Z4106⟩,⟨Z596,Z2024,(R u64 (R u32 Z3268 32) 64),Z596⟩,⟨Z929,Z2329,Z3778,Z929⟩⟩,⟨⟨(R u1 Z102 1),(R Z1391 u92 92),Z2667,Z4020⟩,⟨Z477,Z1809,(R u121 Z2935 121),Z4129⟩,⟨(R Z668 u69 69),(R u121 Z2096 121),Z3325,(R Z668 u69 69)⟩,⟨Z989,Z2382,Z3875,Z989⟩⟩,⟨⟨Z175,(R u32 (R u28 Z1413 28) 32),Z2692,Z4040⟩,⟨Z506,(R Z1868 u108 108),(R u57 Z2956 57),Z4146⟩,⟨Z752,(R (R Z2167 u108 108) u122 122),Z3505,Z752⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2470,Z3934,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1698 65) 101),Z2797,Z4061⟩,⟨Z543,(R u101 Z1938 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4165⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2221 u108 108),Z3708,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1170 85),Z2574,Z3972,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1338 u92 92) u122 122),Z2649,Z4003⟩,⟨(R u65 Z437 65),Z1763,Z2898,Z4111⟩,⟨(R (R Z614 u92 92) u108 108),Z2045,(R u64 Z3276 64),(R (R Z614 u92 92) u108 108)⟩,⟨Z936,Z2356,Z3784,Z936⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1398 28),Z2679,Z4024⟩,⟨Z488,Z1814,(R u121 Z2939 121),Z4133⟩,⟨(R (R Z694 u16 16) u30 30),Z2112,Z3339,(R (R Z694 u16 16) u30 30)⟩,⟨Z1016,Z2400,Z3902,Z1016⟩⟩,⟨⟨Z181,(R u85 Z1487 85),(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z516,(R u101 Z1889 101),(R u57 Z3011 57),Z4151⟩,⟨Z775,Z2188,Z3570,Z775⟩,⟨(R u85 Z1107 85),(R Z2485 u128 128),Z3943,(R u85 Z1107 85)⟩⟩,⟨⟨Z332,Z1723,Z2811,Z4082⟩,⟨Z547,(R u37 Z1960 37),(R u57 Z3117 57),Z547⟩,⟨(R u85 (R u65 Z873 65) 85),Z2227,Z3715,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1221,Z2586,Z3981,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),Z2615,Z3986⟩,⟨Z346,Z1729,Z2838,Z4096⟩,⟨Z556,(R u101 Z1995 101),Z3204,Z556⟩,⟨Z903,Z2241,Z3722,Z903⟩⟩,⟨⟨(R u65 Z65 65),(R Z1367 u31 31),Z2656,Z4012⟩,⟨Z460,Z1782,(R Z2910 u128 128),Z4119⟩,⟨Z621,Z2057,(R u64 (R u32 Z3283 32) 64),Z621⟩,⟨Z968,Z2367,Z3824,Z968⟩⟩,⟨⟨Z139,(R u28 Z1404 28),Z2685,Z4030⟩,⟨Z497,Z1842,(R u121 Z2944 121),Z4138⟩,⟨Z719,Z2139,Z3433,Z719⟩,⟨(R Z1040 u92 92),Z2413,Z3922,(R Z1040 u92 92)⟩⟩,⟨⟨Z187,Z1545,Z2753,Z4052⟩,⟨Z530,(R u101 Z1898 101),(R u121 Z3029 121),Z4156⟩,⟨Z812,Z2195,Z3656,Z812⟩,⟨(R u21 Z1142 21),(R u121 Z2516 121),Z3955,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),Z2641,Z3996⟩,⟨Z402,Z1752,(R u64 Z2861 64),(R Z4101 u127 127)⟩,⟨(R u28 Z573 28),Z2009,(R (R Z3210 u122 122) u128 128),(R u28 Z573 28)⟩,⟨Z924,(R u37 Z2291 37),Z3763,Z924⟩⟩,⟨⟨(R u65 Z71 65),(R Z1388 u92 92),Z2662,(R Z4016 u127 127)⟩,⟨Z472,Z1798,(R u57 Z2926 57),(R Z4123 u127 127)⟩,⟨Z657,(R u57 Z2076 57),Z3319,Z657⟩,⟨Z979,Z2372,Z3854,Z979⟩⟩,⟨⟨Z160,(R u28 Z1410 28),Z2689,Z4034⟩,⟨Z502,Z1851,(R u57 Z2951 57),Z4142⟩,⟨(R (R Z747 u16 16) u31 31),Z2161,Z3458,(R (R Z747 u16 16) u31 31)⟩,⟨(R u85 Z1062 85),Z2435,Z3930,(R u85 Z1062 85)⟩⟩,⟨⟨Z261,Z1596,Z2793,Z4056⟩,⟨Z539,(R u101 Z1934 101),Z3052,Z4162⟩,⟨(R Z824 u96 96),(R Z2218 u108 108),Z3668,(R Z824 u96 96)⟩,⟨(R u85 Z1166 85),Z2563,(R Z3960 u127 127),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1331,Z2645,Z4000⟩,⟨(R u1 Z408 1),Z1758,Z2888,Z4107⟩,⟨Z602,Z2028,(R u64 (R u32 Z3271 32) 64),Z602⟩,⟨Z930,Z2336,Z3780,Z930⟩⟩,⟨⟨(R u1 Z103 1),(R Z1392 u92 92),Z2674,Z4021⟩,⟨Z478,Z1811,(R u121 Z2936 121),Z4130⟩,⟨(R Z669 u69 69),(R u121 Z2100 121),Z3327,(R Z669 u69 69)⟩,⟨(R u28 Z991 28),Z2388,Z3881,(R u28 Z991 28)⟩⟩,⟨⟨Z176,(R u85 Z1475 85),Z2693,Z4041⟩,⟨Z507,(R Z1869 u108 108),Z2999,(R Z4147 u127 127)⟩,⟨Z753,(R Z2168 u122 122),Z3524,Z753⟩,⟨(R u85 Z1103 85),Z2476,Z3936,(R u85 Z1103 85)⟩⟩,⟨⟨Z300,(R u101 (R u65 Z1703 65) 101),Z2802,Z4062⟩,⟨Z544,(R u101 Z1939 101),(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z4166 u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2224,Z3710,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1180,Z2579,Z3977,Z1180⟩⟩⟩,⟨⟨⟨Z61,(R Z1339 u122 122),Z2650,Z4008⟩,⟨(R u65 Z443 65),Z1765,Z2901,Z4112⟩,⟨(R (R Z615 u92 92) u108 108),Z2048,(R u64 (R u32 Z3277 32) 64),(R (R Z615 u92 92) u108 108)⟩,⟨Z945,Z2358,Z3786,Z945⟩⟩,⟨⟨(R u65 Z118 65),(R u32 (R u28 Z1399 28) 32),Z2680,Z4025⟩,⟨Z489,Z1815,(R u121 Z2940 121),Z4134⟩,⟨(R (R Z697 u16 16) u30 30),Z2117,Z3388,(R (R Z697 u16 16) u30 30)⟩,⟨Z1031,Z2401,Z3915,Z1031⟩⟩,⟨⟨Z182,Z1496,(R u37 (R u21 Z2719 21) 37),Z4046⟩,⟨Z519,(R u101 Z1890 101),(R u57 Z3013 57),Z4152⟩,⟨Z776,Z2191,Z3578,Z776⟩,⟨(R u85 Z1109 85),(R (R Z2486 u108 108) u128 128),Z3944,(R u85 Z1109 85)⟩⟩,⟨⟨Z333,Z1724,Z2812,Z4084⟩,⟨Z548,(R u37 Z1969 37),(R u121 Z3137 121),Z548⟩,⟨(R u85 (R u65 Z875 65) 85),Z2228,Z3716,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1227,(R Z2588 u122 122),Z3982,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2616,Z3992⟩,⟨(R Z349 u69 69),Z1732,Z2839,Z4097⟩,⟨Z558,(R u101 Z1996 101),(R (R Z3205 u122 122) u128 128),Z558⟩,⟨Z920,Z2243,Z3724,Z920⟩⟩,⟨⟨(R u65 Z68 65),Z1381,Z2657,Z4013⟩,⟨Z466,Z1785,(R Z2911 u128 128),Z4120⟩,⟨Z622,Z2060,(R u64 (R u32 Z3284 32) 64),Z622⟩,⟨Z969,Z2369,Z3830,Z969⟩⟩,⟨⟨Z141,(R u32 (R u28 Z1405 28) 32),Z2686,Z4031⟩,⟨Z499,Z1843,(R (R u121 Z2945 121) u122 122),Z4139⟩,⟨Z720,Z2140,Z3439,Z720⟩,⟨(R Z1041 u92 92),Z2415,Z3923,(R Z1041 u92 92)⟩⟩,⟨⟨Z190,Z1546,Z2764,Z4053⟩,⟨Z531,(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z4157⟩,⟨Z816,Z2196,Z3658,Z816⟩,⟨(R u85 Z1156 85),Z2537,Z3957,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1288,Z2642,Z3997⟩,⟨Z403,Z1753,Z2862,(R Z4102 u127 127)⟩,⟨(R Z587 u16 16),Z2011,(R u64 Z3213 64),(R Z587 u16 16)⟩,⟨Z925,(R u101 Z2304 101),Z3775,Z925⟩⟩,⟨⟨Z88,(R Z1389 u92 92),Z2663,Z4017⟩,⟨Z474,Z1800,(R u57 Z2927 57),Z4124⟩,⟨Z660,(R u57 Z2080 57),Z3321,Z660⟩,⟨Z980,Z2374,Z3861,Z980⟩⟩,⟨⟨Z172,(R u32 (R u28 Z1411 28) 32),Z2690,Z4036⟩,⟨Z504,(R Z1865 u108 108),(R u57 Z2952 57),Z4144⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z2164 u108 108) u122 122),Z3463,(R (R Z749 u16 16) u31 31)⟩,⟨(R u85 Z1066 85),(R u64 Z2438 64),Z3931,(R u85 Z1066 85)⟩⟩,⟨⟨Z262,(R (R Z1603 u96 96) u127 127),Z2794,Z4057⟩,⟨Z541,(R u101 Z1936 101),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4163⟩,⟨Z830,(R Z2219 u108 108),Z3670,Z830⟩,⟨(R u85 Z1168 85),Z2565,Z3963,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1336 u92 92) u122 122),Z2647,Z4001⟩,⟨(R u1 Z417 1),Z1760,Z2889,Z4108⟩,⟨(R Z612 u92 92),Z2042,(R u64 (R u32 Z3273 32) 64),(R Z612 u92 92)⟩,⟨Z932,Z2342,Z3782,Z932⟩⟩,⟨⟨(R u65 Z115 65),(R u32 (R u28 Z1395 28) 32),Z2677,Z4022⟩,⟨Z479,Z1812,(R u121 Z2937 121),Z4131⟩,⟨Z678,(R u121 Z2102 121),Z3328,Z678⟩,⟨Z992,Z2395,Z3882,Z992⟩⟩,⟨⟨Z177,(R u85 Z1478 85),Z2697,Z4042⟩,⟨Z510,(R Z1870 u108 108),(R u57 Z3002 57),Z4148⟩,⟨Z772,(R (R Z2169 u108 108) u122 122),Z3560,Z772⟩,⟨(R u85 Z1104 85),(R (R Z2482 u108 108) u128 128),Z3937,(R u85 Z1104 85)⟩⟩,⟨⟨Z305,(R u101 (R u65 Z1704 65) 101),Z2803,Z4063⟩,⟨Z545,Z1957,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R Z4167 u127 127)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2225,Z3712,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1215,Z2580,Z3978,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1340 u92 92) u122 122),Z2651,Z4009⟩,⟨(R u65 Z447 65),Z1771,(R Z2906 u128 128),(R Z4113 u127 127)⟩,⟨(R (R Z616 u92 92) u108 108),Z2051,(R u64 (R u32 Z3279 32) 64),(R (R Z616 u92 92) u108 108)⟩,⟨Z956,Z2359,Z3789,Z956⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u28 Z1400 28) 32),Z2682,Z4026⟩,⟨Z491,Z1817,(R u121 Z2941 121),Z4135⟩,⟨Z698,Z2128,Z3412,Z698⟩,⟨(R Z1036 u92 92),Z2406,(R Z3917 u127 127),(R Z1036 u92 92)⟩⟩,⟨⟨Z183,Z1533,(R u101 (R u85 Z2736 85) 101),Z4047⟩,⟨Z522,(R u101 Z1891 101),(R u57 Z3015 57),(R Z4153 u127 127)⟩,⟨Z804,Z2192,Z3620,Z804⟩,⟨(R u85 Z1110 85),(R (R Z2487 u108 108) u128 128),Z3945,(R u85 Z1110 85)⟩⟩,⟨⟨Z334,Z1726,Z2813,Z4085⟩,⟨Z550,(R u37 Z1972 37),(R u121 Z3138 121),Z550⟩,⟨Z883,Z2232,Z3718,Z883⟩,⟨Z1235,(R Z2589 u122 122),Z3983,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),Z2618,Z3993⟩,⟨(R Z352 u69 69),Z1749,Z2842,Z4098⟩,⟨Z564,(R u101 Z1998 101),(R (R Z3206 u122 122) u128 128),Z564⟩,⟨Z922,Z2276,Z3752,Z922⟩⟩,⟨⟨(R u65 Z69 65),Z1384,Z2659,Z4014⟩,⟨Z469,Z1796,(R u57 Z2921 57),Z4121⟩,⟨Z645,Z2064,Z3317,Z645⟩,⟨Z970,Z2370,Z3835,Z970⟩⟩,⟨⟨Z156,(R u32 (R u28 Z1406 28) 32),Z2687,Z4032⟩,⟨Z500,Z1845,(R u57 Z2948 57),(R Z4140 u127 127)⟩,⟨Z724,Z2141,Z3451,Z724⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2417,Z3924,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z247,(R Z1547 u96 96),Z2777,Z4054⟩,⟨Z532,Z1905,(R u121 Z3040 121),(R Z4160 u127 127)⟩,⟨Z818,Z2214,Z3663,Z818⟩,⟨(R u85 Z1157 85),Z2541,Z3958,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1296,Z2643,Z3998⟩,⟨Z404,Z1754,(R u64 Z2867 64),Z4105⟩,⟨Z592,Z2018,(R Z3237 u31 31),Z592⟩,⟨Z927,Z2325,Z3776,Z927⟩⟩,⟨⟨(R u1 Z100 1),(R Z1390 u92 92),Z2665,Z4018⟩,⟨Z475,Z1801,(R u57 Z2929 57),Z4128⟩,⟨(R Z665 u69 69),(R u121 Z2093 121),Z3322,(R Z665 u69 69)⟩,⟨Z988,Z2375,Z3868,Z988⟩⟩,⟨⟨Z174,(R u32 (R u28 Z1412 28) 32),Z2691,Z4038⟩,⟨Z505,(R Z1866 u108 108),(R u57 Z2954 57),Z4145⟩,⟨Z751,(R (R Z2166 u108 108) u122 122),Z3467,Z751⟩,⟨(R u85 Z1069 85),Z2465,Z3932,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z294 u69 69),(R u101 (R u65 Z1692 65) 101),Z2796,Z4058⟩,⟨Z542,(R u101 Z1937 101),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4164 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2220 u108 108),Z3707,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1169 85),Z2567,Z3965,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1337 u92 92) u122 122),Z2648,Z4002⟩,⟨(R u65 Z434 65),Z1761,Z2897,Z4110⟩,⟨(R Z613 u108 108),Z2043,(R u64 (R u32 Z3274 32) 64),(R Z613 u108 108)⟩,⟨Z934,Z2347,Z3783,Z934⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1396 28),Z2678,Z4023⟩,⟨Z480,Z1813,(R u121 Z2938 121),(R Z4132 u127 127)⟩,⟨(R (R Z692 u16 16) u30 30),(R u121 Z2106 121),Z3338,(R (R Z692 u16 16) u30 30)⟩,⟨(R u28 Z997 28),Z2399,Z3885,(R u28 Z997 28)⟩⟩,⟨⟨Z178,(R u85 Z1481 85),(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57),Z4150⟩,⟨Z773,Z2170,Z3569,Z773⟩,⟨(R u85 Z1106 85),(R (R Z2484 u108 108) u128 128),(R Z3939 u127 127),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1712,Z2806,(R Z4064 u127 127)⟩,⟨Z546,Z1958,Z3105,Z546⟩,⟨(R u85 (R u65 Z868 65) 85),Z2226,Z3713,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1218,Z2583,(R Z3980 u127 127),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1341,Z2653,Z4010⟩,⟨Z455,Z1773,(R Z2907 u128 128),Z4114⟩,⟨(R (R Z617 u92 92) u108 108),Z2054,(R u64 (R u32 Z3280 32) 64),(R (R Z617 u92 92) u108 108)⟩,⟨Z957,Z2361,Z3791,Z957⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u28 Z1401 28) 32),Z2683,Z4027⟩,⟨Z495,Z1818,(R u121 Z2942 121),Z4136⟩,⟨Z700,Z2135,Z3424,Z700⟩,⟨(R Z1037 u92 92),Z2409,Z3918,(R Z1037 u92 92)⟩⟩,⟨⟨Z184,Z1536,(R u101 (R u85 Z2742 85) 101),Z4048⟩,⟨Z525,(R u101 Z1894 101),(R u121 Z3027 121),Z4154⟩,⟨Z807,Z2193,Z3652,Z807⟩,⟨(R u85 Z1111 85),Z2488,Z3949,(R u85 Z1111 85)⟩⟩,⟨⟨Z336,Z1727,Z2823,Z4086⟩,⟨Z554,(R u101 Z1985 101),Z3158,Z554⟩,⟨Z896,Z2233,Z3719,Z896⟩,⟨(R u57 Z1239 57),(R Z2591 u122 122),Z3984,(R u57 Z1239 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
