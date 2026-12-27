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
private def s2753263 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015642808479) (lf 139104060407996) (lf 9518817198302440767492)) (node (lf 46731190542357) (lf 14430134419) (lf 3391845) (lf 46731190542357)) (node (lf 8191210140627843072142) (lf 15101321425) (lf 14362001443) (lf 8191210140627843072142)) (node (lf 12684992677) (lf 139104396091597) (lf 15033983072) (lf 12684992677))) (node (node (lf 13221666949) (lf 7822338331541218279556) (lf 925793) (lf 13221666949)) (node (lf 1237015) (lf 15101255893) (lf 9664225296) (lf 1237015)) (node (lf 1859747) (lf 1044961022799544484) (lf 1335422) (lf 1859747)) (node (lf 132503030800529) (lf 132507192107241) (lf 138551887888456) (lf 132503030800529))) (node (node (lf 92919001325701) (lf 12101532530700077006856) (lf 3522845) (lf 92919001325701)) (node (lf 118209782161559) (lf 1117010369560772760) (lf 10201423896) (lf 118209782161559)) (node (lf 88858040197222780681601030) (lf 66527500754985) (lf 12080144436) (lf 88858040197222780681601030)) (node (lf 99517749035156) (lf 2023603) (lf 126458870415456) (lf 99517749035156))) (node (node (lf 927837190414786694) (lf 6376005711) (lf 3375445) (lf 927837190414786694)) (node (lf 120407194820755) (lf 139103322218653) (lf 138548935098396) (lf 120407194820755)) (node (lf 792726454291169416) (lf 132506789388457) (lf 117659958689846) (lf 792726454291169416)) (node (lf 434201) (lf 16712130775) (lf 136354877866086) (lf 434201)))) (node (node (node (lf 1597573) (lf 680003) (lf 8523849825) (lf 1597573)) (node (lf 46732801122309) (lf 12544200348022960848916) (lf 3408231) (lf 46732801122309)) (node (lf 123705863954585) (lf 1013431976714698912) (lf 15301640227) (lf 123705863954585)) (node (lf 1433647) (lf 9298240007368015970476) (lf 16107044931) (lf 1433647))) (node (node (lf 2617434119) (lf 56630687899719) (lf 3227907) (lf 2617434119)) (node (lf 47832447000599) (lf 16711868617) (lf 10200834072) (lf 47832447000599)) (node (lf 99517413531813) (lf 108203214782563847118569510) (lf 109962437656616) (lf 99517413531813)) (node (lf 12282405043) (lf 132507057660081) (lf 15772319828) (lf 12282405043))) (node (node (lf 15944059559941) (lf 1794253) (lf 3522869) (lf 15944059559941)) (node (lf 118209782145159) (lf 9224371956933029675162) (lf 138548666662936) (lf 118209782145159)) (node (lf 100616656707719) (lf 66527500738601) (lf 123157382692916) (lf 100616656707719)) (node (lf 105015642742935) (lf 1859763) (lf 136354475212896) (lf 105015642742935))) (node (node (lf 7674638256168252850312) (lf 14966972615) (lf 3539285) (lf 7674638256168252850312)) (node (lf 1279072873654468628) (lf 69825498701911) (lf 136350046027806) (lf 1279072873654468628)) (node (lf 1044931881915941000) (lf 136905372803241) (lf 12214689846) (lf 1044931881915941000)) (node (lf 991273) (lf 2039929) (lf 16108052592) (lf 991273)))) (node (node (node (lf 1335443) (lf 1859779) (lf 1040497) (lf 1335443)) (node (lf 117110136283283) (lf 1761367) (lf 3309935) (lf 117110136283283)) (node (lf 725166411895472272) (lf 8634112179769926238370) (lf 1925283) (lf 725166411895472272)) (node (lf 16040468655) (lf 69826438291535) (lf 16913031292) (lf 16040468655))) (node (node (lf 11208417415) (lf 127007486189767) (lf 3350935) (lf 11208417415)) (node (lf 47832447049751) (lf 15101239449) (lf 100065759117336) (lf 47832447049751)) (node (lf 125905424130181) (lf 8781695141208057757862) (lf 125355600674856) (lf 125905424130181)) (node (lf 12282388627) (lf 1085498367650955440) (lf 14228111444) (lf 12282388627))) (node (node (lf 1171471) (lf 1053962173398220994) (lf 3408201) (lf 1171471)) (node (lf 1261021641035644936) (lf 53332555767837) (lf 100066027552796) (lf 1261021641035644936)) (node (lf 127005875298439) (lf 132506789404901) (lf 15772057652) (lf 127005875298439)) (node (lf 1107986125593821334) (lf 7852564565) (lf 15772450916) (lf 1107986125593821334))) (node (node (lf 10134659219) (lf 1712209) (lf 3473751) (lf 10134659219)) (node (lf 1302559) (lf 52232641437727) (lf 12080021539) (lf 1302559)) (node (lf 1532079) (lf 893035) (lf 138550679928886) (lf 1532079)) (node (lf 16845889723) (lf 16980599003) (lf 1032299) (lf 16845889723)))) (node (node (node (lf 9463472261) (lf 46734143692805) (lf 1024113) (lf 9463472261)) (node (lf 99516339626117) (lf 12618104422856248672278) (lf 3219847) (lf 99516339626117)) (node (lf 811043) (lf 107598678058756990325784612) (lf 16644333688) (lf 811043)) (node (lf 16040583343) (lf 132507191861423) (lf 13422649416) (lf 16040583343))) (node (node (lf 40133852274697) (lf 1646665) (lf 3211543) (lf 40133852274697)) (node (lf 100615582834835) (lf 15101141145) (lf 117657945423896) (lf 100615582834835)) (node (lf 8412490009117514285188) (lf 66527500755045) (lf 136350717116456) (lf 8412490009117514285188)) (node (lf 11363716796102272647188) (lf 811059) (lf 136353804124246) (lf 11363716796102272647188))) (node (node (lf 96217938927759) (lf 14832738501) (lf 3244363) (lf 96217938927759)) (node (lf 720660063086346376) (lf 139103322218715) (lf 125354795368476) (lf 720660063086346376)) (node (lf 22542605918217) (lf 132506789404841) (lf 12080627764) (lf 22542605918217)) (node (lf 450601) (lf 8523800663) (lf 15301853284) (lf 450601))) (node (node (lf 15944596496403) (lf 132506252353737) (lf 3211615) (lf 15944596496403)) (node (lf 88521357615247) (lf 123710025097375) (lf 1597603) (lf 88521357615247)) (node (lf 1053944579064430754) (lf 1958123) (lf 14228676692) (lf 1053944579064430754)) (node (lf 139100905971885) (lf 139104127525053) (lf 16107159664) (lf 139100905971885))))) (node (node (node (node (lf 1106053) (lf 105015844126878) (lf 8523833455) (lf 1106053)) (node (lf 46732801155093) (lf 1744981) (lf 3457381) (lf 46732801155093)) (node (lf 8191210140077751713934) (lf 15101321377) (lf 14362632278) (lf 8191210140077751713934)) (node (lf 15906218149) (lf 139104396091565) (lf 15301640259) (lf 15906218149))) (node (node (lf 13221798021) (lf 8412634141899923931268) (lf 3162371) (lf 13221798021)) (node (lf 47830433718291) (lf 16711868629) (lf 136349106503696) (lf 47830433718291)) (node (lf 1351717) (lf 1062977070777794724) (lf 98967321215016) (lf 1351717)) (node (lf 797232803100295312) (lf 132507192107185) (lf 13422805064) (lf 797232803100295312))) (node (node (lf 92919001391241) (lf 12175328519692063703106) (lf 3440927) (lf 92919001391241)) (node (lf 100615985488019) (lf 6376104027) (lf 15771828248) (lf 100615985488019)) (node (lf 100617059377319) (lf 57731273269289) (lf 109963242962996) (lf 100617059377319)) (node (lf 103366241058964) (lf 2056419) (lf 15033262176) (lf 103366241058964))) (node (node (lf 1187857) (lf 6375989319) (lf 3391829) (lf 1187857)) (node (lf 837756402579759250) (lf 139103053717661) (lf 10470015004) (lf 837756402579759250)) (node (lf 1044931881915957412) (lf 136904835899561) (lf 123157516910646) (lf 1044931881915957412)) (node (lf 991285) (lf 16712130743) (lf 138553901154406) (lf 991285)))) (node (node (node (lf 1204359) (lf 811075) (lf 1040509) (lf 1204359)) (node (lf 83417800140907063963435012) (lf 12544308438262509879316) (lf 3457383) (lf 83417800140907063963435012)) (node (lf 123705863954577) (lf 1859683) (lf 15302156388) (lf 123705863954577)) (node (lf 7449468967) (lf 1957999) (lf 16643981379) (lf 7449468967))) (node (node (lf 4764917767) (lf 47833655336967) (lf 3252619) (lf 4764917767)) (node (lf 47830836371475) (lf 16711868569) (lf 10939990040) (lf 47830836371475)) (node (lf 125905692598437) (lf 128108608413863) (lf 116559507521576) (lf 125905692598437)) (node (lf 12550840499) (lf 1085498367919587536) (lf 131955623329876) (lf 12550840499))) (node (node (lf 42333143965709) (lf 1695939) (lf 3506487) (lf 42333143965709)) (node (lf 1253401) (lf 1810525) (lf 10201579544) (lf 1253401)) (node (lf 127005875314855) (lf 57731139051561) (lf 125356405981236) (lf 127005875314855)) (node (lf 855784546461073558) (lf 1126035161941164210) (lf 138553498501216) (lf 855784546461073558))) (node (node (lf 7674638256168252833928) (lf 16040714439) (lf 3359063) (lf 7674638256168252833928)) (node (lf 1279072873654419468) (lf 69825498701855) (lf 10604232734) (lf 1279072873654419468)) (node (lf 1433773) (lf 132506789159081) (lf 15772074038) (lf 1433773)) (node (lf 991257) (lf 16712122600) (lf 16643981419) (lf 991257)))) (node (node (node (lf 1597587) (lf 1613893) (lf 1040481) (lf 1597587)) (node (lf 86321931657349) (lf 52232641372183) (lf 3482023) (lf 86321931657349)) (node (lf 1335331) (lf 1876069) (lf 16107044899) (lf 1335331)) (node (lf 12819226791) (lf 110621361578709332567638062) (lf 1032259) (lf 12819226791))) (node (node (lf 13355901063) (lf 8486466157489772093634) (lf 3547567) (lf 13355901063)) (node (lf 47832446984199) (lf 16711852233) (lf 10201096216) (lf 47832446984199)) (node (lf 125906229502117) (lf 9076843046387410583718) (lf 126455112319016) (lf 125906229502117)) (node (lf 1482805) (lf 1085497268139327664) (lf 123159664394326) (lf 1482805))) (node (node (lf 17043571204103) (lf 1679437) (lf 3457353) (lf 17043571204103)) (node (lf 10268893333) (lf 51132995575837) (lf 10469531676) (lf 10268893333)) (node (lf 6715398561535624495238) (lf 128108608659625) (lf 131953475846196) (lf 6715398561535624495238)) (node (lf 1107989974220062870) (lf 7852433461) (lf 131956697071716) (lf 1107989974220062870))) (node (node (lf 10403094675) (lf 62128917192777) (lf 3490135) (lf 10403094675)) (node (lf 1288046537603203086) (lf 69825364418591) (lf 12214255651) (lf 1288046537603203086)) (node (lf 1925295) (lf 909419) (lf 12214845494) (lf 1925295)) (node (lf 9224227824150620029082) (lf 16980598971) (lf 1925246) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 125907840344261) (lf 1024097) (lf 10000343173)) (node (lf 117110136348821) (lf 12618104419007622332438) (lf 3416479) (lf 117110136348821)) (node (lf 1351843) (lf 107598678076773038304034852) (lf 16912449571) (lf 1351843)) (node (lf 8781505959783715618958) (lf 1974385) (lf 15772221512) (lf 8781505959783715618958))) (node (node (lf 40134926082057) (lf 12101532530700077023300) (lf 3375385) (lf 40134926082057)) (node (lf 87421443301511) (lf 16711950489) (lf 123155503644696) (lf 87421443301511)) (node (lf 1368103) (lf 57731273498697) (lf 138549740404776) (lf 1368103)) (node (lf 103915996881045) (lf 111830139851395718072385586) (lf 138552827412566) (lf 103915996881045))) (node (node (lf 113811198713999) (lf 15906480325) (lf 3260747) (lf 113811198713999)) (node (lf 17044376608787) (lf 139103322218709) (lf 126454307012636) (lf 17044376608787)) (node (lf 2751766537) (lf 136904835915945) (lf 12214362166) (lf 2751766537)) (node (lf 450585) (lf 7986798679) (lf 15435915366) (lf 450585))) (node (node (lf 46731190509587) (lf 132506252353681) (lf 3318163) (lf 46731190509587)) (node (lf 105014166282395) (lf 1004422578034032798) (lf 13422362659) (lf 105014166282395)) (node (lf 11879686309) (lf 1925347) (lf 14362001475) (lf 11879686309)) (node (lf 139100905971869) (lf 139105000063196) (lf 138555109113976) (lf 139100905971869))))) (node (node (node (node (lf 1204357) (lf 565315) (lf 14093884496544902529118) (lf 1204357)) (node (lf 46731190509573) (lf 51132995510293) (lf 3506533) (lf 46731190509573)) (node (lf 88521357631641) (lf 15101305041) (lf 15033172003) (lf 88521357631641)) (node (lf 12684992653) (lf 139104127590605) (lf 15435874371) (lf 12684992653))) (node (node (lf 1105927) (lf 1630279) (lf 3187075) (lf 1105927)) (node (lf 47830836387863) (lf 16711950551) (lf 9664708624) (lf 47830836387863)) (node (lf 55528088969221) (lf 108203214782563847118798918) (lf 100066832859176) (lf 55528088969221)) (node (lf 1080961229026328744) (lf 132507057856721) (lf 117661971955796) (lf 1080961229026328744))) (node (node (lf 110512261243017) (lf 1695949) (lf 3522847) (lf 110512261243017)) (node (lf 118209782145171) (lf 6241869851) (lf 131951596797976) (lf 118209782145171)) (node (lf 96218610196615) (lf 62129454227529) (lf 116560312827956) (lf 96218610196615)) (node (lf 1499191) (lf 2056403) (lf 15772418144) (lf 1499191))) (node (node (lf 7674638247921714299016) (lf 7449862223) (lf 3473749) (lf 7674638247921714299016)) (node (lf 981886983818403986) (lf 139103053652125) (lf 10603487262) (lf 981886983818403986)) (node (lf 1044928033423917192) (lf 128108474212521) (lf 125356540198966) (lf 1044928033423917192)) (node (lf 3557105689) (lf 16577781943) (lf 15436071014) (lf 3557105689)))) (node (node (node (lf 1335431) (lf 1614019) (lf 1040505) (lf 1335431)) (node (lf 99516071190675) (lf 12544308434414017740820) (lf 3506535) (lf 99516071190675)) (node (lf 123705863938201) (lf 6913040483) (lf 15435874339) (lf 123705863938201)) (node (lf 11879702695) (lf 69826572574823) (lf 16644595832) (lf 11879702695))) (node (node (lf 10134560903) (lf 56630687948871) (lf 3293443) (lf 10134560903)) (node (lf 47832446984211) (lf 15101239497) (lf 92369177608216) (lf 47832446984211)) (node (lf 99517145063557) (lf 9076870068535266394310) (lf 117659019165736) (lf 99517145063557)) (node (lf 12148170899) (lf 1085498367919587504) (lf 136353669906516) (lf 12148170899))) (node (node (lf 774704907479523460) (lf 1794255) (lf 3547567) (lf 774704907479523460)) (node (lf 1677910037) (lf 51133398294557) (lf 86871887822876) (lf 1677910037)) (node (lf 100617059360903) (lf 66528037642281) (lf 126455917625396) (lf 100617059360903)) (node (lf 1107989974220161190) (lf 8121131093) (lf 15033417824) (lf 1107989974220161190))) (node (node (lf 1543675923) (lf 16040714383) (lf 3408215) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 52232909938719) (lf 11274616867) (lf 8117288054694580748428)) (node (lf 1532077) (lf 136904835670185) (lf 131953610063926) (lf 1532077)) (node (lf 12819341499) (lf 2056315) (lf 16644923512) (lf 12819341499)))) (node (node (node (lf 873787397950718084) (lf 46734412161093) (lf 8389599329) (lf 873787397950718084)) (node (lf 99516339658901) (lf 12618104422856248672326) (lf 3391859) (lf 99516339658901)) (node (lf 303139) (lf 107598678076773038304280644) (lf 16107462768) (lf 303139)) (node (lf 16040452263) (lf 132507192058063) (lf 1597566) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 7896134315035445444742) (lf 3293455) (lf 7305658333200028598407)) (node (lf 84022336846697872777953286) (lf 16711852185) (lf 109961363914776) (lf 84022336846697872777953286)) (node (lf 125906229436549) (lf 9076870068535266164902) (lf 15771959336) (lf 125906229436549)) (node (lf 29140480991253) (lf 974931) (lf 15772336214) (lf 29140480991253))) (node (node (lf 9961593105863934074886) (lf 6241755205) (lf 3490121) (lf 9961593105863934074886)) (node (lf 10805780629) (lf 68725718556701) (lf 109961632350236) (lf 10805780629)) (node (lf 1384489) (lf 136905372803303) (lf 136351522422836) (lf 1384489)) (node (lf 450613) (lf 8121147479) (lf 136354743648356) (lf 450613))) (node (node (lf 14161191059) (lf 132506252353743) (lf 3539287) (lf 14161191059)) (node (lf 1288081172555055126) (lf 105785658228184424664121374) (lf 1597475) (lf 1288081172555055126)) (node (lf 1532067) (lf 876643) (lf 13422362691) (lf 1532067)) (node (lf 139100906021045) (lf 2072701) (lf 136355548954736) (lf 139100906021045)))) (node (node (node (lf 11074084997) (lf 125908377247941) (lf 991345) (lf 11074084997)) (node (lf 117110136283269) (lf 12618104422856248573974) (lf 3383707) (lf 117110136283269)) (node (lf 1368227) (lf 1062977070778040516) (lf 16912769148) (lf 1368227)) (node (lf 132503030849705) (lf 7584211053) (lf 131954818023496) (lf 132503030849705))) (node (node (lf 92919001325703) (lf 12101424440460528091144) (lf 3408153) (lf 92919001325703)) (node (lf 100615985504407) (lf 16711753881) (lf 125354526933016) (lf 100615985504407)) (node (lf 56628540153895) (lf 57731273498665) (lf 11275321384) (lf 56628540153895)) (node (lf 103366241173668) (lf 2056439) (lf 14362329174) (lf 103366241173668))) (node (node (lf 113810124955783) (lf 8707854109071898083468) (lf 3293515) (lf 113810124955783)) (node (lf 87421711769747) (lf 139103322218701) (lf 131951865233436) (lf 87421711769747)) (node (lf 97318121824421) (lf 136905372803301) (lf 109963377180726) (lf 97318121824421)) (node (lf 991287) (lf 7986667575) (lf 15772467302) (lf 991287))) (node (node (lf 46732801122323) (lf 5839167571) (lf 3514795) (lf 46732801122323)) (node (lf 8191075032088930599054) (lf 1843297) (lf 14227767331) (lf 8191075032088930599054)) (node (lf 12685025453) (lf 1941613) (lf 14362894422) (lf 12685025453)) (node (lf 139100905906333) (lf 139105000063164) (lf 16644030584) (lf 139100905906333))))) (node (node (node (node (lf 1335429) (lf 581699) (lf 8523849849) (lf 1335429)) (node (lf 46732801187861) (lf 12544308438262509879364) (lf 3359079) (lf 46732801187861)) (node (lf 123705863954589) (lf 15101206689) (lf 15033720928) (lf 123705863954589)) (node (lf 15906349229) (lf 139104127590573) (lf 1925187) (lf 15906349229))) (node (node (lf 2617368583) (lf 47834058006599) (lf 3195139) (lf 2617368583)) (node (lf 47830433718279) (lf 15101255833) (lf 85772107743256) (lf 47830433718279)) (node (lf 55528894275589) (lf 108203214755541699262988326) (lf 11274838056) (lf 55528894275589)) (node (lf 3691421747) (lf 132507057856689) (lf 123159530176596) (lf 3691421747))) (node (node (lf 1155085) (lf 1679555) (lf 3309863) (lf 1155085)) (node (lf 100615985488007) (lf 6376087579) (lf 136349643374616) (lf 100615985488007)) (node (lf 127005338443943) (lf 66527500738633) (lf 117659824472116) (lf 127005338443943)) (node (lf 11437512780695877238806) (lf 2056371) (lf 131956428636256) (lf 11437512780695877238806))) (node (node (lf 7674638256168252850316) (lf 14027448519) (lf 3490133) (lf 7674638256168252850316)) (node (lf 51129237069845) (lf 1826911) (lf 123155906297886) (lf 51129237069845)) (node (lf 1044931881915957384) (lf 136905372803273) (lf 126456051843126) (lf 1044931881915957384)) (node (lf 335897) (lf 16577650871) (lf 16107044971) (lf 335897)))) (node (node (node (lf 1597575) (lf 1630403) (lf 8523751521) (lf 1597575)) (node (lf 99516339626131) (lf 990909030104334484) (lf 3285391) (lf 99516339626131)) (node (lf 123705863905425) (lf 15504023779) (lf 1925155) (lf 123705863905425)) (node (lf 12819243183) (lf 62129856897071) (lf 16912449603) (lf 12819243183))) (node (node (lf 13355786375) (lf 56630687883271) (lf 3326211) (lf 13355786375)) (node (lf 47830836371463) (lf 16711950549) (lf 98966247473176) (lf 47830836371463)) (node (lf 125906229469349) (lf 9076870068535266394278) (lf 123156577386536) (lf 125906229469349)) (node (lf 12550856883) (lf 1085498367919390896) (lf 138552693194836) (lf 12550856883))) (node (node (lf 918828892453707908) (lf 1794243) (lf 3375433) (lf 918828892453707908)) (node (lf 1677910025) (lf 68725987057749) (lf 10469269532) (lf 1677910025)) (node (lf 127005875364007) (lf 66527500509225) (lf 12080472116) (lf 127005875364007)) (node (lf 1107989974220161174) (lf 8389566549) (lf 15301697636) (lf 1107989974220161174))) (node (node (lf 1812127763) (lf 8781650092566125265038) (lf 3424599) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 69825364418639) (lf 11275624488) (lf 8117414157133615939732)) (node (lf 1925293) (lf 9150634525732254580904) (lf 136351656640566) (lf 1925293)) (node (lf 12819325083) (lf 8523833435) (lf 16912449643) (lf 12819325083)))) (node (node (node (lf 1409359877) (lf 55531042054213) (lf 1024121) (lf 1409359877)) (node (lf 99516071190661) (lf 12617996332616565440534) (lf 3449251) (lf 99516071190661)) (node (lf 319523) (lf 107598678076773038304280612) (lf 16643981347) (lf 319523)) (node (lf 12819226767) (lf 132507192058031) (lf 123158724870216) (lf 12819226767))) (node (node (lf 1122313) (lf 8486466154191170060422) (lf 3178773) (lf 1122313)) (node (lf 87421443301523) (lf 16711950537) (lf 116558433779736) (lf 87421443301523)) (node (lf 6641602578041397330052) (lf 1908841) (lf 131952670539816) (lf 6641602578041397330052)) (node (lf 3557072917) (lf 1007715) (lf 131955757547606) (lf 3557072917))) (node (node (lf 113809185431687) (lf 7315628109) (lf 3195211) (lf 113809185431687)) (node (lf 10268876937) (lf 105181121531399715726917660) (lf 123155772080156) (lf 10268876937)) (node (lf 2751782949) (lf 132506789404873) (lf 138550545711156) (lf 2751782949)) (node (lf 3691421721) (lf 8523800679) (lf 138553766936676) (lf 3691421721))) (node (node (lf 1220629) (lf 132506252353741) (lf 3277149) (lf 1220629)) (node (lf 1288081172555022350) (lf 123710025195679) (lf 1335363) (lf 1288081172555022350)) (node (lf 1925307) (lf 1941739) (lf 14227767363) (lf 1925307)) (node (lf 139100906021021) (lf 8389501021) (lf 138554572243056) (lf 139100906021021)))) (node (node (node (lf 11074183301) (lf 125908377182341) (lf 991329) (lf 11074183301)) (node (lf 7822122132367603810436) (lf 122609976533143) (lf 3506559) (lf 7822122132367603810436)) (node (lf 1466531) (lf 1062977070778040484) (lf 1032227) (lf 1466531)) (node (lf 132503030833321) (lf 62129856946257) (lf 136352864600136) (lf 132503030833321))) (node (node (lf 110512261111943) (lf 12101532526851584983048) (lf 3522841) (lf 110512261111943)) (node (lf 100615582834823) (lf 1008923978503880856) (lf 126454038577176) (lf 100615582834823)) (node (lf 56628540137479) (lf 62129454243913) (lf 100067638165556) (lf 56628540137479)) (node (lf 103366241173652) (lf 2023651) (lf 125359358771296) (lf 103366241173652))) (node (node (lf 113811198828687) (lf 1695823) (lf 3342667) (lf 113811198828687)) (node (lf 120407194837147) (lf 123709890863261) (lf 136349911810076) (lf 120407194837147)) (node (lf 128104447385737) (lf 132506789388489) (lf 116560447045686) (lf 128104447385737)) (node (lf 434217) (lf 16712130791) (lf 131956831289446) (lf 434217))) (node (node (lf 15944596496389) (lf 14698586323) (lf 3375461) (lf 15944596496389)) (node (lf 8191210140627843104918) (lf 6510338141) (lf 14228414548) (lf 8191210140627843104918)) (node (lf 15906250925) (lf 139104396091621) (lf 15033172035) (lf 15906250925)) (node (lf 105015911309471) (lf 139104999932092) (lf 16912466044) (lf 105015911309471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a300c2290529 0x73a0e5c1cb0782 0x9f414c41d38352 0x120624d84808c07) (w 0xa5e14e83b5052d 0x113c14ec49d08d5 0xf041e4832e876b 0x13c02b80648c0b)) (q (w 0x25c00a405784a2 0xdfc2a54065811a 0xfea303c5530aae 0xc341924609877a) (w 0xaf415d85968c17 0x183e15c859e8c1b 0x12ea308c60d0b92 0x131c309c4b5056e))) (q (q (w 0x127423046118c22 0xa54144861588d6 0x1854146428984fa 0x9f41e682950c2f) (w 0x186e08484e88c33 0x1876245849308e1 0x173230fc49b08c5 0x5e2310c5a30572)) (q (w 0x46c094812f0ba2 0x18661ea86188c47 0x6fa05ac4390169 0x41407e44398782) (w 0x189e1bf84008c4b 0xffa314c1490395 0xf642fe462b83f6 0x14642c680148c5b)))) (q (q (q (w 0x18c61c084008c5f 0x124c23242e585ca 0xc6414686338906 0x18de0fd81be8c6b) (w 0x132a31cc1430395 0x11f4233463b8826 0x43408284e688cf 0x46c08e8164820b)) (q (w 0x18fe24e84868c7b 0x10442fa464188fe 0x18aa322c5fd0c87 0x67c1d9464785c2) (w 0xf9c0e846498706 0x18de0d486368c97 0x193605f80b90029 0x5e2327c5950ae6))) (q (q (w 0x6fc328c1f503f2 0x19560d481c08ca7 0x195e1ec82e90529 0x1966231849b08a1) (w 0xe1418f465b8476 0x7dc0fe8178870b 0x7f6218842e83ef 0x6fc0ff818102f1)) (q (w 0x10be0d481d30382 0x112c218c47d08e5 0x23e04786368897 0x18da32ec1af02f1) (w 0xf7414a40998132 0x11f422a465f84fa 0x10fe219843e8cc3 0x198e0f081db0a7d))))) (q (q (q (q (w 0x2332c217050d 0xeaa214c42b0852 0xd2c11f442b84e2 0x85c2a546678076) (w 0x85c2ae46698a86 0x19740e7466b8aca 0x6f20e7c11d029e 0x51c0bc465d8352)) (q (w 0x10ce21984488cdb 0x8fa224c2730475 0x1164121403b8076 0x85c1a2823a88b3) (w 0x19c61ef83ea8cdf 0x10842fc432b8656 0x19d600f81be8ce7 0x114a0c0c181037d))) (q (q (w 0x196414644538926 0xe1e1c3831e8cb3 0x108e21284230001 0x1492212c1db0ac1) (w 0x52292c1db03ce 0x19ca33bc08f0132 0x104c2d846798826 0x19f620985f88cf7)) (q (w 0x194a33fc4130a79 0x54e08e81530352 0x194e20d84210bed 0xa6a021c04300d1) (w 0x71e1ee81c70896 0x1732021c1a10085 0x10642e3444b8576 0x1a0e24e847e8d03)))) (q (q (q (w 0xede19283b70809 0x101611482f3052d 0x6f2268c08109a1 0x5fc1fe83c702f6) (w 0x1a161aa83ea82ff 0x5b4101468787be 0x19d432e468982d6 0x31431746758352)) (q (w 0x180c30a828a8d17 0x1a3e23e848c8d1b 0x1152348c3d10519 0x4e40de44558d1e) (w 0x12220b6c16d0356 0x7c317468f8936 0x6a40df865d00e2 0xed61da823e8d27))) (q (q (w 0xee423e848d064d 0x56c18c447388e6 0x1274227847f047e 0x11cc0e3415b890e) (w 0xc520e3c3db0536 0xdf41fe444f8c66 0x11f6249848a88e7 0x742231c68f08c5)) (q (w 0x122e09d84878142 0x6fa241c4930905 0x1dc1ff8493878e 0x1a3e143828d0596) (w 0x48c1e384730635 0xff2239c1c3037e 0x8a42ce469586fe 0x1a0c23546978b6e)))))) (q (q (q (q (q (w 0x8a410b829b0632 0xf240de4683861a 0x1a6e1e481c08d33 0x80a0fec1fd0001) (w 0x102c2fe469d83da 0x1a8609a81c08d3f 0xa3414380e701e9 0x127424b84610886)) (q (w 0x85c14c846b08de 0x742221c3d104fa 0x11ae0d481d30326 0xe0c0e983bd07f9) (w 0x11ac0bc446f8d12 0x12761de83f3092f 0x11bc09c837f07fa 0x1a72237c1a9037a))) (q (q (w 0x702344c1d308d6 0x196411f41818302 0x7a40ec856e8cb3 0xdbc18283b28d3b) (w 0x6f41c181330802 0x7fc0a8865102f2 0x6a40e981d108d6 0x19440bf817882a3)) (q (w 0x74c235815103fe 0x8a4186832682a3 0x137c22185d482ff 0x13a433b86a105e6) (w 0x2f405f80d30c9a 0xf642c681a90142 0xec418380d88c9b 0xaec09c836f003a)))) (q (q (q (w 0xc141d743078572 0xc16183837f07f6 0xc12183c195031a 0xc1c0e5818f0332) (w 0xef41f284110bea 0x7040df865108d6 0x19340d481550302 0x16e42fd85ed0bfa)) (q (w 0x184415885ad054e 0x60615d80cb05fa 0x9a418483f9075d 0x66401a823304ce) (w 0xf940e58197031e 0xd6328846b029a 0xff40c1837f0271 0x6f42378151077a))) (q (q (w 0x19432181a9006a 0x60406a809701ae 0x5542fd85fd0c9a 0x18442c685ed0572) (w 0xac42d680cb05fa 0x1a7c15382bb0b72 0xd60f482bb0d3a 0x6fc235842f0d11)) (q (w 0xf6c0bf40658352 0x1d603a83ca81ab 0x35410b83d102b5 0x12fc25e8229061a) (w 0x53619b868706ba 0x132a018c0310399 0x102c26541518822 0x5460a884c482b7))))) (q (q (q (q (w 0xf6c1e884870d05 0x12fc25e813b02ae 0xf8c343835d029a 0x12dc0a8827d066e) (w 0xfac17e8611055e 0x76425881a907c6 0xd40f481e7098e 0x53415284b8829b)) (q (w 0xd40f481e7098e 0x146415d84aa806b 0xd601a81e903ce 0x15520a6c27d0d19) (w 0xaec0f4803503be 0x55e226844482a3 0xd40a881e7095d 0xf54316403583be))) (q (q (w 0x103420e85f882a3 0x168410b85d682ff 0x66610883108303 0x882119c20f0469) (w 0x8341114221841a 0x83e10782368447 0x4e211ac3770711 0x46c09b41398236)) (q (w 0x74e1f181d2826f 0x50211bc3e307d5 0xdcc1c94141822e 0xc1e290864e860b) (w 0x180206ac33b01a9 0x294202431187b6 0x73e1f281ce86df 0xeda0b6c17502d9)))) (q (q (q (w 0x3c02b417587ae 0xe261ed868280af 0x21c9c42d0001 0x115c1214001884e) (w 0x101622d8242876f 0x90a213c45d0485 0x12541dd424388be 0x113422043bb8936)) (q (w 0x624c8000885b 0x10121dbc499076d 0x11ec21a4405891e 0xe4e23d8392885f) (w 0x52213c47b084d 0x83400a424b8496 0x10d627a8014841b 0x52108c2110029))) (q (q (w 0x93c00a4247848e 0x11062bc8014849f 0x52222c5910029 0x15f400a444d8b2a) (w 0x562c0801488af 0x942009c01304a1 0x24128445b89f2 0x3e00782508013)) (q (w 0x662128c51108b5 0x44c21a41998242 0x8460908210886b 0x1112220c4ff0881) (w 0x148422644458a3a 0x115e2818456889b 0x72a00ac5070029 0xc02b41cf839e))))))) (q (q (q (q (q (q (w 0x15e19d83888007 0x2400780130c5d 0x120418b43898bda 0x2fc05c862e88b7) (w 0x52c1f2833288bb 0x4bc0d681c08667 0x150c114854c88bf 0xbc4176842688df)) (q (w 0x176410b85a285db 0x6a409681c0884f 0x168c1a385d888f7 0x121e20685fe868f) (w 0x7c0de448f882e 0x6fc0b681ab092b 0xfcc1ff416d8356 0x1e603c83928933))) (q (q (w 0x17cc004800f0899 0x12ae1c683248937 0xa1a27ac0c90d15 0x194227cc209040a) (w 0x65608e8379032a 0xa6014802b064d 0xae12a82570635 0xc5212ac37d07f5)) (q (w 0x115a12bc37106ea 0x16d40098009001e 0x13fe20985fc8637 0xfc41c44511883e) (w 0xb9617283888a3b 0xff22bcc4130b45 0x4e432e457d87e6 0xff209cc09903f6)))) (q (q (q (w 0x16060bc86510706 0x126a2c6c61f0519 0x95a24dc5f30026 0x46c0de45918902) (w 0x120418a4595823e 0x6661bd81988c5b 0x16f224ac495037d 0x119c143464d8826)) (q (w 0xf340a6464f890a 0xcae195832e8cef 0xcc134829f0465 0x1a400c804e84d3) (w 0x2540df401980ce 0x3f40cb8060809f 0x18612682f701fe 0x19e29b84110a79))) (q (q (w 0x110a034c40d0a71 0x1a214fc2f307b2 0xfea034c53d0576 0x99c119453786fe) (w 0x1a433f852e84cf 0x1a0e14e860280d3 0x1992195c32b0659 0xc3c18f466587a2)) (q (w 0x1a2e1ae83ea8d13 0x6a41f1803103a5 0x1a3631f80d48063 0x1a7614b861d0649) (w 0x18261bf86090d15 0xcec351c2170c69 0x125a352c3d1061a 0x10041de83f30306))))) (q (q (q (q (w 0x10020c1c65d07fe 0x9e41d9449785b6 0x1aa6227828c8d4f 0x114c11f80cf0535) (w 0xa342308465053a 0x48c02b40cf84fa 0x33c03b80cd0caa 0xf6c13e83d1042e)) (q (w 0xd7403340cd8452 0xadc29480cd0a62 0xa9429682af0a56 0x8dc19b867f0a5e) (w 0x14e40f085230a4a 0x33603484ad03d6 0x334299868700cd 0x1a425681eb0a72))) (q (q (w 0x1a6054829a80cf 0x9ec11e80390941 0x336102820704e2 0x13e211ec6170535) (w 0xfaa167c2cf079e 0x195c2c944a1866e 0x8241038068895b 0x10342c9452387ba)) (q (w 0x14ae13d83088a4b 0x162a296c2790ae9 0x8c419645318a4a 0x336066852c8463) (w 0xcb62bf84130b25 0x163a035c1a100d5 0xec29341a18816 0x148c04186168077)))) (q (q (q (w 0xa94157857b0aee 0x164a293c2050412 0x81c22441a18342 0xdfc18f4449840a) (w 0x134c0fd868e8a5b 0x149c2a0828d0102 0x187c2c782050412 0xaec259852308da)) (q (w 0x20c14644d38afe 0x148e102820907a6 0x149e10482070959 0xc82299c37f0af9) (w 0x5ec1c3457d861e 0x14cc1fe81790786 0xeac1d981910ca2 0x13dc066837f06ba))) (q (q (w 0xcfc25540cd8b0e 0x81c1ef85930b0a 0xd8c01d44ab8416 0x162425583eb066e) (w 0x134c1e88583019a 0x148c2a081a107ea 0x11c430f845308fa 0x15d41ee806908da)) (q (w 0xadc2bd85770966 0x162c15282af0576 0x82410382fd0a4a 0xee196855b040a) (w 0x189a066c29d0959 0xe641d641a183f6 0x12ae0a58164865b 0x12b618a82cb04a9)))))) (q (q (q (q (q (w 0xfb4269c1b50775 0x48c32a83fb0a82 0xb2c03b858f06fa 0xa3416783150632) (w 0xad42bb83d109f2 0xec10582050412 0x11fc2c9865708da 0xf6c104820708c2)) (q (w 0x3361048207019a 0x33419d82bd0ae9 0x8160a581d0819b 0x149c103c2bb0afd) (w 0x112434285888413 0xec1f182bb0afe 0x160a105c47108a6 0x11242c4868b019a))) (q (q (w 0x1614103803b07c6 0x82423884530416 0xaac2bd40cd8aea 0xf8c25082bd019a) (w 0x702066c5310076 0x1952103c12f011a 0x10642d74209825e 0x2400984408417)) (q (w 0x6f2167c5a9001e 0xeb2220c12f0356 0x10040fb8397033a 0x51c0ce816683ef) (w 0x8a40ac823e828f 0x8c09b444981aa 0xc9c0c58140826f 0xc3c199418b864a)))) (q (q (q (w 0x1f404481fc8943 0x3960f780e480fb 0x5820f7c1ed02f1 0x3f200fc01f0036) (w 0xd4c25040e581ca 0x1286209851e81fb 0xa5a02bc27d00ad 0xa5e11480d50c3a)) (q (w 0x19d40df80710869 0xc40e681430ca2 0x6a4287811303a6 0x7c23d44f787c6) (w 0x13ec14b850c803f 0xd6c179850909f3 0x59c280836306da 0x28408b802d0192))) (q (q (w 0xdb41ad84f88a47 0xbcc1f183eb022e 0x117c280850909f3 0x148c21a80c500e2) (w 0x144a00fc0a1003e 0x117e1f1868b0822 0x13f4280829f09f5 0xa7e15782a5056e)) (q (w 0xa7c291c4130a09 0x117c2848139099e 0x284272851f003e 0x11ac1008193031e) (w 0x5b200fc3e302d6 0x284284820309f2 0x32428080c709ca 0x6a40df8071086a))))) (q (q (q (q (w 0x143c00f86510cea 0x7c403a41398226 0x52c0bc84350332 0x143c08981290292) (w 0x12a203ac3e30352 0x13b421a808d03ce 0x147c09c81d100ea 0x6f433a81bf07c6)) (q (w 0x44c287801f0ca2 0xabc28240758352 0x6fc33a809f0826 0xaec291416b8352) (w 0x147c03a800b02d6 0x44c287801f0ca2 0x141417081828017 0x147c09c800b0826))) (q (q (w 0x44c287801f0ca2 0x144c208851e8017 0x2e1f1800b0d16 0x148a00fc45f0a3d) (w 0x13b203ac51f056e 0x44e00584f703ce 0x141428082eb052d 0x2f415d80c109ca)) (q (w 0x12a2060c0a1022e 0x13ec06081138226 0x54c0a7850d00ea 0x6a40e6803103a6) (w 0x143c00f851f0a12 0x7e1f1800b09ee 0x74c00f80d30225 0x5f40b0400b8016)))) (q (q (q (w 0x146c205851e803f 0xc9a005c00b0063 0x46408b83db0452 0x30610b831880eb) (w 0x147a069c119022a 0x25c23d4113881a 0x4662068516822b 0x4e6096801b02c9)) (q (w 0x2c089c1130a2d 0x2c0ee84f28017 0x54e15d814f8a2e 0x5ae00581db09e5) (w 0x13f20a9c1530952 0xad427e416d855e 0x9cc24686610cde 0x143428980d50452))) (q (q (w 0xd6c1b484fb0a12 0x141408b836d06c6 0x12a4155850102a6 0x14b4289418382d6) (w 0x1d4284833f025e 0x197c238847d01aa 0x13f427d82e90452 0xad415e851f0a1a)) (q (w 0x60c1f583bf07be 0x5ac25482ab0a02 0x141400584f3022e 0x4cc1c3411782a6) (w 0x2c0ec84f28267 0x2e0a7811709da 0xfaa08bc07303e5 0x96c110414f86d2)))))))) (q (q (q (q (q (q (q (w 0x2e005803082a7 0xc605f803d01b1 0x13c2069c64101a5 0x19920b5c00b03ae) (w 0x34c03a41838c66 0xdb4286850909f6 0xf4c19b835b06c6 0xf8c1f5800b09e2)) (q (w 0x12a415d811280eb 0x128428240d382d6 0x1412069c0d302d7 0x1d427684a1006a) (w 0x5b408980d309e6 0xfbc1dd407582d6 0x147c03a811881a7 0x78415584a880eb))) (q (q (w 0x1d4280800b09e2 0x1d601182208017 0xeca005c00b0231 0x147a089c38104ee) (w 0x334259400b8016 0x4661ef832a819b 0x1a20a3c359028d 0xf5433b406987ba)) (q (w 0x5b61ac81f682d7 0x64e19883bf0669 0x81a0e9c1e900cd 0xf4402b41e9835a) (w 0x14e401f862e80af 0x2c03f8078807f 0x1fe17081a080f3 0x26c0fd84930c55)))) (q (q (q (w 0x134c146409b85c6 0x6660cc83ca8343 0xc620f8c46301a9 0x18fc22984830892) (w 0x9f4332846108ca 0x10020fbc3d1061a 0x96403a420384b6 0xdfc304831d063e)) (q (w 0x81e1b4823680eb 0xa7e18482790581 0xb8e1ea83db0bc1 0xc34175c2290649) (w 0xe0c0fc8400864b 0xcc61a4853c8657 0xbd61db847905e9 0xcd61ed82290535))) (q (q (w 0x2c21184370115 0x88e111828e8117 0x22a0a2c14502c1 0xe0e05480ad0166) (w 0xb7e13b82df0611 0x7ba1dbc1a9037d 0x3b40778197030a 0x2076c0ff0c4a)) (q (w 0x2c0fe40018016 0x3fe005842881df 0x1f20c2c00b0725 0x5240b3400b8016) (w 0x111c0a0407d807a 0x1b60368029030a 0xd6c1b686970bbd 0xd4c197419786d2))))) (q (q (q (q (w 0x5e20f7c30f0296 0xf1c1f981d10286 0x8dc2b941fd877a 0xf2e18686a28727) (w 0x17321efc3df0bc9 0x104c2e343ef8ce6 0x90a1f7c3ef0822 0x96410140ef81de)) (q (w 0x59c00e81628407 0x64c08e866c803b 0x600080b4823b 0x3ba05ac0970d41) (w 0xf941024215842a 0x27604e828e840b 0x8ca0f7c3e503dd 0x4dc18e428f805e))) (q (q (w 0x24c06c4137863e 0x108e01a80668127 0xeaa214c40d0be5 0x10a42f6443584f6) (w 0xdec1bc8118886f 0xddc1bc84348233 0x5cc0b781a3034a 0x10d420f85c4886b)) (q (w 0x10da08cc1190bda 0x5bc0d2811906aa 0xb4c22c411982e6 0x22e07f808b059a) (w 0xc7a1aac4130be5 0x5dc0b985d10c46 0x19c20bbc37b06ee 0x10a42f6837b86b6)))) (q (q (q (w 0x10342f641198232 0x10de05e81ca886b 0x112621482370bd9 0x85c2f4842b0475) (w 0x15440bb84110676 0x1a4238845303ae 0x9f411484490ad6 0x16a426185b50b36)) (q (w 0xabc15d82a5056e 0x10a42f6837706f2 0x46608c85dd0be6 0x4640bbc4130b89) (w 0x9ec0bb41198be6 0x68c1bb83790756 0x4640b9816f034a 0xe7c19241198be6))) (q (q (w 0xd542e2416f8cde 0x10442f441738846 0x17cc08c817306d2 0x5de1e081bc8233) (w 0x4662f981190869 0x17ca0d1c34303ed 0xeb40d2c5e90822 0x4661bb83790232)) (q (w 0x6920fbc29d0669 0x46629a811906d2 0x46608c815502e5 0x10d20b9c03702cd) (w 0xcc11941198232 0x46608c85f2834b 0x582049c0410125 0xb5a119c13b0246)))))) (q (q (q (q (q (w 0x156216bc40508ee 0xae42d14355881a 0xde615c842686ef 0xeb61bf835f0765) (w 0x18da1d9c40d0995 0x10342f84405812a 0x138c20285728853 0x112608c849c886b)) (q (w 0x21416682d301dd 0x3be21a84ca810b 0x133222fc41f0b99 0x11242b944778212) (w 0x5fc19585370a42 0x11ee1e1831c88f3 0x5e203dc07b0109 0x46400141798232))) (q (q (w 0x73e08c81ce8007 0x19224ec1190ca1 0x46400440658232 0x3e08c800e8013) (w 0x1602009c1190025 0x4640b644a18232 0x3b608c80ec82db 0x7f208ec1190239)) (q (w 0x31c0e541198232 0x74e0aa81d283fb 0x98613182610475 0x402254c6150669) (w 0x17605d805d01ca 0x39629f80830961 0x15f2014c0290315 0x7ac26544b386a6)))) (q (q (q (w 0xd841bf83228987 0x7ac0ee84b08647 0x20431b84e2899b 0x8ac14d44cf80ee) (w 0x134e0e9853c8457 0x47e08f811b0381 0x116417a80db01fd 0x9ec03540db858e)) (q (w 0x7742b9406b821e 0x17643328620858f 0x120c1bc831889cb 0x176418684e508ca) (w 0x9f40e082090246 0x8142f285cd079a 0x1bc00044e58352 0x36c13182f10536))) (q (q (w 0x1ac25280490096 0xa7407480eb008e 0x5fc012803d085a 0xa2c226846908c2) (w 0xc1c2728077011a 0x134c08a84350b9a 0x33416381c5083e 0xf3413e84c30196)) (q (w 0x12f2000c48f07aa 0x135a012c54b0106 0x1562023c10508ee 0x6000804983c6) (w 0x105c2e5404b85fe 0x1be09784b280d7 0x39c057805301e5 0x2fc314405380f6))))) (q (q (q (q (w 0x6740cf817881b7 0x3a6057822a81cf 0x5e2075c12f0cb9 0x1792079c20103fe) (w 0xa6c19a822501fa 0x86421380ff0156 0xf5407482390b26 0x3a42d140ff84fa)) (q (w 0xf5413e807b0572 0x118c14640e98b26 0xae42d1842705d6 0x17640c4830d060a) (w 0x4641ff8537093a 0x3a420e817f0656 0xb2c1ea83cd04fa 0xc1c10285e50a42))) (q (q (w 0x74c29e81a9022a 0xbb424882f10ae6 0x12c2e6810909d6 0x105c2ff843505a6) (w 0x4162c980010986 0x464146853706f1 0x187c0bf832b00a6 0x41423a846d02ae)) (q (w 0x43c27584a505e2 0xb2c1e6827d0212 0x173400085210b26 0x45418384350096) (w 0x14f420b85ff0ae6 0xa32029c4c303a6 0x3fc13881058cb6 0xae42d183090452)))) (q (q (q (w 0x9f422c82f501d2 0xb0c16582e7079a 0xb4c02585cd0b26 0x8142f28001086a) (w 0x105c2ff8115060e 0x74c29e81a90986 0x1272074c0530ae6 0x4ec07584370402)) (q (w 0x148430583290bb2 0x168c213826081ff 0x123433082b908f2 0x99417884eb01fe) (w 0x17942e683d504c6 0x6a408a8307040a 0x3fe2b981d30a7a 0x46411d8537084d))) (q (q (w 0xc24195822904e2 0x114c15c817f0b46 0x14c07f80e908e2 0x45418382050bca) (w 0x148416582e70352 0x105c2ff84c30ae6 0x173400081d30a7a 0x191a000c0490096)) (q (w 0x12e0fd804f078e 0x12c2000c1dd0001 0x374076404f89a2 0x9e41b583b080a7) (w 0x3a616884e281bb 0x139207fc1a90409 0x4541838077083e 0x130c0e9853d0ae6))))))) (q (q (q (q (q (q (w 0x18042d1410f83ba 0x173423f82b9053a 0x43c14282d10632 0x48c07f85e5061a) (w 0x4540e085d9060e 0x15cc07781a90412 0x1dc20b85ff03ba 0x41ea83cd04fa)) (q (w 0x74c29e84c30196 0xa54114837681df 0x118407f829d0bca 0x5ac14585cd0142) (w 0xf541e6827d083e 0x74c29e84c30002 0x43e0ee857301de 0x14f40b5c115060d))) (q (q (w 0x17fa0f1c57303a6 0x188420a82d1086a 0x43e08784c303ba 0x4bc247832302fd) (w 0x8a430c8213084e 0x3fc2f2810f0472 0x3bc0ee857303c6 0x130c0e9853d0002)) (q (w 0x8141e483328003 0x6000804881df 0x7f2087c37d062d 0x3cc31c41d38292) (w 0x5ca0eec1f9093a 0x5ce0688143033a 0x2ee01e80bb01b1 0x852029c0b700a5)))) (q (q (q (w 0x3cc21b40b78432 0x12740c7816083c7 0x21c02380d883fb 0x9d4184404780ee) (w 0x8a41da829483ff 0x3be1ac80ee8403 0x14dc1b0837f08f5 0x10a42068000842b)) (q (w 0x31c061862e8003 0xcd430e80d48187 0x137c04084c6818f 0x135c04084ba8433) (w 0x4a400f81768457 0x5de0dd81fc803f 0x7f62d1836d0725 0x98e2f2835b0725))) (q (q (w 0x72a132c28f02cd 0x5940c7803f00e2 0x5541b2813902c6 0xfe0a1812f0412) (w 0x176409cc363046d 0x3ac01f849c850b 0x14642fd85d50b3e 0xa3e0958386807f)) (q (w 0x6fc09180770c69 0xe5c19742c3837a 0xb4601b823e858f 0x1842169c19d02d1) (w 0xbe417242ed85fa 0x127431842e587e2 0xbe417b80590712 0x1464295827b0086))))) (q (q (q (q (w 0x16617c83888087 0x7ec32382e5053d 0x31a083c1070bf6 0x51c2f080570466) (w 0xec20a3c19d04fa 0x17841cb811d04ce 0x704091815f00ae 0xf431781ad011a)) (q (w 0x7d40ce81470082 0x167c28c8291093a 0x99e17c81fe8467 0x10041f883810712) (w 0xae4195823307fe 0x514317427b8212 0x36404680970376 0x1860708060828b))) (q (q (w 0x7041c4815f0225 0x18bc0d6808d00c2 0x6740a28041007a 0x17ec0848519093a) (w 0xfc41c0838880c3 0x99c03083ff0802 0x6f2030c1090bf6 0x64c11981ab02ba)) (q (w 0xe54324811d0762 0xcd411285e106b2 0x1994230829d0536 0xe2413a82b90b3e) (w 0x9f413d82d905ba 0x17ec021806081c3 0xe641d740438212 0x18624e83f9033a)))) (q (q (q (w 0x23404b805d0c5d 0x9d4030847300bb 0xb6416e838905f2 0x42402585190086) (w 0x6540b3404b8bf6 0x674022836b01ba 0x11628c849d0466 0x25e13e84a90cc9)) (q (w 0x2ec06c80410c5d 0xdfc1b0831e8177 0x5161c38178823b 0x17f20aec2590441) (w 0x1a640a241958822 0x5a40c6849d0882 0xda41c9414582ca 0x6361b482d282d3))) (q (q (w 0xf4423986330d1d 0x98400b808a835b 0x119c32f823f0cca 0x11fc242829d0cc2) (w 0x15c18c80ad0166 0x9f418682290796 0xc6200bc21707a2 0x512045c3d10c9e)) (q (w 0x8820a2c12f0c7a 0x4ec0b241bb870a 0x8ce1e886a8837b 0xc9411d838b0855) (w 0x13c06742598452 0xf440a783bd0c8e 0x8a41ed84b1042e 0x6b2067c37b0ace)))))) (q (q (q (q (q (w 0x1dc027826183f6 0x18fc229816e853f 0x8cc146846108ca 0x8a4067856d053e) (w 0xdec2b383db061a 0x33e10b83d104fa 0x5be32381fb0925 0xa7e03b808109aa)) (q (w 0x1dc040816f09b1 0x96c0a7823485a7 0xc8418f83c1030e 0xd8c34d81c10386) (w 0x840a94187825e 0x704010c321063e 0x71a0a9c3bf0782 0x5e209fc22f027e))) (q (q (w 0x6fc0e181ab0252 0x11bc1da83348357 0x6f20dfc5430a9a 0x9f402b80c70246) (w 0x6f62278286818f 0x47418e813102b9 0x181c304868b077e 0xd8c18983f50aa6)) (q (w 0xf44256828682bb 0xe241cc80dc8387 0xfc41c080e702f2 0x14641ff840107e6) (w 0x71e1b582790c92 0x5d2083c2e1020d 0x11c4218847d093e 0x8b41778391052a)))) (q (q (q (w 0x21405b8232845b 0xae405580af0b3e 0xdf42ea830d008a 0x11241ff83fb0a6e) (w 0x17d4021832b09d2 0x17842fe8411045a 0x117416680ff05c6 0x17ec202811509be)) (q (w 0x146413e82cb0d3e 0x434f40ab8002 0xc3410b808a815f 0x8240e085d50246) (w 0x85c144408b8352 0x13a407582f30baa 0x74400f81e302ee 0x18bc06d8149007a))) (q (q (w 0x8a40458077011a 0x17840d4851904fa 0x408a845d01fe 0x17ec0a885fd0c22) (w 0x131c2e480ab015e 0x7e06680010ade 0x10642b982070bf1 0xaec2e3408b8816)) (q (w 0xaec2b1408d840e 0xaec1f740ab811a 0x2ac06dc39b016f 0x81c20884c48157) (w 0x7c05584b10996 0x2840168146803f 0x11242ea859f02f2 0x1fc31781c707e6))))) (q (q (q (q (w 0x26404781fb0c8e 0x10ea016c32b0a32 0xd6406885e103ee 0x1fe0b08163006e) (w 0x178418583e5058d 0x51c1e5863502be 0x48c09785d5042e 0x1274073814300fe)) (q (w 0x428c827d03ea 0x27c0388448811f 0x6a41db849507fe 0x2940ee84e88133) (w 0x1752055c5190142 0x23c03f83d1025e 0x50c0fa80e704fa 0x40558519093a))) (q (q (w 0xc3422d843c80ff 0xdc1be85e101a2 0x59c35383970246 0xf441b580dd02c6) (w 0x2ac03f803f0b3e 0x7d424e80e70286 0xcac01682190132 0x32c14184110bea)) (q (w 0x17f400085fb0a32 0xc34087402d8002 0x11942f083fd0906 0x1c414580ff0892) (w 0x48c094809f07a2 0xedc32e84950baa 0x6a428c828301d6 0x9d4030403f8432)))) (q (q (q (w 0xfc2fe864300c3 0xb8416c82dd0712 0x2bc2fd802d0596 0x9f42b785190b92) (w 0x22c016c0cb0002 0x1c60b4856c807f 0x11ac04080a10479 0xb0c0fd849d09ba)) (q (w 0x174c1e8830d042e 0x14542ef81970b3a 0xa441ec84110bee 0x6a4103837b04fa) (w 0x8dc1b6836307c6 0x22e0fd85fe80ff 0xc3404584270585 0xd8c0d4837b0bca))) (q (q (w 0x22e1e8823706da 0xe74230863f0c15 0xc340408233051a 0x604270822907b6) (w 0xf4413e85a10bc6 0x18fc1ce8324811f 0xf6c18684610466 0x17942d18427051a)) (q (w 0x23c1e8827d099e 0x81c13e85f90116 0x8dc1b6837b06c6 0xfaa03fc07f050a) (w 0x22e1b1812f02a6 0xadc2ae80cf0aca 0xfc03f85630ae2 0xa0c00f80cb005a))))))))) (q (q (q (q (q (q (q (q (w 0xb600084fe803f 0xfe01682070cf1 0x1c6210841300e1 0x7e00f802d007e) (w 0x6f201fc3f70c59 0x85c186825906fa 0x119422984610c7e 0x38203fc27d0cca)) (q (w 0x112047c27b0596 0x11b430f868f03f2 0x23c27482f30c06 0x60a022c3d104fa) (w 0x13a4021804b0596 0x85c02280a10162 0x17ec1ee827d07a2 0xf4108404b8002))) (q (q (w 0xd840a2811d0082 0x17f201ec12f03d2 0x17ec01e85d50096 0xa0c2cf82c10002) (w 0x71a025c0010522 0x23e2fd81fb05c2 0xae404cc1db098d 0x191400085c90096)) (q (w 0x12e00f80af0002 0xec2057c09504c1 0x13fc02540cf833a 0xaec2e5404b8002) (w 0x31a06ec44b0816 0x8a42eb818105a2 0x168419a847108a6 0x840c340e184fa)))) (q (q (q (w 0xefc0708021825e 0xadc0a780a906d2 0x172c26485e30bee 0xdec141840b0822) (w 0xfdc18a40e181ba 0x17642138665061a 0x120401085a3079e 0x168c19a846d0c3e)) (q (w 0x17fc2e680a9056e 0xfac1df83df0996 0x11b2010c27d0506 0x25c186803f807e) (w 0x174c03480a9042e 0x177c2ce8697098a 0x9f414883cf0832 0x1a40ed84c880d3))) (q (q (w 0x841b4836306da 0x861bd80dd01c2 0x12740e080d70319 0xc3400b82c30246) (w 0x17042df83d1042e 0x183415d83c10a0e 0xec13e814f007a 0x12c1bd801f038a)) (q (w 0x12c01080b70196 0x1ec2c64017803e 0x1fc19a813f08da 0x9f425f84a7045a) (w 0xf440e2803b07ba 0x8ca034c1db042e 0x1fc04282cb04aa 0x12fc253822d061a))))) (q (q (q (q (w 0x1a405480ad0166 0xec1ee827d042e 0x12d2034c3d1038a 0xda41bd806903b6) (w 0xa0c14882bf0c8e 0x12f2034c14f077a 0x1a6034808583b6 0x1a411c81db0c21)) (q (w 0x4bc08e40698002 0x1a60a783bf00d2 0x5c03481db0989 0x7c02580210822) (w 0x860ed84ca802f 0x12c00f80170896 0x1a61b682be802f 0x17fa056c413002d))) (q (q (w 0x5c05680b78836 0x2bc074807e815b 0x168c2ec842707a2 0x9f41b4814f07be) (w 0x19e414182bd0116 0x5c056841307ba 0x104c010801f0096 0x31a00fc01f002e)) (q (w 0x9f42a681bf006e 0x12e334854b0a86 0xc3404b803f0669 0x155c2058558807f) (w 0x2a4025407f803e 0xaec15b84af02ba 0xdec2ac84130a92 0x14fc1b4839b0506)))) (q (q (q (w 0x1fc0008555040e 0x104c2ac404b803e 0x156204bc54900ff 0x7c02585530822) (w 0x11b430f81a0803f 0xf4c13e833500ae 0xc62025c30d042e 0x12041dd828d036a)) (q (w 0x18ba056c3d30c3e 0x67c0d8807d003a 0x146405e81e3040a 0x39c132407d8296) (w 0x3bc0d7860504d6 0x92063c14b040a 0x2ea012c1b30576 0x1782029c51900a6))) (q (q (w 0x2ee09d814b01aa 0x41206bc40b0b99 0x9f410b82730452 0x3861a984aa81bb) (w 0x17ea082c1b10c5d 0x42fe80010816 0x37c13a8388821f 0xb7c28c80ed0612)) (q (w 0x81c08740df821a 0x102c0ea857281db 0x1322076c01f01da 0x7c08782bb03c2) (w 0x10642fc40ed81da 0x456076810f8816 0x4542fb84110bfd 0x106c06b40ed81da)))))) (q (q (q (q (q (w 0x104c05b40d781da 0x35c07681158b96 0xda41ad85de81af 0x16fc15d84bc81db) (w 0x158c15b855c8277 0x24c0828204828f 0x89407e85e08127 0x14a082c29b066a)) (q (w 0x17f417984e9017a 0x14e08682e105ce 0x1f427482f30bf9 0xa7419a85e106b2) (w 0x167c10b828d08c2 0x6e20a7c2b904fa 0x5761e986350772 0x14c0afc1d50add))) (q (q (w 0x7c03b808709be 0x42e484c701ae 0xb6416e838882cf 0x60e000819482ef) (w 0x7c1e9814f0c89 0x59c00085c9098e 0x53e000801f02be 0x2c427480df0c89)) (q (w 0x137c17080530ade 0xb9c0008077010e 0x7b41fe40538142 0x67c07383a70232) (w 0x574091816102ca 0x60c0e580370bea 0x18fc22980bb047e 0x11a423084650866)))) (q (q (q (w 0xae42cf8217051a 0x28428c83d304fa 0x131c2e480530526 0x7c0a7815f0002) (w 0x17f2029c00101ae 0x14e000805305d2 0x11e07880bd008d 0xb1416b81b70055)) (q (w 0x15bc02384e901ea 0x904113803703aa 0x120422986650476 0x11b423881570c3e) (w 0x9f40a8860308ea 0x14c2c583f507a6 0x184410b830904e2 0x137c08680d705c2))) (q (q (w 0x1724263801f010e 0x8042f0402b8002 0x64a01bc0370126 0x1174134801d0746) (w 0x1464049835902da 0x1a74201804a808f 0x11c2f0830d0452 0x167c05d84110bea)) (q (w 0x7542b780310572 0x17f4301847108fa 0x35c170807702a2 0x7c04384df021a) (w 0x131c01580010b92 0x183a015c00100a6 0x11b430f828d042e 0x413e81510c06))))) (q (q (q (q (w 0x131c015801f07a6 0xae00085c900a6 0xde018803701b1 0x197c12180d308d9) (w 0x17841868229045a 0xe24129838102da 0x17d413380df05ee 0x2cc274800b0822)) (q (w 0xdc2b781a70162 0xf4c13e81510bfa 0x1dc02985190b16 0x137c08680d705c2) (w 0xae42cf8217010e 0x131c2e4802b0142 0x190a005c001003e 0x89411485e101de))) (q (q (w 0xa34230829d052a 0x17f40a8827d042e 0x7c1e9860f0127 0x7c0af80010142) (w 0x42e48053098e 0x2e016800b0056 0xb2c015c2150c85 0xa34145802d8426)) (q (w 0x17f4082846d0c3e 0x167c000827d02a2 0xf4c000856f0572 0x2c2ea84c7003e) (w 0x59c0ea80d70002 0x14e00085c9003e 0x99c29b82770a39 0x17f42ea83090c86)))) (q (q (q (w 0x9b408040bb8002 0x9d432483ab01e6 0x190c069c36106fe 0x2ec16c82dd0712) (w 0x14642fe82f309d2 0x2ee00082e70baa 0x17f405d82f30c35 0x75405080010ade)) (q (w 0x2c263801f00a6 0x14e00085c901ae 0x2ee29b83c30239 0x17d42fe838d02e9) (w 0x184417082290176 0x17842e4808709be 0x366000856f01c2 0x53416580bb0c89))) (q (q (w 0x10c423e849f01b2 0x384171860308e2 0xf4c22e80410262 0x36600084c70ade) (w 0xa32015c2130055 0xda016c14d005a 0x167c170810d0056 0x1dc04382b909be)) (q (w 0xf64000856f04fa 0x180c236861f005a 0x41e9827d07b2 0x131c2e480d90bfa) (w 0x4ac08c402b8002 0xb61bf83fb0176 0x178414a82290b3d 0x11841ca829d0572))))))) (q (q (q (q (q (q (w 0x21c13a828b0756 0xb6416e84df0712 0xdfc01682cb05c2 0x9f41ec864306c2) (w 0x17f4000851907a6 0x131c2b7802b0142 0x14c0ea80010b92 0x35c00585d5003e)) (q (w 0x42fe84130002 0x12c2005c01f03c2 0x1312015c5630576 0x170201bc207011a) (w 0x12fa029c37b0576 0x75400f408d86f6 0x78400580370056 0x81c2c440d9803e))) (q (q (w 0x4e42e940df8076 0x8dc0a340e1840e 0x36620980d881df 0x362046c0530119) (w 0xdc01540d98822 0x187c24081c28057 0xcd4025846d07da 0xc3410b83db04fa)) (q (w 0x2b41f681c2806f 0x1b2025c61f0902 0x122406a860b071e 0x85c18680370096) (w 0x22411483db04fa 0x4e401285be80db 0x3340aa806d0ae6 0x182a012c02b011a)))) (q (q (q (w 0x1144244866f073e 0x85c18682330096 0x22414285728113 0x8a401580250113) (w 0x9613e808d07b6 0x61424484470051 0x49c02580a3014e 0xf2c10b830d006e)) (q (w 0xf6c04183d304fa 0x3842b940298452 0x940aa80df0052 0x98c1ed82290112) (w 0x364012808304fa 0x9600f80d70016 0xa611b842101d9 0xa6014837b0acd))) (q (q (w 0x17e2015c0cb057d 0x38201bc15500da 0x3742fc404b8842 0xf4c103804b006e) (w 0xac06685730052 0xa0c11c802505fa 0x35c005801f0522 0x2c06c81fd01b2)) (q (w 0xa61bd85e4804b 0xae00f81d50049 0xde08d811d0a29 0x12e2b18069046d) (w 0xfac33883e30acd 0xaf41f1855c80d3 0x85c0d6408987d6 0x173c10b8232811b))))) (q (q (q (q (w 0x29e1ed82ea8147 0x13bc1a4852d0a15 0x2b619b811b0242 0xeb206bc3310bb1) (w 0x2b428a40d984f2 0x462056c34d02aa 0x184206ec3c3051e 0x104c25d40df8826)) (q (w 0x3b61ca849a81c3 0x1732078c3950461 0x168a07ac5a3056e 0xc7a080c4cb057a) (w 0x1fa082c13702f6 0x108c2a4411983be 0x466033811903be 0x1a2208dc4ff0b91))) (q (q (w 0x104c2df412786a2 0x4c607981ce8257 0x2d209bc2b70a5d 0x48401b40b58352) (w 0x3c61ab80f0806f 0x6aa090c3db0649 0x2cc09f41478b2a 0x4fe1eb822c8167)) (q (w 0x19203ac35d00e9 0xf6c34e4065823e 0x31e1ac80c6823f 0x48202ec24d00b9) (w 0x85c0d141218676 0x17604a805c829f 0x132a0aec2b707dd 0x36e2fc81e701b6)))) (q (q (q (w 0x15ca0b2c53d0d0e 0x1a420b3c53d03b2 0xd9c1f54175842e 0xf8c2d1815d02f7) (w 0x11840ac868c82bb 0xf440ba86a50cb2 0x9f42ec84270307 0x6161a182290472)) (q (w 0x5740c2868b01b5 0x5941f185e50a7a 0x7ec04a843881b7 0x1a2c1df807482bb) (w 0x5d20b2c3ef00eb 0x59a0c2c27d03e2 0x79c30840db81b6 0x17020b3c0db0826))) (q (q (w 0x104c09b41878826 0x4de06d81670a52 0x9f435281590309 0x4ac10b818282b3) (w 0x8dc19b81870452 0xa0c11c807504fa 0x56410041678d0e 0x19ac2b382e90696)) (q (w 0x1a1c0b385630aca 0xf6413e828300ea 0x4aa0acc3ef0472 0x5741f58337011a) (w 0x1d413e81fb012a 0x562046c2830472 0x4dc03381d90846 0x1664015409581b6)))))) (q (q (q (q (q (w 0x4de0fe809481b7 0x36e19b836d01b5 0x40609b81db0201 0xa4414184130095) (w 0xbf4077404b8196 0x25406f80db0096 0x8dc258404b8202 0x4040ed80de81df)) (q (w 0xdd4051404b8096 0xaa051c02b06e2 0xcec01540df84ae 0x12c080c5f10052) (w 0xcfc0144137812a 0xac2ec80750bf2 0x25402582390506 0x1a209bc5f1026e))) (q (q (w 0x57601581598676 0x159419f80750ad9 0xac0ae823700d2 0x15a2034c2390506) (w 0x28a034c069046e 0x28e13e833706c6 0x1a605181db00d1 0x4aa0acc0a302b1)) (q (w 0x56411c828302ca 0x57415d80ee82bb 0x170a077c0690146 0x81c15d85e7081e) (w 0x3bc01584c10ad2 0x104c02940ef80d2 0x37c03480e10676 0xf440ba84650906)))) (q (q (q (w 0x4ea070c27d042e 0xfbc14180750826 0x4dc03480e10472 0x12ba070c0950096) (w 0x38415d813b83aa 0x12c09b806901de 0x4042ec4069812a 0x170434385c681c3)) (q (w 0x38419d83450826 0x37c14182390116 0xf440ba84650906 0x384095827d042e) (w 0x3be14182390116 0x56419d81db097d 0x5d4232848301be 0x37e13e821707a2))) (q (q (w 0xdec06f80850ac9 0x22c07782370576 0x12c11c80a300d2 0x13fc025c283012a) (w 0x21602585c900d3 0x131a02cc2f700b1 0x28e2aa809583c2 0x1f42fa40df8096)) (q (w 0xcdc19d83450bc2 0xc3c147813080fb 0x164069838881df 0x17d429b82d905ba) (w 0x37407785e1067e 0xae42cf807d0baa 0x146405e80850212 0x464005833701be))))) (q (q (q (q (w 0x15540af804b0bd6 0x104c2e4407d8096 0x1184050868281a7 0x54413e81750126) (w 0x15bc042860f0127 0x46406f855507a6 0x1f427485fd05e6 0x9ac0d240dd8096)) (q (w 0x3be0f780fd018e 0xa3416582130429 0xc44236861f0516 0xae42cf80ef0bc2) (w 0xf4c28c827d0522 0x46406f856f05e6 0x17f40ea80dd0baa 0x12c2aa807d09d2))) (q (q (w 0x12c2fe8643010a 0x24e1e8809280fb 0x21206ec3f5020d 0x45c04f40df8846) (w 0x18e41db84950942 0x146405080ab0892 0x1272077c4c70352 0x11d40e3843f02e6)) (q (w 0x9f40a682990596 0xdac03e804b0a32 0x3bc07984e881fb 0x23c32480fd014a) (w 0xa0c1fa80df06d6 0x15bc0a8807d0a32 0x131c1e8808504f2 0x74061408f8096)))) (q (q (q (w 0x12740ee8143033a 0x7cc25040ef8a32 0x27c224863900e6 0x3bc1db84950d26) (w 0xdac32480f303a6 0xbcc27480dd01be 0x14641418291011e 0x12c2b781a90bfa)) (q (w 0xae4042827900fa 0xf0c0994073810a 0x1274299869502f2 0xdfc1af83ab0322) (w 0x9e403985d501b2 0x21403e804b0a32 0x30c077849480e7 0x178417980ff09d2))) (q (q (w 0x2c19b833b0126 0x6a402585fd0bd6 0x2142b7842300fa 0x1ce02580730b3e) (w 0x3ac05d806102ed 0x175406f8519025e 0x12c2b7807d00e6 0x12c2fe8643010a)) (q (w 0x23e025809900e7 0x32c11c80690c21 0xe5c24e4069811e 0x88413b82030756) (w 0xc3c093831d026a 0x51a047c37f06a2 0x1841ca805d019e 0xb6402c838904ea)))))))) (q (q (q (q (q (q (q (w 0x13a4084804305ba 0x11405080b10bc2 0xf42ea82170676 0x2c19b851907ea) (w 0x1040dd40438bd6 0x4bc0a2830f00de 0xd1419f85d50bc2 0x2c19b80430bea)) (q (w 0x2140ed8423098e 0x54403980690b3e 0x12c2f582830bfa 0x104c271404180fa) (w 0x7ec115863b0102 0x12e03b817b0872 0xfba02ec4130a41 0xafc02081190096))) (q (q (w 0xaf4034c2830522 0x179402b85d880df 0x1a1c34584130b46 0x19405086550246) (w 0x1ce03b83ef07c6 0x2d417984430b7d 0x135c00a84e707b2 0x2f403985970b9a)) (q (w 0x19405080b9017e 0x10403b8119080a 0x19603483e300de 0xd0c0a780af01d1) (w 0x1d42f284270bb2 0x168c13e82830d0e 0x1ce209853d07de 0x53c059813f00f5)))) (q (q (q (w 0x17042df84d70686 0xa0c3438075011a 0x165c06580cd04fa 0x17342b183ef0b86) (w 0x46403280730a5e 0x46c020806900de 0x1a616984bc80cb 0x198a032c42300c9)) (q (w 0x153c00f8337046e 0x1be020808300ca 0xcdc11b813b01c9 0x10403284c10056) (w 0x1ce15e806f80de 0xac03a833f0bf1 0xa0c2f8802901c2 0xa603980650b46))) (q (q (w 0x158a039c0db0111 0x176a038c23700e2 0x9409585e700da 0x1c419b836306d2) (w 0x3340aa804100e6 0x754032837b0196 0xaec04b802900de 0x12c020402580de)) (q (w 0x165a014c3ef004a 0xa6014804b8af2 0xa440148239057d 0xaf402540298506) (w 0xcec00b404b8052 0x104c2e180530b7e 0xa0c11c808b0366 0x94141808b01c2))))) (q (q (q (q (w 0x12c11c802900ca 0xa7c15d8612802f 0x9415b82fd0082 0x20426d4029802e) (w 0x2a4260404b897e 0x1a419d80570056 0x70402781230096 0x8dc1de83c10c8e)) (q (w 0x10403b82bb07d6 0xdec15b82830116 0xa40328025002e 0x85c2c884888097) (w 0x176c2e7812107a2 0x12c19b802b06e6 0xadc045837b0052 0x1940128283002e))) (q (q (w 0xc22012c11b002f 0x1174023801d0752 0x14640b680c70296 0x117200ec2e1021a) (w 0xb410a80bb0046 0x742f0833b0baa 0xb8419b85190062 0x57c08682b90b3e)) (q (w 0x137c2f5800b0522 0x1dc0328025010e 0x5c0208083098e 0x17f400b85550c86) (w 0x1dc0b7401d802e 0x8e00e80250082 0x1142b780a101fd 0x85c2fe81510086)))) (q (q (q (w 0x204176833b0bc2 0x17ac005802509be 0x864032803d0baa 0x5c00e80410046) (w 0x117c005c0170c8a 0x35a00bc00b081a 0x760058001081a 0x8e29e83410bc9)) (q (w 0x117a012c0ad09dd 0x14f41a785a301b2 0x2c0008337020a 0x126a014c37f061e) (w 0xb61de83f101e2 0x3b2014c0290039 0xb41d583fb05b2 0xc74047821b04f2))) (q (q (w 0xa0c011830f0052 0x2c0008025066e 0x103400b801d06fe 0x76005817f0016) (w 0x1792011c0490015 0x8a012c5d90672 0x5aa011c00b081a 0x130c0054029838a)) (q (w 0x401280ff0052 0x96011801d0016 0xa624e849902f1 0x1334005840d0049) (w 0xae41a340258016 0x9400b800b0002 0x842000c00b081a 0x18400780130012)))))) (q (q (q (q (q (w 0xb6416e83c30d2a 0x4bc01b80bb023a 0xe6c01180170002 0x6005817f003a) (w 0x5e2004c42f088d 0x4c106400b831e 0x87c10e8251001e 0xe0178002801f)) (q (w 0x14dc10a83f1001d 0x4e15a84ca801f 0x144400981e70a79 0x840b440138826) (w 0x144400982b50826 0x10342e640138cf2 0x4c00ec5c9002f 0x132a011c4230043))) (q (q (w 0x4f406a40258562 0x17c17c8102805b 0x39c1968178805f 0xdfc1e183f3051e) (w 0x7ac012403186c2 0x140488222804b 0x1034012400581c6 0x9bc001820e804b)) (q (w 0xf615880a28007 0x111c01c807901a1 0x76c00c81410946 0x55c07b8051004e) (w 0xdbc14b8475087e 0x162c0aa83590bc2 0x47a00cc0a509be 0xc3419d80418452)))) (q (q (q (w 0xec41c583970bc2 0x92418183010032 0x175427482fb014a 0xac426385fd0b3e) (w 0x6740c4809b0522 0xf419585190052 0x8c01082db004a 0x2ac2b7404385ce)) (q (w 0xc34114811f0152 0xcdc1ac838b0bc2 0x9dc0898497075e 0xb9c02180590702) (w 0xac4263859f0baa 0xcac28c8029033a 0x8416d8025007a 0x1416440438046))) (q (q (w 0x161c483f104fe 0xe2c2f0830d0081 0x44c1d7833706b2 0x294002838104ee) (w 0x167c2ea84e905e6 0xa40ce81710136 0x1616d832b0a32 0x50c020c1db0add)) (q (w 0x11607c80fb0336 0xe94023c0ef0081 0xa40ce80450612 0x11a024c32b0a32) (w 0xfec1ff80490742 0xb6c1f8827f0592 0x97404e804c808f 0x1234330823f0426))))) (q (q (q (q (w 0xc3411480a70072 0xe2c08585e10946 0xc2419b8359078a 0x9dc08983fb075e) (w 0x1402383890702 0xcac014819d0086 0xac4263803d0136 0x146416d859f0bfa)) (q (w 0x8c01080250baa 0xf2002c021055a 0x62a01cc021004a 0x3dc01380550012) (w 0x55c23e806303b6 0xa5c23a84710222 0x13a4052836f0032 0x9140aa82e705f2))) (q (q (w 0xcdc263827504be 0x1784114830d05c6 0x16c001400986b2 0x102001c24d048a) (w 0x83c019802f01e6 0x44402f804504de 0x17f400481ff0006 0x6741cc83b106b2)) (q (w 0xac401484c70312 0x167c01c809b0656 0x175428c82db0522 0x1413a8023004a) (w 0xe01082ad0042 0xdc29b8031001d 0x8c01082db0006 0x19140bf80038736)))) (q (q (q (w 0x76c25d40038006 0x160098003056a 0xad4004c1e70975 0x142b182070a5e) (w 0xabc009800307de 0x19ec2d340038006 0x16c2002c0010006 0xc007c5ad081a)) (q (w 0xaec25b40138002 0x16ac20885b08033 0x8e21180048043 0xaec2af81db096d) (w 0x4c0118021040e 0xe0008003000a 0x16f2002c40d0b79 0x1692009c5b70822))) (q (q (w 0x42a340218006 0xc28140238a8a 0xc6c00082ce804b 0xa6206844c804f) (w 0xbe2b080010abd 0x2da018c0030bf5 0xde2e680338006 0xe615185bd055e)) (q (w 0x144201ec5b10bfa 0xa842e6803d07d2 0xc24740438b62 0xf601e80430b7a) (w 0xd0c19384550ccd 0xa940114043861a 0x1fc2a485570506 0x8c15785448047))))))) (q (q (q (q (w 0x1554205807f0a92 0x742011c55906aa 0x1161f381b1018a 0x2e0f6817d0015) (w 0x11e2e484090bf9 0x12e2024c4870bf5 0x16e2025c4b70002 0xca026c5ad0002)) (q (w 0xf4406040338826 0x146000848e809f 0x15c2029c27d02e9 0xaec26480a9046e) (w 0x17bc01540558b76 0xabc2d740578a76 0x16ec02a833700ae 0x4e40eb857080ab))) (q (q (w 0xf4c041828d0302 0xcfc236801f0c3e 0x168413e85ef066a 0x7c1bd85e2803f) (w 0xaec15b84c90a76 0x7e2dd80550b5e 0x175c04581d70aad 0xac2d084c90676)) (q (w 0x81c34385710bc6 0xaec15b801f0bee 0x16ec29d85ef0b5e 0x7e01a82a5055e) (w 0x45400f80510bf5 0x12400f81148057 0x1560d4864a8093 0x15e2dd802b0b5d)))) (q (q (q (w 0x1462de80510b61 0x172a02cc0030b65 0x16e340801f803e 0x108a02fc40b0b61) (w 0x102c2fc406186f6 0x19632985c680c7 0x172a034c6790b8d 0x1841f7406d8006)) (q (w 0x1be205801e80c3 0x1932030c68700c1 0xacc15480570006 0x1ce15584ca80e3) (w 0x12a01bc0370b79 0x8a03bc2bd0552 0x4a40114079892a 0x1f60e0802280f7))) (q (w 0x8a03fc12d0045 0x4bc01140818352 0x2160fc80228107 0x8a043c65d0045) (w 0x11ac0114089893a 0x23632a80228117 0x8a047c4490045 0x9181d6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,2072663),(2,14362288214),(4,123155503644713),(5,105016045478050),(7,16644735060),(9,16107880534),(10,1008886589873487968),(11,15033376864),(12,1121520016501145624),(14,16644833376),(15,138555176222816),(16,139102583947348),(17,1474612),(18,16980295843),(19,9335034403677772824780),(20,80273342496889),(21,138546787311701),(22,108202661339699891323461673),(23,1139528367697477686),(24,136347764326487),(25,794711),(26,1843241),(27,15034138750),(28,16711852158),(29,1491011),(30,1032276),(31,170160459376033757968297982934666850107414),(32,136351656640537),(33,2393579379407060383555913190260761),(34,118209782268051),(35,136354475253880),(36,2064508),(37,1139528367697231896),(38,1139547059529613432),(39,107598235323386772274618404),(40,117661972283513),(41,12544240881519320178708),(42,968374537346662550),(43,138552828133500),(44,139103255052384),(45,1135044011402985568),(46,1335393),(47,14228103252),(48,2040039),(49,16107151472),(50,138554573062256),(51,1376296),(52,16107962480),(53,138553498476640),(54,123153624596567),(55,138555176247392),(56,136902687555681),(57,136903627096088),(58,9335174030110769184968),(59,1139547609151119384),(60,103366039478324),(61,95119098552372),(62,97867541938228),(63,92919806599220),(64,12282388532),(65,125905424130100),(66,139100905906228),(67,103366375276596),(68,1139514621251829812),(69,1107986125392363572),(70,100616321007668),(71,76473819180403598176731188),(72,1031427681043161140),(74,136349643374645),(105,136354475270264),(106,13208332683068834390054),(122,136897654161480),(135,1966205),(141,16644833400),(167,31133566511758590756855849),(169,74659729681894429093699748),(173,10201571352),(204,9224480048822248685746),(259,136905372393641),(261,138552693104724),(283,16712007863),(291,923326993851793540),(293,932334193106534532),(295,986377388634980484),(449,215421516141055859897210675204),(452,1117012568181407864),(473,10201538584),(503,1966304),(529,1843368),(530,117659958689817),(531,1026930674659663941),(546,1134987379439861884),(550,80273342496894),(555,963850593599782998),(581,1107986125592780823),(583,2064505),(634,9150553435095270719608),(648,2031713),(662,9335137996365948010660),(783,3416405),(791,1116972980930379896),(797,10201341976),(800,2941285),(806,14362091606),(809,16913399905),(828,1966177),(830,16107044961),(837,136905708413157),(847,16644022392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x8a049c1530045 0x4015402380aa 0xae15d85b88003 0xac02ac64d0b65) (w 0x18ba04bc0050057 0x1640354099883e 0x1ae00185b880b3 0x16e204dc40b0001)) (q (w 0x76c25c409d800a 0x2460488066813f 0x27e1f4802b013d 0x27c2b082070845) (w 0x19a009c01300aa 0x1642e440558106 0x1a7c203805080b3 0x14615d82a70562))) (q (q (w 0x52041c3b3098d 0xa428c82a500ba 0x1132012c445004a 0xc222405d8826) (w 0x541518098813f 0x26604f84570542 0xe24152805d0029 0x111412780270052)) (q (w 0x264012824b048e 0x960018012802b 0xfa013c2b300ed 0x41e7833b04fa) (w 0xda40334029842e 0x17603d8066807f 0x19a03bc36300cd 0x674033407b86c2)))) (q (q (q (w 0x1fe03f80668133 0x19a04fc14300cd 0x52403340a18296 0x2960b180668147) (w 0x13a033c16100cd 0x13e18680d50c82 0x56226840b0029 0xa2021c48b0085)) (q (w 0x9400f40a78152 0x2ae20885cc8153 0x169a03bc07707d5 0x2b62e682b50136) (w 0x162046c0550119 0xfaa02cc291015a 0x2c05240ad807e 0x107c00b40a5839a))) (q (q (w 0x7ac15384ca802f 0x10340018005002e 0x1740434005891e 0x28c0648022802f) (w 0x5e04280168047 0x5202cc0590b65 0x1e0088007001a 0x2e0e4800b00cd)) (q (w 0x2b2006c0590975 0x77c33c851107c2 0x78415584ba8023 0x25402cc011054a) (w 0x16400885c9054e 0x16600380888023 0x2a02ec007011d 0x1c052400b800e))))) (q (q (q (q (w 0x216150811a800f 0x16e2043c3e10d15 0xc634f80110062 0x22601880110049) (w 0x22402d408f8ca6 0x2a202dc08f0062 0xac25c408f8022 0xc417e808e812b)) (q (w 0x1da02dc05b021e 0x4c018408f87c6 0x942b840a38022 0x2960ea80310022) (w 0x2a60ea85630836 0x29402f82af0061 0x224037405f8152 0xfc11b805e80df))) (q (q (w 0x28a02fc03100b6 0x15ca02fc05f0136 0xfc11b805f03ae 0x28a02dc03100b6) (w 0x79402d405f8066 0xce019809480b7 0x3415d806f0995 0x17c008803100b6)) (q (w 0x104c00f4011800a 0xa8c00280848063 0x142fd806b00b7 0x942ff803100bf) (w 0x102c012c05b00be 0x16e00285fc8063 0x9420580390062 0x9e0138048804b)))) (q (q (q (w 0x12401280750b55 0xaac31d4027804e 0xfa40138001012a 0x1442013c41b0a22) (w 0x1d42b8403180e2 0x9c012803103b6 0x108433e841b0a22 0xc60008012804f)) (q (w 0x169c00780250031 0x1f2007c027004a 0x4404040198022 0x16600880588073) (w 0x1e202fc0110115 0x441c1406b8022 0x176008805c80df 0x152038c0110125))) (q (q (w 0x4403f40558022 0x1e6008809080eb 0x5a03ec0110119 0x4401140178022) (w 0x8e155801c8023 0x25c15582a70039 0x6013800f0002 0x12ec02582a50105)) (q (w 0x12401380250002 0x9c011800c8003 0x40ad800100a2 0x1c403b400183b6) (w 0xadc03d8055004a 0xa94002856e801b 0x3e00080270ac6 0x3c017840b0ae1)))))) (q (q (q (q (q (w 0x42b98001004a 0x3e00f85fa8003 0x7602b80310099 0x1a00fc4190061) (w 0x1641df8007813e 0x16ac2d7807b0a5a 0x1e402a8039004a 0x1c02c40238002)) (q (w 0xe42fa85fb00f6 0x23c000807900aa 0x1e00083e7000a 0x1c00ec0050039) (w 0x11c003c0250046 0x403d8237000a 0x8e00383f500ca 0x9e002869f000d))) (q (q (w 0x8c013800d00c5 0x6c0054007800e 0x27c02f81cd09ea 0xe400285fb00b2) (w 0xf9c03e807900aa 0x23c00384190002 0x94010800b8002 0x3600380250416)) (q (w 0x3400580250039 0x2c20c80068017 0x2e00280d2800f 0x1e003803500b6) (w 0x1c1528069010e 0x340558421001b 0x16aa006c007054a 0x1c1f180250d16)))) (q (q (q (w 0x102c018401d8002 0x1044003800d003a 0xf8c34585f8803b 0x6003801d0002) (w 0x76012801d0b61 0x1c00e801f0001 0x2b41f74001801a 0x1e005801307c2)) (q (w 0x1c00482ab0015 0x79c25c40098826 0xfa400380090056 0x102c209806d0016) (w 0x662004c2a7000f 0x314022805d0142 0x5c03580150502 0x401c83e70022))) (q (q (w 0x1415384c68017 0x6c033400d800e 0x17c27a80750032 0x2c02c8099013e) (w 0x102c1f38039001e 0x10400382fd006a 0x2e04e800d03d6 0xfc04a82370849)) (q (w 0xd400583e9054a 0x242db400b800e 0x7ac26240098016 0x16da004c00b0012) (w 0x242fa8007054a 0xc00740098016 0x14205800705fa 0x1bc02940038012))))) (q (q (q (q (w 0x122416a81250c3e 0xb4014814f009e 0x1e01f8236800b 0x16c001c4110005) (w 0x173415580328013 0x132c00483e90576 0xc01e400b8006 0xf840568678801b)) (q (w 0x106c004800d0062 0xc00085d8801f 0x3c00180f48023 0x29c2de40138012) (w 0x1842f285cd054a 0xc2b980110006 0x2c006800f0026 0x1c00440138012))) (q (q (w 0xa9401840078026 0x17e420c800d0012 0xc00785cd000e 0x240f38072800f) (w 0xdc007c003000e 0x3c2de40138006 0xadc00440158006 0xec00240138026)) (q (w 0x3419e813d038a 0x4c2d14005800e 0xc400a8011000a 0xc0068009001e) (w 0xc00480610bca 0xa41148042800b 0x168c213803907c6 0x3400383db0ae6)))) (q (w 0x4c00580010006 0x5400280090022 0xc00480610bca 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1596,(R (R Z3210 u122 122) u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨Z472,(R u121 Z2106 121),Z3776,Z472⟩,⟨Z775,(R u108 Z2466 108),Z3997,Z775⟩,⟨(R u85 Z1107 85),Z2793,Z4086,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1760,(R u64 (R u32 Z3284 32) 64),(R u65 Z70 65)⟩,⟨Z512,(R u108 Z2250 108),Z3904,Z512⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2591 u122 122),(R Z4016 u127 127),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1227,Z2886,Z4112,Z1227⟩⟩,⟨⟨Z181,(R Z1844 u44 44),Z3458,Z181⟩,⟨Z548,(R u108 Z2273 108),Z3934,Z548⟩,⟨Z957,Z2656,Z4036,Z957⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2938 121),Z4134,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1960 37),Z3707,(R Z349 u69 69)⟩,⟨Z657,Z2371,Z3959,Z657⟩,⟨(R Z1036 u92 92),Z2686,Z4055,(R Z1036 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R u121 Z3028 121),Z4151,(R u32 (R u28 Z1406 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1677 1) 37),(R u64 Z3267 64),(R u65 Z23 65)⟩,⟨Z479,(R Z2139 u44 44),Z3786,Z479⟩,⟨Z810,(R Z2485 u128 128),Z4001,Z810⟩,⟨Z1129,Z2803,Z4095,Z1129⟩⟩,⟨⟨(R u1 Z102 1),Z1773,Z3321,(R u1 Z102 1)⟩,⟨Z522,(R u108 Z2257 108),Z3920,Z522⟩,⟨Z920,Z2619,Z4022,Z920⟩,⟨(R u121 Z1265 121),Z2901,Z4119,(R u121 Z1265 121)⟩⟩,⟨⟨Z258,(R u101 Z1891 101),Z3570,Z258⟩,⟨Z558,Z2325,Z3938,Z558⟩,⟨Z970,Z2662,Z4041,Z970⟩,⟨Z1384,(R u121 Z2943 121),Z4138,Z1384⟩⟩,⟨⟨Z404,(R u101 Z1995 101),Z3715,Z404⟩,⟨(R (R Z694 u16 16) u30 30),Z2388,Z3978,(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1041 u92 92),Z2691,Z4059,(R Z1041 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3052,Z4155,(R u32 (R u28 Z1412 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 (R u65 Z1704 65) 101),(R u64 (R u32 Z3273 32) 64),(R u65 Z31 65)⟩,⟨Z495,Z2170,Z3824,Z495⟩,⟨(R Z824 u96 96),Z2537,Z4008,(R Z824 u96 96)⟩,⟨(R u85 Z1159 85),Z2823,Z4100,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1797,Z3328,(R u65 Z128 65)⟩,⟨Z531,(R u108 Z2262 108),Z3924,Z531⟩,⟨Z925,Z2643,Z4026,Z925⟩,⟨(R u121 Z1277 121),(R Z2910 u128 128),(R Z4123 u127 127),(R u121 Z1277 121)⟩⟩,⟨⟨Z300,(R u101 (R Z1904 u69 69) 101),Z3653,Z300⟩,⟨(R (R Z587 u16 16) u44 44),Z2342,Z3945,(R (R Z587 u16 16) u44 44)⟩,⟨Z982,Z2674,Z4045,Z982⟩,⟨(R Z1391 u92 92),(R u57 Z2954 57),Z4143,(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z2011,Z3721,(R u65 Z434 65)⟩,⟨Z724,Z2400,Z3983,Z724⟩,⟨(R u85 Z1066 85),(R u37 (R u21 Z2710 21) 37),Z4063,(R u85 Z1066 85)⟩,⟨(R u85 Z1488 85),(R u121 Z3137 121),(R Z4160 u127 127),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1727,(R u64 (R u32 Z3279 32) 64),(R u65 Z62 65)⟩,⟨Z502,(R Z2193 u44 44),Z3868,Z502⟩,⟨(R u21 (R u1 Z849 1) 21),Z2565,Z4012,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),Z2842,Z4108,(R u85 Z1170 85)⟩⟩,⟨⟨Z159,Z1818,Z3424,Z159⟩,⟨Z541,(R u108 Z2267 108),Z3930,Z541⟩,⟨Z932,Z2649,Z4031,Z932⟩,⟨(R Z1313 u30 30),(R u57 Z2927 57),Z4130,(R Z1313 u30 30)⟩⟩,⟨⟨Z334,(R u101 Z1936 101),Z3665,Z334⟩,⟨(R Z612 u92 92),Z2358,Z3953,(R Z612 u92 92)⟩,⟨Z992,Z2680,(R Z4049 u127 127),Z992⟩,⟨(R u32 (R u28 Z1399 28) 32),(R u57 Z3011 57),(R Z4147 u127 127),(R u32 (R u28 Z1399 28) 32)⟩⟩,⟨⟨Z460,Z2054,Z3752,Z460⟩,⟨Z752,Z2417,Z3992,Z752⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 (R u85 Z2742 85) 101),Z4082,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1544,Z3204,(R Z4164 u127 127),Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1603 u96 96) u127 127),(R u64 Z3213 64),(R u65 Z19 65)⟩,⟨Z475,Z2117,Z3780,Z475⟩,⟨Z776,(R u108 Z2468 108),Z3998,Z776⟩,⟨(R u85 Z1109 85),Z2794,Z4087,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1761,Z3317,(R u65 Z71 65)⟩,⟨Z516,(R u108 Z2252 108),Z3915,Z516⟩,⟨Z883,(R Z2593 u122 122),Z4017,Z883⟩,⟨(R Z1229 u96 96),Z2889,(R Z4113 u127 127),(R Z1229 u96 96)⟩⟩,⟨⟨Z184,(R u37 (R Z1888 u5 5) 37),Z3463,Z184⟩,⟨Z550,(R u37 Z2278 37),Z3935,Z550⟩,⟨Z967,Z2657,Z4038,Z967⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2939 121),Z4135,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z353,(R u37 Z1969 37),Z3708,Z353⟩,⟨(R Z665 u69 69),Z2374,(R Z3960 u127 127),(R Z665 u69 69)⟩,⟨(R Z1037 u92 92),Z2688,Z4056,(R Z1037 u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R u121 Z3029 121),Z4152,(R u32 (R u28 Z1407 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1678 1) 37),(R u64 (R u32 Z3268 32) 64),(R u65 Z25 65)⟩,⟨Z480,(R Z2140 u44 44),Z3789,Z480⟩,⟨Z812,Z2488,Z4002,Z812⟩,⟨(R u21 Z1142 21),Z2806,Z4097,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1774,Z3322,(R u1 Z103 1)⟩,⟨Z525,(R u108 Z2259 108),Z3921,Z525⟩,⟨Z922,Z2630,Z4023,Z922⟩,⟨(R u121 Z1268 121),(R Z2906 u128 128),Z4120,(R u121 Z1268 121)⟩⟩,⟨⟨Z262,(R u101 Z1894 101),Z3578,Z262⟩,⟨Z565,Z2329,(R Z3939 u127 127),Z565⟩,⟨Z971,Z2663,Z4042,Z971⟩,⟨(R Z1388 u92 92),(R (R u121 Z2945 121) u122 122),Z4139,(R Z1388 u92 92)⟩⟩,⟨⟨Z405,(R u101 Z1996 101),Z3716,Z405⟩,⟨(R (R Z697 u16 16) u30 30),Z2392,(R Z3980 u127 127),(R (R Z697 u16 16) u30 30)⟩,⟨(R u85 Z1060 85),Z2692,Z4060,(R u85 Z1060 85)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4156,(R u32 (R u28 Z1413 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1712,(R u64 (R u32 Z3274 32) 64),(R u65 Z32 65)⟩,⟨Z496,Z2188,Z3830,Z496⟩,⟨Z830,Z2541,Z4009,Z830⟩,⟨(R u85 Z1166 85),Z2830,(R Z4101 u127 127),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1812,Z3339,(R u65 Z129 65)⟩,⟨Z532,(R u108 Z2263 108),Z3926,Z532⟩,⟨Z927,Z2644,Z4027,Z927⟩,⟨Z1288,(R Z2911 u128 128),Z4124,Z1288⟩⟩,⟨⟨Z305,Z1905,Z3656,Z305⟩,⟨(R u108 Z595 108),Z2347,Z3947,(R u108 Z595 108)⟩,⟨Z983,Z2677,Z4046,Z983⟩,⟨(R Z1392 u92 92),(R u57 Z2956 57),Z4144,(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z2028,Z3722,(R u65 Z437 65)⟩,⟨(R (R Z745 u16 16) u31 31),Z2401,Z3985,(R (R Z745 u16 16) u31 31)⟩,⟨(R u85 Z1068 85),(R u37 (R u21 Z2716 21) 37),(R Z4064 u127 127),(R u85 Z1068 85)⟩,⟨Z1496,(R u121 Z3138 121),(R Z4161 u127 127),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1750,(R u64 (R u32 Z3280 32) 64),(R u65 Z63 65)⟩,⟨Z504,(R Z2194 u44 44),Z3875,Z504⟩,⟨(R u85 (R u65 Z862 65) 85),Z2567,Z4013,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1180,Z2859,Z4109,Z1180⟩⟩,⟨⟨Z161,(R Z1839 u44 44),Z3432,Z161⟩,⟨Z543,(R u108 Z2268 108),Z3931,Z543⟩,⟨Z936,Z2650,Z4032,Z936⟩,⟨Z1331,(R u57 Z2929 57),Z4131,Z1331⟩⟩,⟨⟨Z336,(R u101 Z1937 101),Z3666,Z336⟩,⟨Z619,Z2367,Z3954,Z619⟩,⟨(R u28 Z1003 28),Z2682,Z4051,(R u28 Z1003 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R u57 Z3013 57),Z4148,(R u32 (R u28 Z1400 28) 32)⟩⟩,⟨⟨Z466,Z2057,Z3756,Z466⟩,⟨Z753,(R Z2434 u127 127),Z3993,Z753⟩,⟨(R u85 Z1103 85),(R u101 (R u85 Z2745 85) 101),Z4083,(R u85 Z1103 85)⟩,⟨Z1545,(R (R Z3205 u122 122) u128 128),Z4165,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 (R u1 Z1666 1) 37),(R Z3237 u31 31),(R u65 Z21 65)⟩,⟨Z477,Z2135,Z3782,Z477⟩,⟨Z804,(R u108 Z2472 108),Z3999,Z804⟩,⟨(R u85 Z1110 85),Z2796,Z4089,(R u85 Z1110 85)⟩⟩,⟨⟨Z88,Z1765,Z3318,Z88⟩,⟨Z519,(R u108 Z2255 108),(R Z3917 u127 127),Z519⟩,⟨Z899,Z2615,Z4018,Z899⟩,⟨(R Z1230 u96 96),Z2897,Z4114,(R Z1230 u96 96)⟩⟩,⟨⟨Z187,(R u101 Z1889 101),Z3467,Z187⟩,⟨Z554,(R u37 Z2285 37),Z3936,Z554⟩,⟨Z968,Z2659,Z4039,Z968⟩,⟨Z1341,(R u121 Z2940 121),Z4136,Z1341⟩⟩,⟨⟨Z402,(R u37 Z1972 37),Z3712,Z402⟩,⟨(R Z669 u69 69),Z2375,Z3961,(R Z669 u69 69)⟩,⟨(R Z1039 u92 92),Z2689,Z4057,(R Z1039 u92 92)⟩,⟨(R u28 Z1408 28),(R u121 Z3040 121),(R Z4153 u127 127),(R u28 Z1408 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1692 65) 101),(R u64 (R u32 Z3271 32) 64),(R u65 Z26 65)⟩,⟨Z488,(R Z2141 u44 44),Z3791,Z488⟩,⟨Z816,(R u57 Z2490 57),Z4003,Z816⟩,⟨(R u85 Z1156 85),Z2811,Z4098,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1782,Z3325,(R u65 Z116 65)⟩,⟨Z528,(R u108 Z2260 108),Z3922,Z528⟩,⟨Z923,Z2641,Z4024,Z923⟩,⟨(R u121 Z1271 121),(R Z2907 u128 128),Z4121,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z294 u69 69),(R u101 Z1895 101),Z3620,(R Z294 u69 69)⟩,⟨(R u28 Z568 28),Z2336,Z3940,(R u28 Z568 28)⟩,⟨Z979,Z2665,Z4043,Z979⟩,⟨(R Z1389 u92 92),(R u57 Z2949 57),(R Z4140 u127 127),(R Z1389 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z2000 101),Z3718,(R u1 Z408 1)⟩,⟨Z719,Z2395,Z3981,Z719⟩,⟨(R u85 Z1062 85),Z2693,Z4061,(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),Z3105,Z4157,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1723,(R u64 Z3276 64),(R (R u65 Z34 65) u69 69)⟩,⟨Z497,(R Z2191 u44 44),Z3835,Z497⟩,⟨(R u21 (R u1 Z836 1) 21),Z2562,Z4010,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),Z2838,(R Z4102 u127 127),(R u85 Z1168 85)⟩⟩,⟨⟨Z139,Z1813,Z3388,Z139⟩,⟨Z533,(R u108 Z2265 108),Z3928,Z533⟩,⟨Z929,Z2645,Z4029,Z929⟩,⟨Z1296,(R u57 Z2921 57),Z4128,Z1296⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1910 37),Z3658,(R Z323 u5 5)⟩,⟨(R u108 Z604 108),Z2348,Z3949,(R u108 Z604 108)⟩,⟨Z989,Z2678,Z4047,Z989⟩,⟨(R u32 (R u28 Z1395 28) 32),(R u57 Z3002 57),Z4145,(R u32 (R u28 Z1395 28) 32)⟩⟩,⟨⟨(R u65 Z441 65),Z2045,Z3724,(R u65 Z441 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z2406,Z3990,(R (R Z747 u16 16) u31 31)⟩,⟨(R u85 Z1069 85),(R u37 (R u21 Z2719 21) 37),Z4079,(R u85 Z1069 85)⟩,⟨Z1533,Z3158,Z4162,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1755,(R u64 (R u32 Z3282 32) 64),(R u65 Z64 65)⟩,⟨Z505,(R Z2195 u44 44),Z3881,Z505⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2588 u122 122),Z4014,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1215,(R u64 Z2861 64),Z4110,Z1215⟩⟩,⟨⟨Z175,(R Z1840 u44 44),Z3433,Z175⟩,⟨Z544,(R u108 Z2269 108),Z3932,Z544⟩,⟨Z945,Z2651,(R Z4033 u127 127),Z945⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2935 121),(R Z4132 u127 127),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z344,Z1957,Z3668,Z344⟩,⟨Z645,Z2369,Z3957,Z645⟩,⟨Z1016,Z2684,Z4053,Z1016⟩,⟨(R u32 (R u28 Z1401 28) 32),(R u57 Z3015 57),Z4149,(R u32 (R u28 Z1401 28) 32)⟩⟩,⟨⟨Z469,(R u57 Z2067 57),Z3763,Z469⟩,⟨Z772,Z2435,Z3995,Z772⟩,⟨(R u85 Z1104 85),Z2753,Z4084,(R u85 Z1104 85)⟩,⟨Z1546,(R (R Z3206 u122 122) u128 128),(R Z4166 u127 127),Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 (R u1 Z1672 1) 37),(R u64 Z3265 64),(R u65 Z22 65)⟩,⟨Z478,(R Z2138 u44 44),Z3784,Z478⟩,⟨Z807,(R u108 Z2479 108),Z4000,Z807⟩,⟨(R u85 Z1111 85),Z2797,Z4092,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z100 1),Z1770,Z3319,(R u1 Z100 1)⟩,⟨Z521,(R u108 Z2256 108),Z3918,Z521⟩,⟨Z903,Z2618,Z4020,Z903⟩,⟨(R u57 Z1239 57),Z2898,Z4115,(R u57 Z1239 57)⟩⟩,⟨⟨Z247,(R u101 Z1890 101),Z3505,Z247⟩,⟨Z555,(R u37 Z2291 37),Z3937,Z555⟩,⟨Z969,Z2661,Z4040,Z969⟩,⟨(R Z1367 u31 31),(R u121 Z2941 121),Z4137,(R Z1367 u31 31)⟩⟩,⟨⟨Z403,(R u101 Z1985 101),Z3713,Z403⟩,⟨Z678,Z2382,Z3972,Z678⟩,⟨(R Z1040 u92 92),Z2690,Z4058,(R Z1040 u92 92)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R u121 Z3041 121),Z4154,(R u32 (R u28 Z1411 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1698 65) 101),(R u64 Z3272 64),(R u65 Z27 65)⟩,⟨Z491,(R Z2168 u122 122),Z3823,Z491⟩,⟨Z821,(R u121 Z2516 121),Z4006,Z821⟩,⟨(R u85 Z1157 85),Z2813,Z4099,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1785,Z3327,(R u65 Z118 65)⟩,⟨Z530,(R u108 Z2261 108),Z3923,Z530⟩,⟨Z924,Z2642,Z4025,Z924⟩,⟨(R u121 Z1274 121),(R Z2909 u128 128),Z4122,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1898 101),Z3652,(R Z298 u69 69)⟩,⟨(R u28 Z573 28),Z2341,Z3941,(R u28 Z573 28)⟩,⟨Z980,Z2667,Z4044,Z980⟩,⟨(R Z1390 u92 92),(R u57 Z2952 57),Z4142,(R Z1390 u92 92)⟩⟩,⟨⟨(R u1 Z417 1),Z2009,Z3719,(R u1 Z417 1)⟩,⟨Z720,Z2399,Z3982,Z720⟩,⟨(R u85 Z1064 85),Z2697,Z4062,(R u85 Z1064 85)⟩,⟨(R u85 Z1487 85),(R u57 Z3117 57),Z4158,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1726,(R u64 (R u32 Z3277 32) 64),(R u1 Z37 1)⟩,⟨Z499,(R Z2192 u44 44),Z3861,Z499⟩,⟨(R u21 (R u1 Z842 1) 21),Z2563,Z4011,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1169 85),Z2839,Z4105,(R u85 Z1169 85)⟩⟩,⟨⟨Z141,Z1815,Z3412,Z141⟩,⟨Z539,(R u108 Z2266 108),Z3929,Z539⟩,⟨Z930,Z2647,Z4030,Z930⟩,⟨(R u28 Z1302 28),(R u57 Z2923 57),Z4129,(R u28 Z1302 28)⟩⟩,⟨⟨Z333,(R u37 Z1913 37),Z3663,Z333⟩,⟨(R u108 Z606 108),Z2353,Z3952,(R u108 Z606 108)⟩,⟨(R u28 Z991 28),Z2679,Z4048,(R u28 Z991 28)⟩,⟨(R u28 Z1397 28),(R u57 Z3010 57),Z4146,(R u28 Z1397 28)⟩⟩,⟨⟨Z459,Z2051,Z3746,Z459⟩,⟨(R (R Z749 u16 16) u31 31),Z2412,Z3991,(R (R Z749 u16 16) u31 31)⟩,⟨(R u85 Z1073 85),(R u101 (R u85 Z2736 85) 101),Z4081,(R u85 Z1073 85)⟩,⟨Z1536,(R u64 Z3172 64),Z4163,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1758,(R u64 (R u32 Z3283 32) 64),(R u65 Z69 65)⟩,⟨Z507,Z2214,Z3885,Z507⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2589 u122 122),(R Z4015 u127 127),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1221,Z2862,Z4111,Z1221⟩⟩,⟨⟨Z177,(R Z1842 u44 44),Z3439,Z177⟩,⟨Z546,(R u108 Z2271 108),Z3933,Z546⟩,⟨Z956,Z2653,Z4034,Z956⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2936 121),Z4133,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z346,Z1958,Z3670,Z346⟩,⟨Z648,Z2370,Z3958,Z648⟩,⟨Z1031,Z2685,Z4054,Z1031⟩,⟨(R u32 (R u28 Z1405 28) 32),(R u121 Z3027 121),Z4150,(R u32 (R u28 Z1405 28) 32)⟩⟩,⟨⟨Z470,(R u121 Z2096 121),Z3775,Z470⟩,⟨Z773,(R u64 Z2438 64),Z3996,Z773⟩,⟨(R u85 Z1106 85),Z2790,Z4085,(R u85 Z1106 85)⟩,⟨Z1591,(R (R Z3207 u122 122) u128 128),(R Z4167 u127 127),Z1591⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
