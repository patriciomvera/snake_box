import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9002857884217955877012) (lf 8389369941) (lf 17249050865)) (node (lf 14161191059) (lf 46734143692805) (lf 1908841) (lf 3342667)) (node (lf 10773132750418941878276) (lf 1794253) (lf 1135039063399366828) (lf 109962437656616)) (node (lf 7315267629) (lf 121510599237829) (lf 16712114357) (lf 7315267629))) (node (node (lf 11074117765) (lf 66524279136309) (lf 778327) (lf 3383707)) (node (lf 117110136283269) (lf 954875284611965060) (lf 57731139051561) (lf 3408225)) (node (lf 1368103) (lf 15906480269) (lf 131407076245678) (lf 116560447045686)) (node (lf 7449485359) (lf 135804653084887) (lf 16712130743) (lf 7449485359))) (node (node (lf 10134610055) (lf 8389107771) (lf 1876069) (lf 3326251)) (node (lf 1237141) (lf 127008023109831) (lf 132506789388489) (lf 3539303)) (node (lf 127005875364007) (lf 5436465225) (lf 9445818464106941382832) (lf 117661971955796)) (node (lf 7583703081) (lf 5973385289) (lf 2056315) (lf 7583703081))) (node (node (lf 110512261111941) (lf 12819292335) (lf 9003074083391570215076) (lf 3178821)) (node (lf 4093861909) (lf 99135754527527676485861384) (lf 68727060930661) (lf 3449251)) (node (lf 92919941079177) (lf 5704933395) (lf 2007251) (lf 138553766936676)) (node (lf 12550856883) (lf 104576584825608357357961242) (lf 141304224522429) (lf 12550856883)))) (node (node (node (lf 9798992004) (lf 93696104730989123407855638) (lf 68725718556749) (lf 3187075)) (node (lf 1220629) (lf 11953868503918762827780) (lf 57731273498665) (lf 3473749)) (node (lf 125905692598437) (lf 6241787981) (lf 1957999) (lf 126455112319016)) (node (lf 11879686309) (lf 8117540287063797563540) (lf 16443547861) (lf 11879686309))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 14967062734) (lf 3522847)) (node (lf 3691175943) (lf 47834058006599) (lf 66527500509225) (lf 3514795)) (node (lf 56628540153895) (lf 6376005711) (lf 70926084202545) (lf 131953610063926)) (node (lf 11879702695) (lf 8191327264458147414166) (lf 2039929) (lf 11879702695))) (node (node (lf 13356032135) (lf 8389107757) (lf 13134568226422340206628) (lf 3424565)) (node (lf 1220745) (lf 1035945575865450695) (lf 128108474212521) (lf 3211631)) (node (lf 1035927981531660455) (lf 7583965261) (lf 974931) (lf 136353669906516)) (node (lf 11879686313) (lf 119311441764553) (lf 16980599003) (lf 11879686313))) (node (node (lf 630797) (lf 1564849) (lf 108203214782563847118798918) (lf 3211591)) (node (lf 1279072875734843404) (lf 128106595147913) (lf 68726792429645) (lf 3187075)) (node (lf 792726454291169416) (lf 14430150867) (lf 2023635) (lf 138553901154406)) (node (lf 33538930286613) (lf 14967070931) (lf 9445872513900345131196) (lf 33538930286613)))) (node (node (node (lf 4630585349) (lf 105015642742935) (lf 121510666338508) (lf 3293443)) (node (lf 5704425477) (lf 125907840344261) (lf 66527500755017) (lf 3408215)) (node (lf 99517413499013) (lf 7315628109) (lf 1648378493358686254) (lf 100067638165556)) (node (lf 11611185293) (lf 9003002018649834291348) (lf 8121147495) (lf 11611185293))) (node (node (lf 4764803079) (lf 16845873339) (lf 1585337443887579224) (lf 3375401)) (node (lf 12282159251) (lf 56630687883271) (lf 128108608659625) (lf 3424613)) (node (lf 10846928735012546469894) (lf 14966989007) (lf 111225898279994892218925104) (lf 116561655005256)) (node (lf 16040452263) (lf 9076798001593970114710) (lf 13872496543862660726840) (lf 16040452263))) (node (node (lf 40134925950983) (lf 12685058221) (lf 130307766132933) (lf 3359031)) (node (lf 118757323341960) (lf 1646665) (lf 136904835670185) (lf 3482023)) (node (lf 1384489) (lf 925777) (lf 1007667) (lf 126458199326806)) (node (lf 1466419) (lf 14564384969) (lf 70926889492541) (lf 1466419))) (node (node (lf 385039) (lf 17248526513) (lf 128108608413863) (lf 3424585)) (node (lf 1288081174635429902) (lf 7969930299079227113608) (lf 13429788193594314162220) (lf 3416479)) (node (lf 1044931881915941000) (lf 14430134419) (lf 2056371) (lf 1966192)) (node (lf 11363446580124630417428) (lf 9224371956933029675162) (lf 9445872510601273245884) (lf 11363446580124630417428)))) (node (node (node (lf 10000343173) (lf 1107986125593821334) (lf 1826911) (lf 3449251)) (node (lf 117110136283283) (lf 125908377247941) (lf 62129454227529) (lf 3539287)) (node (lf 810742502202318980) (lf 14832738501) (lf 131407143362735) (lf 131953475846196)) (node (lf 8707709976289488437388) (lf 103366625961301253300994070) (lf 7986798647) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 1859683) (lf 3162411)) (node (lf 14429905047) (lf 113812943986823) (lf 136904835915977) (lf 3359079)) (node (lf 100616656707719) (lf 16040845519) (lf 132507057660081) (lf 131954818023496)) (node (lf 1450033) (lf 66526426882133) (lf 1153058410315284696) (lf 1450033))) (node (node (lf 13490004103) (lf 1564735) (lf 9003074085041039229124) (lf 3522871)) (node (lf 745499) (lf 99135754527527676485877828) (lf 9150634525732254580904) (lf 3252619)) (node (lf 89464347790445215167578120) (lf 131955422773452) (lf 13651140118577370775602) (lf 1753174)) (node (lf 11289668611578937106450) (lf 16711885013) (lf 14020102025499227422780) (lf 11289668611578937106450))) (node (node (lf 1543675923) (lf 1613893) (lf 8781695141208057757862) (lf 3162443)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 139104396091565) (lf 3539325)) (node (lf 1532079) (lf 12544200349672429731860) (lf 9224480056518695862450) (lf 1532079)) (node (lf 846776247694688404) (lf 761947) (lf 8658067569) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 1098981675319459988) (lf 761941) (lf 17249018097)) (node (lf 12013723795) (lf 55530236715013) (lf 62129454243941) (lf 3375445)) (node (lf 10773348923201055662084) (lf 1794255) (lf 1080994217999302828) (lf 116559507521576)) (node (lf 4094009381) (lf 119311307415701) (lf 16980549861) (lf 4094009381))) (node (node (lf 11074183301) (lf 66524279136297) (lf 778319) (lf 3375389)) (node (lf 1237015) (lf 1026932878649892996) (lf 66528037642313) (lf 3440993)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 1974385) (lf 117659958689846)) (node (lf 7449468967) (lf 119311441649815) (lf 16577781975) (lf 7449468967))) (node (node (lf 13355835527) (lf 4094074925) (lf 59930430971941) (lf 3309875)) (node (lf 1237129) (lf 118211393151111) (lf 132506789388457) (lf 3178861)) (node (lf 127005338427527) (lf 7583965263) (lf 9445818463007429755056) (lf 125358553464916)) (node (lf 11879702697) (lf 8120901717) (lf 8389615707) (lf 11879702697))) (node (node (lf 13490266249) (lf 105015844192430) (lf 9003074085041038983332) (lf 3227973)) (node (lf 6241345557) (lf 128106595147973) (lf 62129722662989) (lf 3473785)) (node (lf 128104447402149) (lf 6107619411) (lf 2007219) (lf 1867876)) (node (lf 12282388627) (lf 14967087323) (lf 139104664527037) (lf 12282388627)))) (node (node (node (lf 1089541) (lf 93696104703966975552176150) (lf 8389369941) (lf 3195139)) (node (lf 3556941843) (lf 11953940561512800755716) (lf 66528037642343) (lf 3490133)) (node (lf 99517145063557) (lf 7315529805) (lf 62129856897103) (lf 131952670539816)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 16443547829) (lf 12685025453))) (node (node (lf 1105927) (lf 4228358203) (lf 14967029966) (lf 3309861)) (node (lf 5838659591) (lf 56630687899719) (lf 132506789404901) (lf 3539297)) (node (lf 56627600613383) (lf 7449747535) (lf 70926084186161) (lf 136351656640566)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 13872528070710259417176) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 12685107381) (lf 107598382910851810972958756) (lf 3473717)) (node (lf 1777813) (lf 963883583378350214) (lf 136905372803273) (lf 3342703)) (node (lf 1035923583082487942) (lf 663629) (lf 974899) (lf 138552693194836)) (node (lf 132503030833321) (lf 136903762043093) (lf 16980598971) (lf 132503030833321))) (node (node (lf 13691363460) (lf 17248542897) (lf 108203214782563847118798886) (lf 3227975)) (node (lf 1279072875734794252) (lf 128107132035269) (lf 68726792429613) (lf 3219847)) (node (lf 1044931881915957412) (lf 14698586323) (lf 2023603) (lf 1884262)) (node (lf 33538661720085) (lf 16846151899) (lf 9445872513900345000124) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 855784546461073558) (lf 138553297944788) (lf 3326211)) (node (lf 5704687637) (lf 125908377215173) (lf 66527500754985) (lf 3424599)) (node (lf 125906229502117) (lf 14027432133) (lf 132507192058063) (lf 109963242962996)) (node (lf 15906218149) (lf 1761367) (lf 8121147479) (lf 15906218149))) (node (node (lf 4764852231) (lf 16845889723) (lf 1585337443887579216) (lf 3408169)) (node (lf 14429642899) (lf 12027736546106405347334) (lf 136905372803303) (lf 3457381)) (node (lf 100617059377319) (lf 16040730831) (lf 132507191877809) (lf 117661166649416)) (node (lf 12819226767) (lf 1777753) (lf 13872528070709319761976) (lf 12819226767))) (node (node (lf 40134925950981) (lf 16980091061) (lf 130307766132901) (lf 3408183)) (node (lf 1269787) (lf 44535120453701) (lf 9150666052579048063176) (lf 3359091)) (node (lf 26940786663461) (lf 132505178595529) (lf 811091) (lf 131955757547606)) (node (lf 3691421747) (lf 16711885015) (lf 68726792364093) (lf 3691421747))) (node (node (lf 647183) (lf 2105533) (lf 131407143297191) (lf 3457353)) (node (lf 1288081174635397134) (lf 8560226109437932765320) (lf 139104396091621) (lf 3441021)) (node (lf 163831125229612) (lf 981902380739747986) (lf 1859795) (lf 138555109113976)) (node (lf 11363464594523139899412) (lf 1810525) (lf 2105473) (lf 11363464594523139899412)))) (node (node (node (lf 11074084997) (lf 1107989974220062870) (lf 6376087639) (lf 3482023)) (node (lf 12147925125) (lf 117111747289221) (lf 62129454227497) (lf 3359067)) (node (lf 1026915284316102788) (lf 15906480325) (lf 131957436235982) (lf 138550545711156)) (node (lf 1433647) (lf 103367511432038939215151126) (lf 7986667575) (lf 1433647))) (node (node (lf 10134560903) (lf 1548349) (lf 6913040483) (lf 3195179)) (node (lf 118209782145171) (lf 127008023060679) (lf 136904835915945) (lf 3408231)) (node (lf 127005875314855) (lf 14966972559) (lf 9445818464107210014928) (lf 136352864600136)) (node (lf 3288719401) (lf 5973401673) (lf 1121531563521933528) (lf 3288719401))) (node (node (lf 110512261111943) (lf 4228341815) (lf 9003074085041039229092) (lf 3326265)) (node (lf 12483518610) (lf 99135164195684672269221896) (lf 9150666052579047833768) (lf 3375481)) (node (lf 89464347826474012186542088) (lf 1728595) (lf 2023669) (lf 126459138850916)) (node (lf 12282405043) (lf 16711885001) (lf 14020102025498287898684) (lf 12282405043))) (node (node (lf 10134659219) (lf 46734412161093) (lf 9076843046387410583718) (lf 3195211)) (node (lf 55528894308389) (lf 745551) (lf 132507057627309) (lf 3383707)) (node (lf 12483674284) (lf 12544182333624451366932) (lf 16980582645) (lf 12483674284)) (node (lf 1098981675319574692) (lf 68725718605909) (lf 8658034801) (lf 1098981675319574692))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 8389369933) (lf 141304157634800)) (node (lf 14161207443) (lf 55531042086981) (lf 66527500755045) (lf 3391829)) (node (lf 99517413531813) (lf 14631420108) (lf 1135039063399170220) (lf 117659019165736)) (node (lf 7315234853) (lf 121510330671253) (lf 16980549845) (lf 7315234853))) (node (node (lf 13221666949) (lf 66524279119913) (lf 6376087639) (lf 3522845)) (node (lf 3691175955) (lf 1026937276964839556) (lf 66528037642281) (lf 3473761)) (node (lf 56628003282983) (lf 1695823) (lf 70926084202605) (lf 125356540198966)) (node (lf 7449600047) (lf 122609976533143) (lf 16577781943) (lf 7449600047))) (node (node (lf 11208417415) (lf 68723570810925) (lf 59930162274341) (lf 3375413)) (node (lf 1777815) (lf 127007486173319) (lf 136904835899593) (lf 3309933)) (node (lf 127005875298439) (lf 663631) (lf 1007735) (lf 126458065109076)) (node (lf 132503030849705) (lf 66526426865737) (lf 8389615675) (lf 132503030849705))) (node (node (lf 900812293645844612) (lf 1564861) (lf 1892455) (lf 3293509)) (node (lf 6241624085) (lf 128107132035271) (lf 68727060930637) (lf 3506553)) (node (lf 128104984289445) (lf 5839151123) (lf 2056439) (lf 131956831289446)) (node (lf 1482805) (lf 16846135515) (lf 139104127525053) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 93696104730988573316399126) (lf 139103053766869) (lf 3227907)) (node (lf 46732801122323) (lf 11953940565911115702276) (lf 62129454243913) (lf 3539285)) (node (lf 125906229469349) (lf 6241755205) (lf 62129856897071) (lf 138549740404776)) (node (lf 15906250925) (lf 9002984002601856041108) (lf 16443416757) (lf 15906250925))) (node (node (lf 1543577607) (lf 3959840795) (lf 12987084340327049003088) (lf 3326245)) (node (lf 5838921751) (lf 47833655336967) (lf 136904835916005) (lf 3375461)) (node (lf 56628540203047) (lf 7449731143) (lf 111225898279995991999184976) (lf 138550679928886)) (node (lf 16040468655) (lf 9076770979996205891734) (lf 13872528070710259417144) (lf 16040468655))) (node (node (lf 1122313) (lf 16980091067) (lf 13134550210374361710628) (lf 3506485)) (node (lf 14563844233) (lf 1035941177416278150) (lf 136905372803241) (lf 3408241)) (node (lf 1035927981128999046) (lf 7583965257) (lf 1007715) (lf 1736788)) (node (lf 16174686381) (lf 14564384981) (lf 138555311210682) (lf 16174686381))) (node (node (lf 13691617421) (lf 2105535) (lf 108203214755541699262988326) (lf 3342663)) (node (lf 6375858199) (lf 128106595131529) (lf 68726792233005) (lf 3375485)) (node (lf 1044928033423917192) (lf 14295916691) (lf 2056419) (lf 136355548954736)) (node (lf 11363464596172608782372) (lf 14967070875) (lf 9445872513899808129212) (lf 11363464596172608782372)))) (node (node (node (lf 4630683653) (lf 1107989974220161190) (lf 138553297944780) (lf 3350935)) (node (lf 12147925139) (lf 117111478853765) (lf 57731273269289) (lf 3473751)) (node (lf 125905692565637) (lf 14832771277) (lf 132507192058031) (lf 125356405981236)) (node (lf 15906349229) (lf 48934106488855) (lf 8121147447) (lf 15906349229))) (node (node (lf 2617434119) (lf 12550824091) (lf 1585337443887546448) (lf 3457321)) (node (lf 12282159239) (lf 118211393167559) (lf 132506789404873) (lf 3506533)) (node (lf 96218610196615) (lf 14966972615) (lf 132507057856689) (lf 125357748158536)) (node (lf 16040583343) (lf 5973401685) (lf 9445854497302812360920) (lf 16040583343))) (node (node (lf 4899282953) (lf 16980091053) (lf 128108474179749) (lf 3473719)) (node (lf 221203) (lf 57729259987013) (lf 9150666052579048063144) (lf 3391859)) (node (lf 22542605918217) (lf 132505178579145) (lf 811059) (lf 136353804124246)) (node (lf 3959857203) (lf 136903762026697) (lf 14020102025499227553884) (lf 3959857203))) (node (node (lf 13825597574) (lf 2105521) (lf 9076870068535266394310) (lf 3490121)) (node (lf 1351717) (lf 8560262138234951729288) (lf 132507057823949) (lf 3473789)) (node (lf 1433773) (lf 1744981) (lf 1859763) (lf 2031736)) (node (lf 11363464596172608667668) (lf 6241869909) (lf 70926889590897) (lf 11363464596172608667668)))) (node (node (node (lf 13221568645) (lf 9076653868811560468630) (lf 778331) (lf 3514795)) (node (lf 14295408773) (lf 125907840311429) (lf 66527500738633) (lf 3318163)) (node (lf 1026919682362613892) (lf 15906611405) (lf 131957436235950) (lf 1474612)) (node (lf 3288719399) (lf 103367511405016791359471638) (lf 16712130791) (lf 3288719399))) (node (node (lf 11208302727) (lf 4094124085) (lf 15504023779) (lf 3244331)) (node (lf 118209782145159) (lf 118210990497927) (lf 128108608430249) (lf 3457383)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 9445818464107210014896) (lf 138551887888456)) (node (lf 62125695688745) (lf 8120901719) (lf 1153058410315186392) (lf 62125695688745))) (node (node (lf 11342520453) (lf 4228309039) (lf 8707908163813707907236) (lf 3350935)) (node (lf 14631002258) (lf 99135754527523827993837576) (lf 9150666052578913616040) (lf 3408249)) (node (lf 89464347826477860678582280) (lf 5839167571) (lf 2056437) (lf 131956697071716)) (node (lf 12550840499) (lf 1117012018962530504) (lf 141304224768189) (lf 12550840499))) (node (node (lf 10403094675) (lf 55530505183301) (lf 9076870068535266164902) (lf 3244363)) (node (lf 55528894341157) (lf 181425459019852) (lf 139104127590605) (lf 98967321215016)) (node (lf 1417261) (lf 12544200348022960848916) (lf 16712114405) (lf 1417261)) (node (lf 1098981675319574676) (lf 8389369947) (lf 141304224751857) (lf 1098981675319574676))))) (node (node (node (node (lf 1204359) (lf 93696104730989123407855654) (lf 1024093) (lf 3162371)) (node (lf 7748434236364146507923) (lf 55531042021381) (lf 57731273498697) (lf 3424597)) (node (lf 95119098552453) (lf 5436448837) (lf 1135037413527748780) (lf 125355600674856)) (node (lf 7315365933) (lf 9003002018649834406084) (lf 16980549813) (lf 7315365933))) (node (node (lf 13221798021) (lf 1405154423445291048) (lf 14967062742) (lf 3440927)) (node (lf 47832446984211) (lf 1630279) (lf 62129453998121) (lf 3490145)) (node (lf 30239321546759) (lf 5436465223) (lf 62129856946225) (lf 126456051843126)) (node (lf 7449468943) (lf 9076798002144061571270) (lf 16577650871) (lf 7449468943))) (node (node (lf 13355901063) (lf 8389107765) (lf 13134568226422340206660) (lf 3391797)) (node (lf 14563860617) (lf 127008023044231) (lf 136904835899561) (lf 3342701)) (node (lf 819750800968704134) (lf 5436448841) (lf 974947) (lf 131955623329876)) (node (lf 16174686383) (lf 8120901705) (lf 8255135803) (lf 16174686383))) (node (node (lf 368653) (lf 17248542909) (lf 57731273252903) (lf 3342661)) (node (lf 1279072875734843412) (lf 119310502125705) (lf 68727060930605) (lf 3539321)) (node (lf 128104447385737) (lf 6107586579) (lf 2023651) (lf 136354877866086)) (node (lf 29140480991253) (lf 14832853147) (lf 9445872513900345131228) (lf 29140480991253)))) (node (node (node (lf 2483101701) (lf 100617327796375) (lf 139103053717709) (lf 3252619)) (node (lf 3556941829) (lf 117111747322053) (lf 62129454243881) (lf 3359063)) (node (lf 125905424130181) (lf 7315497029) (lf 1648379043718479918) (lf 1376296)) (node (lf 12684992677) (lf 9003002017000365523092) (lf 2023543) (lf 12684992677))) (node (node (lf 2617319431) (lf 12819341499) (lf 1585318752055656528) (lf 3227943)) (node (lf 47832446984199) (lf 56630687948871) (lf 128108608659657) (lf 3391845)) (node (lf 56628540137479) (lf 14027448519) (lf 111225898279995991730552880) (lf 1490998)) (node (lf 12819226791) (lf 9076798002144061472918) (lf 13872528070710259286072) (lf 12819226791))) (node (node (lf 2751537159) (lf 139100906021045) (lf 13134568226422339960868) (lf 3522869)) (node (lf 1777801) (lf 1035945575865442438) (lf 132506789159081) (lf 3457393)) (node (lf 1035927981531652230) (lf 663625) (lf 1007699) (lf 125358687682646)) (node (lf 16174686377) (lf 136903762043081) (lf 2072701) (lf 16174686377))) (node (node (lf 122887) (lf 1548465) (lf 108203214782563847118569510) (lf 3408201)) (node (lf 1288081174635429910) (lf 8560262142083443769540) (lf 13429734148748914294828) (lf 3391869)) (node (lf 1044931881915957384) (lf 14698602707) (lf 2056403) (lf 138554572243056)) (node (lf 11363464596172608782356) (lf 16846119067) (lf 9335178535360133824700) (lf 11363464596172608782356)))) (node (node (node (lf 4630814725) (lf 1107989974220161174) (lf 138553297895628) (lf 3416479)) (node (lf 14295408787) (lf 125907571875973) (lf 66528037642341) (lf 3490135)) (node (lf 125906229436549) (lf 15906513101) (lf 132507191861423) (lf 126455917625396)) (node (lf 15906218125) (lf 103367511432038939215151174) (lf 7986798679) (lf 15906218125))) (node (node (lf 4764917767) (lf 16845856923) (lf 1585337443753328720) (lf 3522857)) (node (lf 14429642887) (lf 127007486189767) (lf 132506789404841) (lf 3539301)) (node (lf 127005338443943) (lf 16040714439) (lf 141303419347121) (lf 126457259802696)) (node (lf 8781505959783715618958) (lf 48934106603593) (lf 1153058410315284712) (lf 8781505959783715618958))) (node (node (lf 11342520455) (lf 139100905971885) (lf 130307497435301) (lf 3506487)) (node (lf 483355) (lf 40136939708425) (lf 8855486620552901755048) (lf 3539315)) (node (lf 89464347826477860678582308) (lf 114912791199944) (lf 679987) (lf 138552827412566)) (node (lf 3557187603) (lf 14564368585) (lf 14020102025499227553852) (lf 3557187603))) (node (node (lf 13825851535) (lf 140750240579760) (lf 9076870068535266394278) (lf 3539273)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 139104396091597) (lf 3506557)) (node (lf 1532077) (lf 12544200349672429731908) (lf 1728691) (lf 2064508)) (node (lf 103915996881045) (lf 8389369947) (lf 8658067577) (lf 103915996881045)))) (node (node (node (lf 10000375941) (lf 31339772813353) (lf 6376054863) (lf 3547567)) (node (lf 14295670933) (lf 125908377182341) (lf 66527500738601) (lf 3375457)) (node (lf 1026919682631049348) (lf 14832738445) (lf 131957436039342) (lf 109963377180726)) (node (lf 4228259887) (lf 103367511432038939215052822) (lf 16712130775) (lf 4228259887))) (node (node (lf 13355786375) (lf 68723570860085) (lf 15436906723) (lf 3309867)) (node (lf 963870385950048390) (lf 127007083520135) (lf 136905372803301) (lf 3506535)) (node (lf 100617059360903) (lf 1712209) (lf 9445818464107209818288) (lf 1638472)) (node (lf 3288703017) (lf 66526426882121) (lf 1153058410180968664) (lf 3288703017))) (node (node (lf 13490004101) (lf 12819325111) (lf 9003056068993060733092) (lf 3547567)) (node (lf 14631256219) (lf 99135754527527676485877768) (lf 1941613) (lf 3424633)) (node (lf 97318121824421) (lf 6107603027) (lf 2007267) (lf 136354743648356)) (node (lf 12148170899) (lf 6376104027) (lf 139105067180221) (lf 12148170899))) (node (node (lf 12013707411) (lf 55531042054213) (lf 9076870067985174806694) (lf 3293515)) (node (lf 55528894275589) (lf 1695949) (lf 139104127590573) (lf 100066832859176)) (node (lf 4094042157) (lf 12544200349672429617172) (lf 16712114389) (lf 4094042157)) (node (lf 1098977826827436180) (lf 6241820749) (lf 17249050873) (lf 1098977826827436180))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de61e383c30e61 0x1dee15583bb072d 0x1df6157841f072d 0x1dfe1e183bd0e81) (w 0x84e109856b0435 0x7e60fc85630405 0xe6a10dc1db042d 0x153c1bb478186ba)) (q (w 0x1bcc34487838baa 0x1ac435986190c36 0x138413f8499089e 0x1e1e25e82f28f0b) (w 0x1e2602c805f0011 0x1b343c5c6f10d5d 0xe7c2a483988f1b 0x17c42ae85ec8733))) (q (q (w 0x17b637d868e873f 0x17c623685550415 0x186c30e86bd0cae 0x4a41cc86950d2e) (w 0x186e2cd82ab092a 0x1bba34ac6fb0ca1 0x1e46350878f8de2 0x157c23147938baa)) (q (w 0x15d423b445d88ba 0x9415144638ad6 0x179c1c3838b09e6 0x1e561b585850b92) (w 0xe6a03ec07d01b5 0xe223cbc54b0aae 0x8221c4c3910ac2 0xde21c8c0ad03a6)))) (q (q (q (w 0x223ccc35d076e 0xe723cdc0950136 0x166c1db879d815a 0x15a41d7479f86ba) (w 0x156c0fe43a98752 0x28414a838c875f 0x1c6c27987148f43 0x15942f3471b8e32)) (q (w 0x1e9621d84688f47 0x1e9e1ec83db0e61 0x1e9c39d83d70e91 0x1e9e04f838a8e77) (w 0x1ea634786fb0d05 0x16e42b285e90eed 0x1cfc26587708f57 0x17fc3bb47ad8b7e))) (q (q (w 0x16fc2ad85bc8f5f 0x1ec637d869e8b7f 0x1b4e31086d30ab1 0x12a3d9c6e10c91) (w 0x1ebc3ba47b5857a 0x81c34a86448f6f 0x1eee26885be8f73 0x1a123dec5530899)) (q (w 0x1f0635087bf8de2 0x11623e1c69f085d 0x1ec434747c58992 0x7c23e3c42f0f63) (w 0x1ec41cb47c98442 0x1f3615d847a8f97 0x10cc353c6a90d4d 0x1f4615d83ac8f9f))))) (q (q (q (q (w 0x10ba343c6e10d0d 0x1f4e1e1837f0f82 0x1e9a147c28f070d 0x132c2df47a78b1a) (w 0x1f5e0e4817a8fab 0x1f22328c651040d 0x137c2f747c983a6 0x167c3ac47d987e6)) (q (w 0x1f76279839e8fb7 0x158c3efc5710bd1 0x15ec2c287488fc3 0x1c7404f874c8e93) (w 0x1c6404f87468fc7 0x18fc34e867e8fcb 0x16e23f3c17305fa 0x13442dd47e98b42))) (q (q (w 0x1fb60e782768fd7 0x17aa3f7c2bd0011 0x19023f8c58704a6 0x1f22320c1730c2a) (w 0x1b723dcc2210f72 0x16bc3f9c6470de2 0xda41c547f58f92 0x74c2ca87b88fef)) (q (w 0x1fe609c82128f73 0x1fd62ca82210fe9 0x5ea3fdc5550899 0xc4c17b47fd8b96) (w 0x6240bd47ff85ea 0x200e37886469003 0x201634586a90c99 0x1b44344480783e2)))) (q (q (q (w 0x11341bd88098d66 0x20363e084369017 0x22407c3ed0851 0x4cc109481183c6) (w 0x7cc2ab837c9027 0x205e406837e902b 0x5c240cc6a90d15 0x137c1cf481b839e)) (q (w 0x207e37086de903b 0x1ae2410c7bf0db9 0x15dc10c48238df6 0x74410c48258ad2) (w 0x18fe31f8172904f 0x20a625e813d02dd 0x179a415c3370a41 0x4140b8482d8ac6))) (q (q (w 0x2cc004482f8392 0x70c0b74831816e 0x77405f817b008a 0x862041c82f0106) (w 0x2c400448338b4e 0xef41cc4835816a 0x133c0e7816e906f 0x20ee41a872e9073)) (q (w 0x1bca3d9c7b30de5 0x1ecc2ec483d8dc2 0x20fe04b80088f67 0xaec3ac4841813a) (w 0x21162bf85ba9087 0x1cfa423c5450bb1 0x21143a688498782 0x167423888430766)))))) (q (q (q (q (q (w 0x210c1da874c9087 0x212e18d85049087 0x16741d988451085 0xa4c22f484388e2) (w 0x101c3d981ec909b 0x155c0f747b3848e 0x21463708670909f 0x10d416f88538d46)) (q (w 0x186433882de90ab 0x1832338c6a300aa 0x431e88578db2 0x117c0c9850490b3) (w 0x64c0b8485b88b2 0x5ea42ec505031a 0x19f242fc24f04ae 0x215e17e800110ae))) (q (q (w 0x17623c9c7930859 0x218e21b88618f22 0x7b2432c29f10b5 0x1bc4337486783a6) (w 0x21ae16c88698d0a 0x81a436c4fd08b1 0x1854309486f83a6 0x18560ef80868c27)) (q (w 0x117c0c685371095 0x14de086845b02e2 0x1abc1bb8553088d 0x1a5a357c6170d0a) (w 0x21c632b884b8d52 0x5ea439c0fb02ad 0x24c1bc487583c2 0x1e4421b48778806)))) (q (q (q (w 0x3ec250844c8f23 0x1f2e3e5843090f3 0xe5a43dc7c10861 0x1384394487d8b36) (w 0xd7443e487f8e4a 0x2186430843090fb 0x22062a0818d0a75 0x141a1c8c59b0721)) (q (w 0x82a440c53b1102 0x1aa433a488390e2 0x22161a884348ceb 0x16da443c27f06ed) (w 0x1a1c37948898b02 0x9e42ea837f0d0f 0x222e22d845f09be 0x22362ec854f06f1))) (q (q (w 0x186430e86f30d16 0x230cc6490c9a 0x1942306c60f0c1a 0x15f422c460f8c42) (w 0x6bc0d482768c3b 0x7c42ab83788c43 0x14ee19f853a8c93 0x14f42a083170a0d)) (q (w 0x223e19f85408ca3 0x2246389827f0e29 0x224e392827f0e3d 0x85a44ac30f0ba9) (w 0x7ea44bc14110ea 0x187c31b489983b6 0x196630f86588c6f 0xb7a44dc13702f5))))) (q (q (q (q (w 0x193a44ec34d094e 0x21640b9461f8c3e 0x216633782d88c9f 0x10da44fc1131131) (w 0x18640f7485390a6 0x9fc435837e9143 0x1dc43b18499069a 0x228e301886b8e7e)) (q (w 0xde231ec63d02e5 0x229e2ea88a58d0e 0x1752454c5450a92 0x111a455c3790a9e) (w 0x12843ae48ad8a9a 0x19f633e82fc915f 0x1762458c24b02f5 0x1a1437783770a9e))) (q (q (w 0x1b4436746858c2e 0xb62459c6a50d9f 0x1dc245ac27f0932 0x19ba45bc7770bfa) (w 0x19d416c48b98f16 0x22f63c586329177 0x7f245fc02303f9 0x1b4433948c1831e)) (q (w 0x230e434837a8ce7 0x2462c4ff08b5 0x18d2303c6090c0e 0x100c21846098da2) (w 0x231e441839c8c6b 0x8e2464c4190861 0x74c10548cb83c2 0x233e1ea85ba919b)))) (q (q (q (w 0x22468c29f08bd 0x158c10b48d3804e 0x3ec250815a91ab 0x23662a885d891af) (w 0x191c37788db83de 0xd3439f46178c2e 0xe643d884348c8f 0xdb40f185788ddf)) (q (w 0x16743d785b691bb 0x17fc2db48df88e2 0x238e2bd877691c3 0x18c2422c3d91089) (w 0x166c46348e58df6 0x100c4068876918f 0x238c46f480d86ba 0x238e031873e91bf))) (q (q (w 0x1e761ae859b0f39 0x1384473c6030ee1 0x1a0c1bc81e90bb6 0x1e7434786fb0dda) (w 0x7a61ae84010be6 0x1bb612380931141 0x4843cec0ad118d 0x22861ae81d3054e)) (q (w 0xa9c45081e90ec5 0x237c42187590afa 0x1d320f4c57f0e9a 0x24c45148a18afe) (w 0x228415384010afa 0x237c42181e90576 0x9b446a41e98e5e 0x1bec34188769143))))))) (q (q (q (q (q (q (w 0x10841cc88a38d1e 0x28c05c875906ba 0x15fc153874d1142 0x235612388609143) (w 0x7a2474c4e10ba9 0x7a6421859d1142 0x15e2450c3690755 0x16ea11ac237046a)) (q (w 0x1ec4216423787b6 0x1dc41a6880c91d7 0xf6c3ac873f0c06 0x21142dd874d07a6) (w 0x210c238859d03d2 0x21c41ce41e98be6 0xe5a106c59b041a 0x16042dd480d8a9e))) (q (q (w 0x16741e9871d10e3 0x1c72476c1e908e2 0x191c21641e983d2 0x7f2323c4010d3e) (w 0x28c0ed821b04ce 0x1a3c43e83990e5e 0x10842f986470df6 0xf6c2c0879b054e)) (q (w 0x99e473804910e2 0x7f4323c2511161 0x210c13387589163 0x23b42ce847103d2) (w 0x11c4422874d11be 0x24c43541e98b3a 0xa9c3a684010e3a 0xb2c17f832f1102)))) (q (q (q (w 0x16f42be83d307b6 0x167444488450b6e 0x210c23984710092 0x7a60f488df0b9e) (w 0x9fc2ed868706ed 0x16f631b815684cf 0x1bb2421c3690719 0x1bec35646ed8816)) (q (w 0x22062aa844890d7 0x15fc46748df83e2 0x15fc1e585ba919f 0x23be2a9846891db) (w 0x15ac2f4845303f5 0x16042df85b90aca 0x23ce205837891e3 0x23d606b80d90fcd))) (q (q (w 0x1674256843d08f5 0x97c130817a91ef 0x21a643482e091f3 0x22620acc63702b1) (w 0xeb245fc1db117e 0x169c05d88fb86e2 0x23fe1b6800891fb 0x24063c087a906f1)) (q (w 0x1762481c08903f9 0x46c0fd48a5914a 0x862482c17703ba 0x7e2483c0470092) (w 0xcdc28f490981ea 0x24362a9846c9217 0x52a487c4b90b75 0x209410b8911835e))))) (q (q (q (q (w 0x241c48849138aee 0x2e41d68219042e 0x1e643d4839c9223 0xd742cb82ab076e) (w 0x1aa435f846c8f33 0x205234bc6970aaa 0x1ea604982470816 0x165c1ce86970419)) (q (w 0x1a5e06c83e0841b 0x111a358c6e10d61 0x137c2f448159012 0x1a6c37d8622922b) (w 0xd8c06c869701ce 0x1a5e36886bc8c47 0x16e435ec5810e39 0x1ae647286b8922f))) (q (q (w 0x1c72472c1a90295 0x23d248cc72f043e 0x13842eb491b80e2 0x1a2432587a8923b) (w 0x247e36886b28f53 0x16ea490c3f30711 0x167425689238afa 0x249e25985be924b)) (q (w 0x24a62f5857103f9 0xddc1bd83f30112 0x15c448a844e9257 0x80e10181fd01ea) (w 0x1aa42aa864d03e5 0xddc359868b10f2 0x1ea420580930da2 0x852345c0fb04fe)))) (q (q (q (w 0x20f436f46a98282 0x16ac368c5d90d67 0x20f62f686da8dbf 0x20f41cd492d8732) (w 0xee41ae892f8b56 0x24ce12f817a9263 0x113249ac9070011 0x6c0fc493784f2)) (q (w 0x20841bc40198032 0x88c39748218b56 0x12a424987369273 0x24f627985e89277) (w 0x24fe3a982ab0e71 0xe74226886b0d1d 0x21ae21d82ab04fe 0x11ea0d5c1ab1001))) (q (q (w 0x164c4984801807e 0x250604f838c9263 0x250e2af857503f5 0x7fa4a2c27905c1) (w 0x25024a3c55f0aea 0x24a4c58d06d2 0x19c47a46138c26 0x14fa47ac0e701d6)) (q (w 0x168c23d494b836a 0x253e21e84ab129b 0x1d724a8c05505c1 0x8624a9c4a5093e) (w 0x1b342964955828a 0x25660e0877092af 0x46a106c2ab0419 0x45c0ff495b88aa)))))) (q (q (q (q (q (w 0x38c077495d8b16 0x1a0c313837b06ee 0x1a3c34986fb0dc2 0xd741db827f0736) (w 0x189e0d8821481c7 0x76c10d81af0431 0x15942e5817b0d1f 0x1b8621d846a8d27)) (q (w 0x86a354c5a50d51 0x23040ff495f8b4a 0x1400180be9183 0x242611d890892c3) (w 0xaac4b1c43b08d9 0xa4c08d49658b2e 0x1d1a4b3c1ff071a 0x9340bd49698382))) (q (q (w 0x24c479496b84aa 0x24061ae890092db 0xe5a4b7c01d0719 0x197c31449718556) (w 0x25ce2c987748c53 0x25d625484a50e71 0x11824bbc0ad0e59 0x17d43bb49798ada)) (q (w 0x25f63fe85ea92f7 0x2fe0ed81df017d 0x25fe01081910235 0x86a4c0c5811131) (w 0x168444449838b42 0x23b62cf88ec930b 0xeba4a4c3cd1291 0x16c41443af8ad6)))) (q (q (q (w 0x21362c4884c9053 0x2342462c5831189 0x16344a048d18b12 0x259624389649283) (w 0x1df23bdc5970ef5 0x169444b477d8b2e 0x244e2b48912912f 0x2352432c58910c9)) (q (w 0x109431148d5880e 0x14de2c08536884b 0x80a311c5871255 0x165c43542038b0e) (w 0x1846308800090d7 0x5ca000c60b0001 0x18ec0b9460b8c72 0x76632181d882e7))) (q (q (w 0xbf231cc67905f9 0x19fc17e463b8cf6 0xbf634082fc8c87 0x15621f0c69b07c1) (w 0x1b5c2ac46798daa 0xf8637d83e08ab3 0x189233cc6f10cf1 0x1ba430546258cbe)) (q (w 0x18e637486388c17 0x5ca000c6eb0001 0x1bac31d41738dd6 0x18be36c862e8c77) (w 0x19aa32fc6d90cc5 0x1a7433246638db2 0x184634e86108ccb 0x18b2321c69d0c85))))) (q (q (q (q (w 0x197432d462d8cba 0x19762c088be8cb7 0x1e52335c8970425 0x131c29b467b8602) (w 0x19fe123868a8a6f 0x20a340c5a71221 0x121c435408383b6 0x1a6e07d88de8d17)) (q (w 0x15cc2ed84df08c1 0x16241c4838d07e6 0x1b5607d844e8d3b 0x1b5e07d87fb03d9) (w 0x1cd236cc2950011 0x193a374c4a9093e 0x7bc07c81d703aa 0x6c08d41d583ea))) (q (q (w 0x1b5a375c1ff1182 0x7b236bc8030f16 0x1bcc30f86b11102 0x126c27085d70df2) (w 0x169423d46b181f6 0x822379c13b0de3 0x258406842098cb2 0x140c0ca85ea8df7)) (q (w 0x5b40c4811e8f2b 0x4f425e88290ff7 0x16b43f981ee90d7 0x7fa440c22103a6) (w 0x2244bc10d03be 0xc3c3f348bf813a 0x2446224844d0302 0x24ae3b1827f0e7d)))) (q (q (q (w 0x1dc24c3c10b03fd 0x1ca24c4c763092e 0x1d8a4c5c725092e 0x1cd24c6c73f093a) (w 0x1e024c7c4970946 0x1d924c8c5930772 0x224c9c485092e 0x179a4cac8250272)) (q (w 0x23fc3d347958f2a 0xe1c18d879491ff 0x3bc48d80f2932f 0x112248dc0f300e6) (w 0x15343258999923e 0x3ec24d86b103da 0x9e41c7499b89c2 0x1ac42a8899a933b))) (q (q (w 0x266e01181fa8d63 0xa22482c90503ba 0x15342ea499f8cc2 0x26863c5878f0892) (w 0x268e1b0835f10ad 0xb824d2c34d05c1 0x3d4226485390a6 0xddc044855303f2)) (q (w 0x64c28149a786fe 0x1efc3c589a69353 0x7ec18e89a8934f 0x15942b585e90bd6) (w 0x17ac0c687fc9353 0xf2c2dc418d873e 0x193a3fec59f0afe 0x46a4d5c1250256)))))))) (q (q (q (q (q (q (q (w 0x7ec0fe80230326 0x26b61cf85eb0ae2 0x24160ee890503f9 0x26be1a1834905f9) (w 0x1b824d8c56f0759 0x1f6429849b38252 0x107421847d9886e 0x9c15143f587ea)) (q (w 0x26d6094846c883b 0x10da147c40f051d 0x138422343498692 0x138420089a0936f) (w 0x26ee044838a9373 0x9044dec5c50bb1 0x1e862c687a08483 0x18e631c86c309e1))) (q (q (w 0x26fe2d182bb074d 0x199a278c18109e1 0x270600a82890c26 0xeaa4e1c1db03f9) (w 0x81a4e2c3690792 0xdc23649c7833e 0x6840ce86e09393 0x272e48f86e28343)) (q (w 0x164421d85b10892 0x161c12989c2939b 0xd601a89c8939f 0x1dac25a82bb1299) (w 0x111a4a6c7710e7e 0x94c44c49c98876 0xc4422749d18b0e 0x19043634311861a)))) (q (q (q (w 0x2756300877093a7 0xaec23a49d78eee 0x258e2c8896293b3 0x46a4edc4df0bcd) (w 0x4c0ad49dd89f2 0x278601382a493bf 0x278e1b483c90fa1 0x86a4f2c5910dc1)) (q (w 0xc6420a49e78b4e 0xc2c3c149e9871a 0x1b1427749eb860e 0x170c2ec46438c86) (w 0x14540a0847693db 0x27c6130827693df 0x77c04c88c112cd 0xeb24b3c7a10b1a))) (q (q (w 0x27ce2d382bd017a 0x26ca070c0e107c1 0x22f40ad49f58b32 0x22f621d8129089a) (w 0x12244d9832d08d9 0x26ce09485990876 0x27de1e48369137d 0x11ec23a81b102f5)) (q (w 0x17ac27c856d0b96 0xbfc21449f9873e 0x12d415d82f693f7 0xd4c1aa830493fb) (w 0xe3418c82a293ff 0x1404c8a018716 0x28162e585e89407 0x5ec42f84f90bd1))))) (q (q (q (q (w 0x1b0632c86c0940f 0xe2a307c60f0c61 0x10ba504c3690796 0x129c4574a0b8d4a) (w 0x28360908218915f 0x5ea507c40f0609 0xeb2508c1cd038e 0x1a842174a13858e)) (q (w 0x269c11d8684942b 0x100427086ae942f 0x286615a83048d5f 0x10ca4dac5991369) (w 0x1e82459c5311166 0xaec1d44a1b86d2 0x1ffc15282f4943b 0x11d40d88146943f))) (q (q (w 0x1ffc1ac414788f6 0x741774a2185ee 0xa941774a2385ee 0x289e04c838c944b) (w 0x1f0621887c106f1 0x24524cdc99b03f9 0x2f41d449158476 0xdc40044a29857a)) (q (w 0x266c4ee81fa9457 0x28b62b2856b0bd2 0x111a517c3330a3d 0xa8a518c27d09d2) (w 0xa9c16d4a338636 0xa2c33286c485b7 0xa143c146c589de 0x1e0e3c787bf09d2)))) (q (q (q (w 0x11a2097c12f0415 0x143a195c32b064e 0x4cc10a4a358d92 0x15242a786de946f) (w 0x151440f85aa8dbf 0x28e621888610d46 0x16e251dc1e908ed 0x104a51ec59f07a6)) (q (w 0x1b92209c4170602 0x28fe21884178d4e 0x18d23eac3d50fa9 0x15fc1c646358786) (w 0xee41ae88209483 0x290e02c80089043 0x211a522c4f30bcd 0x1b7440c85ab0dee))) (q (q (w 0x16944aa48478f7e 0xdf640c837c92ab 0xb32523c3c50b55 0xf44004a49807e) (w 0x292e30f81f29003 0xe6a42ac2ab10a9 0x1bba526c4310f62 0x17fc2dc4a4f8552)) (q (w 0x294e05c83aa94a3 0x295620382471471 0x16ac52bc4170869 0x1c2a52dc35114b3) (w 0xe3252ec707092e 0x1b6642081e30db2 0x16aa09fc13f0425 0x153c4304a5f882e)))))) (q (q (q (q (q (w 0x1a843df896d048e 0x52a530c4010862 0x11ce02481b108e6 0x298e251834d14b1) (w 0xeb2528c57b14a1 0x26e2532c0b9104a 0xd4429849b98bf2 0x29a6262892294cf)) (q (w 0xb32535c2ab0ddd 0x2540044a6d866a 0x29c6056899094df 0x29ce38084910e11) (w 0x26a253ac35d1499 0x9c4ad4a2d945a 0x9c13981f892b7 0x21842a78a4c94ef))) (q (q (w 0x181c330828a90c3 0x19863c885da8517 0x7fc3c8c8c10235 0x29ee3df887694f3) (w 0x22c60ed868f1161 0x1dea53ec58d03f9 0x16742db490d921a 0x167425985b694ff)) (q (w 0x2a0e51d84749503 0x16da542c43d08b5 0x10f430e4a87897e 0x189a30ec4df095a) (w 0xda41d64627836a 0x2a2e0a288f69513 0x14fa543c5fd150d 0x1140a54a8d867e)))) (q (q (q (w 0x2a460908212951f 0x2a4e2ce84ad0b6d 0x2a1a29ac53504ed 0x1e8e2be84f30f46) (w 0xe1a4dbc43b136d 0xf3c2dd4a9586d2 0xf3c4874a97898a 0x2a66460895a921f)) (q (w 0x39a54dc27f1015 0x239410940d381a6 0x239605e8a8881cf 0x2a761e0827f06fd) (w 0x2a7e21d84830891 0x1b6a527c41f149d 0x941c54aa18d2a 0x2a962bf8aa3870e))) (q (q (w 0x7e40fe81df11a5 0x2aa640281ee954f 0x2b4555c4211499 0x2abe15b8474955b) (w 0x2762558c10d03f1 0x24c0f74ab38b46 0x225e2c58896956b 0xeb255bc34f10a5)) (q (w 0x1b742d64ab98b46 0x2af60c981189577 0x34234ec2930d39 0x168c3e84abf80c6) (w 0x2b06149838c8fa3 0x1a62512ca231449 0x16f435b42098412 0x2b1630f86b69587))))) (q (q (q (q (w 0x2b1e1d583350759 0x2b262cf83cb0755 0xeb4565c3350851 0xe32567c3ab159b) (w 0xe2a568c38b0632 0x16040fe49e993d2 0x167425985b495a7 0xe9c02383aa95ab)) (q (w 0x2b6616183a895af 0x167c1b483cb15ad 0xcc41b7830495b7 0xbdc3ff83ad0752) (w 0xf4022859f079e 0x2b7e02283ac95bb 0x5ba570c3db0fd5 0x17840fe4ae380ae))) (q (q (w 0x2b964a083890aee 0xa3a560c5891581 0x73c571428f8b0a 0x2ba625485b095cf) (w 0x2912575c2bf05e9 0x15bc56b4a458b06 0x74c0f74aed8aca 0x2bc60e7854295df)) (q (w 0x2bce04f82930711 0x2540ef8371010d 0x127c2d84af58166 0x13cc5024af78446) (w 0x2bde2ca8af6940b 0x16c256cc0b715b1 0xdb45604af98772 0x2bf621e845e95f7)))) (q (q (q (w 0xbda49ec5831279 0x15bc2f342f780c6 0x16141898317070e 0x2c0602f82f095ff) (w 0x2c0e2d182bb08f9 0x16ea582c36f15ad 0xdc43e84b078976 0x51c56e847a9613)) (q (w 0x2b7625c82bb0b3e 0xbba375c0630dd5 0xad41a984c10526 0x16419882f09617) (w 0xe9a586c0b70752 0xc0c1f18b0f859a 0x5b2588cad1082a 0xf5c5794b13827a))) (q (q (w 0x27c1e687f695e7 0x2a561498a948fef 0x1162543c57d150d 0x15842b9845f157a) (w 0x2bee04b8afa957b 0x16e258ac5a70439 0x276a58bc57f07b2 0x19e24edc44707e6)) (q (w 0x17f42db4b1983ce 0x4ec10c4b1b8af6 0x27c2c681fe963b 0x7401280d0963f) (w 0xf401f8a649643 0xc042144b238b4e 0x2c9e2d08844964b 0x273a450c5a71141))))))) (q (q (q (q (q (q (w 0x16845344b29813e 0xfcc2f74b2b87b6 0x76c2c581fe965b 0x43404a81fe965f) (w 0x1bac0684b318b16 0x6460c881188dd7 0x82a597c10d165d 0xb1c5154b338f2e)) (q (w 0x28ae2d183a90756 0x7ea59ac1ad0a3d 0x1f5a59bc10d03ba 0x7140b747d78386) (w 0x169410a4b39826e 0xf6c2bd85ba9677 0xe141524b3d8b3a 0x21ec43b4385804a))) (q (q (w 0x55416e487b8806 0x278a0aac9650556 0x9c08c49e38b46 0x11b40d18130967f) (w 0x10f43794b4188d2 0x1a1620086849687 0x2661b680990c29 0x185624884a30ec9)) (q (w 0xe3254ac5891529 0x15a42ad83d9012e 0x2d1e12285d8968b 0x2d0a5a4c34f0869) (w 0x6142ed4b438962 0x1e3c401824503da 0x82c01c839c9697 0x1b9c36d86590bda)))) (q (q (q (w 0xc9c1594b4d815e 0x21561dd8854969f 0x28da345c35d0d15 0xaac2364b5184c2) (w 0x2d56270844896a7 0x261a5abc3d91281 0x286a050c58d0142 0x268436e49878792)) (q (w 0x2d661eb87a09437 0x23125adc57703fd 0xf245604b5d8226 0x10f44ec4b5f86d2) (w 0x2d86082816a93b3 0xa825b1c5811479 0x1b745234b658636 0x291e13f849d142e))) (q (q (w 0x286e2708a1b0b59 0x2cda4b3c36d12cd 0xb2a5b3c58b0496 0x16ba5b4c477066e) (w 0x16c25b5c5f7077a 0x78410a4b6d8442 0x2dc62d085ba96df 0xd225b9c23b1039)) (q (w 0x158c340434987fe 0x2cc58443ff8ac2 0x150c19985209613 0x9c1504b758a7a) (w 0x2de61e887d096ef 0xe125bdc26d0425 0x15fc50443858632 0x2b261b48ac89413))))) (q (q (q (q (w 0x2bea54ac3c91529 0x16343fb4afb87ae 0x2c261e88b088fef 0x27924b1c48512c5) (w 0x167454149e5890a 0x2be62c98af89507 0x2bfa487c59d121d 0x160c5024aff862a)) (q (w 0x2df62c0899a940b 0x1e8a472c5a711c9 0x12dc59c47a38bfa 0x2cf625c8b3c9673) (w 0x2cda585c3c91615 0x103433d4b378b16 0x273624289cc8cf7 0x1e0a501c58d1405))) (q (q (w 0x169c53247838812 0x1a2e1db868a94cb 0x2202435c00310d5 0x156c4d448818b2a) (w 0x20862c988209353 0x2402516c55b1459 0x161c4d649018b26 0x29de0128a76935b)) (q (w 0x281a5a6c59b1699 0x122445e4a078b0e 0x29562fb8a54917b 0x2cca531c3c714c5) (w 0xf145234b338b36 0x109c181842a878b 0x11e42b3847c884f 0x11e60ef8b308857)))) (q (q (q (w 0x280a23ec48913e9 0x16c43549f586da 0x24061dc890090d7 0x298a204c40913d5) (w 0x17dc51c49eb8bf6 0xbd40128a1e9407 0x124c24f875a9473 0x23ee03d88fa948f)) (q (w 0x23f42d389950759 0x2cc608289d094c7 0x2dfe21d80fb0899 0x29ca5c0c5170609) (w 0x2c641bd4a739276 0x1e401a864e9633 0x7c40f6819f0456 0x187c437820b02ae))) (q (q (w 0x16640e986590c6e 0x5fc0f6419f8252 0x18dc30f819f02ae 0x55a0cfc12903a6) (w 0x12240d081a50c1e 0x8ae23e81290b32 0x5401a80790c21 0x1a540f8844d0416)) (q (w 0x18cc31888030f16 0x3ec2cc843b03a6 0x7c2307c1290912 0x74c30f819f001a) (w 0x170c1b08558833f 0x149c27886110512 0x244400882d7061e 0x67c35b844d0892)))))) (q (q (q (q (q (w 0x183c0ad81570062 0x18fc30586650d86 0x4a4244846d1366 0x74c115843b0b32) (w 0x1562115c47d01f6 0x15621b3c5c706ce 0x197c2e282891346 0x182e187867d0c72)) (q (w 0x1564303835f133d 0x8ac30585c706ce 0xb5c18785270302 0x67c35b844d0892) (w 0xc40ab847d1366 0x4a4244846d02b6 0x7c20c0c43b0b32 0x21a41bb40ff81fe))) (q (q (w 0xd741db827f033f 0xb5e2d085b68457 0xde41b3c80503e9 0x179c2f483f30476) (w 0x15662668b1a8a4f 0x19cc48f81550899 0x221c34186891046 0x55621d83b706ba)) (q (w 0x2c7a303c31b073d 0x15a42b589411532 0x182e1ec809f0b72 0x183e34a85ed1665) (w 0x116c318c31916ed 0x193e27987a308b2 0x113232fc4cd05ad 0x229234ac1f1158a)))) (q (q (q (w 0xa8a361c5510aae 0x2b443d1c02708aa 0x27c2c68941100b 0x229602b800890d3) (w 0x10ec488c2ab08d1 0x25ee4bd8770933f 0x26ce27c8257073d 0x5b2017c02f0261)) (q (w 0x2bb254cc0570272 0x24065841113f6 0x7f44cd8095013e 0xe7c2f4857107ca) (w 0x21621f2c2530b0e 0x1cfc495834f134e 0xa9c15e898d0786 0x1d8c5b183a90eea))) (q (q (w 0x21a4071874c90b3 0x15c41c8ae30e7e 0x10843b1811b0012 0x38c00d86fa81c7) (w 0x38e3978759015a 0xbc425a83170a05 0x27343b582bb05ea 0x258a37dc76309be)) (q (w 0x1f9c3b582a70246 0xd1427589fd05e2 0x10dc4d083f5067e 0x26e42fb82410ee2) (w 0xa1437d83e50eee 0x269c41186a71256 0x1b7436d86e50f1e 0xf0c201822315ee))))) (q (q (q (q (w 0x2e424f874d0e5e 0x9c068870f1292 0x3d400d810b0222 0x1d8c5b1877503f2) (w 0x624131827687cb 0x46c0ba81770df7 0x203a4dccb2300ae 0x156c1d683ab066a)) (q (w 0x77c57a837103fa 0x20c406889b90012 0x1c3a1f2c1f907ca 0x18c2d5880f893e) (w 0xf14351873f103e 0x1dfc2fb84070862 0x1dd44b987770e9a 0x7f456985870b1a))) (q (q (w 0x1bea4dcc7590842 0x15c08d86fb82ea 0x77c0ed81dd0012 0x26e60fc87631372) (w 0x38c3b885fb14b5 0x20c13b848104b2 0xef437d811b0fae 0x2584022877512e6)) (q (w 0x76c0ee80bf0b72 0x7e42b585630aee 0x3441f287590842 0x1bee2038a7481c7) (w 0x1ddc3a6877f0bee 0x161c2c6877512e6 0x27ee3ac81fd15a6 0x28c4fd81df01c5)))) (q (q (q (w 0xf943ac842101a2 0x38c00c89b881c7 0x105c21b40e387ca 0x5ea4dcc5ab07cb) (w 0x9dc08983151296 0x172450881fb0822 0x24f42798a050ae2 0x252e12985870fba)) (q (w 0x106421088590eb1 0x24ac3e980c10196 0x27c3f180091296 0x17cc04480950136) (w 0x94c0f285fb0ee2 0x1d323e9c5f70eee 0x1d6416c83cd1256 0x10bc0258421054e))) (q (q (w 0x42c33a86a70012 0x88c224870f0d6a 0x10ec06780c50366 0x38c3108277139a) (w 0x281c50884df0ec6 0x77c0ee85e9127a 0x7f407a872f0ae2 0x17cc3e981f9139e)) (q (w 0x161c16885fb0ee2 0xd3c2fb877704a6 0xf1c57184b70ed6 0x4d43eb85fb0ee2) (w 0x240ee810502f6 0xe723e9c1df0216 0x111a42cc5970556 0x138e2a9827d09c6))))))))) (q (q (q (q (q (q (q (q (w 0x20f64c8883d15f1 0x27c2c68791163d 0x191c09b8b108f23 0x344137896102d2) (w 0x174001858d1546 0x7e412981db0ad6 0x15dc5ac809f0216 0xc7c036494b8142)) (q (w 0x1d8a4c8c3810052 0xb6433a86bf12ca 0x1d6439f876b0556 0x6c4269853f067e) (w 0x191c2408121026e 0x9e414f829b0a0e 0x5a40b88991071e 0x1742c6826f04e6))) (q (q (w 0x42c0fc825304a2 0x2842bb8b59013e 0x2861ec83cd0766 0xa6e203834f1371) (w 0xe3a050c0a11295 0xa8c1c74507882a 0x252e4f587708d7f 0x1cfa4c8c4210eb1)) (q (w 0x1654397494b9296 0x1ce24a5c94b13f7 0x263e4c7875d093a 0x264452dc4071405) (w 0x4d43234b118476 0x2402b826f02d2 0x28423c810d1637 0x7fc0ef8b1a9667)))) (q (q (q (w 0x1ddc11d8a5a9637 0x12043ba899104a6 0xecc004813515c6 0x1f5c32383d9079a) (w 0x1afa52dc24b0142 0x26406f830107ce 0x27c2c68a5b06da 0x31412583d70142)) (q (w 0xa8c28340999666 0x164c2ca87228a0f 0x1c8e57180088d7f 0x27c2c681fd03be) (w 0x4d40044a5b8386 0x163404f81fd03be 0x297e52f84309667 0xbf422682830c25))) (q (q (w 0x154c1b1836509c6 0xd34015839b149e 0x1cec3958755015a 0x297c3b680090ebe) (w 0x1a7c2f686a10f16 0x1d52271c3b30862 0x1afe35f872b0b36 0x293e35f899109c5)) (q (w 0xa8c18d85ef0c09 0x120452783f3071e 0x2841ba8b3314b6 0x2ac41ec83cd07ae) (w 0x77c2bb85711386 0x7e407a858d03fa 0x5ec2f9809f0132 0x7e408281fd03ba))))) (q (q (q (q (w 0x18162c6809f0132 0x1fc44a584070ee5 0x264424084e307e6 0xdd40bd862114b6) (w 0x15c455883d70142 0x3d40fe81dd03be 0x270c35f81f9020a 0xf642c6809f0132)) (q (w 0x1dca271c605079a 0x1dce4a5876d0bf2 0x1fc44a5c40d141d 0x11fc00482c50ee6) (w 0x33c4c8816f09a6 0x18840e18277036a 0x2ac41ec83cd07ae 0x15d42b8856b1386))) (q (q (w 0x27c2c681fd03be 0x28430284e302f6 0x4142c681fd03ba 0xb1604f809903f2) (w 0x10d41a784070e79 0x297c2d586e50d4e 0x4d457184810eea 0x17cc30089910012)) (q (w 0x77c1eb83b30142 0xf341ec89c30d7e 0x73c0fe81dd02f6 0x27c0fc8105058a) (w 0x141a271c0990b1a 0x12c16482ff0606 0x1f4c39f42c98012 0xe62283c99114be)))) (q (q (q (w 0x2b4155842f0f62 0x1cac3aa8767069e 0x1fc41f985070e76 0x2ce44c884810592) (w 0x31406781b302de 0x5ec27182770c42 0x41435f82c5039e 0x15c42bb81df03ba)) (q (w 0x2ac40fe89c303f2 0x27c2c683750132 0xf341eb83b30142 0x4d40b4409987b2) (w 0xb260628212858b 0x21a2271c2610266 0x5a458b87bb0ad2 0x141e137827302de))) (q (q (w 0x1e2c22584e10f6d 0x38c2f984330d42 0x1db43b383510876 0x20e424084bd0842) (w 0x2dc02280830eaa 0x18c57080d10ebe 0xa8c13c800907e6 0x3d4568838d0f4e)) (q (w 0x7e42b5857703be 0x27c2c68ab103fa 0x59c28387748897 0x28404c844b02c6) (w 0x181605087228a0f 0x5bc302806313e9 0x181604c826f021a 0x194418182cf1441)))))) (q (q (q (q (q (w 0x2cc0d8813713d2 0x240bd836d13ea 0x34413980450ca3 0x141c137860502c2) (w 0x94404f858d021a 0x264225824b04a6 0xb140bd45078142 0x77c00480570fae)) (q (w 0x944125850703fe 0x28404f858d0896 0x2c6c0fc42c58132 0x112e050809f0b1a) (w 0x94c12582730ca1 0x41408680a10b1a 0x344022816302be 0x26404f844b02c2))) (q (q (w 0x2a9c4a480be82bf 0x344022815f03fa 0x26404f858d02c2 0x26844ab415f8896) (w 0x141e3a9835109c2 0xef4328c42114bd 0x16a435f85070e47 0x1afc39187568a0f)) (q (w 0x1c8c3a7472b8b52 0x6dc284872b0a0e 0x120407185f304da 0x3d43eb817b0106) (w 0x1e9c1f981dd020a 0x2b4408682a31072 0x2dc35f804102be 0xe34004805701a2)))) (q (q (q (w 0x7f40ef80990aee 0x27c4e1844b0142 0x20e16285a90b1a 0x120452f83bd0eb1) (w 0x26442f9827515c6 0x2dc35f80830bd2 0x15c41c80d10a06 0x1e9c00482a307e6)) (q (w 0x15dc0ef8ad1071a 0x16340fe89c30ae2 0x16a404c80a1013e 0x112c082810d058a) (w 0x14240db408382be 0x1d5c2fd817b0a0e 0x1942071c74f0ea6 0x38c1de85a90d7e))) (q (q (w 0xef449740e392f6 0x141c20387568a0f 0xfcc3d3835b1322 0x16a435f897b01c6) (w 0x101c1e38a028ca3 0x1dda391c7570e66 0x1c8c283872b8bee 0x20e4434835b1322)) (q (w 0x2dc02086bf0ca2 0x41407a85a9016a 0x94c137824b0476 0x994240810d058a) (w 0x18140b380d10146 0x27c225815f0106 0x1d407146518132 0x2c44f488390606))))) (q (q (q (q (w 0xfcc1b689f50166 0x99432888ff0012 0x1814240816701a2 0x20c129824b04de) (w 0x3d4086810502be 0x28404c82c50896 0x1ce2041c09f0b1a 0x14ba04cc351069e)) (q (w 0x1a6a050c19d0346 0x1b442d740e38f16 0x11402483a882bf 0xec01f83a8833b) (w 0x112e33682b2858b 0xe3a297c4a30b65 0x10c2302c55f0ae6 0x2dc2184c4350612))) (q (q (w 0xf8c2144651898e 0x1c8e25789d88da3 0x1d92399c4d116e1 0x133425d84d1127e) (w 0x1d4e23182188e77 0x10f409d84b108ed 0x1d3c07d87048ebf 0x134403181708ecf)) (q (w 0x1dce1a7873c8edb 0x40e08186110c55 0x4c2315c2d70e5d 0x2a6a098c63d0c5e) (w 0x16743b547b18876 0x21a619388568fa7 0x24be1a082a905b1 0xeaa49fc22515d1)))) (q (q (q (w 0x255e1b885a70176 0x1042303c3190c0d 0x27662f4839f0b92 0x2db24fac0fb03e1) (w 0x6c0b54a4f8b2a 0xefc1cb4a5b82de 0x20b62b8882c9537 0x11da574c5910ed5)) (q (w 0x2c6e2ba856b097a 0x1ed2599c89b0855 0x2db605b819d058a 0x15dc2b480b9042d) (w 0x228605c88a096ef 0x7b40f780130205 0x15440f7871c8207 0xb1c23d4b838bb2))) (q (q (w 0x19f25c2c5a3027a 0x236a5c3c41f0836 0x1e3c401840b0126 0x257604d895c91b7) (w 0x215a5c4c19700d9 0x169458e427b84f6 0x2e2e1eb8388963b 0x8e25c6c295013a)) (q (w 0x19225c7c56d0aea 0x1b9c36e861f0f7e 0x2e462d2875e8c93 0x116a5c9c03f0595) (w 0x198c1594b958962 0x16f437342b38cfa 0x8622decaf70446 0x4a443746638172))))))) (q (q (q (q (q (q (w 0x2e662b083b0972f 0x2a5a5cdc3511371 0x2c3a54bc59f0afa 0x2c3e2cf8adb06d2) (w 0x5725cec4e70fcd 0x85a5cfc2230252 0x1122547c215151e 0x1540ac4ac39586)) (q (w 0x112e309844a82b3 0x2e8622d8b3f08b1 0x3425d1c0a70735 0x1e425d2c0b3012e) (w 0x24dc1c7479183b6 0x2e9e0ed8214926f 0x60e0c181870891 0x24325d4c5630429))) (q (q (w 0x2e4109490d8556 0x156c2b581fa9757 0x52402488e4975b 0x12456f41498296) (w 0x17b4411890c95bf 0x2ebe02482cc921b 0x5225d8c50d0fcd 0x1ae437041498796)) (q (w 0x22e416c4bb390e6 0x1a1c4434bb5888e 0x24825dbc5d50d0f 0x3ec0f64bb984f2) (w 0x10ec07d8b549777 0x2ef6011811896ab 0x2efe31e81270c19 0xf7e2e183df0ba9)))) (q (q (q (w 0x2d4a5e0c01d0711 0x2bc3064b538242 0x2f1604e80d09787 0x1ef25e3c3d1157d) (w 0x15dc1d847bd84fe 0x8b611683e09793 0x1b844b1832d0a1d 0x1b2c27889cd02a6)) (q (w 0xe5a0a9c1a10d8e 0x170c0af41a1969e 0xf861dc859307f6 0x7662a8822d03b1) (w 0x1cba116c03902b5 0x4943f343fb939e 0x100c1bc44f1855e 0xd7457c86dd0f7e))) (q (q (w 0x32417846c78772 0xd3c4e7873f0196 0xcfc39789cf070a 0x1ddc12989ad085e) (w 0x2f360a2847a9797 0x24f25e7c8f9042d 0x226408987710d26 0x2f2c39782530b0e)) (q (w 0xe5c153871d0eee 0x1efc05185ed0d42 0x17cc2fb85fb0d06 0x100c41083791202) (w 0xd742c986c70446 0x344ef46938772 0x1b1e28a847e801b 0x3c20bfc17f02ad))))) (q (q (q (q (w 0x26ac37081a5034e 0x18f417d80d90896 0xc3c2ed40f18c1a 0x112c287847c834b) (w 0x3820d3c6130d96 0x102c1ae83e10b86 0xbee169842e81c3 0xee457c8a7b0db9)) (q (w 0x10ba1f0c22506ba 0x1c72225c28b060e 0xbec1cb447d8fe2 0xddc2c986db0bda) (w 0x1a9c1ae86dd0f7e 0xee42018af90dca 0xe5c00a80370896 0x1efc2f686a706ee))) (q (q (w 0x1b7436d86e500f2 0xd742c98af9107a 0x100c1f086930772 0x1ddc1fd871c85f7) (w 0x1b94353863487f7 0x112e1dc85930b56 0x88c22585f707f5 0xf84349808905f6)) (q (w 0x19c0c180e885f7 0x36436985c701e2 0x2d3c17e843b03b2 0x1844411842f064e) (w 0x19e01b86130cda 0x184c3368b4f085d 0x221c1bb8287006e 0x17b41cb84030f7e)))) (q (q (q (w 0x1e436e86e50d4e 0xf8457c86db0d26 0x164c1ae83b905f6 0x191c0fc40e9907a) (w 0x16f40cd80f50e3a 0x1df40a98129034e 0x18a4044806701d2 0x208c3c586e70c4a)) (q (w 0xa1444386e50d4e 0x100c1bb82870c26 0xdc17d86dd0f7e 0x2be436d85ed072e) (w 0x1e41ae85930772 0x19e1f08693107a 0x19e03385fb0895 0x10b414380e110d1))) (q (q (w 0x10042fb878306ee 0x1a9c1cb803700ce 0x1b9403c87bf0bda 0x2be441e86dd0db6) (w 0xbec1dc835d0b26 0xfea01bc3e10d26 0x88c1f086930112 0x17dc2254037806e)) (q (w 0x8b201bc03700cf 0xc6055839d0062 0x8623080210321 0x7d201bc421006d) (w 0x11ba070c0f70486 0x15b422c40e98252 0x10f4255845881e3 0xde0a8803682a7)))))) (q (q (q (q (q (w 0x25744608835179d 0x60e0ed858b0b4a 0x14b428881bd0a61 0x268448485da8323) (w 0x7663068b86834f 0xbba116c25303f1 0x1e3c0d34285897a 0x17d427085ab0dba)) (q (w 0xbee02b814e834f 0xe421f0c3931321 0x275a237c6e70cb2 0x1122288c5f31736) (w 0xd45a045bd8876 0x184e2a881ec8b8f 0x1762336c4b115f9 0x138422746138c26))) (q (q (w 0x162c086866c889f 0x1b8605a87f88d27 0x1e0e0e281cb02f5 0x1fe62c5810d1131) (w 0x297a410cb430ed5 0x133c1ac483d8b26 0x2c72434c2f505e2 0x27c4499490983c6)) (q (w 0x94c0e7893384ee 0x17ec3bb87711662 0x215a4efc5f30bee 0x36406a80910696) (w 0x2404217807300de 0x96420180f301de 0x1a7c12981cf04ee 0x17b43bb87710c52)))) (q (q (q (w 0x17cc2fb85fb0d32 0xee42c989310f02 0x1be01b870f07c2 0x1c3c39789df0895) (w 0x1bc056871d006e 0x2782037c71d07c2 0x5c417984f309ee 0x1cfc03184cf0a86)) (q (w 0x73c153833f069e 0x1a843b88397085e 0x1a0c3df85fb0bda 0x100c43b851110f6) (w 0xee42c9835d06ea 0xdc38780670eee 0x2c7201bc06f07c2 0x2424004406783b6))) (q (q (w 0x2c742ba86f280df 0x22048c4bd00e7 0x94c49440d580f6 0x1e0c0b740d98b0e) (w 0x13243eb817085e7 0x5a2225c10d16ce 0x1f5c09ac13500ae 0x5bc261811e89ef)) (q (w 0xa0413d451182d2 0xa0602e800884f7 0xab41ce802d05b9 0x1b9433a86db0bda) (w 0x4f4258816c805b 0x2d0c485875e873b 0x78417946998b4a 0x4ec0488b1d05ce))))) (q (q (q (q (w 0x12dc03942f3899e 0x13cc2c180f080e7 0x10d2078ca450986 0x18bc33e475f867e) (w 0x24c61a985209253 0x277e25d8b6908f5 0x242a4f0c90b08ed 0x2c6c1098a5f836a)) (q (w 0x24609d8091163a 0x1dd253dcb510c8d 0x23e451b4af9806e 0x76c56988c10c8e) (w 0x29ea51bc5810b42 0x19740044a7b83b6 0x28dc03d80b514f6 0x260257ecaf90b42))) (q (q (w 0x2bf453d8bcf020a 0x26060ed8af90b42 0xbcc53dcb9302dd 0x242c19b817b0396) (w 0x118c37985bb036a 0x7842ba82130976 0x222a179c5a10432 0x11b421cc54d0872)) (q (w 0x26064c0871c9117 0x231257ec4bb14fd 0x145423b4b1b8212 0x2b421087809683) (w 0x133c0e28170969f 0x2da628b853e96a3 0x2f2e27984c308b5 0x2cdc4a188c502f5)))) (q (q (q (w 0x5b40b881a910be 0x1a1e34385d8918b 0x1cba456c8ad11d1 0x22940b84b379302) (w 0x3c16e873b17a3 0x5ec080818b0016 0x1f9c17e819b0c5a 0x138427584e9089a)) (q (w 0x99c2a685c30b8a 0x8ec0ee81df0d0e 0x5441c981f903fe 0x1a2448f8af90b02) (w 0x19bc497835d110e 0x62e13f8401142e 0x99e266878317a1 0x1d9402b84bb1625))) (q (q (w 0x1b4c21d82670012 0x8ec0fd81d103ba 0x1a0c2c0868711d2 0x99e44388190dee) (w 0x404007834f0455 0x113417e84eb0c5a 0x15342e184471462 0x62c04a809b04ce)) (q (w 0x1a2448f8af902a2 0x19bc497835d110e 0x3e13f8401142e 0x1dc426686030b6d) (w 0x1e14226843b0fa6 0x1a2448f800f01ea 0xd7413f8401110e 0x166c39f8af90b02)))))))) (q (q (q (q (q (q (q (w 0x174452400f966e 0x3e00787768203 0x14120c5c10d0ec5 0x65418d85b70c06) (w 0x7fc22f845b0ad6 0x131c2c08ab1128e 0xaac445422b821a 0x5b439381210b2e)) (q (w 0x1a0c02b8823073a 0x22404d88f30012 0x43423c840b0456 0xd7438f8725098e) (w 0x8ac3b142678b02 0xb765b2845a8457 0xe740b68b530ed5 0x10e439f800900ae))) (q (q (w 0x10041bc86831046 0x25404d8763098e 0x16041ae822b0112 0x2be400782670b36) (w 0x1ddc007818b1302 0x62e15282f8801f 0x6a451c8049029d 0x13443b6816d03fe)) (q (w 0x16742b583db00c6 0x62a115c58115c2 0x62e50f82ff065e 0x124133c27502dd) (w 0x42c50f818b059e 0x16742df85370456 0x2b8403183db0ace 0xe4c1ba800f09a2)))) (q (q (q (w 0x3e57c85811302 0x2eb21cec0cb14a1 0x8b6116839d04a6 0xaac22688b91169) (w 0x12ec47044398876 0xd3421c872709d7 0x160438f88930e52 0x202431144398ab2)) (q (w 0x166c55642038406 0x17fc06c83f30a6f 0x8b407a843906ba 0x10e64c08af9001e) (w 0x3c21c8253075d 0x1ec4275876a8873 0x13ae2c0873f06ba 0x1cfc1ae87b10fa5))) (q (q (w 0x3d421c808909d6 0x1d8c57c800f045a 0x10e608688c4845b 0x131c23c81018202) (w 0x8b60078af9045a 0x1b3c350833f0fb1 0x9e434487bf05f2 0x10ec201880b06f2)) (q (w 0x173c1ae876b116e 0x6e404481f70ec6 0x124023816f0dd6 0x42c50f818b059e) (w 0x10e42df822b01ea 0xf6c59e85650ad6 0x8b42688ae100c6 0x26041c98375001e))))) (q (q (q (q (w 0x3e1da8af90b02 0x62e1a684e11769 0x267c16c85090a75 0x17f42df41f78556) (w 0x1674583422b899a 0x116c0128b64845b 0x15ac0ff802588be 0xa943c344eb8ace)) (q (w 0x6b459a8a2f05fe 0x4f441482bf0856 0x4b423541ad80b6 0x13945ce412d8a1a) (w 0x3e007871c8a1b 0x5ba29dc81506ed 0x276c1bb462d8ff6 0x1b4e150885a8d0f))) (q (q (w 0x131c08684eb1111 0x16e40658a3689d7 0x17cc57c85810b42 0x14ea375c00f0e5e) (w 0x9fc21d81f709be 0x1a2433986831046 0x4020fbc35d110e 0x2c82080c4790986)) (q (w 0xf8c208473b92c2 0x2ac44a180248f0b 0x13ae2c084ea8f0f 0x1eea29dc27f0a75) (w 0x100c0fb47d987b6 0x7de3e9873f0ec6 0x13ac1da84cd1112 0x1dc23fdc3750fb2)))) (q (q (q (w 0x166c3fd87770bf2 0x2be4375800f0be6 0x13340fb85588ff7 0xdd43ec84eb076a) (w 0x24ac1ce820283ef 0x94c4d483b506ba 0x13ac375859b03ee 0x1fec1ba8af90fb2)) (q (w 0x13ac3b1800f0be6 0x2be42f983750fb2 0x2c62007c71d001e 0x216434586910f7e) (w 0x10ec13f83b706ba 0xdec0f3844c83ef 0x79e3df878b0cf2 0x118c19b878314f5))) (q (q (w 0x4ec58e807303c2 0xbe419782ce80e7 0x4ec179437b85ea 0xbcc2b18b1c85e7) (w 0xab6156885689d7 0x117a2acc13b13bd 0x1daa33cc55b0ace 0xe4c2cb84eb89d6)) (q (w 0x1bae33788b48d17 0x1e0e18d805d10b9 0x5b43fdc1a9029d 0x131c491480982e2) (w 0x13be4e984ee902b 0x1dea414c2410fcd 0x293242dc34d11d6 0xd741c980a31322)))))) (q (q (q (q (q (w 0x216c275485d8802 0x10042f9835d0726 0x13441ed82f689d7 0x10b4153833f0e7e) (w 0x1efc2f686a1072e 0x13ac04983790d06 0x2be42f9800f06ba 0x239c42e84210802)) (q (w 0x187217bcaf90be6 0x1cba275c52d04f2 0x17cc1f086fb015a 0xbde01b87b705ee) (w 0x9ae3eb826b16dd 0x4ec1358a5b1075 0x1dac25d872f0d16 0xbdc2c785970b36))) (q (q (w 0x10b2135c3b515f2 0xd542a141a18342 0x14b62d0855885ef 0x1c9a2acc0b10431) (w 0x16da30ec5970b36 0x18bc5c3468b8afa 0x1bee3ec873e8c5f 0x5ba42dc59d13bd)) (q (w 0xb9e09d86f305ce 0x215a42ec4c70b7d 0x342158c2b1055e 0x230c4d2488b809a) (w 0x22d62e787b69127 0x24ca104c2090f01 0x1c7a3c0c1cf09f2 0x1e2c34348b78fb2)))) (q (q (q (w 0x7dc34885c10f7e 0x9fc2cb835d10b2 0x170434341f78876 0x9fc3df878b03ce) (w 0xd1c31741e78876 0x1aec16c877b0b8e 0x9fc0f3866f0d22 0x5441ae843b03ee)) (q (w 0xaac2cb826b001e 0x18ac263876b0ec6 0x79e135857b15fa 0x10843df80991429) (w 0xb5c268840310ee 0xd740f388b70cbe 0x79e135800f0af6 0xaac1ae88a30f3d))) (q (q (w 0x2bf43b581e7001e 0x9ac37d857b04d6 0x606411818083cf 0xde20fbc8830735) (w 0x1b5216bc0fb100e 0x1ec22e0c39f09be 0xd3c4a845c781f6 0x1ab431b81808c57)) (q (w 0x10ec07d84490d6e 0xf6c39f418183a6 0x15444e462f94a2 0xa1c26f81808cbf) (w 0x10ec07d880b0a4e 0xf6c2df84c50ec6 0x1c3c39f872f1232 0x18bc2b285a10fa6))))) (q (q (q (q (w 0xa1e0f2857b06ba 0x24ac3b880551125 0x149e16884ad0966 0x21dc34486730cbd) (w 0x2a1c3b882ab06ba 0x149c3b585c70ec6 0x16dc143835d0e1e 0x149e0f380930af6)) (q (w 0xaac0e981290f39 0x1f4c387872f1232 0x24c14385270b42 0xa1e0f281e706ba) (w 0x23c2293c2530e39 0x1c7439f8a2d07b6 0xa1c0f385270c5e 0x80e13f82028b8f))) (q (q (w 0x7e456984530fbd 0x1c7410187630af6 0x149c2bd85b706ba 0x16de1d7871c8407) (w 0x1c5a101c5270406 0x1c5444886fd02aa 0x23c20aac2d1145a 0xfcc0aa871d0196)) (q (w 0x16742b2857b0bd6 0x171c1018527073a 0x5562ff828703ce 0x79e10a8621151d) (w 0x1a6a070c0e103a9 0x24420eac1f516e6 0x144c21542038b2e 0x12042bd88e0850f)))) (q (q (q (w 0xf6c380439d82aa 0x296c12a811e8857 0x964090827702d6 0x7de1ae820903ee) (w 0x12042df86fb0855 0x5543e984870912 0x193a104c39d0bfe 0x1ce439a85c78af6)) (q (w 0x159c247849507b6 0x18be24085ff0b7e 0xf6c24685c70e15 0x10ae240842b0e0e) (w 0x171c37d848d0ee1 0x18bc21583db0ec6 0x12041ba87d30b7e 0x17fc1ce856702aa))) (q (q (w 0x144c2a041558412 0xe760aa8af88413 0x1dd2215c2bf0011 0x954303415582aa) (w 0x116c0138b3f0542 0x160c27984ab08b2 0x28c1cd45c7887a 0x2540d680088c5f)) (q (w 0x193e30382a0835b 0xd3c217465f822e 0xc141a985428d0f 0x172450882910d23) (w 0x171c374471588b2 0x89438747178e02 0x1e7e4a98a5c8f3b 0x5bc03180c300e5))))))) (q (q (q (q (q (q (w 0x78459d47b18276 0x201e3eb816e8fbf 0x24f4502856d0e29 0x1d8a38ac4f30b06) (w 0x203e38a880b901e 0x1dc238bc4810e2e 0x1c5c441c70f094a 0x14f427987628e2f)) (q (w 0x25ac3878515093e 0x224612684811422 0x7da38bc7171106 0x2b4210822103a6) (w 0x1ec439f872f0e2a 0x7942c98393039e 0xe4c4c8887a83ef 0x7dc3b885fb06ba))) (q (q (w 0x238c0b741f78902 0x9343eb88939136 0xdd438b81f704aa 0xe743b581e50902) (w 0x226c0b541f782aa 0x2d9c0868b1b0fae 0x203c39f48a3887a 0x94c441880f8902)) (q (w 0x240a38bc76b0e2e 0x2b40bd890103ba 0x20bc59c84210806 0x1ec403185870e5e) (w 0xe4c0e7873f0e3a 0x1c744518988916f 0x5ba45bc481116e 0x1f5c44d871300c6)))) (q (q (q (w 0x22dc12a824d04a6 0xdd40fb87170ed6 0x7de0aa839d0902 0x116c22c82530cbd) (w 0x160c21e84f30b8e 0x1204539870b0e0e 0x43c32784588b8f 0x160c21e8bcb09e6)) (q (w 0xdd43b88481131a 0xc54199835688b3 0x13cc3ee85430a7a 0x116430a875b039e) (w 0x128c24e85c70902 0x11661ba82d10952 0x1504599832f14f5 0x226c0e7896b0a2a))) (q (q (w 0x19aa327c24d04aa 0x1dc232fc8f90162 0x11643b583930c9e 0x12a4251849d0b8e) (w 0x12041ba81f705a2 0x220a0fbc155073a 0x12943b244598c02 0x11641ce45c78e12)) (q (w 0x19b222cc1f702aa 0x29c2327c297021e 0x242336c3931322 0x16bc110872f1076) (w 0x193c43b87bf0dba 0x1cfc38e89890b06 0x18042f9859306ba 0x266c0d681fc8123))))) (q (q (q (q (w 0x201a0d6c98f0902 0x20bc0d681dd1136 0x161c451898f00c6 0x18040aa83750122) (w 0xe74240845903ee 0x9c412688928123 0x11643b5809104aa 0x2460fb839d0902)) (q (w 0x275a0d6c6a10859 0x5540fb80910946 0x1c1a048c5cf073a 0x7de380870b0e2a) (w 0x1f744ec83150a85 0x73c3b1858309e6 0x12040fb877106ea 0x122c24289d7006e))) (q (q (w 0x173c0aa80370926 0x6c429e41f78122 0x1a447a4271900e 0x18942f6877d01d6) (w 0x100c43b868d0d06 0x25ac0cd809306ba 0x1a604881f70476 0x18c4b587d704e1)) (q (w 0x1c4c37e87190e36 0x94c12685cf00d2 0x122c249848103ee 0x2440aa8037090a) (w 0x55401b848b13ae 0xda034c0910b9e 0x24403481550922 0x2464f0847a80d3)))) (q (q (q (w 0x23e2075c4c10e29 0x3ac39f41559662 0x122c3ad41f78ec6 0x14544b542718eba) (w 0x2814508439d8a7a 0x193e086878688b3 0x2bba143c2b7050d 0xa4443646fd8442)) (q (w 0x8261a982088523 0x5ea38ac5130609 0x16943a9471789f2 0x1d4e2898aae8e37) (w 0x16f20d4c1a90a79 0x6c40d445bd8912 0x2e840c7845a8353 0x160c2b28567127a))) (q (q (w 0x1d7625f85fd09e6 0x15b42e589ef02f5 0x1e1e2558a848ecb 0x2ec2417c59712e1) (w 0x1440ae486d8a16 0x5761908b8880a3 0x2282190c5a30e45 0x76c4ae4723879a)) (q (w 0xa1e25a82869127 0x2db2450c48916fd 0xf345d248a387a2 0x22e62d289ee916f) (w 0x267a3a9c4b50ea5 0x15fc30548c38b2e 0x23162498b9e8c17 0x24ba470c3cb161d)))))) (q (q (q (q (q (w 0x16645cb48e38776 0x23d62c98a9a91d7 0x2d52074c59901d1 0x166409649018906) (w 0x240e20586c2825b 0xb9a486c5971219 0x18043c042e7897a 0x193e2c5864e8f03)) (q (w 0x2eca283c5930a0d 0x12240c049118912 0x1ce25b80728303 0x230a491c59316d5) (w 0x87c47548c3890e 0x236e12388da91d7 0x16fa0d3c497034d 0x17a2497c4cb07b6))) (q (q (w 0x14c42b49338326 0xe7c2e5871680a7 0x168457047178bd6 0x1d8a42bc73f0e5e) (w 0x1a24a9c73f098a 0xe540744069876a 0x4a432986bb0416 0xe56360846c81d3)) (q (w 0x93e2c3824f1209 0x83609484950419 0x2b52360c0930e39 0x1ba4380495d8bfa) (w 0x1c1c242870892e3 0x124c3854709948e 0x1274383470b8916 0x1daa383c6e912e2)))) (q (q (q (w 0x260638789718926 0x15942e487530609 0x1e1c0c78ba08ea7 0x12143b5499f887a) (w 0x217c4be49d38ec6 0x121439b485f8b0e 0x12443ad497d893a 0x9c24bec97d0e6a)) (q (w 0x157c2f542719326 0x6d434c49938ada 0x276e03187388d33 0x1cde39c848b0e6d) (w 0x3ec401878b03a9 0x38e40180e283ab 0xe223cac5c90f29 0x5040bd49df8046))) (q (q (w 0x10f4257884c93c3 0x14b402386f293df 0x64c08f452d8976 0x2e5250ac16b14b6) (w 0x1e042a14a17887a 0x17fc57e4a2d839e 0x10f408788d0946f 0x1a6634c8b9091a3)) (q (w 0x28e611e82430c7d 0x20da467c4b9119d 0x166c057820b0072 0x2be14c83048073) (w 0xb8416f827d0559 0xb860238212855b 0x14be297834d14ad 0x22bc39c849b0e69))))) (q (q (q (q (w 0x22be1b28ba28e6b 0xc12484c0b11211 0x8ec36b4a478666 0x2676044899c94af) (w 0x29762c281d50dae 0x1ec2538c0890711 0x19aa3d8c4b7039e 0x23c3084a7b91f2)) (q (w 0x16745284a858116 0x2a1451c4a8787b2 0x2a6e2c18786950b 0x1dd2556c1d31775) (w 0x16742dc4aaf877a 0xecc2c285f3155e 0x25ac132813e95c3 0x17941378b68827f))) (q (q (w 0x13e447c4aef92d6 0x84a583c2770a86 0x37400380b10296 0x9a42e581e10472) (w 0x21ca2e5c1c71422 0x200c30480e90a52 0x4a40e9848f0c96 0x14a626f818081d3)) (q (w 0x192e2f987bb0e1d 0x8ec04785290f55 0x254c0748bbb13ea 0x16fc3d681d3043e) (w 0x294430e872f0fa6 0xecc2f985cf0fd2 0x192c57083bb0b0a 0x16f2074c3b3155e)))) (q (q (q (w 0x1cfa294c4df0f16 0x1c72074c3bb01d2 0x1bec2f985bf0c16 0x182c2df461d8be6) (w 0x3a430e8aae8c17 0x3fa074c3b30776 0x187615880ff811e 0x3ec48885251585)) (q (w 0x75c4e045258876 0xdac1c341d783ea 0x1dc2325c585081a 0x293a37dc7750bf6) (w 0x4a430747ab903e 0xe642338a4e9223 0x200c2f6860f0dba 0x10ba233c2210c8a))) (q (q (w 0x2a361f985e5151a 0x2292557c0631071 0x2a8c1c58511012e 0x172c206818c8a23) (w 0x267a0c6c585038e 0xab22e5c4f30956 0x10bc14182a907f2 0x1541a7862b05be)) (q (w 0x12043d542838942 0x145c546853d0d46 0x103420785e5060a 0xdb439d80088553) (w 0x4d4154838b0712 0x7bc0f6808901ea 0x74c11080ad08ce 0xe4c4c88585040a)))))))))) (q (q (q (q (w 0x15dc10a42a98476 0x5a4469838d0ad2 0x204c05880c30182 0x1cbc47c81330dc2) (w 0x161412a896b0552 0x12440fb40c3839e 0x11bc52742a9890a 0x133c39f42ad8442)) (q (w 0x73c19f834f160e 0x5cc51a846a86db 0x1c406b85530262 0x3bc41b839b0066) (w 0xd4c516403381e6 0x243439f8071899e 0xcc05182190242 0x1a7c31485ed1046))) (q (q (w 0xc941b6842f0d56 0x103c2b28571060a 0x17a40be83f3081a 0x1cbc3c088f9073e) (w 0x16143f68259055a 0x5441c989910a46 0x30e06180338552 0x2a3206bc0ad1221)) (q (w 0x3be206840f1702 0xe6c0f7835b1375 0x244c4dd40f38f2e 0x28c055813f01c2) (w 0x28440cd80ef01e6 0x161411d824d12d6 0x1a9c2f686e70c3e 0x1b6c06b872f0dca)))) (q (q (w 0x1c3c3ce89810b62 0xe4c4c8876b0186 0x28c50689e48157 0x14fc0fb891b0a12) (w 0x10bc19f834f0696 0x17a41f985650ae2 0x23e40be84f9073e 0x16140c6827704b2)) (q (w 0x3863b583931322 0x1a9c06b872f0156 0x1b6c37286291046 0x1e744c085b10dce) (w 0x17cc3b580c30e1e 0x30e1c9899101d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(6,89464347826474012186419205),(7,761165517469425716),(12,103366240837765),(16,604186074244249544311061151885),(18,604184865318429938479321612437),(22,7646760605861269428368573809065991),(23,10846928735012546469897),(24,465555461777269711263840507267469782843399),(25,2854839791214557743624301702854448346863165493),(26,108203214755541699262603271),(27,66527433515093),(28,6937351643846702643832744925609991),(40,732891938021731965830582026247),(41,222852783929084819268595425286),(51,1040432131384615062),(52,16979255381),(55,8523220013704421621892),(56,633901773564468325208057897129),(57,72846303991423745291264150),(62,12483518613),(65,14295670953),(72,74357793388417197140197542),(76,16107765841),(80,111225898279992691584786471),(85,2854839791214902613925506674019424835126091829),(87,1031444175731146949),(95,963869838073323654),(97,42041723996930152457583192278529925173),(105,1279107512498880532),(106,83023128215684),(107,1022569605757963434225043955753),(108,1153060607593193620),(112,267919560341581515734593243319322620308509907690913879),(113,1032474637598514405937420509204),(115,69520245214845237038596230),(116,1139527812370866263),(117,9445872508951535886524),(119,479160113052592857488183237601775078588504),(120,77380587593330983257538729),(127,11363649243757330972677),(128,1139543212245295273),(129,51177306227249357905139280328783970310),(150,108203030288100962167349295),(151,767558491468895913001336619015),(154,792729753027379335),(159,1139514621855711367),(163,609136625549358428175966994566),(164,75264118741675602070536359),(169,9003096605238333579460),(170,1139515721367593129),(172,130870057224840103577567268),(174,1941645),(175,2596457951153937301121339956363320),(185,216057927548972),(191,732891937579010106412285345828),(192,267426182051991750788048560132),(193,1040457420286369940),(197,2535581006341135292619928378064964),(200,61151911484967872861376903478199828521),(206,999917878961823879),(207,2109598406346506581414622848909320),(208,32156849892458289443451485349852484126042975961094),(210,114852675792873177366437948),(211,3671482606295977325805707260035160),(212,9445818463007429484711),(213,105015844151461),(214,15348267581761871609936),(234,69291202203611429338598358900841717780),(235,419241834482193342702911303181565975363590),(236,3505273228955045904388),(243,633899657538379061644565561512),(244,136904701436071),(251,9445872508948783595592),(252,103366241058964),(257,108202919607636519910301769),(260,77380144830941916221218992),(262,2089306092920198452038083394478102),(265,104465886920854),(269,1107989974220185750),(277,1139547611097399465),(278,1121530463137759401),(282,9076897086833086128283),(283,1121531563521933513),(288,1711438235534327867),(295,1139536062601142440),(307,1157552658925797512),(309,1157518019946799189),(312,1080990369707925609),(317,27203967239142594794635270),(320,92918531563654),(321,7140220299680004528209611198898194),(322,69823436013043914066395305),(323,1085494517682479270),(325,30225949719762040749342724),(327,9335025395928628043977),(328,76473561146694288360972489),(333,38690238458686994056413257),(344,31133160660864922755940356),(345,30830929165428868883472390),(354,999917878961578119),(356,119309763797158),(363,16783369646371238462501565343279161364),(365,99139259408901681300668424),(366,4949482416688578056022604863799428),(368,896320791733649543),(371,69823804988457783896965289),(377,75264635322567810335711382),(379,77380144848956864352297136),(381,8486322024707429556361),(382,224306412503116),(388,1585337443887546445),(392,13134550210374026240036),(400,1071983720276877513),(405,108203214755541699263078479),(420,12987084350772141006925),(435,12580949705037439074324),(445,574473699433001609407595872390),(446,15827720793143261036564),(450,125359158239381),(452,990910679573102740),(456,11437373172956122243125),(458,93998336375069806460190758),(460,12617996333166656798742),(462,633901773564598946642567602352),(463,1153060608667254972),(468,999917878962077846),(471,135802303979668),(482,3671433088694405910588113621262409),(495,14020102025498287923291),(496,778327),(498,1697927434437591120),(506,1585337443686219861),(509,81372182396980),(511,9039940542793661210792),(516,940937193274485733610467500109),(521,16913244372),(523,3088737),(526,1026932878649893029),(530,4501419935184466706452),(531,1827030),(533,1040442028197036164),(540,9335097462316812542088),(549,1031434827734524040),(551,107599010140684363212816420),(556,9445872508951535780017),(558,1062977070777794724),(561,1071984270166614182),(569,131404995559591),(572,125906229469331),(574,1153060609606778932),(625,119309293969577),(629,61149538698094953295404762269770973253),(631,33853944789819433645621292),(632,2089311044680134223620899460161575),(635,837765749301084295),(643,38690090808160015434268694),(646,37783101318059662709833774),(648,332155637570873928214311959322911483175078),(658,175605309736311882530603095202459935907878),(659,16980090932),(660,15385651967217080016932),(662,616563963369094323335022846103),(663,38690090848692412147638328),(666,9445818463557252530364),(667,4722780862419714064439),(669,2190757759251544686370865824809033),(684,1107986125593821331),(731,135802303709236),(734,13134568225872583925796),(735,140754200363224),(736,59155838735751448906773369988309229609),(739,8855473075661977755750),(741,626471413245770012427306827944),(758,3383639),(760,59489240650537402473281076778280206358),(770,1022438075987951764),(771,1153060606586691772),(772,3481897),(773,9445854480808057151656),(774,218254266122244),(775,1022566885453503851782761398294),(776,222652312633348),(777,7708078259142072883400009153159204),(778,1080990362527146057),(779,1032480683002335199981673553940),(780,765085634516693075998571724820),(781,2089320948503085798942478038278166),(782,419244991905788143251572035643745595965458),(783,3547445),(784,140750106255527),(785,6896653167013176940439740651028548),(786,3547421),(787,1108016912255041711),(788,3547423),(789,12101532535098123517993),(790,70126110063686956488917124),(791,103368729025237493704482898),(792,995412079304810661),(794,1585337445699534933),(795,3547433),(796,37480832969667857997201452),(797,216060075294796),(798,217707194990636),(799,222105241501740),(800,224854020571180),(801,33853944789827131569438764),(803,12685058222),(804,933434598162037657476048125972),(805,1139531116745236676),(807,70126147101307335890870441),(808,9187577552925013500073),(812,3547447),(813,3350841),(814,1121499673590669445),(815,127005875339411),(816,38690238400125904175628348),(817,1108003718115508390),(818,3318085),(821,1040435979809554582),(822,1540297598853357623),(824,106691540900119108827791401),(825,3481929),(826,3514697),(828,1112516666678870180),(829,77380587593325485431103688),(830,217709342736460),(831,309515538445300146137526083625),(832,69521204589670400959856808),(834,126035239624306298746077244),(835,1585318752055656521),(837,1153058410315186405),(839,1107986125795221654),(840,633898146602654639921045250224),(841,1040457421158785193),(842,2109620692288900960889202582781972),(843,3481959),(844,8855477612801408032937),(845,7221300422609028972431230869250068),(846,63142975006437219882966466386415558716),(851,3514721),(852,1040435979809603759),(855,1032479775865302696978427846724),(856,316950433158339364745715818537),(857,3121529),(860,2941225),(862,16712114228),(863,136353804632183),(864,12080291861),(865,316950432383517580598922600468),(866,277331515718200808123054522372),(867,74357830277398994273820838),(871,3481969),(872,14967087310),(873,41875631369449486008200261808541991044),(874,107598382910851808959569961),(875,1032473428561865710277509947433),(876,604180029024783605961424527494),(879,316950433453500798318284529724),(880,104465886945415),(884,1026930674324283433),(885,1030000268566479168381408321606),(886,38690238310050061189816370),(887,38689094611918592319995926),(888,8560329705973257527462),(889,8560329705973257527465),(893,16644964481),(894,11363739317949035880468),(899,1026930677478531177),(900,1035953269896061033),(901,1080956277666685031),(906,1085498917339742412),(907,77380587606848379209351342),(909,8781695141205171814550),(913,122060220833975),(917,16912490617),(921,9187577545777181286569),(922,1080989268317118505),(923,8855473093254163800136),(925,972895180478136453),(932,139104663568468),(937,76473819441644816452649161),(942,76473745681695617137934504),(943,1585381976390221912),(946,626473529050466816413817823404),(947,8412679160296561352741),(950,1121506819946389668),(953,138551887888465),(956,116561655308377),(957,12618036868861838114889),(958,12618036865563303231567),(959,117661972242521),(960,9335137999111975264425),(961,76171182140357686848725125),(962,122610379292876),(963,9003096605238333579428),(964,13490077833),(965,3416421),(966,3023205),(967,3416445),(968,8412674664949647474820),(969,316950433490412301963993219152),(970,633901773675297423283573186764),(971,12617996333166656643094),(972,31133234447846165530722324),(973,12147925126),(974,92367097372725),(975,1080989266169765993),(976,7969952822025367494789),(977,1049450876786745509),(978,108203214782563847118823494),(979,990910679573217461),(980,15643401971192929099812),(982,9445854496201420701768),(983,17249017980),(984,1085494518152093865),(985,38690238463156505400459300),(986,64987179143083960426365063),(987,17247993976),(988,36572293687334791633207316),(989,1153058408301666473),(990,107598235323379625314820132),(991,3416405),(992,38689094629933540920934420),(993,1855534729697886288),(994,73753182891143743537709225),(995,1544786355409322064),(996,11363739315200122454036),(997,316948316837138247342294188102),(998,74357498236005668642955430),(999,1932114615195107408),(1000,8523368657784919367830),(1001,16712130662),(1002,1153058409979486409),(1003,12483698857),(1004,140754200109225),(1005,16712130646),(1006,9445872508951536042172),(1007,1040435980078080166),(1008,1153060608666992819),(1009,9999908916),(1010,1080945831702069300),(1011,3320765255823988736044),(1012,1153058410180837559),(1013,9187586568370605596841),(1014,1153054008510218409),(1015,968384434159108228),(1016,1153060609606779061),(1017,3088693),(1018,38690090736080978637520916),(1019,120960709206197),(1020,1031427681043259561),(1021,1035927981732978822),(1022,140754200223957),(1023,8560262140434176327816),(1024,9076843046387410083975),(1025,3416373),(1026,4949484888639168088682494141178004),(1027,1044937379474096264),(1028,70126183859670450447646854),(1029,125355600846953),(1030,103367696007569365969592390),(1031,633901773564382738668699066440),(1032,100617327526020),(1034,1121531562515169449),(1035,38689020824941197970145300),(1036,3514709),(1037,1085495064887853192),(1038,1153060607593250925),(1039,3449209),(1040,1031433178601300070),(1041,3383655),(1042,116010759012502),(1043,1107986124788383795),(1044,7707632599820018287683906449031212),(1045,131407076188334),(1046,1153060608667254963),(1047,103366958029716727928602697),(1048,14429642884),(1049,968374537145335958),(1050,12282159236),(1051,12618117933655130685462),(1052,1085478022457639048),(1053,10134519862),(1054,38690090808160015769862231),(1055,117107988676740),(1056,14295408774),(1057,9002984003701568995476),(1058,136905708339413),(1059,844313797031088026777872433212),(1060,13422501973),(1061,3514711),(1062,8560320698775009566884),(1063,11363568181163262910484),(1064,3449161),(1065,316944085522964601047848878088),(1066,316944085928819996115983736840),(1067,1121530458975830070),(1068,103366958002694580072947734),(1069,616563963369094323334083297414),(1070,1153058409174204585),(1071,9445872497403442348204),(1072,2596457949944015240230941063872534),(1073,38690238463176298958815292),(1074,623994323909329235074650570885),(1075,11363464596172743024676),(1076,534852364178171346622323433608),(1077,8523422693281852891271),(1078,34156250045217882449068076),(1079,93696104730989123407880230),(1080,1121531562716496053),(1081,732891939054749636707565772838),(1082,100617327853740),(1083,1531272257522516021),(1084,107598124629397786098835497),(1085,4722789869618834587701),(1086,103366625961301253502320695),(1087,8855464076159572877366),(1088,38690090808141321588875284),(1089,131952670613609),(1090,1585337445162664024),(1091,102762421323925919114084425),(1092,1153058410315186357),(1093,118757323341833),(1094,7708157487304587147752997806112788),(1095,9445818464106941120593),(1096,633901773564576405000702337129),(1097,125906363785349),(1098,114852675792889671047553093),(1099,1031423831812767891),(1100,1098981675453816996),(1101,1040433780048076967),(1102,99136086568917154765545480),(1103,9003042535651304448173),(1104,13134545706772720951337),(1105,999917328266281095),(1107,2596457951153457568679633971986452),(1108,316950433379731836421955821588),(1109,7708157487304587219812791068827668),(1110,63145550654552837115972674720157630532),(1111,103367511432038939214929939),(1112,9076897063191639670932),(1113,316946806196426609614092107824),(1114,17249050744),(1115,118211795378312),(1116,8892375605650314944687),(1117,129661131472797063147208772),(1118,255046175978743031858834210824),(1119,117107988775046),(1120,1098977826827509908),(1121,13208364209366677250121),(1122,89464975227449398050234376),(1123,1785067471473744751977227037753366),(1124,1585389672971599960),(1125,9224227824150620070042),(1126,93696104703966975753502742),(1127,1121531562649362633),(1128,8560329707623531487365),(1129,108312969494662),(1130,4722929499899584774197),(1131,732891031327367257607480066056),(1132,14020102025497213894707),(1133,15385161086951250919477),(1134,75566940623001156706558099),(1135,7221300422609028972431230869209108),(1136,75264118773201901591314632),(1137,12101532534548770398276),(1138,7969961830873688367239),(1139,17249017968),(1140,114852675792889672457035868),(1141,11437445230550093045801),(1142,136904768676053),(1143,108203214782563847118676038),(1144,77380587629359780008001717),(1145,12544348968460132958228),(1146,103367622112502831381028934),(1147,1121523316177813670),(1148,12819292332),(1149,9076770979995400183955),(1150,972895730301067411),(1151,8117540287061850898564),(1152,107599010140683813456879657),(1153,38690238310050061458235412),(1154,9003038032051945513128),(1155,1107994922022486151),(1156,127005875314835),(1157,131957435981998),(1158,124825428261900238379884582),(1159,1121530463137751241),(1162,9445872513900344090685),(1163,1153058410315055156),(1164,100067638190121),(1166,114852675792889672457035836),(1167,3481957),(1168,972894630654935133),(1169,1693422187488927800),(1170,136904701681880),(1171,1153058409979633880),(1172,162184005533772),(1173,125357748035653),(1174,13909268418326325411862),(1175,140754200436937),(1176,8892407130296810021038),(1177,77380587633871624093409445),(1178,9076694401208206639236),(1179,59155595265130047685563758155202838564),(1180,100063678767145),(1181,1035937873579024425),(1182,9445872513900143747260),(1183,113643491687314119574593577),(1184,972894631594852533),(1185,124807187701924),(1186,99139185693987379016704008),(1187,124806717800596),(1188,118211795779765),(1189,139103053717710),(1190,8338896686503584120904),(1191,8892371100950437871782),(1192,99135754527527676485861417),(1193,136904834842696),(1194,1040432131183132807),(1195,999917878961954963),(1196,16106528809),(1197,1049447026616762533),(1198,9335174031760842088664),(1199,1040435979809628310),(1200,117659959222405),(1201,13208413748962578186278),(1202,13208332683068834390054),(1203,7969952817076222886035),(1204,1080980464439009321),(1205,16980091054),(1206,12544348968460132958261),(1207,73752444949314401467441285),(1208,126451958226985),(1209,16643973207),(1210,1080973869852729385),(1211,1135007169977704471),(1212,9261364533069014925476),(1213,138554572284025),(1214,1035953272043544681),(1215,125355601207437),(1216,126455112474729),(1217,1121500773102297238),(1218,1153058409375260853),(1219,968391031363379333),(1220,131956697145449),(1221,8855464076159304409142),(1222,125357748330601),(1223,1080989268317249641),(1224,1753183),(1225,1153060608063275196),(1226,7785350250756039655556),(1227,348491185633614272747359012979740235178194),(1228,15680218908594258329636),(1229,1098981675319574661),(1230,9003002017000364482581),(1232,1032480683002407281767987511332),(1233,3136320334185749331972),(1234,99136086640982995342229512),(1235,8458230324885248585012813404741700),(1236,77380587620358628872519861),(1237,31131979875570177766735876),(1238,77380587534779238151790760),(1239,224307956105297),(1240,9261373529272213880982),(1241,9445872508950931742893),(1242,108202698242201285109932073),(1243,107599010140684363347304516),(1244,38690090871215908111188048),(1246,14020102025497213894715),(1247,8523395679932775022793),(1248,25390246441303524251942918),(1249,1098981675453816980),(1250,9076798001594171465878),(1251,767558489734897463724165423142),(1252,13134568226422474448964),(1253,3088741),(1254,36573991003988746660413476),(1255,139100503318676),(1256,139100503318692),(1257,126459139006569),(1258,17249050736),(1259,17247993968),(1260,77380587606845629893542076),(1261,1080956828496298056),(1262,76473450488747290592059524),(1263,8117540287062857785477),(1264,1040433780786299047),(1265,1040449725718405270),(1267,968378385771700374),(1268,76171329628733088586154132),(1269,545000433681940553),(1270,14020102025497214148668),(1271,1040457422299799716),(1272,1153024870982221999),(1273,7969961829224622252167),(1274,93091014604860055328464916),(1275,1040453574143418569),(1276,42540427923887284501318277863484997820),(1277,12214804599),(1278,72846304000439192561197192),(1279,132505782591689),(1280,604183655912936430039030988932),(1281,37783396443449043888832572),(1282,9445872508951535780027),(1283,77380587633869974691815598),(1284,1121517267924459668),(1285,1909577925226332240),(1287,1139532216391082190),(1288,16174760113),(1289,74357461274957479163379847),(1290,71637415128336662732808358),(1291,9003074084491282948260),(1292,981902929958609095),(1293,21270183533376267413437155008255033380),(1294,8523395679932774949014),(1295,574473094970082794893887996036),(1296,72544109439018734414512264),(1297,8560262142083443769477),(1298,574473094970082798742581878982),(1299,73752444949314404689027219),(1300,8191327264457543311495),(1301,8523395679932774531204),(1303,131957436063918),(1304,107599010100150317097787465),(1305,1067478469435760772),(1306,1765472634030112814),(1307,1139547611298848937),(1308,222105442885678),(1309,75264709141079201391853767),(1310,140754200461527),(1311,1697927434571841624),(1312,9187451443338951557268),(1313,110510717608068),(1314,9445872513900143747292),(1315,131406270963916),(1316,1035941177416278153),(1317,15975150612950527803412),(1318,316948316837138247342294188054),(1319,13872496536165005320245),(1320,139104933036248),(1321,9076798002144061571255),(1322,4612231011163213332533),(1323,1032499118346361608775479500841),(1324,38690090871215908245405776),(1325,1044931881915957381),(1326,4650053865078659990233480782000789203051782185),(1327,131957435982015),(1328,4722929484506019307573),(1329,65289927250955013417255044),(1330,972895730301067430),(1331,13577380161132188991536),(1332,1121531562515169481),(1333,316943783365296677534153908246),(1334,1035950523265114246),(1335,99515802632324),(1336,990910679573102613),(1337,1035937876733272169),(1338,316948316837138247342294212630),(1339,141300466098309),(1340,73752887527039391577047172),(1341,127005875339414),(1342,959370086871089300),(1343,1153058410180968679),(1344,1153058410181042407),(1345,1121527164670107874),(1346,274748717414916102),(1347,139104932913365),(1348,9076770979996407218326),(1349,9187519006128649724039),(1350,58491224737865339676075820174453489752),(1351,74357424264358147099312296),(1352,104465886789671),(1353,1153058410180960485),(1354,1031445275377049801),(1355,136904567349449),(1356,1044935730206638215),(1357,9335137998565105508516),(1358,12544240884268099248148),(1359,13134590746619634556964),(1360,3088695),(1361,9003002018649834406021),(1362,9187469459386929922181),(1363,9002898420463094104198),(1364,12580949705037439189012),(1365,38689980073649079113629718),(1366,93091014622876103441031209),(1367,132504641413286),(1368,1031427680908943508),(1369,8781695141208057897161),(1370,11363577188362517651506),(1371,38689463564815014306545672),(1372,8523368657784919343254),(1373,15348267596607023546424),(1374,70126147096801536703266948),(1375,972888031773245588),(1376,8449581680390569533588),(1378,2924853),(1379,9076770979996205965462),(1380,1121518367436087446),(1381,14967062727),(1382,74357166136060049157144726),(1383,9076779987745552089238),(1384,9002984002601856114836),(1385,1121499673456427156),(1386,9445854496203099398360),(1387,9076798002144061571207),(1388,999917878962151559),(1389,1121518367436087431),(1390,75264155684704446714396840),(1391,9076770979996205637767),(1393,1044931881915957383),(1394,636377653753760089194366410900),(1395,1085495064887869575),(1396,15436030071),(1397,70126220906298579530875015),(1398,1130525566757953671),(1399,77380587593326584405811389),(1400,9445818463007429755049),(1401,1031445275242733749),(1402,118209647952019),(1403,13872496534515737878569),(1404,136346421878869),(1405,125908377215123),(1406,1153058410180960425),(1407,9445872495206566863053),(1408,7969930299079227113605),(1409,8781695141207319584934),(1410,9076798003793396162695),(1412,127008023060627),(1413,8892362086054467592393),(1414,65289927291497307614773383),(1416,7896057712604858875992),(1418,7932955736241568268438),(1419,140754200477909),(1422,1040432131183288470),(1423,117110136520868),(1424,118760477474949),(1425,972895729294057607),(1426,14966964429),(1427,136904768659639),(1428,139102516601013),(1429,136904567234743),(1430,9335178535360133562461),(1431,1031424932129874068),(1434,131957436039345),(1437,1040435979809603750),(1438,139104932913353),(1440,74357830281905344559308966),(1441,1040457421293019305),(1442,1121532111197077651),(1443,114852675792889671047356461),(1444,1585337443887546441),(1445,1032480683002335197782448947245),(1446,933433389199311043900706537479),(1447,12618104419557713813559),(1448,8892235963271715520648),(1451,1121513419298078901),(1452,959382182841196677),(1453,1098994319703179412),(1454,9335097462319832539309),(1455,1031442526463664276),(1456,8560104498502420471974),(1457,140754200223925),(1459,125906632220841),(1460,77380144848943670346776751),(1464,1121530463204868279),(1466,77380144848956866029813934),(1467,118211661512887),(1468,1040449725517078678),(1469,141299526451350),(1470,1121499673456427141),(1473,7708078274858219367491010839379988),(1474,8560329705974398263431),(1475,217709678354508),(1477,990909029500354708),(1478,120960574890117),(1479,1022421581635739802),(1480,1071983720276615337),(1481,963883583378350217),(1484,9076901588234025877654),(1485,38690090871220856718852184),(1488,604186074354943536044875022504),(1491,1107989974220185766),(1492,1108020211259728038),(1493,118210252169382),(1494,135802303979684),(1495,1035941177416278183),(1499,21270183535849124734682970873263702089),(1500,972894627433259077),(1501,93091014622876103306788905),(1502,810742502202318997),(1503,143617668984422448746939432964),(1504,8117540287059636330629),(1505,14647106637931078631428),(1506,972894627567829125),(1507,968384432145875092),(1508,9076798001593164652694),(1510,74357498236005667501957255),(1511,1107986125593870486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c29e84f31429 0x3bc53840f3896e 0x187c35381f504f2 0x1b7437280fb0dae) (w 0x172c2d887630dce 0x3cc387879d1122 0x9344b58a110a2a 0x16142f9823b04aa)) (q (w 0xe4c4c881e501d2 0x1c5444740ef8186 0xfcc206840f085e 0x17ac2b289f88263) (w 0x1a9c41b82a70262 0x2b41c886571096 0x9643d8872f0442 0x73c2c283930fda))) (q (q (w 0x12a4407418d896e 0xb4c2a988f48553 0x1d8c07d86d50892 0x12d425584df0e7e) (w 0x1c542f981310a7e 0x10bc19f840f081a 0xa1a098c0e907e6 0x1d8c39f88730242)) (q (w 0x4c40dc8459069e 0x1034207842f060a 0x4c607485f307e6 0x1d8c1c5808903a9) (w 0x17cc2f587dd0ade 0x17b435381310b0a 0x1b6c37286370f16 0xaa42d886e70dba)))) (q (q (q (w 0x3bc0c6870f0f3a 0x17cc1c989910186 0x25cc37d877501d2 0x35c15587008187) (w 0x3be2f680ad0732 0x38448682651521 0x26041eb873f018a 0x1c3c06b872f1046)) (q (w 0xe4c4c8876b0f3a 0x1b6c37286290d4e 0x1e744c085b10dce 0x2b44968a4e81c3) (w 0x4cc47c82c88553 0x9544b582a90e5e 0x1cfc24882ab0066 0xab61c9899107ae))) (q (q (w 0x17cc3b5897301c2 0x38637d80c301d2 0x1cbc0518569179d 0x7440e9879714ba) (w 0x1d8c28a8bbb151a 0x9342e5896b1422 0x16142f9823b04aa 0xe4c4c881e501d2)) (q (w 0x4c20e8c79d0e1e 0x1e7438783931322 0x38c4ce86d48263 0x17ac26f87630ade) (w 0x744098839f0fba 0x187c3c585ed0d4e 0x1b7436d86e50c6e 0x1cfc254893f0dce))))) (q (q (q (q (w 0x3a42c285f307ae 0x25cc061879d0e1e 0x3ca061c0e10df6 0x954126896b0a2a) (w 0x264406181cf031a 0x79407485f30726 0x24da061c0e10df6 0x1dd2070c35b0aa6)) (q (w 0x35c36d40c38186 0x7da06bc22315ee 0x2b411180d70c36 0x217c2b286c681af) (w 0x94c3f889b31326 0x35c041870e81e7 0xa0c39f40d784a6 0x10342078305050e))) (q (q (w 0x22bc09082a701e6 0x183c33a86a70732 0x2bdc36d86e50bda 0x3ce38e85930446) (w 0x14f45ae851502f5 0x10f42558459140a 0x1c3c079876309e6 0x2b406b876b0106)) (q (w 0x1cba06bc71d04a6 0x264406b80f39652 0x17cc1c9871d0df6 0x98a061c0c301d2) (w 0x1dd2098c17502ee 0xf6452840c38186 0x74610f870e831b 0xe1a0fbcac5153d)))) (q (q (q (w 0x16142f38aa51466 0x2eec07786448507 0x17a2077c1d103a6 0x3bc3b142878a6a) (w 0xe4c4c887d30e1e 0x2a3419f867081df 0x25ac155851715de 0x1c9c37f871f1422)) (q (w 0x8ec12680ef060a 0x26442408565050e 0x14a432942878726 0x8ec47580fb0bd2) (w 0x1f4c077870f0ec6 0x1a9c34340ef8aca 0x17a426f85bd0d6a 0x1bfc38f80fb04ca))) (q (q (w 0x96407787250e4e 0x25741c98991050e 0x19ec2df85850fd2 0x15a4141840f07e6) (w 0xf643ea818d0aca 0x27d2077c18d0eba 0x1adc31b861f001a 0x122407d81810b7a)) (q (w 0x1c720c0c12903a6 0x30c07485f301de 0x60448a8bba850f 0x1ae446b42c983a6) (w 0xf6411542d392ca 0x3c42e480ae8457 0x8ac14340f1948a 0x14ac29242878186)))))) (q (q (q (q (q (w 0xe52192c1290302 0xd2e463820b0aa6 0x254c1b6c2ab015a 0x120409481d3064a) (w 0x163c3e9872f1232 0xf640c687e90b7e 0x30c07485850be6 0xc9638782870ee2)) (q (w 0xa0c1cc83f30f8d 0x131c1a682ab015a 0x15942b4873f0e5e 0x1f644c887e90b7e) (w 0x1dac1c983d9031a 0x1eea141c585146e 0xa0c3b8439187aa 0xc9406180e90be6))) (q (q (w 0x182a074c2870e3a 0x3a4061828387b2 0x30e07480830be6 0x14fa074c2790da9) (w 0x2ef41c742878672 0x28445b4432588c2 0x1c5a1cac24d12d6 0x252c078439992d6)) (q (w 0xf561eb828e8737 0x1fa2233c6150e6d 0xf642df446f87b2 0x145e290853e890b) (w 0x30e03480c30e99 0x1cfa292c0690e99 0xe4c4c880c31692 0x164c2d786e50d4e)))) (q (q (q (w 0x14a61de879d0186 0x35e1c9899101ad 0x14a4079c71d01e6 0xfcc2e04529877a) (w 0x1a418484311382 0x270452b452b8186 0x141c01880790a56 0xfcc0ea808901c2)) (q (w 0x161403483090862 0x1b743c586e70c6e 0x1b9435386db0bda 0x30c2c9849f0b56) (w 0x1e744c882d101f6 0x14a438780f30726 0x12d410440798ec6 0x1e61de807881c3))) (q (q (w 0x1b94155833f1175 0x2bc2d7873f072a 0x1dac4c082790526 0x95412985cb064a) (w 0x1f742b6856f0b92 0x164c2c280c3148a 0xf8421840af89e6 0xef405783f30186)) (q (w 0xef42d986e50d4e 0x44c0bd40af8186 0x281422c89d113e2 0x79406b82530e5e) (w 0x172c40740f3877a 0x2bc24984a90ed6 0x2e82057c58501e6 0x1f742b6825504a6))))) (q (q (q (q (w 0x1c3a0eac4f3148a 0x1c72057c079015e 0x20f2079c79d01e6 0x3cc0574209877a) (w 0x221203cc77100f2 0xef42d986e50d4e 0x2be1f080c3094a 0x88c079c7e307f5)) (q (w 0x1a42e780af0f3a 0x10da03cc70f00f2 0xf5c1c340af86a2 0x1dc44ac8a66864b) (w 0x141e1ad862e87f7 0x2cea192c2930649 0xd444ea4529828a 0x2eec0eb86d68a57))) (q (q (w 0xabc3d241d781f6 0x14ac21a45358a16 0xef42d986e50d4e 0xf8603c83e10186) (w 0x1c3c1f084a513ad 0x2e2a03cc0790b9e 0x173c07943e18526 0x1e438782230f3a)) (q (w 0x14541cc407980d2 0x10c419f83f30a82 0x2aa079c601086a 0xef42c98033055a) (w 0x35a019c0790c02 0x1daa055c601077a 0x12dc07940338066 0x30c05580d78066)))) (q (q (q (w 0x1e40e783bd0b0a 0xef42d986e50d4e 0x14bc3b840ab8186 0xaa2156c3bd0186) (w 0x1d8c3b583f90c3a 0x17b445786e70c3e 0x10c418485930db6 0xef42d986e50d4e)) (q (w 0xaca295c1d30186 0x1194154832707f2 0x19640e980390a56 0xc2436d85ed0dce) (w 0x1a9c21a82ad0862 0x30c1de85b30dca 0x1e4041871d0156 0x10c41fc89ae8073))) (q (q (w 0x30c06b40ab886a 0x1e40e783bd0b0a 0xaa60998aae81af 0x16cc37286a701ad) (w 0xe6206bc0c3077a 0x2d241f987130552 0x180406b87110862 0x16cc37286a70b0a)) (q (w 0x1e404180c3077a 0xd443b840398072 0xef4061843501af 0x16cc37286a70072) (w 0x34201cc0c3077a 0xf5c5c688ff016a 0x276c39c87190fca 0x180457842b38e52))))))) (q (q (q (q (q (q (w 0x14be26184f30a57 0x1a9c21a833f0a55 0x30c1de85b30dca 0xe403c84f30986) (w 0x208439742ad855a 0xbe22e0c2a70556 0xa4c1eb860b8992 0x182a307c9db0e72)) (q (w 0x182e14983d700c6 0xab429783510c1d 0x1b943538435067e 0xe406183bd0b66) (w 0x14bc04c403980f2 0x2d22156c33f0c16 0x30c2d586e50d4e 0x1c72297c3bd0b26))) (q (q (w 0x1e4110860f8106 0xccc1cd46158072 0x20c389439b8a7a 0x84c28385108c3b) (w 0x73c271813304c2 0x1614300839902ea 0x2e3408f8b5089c7 0x5d4271871f00c6)) (q (w 0x138e2c286010732 0x1854297807901ae 0x10d436d85ed03ca 0x1b94353843107e6) (w 0x30c1de85930b56 0x1b943538435055a 0x2ac15940d78b56 0xfcc034808309c6)))) (q (q (q (w 0x17b435380c30862 0x30c2d586db0dca 0x196c29783bd0b26 0xe403c8151044e) (w 0x2e344ca40398c2a 0xc141f980a307aa 0xcbc38882090dde 0x192c17a8439054e)) (q (w 0xa4c57d84c9067e 0xf5c03180390c16 0x1e41de80c30c3a 0x30c06b86150a5e) (w 0xe603c83bd0b26 0x2f0a055c3d7157d 0x108401c40a7814e 0x18ec0d18a348073))) (q (q (w 0xa3206bc8c312ca 0x4616f82d90022 0xa42104c4170b65 0x132421c42278ae6) (w 0x55430087ec851b 0x1324426415584a6 0x1c740198770855b 0xce01c848b08ca)) (q (w 0x1cbc159c2210b5d 0x1a8c40f84398e3a 0x73c4c8876b01e6 0x164c2c280c30726) (w 0x1e401c8481077a 0x138e019877101e7 0x1b9430586a70ebd 0x10e621c89890e7e))))) (q (q (q (q (w 0x2bec149842b05e9 0x10ae46883d700c6 0x30c27184a30871 0xe403c83bd0b26) (w 0x1cfa079c03301e6 0x264407944398946 0x20c03c40f38726 0x1daa079c0f309c7)) (q (w 0xf52019c4e30066 0xbd41978305044e 0xf5c031860b0c96 0x1dc2113c2930b0a) (w 0x148429e43d58872 0x4cc4b5878100e2 0x18c41c81cf0c02 0x1e401c848112fa))) (q (q (w 0x103c1ab407181e6 0x14ac29e833301e2 0x89c27981cf0c02 0xe4240807900e2) (w 0x19ec57f8a4680e3 0x73c300852b0a7a 0x73c52d40f189e6 0x120403980b50012)) (q (w 0x4ec55789090276 0x3cc03880390726 0x124439f407180f2 0x97c3ef40738ed6) (w 0x12040318357900e 0x3cc03c898f0276 0x10e603880390066 0x10ac16586990dc1)))) (q (q (q (w 0x10e45c88b43066e 0x120407980710066 0xce1c980790072 0xbba01cc09d1579) (w 0x232a038c2f9007e 0x16945d3407984be 0xcc3ba40f38276 0x22d424287748857)) (q (w 0x6043b144398066 0xeec07741818ed6 0x10e426b84d90bfa 0x10aa077c71d0e7e) (w 0xe2a077c0ef0506 0x21c42b483af0bc2 0x10e62c2809f07b2 0x3be01988b501dd))) (q (q (w 0x15dc4a08ad10839 0x27c1ec81f915a6 0x15dc4ad8b1e883b 0x95c2f087a70712) (w 0xf642c2809f083a 0x2a1c21544918872 0x9fc35740ef81de 0x2e45bc442b8932)) (q (w 0xaec25e847a89c7 0x144602f8bc48a0f 0x1fa2290c561074d 0x213c1bc452f8b02) (w 0x185625c84748bc3 0x187613b82391421 0x19f2314c123177d 0xe1a1fec60d07fa)))))) (q (q (q (q (q (w 0xe5a01cc3890072 0xca619583290aa6 0xcae0498aa912d9 0x18be27c8255073d) (w 0x1d22322c55b1751 0x272232bc75500d2 0x278423f465b84fe 0x1a43ac4671887a)) (q (w 0x2a8443746878e9a 0x1ad605b80088d5f 0x28f235cc32f0609 0x156c29046c78af6) (w 0x1b562b289b08a43 0xea41d683e90851 0xa4c264845c87d3 0x27141f18a1888bb))) (q (q (w 0x2ec00446ff91f6 0xcec03b4701817a 0x10f4256847480ef 0x15dc56847118b3a) (w 0x15242d747138ac6 0x1a8c3df881f06ee 0x15dc1d347178d42 0x32c45847198ad6)) (q (w 0x12b422f4727818a 0x19ac0da871a8e6f 0x284239cc1750282 0x170c286474983c2) (w 0x101c12085d90a1b 0x14362e2850c8eab 0xa023aec6030fd1 0x242409d816d1532)))) (q (q (q (w 0x1d7e266881a8503 0x1bba345c4bf0d15 0x1bbe155834d0776 0xeb23cbc4f31535) (w 0x169c05c872314da 0xde23d3c3cd06d2 0x124c2d847ab86c2 0x1f1e301892e8f63)) (q (w 0x16aa3efc6df06f1 0x10ac0d647e58bf6 0x22aa0d6c34d0802 0x16bc36e87bf0f1e) (w 0x15344cc47e99152 0xfcc40e84468fe3 0xf040d644478aa6 0x11d40d8851e835b))) (q (q (w 0xf2c52041b188f6 0x1fae1e787ea901f 0x2482409c4010859 0x1fc4344481d8112) (w 0x14c23f8c379114e 0x10ac37541c18382 0x12ec422442b869a 0x11d409d84dc8dd7)) (q (w 0xf7c1cb44dd88fe 0x153429d43df86c6 0x16542d7453b8a9e 0x20e604e838c9043) (w 0x289241ec09f14f9 0xfea15bc4b9056e 0x1e8c52043fb8f8e 0x1e8e2c081f915a2))))) (q (q (q (q (w 0x186630c86c303e5 0x1b0e39781d30d29 0x200c3c788d91775 0x200c3c786129097) (w 0x1ddc123832a8c27 0xcae034835d076e 0x2ac39f85c11319 0x207c05185af0f3a)) (q (w 0x1a8c55587cb0a6e 0x295446a84310a9e 0x25cc1c985f71322 0x2ae20383bd0b52) (w 0x1cfc039803510b1 0x25cc220845d0206 0x17b4373861f0b52 0x1dac0a886db1046))) (q (q (w 0x10b401681d888bb 0x220c1a6827909ca 0x1e1c39f84610ee2 0x16a44b989ef087a) (w 0x1b9435385f7077a 0x1a72016c58909be 0x11b4155873f07ae 0xb43b589811356)) (q (w 0x25cc38780fb0ec6 0x153436d88230b52 0x61407a85d90a9e 0x17dc36e878f0bb6) (w 0xac44c88396805b 0x1dac22e876309d2 0xef42d489730726 0x15342a886db0bda)))) (q (q (q (w 0x3d42ec85c30a9e 0xb42ed84df030a 0x2e0c044808f0116 0x184c0f286e70c3e) (w 0x17dc12088db0e9a 0x101c12386dd0f1e 0x238c0d041859246 0x433e8b870cd2)) (q (w 0xa043978b4d0c1a 0x11142748771096e 0x1b6c2f6844309c2 0x3d437286a70cea) (w 0x162450b400188ca 0xb40c280010ec6 0x137c044808f0116 0x15442a785c301ea))) (q (q (w 0x1d3430985db1706 0x236c12382410bb2 0x16a44b981e5080e 0x1b9c30f85f7077a) (w 0x649186dd0f1e 0x1dda016c49f0b55 0x7f20c2c0690802 0x6862c385710bba)) (q (w 0x1efc3c587bd06ed 0x1eec268843883b3 0x94c20e428187b2 0xa062bf810d0502) (w 0x20c402084270679 0x1034182851d01a2 0x2cf417582e305da 0x12442f78aa70e26)))))))) (q (q (q (q (q (q (q (w 0x5d412b81931182 0x2b944ad802708aa 0xa0c0d085fd0872 0x6861ec857f0502) (w 0x1384227878d07f5 0x9e422a87710ec6 0x2d5c3d184810996 0x20f41d785770b76)) (q (w 0x1ddc1ec857f01ea 0xa0c2f9870f0342 0x68413982828343 0x28c4c8861a8343) (w 0x20c0d042578776 0x68638e874d0fc6 0x2dd2140c59d119d 0xac60ba81890326))) (q (q (w 0x1dd2171c8050719 0x115408e41a18342 0x4a446642eb804e 0xebe01389de867b) (w 0x14f21fdc2931579 0x64c0c482b10e2a 0x1684301868a883b 0x114c0c785e8884f)) (q (w 0xe3404e811d0232 0x15942b4848505d6 0xf642bf8a510bfe 0x4a41dd836c8873) (w 0x1cbc240895303a6 0x11bc242858f0fb6 0x1104387857f162e 0xdb61ec89250ed6)))) (q (q (q (w 0x13c43978a650eb1 0x11ac15381210252 0x170c272886d08d2 0x176c12085450a9a) (w 0x1aec30f86f90bb2 0x101c123861303ea 0x22404e811902fa 0x1c3c24781e501ea)) (q (w 0x2d7c17188ec82fb 0x56a221c57f06d2 0x4a412b86371116 0x2c9c16c872f0cee) (w 0x9e41dd82ab069a 0x2b041c6873f05c6 0x1dac247857f01ea 0xf642218759124a))) (q (q (w 0xfcc4c887ca84af 0x254c1c483bb0556 0x15a41ad884505d6 0x165c220870f04ae) (w 0x24943b584430eb2 0x180c3b8817d07b2 0x24943b5836d0be6 0x79421c877707b2)) (q (w 0x1d644c8885482fb 0x9b410980550292 0x12044a98771069a 0x11bc593875d0be6) (w 0x1dac0e889191076 0x1104492817d02ea 0x1c3c2bf811d0232 0x254a0a4c1e507b2))))) (q (q (q (q (w 0x10cc27086ab02b2 0x8541a888b30242 0x180c136877112b2 0x26444b084810be6) (w 0x15dc1b48845162e 0xe3406883f30ad2 0x27400d8027075e 0x3d421c87770292)) (q (w 0xf6438781e50afe 0x5661fd8ac08293 0x166c09482ab0695 0x5260a4877482fb) (w 0x1d6412bc4210ddd 0x2dec05180b905d7 0x11bc593885702c6 0xf64116876b040a))) (q (q (w 0x91c0f9434b8afe 0xda4175436d8112 0x1344060873f05c6 0x15fc1ec822d0ed6) (w 0x2bec39f42eb8146 0x53c0ba811f04ae 0x258413380450012 0x121442288ed0fb6)) (q (w 0x8b43b580a305d6 0x1dc41a5857f07b2 0x101c3e7864c808b 0x23b43db899106da) (w 0x7da0a7c775090a 0x9dc3db836d09c2 0x5d40bb818f04c6 0x131c0b28763023e)))) (q (q (q (w 0x34404e8351029e 0xd2c39781d3008a 0x8b43b581e501ea 0x1dd40a4857f07b2) (w 0x30c3ed40458ee2 0x17cc2fc8b170eee 0x1163ba8771008a 0x11426686030909)) (q (w 0x29aa022c1490eea 0x26441a780ad0776 0x1cfc2f9872f0fb6 0x1214593884511da) (w 0x1dac022816700c6 0x5242bf83d9045a 0x154448e40458eea 0x53e1b4880e8293))) (q (q (w 0x1163a680450341 0x8620b2c875179d 0x10342b8841d02c6 0x1e041cc85e9081e) (w 0x1ddc47c82610b0a 0x73c11d824704ee 0xbd424085ac82cf 0x1f4402c82bd15d2)) (q (w 0xda457d88310012 0x2d7c01182930792 0x10f45c2870e831f 0x1cfc24080730952) (w 0x163c5098ae88343 0x1c3c087800883ef 0x68639f84a90342 0x2c52133c3c70b65)))))) (q (q (q (q (q (w 0x237409d817b0466 0x168c05d88b903c6 0x1cbc1e3882085d7 0x10f4387810905d6) (w 0x1cc1ea81a10952 0x63c24085890e7e 0x99c0c7873e85d7 0x63e022874d05d6)) (q (w 0x24133c9f30e5d 0x3d43f18afb0f92 0x2241e48369008a 0xbae3a68b5f0046) (w 0x103c1a5c2470eed 0x27cc004807b0dfe 0x7d43e4872f0b4e 0xdb604483c906d2))) (q (q (w 0x63c373861f05d5 0x2c2c3258a0e831f 0x16a42fb86fb0eee 0xbae54a82930792) (w 0x1f8c004822104cd 0x2d7c1e4836915f6 0x8c175818f0e9a 0x63e3a6804516be)) (q (w 0xf8c2f58a550eed 0x2dec214857104ca 0xb0c1e389070426 0x1c8c4728adf0832) (w 0xda41e685890b4e 0x1b741e38a4e84cf 0x99c39787c91006 0x20c43f181a10012)))) (q (q (q (w 0x1d340448023012e 0x63c39f804501ea 0x1bec07887768343 0x253a078c5a90bee) (w 0x1cc1ea885105b6 0x3c421b88530d46 0x13439f83c702c2 0x19cc20c8a0a81e3)) (q (w 0x1942548951058a 0xd3c1e380f10e1e 0x9e417180d10e7e 0x9c418838b07e6) (w 0x16241b483cd071a 0x1143a6818f0342 0x11d419c83a681e3 0x91c309418f8b46))) (q (q (w 0x17dc2d686dd0343 0xe3438e85850eee 0x9c01183f31292 0x2e441883af13f6) (w 0x202c1b480f5079a 0x88c05c872e84cf 0x22f2133c70f04ce 0x1f44111876b1116)) (q (w 0x1e4450082790e5e 0x16343f183cd1292 0xda407a811d03ca 0x3c4133870f0ec6) (w 0x2b2a16dc74d008a 0x156c1d683ab07c6 0xda41e683af071a 0x99c16d8023004e))))) (q (q (q (q (w 0x99e3a6804501e2 0xbfc18084290755 0x2f1c50082a30ab6 0x9c418802706d2) (w 0xb1c41f42db879a 0xb8e1b485a3075a 0x4843f188270d29 0x169c1d682a708da)) (q (w 0xb6c1c1808906d2 0x208c574874d04ce 0x1dac21d844d0d5a 0x3c43b1827901ea) (w 0x1f8c16d42eb808a 0xfee3a680f104ce 0x1dac175843b0d85 0x22413c876301ea))) (q (q (w 0x1d34078826705b6 0xe0c17142eb87f6 0xb8c4e982ea85c7 0x3c413382db004e) (w 0x14fa175c74d008a 0xa8c13684d30626 0x27cc370813915c6 0x298c04b882b0012)) (q (w 0x1cbc0ba81890326 0xb8c0f28221023e 0x9c1b485a907f6 0x3c413382db0706) (w 0x64e175874d008a 0x64a16dc43b0d29 0x18120c9c0271062 0x2428383e300f6)))) (q (q (q (w 0x6c01d8161060a 0xbbc17a835306aa 0x168c4f182bb13ee 0x26344c489d30792) (w 0x163451341618902 0x47c0c4816e85c7 0x626090800905c6 0xfcc3328a390c25)) (q (w 0x42c1d782890e3a 0xc3c0d181890016 0x1134224846d0f4a 0x1b7436d878b1046) (w 0x192c3bb85f70b5a 0x1dac57483050876 0xad415d82bd06aa 0x18c17a82f9054e))) (q (q (w 0x1d8c1b480f5099e 0x3c4133819302c2 0x2e168874d008a 0x27ec574813b0a0d) (w 0x13844d086dd0b5a 0x157c2c2877712f6 0xebc1c683f30ab6 0x1dc41b480f50046)) (q (w 0x157c47d838c8313 0xcc402d81b10012 0x27dc25e828505ea 0x68e1b485a30576) (w 0xa163bb897b1435 0xe241c683f30b0a 0x272c54f42898ee2 0x1ddc4bd84e10b5a))))))) (q (q (q (q (q (q (w 0xdb43f142e38ee2 0x1bec2d686e70c3e 0xa241718585070e 0x6240d1876b15d2) (w 0xda42d480f50016 0x99c0c981610ec6 0x2e3a6804501e2 0xf1c37d834d1371)) (q (w 0xb8c2c2838707e6 0x16a407a876b15d2 0xeb20c4c77106d2 0xc1416081a39062) (w 0x168c1b4864b081e 0xa161f98771050a 0x103c3bb897b0f65 0x1c7416083e3060a))) (q (q (w 0x1c0403383ad0756 0xa142a5854513f6 0x3d41c683870046 0x6260c485a306d2) (w 0x1bd40f8881d11d1 0x112435b891f0c3e 0x13842a585450a8e 0x187c3c588de83e3)) (q (w 0x16b404486e70dba 0x25ec27081f10512 0x16342c2871d0eee 0xda407a87710312) (w 0x22412381f48313 0xeb401d816e83e3 0x168c25b82c7027a 0x3d40f887e28077)))) (q (q (q (w 0x5842d686e70c3e 0x3c43a682670326 0x68438e41f1808a 0xe241c683f30b1a) (w 0x3d42d686dd03e2 0x99c0c9816106d2 0x17dc3a6804501e2 0x1c040b341a1808a)) (q (w 0x7d43e4872f0b4e 0x22407a86010fc6 0x16c4373861f0046 0x3c4133819302c2) (w 0xe341e3874d008a 0xda40d087770b0a 0x584005873f0312 0x3c43b182670326))) (q (q (w 0xc120b3c74d008a 0x8c2078701158e 0x1614325838d070e 0x1c0403741a186d2) (w 0x4ec0e7803b14b6 0x59c4fd8ae9096e 0xda4005873f0312 0x99c0c981610ec6)) (q (w 0xf343a6804501e2 0x252438e400b8e9a 0x20fa037c2210077 0x1cfc1d7838913e6) (w 0x295421483c707c6 0x1c7420c8ac70eee 0x252439180b90342 0x1cbc2d38369079a))))) (q (q (q (q (w 0x64c0b0800b00de 0x1143a680f104ce 0x1be4c88a028017 0x29ea078c43d0de1) (w 0x5864c0880b0226 0x59e12484e70bb5 0x2242a88a4b0d55 0x101c05588d50862)) (q (w 0xcc3bb85f7048e 0x1c7407a8421077a 0x1d64022874d0106 0x58458840838016) (w 0x1c74397858d1386 0xcc3bb879d0446 0x5863ac83bd0e1e 0x20c4c5f70535))) (q (q (w 0xcc3bb87e3044a 0x1143a6800b0eb2 0x20ea000c0830e1e 0x88c0b08763022e) (w 0x1a8c40f8923005a 0x101c05584310e3a 0x17dc1de80011322 0x1d6401987770b26)) (q (w 0x1c3c022874d0016 0xff44f640018106 0x2ee436b400b8cfa 0x202c2d686dd1096) (w 0xb6a016c70f0ec6 0x10f439b404581f6 0xf4c43840838afa 0x1bd40a481f28157)))) (q (q (q (w 0x2a7c35b891f0c3e 0x1f1c3ba414989c2 0x5861e083c30e7e 0x15fc29186030f59) (w 0x1ff20c9c3b30e9a 0x64c1dd87590c06 0xa5441c41938e9a 0x1a041ff86d88343)) (q (w 0x7c61b489f309c6 0x18c5e388b7117d 0xda44f980b903e2 0x133c031881a83e3) (w 0x17dc123802c8493 0x2b0438e85850eee 0xa5404e87a1071a 0xbc41f189fe805b))) (q (q (w 0x1143b14267870e 0x156c13382790526 0xaf40e983a9075a 0x34400480890fc6) (w 0x1dac0f8872f116e 0x1d341b4883116f2 0x16b42e8877684cf 0x200c371858510ce)) (q (w 0x9e43198609071a 0x60407d88bd02b6 0x259c57d871d0ec6 0x13402c8009012e) (w 0x1dac4c0812904ce 0x88c016883116f2 0x1cbc4fd82490e1e 0x1cfc3ac836903e2)))))) (q (q (q (q (q (w 0x64c3ba83c7077a 0x5841d9874d0002 0x1f4c51d8710805b 0x1fc0044161887a) (w 0x15142ea407f8046 0x1c5c40f830f0b5e 0x100420484370d46 0x7c627d82f68327)) (q (w 0x92617f83030829 0xada133c33106b1 0x18540d882ff0666 0xa261e9822c850b) (w 0xe8c39c890b0e35 0x116c3c1845e8537 0x180c3ea42b7821e 0xb8e3a4827685b7))) (q (q (w 0x16d2175c53b176d 0x249a17bc603097e 0x15f454943138c06 0x15e41f785cc8667) (w 0x25ac22c4235846a 0xf1c0c4436d838e 0x2416381a28313 0x162415141a38b46)) (q (w 0x82610484368707 0xebe1b483cd074d 0xfbe1e885a714a5 0xe2a1d7c5a3075d) (w 0x1f7a1c1c3890706 0xd409743fb908e 0x18044b580ea806b 0xdb6300836c825f)))) (q (q (q (w 0xec21fec4031371 0xbc2107c577041e 0x234c17a43ff80b2 0x107617f8b248813) (w 0x86221cc2c71571 0x11062d381e30176 0x2f02221c09d12dd 0x3545644445813a)) (q (w 0xf2c5528a0915b6 0x6d428f40d586d2 0xaec25e8a1e889b 0x28fc410445380c6) (w 0xaec20444558bee 0xca2204c3d11612 0xba45244329864e 0xc8a174cac7075a))) (q (q (w 0x25cc3ac40218042 0xc02b862c88b3 0x29fc444855f10b6 0x12ec1ed83d30b3a) (w 0x169415f8bcc88bb 0x8be11789c2857f 0x204117808512bd 0x1ec4af40818b16)) (q (w 0x15e411882331386 0x76c21e85a50102 0x65444c40818b16 0x5040bd811308b6) (w 0x216040858b087a 0x2140ed807b0431 0x654100422f8b4a 0x6562c5811308b6))))) (q (q (q (q (w 0x8bc0ca862702f5 0x1694040808508ee 0x1cfa040c1db087a 0x241c37840858952) (w 0x76c21e85a5028a 0x20644980810012 0x2f320cac3750001 0x1182100c5a5058e)) (q (w 0x8be2c58117053a 0x24d2118c4410011 0x11c40ed88930ab2 0x19c2040c5a50102) (w 0xc0c28f42338c4e 0x191c44f429d8b9a 0x2552234c58b11f2 0x11c600480b5816a))) (q (q (w 0x76c294862708d1 0x10f42d2814508fe 0x1a3c23444758102 0x8ca248c5a512be) (w 0x266c125864704a2 0x11d4248807b0012 0x162c0ed85a50306 0x2f44aa407b8102)) (q (w 0x1c0c03487048103 0x1bb40498902817b 0x8ce40f85ae8307 0x14420d5c1e10355) (w 0x18c43cb447587ae 0x5820a9c4f302a6 0x15ec32b4161895a 0x11662d484588923)))) (q (q (q (w 0x28da265c70b0b8d 0x15fc23744d38af6 0x13c62ff86c688df 0x582055c59f0155) (w 0x160c148416188ca 0xc962c483248523 0x11a217bc57d05ed 0x1804075446984c2)) (q (w 0x141e2c185ca81d7 0x14d21ccc6010731 0x16443d845118b2e 0x6b62fc81ac8a3b) (w 0x63a24bc4970fc9 0xf04215418f8582 0x7de0fb84588857 0x1d920c1c2470305))) (q (q (w 0x18041ca45298aca 0x14d62b68752872b 0x7520c0c21f0301 0x165c19441d58c02) (w 0x76613f81d88653 0xe2022c4890089 0x169426e40398b12 0x5f624a817c8913)) (q (w 0xb2201ac5990069 0x17dc0c942c9843e 0x75e40181d68327 0xa1224ac5f90ea9) (w 0x2a6400442858b3a 0x11e64498479021a 0x97c47c87d716c1 0x274a26ec13b01e6))))))))) (q (q (q (q (q (q (q (q (w 0x14ee24084dd08d2 0x1b041bc824706cd 0x1dda1b3c7770e3a 0x43416e454580d2) (w 0xb7621e858b0d26 0x1d8a2a3c98d006d 0x15663b5870f1142 0x15b62cf85810fd5)) (q (w 0x13342dac6031111 0x171e03487428b83 0x55a2e5c8f90429 0x12bc3e64157938e) (w 0x7e22e6c5a3087a 0x25e449e45d18136 0x17762c1860109e6 0x17ae03480330e89))) (q (q (w 0x13cc29586010735 0x29cc0e7897d0902 0x108452c439b88ce 0x14ae2c983bd06a2) (w 0x17c21bec55306f9 0x1b9c36d86591046 0x2d9c3eb816a8be3 0xf4450e45fd821a)) (q (w 0xb9c14d8b928c0b 0x1bcc3eb8807066e 0x15d40f0846316e2 0x8da173c13b0ac6) (w 0xb7211bc59d0972 0x1f2215bc43d056e 0xcde1108867150a 0x27c221801b16b5)))) (q (q (q (w 0x25449a44638b1a 0x2aca304c1db0136 0x202451181710a66 0xaec4044533899e) (w 0x2d6a299c4cf0a66 0xd8413d46158ac2 0x9ee1bf837906be 0x10c21b0c1db1065)) (q (w 0x4ec1ab461b9322 0x1394436820286af 0x17642ed854d0b86 0x18b613c844e8407) (w 0x1942318c627151d 0xb5443e46338afa 0x1a7c3df85ed06ee 0xb561ae842d0d42))) (q (q (w 0xbf21bbc5890f0d 0x2ddc1f742fd8652 0x77c04a8ad28653 0xdb44828a108c97) (w 0x19460e782530b0e 0x86a32bc7dd1359 0x1ae2332c8f9106a 0x13243e282f5062e)) (q (w 0x196431b81568cd3 0xe542f441238246 0xe56323871c82af 0x1c72338c6af149d) (w 0xc3444a467796ce 0x1a060198776861b 0x171a345c4030e95 0x1a6459d45c78066))))) (q (q (q (q (w 0xefc2d546938276 0x10e400446958b26 0x1a7605b84388d33 0x218a356c1db163d) (w 0x1efc12388770a9e 0x1abe20084370d42 0x1b0e3b887c70e7d 0x1b1e2d085810e4d)) (q (w 0xa1413a81e902dd 0x1f1c14082370abe 0x23c44d444d189a2 0x1b5e52882530bfe) (w 0x9cc56980c10435 0x168429781db04da 0x16865378a788a5f 0x14f236cc55f15b9))) (q (q (w 0x1b122a1c5431262 0x3a41c4430f861e 0x22074c3f30ba6 0xf4458482bb07fe) (w 0xbbe15c82ee8713 0xffe2c68aa71085 0x174e04a80b3178d 0x8ca362c0630895)) (q (w 0x18d443d86a30a92 0x137413842338786 0xda31ac4810f3e 0xf417846e18996) (w 0xb8c0f346ed8092 0x38c35d896283cf 0x1c243b5870f0ec6 0x164c2c8875085c7)))) (q (q (q (w 0x1bbe0e681f08d77 0x145a073c26901cd 0x23e41308a1109f6 0x136227dc2ff04be) (w 0x13662a0853f09ea 0x1c721fdc24707f5 0x2c240a54517940e 0x1e6c0048bc70a7f)) (q (w 0x1bb420e82a48a83 0x1a3c1e885411452 0x76c2d380b90432 0x44608885d08de3) (w 0x1bc415e835307d1 0x86434783d10a82 0x15060ed85a70172 0x5ca29fc53f0011))) (q (q (w 0x143c364863b09da 0x170c235846d065a 0x176c2ec82410a9a 0x1b7436d878f1046) (w 0x2ba42fb85ab080e 0x26043bb802d0ed6 0x23e40cd86a90266 0x8ec0ed81210c8e)) (q (w 0x2644430417384a2 0x163c2d380a30eb2 0x172c2fb84070426 0x5cc3bb802d11f2) (w 0x5ce0ed823b04a2 0xcb6234853b1015 0x1502235c0370001 0x44423481db107a)))))) (q (q (q (q (q (w 0x163444c44ed91f2 0x2602287c74d0002 0x11e624089d308f2 0x11e4079807b1015) (w 0x2e410d40f3865a 0xdc3ac85a709da 0x1cfc0b9850f01e6 0x13ea079c71d0ee2)) (q (w 0x5ce1aa81f1096a 0x13e40b98b2913b1 0x266c07582770236 0x55412989d10ca2) (w 0x76c07986010b0e 0x3ce39f87710e3a 0x8c01383d70719 0x31410c4023823a))) (q (q (w 0xa5400f814b071a 0x8c0cc806b0006 0x23e40b98261096a 0x15bc2b2825f1422) (w 0x98409786910ae2 0x172412f8a1102e6 0x180447c84f90bd2 0x10a41a98286803f)) (q (w 0x5cc00f89d88047 0x23e427c825f1422 0x30c3ac401f8c02 0x16bc20b861a8237) (w 0x1e141f7877f0236 0x284447c817307e6 0x1dc439f860104be 0xec208ec0f30f3a)))) (q (q (q (w 0xaec108871507c6 0x11644a684b51566 0x161408e859115d2 0x7c2ad855f0ac2) (w 0x28440b980f303ca 0x13e41cf873f04be 0x7e3b8860111f2 0x133c2a1806306ad)) (q (w 0x23e450884f9003e 0x97c3b886010e7e 0x7e130896b04c2 0x39a08ec5eb0ea1) (w 0xf9c06e80070162 0x156c2b280790732 0x1fb413b81e71422 0x1e3b88601003e))) (q (q (w 0x20dc30d84030e81 0x1b9415385ed0d4e 0x14e42d78a250db6 0x2e341cf89910efe) (w 0xc041f384590236 0x28c05c80c5106a 0x197c335807901ba 0x3ac13b81cd1422)) (q (w 0x12d430087ed0f3a 0x14a4377853480f3 0x3cc00384b500f2 0x1dc439f8601003e) (w 0x8740208074800f 0x5040708575036e 0x12d42d288b90a2a 0x1c0e382768083))))) (q (q (q (q (w 0x1e00f87710c02 0x1060e386010081 0x1c143a787670b79 0x273407d80bc80eb) (w 0x1d41de80330b8e 0x4742d686dd0f16 0x1d6384879d0236 0x17c068808905c5)) (q (w 0x178c2bc81e30012 0xa9c21f879d0bbe 0xf442d380b9075a 0x85c1f1882c80f3) (w 0x48403c80238046 0x2ddc05c8213027e 0x180403a85a70652 0x25ac0208ae9038e))) (q (q (w 0xca405c80228083 0x8e2d381c70c02 0x8c3ac80330a49 0x7c39f804109be) (w 0x3cc3b8800712d6 0x159c2ba86308047 0x13cc2838ba10a7a 0x1cfc01184c10b06)) (q (w 0x7c30080f303ca 0x1c4b581c704aa 0x1c4b582a90ee2 0x147a003c7710e7e) (w 0xa64282401f8c06 0x10f42be808308b6 0x10608c8023895a 0x269203ac3d31249)))) (q (q (q (w 0x14241a684a709d6 0x1e6256843d1506 0x2a2a05ec5f30665 0xbca070c14505c2) (w 0xa7446e40e78a5a 0x5d421e857d0b3a 0x10603d804102ee 0xa6a08cc5051741)) (q (w 0x109c397411d88e6 0x4fe1e98b70825f 0x2a2c43280410011 0x10f400f890b05fe) (w 0x10619985ff095a 0x6d447b80e10595 0xa0402081410a32 0x1a4a020c9250796))) (q (q (w 0x4fa070c4ad05ce 0x1b4a09fc4ad0afa 0x4fc1b980051656 0x4640bb829d0af2) (w 0x189c00f82ff0606 0x384020807b0b3a 0xccc2ff843d1506 0x298208cc57d095a)) (q (w 0xecc03d871d1322 0xccc2ff8777124a 0x6c419c820e80f7 0x1d3403d811d08f6) (w 0x249407080410232 0x167454180bd025e 0x10639784ad087a 0x19143798a5f08ed))))))) (q (q (q (q (q (q (w 0x167411b807b8abe 0x1ea05ec13b0976 0x1ee09d84bb0b3a 0x15d437983a301cd) (w 0x4ec2ce82150426 0xd5a070c4bb16e2 0x15d458e80e7818e 0x2dc40da890b0de6)) (q (w 0x2f403d80e10976 0x1ec0738b70817b 0x4ec05e871b0976 0xbaa03dc72f0976) (w 0xe9a05ec4e10932 0x386153841906b6 0x2684071808901d1 0x2f2071c0fb0f16))) (q (q (w 0x243a05ec5f90802 0x38405e40e78db2 0x11c2070c1ad0856 0x3a60ed809b012a) (w 0x1a6208cc2610d51 0xaec142411d8e02 0x243c2af84b9079e 0x240a28824825f)) (q (w 0x9b410b411d823a 0xeb42b08577147a 0x28f209fc59d03d2 0x864109856304da) (w 0xf4c397859d027e 0x1dda09fc72f0172 0x191a0a0c73f01c2 0x4660ed865d0232)))) (q (q (q (w 0x1ddc03480ef0e99 0x7020a2c04100f6 0x264421a86a50d9e 0x1cd40aac4e10bf2) (w 0x1cfc0a283bb069a 0x1d640208771027e 0x5160208763027e 0x1d620b9cb3d0eed)) (q (w 0x24c3f8413f827e 0x126c1ae83b50802 0x13842fc813f01f6 0x1d3402087710ec6) (w 0x5140b981450502 0x168209fc07b0e1e 0x76c2c080b50232 0x4662fc8776816b))) (q (q (w 0x10409f80b50e39 0x19fa03dc72f00f6 0xdf443c40b586ba 0x1ea40fa891f0c9a) (w 0x102c07d82470126 0x4ec22e85be827f 0x1ec259872f0082 0x1d6405a870e828b)) (q (w 0xecc3a686c30ec6 0x1c7429180410b7e 0x12cc0a2872f130a 0x15ec2bf877700f6) (w 0x12cc1e985be8083 0x1ec540804100f6 0x1d8a020c07b0c06 0xdd43b880bd056e))))) (q (q (q (q (w 0x1cfc1ae80690eee 0x1d641ed83b30c06 0x12ec2ce88890b02 0x24069808680f7) (w 0x1d7c063805d019a 0x1b0412381f301ea 0x1a3430f86250e3a 0x158c05e88870ee2)) (q (w 0x2bf43b1813d0ac2 0x1ddc1ae833308ba 0x6140e983b300d2 0x1041ed873f0e3a) (w 0xd344c882d4810f 0x17cc13586030ee2 0x1cfc03d8185010e 0x1d6402083b307b6))) (q (q (w 0x1d8c05e88e680f7 0x1a43bb89250b7e 0x1cfc1db84bb06ba 0x18c49284d0810f) (w 0x1ec3ac80870fb2 0x1cfc1db80bc80f7 0x1d8c25984b90ee2 0x1ddc2ce89250b76)) (q (w 0x16043ac835d00d2 0x4641a68436810f 0x1cfc1d980690ee2 0x1d64043818507b6) (w 0x167425985b4816b 0x1b3c02a8078818f 0x1a8c352876310a2 0x1cfc05a8119017a)))) (q (q (q (w 0xd74034877707b6 0xecc03d870f0eb2 0x1e60638771010e 0x27d4043c9250ec5) (w 0x23ca05ac04103a6 0x1a43bb835d076a 0x2d4326881900d3 0x246438e875907b6)) (q (w 0x81403d870f00f2 0xcac39f40b58082 0x1c3c48c8759016a 0x1c740e9820500f6) (w 0x1e4360804100f2 0x1cfc13f813e80f3 0x1e203dc041043e 0x1d603d876300ea))) (q (q (w 0x1d403dc4f10eed 0x504043407580f2 0x1cfc1e080790b3a 0x1c3c03c84d307a6) (w 0xf4c189407580ea 0x1d603a877100f2 0x1eba05ac5810459 0x12cc3b1877101c2)) (q (w 0x2d8c1e980ab124a 0x1d438e80790b3a 0x14ca03ac73f0782 0x21ac097855f0812) (w 0x814144806308a6 0x2d425c83750082 0x39c03c8075079e 0x1e403a8041040a)))))) (q (q (q (q (q (w 0x1e403a83cf14d2 0xa043a640758b3a 0x18541c5407980ea 0x64205ac57f07b2) (w 0x48c47186410d96 0x8fc35b866f0d9a 0x1ac422780e3048a 0x129c2cd80fb09c2)) (q (w 0x21c10f81d3069a 0x10423287770232 0x1e439f80750e9a 0x2d2020c59d14a2) (w 0x1d34020871d0fc6 0xf643b880750002 0x10613c80750e9a 0x167402086eb0e1d))) (q (q (w 0x2112020c0750e9a 0x1d342ce80410966 0x180c56a404180ea 0x1d43fe874c810f) (w 0x63c0ba801e816b 0x10f425681610046 0xf2c04383690002 0x17fc03a874d0afe)) (q (w 0x7c20e82a2803f 0xf2c06a8aa5016a 0x1d34020875906d2 0x22b200fc07900ea) (w 0x8e270878b0f1e 0x21a020ca770e39 0x1d3400f83810afe 0x2564298408780ea)))) (q (q (q (w 0x8c270834d0d9a 0x126411687b70e1e 0x1cfc2bf85a90ec6 0xe041f9827900f2) (w 0x1dc400f80750e9a 0xe0449285f3010e 0x16e400f80750e9a 0x15fc2ce801f0702)) (q (w 0x2c5a00fc0750e9a 0x8e03a874d0b3a 0xda404b809d0345 0x1d3400f814f0796) (w 0x554387408780ea 0x1dc41a687770ee2 0x12843ac83bb0c06 0x15fc11680ef0e1e))) (q (q (w 0x1d8c03c873f0e9a 0x1d4000801f0106 0xf6404387590046 0x1c7200fc0750e9a) (w 0xf04070402387fe 0x18ac0ec866e80eb 0x20e2cd8b4e80f3 0x299a043cad30e39)) (q (w 0x170c3c940b589c2 0x1db205ec41b07ee 0xc0ac40c78372 0x15a43c4887106f6) (w 0x13141ed801f1482 0x1e52066cafb0526 0x9440fd40d38602 0xa0c38e40d58226))))) (q (q (q (q (w 0x38e24189b681c3 0x39e12483e311c1 0x19f2069c40d01a5 0x2d34306810309d2) (w 0x153c2e1808b011e 0x2d2c0af86fd0bb6 0x187c2ca81d3048e 0x3be36e878f0dce)) (q (w 0x40e1a1841f0859 0xef4203842108a9 0x57c193880c8233 0x17b42ca824701de) (w 0xd44d1412f8db6 0x4fe1a78436806b 0x2c0a0a0c99b0e39 0xad45864145896a))) (q (q (w 0x5560a981d4829f 0xe61eb82930071 0x1c720acc9830e39 0x1804317416183be) (w 0x5de05b89e282e7 0x1c72082c1050e39 0x7fc38e418f83f6 0x68e0fe871c8323)) (q (w 0x1c720d6c24b0e39 0x27c38e41b184a2 0x6e60fc871c813f 0x1c7204ac0950e39) (w 0x161c38e409b8136 0x71e2c6871c8383 0x1c720eac58b0e39 0x76c38e410b8216)))) (q (q (q (w 0x76e0ee871c83b3 0x1c72086c10d0e39 0x45c38e41138226 0x47e0f2811e822f) (w 0x1c720eec8990e39 0x250438e40198032 0x79e311871c83bf 0x1c720f4c9430e39)) (q (w 0x269c38e41f1928e 0x2fe05f871c83e7 0x1c720fac8970e39 0x273c38e41f993ce) (w 0x7f64e1871c83f7 0x1c720ffcaf30e39 0x2df438e420f9562 0x856553871c8423))) (q (q (w 0x1c7210dcaf50e39 0x1e6c38e421d96c6 0x8de4c3871c845b 0x1c72122cb590e39) (w 0x1fdc38e424b965e 0x94e1e2871c84a3 0x1c7212fcbad0e39 0x112c38e41a7834e)) (q (w 0x19e033871c84d7 0x1c72140c7f90e39 0x40438e40d981b2 0xa0e327871c8203) (w 0x1c72127c24f0e39 0xa3438e4285907a 0x2ae055871c850f 0x1c72144c1e506cd)))))))) (q (q (q (q (q (q (w 0x170438e428d88d2 0x8be117871c8537 0x1c7214ec4dd0e39 0x79401042a985ba) (w 0xad62b6871c8043 0x1c7215bc3610e39 0x174438e42cb8bfa 0xb76304871c85ab)) (q (w 0x1c72170c4630e39 0x3a438e42e38d5a 0xb9e297871c81d3 0x1c72175c6350e39) (w 0x194438e41118222 0xc06332871c85e7 0x1c72189c6570e39 0x174c38e43278c96))) (q (q (w 0xcae362871c8653 0x1c72196c6c70e39 0x35438e43338dae 0xe60f2803881ab) (w 0xfea0f2c1d31569 0x97431f43438816 0xaca12dc61104b6 0xef42cd822101de)) (q (w 0x10b2077c4070bee 0x1a9c077841f025e 0x17dc20389230dca 0x37a077c221077a) (w 0x2c041c440df87ce 0x15544da412f8576 0x1b6c32c8823040e 0xaf450f42078dce)))) (q (q (q (w 0x1b212ec10b0012 0x7c40d8815d045e 0x17c14b81b90052 0x184c36e406d822e) (w 0x57612382250b5a 0x8be0e982210415 0xd5e29087190321 0x81e0948599040d)) (q (w 0xd8640187bf0bc1 0x2a609380a90415 0x49e0b882fb02d5 0x16ea17dc3c31735) (w 0xd9e2be84c70cf2 0xdce30184cd0b7d 0x96a196c32d05cd 0x101c0af437b814a))) (q (q (w 0x11840cb802882bf 0x42304029822a 0x15cc01483750a0a 0xcc3ac40298b12) (w 0xa40cbc775022b 0xae4420800906d2 0x131426082ff05e2 0x2bec3c483d705f2)) (q (w 0x27c06840298526 0xda401482cf008e 0xa4c17882f9095e 0xdf657d878907ae) (w 0xa4c18e819508c1 0xdac01483050b12 0x15442eb431d8ae6 0x7be44081ef0e5a))))) (q (q (q (q (w 0x8ba1c0c2470e59 0x1c343b4812912ee 0x7bc1c082470eae 0x187c32c80890432) (w 0x16b436e878f0dce 0x15dc2b486bb0f3a 0x13f43ba897b06d2 0xc741f0802109be)) (q (w 0xb3c376804706fa 0x13042578029060a 0xbe41788481098a 0xf5c14985890c16) (w 0x1e241b4836b0ae6 0x13143ba402195f6 0x11e18a84148053 0x8402380290071))) (q (q (w 0xc5c28241ef86d6 0xab43e2810913fe 0xdac2b982930b12 0x11a0f7c1ef0042) (w 0x14aa156c02106d6 0xb3e3ab876f12f6 0xc5e12384070c2d 0x1e742fb85ad0dba)) (q (w 0x120425787770d76 0xab41f080390112 0x19a201cc1ef06d2 0x15cc1eb82930b12) (w 0x8457d878906d6 0xbd414886b883df 0x13140cb42918ae6 0xf5c14980390522)))) (q (q (q (w 0xdac010878906d2 0x11a01cc1ef15f6 0x3343ba87590066 0x7bc01c81ff013e) (w 0x861b583690042 0xc541ac81150491 0x33618b87568073 0xef418b8b9b0edd)) (q (w 0x3343ce85ad0dba 0xe417882b91296 0x1e742d686dd07e6 0x16404483d70d76) (w 0x65e2578aea8073 0xbc44a583e3008d 0x2dc15e814f0752 0x25ea023c05907ae))) (q (q (w 0x132c01c87590066 0xc541ac4039808e 0x1324113860b0492 0x65c56081df0072) (w 0x68457d800900b2 0x84192858907ae 0xcbc1ac40398526 0x7be0108325062a)) (q (w 0x1640f7802905e9 0x68457d80090072 0xa4c010858907ae 0x7bc01482f883df) (w 0x2bec00480590072 0xf5c2c481a10526 0x290c17c40298042 0x1dd43e380288073)))))) (q (q (q (q (q (w 0x7fe1f285ae83df 0x130417a8049155d 0xa4c1eb80590052 0x3342498aba8093) (w 0x7fc1de87050ea2 0x124395879d0d76 0x65c17a840d057a 0x2b040448059060a)) (q (w 0xc9418a833f07e6 0x684260803906a6 0x7bc0148afb0b12 0xa4c1eb802103be) (w 0xf5c01081a10012 0xbba010c58915f6 0x1c2014c30506a6 0x2d02014c02906aa))) (q (q (w 0x23bc1cb40398286 0x142c15785ed1046 0x845394049883e 0x2b3456b40718e12) (w 0xd3440940cd816e 0xb941918a188287 0x77e2a88b4a832f 0x1f22028c4a900a1)) (q (w 0x9da0f7ca4f0fe6 0x27742f441318262 0x42c0dc4227927a 0xa460da82628493) (w 0x9fc0f9844703cd 0xb2a0f3c78b0f7e 0x7ce25886771136 0xaca149c4070d15)))) (q (q (q (w 0xc0c20842ad8b2a 0xd8436e42af85fe 0x6b406f821a8567 0x9440e382150012) (w 0x105206fc09f0076 0x2a241f185b70a4e 0x2dc068803f058a 0xec18c83cd013e)) (q (w 0x5c4387403f84a2 0x70429381a282e3 0x10743c2847c835b 0x53a10ac3a90daa) (w 0x53c43442c5854a 0xaf40018287054a 0x15d40d1428780b2 0xb8406f42bd8abe))) (q (q (w 0xb860c4873e8597 0xd1441442e58b2a 0x10040c983f50412 0x1e3c3df874d005a) (w 0x16b437286a70dba 0x6fc0dd85f70b2a 0x164165822312b2 0x1c3c3ac82e507a2)) (q (w 0x24584876a8327 0x2314172805f00b2 0x16b437386370326 0x165402685f70eb2) (w 0xa820c9c70f0446 0x117c27a801d01be 0x10f42d188010f0e 0x1204374893b03aa))))) (q (q (q (w 0x2200ec4a50ee2 0x5840c841bb9612 0x1c2400481d5012a 0x7402f80590376) (w 0x6ec4c0401d8e1e 0x64600e801b00b2 0x5841b882350435 0x10f42d188010012)) (q (w 0x644374893b03aa 0x64c240801d0036 0x762e7870f0eb2 0x129425480f30e3d) (w 0x6c400c80648323 0x1cbc05c81f911f2 0xf415b872e8327 0x14fa01ec193016e))) (q (q (w 0x2e415b81f904c2 0xf402f80590e5e 0x287a00ec759003a 0x27c16e80e909aa) (w 0x34414685230136 0x169c05c81f901e6 0x1d641e882d10b52 0x3a60d88110807b)) (q (w 0xf441ab88d305e1 0x7fc19f80b70166 0x1d342f883c3054e 0xb44291894d0252) (w 0x1c242d6843f0146 0x88c2ca809b00da 0x8dc20385f70e1e 0x223))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1351764),(3,1139511319159767112),(5,65804493423953155210454239032178163716),(6,89464347826474012186419205),(7,761165517469425716),(8,54504919585414888494128214616442478662),(12,103363288014900),(14,6198723070642956714036),(15,2040039),(16,15369674953),(17,65289927318511755197464628),(18,604184865318429938479321612437),(20,72846340902935088521052295),(22,1974361),(23,10846928735012546469897),(24,465555461777269711263840507267469782843399),(25,139102516093015),(26,32704555892359305478837133813617573845330842501124),(27,66527433515093),(28,74357830281905344559308935),(29,118211795779636),(30,60755274700645606034686004),(31,118211795279924),(32,141300465705012),(34,255046175978743030759926603796),(35,8154429271610985316487),(36,1022574139930835330277690761295),(40,732897075956465328004574527495),(41,222852783929084819268595425286),(51,1040432130579152948),(52,186922815889428),(54,1031434825519636532),(55,64682143580393823925895228),(56,1035945023558852713),(57,126457259958377),(58,609131789255329249003517419593),(59,14966702223),(60,2109620690476250231845592720810020),(61,16711868540),(62,12483518613),(63,98417364869254),(64,1040449723704950919),(65,1540279456911499319),(66,109959283810345),(67,1121499673254854708),(72,74357793388417197140197542),(74,10000425012),(76,16107765841),(77,10000310324),(79,14295408692),(80,111225898279992691584786471),(83,1787976884513071108),(84,93696104703966975552200711),(85,136904768675892),(87,1585337445162647640),(90,111225898334040836526612528),(94,38690238400125354419871824),(95,963868736682508340),(97,16979599447),(99,1121506819476586545),(102,9076779987745552089223),(105,77380587606847829990662357),(106,1099004215106576436),(107,7261379967809664439706084396597321),(108,1153060607592923188),(111,968391026866683956),(112,1153058408100069428),(113,13134644792563942072388),(115,623997043918600359050280083656),(116,11610923060),(117,1139543212245459132),(119,4612231001814746964008),(120,8560329707622524969126),(121,824225259779063860),(127,11363649243757330972677),(128,1139543212245196852),(129,106390195001527578353393743),(130,95119098552372),(133,92919806599220),(134,125905424130100),(136,180358621595246797885150682588200919245666402848661556),(137,125905692565556),(138,139102583955577),(139,125905155432500),(140,563016479713722423),(141,16980295809),(142,69823436044559212631703684),(143,1026915284114505781),(145,8782575543664582236356120462827556),(147,70126183859674299409703076),(150,108203030288100962167349295),(151,8523368657784785150148),(152,1153024870915113133),(154,792729753027379335),(159,1585337443753328713),(160,1098981675117879348),(161,871548477895330358530807603273),(162,8892402627247341117606),(163,609136625549358428175966994566),(164,2596457948433190047622982569066516),(167,7969961827575354916999),(169,626471413245770012429454573768),(170,5132053817309384844321836588662952),(171,633901773896676373714496520399),(172,1121500773102043188),(174,2596457950851595102702843273224228),(175,316950433490470861953019904056),(176,12013690932),(178,1107986125325435030),(179,14020102025498623442989),(184,1044931881580167208),(185,139104395952301),(187,1040449725718405255),(190,2089306092919866334079714331009046),(191,732891937579010106412285345828),(192,8486529153998753538089),(193,4722929481207282860085),(194,6241837141),(196,563016481794490441),(197,2535581006341135292619928378064964),(198,139104933036245),(199,1098981675118133300),(200,7379242622766717239337),(202,1745061),(203,4787225613019065034864830428250252),(206,999917878961823879),(207,2109598406346506581414622848909320),(208,9002984002601856082053),(209,1098981675118002228),(210,114852675792873177366437948),(211,3002106142924628551719135365234740),(212,9445818463007429484711),(213,860288146155643045),(214,139100167503924),(216,12684992564),(220,103365100077108),(221,1040449724912550020),(224,16980549684),(227,16443416628),(232,92362802389045),(234,16443547700),(235,567608270036801927830922425464164473708550),(236,12282388532),(237,12550823988),(238,1098981675453677620),(239,1032480683002474829162308083757),(242,11363577188362517667893),(243,69291202203601757932041459461777858612),(244,124807187562548),(247,36573843362456871457030164),(248,124805576818740),(249,1040457419548074036),(250,1031417233333706804),(251,7969939278236706873463),(252,968378385771446324),(253,139100503048244),(254,1098981675453546548),(255,38690090871209310772920376),(256,8560329705974398378119),(257,34714655894244824632004290148389011606706175033388),(259,933438225492831272879184601129),(262,2089306092920198452038083394478102),(263,1031427680103465012),(264,1121499673254731828),(265,104465886920854),(266,633901772642167156367584051252),(270,140754200223796),(275,5192923331761572853442764531343492),(277,1139547611097374889),(278,10000318516),(279,93696215663654594907783190),(280,968374536339767428),(281,4722911470107308261429),(283,968391031362986036),(288,1711438235534327867),(290,959382182840803380),(292,846769648611401780),(293,1031424931324395572),(295,1139536062601035828),(296,120960709206068),(297,2596457950851595089192046538858548),(299,4722875446258225979414),(301,2324537475457372700676),(302,315819923882043616882527711180745824337972),(303,135802303840308),(307,131956362322124),(309,1031434826928947252),(312,1080990369707925609),(317,841827035254919529229482885126),(320,1031427681043161140),(321,70126147101307335890772020),(322,117110606282804),(323,5131984484808429044155818232045620),(324,623949588340692603045119696932),(325,30225949719762040749342724),(326,125906900672564),(327,9335025395928628043977),(328,131404458836150),(329,16913170525),(333,1121531563320090676),(334,1044962119425269812),(340,574474002144062851230515363892),(342,13872528070708245749813),(343,14832795855),(344,9445818460808271995045),(345,933434598162037659675272847380),(346,1121514518205505588),(350,124807187431476),(351,8560329705973458854023),(354,4624924244717137297069587246932100),(356,51180470761051022679028470000407453737),(359,9298239994716249596008),(361,2089338279360887753965761592606728),(362,103365099954228),(363,16783369646371238462501565343279161364),(365,136905372639433),(366,1107994922022248500),(368,900788653071974504),(369,117110270623796),(370,900788653071859767),(371,136903694671924),(372,609136927743874817037295599753),(373,8855464076709060223028),(377,139104395599924),(379,1121531563320582360),(381,38690090871220856718852181),(382,67797889734451239559050673114783031372),(384,1107986125190889524),(388,1585337443887546445),(390,14020102025499227299909),(391,33853944789817235360546820),(392,13134550210374026240036),(393,77380587593326033307500596),(395,15385161086949304737812),(400,1071983720276877513),(403,136901815328820),(404,968384432145850420),(405,125907571646516),(406,16711606324),(409,1139547611030290484),(411,93091752470119403814682630),(414,767558491468895913001538101270),(417,316950433453500796119059701780),(420,12987084350772141006925),(421,16911933493),(432,1032469801304868081667202785300),(435,9187509991782435070116),(438,139104396026033),(441,136905372663977),(443,8892393620049025999012),(445,2324537475457708244996),(449,544758907139085354416674603140),(450,125359158239381),(456,1153058408100339881),(458,12685000756),(460,1139544862318362798),(461,9335088446322739454057),(462,633901773564598946642567602352),(468,999917878962077846),(471,1040453574143418566),(490,131954818097257),(495,63145266700818386177054173048037105734),(500,9076770979995937456278),(510,38690090871215907842728016),(516,70126220901794977823129734),(521,16913244372),(523,3088737),(526,1827021),(530,4501419935184466706452),(531,136905372770487),(540,8523368657784918950023),(544,118209782268051),(545,9002984002601855557765),(546,990910679572619397),(550,131957436039359),(553,571997214891525551190487408772),(554,37783396398411947834802231),(556,14362288247),(563,1080990367828877417),(565,90717830316119),(567,140754200207543),(570,117111478468741),(574,1153060609606778932),(578,140754200363221),(580,5030631864864080937448332884230327),(584,139104664338552),(586,114852565058374885496553518),(587,13872496543863264813144),(620,42540326499458052055446463126814720168),(625,1040449725517078711),(631,33853944789819433645621292),(632,16980582615),(635,837765749301084295),(646,4612240023311276949550),(648,108203030288100962368938063),(651,77380587633869974691758132),(654,13872496535615249514537),(659,16980090932),(667,4722780862419714064439),(673,633898146602654646517913485486),(674,8322211925),(675,1026930674324136021),(684,13135117733751096377397),(731,135802303709236),(742,1040457422434017446),(750,9335137994714465665188),(758,3383639),(760,7646760605861822754115296570949654),(770,1040453574143320214),(771,1153060606586691772),(774,218254266122244),(775,14295572532),(777,1032480683002335199981673553956),(780,2596457942085776020266374077382676),(782,77380476912845098375856282),(783,3547445),(784,140750106255527),(788,17531453724441157293981700),(789,12101532535098123517993),(790,107601666525879120920616996),(793,1121522215793647785),(795,3547433),(796,37480832969667857997201452),(798,217707194990636),(800,224854020571180),(801,33853944789827131569438764),(804,933434598162037657476048125972),(812,3547447),(813,107598382910852910686052425),(816,38690238400125904175628348),(817,1108003718115508390),(822,1540297598853357623),(824,2454463747326441687233791936340006),(825,3481929),(826,3514697),(829,77380587593325485431103688),(832,117106310848599),(834,126035239624306298746077244),(835,16980295892),(842,13872528070709319753801),(843,3481959),(845,7221300422609028972431230869250068),(846,1040450275608510599),(851,3514721),(852,1040435979809603759),(855,4722929481207283056693),(857,3121529),(858,118207634620548),(861,126458199482487),(862,16712114228),(863,136353804632183),(865,16711024712),(871,3481969),(872,14967087310),(874,1130522268155822230),(879,316950433453500798318284529724),(880,8855473075661977608277),(884,1026930674324283433),(893,16644964481),(894,11363739317949035880468),(896,118209782145156),(899,1026930677478531177),(900,1035953269896061033),(908,999917878962077875),(913,122060220833975),(917,16912490617),(921,9187577545777181286569),(925,972895180478136453),(942,1121530463808848055),(950,1121506819946389668),(953,138551887888465),(956,116561655308377),(957,12618036868861838114889),(958,12618036865563303231567),(959,117661972242521),(962,122610379292876),(965,3416421),(967,3416445),(971,1139543212379906212),(972,31133234447846165530722324),(975,1080989266169765993),(979,8486470664937690030214),(981,12544200349672429223955),(986,64987179143083960426365063),(988,36572293687334791633207316),(991,3416405),(992,38689094629933540920934420),(993,1855534729697886288),(995,16712081609),(996,11363739315200122454036),(1003,12483698857),(1005,16712130646),(1006,9445872508951536042172),(1008,1153060608666992819),(1009,9999908916),(1011,3320765255823988736044),(1012,2596457950851226113775976678096916),(1015,968384434159108228),(1018,38690090736080978637520916),(1021,1035927981732978822),(1023,8560262140434176327816),(1024,9076843046387410083975),(1029,125355600846953),(1032,100617327526020),(1034,1121531562515169449),(1035,38689020824941197970145300),(1036,3514709),(1037,1085495064887853192),(1039,3449209),(1040,13872528070708245758007),(1041,3383655),(1042,116010759012502),(1047,103366958029716727928602697),(1048,14429642884),(1056,14295408774),(1057,9002984003701568995476),(1059,844313797031088026777872433212),(1060,13422501973),(1061,8458081755155462143760583826513961),(1070,1153058409174204585),(1072,2596457949944015240230941063872534),(1073,38690238463176298958815292),(1075,11363464596172743024676),(1079,93696104730989123407880230),(1083,1531272257522516021),(1087,8855464076159572877366),(1088,38690090808141321588875284),(1090,1585337445162664024),(1091,102762421323925919114084425),(1094,7708157487304587147752997806112788),(1102,99136086568917154765545480),(1105,999917328266281095),(1115,118211795378312),(1124,1585389672971599960),(1133,15385161086951250919477),(1141,11437445230550093045801),(1142,136904768676053),(1145,12544348968460132958228),(1148,12819292332),(1150,972895730301067411),(1152,107599010140683813456879657),(1158,124825428261900238379884582),(1163,1153058410315055156),(1167,3481957),(1172,162184005533772),(1173,125357748035653),(1177,77380587633871624093409445),(1180,100063678767145),(1181,1035937873579024425),(1186,99139185693987379016704008),(1189,139103053717710),(1193,136904834842696),(1195,999917878961954963),(1202,13208332683068834390054),(1204,1080980464439009321),(1205,16980091054),(1208,126451958226985),(1209,16643973207),(1210,1080973869852729385),(1214,1035953272043544681),(1215,125355601207437),(1221,8855464076159304409142),(1222,125357748330601),(1223,1080989268317249641),(1224,1753183),(1227,348491185633614272747359012979740235178194),(1244,38690090871215908111188048),(1246,14020102025497213894715),(1247,8523395679932775022793),(1254,36573991003988746660413476),(1257,126459139006569),(1259,17247993968),(1260,77380587606845629893542076),(1268,76171329628733088586154132),(1269,545000433681940553),(1273,7969961829224622252167),(1274,93091014604860055328464916),(1275,1040453574143418569),(1277,12214804599),(1278,72846304000439192561197192),(1279,132505782591689),(1280,604183655912936430039030988932),(1282,9445872508951535780027),(1288,16174760113),(1295,574473094970082794893887996036),(1296,72544109439018734414512264),(1298,574473094970082798742581878982),(1301,8523395679932774531204),(1303,131957436063918),(1304,107599010100150317097787465),(1305,1067478469435760772),(1310,140754200461527),(1314,9445872513900143747292),(1318,316948316837138247342294188054),(1319,13872496536165005320245),(1322,4612231011163213332533),(1331,13577380161132188991536),(1337,1035937876733272169),(1338,316948316837138247342294212630),(1341,127005875339414),(1348,9076770979996407218326),(1355,136904567349449),(1358,12544240884268099248148),(1361,9003002018649834406021),(1366,93091014622876103441031209),(1367,132504641413286),(1369,8781695141208057897161),(1371,38689463564815014306545672),(1379,9076770979996205965462),(1380,1121518367436087446),(1382,74357166136060049157144726),(1383,9076779987745552089238),(1384,9002984002601856114836),(1387,9076798002144061571207),(1388,999917878962151559),(1391,9076770979996205637767),(1395,1085495064887869575),(1396,15436030071),(1398,1130525566757953671),(1403,13872496534515737878569),(1404,136346421878869),(1410,9076798003793396162695),(1412,127008023060627),(1419,140754200477909),(1424,118760477474949),(1425,972895729294057607),(1427,136904768659639),(1429,136904567234743),(1430,9335178535360133562461),(1434,131957436039345),(1437,1040435979809603750),(1442,1121532111197077651),(1443,114852675792889671047356461),(1444,1585337443887546441),(1469,141299526451350),(1478,120960574890117),(1479,1022421581635739802),(1481,963883583378350217),(1484,9076901588234025877654),(1493,118210252169382),(1495,1035941177416278183),(1506,972894627567829125),(1507,968384432145875092),(1508,9076798001593164652694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d64b480b50e85 0x2d41e1835103fd 0x1b8c367870f0ee2 0x44205ac5f70b5a) (w 0x1c2405a80b7029a 0x26c11b806d080e 0x1cbc2ca870f0446 0x4463ac801d007a)) (q (w 0x11540a6c3c30e99 0x8dc20381110832 0x7401e872f0446 0x1d64418870f0eb2) (w 0x51c20481f08223 0x2d20a3c2bb0b46 0x101c0a38481096a 0x2404d823700da))) (q (q (w 0x165405980b70222 0x7401e872f0446 0x342036c70f0eb2 0x11541e183d10fc6) (w 0x101c3f783a90832 0x1b4068809b012a 0xf4401e872f0446 0x7600e870f0eb2)) (q (w 0x15242c888f30e89 0x1a8c3df881f0b56 0x64201ec5f70d42 0x15242d585af0446) (w 0x1a8c3df881f06f2 0xd04321406d8d42 0x10b41858143153a 0x1f8c03684308167)))) (q (q (q (w 0x2242fb870f0832 0x27c203801d0ef2 0x1b743df88f2816b 0x2ba41d885ab06b6) (w 0x7642d382dd0102 0x20605b80890bee 0x9ec2a483411371 0x17dc36e87bf06f2)) (q (w 0x4444fd85aa8223 0x17dc3ac802b0102 0x20438f84070112 0x1de43ac8191045a) (w 0x108c13d4081813e 0xd7c015873f0166 0x1b4004818706f2 0x1efc1bc854f0bb2))) (q (q (w 0x1fa441086dd0f1e 0x22404085f70446 0x101c3bc80950136 0x1c3c05a87e3013e) (w 0x1c8c397406d803a 0xf341b489e907c6 0x173c3a681c704a2 0xa7c38382e08103)) (q (w 0x165401d803f01be 0x1cfa040c0810e9a 0x165411181ff069e 0x10041e185f70e1e) (w 0x1540cf40b38102 0xb844958549069e 0xa3439f84010786 0x64439780b903f2))))) (q (q (q (q (w 0x7403680810166 0x85200ec70f0eb2 0x2e40fc80cb04da 0x70429381fd05ba) (w 0x1ddc3ac806d8b4e 0x18aa040c375003a 0x1cfc372867504fe 0x1cbc11185b10ec6)) (q (w 0xf0c387808113f6 0x1a9c201842c8103 0xc044fd85ab0dca 0x1d641e184190742) (w 0x2ce04c85a90df6 0xff205ac8f903f1 0x44c05a811193f6 0x2642d486fb0786))) (q (q (w 0x10b427f8b2c816b 0x1a9c1d884190166 0x136c37282c70872 0x942b885770b56) (w 0x7a412f818f13f6 0x2405b80b503ba 0x149c0e0809b012a 0x1ddc04083c306ea)) (q (w 0x16a437d8759003a 0x7ec08840258132 0x16a437d8099004a 0x9600e87770786) (w 0x54c18a829109b1 0xc4c4ec827700da 0x180417984f3140a 0x16a43ac8081004a)))) (q (q (q (w 0x743bb85270382 0x5840d6402586ea 0x45c16a4081812a 0xf3401f80228167) (w 0x149c3a68023813e 0x2d600e87770eb2 0x12943b880eb1015 0x2732088c5270e1e)) (q (w 0x1cbc3b1876b0446 0x3d42b885e909be 0x51400482d50282 0x18840d981b51146) (w 0x93c15782630da2 0xbcc075831304ee 0x2040e0870f0c02 0xf0c293802300da))) (q (q (w 0x1a9c20180ae822f 0x1bec3b885ab0dca 0x1b44fd8111022e 0xf0c29380230b52) (w 0x25d40aa893a8223 0x44401284810dd2 0x8c0e0870f016a 0x1d6400e87770a4e)) (q (w 0x16541bc8720803b 0xa0c4c740238a92 0x207c01185ab0902 0x10dc35086a30f7e) (w 0x10c2012c7790132 0x9c420c814d007a 0x1fbc13584530752 0xf606880890c1e)))))) (q (q (q (q (q (w 0x26e423381f3131d 0x1efc01280230362 0x1de404c84370d42 0x26c060803c8047) (w 0x9603183d10652 0x133c40d826b04b9 0xf619483d100c6 0x1d8c3a688870e7d)) (q (w 0x130c20388470dbe 0x92440d823b0902 0x183c3bc809b0216 0x94c3b140b58bee) (w 0x1cfc20385f70e9a 0x12dc2618ae90223 0x183c3ac803d1036 0xc044fd4117803a))) (q (q (w 0x41408681110b1e 0x183c01e80b5022e 0x2f2205ac01d0eb2 0x85406581ad0b6e) (w 0x10bc16c8419054e 0x79c1a7866f0d42 0x1cfc4c688311256 0xf43bc87630e9a)) (q (w 0x183c08086010a4e 0x2b3a080c10b0eee 0x3042b2856f0b92 0x36606c847d0196) (w 0x6bc2b881db0a2d 0xfcc0808169031e 0x149c300827701b2 0x1d6405a87770382)))) (q (q (q (w 0x2205ac01d039e 0x24ac55b41018102 0x1de43a6873f131a 0x4140fa8008820b) (w 0xf406481010e56 0x17402b804d0c1e 0xf605a801d0eb2 0xfcc149860101b1)) (q (w 0x743078759007a 0x2d6201874c807b 0x2d206cc4030e61 0x1ad45e341018c1e) (w 0x10741d441058492 0x30400487ef050e 0x183c1e881050136 0x8a040c0810a4e))) (q (q (w 0x16a437d80238112 0x263c4dc40c18c1e 0x2644fd80c1041e 0x4042d486fb00da) (w 0x183c04087790a4e 0x2ba405c806680db 0x263c170406793f6 0x83c14080228103)) (q (w 0x119c17040238c1e 0x20401181b103e6 0x1ddc2d481010df6 0x1d8a011c06700da) (w 0x943b8814d034e 0x19c011806304d6 0x1bec080806d0eee 0x16a400e860f007a))))) (q (q (q (q (w 0xad43ba401d8eb2 0x1d3403a87628047 0x1dd430783d30b3e 0x1d6400e80230e7e) (w 0x167c40a40238ee2 0x74011877507a6 0x13c43ba40238eb2 0x1d6400e80230eee)) (q (w 0x1dd42cf829a8047 0x8e00e87590046 0x37a00ec01d0ee9 0x9fc03c4025807e) (w 0x1f0201ec4a10782 0xfe149874d1092 0x662033c1db0471 0x1ac033817b0226))) (q (q (w 0x10741f683eb036e 0x137c02184290a36 0x2b7c1d68ac70756 0x1ae2a7835b0baa) (w 0x21c068857705d1 0x2ac2cf83d3003e 0x1a843c7806a80db 0x2641498433007e)) (q (w 0x6dc06a817a807f 0x3742bb80670086 0x67457683a90a36 0x106456c8b0515ae) (w 0x1af42cf8a97007e 0x17cc2788777003e 0x9b413a83d3004a 0x2405b806d0112)))) (q (q (q (w 0x8741398603064e 0xfa420e82c4807f 0xfc26b87ef0752 0x9cc1938009016e) (w 0x2ac2cf83d3004a 0x9610e8603003e 0xe9420e826705e1 0x1c641f88196807f)) (q (w 0x14044bf80db007e 0x15c42bb81db09ae 0x2cc16a801900da 0x1400f80ab0422) (w 0xec209809b01d2 0x87430184f10082 0x874012827307a6 0x163ac8023003a))) (q (q (w 0x1d3200cc1c30269 0x15c40d1401d806e 0xa4c0d340238aba 0x14da012c7430e8e) (w 0xdc175898b0526 0x1dfc2c9802506ba 0x88c08c40258726 0x18b41c7403b8e4a)) (q (w 0x69c36e83f30f16 0xfe2c983bd092e 0x6e400285450001 0x10e2fc85368083) (w 0x19e0c2835d076a 0x143b8872f0002 0x1dd2035c0410372 0x1ae03581d9010e))))))) (q (q (q (q (q (q (w 0x7f414281d50049 0x1ac395800503b2 0xea036c0410b9e 0x1c3c3cf8577007e) (w 0x940e3860f050a 0x1ac39581b901ea 0x10403687710b9e 0x12942354025800a)) (q (w 0x1dc4012820f0e1e 0x960dc800500d6 0x1dd401dc5470001 0x40dc403f83aa) (w 0x2fc01c817a8083 0x83c089848114e6 0xf742a3803701a2 0xe4c02083750eea))) (q (q (w 0x6e415e85b7000a 0x68a01cc1db004a 0x140dc8039007e 0x12044008a728073) (w 0x83c0328041006e 0x6c15e85b7000a 0x1401d81b90072 0x1daa00dc7750372)) (q (w 0x4056835d041a 0xecc13b82590e5e 0x76c38789171422 0xa6c19686030d86) (w 0x1400d801f010e 0x9429181b90b6e 0x1cac0568a748037 0x1dd43978001030a)))) (q (q (q (w 0x25cc0dc83931322 0x9400d87c7000a 0x3cc3ba40398b9e 0xb4429180390077) (w 0xb4012801b0f8e 0x9143a64039804a 0x98c3108aaf044e 0x6b413b857703b6)) (q (w 0x70430082f303f6 0x6c01c87770a8a 0x940dc8023000a 0x17b41a787c28037) (w 0x36402187708047 0xed41ae83750e3e 0x176c0818494804b 0x12944dc4039880e))) (q (q (w 0xd443ba85f9077a 0x101c00283930d7e 0x38438785270eee 0xda01fc74d0c1e) (w 0x29c5264041894a 0x1a400a863d083e 0x1714286859b09ce 0x218c33087bf0d0a)) (q (w 0x1cbc05783510d42 0xd741da84010bf2 0x1ddc11d8005007e 0x6c1ca819b0a4e) (w 0x10e29b872e807f 0x1cbc20380ad10c1 0x141c98991077a 0x149c39587770476))))) (q (q (q (q (w 0x141c986bf0036 0x183c07040658eea 0x1d34011808280d7 0x26441dd84070e5e) (w 0x1b0c03580238726 0x1ddc002803f00ca 0x6c139801b0a4e 0x56406282e6807f)) (q (w 0x6c01f81b111f2 0xb44079401b8eea 0xbac14e852312fa 0x14125801d0902) (w 0x12a4079401d807e 0x1c3c3a680370082 0xfc002801b003a 0x6c0ca82e28037))) (q (q (w 0xf6c173401b807e 0x1d34033872e803b 0xf6c1998777003a 0x6c291809f000a) (w 0x1dd4370874c803b 0x6c04f8523003a 0xea00ec00508ca 0x1b0c3ba403b8d86)) (q (w 0x124c01b403f85a2 0x743878005007e 0x7600d809f0e9a 0x3a020c7e30035) (w 0x14020803f13a6 0xfe00e832b08ca 0x12032c48b006d 0x120c3b1400f801e)))) (q (q (q (w 0xfc00e832b001e 0x3e00d809f0e9a 0x9200ec6a1015d 0x148c06582e70046) (w 0x1514007801b013e 0x20ba011c0050082 0x1a434185ed0842 0xed41ae801b0112)) (q (w 0x8c36180050082 0x1dd403980368047 0x3c0208465004b 0x1d6a007c023000a) (w 0x206c0b7810d027a 0x8e02b800f039e 0x8c23382a9131d 0x127425480090e1e))) (q (q (w 0x25404f809b05a2 0x72011c4810036 0x22420188f30f7e 0x17d41dc835d0036) (w 0x763b880050a8a 0x2aba01fc00f0ed5 0x24e42d74041827a 0x1a42fb87bf0dba)) (q (w 0x1c3c1dc85930a8a 0xec00d80890082 0x7401f80050a46 0x15c387403f8046) (w 0x1c7c2fb85368083 0x6c04f803f01b2 0xec1dc854506ba 0x14011801d0a46)))))) (q (q (q (q (q (w 0x6c04a809b0012 0x1d340028af90eea 0x1daa002c01b013e 0x160078005003e) (w 0x74c38781d102f9 0x35c274865a801f 0x109c20d8763090e 0x208c3618771105e)) (q (w 0x1df43978689123e 0x1a0c2f6801f0ed6 0xed41ae800510ee 0x1cfc24682028037) (w 0x90427087631656 0x6c2fc81670bb6 0x208c37b876b0e5e 0xed443b86831032))) (q (q (w 0x1400f82470816 0xd74021401b86ba 0x100400d83b5040a 0x24c3cc401d8bf2) (w 0x7c3b58005015a 0x6c200801d0d86 0x91c04981488037 0x1c3c0638a66803b)) (q (w 0x1bd407a80fb0d9e 0x17e412385db003a 0x1d8c27084830802 0x1b0c00f80050ed6) (w 0x6c3ac873f152e 0x17e41a686ae803b 0x8e00e83c1000a 0x1c3c3b180fb0079)))) (q (q (q (w 0x143b8837305ee 0x6c3ac859f07a6 0x6e0118401003a 0x6c2a2807b0eb1) (w 0xeec056800e8037 0x1d64002873f001f 0x7600f876b00f6 0xa8a011c9970bcd)) (q (w 0x724098403b8e76 0x13da01ec5e50a06 0x954126896b023e 0x274420803d0bd2) (w 0x8c207803b071a 0x1244002822b10ba 0x11bc1ec807b0b52 0x6342b485650bfe))) (q (q (w 0x74397403b8eee 0x1ddc2ff846f0076 0x17fc237872e803b 0xb244a9403b8eee) (w 0xcfc21986ab0c3e 0x16415c899105e2 0x30c0028b450012 0xb440d084850eb2)) (q (w 0xfcc069828f060a 0x15a416d80210046 0x12441ec818d0aca 0x1c3c01d807b0b52) (w 0x1ddc2ff801d0722 0x194c3c58558807b 0xbb406880a30416 0x7c01e8279070a))))) (q (q (q (q (w 0x8401184850b1e 0x6342b2856905b6 0x1ec2d4849107b2 0x4a400281d103a6) (w 0x741c8870f0076 0x7c3b587770bfe 0x8e00d874c803b 0x154169401d803a)) (q (w 0x8438f403b8252 0xec3b1403d8e4a 0x1cbc38781d1097e 0x180c3ae8373090a) (w 0x1dac00286c30ee2 0x8c2bf83d9003e 0x4a4056820a8077 0x165c00281d303a2))) (q (q (w 0x1c3c32a801f0ed6 0xeec2108884807f 0x8c397846f0be6 0x72409340438076) (w 0xa6422d850502ea 0x131c40a83670ace 0x1cfc0218205007e 0x742e7801f0042)) (q (w 0x8c2bf83d90002 0x1a9401d85230036 0x91c2fc85da80ab 0x1bd4002838707e6) (w 0x1543b1801d09c2 0xec011857f07b2 0xeec0c540598ad2 0x10ec00e805904f2)))) (q (q (q (w 0xec02a87630906 0x16600f876b0556 0x19e12384070bb5 0x16458b806b8be6) (w 0x1d8c27086f5000a 0x7401d802300aa 0x1db413a839080b3 0x402c806d8e7e)) (q (w 0x11ba02cc01b0046 0x16401f872f00d6 0x1bd402a876309c2 0xec011801d000a) (w 0x4ac1868052807f 0x22742a7836506c6 0x1dec48682d90092 0x1e3c2f6834d0776))) (q (q (w 0x1a8434f85f31322 0xe4c397804308de 0xaac24786730b2e 0x24043b180210e7e) (w 0xfc48f8005003a 0x8c00f876b0076 0x1d8c010873f001e 0x1400e870f1202)) (q (w 0xec011801f0ed6 0x1092007c03f123e 0x1f5c11487e70b86 0x24123805702d2) (w 0xe1c044809d07e6 0x48407e8b45071a 0x28c4096844904f2 0x138407189650a22)))))))) (q (q (q (q (q (q (q (w 0x21742b487630876 0x4002801d162e 0xfc34b891f0036 0x1dac01d848d001e) (w 0x8c2bf83d9003e 0x10c2f982568087 0x2b401d801f0ed6 0x6c011800100da)) (q (w 0x24a40174043801e 0xaac16f80bd0142 0x38c4b2851104fa 0x1cfc1a683bb09c2) (w 0x1ccc24085f30ec6 0x1cbc593846f0c66 0xf6400f876b003a 0x19cc01d80230afe))) (q (q (w 0xfc3678697123e 0x3e021800f02a2 0xda417484431061 0x1a840e88316805f) (w 0x264203843302d2 0x1fbc20c82750112 0x2a2456480d115be 0x7400288310012)) (q (w 0x17cc1b4801b0002 0xbc45b8a3d0c06 0x15fc1ec87db11da 0x8c0078759003e) (w 0x2b4407384148037 0x173c04e81a11546 0x3c3ac8369003a 0x7c011857f07b2)))) (q (q (q (w 0x2b7c5bd872e803b 0x7441880090036 0xda4476802f116e 0x3c3ac87db147a) (w 0x7c011857f07b2 0x1dc40b98776801f 0x1b444f5818911f2 0x106439f80730426)) (q (w 0x1c8c4f98adf158e 0x1dd439781f70b4e 0xa200dc0b7001e 0xe64267840d070a) (w 0x5d408f8018803b 0x6c0044019800a 0x22dc004869d116e 0x1cf41e384348037))) (q (q (w 0x1b9435382e50ee6 0x8842ca872b0b5a 0x1c3c0e781688047 0x7bc3b780f501f6) (w 0x1cf43b083c713d6 0x91c44040298b2a 0x25f400280290bee 0x2a2420c87ef0eea)) (q (w 0x16142c48ad715be 0x6c45b800f0ab6 0x2dc06880890d3a 0xbe00787748053) (w 0xee2f382730bdd 0x1cfa01fc16d0e1d 0x1b943538435078e 0xe6437d80990b5a))))) (q (q (q (q (w 0x1f403881790046 0x114422b83f102da 0x3c18d8a33060a 0x10e00282210b2a) (w 0x12040388ae708cd 0x8c021803a8093 0x17c2021c049000a 0x16b4094820701da)) (q (w 0x13cc0b686fb0e1e 0xec519845108ae 0xb843bb40538b2a 0x3c021805300ab) (w 0x12400282210b2a 0x2b641d482a70ed6 0x34434e8aed033a 0xe1c00d802f016e))) (q (q (w 0xf1c5a440438052 0x16b437286a70e7e 0x14e00282210b2a 0x19ec52285650199) (w 0xa8c02985f30df6 0x14007841d0046 0x1a7400d80730832 0x10c0148387005e)) (q (w 0x96401686708047 0x18040ab85e50c3a 0x10ca029c2210b2a 0x1bec04c85ad082e) (w 0x15ac025812100a6 0xcec198839b0aca 0x1b4420a8ac70586 0x165434e800f083a)))) (q (q (q (w 0xfcc20c80050442 0x22dc05b83e301ba 0x6c01780290046 0x252c2ca80548047) (w 0x67456c80430092 0x1a7400d802f0046 0x8bc07f837a8047 0x1b9c32c861f10de)) (q (w 0x22042d681210486 0x7403b86fb0f6a 0xac0e9800f0032 0xea401080d10112) (w 0x22dc3f78a890b1e 0x660028221016e 0x137c13c80470075 0x643878181008a))) (q (q (w 0x2240e9876b0ec6 0x1b5400282210042 0x2dc06888b70fde 0x1cac1a588808033) (w 0x34400280890032 0x1dd401089d3016e 0x3c34e80290046 0x22dc004800f8036)) (q (w 0x7340cc401987a2 0x8e267870e803b 0x2ab2014c3d1029d 0xf5c0d0402b843e) (w 0x10e2ca822e8077 0x4ba022c58302a5 0x7c244404787a2 0x1262ca8670803f)))))) (q (q (q (q (q (w 0x1c3a025c7010239 0x72c38740538392 0x166083870e80af 0x1c3a035c1c30e1d) (w 0x12c4387406d839e 0x1d6264870e80e3 0x1c3a03bc4b70e1d 0x7143874079897a)) (q (w 0x18e031870e80f7 0x1c3a02ec05d0e1d 0x4cc387405b80b6 0x20609b870e80fb) (w 0x1c3a041c13d0e1d 0x42438740878276 0x256087870e8113 0x1c3a030c0610e1d))) (q (q (w 0x4e4387409982c6 0x2760b5870e8137 0x1c3a04fc1690e1d 0x5440a540a782de) (w 0x2b603680a68157 0xbd2059c08708f5 0x5c205ec3d100c6 0x187c43340bf8192)) (q (w 0x169405940c18dce 0x75c2ab80308167 0x174118403183da 0x2cec02c88f88187) (w 0x169c33140c5807e 0x15c03d817a818f 0x1ee04a809c80af 0x5c2064c041001d)))) (q (q (q (w 0x1745e240cb80c6 0xc591800e819b 0xda4064400f86d2 0x78406240c98006) (w 0x14c035811f02f6 0x1e404380a7007e 0x138c0438824818b 0x78402b40d38172)) (q (w 0x2eba02bc0c7014e 0x21c06140d5866a 0x85c0d780aa81af 0x2ae0f180bb0882) (w 0x2ee0b887fb007d 0x84c10c81ab014d 0x21c03b80a681b3 0x5c00a87c881b7))) (q (q (w 0x21c03880f0802f 0x36606c803e81bf 0x2e6204cc0990561 0xabc4ec8785059a) (w 0x86404d80870f4e 0x13e400e87e1063e 0x1b413b88f902e6 0x56a00ec0b90b4e)) (q (w 0xcdc0458629009e 0x27d40918243047a 0x3fc31b802b01f6 0x1472015c1d30c3e) (w 0xb5a027c2250566 0x19242d8854b0a92 0x89424f80930806 0x2b2070c3c301f6))))) (q (q (q (q (w 0x16e02d80230136 0x26e11080c1149d 0x32a060c2550261 0x1243dc898d01ea) (w 0x17408f40cb8442 0x32c09080a7013a 0x1f740758044813b 0x32e279839d008b)) (q (w 0x1b740a2898d0b61 0x25ac1b085150102 0x27412c82770476 0xdd404984030196) (w 0x8844fd8077005a 0x1b406080050e5e 0x17405f8a00813b 0x16141b483cd00c6))) (q (q (w 0x43a6879702e2 0x35a05fc07700da 0x2fc04e80db0082 0x3544ab409d80da) (w 0x33c061800911fa 0x7205fc04100ba 0x1f44b581650132 0x24ca00ec5a70172)) (q (w 0x15c42b188f904ca 0x7410c8bab013e 0x2e42d382d1017e 0x177200ec06d000e) (w 0xdfc11d876304f2 0x1b743df8361153a 0x1cfc0f78a4f01ea 0x266110802d00e6)))) (q (q (q (w 0x274c27981a90a85 0x29c0b880f503de 0x100c04c802300c6 0x1b4002802d0126) (w 0x18c01d8018814f 0x28c021401986d2 0x27c0048121019a 0x210a01dc3cd116e)) (q (w 0x2404b834f128a 0x19d401d804d00ba 0x293c37386e50cb2 0x32400c80730e7e) (w 0x43a68585079a 0x27400e872f014e 0x76002802d00da 0x127c57b802b0dcd))) (q (q (w 0x3dc12d402b844a 0x26c05280a90026 0x89413b823b0dfa 0x1439781d313f6) (w 0x196430f833d04b2 0x147409486e70092 0x1e5c010876b00e6 0x1d34015876306da)) (q (w 0x1cbc4fd82250002 0x8ec0f24013800a 0xfcc04980988057 0xdd402280eb0fba) (w 0x14112861f0056 0xac07087628057 0x143978a4f0dce 0x1cac08d801d0026))))))) (q (q (q (q (q (q (w 0xae2f985fb005a 0x1dac3b1836d0195 0xac2408493093e 0x74016801306ea) (w 0x17cc2fd872b0236 0xdb425580ca8027 0x276430385dc8057 0x13c324823b01ea)) (q (w 0x160c015876b0a3a 0x100c049876309e6 0x894016837501c2 0x1c8c33d8acc8057) (w 0xac3a68369079a 0x1c05c85a705a2 0x17cc002801d0026 0x1dc4395811b0bf6))) (q (q (w 0x17400440138bf6 0x1060f1803b8082 0x10e00985951371 0x11600980930685) (w 0x10043df878f1119 0x13627080668093 0x21c05c80d701b1 0x13e038843d0402)) (q (w 0x1e405e82970375 0x1762e680830576 0xa2a041c08d0f55 0x10c1a480f9069a) (w 0x3843fa837f0106 0x1b743df80930806 0x196405486e50d4e 0x4c25285b30dce)))) (q (q (q (w 0x10e2ca81d3044a 0x96c07c800d0f91 0x23ac19e8129014a 0x88c054861f0c6e) (w 0x3632c81d30b2a 0x1a142ed8015061d 0x56200878f0092 0xc2024c23f1379)) (q (w 0x22dc3f7403181f6 0x2e40318475075a 0x5c2041c3c906d2 0x1860308075012a) (w 0x236009824702bd 0x2ba41a680b51371 0x2563bc87710026 0x205c4fd804f1255))) (q (q (w 0x1d3405a80931372 0xd342d187790026 0x11fa04ac771012a 0x20942ba83b10672) (w 0x168c05c8087018e 0x25439f40978582 0x15c220803a812b 0x7204cc077010e)) (q (w 0x26e3bb801d8c02 0x2543bc8523008a 0x2240b840958e9a 0x26342d1804e8113) (w 0x13e04a80730e5e 0xf5425188db0135 0x1b7411080950e7e 0x1de4009804f055a))))) (q (q (q (q (w 0x2d4057404f8e9a 0x16cc37286a70026 0x1de4009804f044a 0x275c01540958ee2) (w 0x25429180450eee 0x1dc2015c779009e 0x1c422d40438086 0x2459a807a808b)) (q (w 0x80422084770582 0x169c21e80870166 0xcc4023407b80e2 0x12c30283e91642) (w 0xaec2d183d10172 0x1d404440479612 0x1aa403088108097 0xafc048826100d6))) (q (q (w 0x16940438079087a 0x10f42c4804480c3 0x21c0388476808b 0x10406c406b887a) (w 0x169403b80870432 0x1c601087608083 0x1d639f80210ec5 0x1aa038c0710e79)) (q (w 0xac3a6406b8b4a 0xac3ac4089805e 0x1d62015c02f0e9a 0x69416c40918132) (w 0xbf204ac347080a 0x164c277801107be 0x1b743c78037077e 0x19d436d88230bda)))) (q (q (q (w 0xbc00986950dca 0x4632086670556 0xefc00882470129 0x1b9433a86dd0f1e) (w 0xbc00984a90d2a 0x77c5a340118556 0x2563c7802f0026 0x18dc42583110061)) (q (w 0x1b743c586e70c3e 0x164c2d786db0bda 0xbc24f80fb0026 0xb1c02c80088133) (w 0xec029801f013e 0x110453d8575089a 0x34c04b80c71756 0xfa00fc0870172))) (q (q (w 0x10400080b10076 0xee3978077010e 0x5dc05e82950375 0x4fa020c0790576) (w 0x324420838b07e6 0x16143ac83cd06d2 0xf1c15686e50d4e 0xb8202cc02f0026)) (q (w 0x3d40228763093a 0x91c033861309be 0x1e3c2ca8221080e 0x4c1e382ad0dba) (w 0xbc39f80590eee 0x1140208758808b 0x11601786810083 0x11402080ef005d)))))) (q (q (q (q (q (w 0x1b400081708083 0xec1ea806e808b 0x1041ba8407048e 0xee01783bd0726) (w 0x21fc03386b3092d 0x3140228729007a 0xb44010806300f2 0x1041ba80130076)) (q (w 0x1ddc0178593077a 0x7a01dc02f0066 0x1cbc048875900f6 0x1d6200fc0410076) (w 0x1b6c2f6874d0cda 0x4c00f877f055a 0x3745c7403b805e 0x28840bd8ab30606))) (q (q (w 0x1b4029826f145e 0xfc0b8808104d2 0x289405e8a1f004e 0x1e458482bb0ffe) (w 0x13c1e8805d00c6 0x9e017801f0076 0x1ac05685131725 0x21c4c683d501be)) (q (w 0x2b4030403b8902 0x120401d8063018a 0x1d643978037010e 0x9c017801f0e9a) (w 0x13c069872e8077 0xbc00f80270076 0xbc009804c803f 0xee170802e804f)))) (q (q (q (w 0x1cc017801f0d76 0xcc3bb801f005e 0x264452a403d805e 0xbc4e9802f077a) (w 0x1ddc01e8021003e 0xf63ac802f0066 0x1862012c0250e99 0x5c407a8093048e)) (q (w 0x12043b8829300da 0xdc2a2806500c6 0x1a1c3b580250772 0xf400985a90e9a) (w 0x963ac802f003e 0x6601285850031 0x154c00b83070069 0x21dc0ff842306fe))) (q (q (w 0x2d41e182330126 0x19643b581d30e9a 0x1b743df86e70c3e 0x8842d686db1046) (w 0xbc009801f15d2 0x8c0138770802f 0x405d87630eee 0xdd406480210032)) (q (w 0x1e3c1e88063002e 0x2ba411085ad0dba 0xbc009801f004a 0xd3400e87708003) (w 0x16141c583f303fe 0xda400f8ae90026 0x324420802f078e 0x1cfc02a8025079a))))) (q (q (q (q (w 0x945748001009e 0x60178221003e 0x7401681830eed 0x122c01087710e9a) (w 0x1dac00089d300e6 0x884012801f0026 0xac2000c72f005e 0x1fc0b2821704da)) (q (w 0x8c02b817100fa 0x18c06885a700da 0x3243d340178172 0x5a00ec04f0033) (w 0xbec3b8401780b6 0x20c00b874d016a 0x169c00f8ae90026 0x7401780250002))) (q (q (w 0x40178025003e 0xf341e8802a803b 0x760128393003a 0x1f40b280530095) (w 0x18c00b80d904e2 0x169c017801f07a2 0x120401280010172 0xf3400c4017803a)) (q (w 0x7c0178017009e 0x1b42000c001004a 0xa545c682f10662 0x2aa00bc2bb13ee) (w 0x402f80091612 0x17c0dd40198b4e 0x4c0168434803b 0x3dc0bf8866803f)))) (q (q (q (w 0x18dc397800d0252 0x27ec2d686e70c3e 0xbc0098001044a 0xc84152400d8ed6) (w 0xfa420e83390052 0xc05b81771456 0xe15d85a307a2 0x7c1b78419137d)) (q (w 0x10c4fe833f13fe 0x5c3a6872f0786 0x2c24001801d0012 0x1b9435383d1001a) (w 0x411289fb0b5a 0x6a00bc02f0026 0xda400784750032 0x6605c820507a2))) (q (q (w 0xc5c05780070eed 0x1d3405a83c30126 0x16b436e86e50d4e 0x4112801315d2) (w 0x5c00c82d1005e 0x25c4003c017008e 0x1d8a00bc02f0002 0x2400e82f5052e)) (q (w 0x5c58482bb0006 0x1c24f848107a2 0xeba001c02f0002 0xfcc4a582c11192) (w 0x1ddc1e385850716 0x1b9435380030e7e 0x411289fb0b5a 0x1a74420802f0026))))))))) (q (q (q (q (w 0x1e1e6800d06d2 0x27ec00380030075 0xc0444007805e 0x11140684007800e) (w 0x107436888410706 0xda4391800f158e 0x22405c85a7079a 0xc04280070006)) (q (w 0x1dda001c02f0002 0x1e0178003022a 0xe2004c0030eb1 0x1b743c78013048e) (w 0xbc1de86e50d4e 0xbc009800a801b 0x1a1c3bb400b8c1a 0x39431c869a801f))) (q (q (w 0xfe41a280310486 0x108421884350612 0x187c31b803700e2 0x17b436e878b0dce) (w 0x16b437286a70db6 0x4c00082250b26 0xbc00483bd0066 0x91c04c8074802f)) (q (w 0x41128037002e 0x5e0178009077a 0xbc0048033059d 0x6600180170a46) (w 0x5c00c802700e9 0x164c2d686dd0f1e 0x240098001044a 0x4942364017805e)))) (q (q (q (w 0x2a008c2ab0022 0x139405081bd00a2 0x2e1a6800d0206 0x16b436d88230021) (w 0x411280090b26 0x1daa006c02f0026 0x19c26f876306ee 0x1534006815d01ea)) (q (w 0x25402483bd011a 0x1e3c12384071096 0x8942c985ad0dba 0xbc00980090002) (w 0x2c3b88017000e 0xc5c033808f0116 0x5c0038247080e 0x1e3c3738637077a))) (q (q (w 0x1b3c37286a70dba 0x8942c985ad0dc6 0xbc00480130002 0xbc00480370e9a) (w 0x127c2548074800f 0x2e000802f000e 0x1d32006c003001e 0x7ac144400f8016)) (q (w 0x10040348095002a 0x1efc004800f06ba 0x4c3bf85af0dba 0x127c25284a9044a) (w 0x2c22c8001000e 0x342e78003005e 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h58 h63 h80 h92 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u8 := (R (R (R Z3917 u63 63) u72 72) u127 127)
  have u14 := (R (R (R Z3960 u63 63) u78 78) u127 127)
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u48 := (R (R (R Z4140 u63 63) u112 112) u127 127)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1339,(R u48 Z2341 48),(R u96 Z3305 96)⟩,⟨(R u65 Z441 65),Z1727,Z2647,Z3670⟩,⟨(R Z904 u17 17),(R u101 Z1891 101),(R Z2801 u117 117),Z4022⟩,⟨(R u21 Z1080 21),Z2154,(R u121 Z2976 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1398,(R u48 (R u15 Z2389 15) 48),Z3341⟩,⟨Z505,(R Z1760 u97 97),Z2663,Z3759⟩,⟨Z936,(R u101 Z1941 101),(R (R Z2858 u117 117) u127 127),Z4054⟩,⟨(R u21 Z1133 21),Z2202,(R u121 Z3029 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u14 Z1510 14),Z2541,Z3525⟩,⟨(R u80 (R u76 Z592 76) 80),Z1808,Z2685,Z3792⟩,⟨Z980,(R u48 Z2016 48),Z2910,Z4114⟩,⟨(R u8 Z1201 8),(R u48 Z2234 48),Z3105,(R u8 Z1201 8)⟩⟩,⟨⟨Z183,(R u96 Z1584 96),Z2592,Z3632⟩,⟨(R u14 Z677 14),Z1844,Z2764,Z3861⟩,⟨Z1018,(R u57 Z2074 57),(R u121 Z2933 121),Z4146⟩,⟨(R u121 Z1274 121),Z2299,Z3200,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1364,Z2346,Z3318⟩,⟨Z459,(R Z1734 u33 33),Z2651,Z3712⟩,⟨Z922,(R u37 Z1907 37),Z2806,Z4027⟩,⟨(R u85 Z1103 85),Z2165,(R u121 Z2980 121),(R u85 Z1103 85)⟩⟩,⟨⟨Z87,Z1447,(R (R (R Z2432 u79 79) u112 112) u127 127),Z3467⟩,⟨(R u15 Z529 15),Z1770,Z2667,Z3763⟩,⟨Z945,(R u37 Z1960 37),Z2868,Z4061⟩,⟨(R u85 Z1156 85),Z2218,Z3052,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1520 14),(R Z2563 u58 58),Z3566⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z1812 u97 97),Z2689,Z3820⟩,⟨(R Z984 u81 81),(R u48 Z2025 48),(R u57 Z2921 57),Z4121⟩,⟨(R u96 Z1219 96),Z2251,(R u121 Z3137 121),(R u96 Z1219 96)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R u96 (R u80 Z1640 80) 96),Z2615,Z3644⟩,⟨(R (R u14 Z695 14) u16 16),Z1854,Z2770,Z3866⟩,⟨(R Z1036 u92 92),(R u121 Z2093 121),(R u121 Z2937 121),Z4152⟩,⟨Z1300,(R u101 Z2313 101),Z3206,Z1300⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1384,(R (R Z2377 u78 78) u112 112),Z3325⟩,⟨(R u14 Z477 14),Z1750,Z2655,Z3718⟩,⟨Z926,(R u37 Z1913 37),(R (R Z2832 u53 53) u63 63),Z4034⟩,⟨(R u85 Z1108 85),Z2169,(R u57 Z3001 57),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1482 85),(R u48 (R Z2458 u16 16) 48),Z3508⟩,⟨(R u76 Z541 76),Z1785,Z2677,Z3778⟩,⟨(R Z957 u17 17),(R u101 Z1986 101),Z2885,Z4103⟩,⟨(R u85 Z1168 85),Z2222,(R Z3076 u58 58),(R u85 Z1168 85)⟩⟩,⟨⟨Z151,(R u96 Z1537 96),Z2579,Z3572⟩,⟨(R (R u76 Z615 76) u92 92),Z1818,Z2693,Z3830⟩,⟨Z989,(R u48 (R u8 Z2031 8) 48),(R u57 Z2925 57),Z4126⟩,⟨Z1235,(R u76 Z2258 76),Z3173,Z1235⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R u96 Z1647 96),Z2630,Z3654⟩,⟨(R (R u15 Z748 15) u16 16),Z1866,(R Z2777 u53 53),Z3875⟩,⟨(R Z1041 u92 92),(R u121 Z2106 121),(R u121 Z2941 121),(R (R Z4164 u63 63) u127 127)⟩,⟨(R Z1312 u58 58),Z2325,Z3210,(R Z1312 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1391 u92 92),Z2382,Z3333⟩,⟨Z495,Z1755,Z2659,Z3724⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),Z2851,Z4046⟩,⟨Z1128,Z2192,(R u57 Z3014 57),Z1128⟩⟩,⟨⟨(R u1 Z104 1),Z1496,Z2488,Z3517⟩,⟨(R u76 Z548 76),Z1798,Z2681,Z3784⟩,⟨Z970,(R u101 Z1998 101),Z2901,Z4110⟩,⟨Z1182,Z2226,(R Z3101 u92 92),Z1182⟩⟩,⟨⟨(R u76 Z176 76),Z1553,Z2588,Z3579⟩,⟨(R u15 (R u14 Z622 14) 15),Z1839,Z2697,Z3854⟩,⟨Z1012,(R (R Z2061 u72 72) u112 112),(R (R u57 Z2929 57) u58 58),(R (R Z4132 u63 63) u127 127)⟩,⟨(R Z1256 u17 17),(R u76 Z2265 76),(R Z3181 u58 58),(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z408 1),Z1712,Z2643,Z3661⟩,⟨Z897,Z1870,Z2794,Z3879⟩,⟨(R u85 Z1066 85),(R Z2140 u58 58),(R u121 Z2945 121),(R u85 Z1066 85)⟩,⟨(R Z1335 u92 92),(R u48 (R u14 Z2333 14) 48),(R u48 Z3278 48),(R Z1335 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1340 u92 92),(R u48 (R u14 Z2342 14) 48),(R u96 Z3308 96)⟩,⟨(R u65 Z446 65),Z1728,Z2648,Z3707⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),(R Z2802 u117 117),Z4023⟩,⟨(R u21 Z1081 21),Z2158,(R u121 Z2977 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1403,(R u48 (R u15 Z2391 15) 48),Z3451⟩,⟨Z512,(R Z1761 u97 97),Z2664,Z3760⟩,⟨Z941,Z1957,Z2859,Z4055⟩,⟨(R u21 Z1142 21),Z2205,(R u121 Z3039 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1517 14),Z2554,Z3560⟩,⟨(R u80 (R u76 Z596 76) 80),Z1809,Z2686,Z3810⟩,⟨Z981,(R u48 Z2019 48),Z2911,Z4116⟩,⟨(R u96 Z1213 96),(R u48 Z2235 48),(R u57 Z3111 57),(R u96 Z1213 96)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z1605 u79 79) u127 127),Z2593,Z3635⟩,⟨(R u14 Z678 14),Z1847,Z2765,Z3862⟩,⟨Z1019,(R u57 Z2076 57),(R u121 Z2934 121),(R (R Z4147 u63 63) u127 127)⟩,⟨(R u121 Z1277 121),(R u101 Z2304 101),Z3202,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z35,Z1365,(R u14 Z2348 14),Z3319⟩,⟨(R u14 Z465 14),(R Z1735 u33 33),Z2652,Z3713⟩,⟨Z923,(R u37 Z1908 37),Z2812,Z4030⟩,⟨(R u85 Z1104 85),Z2166,(R u121 Z2981 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),(R (R (R Z2433 u79 79) u112 112) u127 127),Z3495⟩,⟨(R u15 Z530 15),Z1773,Z2674,Z3764⟩,⟨Z946,(R u37 Z1961 37),Z2874,Z4062⟩,⟨(R u85 Z1157 85),Z2219,(R Z3073 u58 58),(R u85 Z1157 85)⟩⟩,⟨⟨Z139,(R u96 Z1527 96),Z2564,Z3568⟩,⟨(R u80 (R u76 Z604 76) 80),(R Z1813 u97 97),Z2690,Z3825⟩,⟨(R Z985 u81 81),(R u48 (R u8 Z2026 8) 48),(R u57 Z2922 57),Z4122⟩,⟨Z1221,Z2252,(R u121 Z3138 121),Z1221⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R u96 Z1641 96),Z2616,Z3645⟩,⟨(R (R u14 Z697 14) u16 16),Z1856,Z2771,Z3868⟩,⟨(R Z1037 u92 92),(R u121 Z2096 121),(R u121 Z2938 121),(R (R Z4153 u63 63) u127 127)⟩,⟨Z1305,(R u101 Z2316 101),Z3207,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1388 u92 92),(R (R Z2378 u78 78) u112 112),Z3327⟩,⟨(R u14 Z478 14),Z1752,Z2656,Z3719⟩,⟨Z927,(R u101 Z1932 101),Z2838,Z4038⟩,⟨(R u85 Z1109 85),Z2170,(R u57 Z3002 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1488 85),(R u48 (R Z2459 u16 16) 48),Z3509⟩,⟨(R u76 Z542 76),(R Z1788 u33 33),Z2678,Z3780⟩,⟨Z967,(R u101 Z1987 101),Z2895,Z4104⟩,⟨(R u85 Z1169 85),Z2223,(R Z3078 u58 58),(R u85 Z1169 85)⟩⟩,⟨⟨Z157,(R u96 Z1539 96),Z2580,Z3574⟩,⟨Z618,Z1819,Z2694,Z3833⟩,⟨Z990,Z2043,(R u57 Z2926 57),Z4129⟩,⟨(R u57 Z1239 57),(R u76 Z2259 76),Z3178,(R u57 Z1239 57)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R u96 (R u80 Z1648 80) 96),Z2639,Z3656⟩,⟨(R (R u15 Z749 15) u16 16),Z1867,Z2790,Z3876⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2112 u97 97),(R u121 Z2942 121),Z4165⟩,⟨(R Z1313 u58 58),Z2329,Z3264,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1392 u92 92),(R u48 Z2383 48),Z3335⟩,⟨(R u76 Z499 76),Z1756,Z2660,Z3733⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),(R (R Z2853 u117 117) u127 127),Z4048⟩,⟨Z1129,Z2193,(R u57 Z3015 57),Z1129⟩⟩,⟨⟨(R u65 Z116 65),Z1500,(R u57 Z2490 57),Z3519⟩,⟨Z554,Z1799,Z2682,Z3786⟩,⟨Z971,(R u101 Z1999 101),Z2906,Z4111⟩,⟨(R u8 Z1188 8),(R u48 Z2228 48),(R Z3102 u92 92),(R u8 Z1188 8)⟩⟩,⟨⟨Z177,(R u15 Z1565 15),Z2589,Z3587⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1840,Z2698,Z3858⟩,⟨Z1013,Z2064,(R u121 Z2930 121),Z4141⟩,⟨(R u121 Z1265 121),(R u76 Z2269 76),(R Z3184 u58 58),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1723,Z2644,Z3663⟩,⟨Z898,(R u37 Z1879 37),Z2795,Z3881⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2141 u58 58),(R u121 Z2973 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1336 u92 92),Z2335,(R u48 Z3281 48),(R Z1336 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,(R u48 Z2343 48),(R (R Z3311 u112 112) u127 127)⟩,⟨(R u65 Z447 65),Z1729,Z2649,Z3708⟩,⟨Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2803 u117 117),Z4024⟩,⟨(R u21 Z1083 21),Z2161,(R u121 Z2978 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1409,(R u15 Z2395 15),Z3458⟩,⟨(R u15 Z524 15),(R Z1763 u97 97),Z2665,Z3761⟩,⟨Z943,Z1958,Z2861,Z4057⟩,⟨(R u21 Z1144 21),Z2214,(R u121 Z3040 121),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1518,Z2560,Z3563⟩,⟨(R u80 (R u76 Z598 76) 80),Z1810,Z2687,Z3816⟩,⟨Z982,(R u48 (R u8 Z2020 8) 48),(R u57 Z2919 57),Z4117⟩,⟨Z1215,Z2237,(R u57 Z3112 57),Z1215⟩⟩,⟨⟨(R Z190 u72 72),(R u96 (R u80 Z1635 80) 96),Z2594,Z3639⟩,⟨(R u14 Z690 14),Z1850,Z2767,Z3863⟩,⟨Z1028,(R u57 Z2080 57),(R u121 Z2935 121),Z4150⟩,⟨Z1288,(R u101 Z2310 101),Z3204,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1367,Z2361,Z3321⟩,⟨Z469,(R Z1737 u33 33),Z2653,Z3715⟩,⟨Z924,(R u37 Z1910 37),Z2813,Z4032⟩,⟨(R u85 Z1106 85),Z2167,(R u121 Z2982 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1464 21),(R u48 Z2456 48),Z3496⟩,⟨(R u15 Z531 15),Z1774,Z2675,Z3775⟩,⟨Z954,(R u37 Z1970 37),Z2880,Z4063⟩,⟨(R u85 Z1159 85),Z2220,(R Z3074 u58 58),(R u85 Z1159 85)⟩⟩,⟨⟨Z141,(R u96 Z1530 96),(R Z2565 u58 58),Z3569⟩,⟨(R u76 Z606 76),(R Z1814 u97 97),Z2691,Z3827⟩,⟨(R Z986 u81 81),(R u48 Z2028 48),(R u57 Z2923 57),(R (R Z4123 u63 63) u127 127)⟩,⟨(R u96 Z1223 96),(R u76 Z2253 76),(R (R Z3155 u117 117) u127 127),(R u96 Z1223 96)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u96 (R u80 Z1642 80) 96),Z2618,Z3651⟩,⟨(R u15 Z743 15),Z1860,Z2773,Z3873⟩,⟨(R Z1039 u92 92),(R u121 Z2100 121),(R u121 Z2939 121),Z4162⟩,⟨(R Z1310 u58 58),(R u101 Z2317 101),Z3208,(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1389 u92 92),(R (R Z2379 u78 78) u112 112),Z3328⟩,⟨(R u76 Z488 76),Z1753,Z2657,Z3721⟩,⟨Z928,(R u101 Z1933 101),Z2839,Z4042⟩,⟨(R u85 Z1111 85),Z2179,(R u57 Z3003 57),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1490 85),(R u48 (R Z2460 u16 16) 48),Z3512⟩,⟨(R u76 Z546 76),Z1796,Z2679,Z3782⟩,⟨Z968,(R u101 Z1995 101),Z2898,Z4106⟩,⟨(R u85 Z1170 85),(R u48 Z2224 48),Z3099,(R u85 Z1170 85)⟩⟩,⟨⟨(R u8 Z160 8),(R u96 Z1541 96),Z2583,Z3577⟩,⟨(R u15 (R u14 Z619 14) 15),Z1821,Z2695,Z3835⟩,⟨Z992,Z2049,(R u57 Z2927 57),Z4130⟩,⟨(R u57 Z1242 57),Z2263,(R Z3179 u58 58),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R u96 (R u80 Z1652 80) 96),Z2641,Z3658⟩,⟨Z883,Z1868,Z2791,Z3877⟩,⟨(R u85 Z1060 85),Z2117,(R u121 Z2943 121),(R (R Z4166 u63 63) u127 127)⟩,⟨(R Z1314 u58 58),(R u48 Z2330 48),Z3275,(R Z1314 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1393,(R u48 (R u15 Z2386 15) 48),Z3337⟩,⟨(R u76 Z500 76),Z1757,Z2661,Z3756⟩,⟨(R Z933 u81 81),(R u101 Z1939 101),(R (R Z2854 u117 117) u127 127),(R (R Z4049 u63 63) u127 127)⟩,⟨(R u21 Z1130 21),Z2194,(R u121 Z3027 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1506 14),(R u121 Z2516 121),Z3521⟩,⟨Z558,Z1800,Z2683,Z3789⟩,⟨Z972,Z2009,Z2907,Z4112⟩,⟨Z1189,(R u48 Z2229 48),(R Z3103 u92 92),Z1189⟩⟩,⟨⟨(R u76 Z181 76),(R u15 Z1570 15),Z2590,Z3613⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1842,Z2699,Z3859⟩,⟨Z1014,(R u57 Z2067 57),(R u121 Z2931 121),Z4144⟩,⟨(R u121 Z1268 121),(R Z2270 u112 112),Z3188,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z437 65),Z1724,Z2645,Z3665⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2796,Z4017⟩,⟨Z1076,(R Z2142 u58 58),(R u121 Z2974 121),Z1076⟩,⟨(R Z1337 u92 92),(R u14 Z2339 14),Z3301,(R Z1337 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1363,(R u48 (R u14 Z2345 14) 48),Z3317⟩,⟨Z455,Z1732,Z2650,Z3710⟩,⟨Z921,(R u37 Z1906 37),(R Z2804 u117 117),Z4026⟩,⟨(R u21 Z1085 21),Z2164,(R u121 Z2979 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1415 u12 12) u32 32),(R (R (R Z2431 u79 79) u112 112) u127 127),Z3463⟩,⟨Z528,Z1765,Z2666,Z3762⟩,⟨Z944,(R u37 Z1959 37),Z2863,Z4058⟩,⟨(R u21 Z1145 21),Z2217,(R u121 Z3041 121),(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1519 14),(R Z2562 u58 58),Z3564⟩,⟨(R u76 Z600 76),Z1811,Z2688,Z3817⟩,⟨(R Z983 u81 81),(R u48 Z2022 48),(R u57 Z2920 57),Z4120⟩,⟨(R u96 Z1217 96),(R u48 Z2240 48),(R u57 Z3124 57),(R u96 Z1217 96)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u96 Z1636 96),Z2604,Z3641⟩,⟨(R (R u14 Z694 14) u16 16),Z1853,Z2768,Z3864⟩,⟨Z1031,(R u57 Z2083 57),(R u121 Z2936 121),Z4151⟩,⟨Z1296,(R u101 Z2311 101),Z3205,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1381,Z2372,Z3322⟩,⟨(R u14 Z476 14),Z1749,Z2654,Z3716⟩,⟨Z925,(R u37 Z1911 37),(R (R Z2830 u53 53) u63 63),(R (R Z4033 u63 63) u127 127)⟩,⟨(R u85 Z1107 85),Z2168,Z2999,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),(R u48 (R Z2457 u16 16) 48),Z3501⟩,⟨Z532,Z1782,Z2676,Z3776⟩,⟨Z956,(R u101 Z1985 101),Z2884,(R (R Z4064 u63 63) u127 127)⟩,⟨(R u85 Z1166 85),Z2221,(R Z3075 u58 58),(R u85 Z1166 85)⟩⟩,⟨⟨(R u8 Z147 8),Z1533,(R Z2567 u58 58),Z3570⟩,⟨(R u80 (R u76 Z609 76) 80),(R Z1817 u97 97),Z2692,Z3829⟩,⟨(R Z988 u81 81),(R u48 (R u8 Z2029 8) 48),(R u57 Z2924 57),Z4125⟩,⟨(R u96 Z1226 96),Z2257,Z3158,(R u96 Z1226 96)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R u96 (R u80 Z1646 80) 96),Z2619,Z3653⟩,⟨(R (R u15 Z747 15) u16 16),Z1865,(R Z2776 u53 53),Z3874⟩,⟨(R Z1040 u92 92),(R u121 Z2102 121),(R u121 Z2940 121),Z4163⟩,⟨(R Z1311 u58 58),(R u101 Z2322 101),Z3209,(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1390 u92 92),(R (R Z2381 u78 78) u112 112),Z3331⟩,⟨(R u76 Z489 76),Z1754,Z2658,Z3722⟩,⟨Z929,(R u101 Z1934 101),Z2842,Z4043⟩,⟨(R u85 Z1112 85),Z2191,(R u57 Z3013 57),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1493 85),(R u48 (R Z2461 u16 16) 48),Z3515⟩,⟨(R u76 Z547 76),Z1797,Z2680,Z3783⟩,⟨Z969,(R u101 Z1996 101),Z2900,Z4107⟩,⟨Z1180,Z2225,(R Z3100 u92 92),Z1180⟩⟩,⟨⟨(R u76 Z175 76),Z1544,Z2586,Z3578⟩,⟨(R u15 (R u14 Z621 14) 15),Z1822,Z2696,Z3841⟩,⟨Z1011,(R (R Z2059 u72 72) u112 112),(R u57 Z2928 57),Z4131⟩,⟨(R u57 Z1245 57),(R u76 Z2264 76),(R Z3180 u58 58),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),(R u96 (R Z1654 u92 92) 96),Z2642,Z3660⟩,⟨Z894,Z1869,Z2793,Z3878⟩,⟨(R u85 Z1062 85),(R Z2138 u58 58),(R u121 Z2944 121),(R (R Z4167 u63 63) u127 127)⟩,⟨Z1331,(R u48 Z2332 48),(R u48 Z3276 48),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1396,(R u48 Z2387 48),Z3339⟩,⟨(R u76 Z501 76),Z1758,Z2662,Z3758⟩,⟨(R Z934 u81 81),(R u101 Z1940 101),(R (R Z2856 u117 117) u127 127),Z4053⟩,⟨(R u21 Z1131 21),Z2195,(R u121 Z3028 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3524⟩,⟨(R Z564 u79 79),Z1801,Z2684,Z3791⟩,⟨Z979,Z2011,Z2909,(R (R Z4113 u63 63) u127 127)⟩,⟨(R u8 Z1194 8),Z2231,(R Z3104 u92 92),(R u8 Z1194 8)⟩⟩,⟨⟨(R u76 Z182 76),(R u96 Z1580 96),Z2591,Z3620⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1843,Z2753,Z3860⟩,⟨Z1016,(R u57 Z2070 57),(R u121 Z2932 121),Z4145⟩,⟨(R u121 Z1271 121),(R u37 Z2278 37),Z3193,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z440 65),Z1726,Z2646,Z3668⟩,⟨Z903,(R u101 Z1889 101),Z2797,Z4018⟩,⟨(R u21 Z1078 21),(R Z2143 u58 58),(R u121 Z2975 121),(R u21 Z1078 21)⟩,⟨(R Z1338 u92 92),(R u48 Z2340 48),(R u96 Z3303 96),(R Z1338 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
