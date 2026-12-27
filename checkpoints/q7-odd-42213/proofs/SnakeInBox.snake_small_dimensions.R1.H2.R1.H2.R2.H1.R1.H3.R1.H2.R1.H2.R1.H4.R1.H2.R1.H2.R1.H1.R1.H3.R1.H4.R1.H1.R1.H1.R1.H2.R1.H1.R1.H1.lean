import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2733371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849851) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 126454441230366) (lf 1318945) (lf 1318945)) (lf 4094124083) (lf 14832853147)) (node (node (lf 84122371432581) (lf 3293443) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 34638307647519) (lf 123709958095008)) (node (node (lf 29139004465157) (lf 3277117) (lf 29139004465157) (lf 29139004465157)) (lf 11611185293) (lf 118211393167559) (lf 15638241481)) (node (node (lf 17044376608787) (lf 3424633) (lf 17044376608787) (lf 17044376608787)) (lf 12550824083) (lf 14966972615) (lf 679987))) (node (node (node (lf 11074084997) (lf 68726792364093) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 139103322218715)) (node (node (lf 15944059559941) (lf 3375385) (lf 15944059559941) (lf 15944059559941)) (lf 127005875298439) (lf 140200551833775) (lf 9003074085041039229124)) (node (node (lf 30238650343447) (lf 3162443) (lf 30238650343447) (lf 30238650343447)) (lf 7449468943) (lf 7047094345) (lf 16980484325)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 9002857884217955877012) (lf 123709085556937) (lf 1728691))) (node (node (node (lf 4764917767) (lf 69826438225983) (lf 4764917767) (lf 4764917767)) (node (lf 123705863905425) (lf 1638472) (lf 123705863905425) (lf 123705863905425)) (lf 139101174472891) (lf 69825498701855)) (node (node (lf 783713206245908614) (lf 3227943) (lf 783713206245908614) (lf 783713206245908614)) (lf 101716168335497) (lf 11806492703664705503264) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 3244383) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622097) (lf 181425459019852) (lf 16040911055)) (node (node (lf 121506840682637) (lf 139647641436176) (lf 121506840682637) (lf 121506840682637)) (lf 9076653869361651925158) (lf 1761367) (lf 2023543))) (node (node (node (lf 40134925950983) (lf 70927023841377) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 140202699612375)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (lf 1532077) (lf 1613893) (lf 57731139051561)) (node (node (lf 18143619768341) (lf 3260777) (lf 18143619768341) (lf 18143619768341)) (lf 11879686289) (lf 13758931085) (lf 130857723297968)) (node (node (lf 88521357615247) (lf 100066027552796) (lf 88521357615247) (lf 88521357615247)) (lf 106115288703129) (lf 8120967255) (lf 17114783959)))) (node (node (node (node (lf 1204357) (lf 8523833403) (lf 1204357) (lf 1204357)) (node (lf 53328528793629) (lf 1376296) (lf 53328528793629) (lf 53328528793629)) (lf 12685107379) (lf 16846119067)) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (lf 56628540203047) (lf 106115691405471) (lf 1859683)) (node (node (lf 99516339626131) (lf 3473729) (lf 99516339626131) (lf 99516339626131)) (lf 15906218125) (lf 127007083520135) (lf 128108474212521)) (node (node (lf 10404369013426366930962) (lf 3539321) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11363716799950764785700) (lf 16040714383) (lf 2007267))) (node (node (node (lf 13221601413) (lf 139105067180221) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 136351656640566) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 123709890863261)) (node (node (lf 112709673787525) (lf 3162395) (lf 112709673787525) (lf 112709673787525)) (lf 1384489) (lf 9371810785588751548574) (lf 9003074083391570215076)) (node (node (lf 30238650327059) (lf 3342667) (lf 30238650327059) (lf 30238650327059)) (lf 11879702671) (lf 110514274869385) (lf 16980484269)) (node (node (lf 51129237069845) (lf 3342721) (lf 51129237069845) (lf 51129237069845)) (lf 11437260579116744491030) (lf 123709085556881) (lf 8121131109))) (node (node (node (lf 11208302727) (lf 115457138711704186097745982) (lf 11208302727) (lf 11208302727)) (node (lf 8264866511433774596240) (lf 126457259802696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 69825364418591)) (node (node (lf 44533509398541) (lf 3424553) (lf 44533509398541) (lf 44533509398541)) (lf 128104447385737) (lf 106115691389105) (lf 9076843046387410583718)) (node (node (lf 118209782161559) (lf 3490145) (lf 118209782161559) (lf 118209782161559)) (lf 11215841098488869093392) (lf 14631420108) (lf 16040714415)) (node (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653868811560468630) (lf 47834326425623) (lf 8121147447))) (node (node (node (lf 40134925950981) (lf 70927023611969) (lf 40134925950981) (lf 40134925950981)) (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244535) (lf 122609976598687)) (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (lf 3288703013) (lf 125907840344261) (lf 13282196222757233557544)) (node (node (lf 10330320810210796666888) (lf 3162479) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7084346957107568115856) (lf 8707854109071898083468) (lf 129757943038128)) (node (node (lf 105014166282391) (lf 123155772080156) (lf 105014166282391) (lf 105014166282391)) (lf 136901614280857) (lf 8120885273) (lf 16577650871)))) (node (node (node (node (lf 1409359877) (lf 16980598971) (lf 1409359877) (lf 1409359877)) (node (lf 53328528793617) (lf 126455112319016) (lf 53328528793617) (lf 53328528793617)) (lf 16845889723) (lf 68725718605853)) (node (node (lf 110512261177481) (lf 3178761) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 140200686117047) (lf 1876069)) (node (node (lf 99516339626117) (lf 3178821) (lf 99516339626117) (lf 99516339626117)) (lf 4228259887) (lf 963883583378350214) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 11363716799950764670996) (lf 53331750395921) (lf 2023651))) (node (node (node (lf 7231862348606289805445) (lf 1139548161054703836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863954577) (lf 1572928) (lf 123705863954577) (lf 123705863954577)) (lf 68723839311901) (lf 1008927827197264028)) (node (node (lf 112711552966797) (lf 3359007) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 1581121) (lf 61029808365639)) (node (node (lf 47832447049751) (lf 3178841) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 1044949476249747652) (lf 130307497500845)) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11437512784544503480342) (lf 15101206673) (lf 7852564533))) (node (node (node (lf 13355835527) (lf 140203773386943) (lf 13355835527) (lf 13355835527)) (node (lf 55528357437477) (lf 1753174) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472877) (lf 140202833862875)) (node (node (lf 7674566190327676371080) (lf 3162411) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8560118009301034123428) (lf 106115557171361) (lf 66527500755045)) (node (node (lf 100615985488007) (lf 3457381) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783057) (lf 6241755205) (lf 16040960233)) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 122609976533143) (lf 7986798679))) (node (node (node (lf 40134926082057) (lf 70926620958785) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (lf 35738356211743) (lf 9371954918371161129118)) (node (node (lf 7748434236364146507923) (lf 3408183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315234853) (lf 125358017413317) (lf 128108608659625)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 7449731143) (lf 958515)) (node (node (lf 105014031999119) (lf 139648446742556) (lf 105014031999119) (lf 105014031999119)) (lf 136901614182553) (lf 8120770585) (lf 136905775456441)))) (node (node (node (node (lf 4630683653) (lf 1144052860663316666) (lf 4630683653) (lf 4630683653)) (node (lf 35736342732817) (lf 123157382692916) (lf 35736342732817) (lf 35736342732817)) (lf 1548349) (lf 68725718491165)) (node (node (lf 7379454313395251101828) (lf 3211543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875314855) (lf 105015911309471) (lf 107598678058756990325784612)) (node (node (lf 17044108140563) (lf 3211591) (lf 17044108140563) (lf 17044108140563)) (lf 3154436111) (lf 4899528773) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (lf 6936804533563976614036) (lf 114912858284177) (lf 2056403))) (node (node (node (lf 1543626759) (lf 9335178535360133824700) (lf 1543626759) (lf 1543626759)) (node (lf 123705863938201) (lf 126456722931776) (lf 123705863938201) (lf 123705863938201)) (lf 68723570745373) (lf 1826911)) (node (node (lf 9961593105863934074886) (lf 3178789) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940892388331929608) (lf 11806208975238779502624) (lf 108203214755541699262988326)) (node (node (lf 87421443301523) (lf 3342681) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715618958) (lf 1044949476249747592) (lf 69826438291503)) (node (node (lf 121506840682651) (lf 123154966773776) (lf 121506840682651) (lf 121506840682651)) (lf 101717107859607) (lf 14698602707) (lf 16980549861))) (node (node (node (lf 1122313) (lf 1148555359906676926) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 2031736) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 123710025162911)) (node (node (lf 7674638256168252833928) (lf 3309867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034107016) (lf 869299194305118368) (lf 66527500754985)) (node (node (lf 6715326495144419672198) (lf 3424615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318390276241) (lf 14832771277) (lf 15906709713)) (node (node (lf 86441664369572614550798358) (lf 139648178307096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107875993) (lf 1108003719927611542) (lf 16712130791))) (node (node (node (lf 110510650499207) (lf 3195139) (lf 110510650499207) (lf 110510650499207)) (node (lf 1026919682362613892) (lf 136354877866086) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956063) (lf 106390194929471084095471648)) (node (node (lf 29139004465171) (lf 3522871) (lf 29139004465171) (lf 29139004465171)) (lf 12685025453) (lf 56630687899719) (lf 136904835915977)) (node (node (lf 828746454143238280) (lf 3539315) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550840499) (lf 14027448519) (lf 1007715)) (node (node (lf 8191210140627843104918) (lf 1294366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433495704) (lf 6376104027) (lf 1121531563521933496))))) (node (node (node (node (node (lf 155655) (lf 8389615707) (lf 155655) (lf 155655)) (node (lf 18144022470681) (lf 136350046027806) (lf 18144022470681) (lf 18144022470681)) (lf 8254890043) (lf 14967070931)) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 30239321546759) (lf 139654889193596) (lf 30239321546759) (lf 30239321546759)) (lf 69823216672815) (lf 1013431976714698912)) (node (node (lf 10182728842672787832836) (lf 3375425) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15906218149) (lf 127007486189767) (lf 15638241449)) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 16040714439) (lf 111830139851395718072385586))) (node (node (node (lf 13221568645) (lf 114852675792889672658419804) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860085) (lf 123709890977949)) (node (node (lf 42333143932933) (lf 3408153) (lf 42333143932933) (lf 42333143932933)) (lf 819750800968704134) (lf 140200551833759) (lf 9003074085041039229092)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (lf 91277957943850287122137102) (lf 5436416009) (lf 15906676941)) (node (node (lf 981886983952621714) (lf 3506559) (lf 981886983952621714) (lf 981886983952621714)) (lf 9002857885867424645268) (lf 14027432137) (lf 9224480056518695862450))) (node (node (node (lf 4765048839) (lf 115457138711704186634747998) (lf 4765048839) (lf 4765048839)) (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 69825364451415)) (node (node (lf 927828394321764486) (lf 3309863) (lf 927828394321764486) (lf 927828394321764486)) (lf 101716705222821) (lf 11806492703664571285536) (lf 9076870068535266394310)) (node (node (lf 118208171548823) (lf 3293535) (lf 118208171548823) (lf 118208171548823)) (lf 35737416605737) (lf 1695949) (lf 16040911023)) (node (node (lf 121506572181645) (lf 85772107743256) (lf 121506572181645) (lf 121506572181645)) (lf 9076653869361651925142) (lf 6376054855) (lf 8523817079))) (node (node (node (lf 13745036271621) (lf 70927023841345) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119098552453) (lf 136353804124246) (lf 95119098552453) (lf 95119098552453)) (lf 9298010295745849426076) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (lf 1532079) (lf 55530505183301) (lf 66527500509225)) (node (node (lf 1677910037) (lf 3178861) (lf 1677910037) (lf 1677910037)) (lf 12953460905) (lf 15906611405) (lf 1071986469257216176)) (node (node (lf 105014166282395) (lf 105563585773596) (lf 105014166282395) (lf 105014166282395)) (lf 136902151184565) (lf 6510272537) (lf 17114783927)))) (node (node (node (node (lf 1204359) (lf 8255135803) (lf 1204359) (lf 1204359)) (node (lf 18144022437905) (lf 117659019165736) (lf 18144022437905) (lf 18144022437905)) (lf 12685107355) (lf 9224371956933029675162)) (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (lf 56628540137479) (lf 140200686117051) (lf 6913040483)) (node (node (lf 86321931657349) (lf 3506497) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488437388) (lf 127008023109831) (lf 16712016073)) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (lf 11363716799950764785684) (lf 8781650092566125265038) (lf 2007251))) (node (node (node (lf 11074183301) (lf 139105067049149) (lf 11074183301) (lf 11074183301)) (node (lf 88521357598865) (lf 138550679928886) (lf 88521357598865) (lf 88521357598865)) (lf 68723839311925) (lf 139103322218653)) (node (node (lf 95118293082253) (lf 3244315) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 9371810785588751483038) (lf 9003074085041038983332)) (node (node (lf 47832446984211) (lf 3359063) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 128107132035271) (lf 15906480301)) (node (node (lf 51129505521685) (lf 83572547584016) (lf 51129505521685) (lf 51129505521685)) (lf 11437512784544503578662) (lf 15101206729) (lf 8121131061))) (node (node (node (lf 13355786375) (lf 115457138711701987074490430) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671624773776) (lf 136352864600136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 69825364353055)) (node (node (lf 82209907429036952849072136) (lf 3457321) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101716705222793) (lf 106115691389089) (lf 9076870068535266164902)) (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (lf 11215908654132681342992) (lf 1679437) (lf 140203773452495)) (node (node (lf 8117414157133615939724) (lf 109961363914776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719541) (lf 52232641372183) (lf 8523800679))) (node (node (node (lf 22541666230281) (lf 70926889590881) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905424130181) (lf 136354475212896) (lf 125905424130181) (lf 125905424130181)) (lf 35738356244511) (lf 140202699579551)) (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (lf 4094042157) (lf 112713432342661) (lf 15638257893)) (node (node (lf 88520954929301) (lf 3211631) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 1695823) (lf 974965)) (node (node (lf 122606352326807) (lf 125354795368476) (lf 122606352326807) (lf 122606352326807)) (lf 106115288604825) (lf 8120967241) (lf 2039929)))) (node (node (node (node (lf 2483101701) (lf 17114816731) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293663) (lf 139649252048936) (lf 53330676293663) (lf 53330676293663)) (lf 12550824091) (lf 68725987057741)) (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 106115691307167) (lf 59930430971941)) (node (node (lf 702645114753925252) (lf 3227973) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719375) (lf 1035941177416278150) (lf 9150634525732254580904)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447589) (lf 53331750363153) (lf 2023635))) (node (node (node (lf 1105927) (lf 1139548161054703804) (lf 1105927) (lf 1105927)) (node (lf 123708011454623) (lf 117660629778496) (lf 123708011454623) (lf 123708011454623)) (lf 33538661785629) (lf 1135030266232520860)) (node (node (lf 918828891648401540) (lf 3440927) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727649128485) (lf 35738356260913) (lf 61029808136231)) (node (node (lf 47832446984199) (lf 3211609) (lf 47832446984199) (lf 47832446984199)) (lf 12819226767) (lf 936859236700815496) (lf 1135037413527748780)) (node (node (lf 88521223397525) (lf 105562780467216) (lf 88521223397525) (lf 88521223397525)) (lf 93696104730988573316399126) (lf 1728595) (lf 16980582645))) (node (node (node (lf 11208417415) (lf 1148555360443678942) (lf 11208417415) (lf 11208417415)) (node (lf 29139809902597) (lf 1835104) (lf 29139809902597) (lf 29139809902597)) (lf 139101174472861) (lf 123710025195679)) (node (node (lf 7674638247921714299016) (lf 3195179) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560081976655523119240) (lf 106115557105825) (lf 57731273498697)) (node (node (lf 118208171532423) (lf 3539301) (lf 118208171532423) (lf 118208171532423)) (lf 12953460911) (lf 7315497029) (lf 16040960209)) (node (node (lf 52229017165851) (lf 125354526933016) (lf 52229017165851) (lf 52229017165851)) (lf 106115288719529) (lf 1108007568553951430) (lf 7986798647))) (node (node (node (lf 79791760533807327459983364) (lf 14167680482238421270592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 136354743648356) (lf 125906229436549) (lf 125906229436549)) (lf 69823350956087) (lf 9371950412022486253726)) (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (lf 7315365933) (lf 112163609419908) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959873587) (lf 5302181903) (lf 1007735)) (node (node (lf 122608365592719) (lf 100066161770526) (lf 122608365592719) (lf 122608365592719)) (lf 7084382990303170461848) (lf 1549291054145536024) (lf 136905708437736)))) (node (node (node (node (lf 4630814725) (lf 2072701) (lf 4630814725) (lf 4630814725)) (node (lf 53328528777233) (lf 105565330604086) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026805) (lf 12839366271999406604316)) (node (node (lf 7379454317793297612932) (lf 3277079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127004935774343) (lf 140200551866551) (lf 130307766132933)) (node (node (lf 30238247673875) (lf 3227975) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 40136939708425) (lf 59930162339885)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 9002857885867424759972) (lf 15101206735) (lf 2056371))) (node (node (node (lf 2617368583) (lf 1139544861982818492) (lf 2617368583) (lf 2617368583)) (node (lf 123705863938193) (lf 136352327729216) (lf 123705863938193) (lf 123705863938193)) (lf 95509714830349899919622172) (lf 69825498701915)) (node (node (lf 87420906365063) (lf 3195173) (lf 87420906365063) (lf 87420906365063)) (lf 10920940892388331913224) (lf 11806492703664705601584) (lf 108203214782563847118569510)) (node (node (lf 100615582834835) (lf 3178845) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 1044949476249731208) (lf 1648378493358686254)) (node (node (lf 86322065875085) (lf 126453501706256) (lf 86322065875085) (lf 86322065875085)) (lf 105015642742935) (lf 14430134419) (lf 16980549813))) (node (node (node (lf 13745036271623) (lf 1148553160883421374) (lf 13745036271623) (lf 13745036271623)) (node (lf 55528894275589) (lf 2064508) (lf 55528894275589) (lf 55528894275589)) (lf 139100905906333) (lf 140202833862863)) (node (node (lf 1204243) (lf 3326251) (lf 1204243) (lf 1204243)) (lf 385069) (lf 869299194305052832) (lf 57731273269289)) (node (node (lf 7895918115861830975622) (lf 3457383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879686313) (lf 15906513101) (lf 15906513073)) (node (node (lf 86441664369572614550798350) (lf 86871887822876) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614297257) (lf 1108007568553853078) (lf 16712130775))) (node (node (node (lf 92919001325703) (lf 3227907) (lf 92919001325703) (lf 92919001325703)) (node (lf 1026919682631049348) (lf 138553901154406) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 34638576148511) (lf 123710025212065)) (node (node (lf 15944596496389) (lf 3359035) (lf 15944596496389) (lf 15944596496389)) (lf 11879686285) (lf 56629748359175) (lf 136904835915945)) (node (node (lf 828750302635278472) (lf 3252619) (lf 828750302635278472) (lf 828750302635278472)) (lf 12148170899) (lf 14966989007) (lf 1007699)) (node (node (lf 8191210140627843104910) (lf 117658348077086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9150449853405299277976) (lf 6376087635) (lf 136905708339384))))) (node (node (node (node (node (lf 141838207991812) (lf 8389615675) (lf 141838207991812) (lf 141838207991812)) (node (lf 18144022470673) (lf 138549069316126) (lf 18144022470673) (lf 18144022470673)) (lf 94905178124558541550665754) (lf 14967070875)) (node (node (lf 110510650499205) (lf 3326211) (lf 110510650499205) (lf 110510650499205)) (lf 56628540153895) (lf 69823216672799) (lf 123709957996704)) (node (node (lf 86321931657363) (lf 3408193) (lf 86321931657363) (lf 86321931657363)) (lf 12684992653) (lf 127008023060679) (lf 136904835899593)) (node (node (lf 50029859676187) (lf 3473785) (lf 50029859676187) (lf 50029859676187)) (lf 33538661720085) (lf 13893165199) (lf 2023669))) (node (node (node (lf 10000375941) (lf 114852675792889672658419772) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 125356540198966) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860061) (lf 139103053766813)) (node (node (lf 86321394720901) (lf 3490073) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487942) (lf 140200551768223) (lf 8707908163813707907236)) (node (node (lf 30238247673863) (lf 3244363) (lf 30238247673863) (lf 30238247673863)) (lf 11879702695) (lf 114912455614661) (lf 15906676909)) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 114912724066449) (lf 2007157))) (node (node (node (lf 9597689991) (lf 115457138711704186634747966) (lf 9597689991) (lf 9597689991)) (node (lf 123708011454609) (lf 123158724870216) (lf 123708011454609) (lf 123708011454609)) (lf 139100906021045) (lf 69825364451359)) (node (node (lf 927837190414786694) (lf 3375401) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716168319113) (lf 106115691421873) (lf 9076870068535266394278)) (node (node (lf 100615582834823) (lf 3318163) (lf 100615582834823) (lf 100615582834823)) (lf 26941055115281) (lf 1794253) (lf 17114718415)) (node (node (lf 6936696433977169445004) (lf 86871619387416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076626847213796245654) (lf 6376054807) (lf 8121147495))) (node (node (node (lf 22541129293829) (lf 70927023808609) (lf 22541129293829) (lf 22541129293829)) (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (lf 12483674284) (lf 55530236715013) (lf 13282196222757368004680)) (node (node (lf 1677910025) (lf 3309933) (lf 1677910025) (lf 1677910025)) (lf 11879653521) (lf 14832738445) (lf 130857723101360)) (node (node (lf 122606352326811) (lf 109961632350236) (lf 122606352326811) (lf 122606352326811)) (lf 101716973658265) (lf 8120885321) (lf 16577781975)))) (node (node (node (node (lf 9798992004) (lf 17114833147) (lf 9798992004) (lf 9798992004)) (node (lf 35736342749209) (lf 123156577386536) (lf 35736342749209) (lf 35736342749209)) (lf 16845873339) (lf 1810525)) (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (lf 10846928735012546469894) (lf 106115691372719) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3522881) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 118211393151111) (lf 16712016041)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 11363716796102272647188) (lf 1712209) (lf 2007219))) (node (node (node (lf 13221666949) (lf 139104664527037) (lf 13221666949) (lf 13221666949)) (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 35738221912093) (lf 139103053652125)) (node (node (lf 112710479126669) (lf 3277083) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241189) (lf 9371810785588483047582) (lf 1892455)) (node (node (lf 30238650327047) (lf 3424599) (lf 30238650327047) (lf 30238650327047)) (lf 12819226791) (lf 114912455614601) (lf 139104127590605)) (node (node (lf 51131384602653) (lf 85771570872336) (lf 51131384602653) (lf 51131384602653)) (lf 11437512784544503578646) (lf 123709085524113) (lf 8389566565))) (node (node (node (lf 10134610055) (lf 115457101795695841518534718) (lf 10134610055) (lf 10134610055)) (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 105784551419033653416149022)) (node (node (lf 97317584773257) (lf 3506473) (lf 97317584773257) (lf 97317584773257)) (lf 128105521160329) (lf 106115691323553) (lf 9076870067985174806694)) (node (node (lf 118208171532435) (lf 3375461) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783081) (lf 5436448837) (lf 140203773452463)) (node (node (lf 8117414155484147122316) (lf 1245208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101717107974313) (lf 103367511432038389123694614) (lf 8523800663))) (node (node (node (lf 40133852274697) (lf 70926889590849) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (lf 69823350956091) (lf 140202699514015)) (node (node (lf 14161207443) (lf 3522869) (lf 14161207443) (lf 14161207443)) (lf 7315267629) (lf 125907571875973) (lf 136904835916005)) (node (node (lf 101715631349911) (lf 3244399) (lf 101715631349911) (lf 101715631349911)) (lf 3691421747) (lf 7449747535) (lf 1007733)) (node (node (lf 87421577519247) (lf 126454307012636) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184553) (lf 6510157849) (lf 8658034793)))) (node (node (node (node (lf 4630585349) (lf 17114816699) (lf 4630585349) (lf 4630585349)) (node (lf 18143888220177) (lf 109963242962996) (lf 18143888220177) (lf 18143888220177)) (lf 16845856923) (lf 53332555702301)) (node (node (lf 6198790635083801870468) (lf 3457297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 140200686117039) (lf 107598678076773038304280644)) (node (node (lf 810733704834072708) (lf 3293509) (lf 810733704834072708) (lf 810733704834072708)) (lf 7449485359) (lf 1035945575865442438) (lf 1941613)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 123709085573321) (lf 2023603))) (node (node (node (lf 1543577607) (lf 1139548161054572732) (lf 1543577607) (lf 1543577607)) (node (lf 88521223381137) (lf 123158187999296) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810925) (lf 1135028616763637916)) (node (node (lf 918828892453732493) (lf 3490079) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940892388331929636) (lf 70922862583869) (lf 108203214782563847118798918)) (node (node (lf 84023517438318590189256710) (lf 3227993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 88521223397517) (lf 109960827043856) (lf 88521223397517) (lf 88521223397517)) (lf 105015777091751) (lf 5839151123) (lf 16712114405))) (node (node (node (lf 13355901063) (lf 1148555360443678910) (lf 13355901063) (lf 13355901063)) (node (lf 55528894308389) (lf 1867876) (lf 55528894308389) (lf 55528894308389)) (lf 103915996946589) (lf 123710025162959)) (node (node (lf 7674638256168252850316) (lf 3244331) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560118005452542083208) (lf 106115288670369) (lf 57731273498665)) (node (node (lf 118209782210711) (lf 3359079) (lf 118209782210711) (lf 118209782210711)) (lf 11879702673) (lf 7315628109) (lf 16040960177)) (node (node (lf 52229017165847) (lf 126454038577176) (lf 52229017165847) (lf 52229017165847)) (lf 106115288719513) (lf 999917328870719638) (lf 7986667575))) (node (node (node (lf 84122371432583) (lf 3162371) (lf 84122371432583) (lf 84122371432583)) (node (lf 810742502202318980) (lf 138553766936676) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356146207) (lf 1843297)) (node (node (lf 15944596496403) (lf 3473719) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238059478307602444) (lf 125358017388676) (lf 15638257865)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 7449862223) (lf 974931)) (node (node (lf 7010483411371519295630) (lf 105563719991326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9150449853405433594024) (lf 1549304248285069336) (lf 1121531563521933496)))) (node (node (node (node (lf 9463472261) (lf 70926889607277) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293661) (lf 109963377180726) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 12839492374438441861148)) (node (node (lf 7379454317793767399558) (lf 3293463) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 100617059360903) (lf 140200551866527) (lf 130307766132901)) (node (node (lf 47830433718291) (lf 3293511) (lf 47830433718291) (lf 47830433718291)) (lf 4228243471) (lf 5436416071) (lf 1639370194458083372)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 9002857885867424759956) (lf 123709085573265) (lf 1859795))) (node (node (node (lf 4764852231) (lf 2089087) (lf 4764852231) (lf 4764852231)) (node (lf 123708011454621) (lf 138551351017536) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 69825498701911)) (node (node (lf 96217938927759) (lf 3309861) (lf 96217938927759) (lf 96217938927759)) (lf 97318121824421) (lf 11806492703664705601568) (lf 131407277777095)) (node (node (lf 118207768879251) (lf 3293533) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 647245) (lf 1648386740299874350)) (node (node (lf 103914386186381) (lf 136349106503696) (lf 103914386186381) (lf 103914386186381)) (lf 135802505322663) (lf 14698569875) (lf 16443547829))) (node (node (node (lf 22541129293831) (lf 9408965512754617893054) (lf 22541129293831) (lf 22541129293831)) (node (lf 10773132750418941878276) (lf 2080894) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 7084401006900703232156) (lf 123710025097375)) (node (node (lf 1543675923) (lf 3391789) (lf 1543675923) (lf 1543675923)) (lf 163831125229612) (lf 869299194036617376) (lf 66527500738633)) (node (node (lf 7896026205551422750854) (lf 3539303) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766673) (lf 14832738501) (lf 15638077617)) (node (node (lf 86441664369572614550765582) (lf 92369446043676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297241) (lf 9076798001593970114710) (lf 16712130743))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 123709958095056)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (lf 15906250925) (lf 56630687883271) (lf 128108608430249)) (node (node (lf 828750302635262088) (lf 3375481) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550856883) (lf 16040730831) (lf 1007667)) (node (node (lf 8191210140627843072142) (lf 123155906297886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1531963) (lf 14967087323) (lf 136905574121656))))) (node (node (node (node (node (lf 1106053) (lf 8523833435) (lf 1106053) (lf 1106053)) (node (lf 35736342749213) (lf 139648580960286) (lf 35736342749213) (lf 35736342749213)) (lf 12819341499) (lf 14698569883)) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (lf 56627600613383) (lf 106115691405495) (lf 123709823778976)) (node (node (lf 99516071190675) (lf 3440961) (lf 99516071190675) (lf 99516071190675)) (lf 15906349229) (lf 118210990497927) (lf 136904835899561)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 16040845519) (lf 2056437))) (node (node (node (lf 11074117765) (lf 114852675792889672658288700) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631633) (lf 126456051843126) (lf 88521357631633) (lf 88521357631633)) (lf 35738221977645) (lf 139103322218701)) (node (node (lf 95117487743109) (lf 3522841) (lf 95117487743109) (lf 95117487743109)) (lf 1035927981531652230) (lf 7084410014100092207262) (lf 9003056068993060733092)) (node (node (lf 47832447000599) (lf 3293515) (lf 47832447000599) (lf 47832447000599)) (lf 12819243183) (lf 128106595147973) (lf 16980484301)) (node (node (lf 33537051025429) (lf 3211649) (lf 33537051025429) (lf 33537051025429)) (lf 34638307581975) (lf 15101206733) (lf 8389599349))) (node (node (node (lf 10134560903) (lf 115457138711704186634616894) (lf 10134560903) (lf 10134560903)) (node (lf 7084274890716363292816) (lf 125357748158536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 69825364418639)) (node (node (lf 927837191354310790) (lf 3408169) (lf 927837191354310790) (lf 927837191354310790)) (lf 128105521160357) (lf 106115691421857) (lf 8781695141208057757862)) (node (node (lf 118207768879239) (lf 3342687) (lf 118207768879239) (lf 118207768879239)) (lf 35737416572945) (lf 1794255) (lf 17114718383)) (node (node (lf 8117288054694580748428) (lf 92369177608216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9076653869361651826838) (lf 5839052823) (lf 8121147479))) (node (node (node (lf 22541666164741) (lf 70927023808577) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517145063557) (lf 125359358771296) (lf 99517145063557) (lf 99517145063557)) (lf 1564735) (lf 140202699579599)) (node (node (lf 14161191059) (lf 3424565) (lf 14161191059) (lf 14161191059)) (lf 1417261) (lf 1459208065542299652) (lf 13282196222757367775272)) (node (node (lf 1677893641) (lf 3342701) (lf 1677893641) (lf 1677893641)) (lf 12953460881) (lf 15906480269) (lf 130857454665904)) (node (node (lf 88521357582479) (lf 1277980) (lf 88521357582479) (lf 88521357582479)) (lf 136901614280873) (lf 5839069209) (lf 16577781943)))) (node (node (node (node (lf 1089541) (lf 16980599003) (lf 1089541) (lf 1089541)) (node (lf 35736342749201) (lf 125355600674856) (lf 35736342749201) (lf 35736342749201)) (lf 12819325083) (lf 68725987057755)) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 10847144907794660253702) (lf 106115691372703) (lf 15436906723)) (node (node (lf 99516071190661) (lf 3547567) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 127008023044231) (lf 15638012073)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (lf 93091568025196665124454420) (lf 53331750395977) (lf 2056439))) (node (node (node (lf 13221798021) (lf 139104127525053) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954585) (lf 109964048269376) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 1135030266232520908)) (node (node (lf 112710479093893) (lf 3490077) (lf 112710479093893) (lf 112710479093893)) (lf 57727649128487) (lf 9371806279240076607646) (lf 61029942616103)) (node (node (lf 47830836371463) (lf 3473751) (lf 47830836371463) (lf 47830836371463)) (lf 11745419407) (lf 128106595147913) (lf 139104127590573)) (node (node (lf 85837127663781805736280084) (lf 86871082516496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437512780695877238806) (lf 14027399313) (lf 8389566517))) (node (node (node (lf 11208351879) (lf 140204310388927) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 139651399532616) (lf 29140078370853) (lf 29140078370853)) (lf 106115557073053) (lf 123710025195735)) (node (node (lf 6493974569610265067656) (lf 3522857) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6789194545579406164104) (lf 106115557171377) (lf 1908841)) (node (node (lf 118209782145171) (lf 3391845) (lf 118209782145171) (lf 118209782145171)) (lf 11879702697) (lf 7315529805) (lf 1144045712428351662)) (node (node (lf 8117414157133615890572) (lf 117657945423896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101717107974297) (lf 122609976631495) (lf 8523800631))) (node (node (node (lf 40134926016521) (lf 70926889394241) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 8265145767599913156766)) (node (node (lf 14161240211) (lf 3359031) (lf 14161240211) (lf 14161240211)) (lf 4094009381) (lf 125907840311429) (lf 128108608659657)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 6375989319) (lf 958563)) (node (node (lf 105014032031887) (lf 138548935098396) (lf 105014032031887) (lf 105014032031887)) (lf 136902151184537) (lf 8120967193) (lf 13872528070710259515496)))) (node (node (node (node (lf 2483200005) (lf 16846119099) (lf 2483200005) (lf 2483200005)) (node (lf 35736342732825) (lf 1474612) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029082) (lf 68725987057693)) (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100616656707719) (lf 140200686117023) (lf 107598678076773038304280612)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 1646665) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 14027448521) (lf 2056419))) (node (node (node (lf 4764803079) (lf 1139548160517701820) (lf 4764803079) (lf 4764803079)) (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 1135030266232406172)) (node (node (lf 918828892453707908) (lf 3522847) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940888539839889416) (lf 35738356162593) (lf 108203214782563847118798886)) (node (node (lf 84023517546408279781031942) (lf 3277145) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452239) (lf 1044945627757707400) (lf 69826438291535)) (node (node (lf 103914654638235) (lf 1179664) (lf 103914654638235) (lf 103914654638235)) (lf 105015777091735) (lf 6107586579) (lf 16712114357))) (node (node (node (lf 13356032135) (lf 1148555360443547838) (lf 13356032135) (lf 13356032135)) (node (lf 55528088969221) (lf 1884262) (lf 55528088969221) (lf 55528088969221)) (lf 139100905971885) (lf 140202833862871)) (node (node (lf 7674638256168252850312) (lf 3260715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560118009301034123400) (lf 869299194305118384) (lf 66527500755017)) (node (node (lf 118209782145159) (lf 3408231) (lf 118209782145159) (lf 118209782145159)) (lf 106114751766697) (lf 14027432133) (lf 16040927409)) (node (node (lf 17044242358287) (lf 136349643374616) (lf 17044242358287) (lf 17044242358287)) (lf 136902151184567) (lf 1108007568553951382) (lf 17114800375))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 1026915284316102788) (lf 139653278580836) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823350956079) (lf 6510321697)) (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 1630279) (lf 15638257833)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 12282405043) (lf 7449731087) (lf 974899)) (node (node (lf 8191075032088930599054) (lf 109961766567966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9150418326558640242840) (lf 1794139) (lf 136905708437688)))) (node (node (node (node (lf 10000343173) (lf 70926889492573) (lf 10000343173) (lf 10000343173)) (node (lf 35736342700049) (lf 1490998) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311931) (lf 12839492374438441746460)) (node (node (lf 7379454317793767399556) (lf 3326231) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 127005875364007) (lf 105015642808479) (lf 130307497435301)) (node (node (lf 17044108140551) (lf 3342663) (lf 17044108140551) (lf 17044108140551)) (lf 7449600047) (lf 5436416069) (lf 1639378441399271468)) (node (node (lf 981886983952629915) (lf 3441023) (lf 981886983952629915) (lf 981886983952629915)) (lf 9002839869819446395028) (lf 14027448465) (lf 1859763))) (node (node (node (lf 2617434119) (lf 69827243663423) (lf 2617434119) (lf 2617434119)) (node (lf 106113677861009) (lf 139650862661696) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187741) (lf 69825498701903)) (node (node (lf 113810124972175) (lf 3211559) (lf 113810124972175) (lf 113810124972175)) (lf 101716705222823) (lf 96718788228421268288176160) (lf 128108608413863)) (node (node (lf 87421443301511) (lf 3211615) (lf 87421443301511) (lf 87421443301511)) (lf 26941189333009) (lf 745549) (lf 17114718439)) (node (node (lf 121506840682645) (lf 138548129792016) (lf 121506840682645) (lf 121506840682645)) (lf 7010591510958326464662) (lf 119861130453138) (lf 1135043461982748852))) (node (node (node (lf 22541666164743) (lf 70927023841401) (lf 22541666164743) (lf 22541666164743)) (node (lf 10773348923201055662084) (lf 125358687682646) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 9298023808194401697948) (lf 140202833862815)) (node (node (lf 1812111379) (lf 3457327) (lf 1812111379) (lf 1812111379)) (lf 1433773) (lf 869298094524989600) (lf 66527500738601)) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (lf 12953460909) (lf 15906480325) (lf 130857723298000)) (node (node (lf 88521357615255) (lf 98966515908636) (lf 88521357615255) (lf 88521357615255)) (lf 106115288703145) (lf 6510272585) (lf 17114783975))) (node (node (node (lf 110512261111943) (lf 3260675) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239724216359) (lf 138555109113976) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 1013431976714698912)) (node (node (lf 29138736029701) (lf 3522875) (lf 29138736029701) (lf 29138736029701)) (lf 12684992677) (lf 12027664488512367419398) (lf 16712016101)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 12282388627) (lf 14027448463) (lf 811059)) (node (node (lf 8191210140077751713934) (lf 125354929586206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228358203) (lf 16846135515) (lf 2056315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a1610384710979 0x294a543c5eb1481 0x2a2e5288a898bc2 0xefe1df8795078d) (w 0xe661cc878d0745 0xf1e088826d08aa 0xe62546c3770785 0x211a547c11104ce)) (q (w 0x1f3c2428a919002 0xbfc18081c49527 0x122c24a82e4952b 0x1dd43bd88468917) (w 0x1dee4c9894e8eeb 0x20de41d8787106d 0x20ee3f086670ba5 0xeba495c99b1255))) (q (q (w 0x23ba4a7c6b90efe 0x21845494a979336 0x264c4c84a998c82 0x15842ae81cc9537) (w 0x1a943c486aa953b 0x120c13f83aa8d4b 0x22e446a825f05ba 0x21d443d887710fa)) (q (w 0x1b12355c7cf000a 0x214a54fc7950f3e 0xeb2550c7930f32 0x2a964238aa38efa) (w 0x1974553c6530a91 0x2aae1b683ac9553 0x20344184aad8262 0x2ac63f085d6955f)))) (q (q (q (w 0x266c4cc4ab38286 0x62c08481c4956b 0x4e409f800c956f 0x17543c985da9573) (w 0x2aee32a85010bab 0x10a455ec0fd0715 0x2abe3d98aae957f 0x2b0652d872114a9)) (q (w 0x29fa561c3e70ff1 0x20c2562c7b70f76 0x8bc0bd4ac78f1e 0x122424982e49593) (w 0x2b2e116817a8913 0x25f2566c68b0d69 0x20d2567c9991336 0x264c4824ad1901a))) (q (q (w 0x1ff43c287fa95a7 0x2b564c689228ffb 0x2b5e121822d13f9 0x19f256cc3eb02f6) (w 0x1eec5684adb8b56 0x1e0a56fc44d15bb 0x1ff24bac88f12ea 0x219c4234ae18e22)) (q (w 0x2b9625282e495c7 0x28d2473c98311cd 0x27d2506ca0d15b2 0x5ec5068243045e) (w 0x256c4b9892e941b 0x2b9e54b88e295b3 0x128c1e14ae98756 0x1c843504aeb8fc6))))) (q (q (q (q (w 0x2bbe38486a095db 0x2522578c88f11c5 0x2b4c47249499296 0x2bd628285d895e7) (w 0x175a57bc7b30fed 0x20344194af98cb2 0x19ac28385da95f7 0x141c2ea45db8fc2)) (q (w 0x2bfe239884695fb 0x2bf2580c3e715c1 0x266c4814b038cae 0x2c1e11b89da960b) (w 0x1ff2584ca971205 0x1e541ce4b0b8e16 0x226644c8134961b 0x2972587c35705c9))) (q (q (w 0xc641d54b118916 0xd8c26f4319863a 0x2c4e11281f6863b 0x1a1a58ac8ef0755) (w 0x2c40e54b178b56 0x2c6e1b6838c9633 0xe1e1c88771070d 0x22721c8c721106d)) (q (w 0x1e6c41948839106 0x222c457489d8f1a 0x22be3d98a589117 0x285a58ecac1106d) (w 0x25144934b1f8f76 0x2c8616e854111b2 0x1fda591c7db0fed 0xdec1ce4b258fba)))) (q (q (q (w 0x2ca61b184d6964f 0xe62595c5070019 0x113441a4b2d84c2 0x221c46d4b2f8f76) (w 0x2ba458d48db85ba 0x2cc63c585d895d3 0x2cce472899312fd 0x2ba61b687c915d1)) (q (w 0x1a6259ac7e30785 0x1eec41a4b378efe 0x1f345404b3988b2 0x2cf623384c09677) (w 0x285a559c66b1565 0x2d064f38b3f821a 0x2d0e29b85570a71 0xb9244fc887113d))) (q (q (w 0x264c4724b4585ee 0x2d263938836968f 0xdfc0064b4b8c5a 0x2d3e22c839c969b) (w 0xb925a8c291077d 0x2c144cc4b538936 0x294c1218a30960b 0x2d5e1b182d896ab)) (q (w 0x28d25acc7a10bb1 0x27f25adc239046e 0x20da5aec239044a 0x260c4c04b5f8e2a) (w 0x1fbc5b1c90716c3 0x2bf25b3c4c116cb 0x19642ea4b698c9e 0x2db64cd895496d7)))))) (q (q (q (q (q (w 0x201c4234b6f929a 0x2dce390875e96e3 0x2dd63c987a10789 0x182a5b7cb6f0d71) (w 0x3940fa4b77901e 0x2dee313867c96f3 0x1f8c1e24b7d8b4e 0x236646c82dc96ff)) (q (w 0x1a125c0c7d70fed 0xb5a5c1c22f0cbe 0x2ce25c2c6fd0536 0x160c3a74b398c56) (w 0x2e262af875e970f 0x1f9c2848b4d0789 0x15742a44b4d8532 0x1a1434385810bfa))) (q (q (w 0x2e363c688309717 0x2e3e2de81930c15 0x1da25c8c36309b9 0x23c25c9c72906b6) (w 0x2e5647283ad1112 0x2e5e11b810d02f9 0xf125cccab913f1 0x1eec5a74b9b8fd2)) (q (w 0xd8c16b4b4f86ee 0x114c26f4b9d8e1e 0x2c2425e4b9f846e 0x2e8e47389949743) (w 0x209a4cac9831329 0x2e961c38ba39746 0x1e8a5d3c617104d 0x141452845ff8bfe)))) (q (q (q (w 0x5d25d4c5ed1482 0x1f643f94bab811e 0xcec10084c2975b 0x2ec6047817a975f) (w 0x263a5d9c7150ec5 0x19dc4134bb5952e 0x266c481898f097a 0x11cc3e783ab11de)) (q (w 0x2ed41d546779002 0x200423987cf104e 0x2ed61f48a1691df 0xf7450f4bb7939a) (w 0x11cc1d54bb9939a 0x11cc5d083aa9777 0x2b4c4c84bbd8f9e 0x19da5dfc4bd15a7))) (q (q (w 0x28c452e886f0856 0x2f06196885506da 0xf741f882a3143e 0x296c50b89cd07de) (w 0x1e1c3d287b30f6e 0x1f645d487fd0fe6 0x1b0435f805704fa 0xa8c5e08a5a9753)) (q (w 0xfc43c387a50f66 0x2ee45db83ef07ba 0x273413e87fd0fe6 0x23944c988c69783) (w 0x45c07981789787 0x2f1e085817c978b 0x2f264648983120d 0x1afc02b87d91781))))) (q (q (q (q (w 0x2ea65d485e30d82 0x14ea5e0c8170f45 0x2e8c1c44bcb8b46 0x2f3610989c49747) (w 0x2f3e2a08ad512d5 0x93415a4bd18e76 0x24b64c1892c97a7 0x214a5eac4790981)) (q (w 0x260c4794bd7901a 0x211c1d588f3933e 0x2f6e03789aa97b3 0x1446a897b10f5) (w 0x2f7e22b82e497bb 0x2f7a464c9831191 0xdb41c44bdf888a 0x2f8e1bb839e97c3))) (q (q (w 0x2f960c786250c15 0xeaa5f3c72d0d41 0x2fae3e78be986da 0x111e223845b05c9) (w 0x3c2442c8871109 0xbfc172488786f6 0x2a341cf839d0932 0xdf43d14bed86ee)) (q (w 0x2c9e0848b2697df 0xb925f8c2550569 0x11cc5f54bf386fa 0x2fd640787a297d7) (w 0x1f3c320848517b1 0x13625fbc80110c2 0x106426d4bf9890e 0x2ff65df882697f7)))) (q (q (q (w 0xe2c5ffcaf30979 0x15e439585489803 0x1d7a601c7670ec2 0x1fca602c76705fa) (w 0x2ab2603c8550f0e 0x30143994aad8faa 0xafc1514c098ebe 0x20541724c0b864a)) (q (w 0x303e5698824981b 0x304621587af0986 0x2b0a453c88d114d 0x21ec0024ac38f6e) (w 0x223c58a487b90fa 0x223e3da86a090fb 0x2c56196832509ad 0x1d843b3855b0e65))) (q (q (w 0x30560c681f89827 0x208a60bc5b91781 0x2fcc1e14c198aa6 0xe6a60ec29f1837) (w 0x22344674c1f86ee 0x23e644688f8919f 0xb72446c88d11d9 0x9bc60f48ed97ba)) (q (w 0x2f8e1e88be297bb 0xeaa46ac8d505b9 0x24942a04c218efe 0x308e21e82e4924b) (w 0x309622a844305c9 0xe72613c7210d45 0xbfc1ce4c298056 0x2eee3e78bba9857))))))) (q (q (q (q (q (q (w 0x2a32616c3d1183d 0x1cbc3514c2f87a2 0x30ce3be88469863 0x21d643b88750009) (w 0x238a43bc9050985 0x25cc4654c359256 0x30de0c785489197 0xec261cc37d082d)) (q (w 0x1a9a61dc7d508e2 0x203442a4bd397a6 0xec43bb83a8987b 0xec61b683ae8753) (w 0x2ef4239877117f9 0x1b8415b4bfd9002 0x2e845f44c3f84aa 0x310e05580d49883))) (q (q (w 0xe2c622c77d104d 0x222644488e51322 0x2eca454c98b1151 0xdac1e148e58676) (w 0x2ece1b080d49323 0x2172623c18b01e1 0x266c4624c49893a 0x31361f887fc9897)) (q (w 0x2fa2072c0e503ed 0x2ffc1c44c4f88e2 0x105420987a297ff 0x150456a893e8827) (w 0x24fe40a8c48882b 0x130a56ac32f0189 0x10dc4f14c49868e 0xfa43db87f898a3)))) (q (q (q (w 0x308e2248c2298a7 0x117e22f82e108c9 0x15c151832d180d 0x204c6018c0c88cb) (w 0x315e573838a98ab 0x31662608b090751 0x1ecc3da82e11825 0x215432f87f3094e)) (q (w 0xa541f68c5510a6 0x1f6435f8c0b08ca 0x2ea452980570d82 0x11941da8c0688cb) (w 0x1fec36086bf0fb2 0x119652e86bf0fb2 0x1afe3db83d10fe9 0x7f40fc8585186d))) (q (q (w 0x196433f46c19552 0x301e2bc867e8ff7 0x130a605c8cf0569 0x211a61bc431042e) (w 0x1a5a62ac64908f2 0x1d8262dc38d0efe 0x31a62ec7670ab6 0x1c415c4c5f865e)) (q (w 0x318e38587f898c3 0x1e54419869d0735 0x1edc3fe87f70f1e 0x319607181128d3b) (w 0xe6a633c6ff0fe9 0xbf4419879b05ee 0x31a61a984dc85fb 0x31ae0c181851641))))) (q (q (q (q (w 0x31b61af87510615 0x12aa637c983133d 0xb92638c2df05c2 0x1edc5914c738e9a) (w 0x31de32a85d298eb 0x30a61bb8c291859 0x31e62dc864f0ba5 0x53c63dc5bb0bb1)) (q (w 0x18a458c4c7d8fd2 0x31fe0a7800c9633 0x320626f82f70731 0x1fa4248865710ad) (w 0x1c403589b49907 0x10fc22782e4936b 0x113e32f8856887f 0x137a642c35f05c9))) (q (q (w 0x9dc1cd4c8786be 0x137a644c2e106f2 0x15c1e24c8b847a 0x1ce45904c8d80aa) (w 0x16ac29d4c8f8e6e 0x324e37987fc9923 0x1fe264ac68d0d89 0xcb41524c978df2)) (q (w 0x1e845ba83c31933 0x3276024817a9937 0xf141e18c8d1931 0xe7a64cc1490bb2) (w 0x327e087817d0042 0x1732650c6491525 0x23d449783b30f02 0x21343be83b2925f)))) (q (q (q (w 0x260c4b9899f11ea 0x10fa1d9c95912b6 0x213626e84df091a 0xd4c172843f17f1) (w 0x308a5fcc84d06be 0x11246434ca386a6 0x4c4324892e990f 0x1684343492f890a)) (q (w 0x2bc44cc4ca58c4e 0x2bc638a88329333 0x1222637cc6f12b1 0x329e26c84df06be) (w 0x1a124adc97312b5 0x19643424ca98b36 0x166c32a86849957 0x32be3148686995b))) (q (q (w 0x188c3404cb18b4e 0x312c4aa4cb38c9e 0x173461a838e92ab 0xe3e2da837101f2) (w 0x2f1a61ac70b1481 0x25cc4a84c4b8112 0x5ec00f817692a3 0x32de3da87f8996b)) (q (w 0x321265cc10d0731 0x136426f8487091a 0x32ee14f83c0990b 0x209c4c0c9951301) (w 0x32f624382e4932b 0xf0265fc18d082d 0xe62660c7e30922 0x2922661c01f0042)))))) (q (q (q (q (q (w 0x296a662c6e30db2 0x14c1514cc78f4e 0x20ca664c32d0776 0x217c52d4ccb8e42) (w 0x2d161938b44999b 0x2d12667c04b0d91 0x137c1ce83a306f2 0x33463cb88548747)) (q (w 0x31a2669c7df0d9a 0x1e7c1cd4cd58916 0x1cfc4294cd78f12 0x1e243cf839e99b3) (w 0x33762ad868699b7 0x337e38085ab0ecd 0x1d92442c8850009 0x33861a984dd066a))) (q (q (w 0x1b22671c6570ba9 0x339634686eb0fca 0xf12673c0490789 0x12346114ce98542) (w 0x7f2675c4df09ba 0x1f3462a4ced817a 0x33c620384aa99df 0xf043a3873f0549)) (q (w 0x2d4a679c7e310aa 0x9cc1cf4b538942 0xcc41e04cf58f7a 0x2a3419683c499ef) (w 0x20441728cf986ee 0x1a2c35b4cfb8f1e 0x32ee3f38cba99fb 0x33c267fc7e71519)))) (q (q (q (w 0x14e2678ca8d19f2 0x30ac1cf4d018a12 0x2ac632b8ab09857 0x576004800702b9) (w 0x2432681c40d0f45 0x269425f890d921e 0x341623383c0897f 0x127c1df832f03f9)) (q (w 0x342619283be9a0f 0x1ae2685cb531519 0x343e27c8d0d8d16 0xe7467c8bed19e1) (w 0x1f8c6854bed86ee 0x343e3e88d0e9a17 0x34464008863104d 0x344e24887e31519))) (q (q (w 0x2c9268acc0d10a9 0x1bd429c4d178f6e 0x13c0674d198b56 0x179c5254d1b8092) (w 0x8cc24484dc9a3b 0x2c00381129a3f 0x25664c189589a43 0x1104172848d18d1)) (q (w 0x13a4350498388a2 0x18e43404c698e46 0x114422082e49a47 0xb7c17184629a4b) (w 0x34a634686c29a4f 0x34262468d0909b9 0x11e440084bf18a9 0x243c45b44bf8f9a))))) (q (q (q (q (w 0x34ae4008844916f 0x346259dc7c71675 0x200462a4d2d8a12 0x215c3a38c0c98ab) (w 0x5045754d2f90b6 0x2b946974d3186ee 0x2b963ef873f127e 0x33ae6758ca31909)) (q (w 0x20c4699c7970d51 0xb9424e88569a6b 0xe8c26c4d37981a 0x1e3c42d43a3889a) (w 0xc0413b485990b2 0x13c62f485b804e 0x2b560278ad498bf 0x30ba616c7b71859))) (q (q (w 0x1edc5f14c2f8fba 0x34e63ee86be97c7 0x34c2689c3cb1a25 0x1eac58d4d31879e) (w 0x176e0a985da9637 0x2e125cbc3e1172d 0x1ee46184b8580fe 0x30a61e88c289863)) (q (w 0x325a69dc3e31a2d 0x1b4c6874c978fb2 0x2b8e3e18ae29a1f 0x2ba257fc7cf15fd) (w 0x4c461d4ae98f56 0x34d63dc8d349877 0xbf262ac7cd18a9 0x1f3c49742fd88ae)))) (q (q (q (w 0x2c7640d8b1c925f 0x1b0260ec7e71839 0x1f3c1d946c18452 0x326e3c98c9a8767) (w 0x2ff25ecc7cf17b1 0x218c4774bfd90c6 0x34f63db8a1691df 0x12440c8810009)) (q (w 0x21fc002487990f2 0x21fe46882dc800b 0xb72468c8d305b9 0x237417a42dd91ae) (w 0xc8e46f832285eb 0x1012469c8fb0809 0x23fc20248d791fa 0x23764908540880b))) (q (q (w 0x150246fc9230a81 0x24a42a048fb924e 0x23f64bb87828a83 0x22c23c1c9790f05) (w 0x266c46948b19336 0xbd64c982f491a7 0x23f246bc99311ad 0x25cc44a48fd9326)) (q (w 0xc8e4b98322912b 0x22d2452c94b1149 0x243c20248b59296 0x23fe4c58968880b) (w 0x237243fc98b10fd 0x263445d48dd9316 0x21e64c688789177 0x237a468c98d11a1)))))))) (q (q (q (q (q (q (q (w 0x25ec46048df931a 0x243e4bd89129183 0x24d2489c97b1235 0x25bc4b0491b92f6) (w 0x164b780049243 0x245216ec96f05b9 0x251448e4915928a 0x248e4a2893c923b)) (q (w 0x2202493c9451285 0x251447d4881928a 0x24a63db8c2891f7 0xbf249ac86318a9) (w 0x30741df42fd8f76 0x250e3f48c98927b 0x130a4a2c25518b5 0x2c2425c494b96ca))) (q (q (w 0xe224b0c471155a 0x2d9a4b4c255166e 0x34b24b7c86708f2 0x10ac4f7497380fa) (w 0x1b7c52349778852 0xdbc47649798dc6 0xe1c1c5825306e2 0x30ac010827692f7)) (q (w 0x1dec4b4498b873e 0x14ea4b4c7b1168e 0x263638085ab09da 0x264e0a2813b0019) (w 0x266e23881310759 0xa6459bc7e70d91 0x269447c83ac96cf 0x4c41b684851942)))) (q (q (q (w 0x1d7a60ec85f0f8e 0x1522614c7230b4e 0x9ea62ac6510cb6 0x1bf45c282d505ee) (w 0x12145564b858536 0x1fbc599838a98b7 0x2d4c59a4c9986da 0x34b65b184bc9943)) (q (w 0x1fba69fc4291295 0x350623c8d2d9a5a 0x1c3c29c4d4390ce 0x17945204d458b56) (w 0x35263d48a549a8f 0x2f5c42b8335094d 0x11c45164d4b901a 0x2d945424d4d88f2))) (q (q (w 0x353e133839e96cb 0x354651286dd1439 0x354e52a86dd1481 0x277e215843113bd) (w 0x35563d387a914e9 0x196c6abc59b0cf9 0xf0424d8b449ab3 0x1bdc54f82d705aa)) (q (w 0x356e14c87e30e7e 0x2ab24b0c42912c1 0x3576238836d18ae 0x357e39f82990d89) (w 0x32f26b0c49509b9 0x137c26c835106ba 0x32f624684dc86bb 0xd461ae8d2506a2))))) (q (q (q (q (w 0xde46b1c02b0735 0xc9c1728c899912 0xe8c26f84d905fa 0xe6442d81ce9acb) (w 0xa0414388ec9acf 0x35ae40688569ad3 0x359622687bb1ac9 0xe74015830304ed)) (q (w 0x20dc41a879b0736 0xde4644839c9adb 0x35be08d887a9913 0x17625b8c63b16e1) (w 0xa1467e4d718f32 0x12140908aa49ae7 0x198c2dc8be49aeb 0x5340784be5901e))) (q (q (w 0x4240c5837b0b76 0x46c1ba83ac9aef 0x55424783c29af3 0x35ee3f483770796) (w 0x35aa6bec8cb1309 0xf2c60f4d7f8fc2 0x360e40888349b03 0x35fa480c2dd1201)) (q (w 0x9da6c2c66b092e 0x158405b4d8785ee 0x362e14286b89b13 0x19044254d8d8d16) (w 0x140441d4d8f890a 0x19a433185489b23 0x365607a88809b27 0xeba6cbc77d0755)))) (q (q (q (w 0x125c26d4d998506 0x2ec05580ce9b37 0x367e1e583c29b3b 0x35ba6d0c47f108d) (w 0x14144f64125824a 0x4841d64d6f93ca 0x2bf60a98afc9b47 0x209a6d2c6690ba9)) (q (w 0x2172212c425100a 0x9fc15c4da78fc2 0x5340a9800c9b53 0x36ae0ab8c7e82a7) (w 0x36b618883151089 0x258e46e89630e3d 0xc441878d971b59 0x238643f88e09b2f))) (q (q (w 0x14142e9434b8696 0xbb438f4daf8fca 0x139c44289169b63 0xe726d9c019122f) (w 0x35aa6dac3770796 0x11246974db78946 0x36e61e5849109ae 0xeaa6ddc77f0d71)) (q (w 0x10435c4dbd8622 0xc541878cfc8083 0x37064a889849b7f 0x370e3dd844d1b69) (w 0x139a020c03f0081 0x119c1d54dc58a9a 0x372639f87669b8f 0x76a6e5c68b0d29)))))) (q (q (q (q (q (w 0x113457d4dcd8312 0x113460f4dcf8f76 0x259a6e8c3cb0f76 0x36c66d88dd391b6) (w 0x1b0a6eac73f10b1 0x1cfc37a8dd78a0a 0x1f1434580409bb3 0x34363e28d0c9bb7)) (q (w 0x367a6eec46d0979 0xbc0064d9f86ee 0x107c23584bc9bbf 0xc4e1898dcc9bc3) (w 0xada6e6c72904ed 0x1cfc42e4de3802e 0x95c03382ba9bcb 0x37a63e28cfc9bcf))) (q (q (w 0x367a6f5c7bb14b5 0x35f415d4ded8fd2 0x1f8439f86ca9afb 0x37c60aa83c89bdf) (w 0x45c27b86390ba9 0x21c44358a3c9be7 0x37d64048844947b 0x1a626fbc121075d)) (q (w 0x1d145eb46898d12 0x115c3948afa9bf3 0x167c06a4dfb8f76 0x259438e4dfd817e) (w 0x25c439d4dff91f6 0x377620f8ddc9c03 0x380e19e834311b1 0x38163a1829f0d89)))) (q (q (q (w 0x12446dc835f1a5d 0x1e743614db98fc6 0x1bd4282873f0bba 0x13045e482b89c0f) (w 0x33243cb885c9c13 0x1cfc6f78e070d86 0x17626f7c5050fca 0x381e3f4850702ae)) (q (w 0x215a705c5ef14b1 0x38364068dfb16a6 0x12f2707c90d0979 0x1dcc4244e11920e) (w 0x212e58288499096 0x18942a44e138982 0x20e270bc62d1c2b 0x364c2ea4e199022))) (q (q (w 0x1df457f4d9382a6 0x386e54b8ab5075a 0x34ba70ec7d31ae5 0x255415c4e1f8916) (w 0xd4c2458d149c43 0x2ad44234d1586be 0x389614282b69c47 0x1ae26f7c6f51bdd)) (q (w 0x1a2c36a8d730ae2 0x31726b9c2850fa6 0x1cfc68a86f50e7e 0x38a628285389c4f) (w 0x38ae08b84f70ba9 0x1522716c6f51c51 0x3442717c5970b46 0x20444194bbf977e))))) (q (q (q (q (w 0x2f5c19a8d369c63 0x9da719cdfb1afe 0xf443db8c1f1252 0x38d639488329253) (w 0x1d9a71bc2e517be 0x24a271cc7350676 0x24a66178cf118e2 0x33c642987970d85)) (q (w 0x34ba71dc8f912b9 0x303c25e4e3d894a 0x18fc31d8924981f 0x18fe43e88c48c77) (w 0x211243ecbc90971 0x19ac4fc4bc98f9e 0x1cd44244e3f94ba 0x390e55a8a909c83))) (q (q (w 0x1ae2722c4591695 0x1a2c3e982851c42 0x22940b44e218daa 0x39262f68a409c8f) (w 0xb92575c15515d5 0x122a725c35f06a6 0x1e6c1cf4e4d9bf6 0x17743ce86c89c9f)) (q (w 0x394e28085489ca3 0x7126c5c7d31b15 0x35272ac3a110b6 0x2a5c1d64e5786aa) (w 0x1f3c70d4e599206 0x396e23886411c37 0x169472ec4eb0a75 0x398656984c29cbf)))) (q (q (q (w 0x14da731c5050ba9 0x386a732cb4309ea 0xcc41514e1b88e6 0x397a733c6c90d86) (w 0x16bc29c4e5f810a 0x8c2984e6980f2 0x13d42984e6b8a72 0x39be1428c589cdb)) (q (w 0xe72738c2851c11 0x45c1d44d639ac6 0x14ca73ac5d51ce7 0x39de04284eb0b4a) (w 0x1fca578c41915e1 0x1f6c3db8e798e16 0x175273dce0b1c92 0x3273ec50702ae))) (q (q (w 0x163433c4e7f8b76 0x3a0e40088429d03 0x3022575c37715d5 0x2b40e74e858e8a) (w 0x3a263a388549d0f 0x3a2e1aa80bd01a9 0x3a363a384a510a9 0x2942747c7d70fe5)) (q (w 0x37341cd4e7b9cf6 0x1e3c3ca88331ac6 0x3a466df84c09b9b 0x1eb427187170d29) (w 0x48423883ac9d27 0x3a5e02184fe9d2b 0x49474cc28b075d 0x3a6e46c88d51102))))))) (q (q (q (q (q (q (w 0x3a7606b801d01a9 0x376274fc6610ba5 0x1bdc6af4dd98fc2 0x48423883a89abf) (w 0x3a6e3e98e9a9d43 0x20f436184650d89 0x10ac41244658fae 0x3a962c185129d47)) (q (w 0x174428846bd8d7a 0x68a753c0550b02 0x15143194ea981d2 0x165434246338c6e) (w 0x312755c65d0c6f 0x3ab60fc81f70666 0x12b2757c5470ca6 0x2da254c4a905c6))) (q (q (w 0xbec01285650386 0x14520e1c0d101ae 0x43c0be42fb8b02 0x112464044ad8112) (w 0x1eec1d14c818916 0x3ac63f18c3c8747 0x2bda759c63915c5 0x1c844184eb58fba)) (q (w 0x321275cc7b91d6f 0x1f9c67449839306 0x3aee0a4817699d3 0x3af63ef873f1a29) (w 0x144a75fc6bd10a5 0x176432a8ec18096 0x169c2a44ec38bae 0x333e0248cce9d8b)))) (q (q (q (w 0x2e02763c7230ed1 0x1240bc4ec98f6a 0x5242eb4ecb878a 0x135c3aa8afa9d9b) (w 0x3b3e61e87471a4a 0x20da768c29d077d 0x2040be4ed38e52 0x176276bc10b1dab)) (q (w 0x3276cc14916ea 0x4fc0bd4edb80fa 0x3b7603a822b027f 0x2bda76fc6ff0ff9) (w 0x122c26c4ee18fb6 0x11c0be4ee3990e 0x3140fe4ee582ee 0x1c9413786a29dcf))) (q (q (w 0x1b0c5d486c49dd3 0x3bb634686a29dd7 0x33e05e8325019d 0x3b3a67bc33519ed) (w 0x14c1524e4d9c9a 0x3bbe3da8c669d9f 0x1f64376868d1dd5 0x319a779ca111de3)) (q (w 0x319e3da8721158e 0x35aa56ccad90d71 0xd4c26b4ef58fae 0x3be619282a49def) (w 0x1bfc13b4efb877e 0x3bfe2d587689dfb 0xd42637cc6f1089 0x11545ee4351848a))))) (q (q (q (q (w 0x19542ca867c97bb 0x3c0e2d586849e03 0x25f218ec3df0639 0x1c143f94f05952e) (w 0x2efe4318bbe9e0f 0x2f1a784c2430d01 0x1d1c42c4f0b810e 0x1fbc6e086949e1b)) (q (w 0x1a0e2d886829e1f 0x3792788c0891319 0x140c3614de58fbe 0x3c563ef874b1e27) (w 0x301a66cc7df19b1 0x1f946eb4c078caa 0x5dc04983f49e2f 0x196c42c4f1982ea))) (q (q (w 0x15fc0fe4f1b8e8a 0x1ee4665457f8d0a 0x3c7632a86369997 0x5da78fcdc10d31) (w 0x8b40ce4f21845a 0x114c41b4f23846e 0x3c9e04981789e4b 0x39aa57ac7e515e9)) (q (w 0x2162794c5050b56 0x19b442c4f2b8cbe 0x39ac736466d8e8a 0x3bfc2d587271cdb) (w 0x203422888329e5b 0x5d2797c72f0f72 0x3cc608581cf003a 0x254a799c59d0d09)))) (q (q (q (w 0x16042ec4f35911a 0x8ac5d54f378bae 0x3cee1f4839c9e73 0xe2a79ec70b1d1d) (w 0x1a1a79fc97511c6 0xdb46d14f418b62 0x3d161f78b229e87 0xb4a7a3c6f91759)) (q (w 0x396425e4f498676 0x3d361a384c09e97 0x3d3e28286f91685 0x313a79dc7b71e75) (w 0x3d46238842b1742 0x2bfa7a9c7350d69 0x1ff257fc80110c6 0x1bcc3f94f5587de))) (q (q (w 0x1bb45d64f578fb2 0x2eb62428f428ddb 0x1a127acc6ff0fe5 0x1542eb4f5b8462) (w 0x18a43404f5d8ba6 0x3d8628685d49ebf 0x3d8e23882130981 0x1ecc7b2c7db0fe5)) (q (w 0x3da63d987f29ecf 0x15227b5c8b511ed 0x17642ea857b0b72 0x14c3ed85391686) (w 0x14c2ec4f6d8092 0x1ed46678e649edf 0x1be428487f30f12 0x1a027b8c7d9000e)))))) (q (q (q (q (q (w 0x1cfc2324f738452 0x3dd61c986a288cb 0x18e433e4f779066 0x257447c8bba9ef3) (w 0xdb43d7838a9ef7 0x3dfe214838a9efb 0x3d727c0c5071685 0xeb27c1c78f0f32)) (q (w 0x20da7b5c1d91ed6 0x85c25e4cdd99ba 0x3e1e5d08f429f0b 0xe2a7c4c65915f9) (w 0xf8408a4f8b86da 0x19fa7c6c17b02ea 0x13a42994f8f8b42 0x195c7814f918b42))) (q (q (w 0x3e5610684bc9f27 0x3c27cbc44d0639 0x4f4083837b0b76 0x2aec5b485489f33) (w 0x3e6e32b867c96d3 0x1d92718c7211c61 0x11cc5df4f9d864e 0x3d860a38f609f3f)) (q (w 0x3e445b44fa18caa 0x2da603e81470a0e 0x2dda7c8c65d0cfd 0x11cc25d4b778c9e) (w 0x1f9428286ca9f47 0x3e9e38687fc9f4b 0x3d6a7d4c4730759 0x16e47ae4f5b8cbe)))) (q (q (q (w 0x3eb637d87f89f57 0x1b227d7c5bb15e9 0x14143ed8e671eda 0x24c4c54f6d8df2) (w 0x3ece4068cca9f63 0x3ed63db83e30fe9 0x332a7dbc4590721 0x1d9a7dcc80d08b2)) (q (w 0x1d243b04fbb8b2e 0x1c4e15487129f7b 0x14ca7dfc21d0979 0x51c2ea807d0af6) (w 0x3f0e3a287669f83 0x3bba7e2c5130ba5 0x16e42eb4fc787ae 0x3f2e03e817a9f93))) (q (q (w 0x5147654fcd828a 0x3f3e3f483c89d97 0x3ade3dc880d1d6d 0x2c923fac7b30fe9) (w 0x1e841e14b2587ba 0x3f4e14c83c49fa3 0x3f56011802d02f1 0x1fa4024804b1db1)) (q (w 0x3f662a286709faf 0x3f6e3ee83dd15ed 0x3f761bb87bd073d 0x5e27efc3470971) (w 0x196c6fc4fb19f62 0x16f40c980f09bf3 0x3f8e39286a29fc3 0x3f963f184a30791))))) (q (q (q (q (w 0x13d27f3c42b0979 0x3fa62988e6b0abe 0x3a162a1859b1d09 0x3fae083810f0019) (w 0x17542eb850f1cfd 0x42c0064e7f8fca 0x2b40e34fed820a 0xde41cd4fef8c52)) (q (w 0xd345874ff184d2 0x3fce3f383c0961f 0x14ec2c1804b0a29 0xb427a4ff58a62) (w 0x3fe63ef86c29fef 0x3fee2aa85f90a81 0x1b2a5f7c7e717dd 0x9d27fec73f0fbe))) (q (q (w 0x223c17f8fff805e 0xe4441887970d46 0xc6c14650018e42 0x2b82801c6b50d72) (w 0x84c4d7500587b6 0x8845e650078446 0x1dc43b583ac979b 0x366e1198d9aa013)) (q (w 0x386617284471c31 0x2dda072c0e301c9 0x6825bbc6210b72 0x16842a441a1881e) (w 0x2d4c758500b8b2a 0x403620382e49d63 0x403e41a8831060e 0x209400b88851ff5)))) (q (q (q (w 0x3fee1c488270716 0xefc02681410185 0x3a7a808cad507aa 0x7da74fc7e10b72) (w 0x10dc5d350138342 0x5242ea4ba79002 0x1e5c2298832a02b 0xf4468b50178f12)) (q (w 0x10c41038d2c9a2f 0x406e32b9014a033 0x3c280ec1491515 0x7c16a501f8f16) (w 0x81c25e502184ce 0x325614f8c94a047 0x35a812c50519c9 0x3762813c5b10482))) (q (q (w 0x1ac15b50298d1a 0x40b67eb817aa057 0xe7a817c72715f5 0x3c143f750318f42) (w 0x1cfc3ef8c3ca067 0x375e3468dd6a06b 0x40de3db83e91645 0x211281cc6f31ec9)) (q (w 0x157c279503b91e6 0x40fe3cc85dca07b 0x3fc2820c24309b9 0x410e1ef87bd087a) (w 0x3b8c6438cd51845 0x2e462488b9099ab 0xb62771c7451f75 0xdf41e04fbb84c6))))))))) (q (q (q (q (q (q (q (q (w 0x1f741ed87f8a08b 0x2d7e20c8b5ea08f 0x3492824c62b1069 0x15ec343504b8e8e) (w 0x219c23c84bca09b 0x32563f38c94a09f 0x1192828c6f31d1d 0x2ebc34344658de6)) (q (w 0xfb43fe4baf9dfe 0x1e344a150538e1a 0x2bda4a1cb230f16 0x21c0be505587de) (w 0x4f47d7505787d6 0x1da42be874ea0b3 0x16c4655505b8ec2 0x417e17c8368a0bb))) (q (q (w 0x1da2830c02f09e5 0x3372831c7270b4e 0x16c43424cdd8c4e 0x114c5a550658482) (w 0xcec20c84dea0cf 0x3fde2ae8ff6a0d3 0x3432835c7b315f5 0x1b446f44d0d8da2)) (q (w 0x376e3688dda9bd3 0x357a775c7d91dd5 0x1ef45ee4d5f8fbe 0x2be63ed8af897bb) (w 0x38c2836c7d710ad 0x8ec7f74e318f72 0x3fc63de8ff09fdf 0x266a6c7c7cf1b1d)))) (q (q (q (w 0x81c4b0499b8faa 0x37764318ddc92c3 0x2e9a76cc7e91db1 0xf2c6754ba78f5e) (w 0x2e160038b8499d7 0x383264cc7c91931 0x1f7c7134e0d8fc6 0x365e3e78d969c4f)) (q (w 0x3732837c59b1d89 0x1eec6b64dcd8f0a 0x12fe43184be9adb 0x400272dc8691cb5) (w 0x1eac69f50018f6a 0x350e3e18d429a7f 0x25125b2c7c916c9 0x1f0c4b749458f62))) (q (q (w 0x38de3dd8e3692df 0x19da494c3d11251 0x1c04f467790d2 0x1e44365409d813a) (w 0x1b5470e409f8d8e 0x1b2e4308ba68d8f 0x3262430c07f1709 0x1bfc8004b858f56)) (q (w 0x32663f08e32974f 0x24a270ec7bb1c99 0xb473249298fba 0x1b7c5384e338a6e) (w 0x38c63d4e4d8db2 0x40061308dd098f7 0x1a2c12a87b10d31 0x3ee07d8d94a0e3))))) (q (q (q (q (w 0x272a6cac62b1f6d 0x23b24dac9b517b6 0xc441ff80dd0082 0xebc15a838d0712) (w 0x23e4467888d17d2 0x2f6e14287d306da 0x2f6c15a82eb0711 0xa141b688cf111a)) (q (w 0xc7c31f82b497b7 0xa143e986d51b7e 0x374440463f8d8e 0x1a641d780190082) (w 0x2d1c3bd8a97071a 0xdb43d888c7118a 0x1b5412a87d30d16 0x441c64dbf850a))) (q (q (w 0x2f6e1b6888d17b6 0x146c7dbc55309cd 0x254c34c8697002a 0x24546df82b717b6) (w 0x1b5435c87b111b2 0x18fc34587d3050a 0x1e0a31fc25506da 0x139a2dbc80b0b6e)) (q (w 0x1e0e2a98925121e 0x18fc3c185b7122d 0x1a5c28d855305da 0x1ec45ed89530d32) (w 0xadc01b82b51ae6 0x1f4c14286d50d72 0x96c1c6451b8d16 0xa1c02f82b68b6f)))) (q (q (q (w 0x202e34787a28f07 0x4182487c55f106d 0x1a8435189178aba 0x41ce1f487fc9b7f) (w 0x1e3c3c88dbf1d71 0x1bfc3f987210f66 0x1c348234dbf8f66 0xe3479a8698a0eb)) (q (w 0x1f8c6db50778f62 0xffc20083aa9b6f 0x308661086b6a0f3 0x29e283dc3150622) (w 0x29da83ec7c70fa2 0x1e8a83fca6710ca 0x20da840c80d0fc6 0x4192841c72908ae))) (q (q (w 0x4f400650858cae 0x1c08a5087828e 0x38ec1d750898016 0x1772845c7d51a1e) (w 0xeba846c7e10b72 0x3b52847c12b06ea 0x41c0bb4ed5821e 0x1f245165091827a)) (q (w 0x1f2451050938f86 0x1f545314a218f8e 0x276a510ca211452 0x26b210dc9af0436) (w 0x82610d82090422 0xdb421587af0ced 0x86e82686808423 0x19de3f086570bb9)))))) (q (q (q (q (q (w 0x2234826c77b1289 0x12ea84ac98912fe 0x11cc3e7836d1cb2 0xccc182900c9cb3) (w 0x7e458981c70392 0xeac01f8134838f 0x15c2ea4b13875a 0x12c2ea500d80a6)) (q (w 0x2b3c3f75097808e 0x42663e18a93159f 0x2432c814d1cfd 0x1f942828c78a137) (w 0x201c3218842a13b 0x190c3238b20a13f 0x16a42ce8548a143 0x42962fe866ea147))) (q (q (w 0x2be27cac4791f29 0x1ddc61950a782aa 0x1bec3838a708eef 0x1fe43ec8a269867) (w 0x3bac53d50a9a08e 0x42a685487890f66 0x3002855c6150cf1 0x211c3b687770426)) (q (w 0x42b623c88690c82 0x42be44088c3051d 0x374096831b0d5e 0x19044348e1b17d6) (w 0xf644e650b1952e 0x40740bc50b3943e 0x273450f8a870126 0x1fbc85890b30cea)))) (q (q (q (w 0x211c3b6884914b2 0x5c15480f30c82 0x12f44838b611206 0x21a41098479215a) (w 0xe444250b19c16 0x6a407c81d903b6 0x239c1c450b38202 0x1ddc423876d2162)) (q (w 0x384443484790c82 0x239e23c88690426 0x375a708c5fd0ce1 0x295c5458a550fce) (w 0x2fa450f8675150e 0x1fbc36786d9055a 0x1bbc6eb42ad84aa 0x28241568a589baf))) (q (q (w 0x211c3b688490e6a 0x2a5c23c88690c82 0xe244838b611206 0x239c25e8905168e) (w 0x211c3b687770426 0xab623c88690c82 0x290450f8711208d 0x93c5048a5b0f66)) (q (w 0x62419088ad05ba 0x58c7a181d903ba 0x11e407b80fd0bda 0x3b820b1c2130c82) (w 0x36fa16ec9cd07e2 0x273c52f83f115c2 0x42aa16eca0905ba 0x2e40c485f50b26))))) (q (q (q (q (w 0x224c45589251272 0x24da2c9c87b110a 0x22b62fa86e91242 0x42a482383f11391) (w 0x3bcc50748e79866 0x37c0ec48e791ce 0x22a444b40df81ba 0xb720c4c1030312)) (q (w 0x964127803d0b9a 0x20243ba887f10ea 0xc8406f8017108e 0x11e4424821303ba) (w 0x239a16ec8690c82 0x31ac35c8259049e 0x14842c7851d0076 0x1fac39a85f50b26))) (q (q (w 0x2e201dc5770642 0x21ec44989250b22 0x24c401d85cd007a 0x6240d4867905ba) (w 0x7640ee83210aee 0x5c3bc87751cb6 0x84c06f8b6d1256 0x2a5c0b18a5b0f66)) (q (w 0x20244248b711162 0x21a43208a91108e 0x1ba4801403b88f2 0x235439d8259049e) (w 0x1b9415c403d92da 0x257c45c80b984be 0x954373869485bb 0xc5418d82dd0a3b)))) (q (q (q (w 0x1cc01e82db0e72 0x3714492854f0b22 0x257c48888910ada 0x1ce2bb81da807b) (w 0x19e430a81a9124a 0x21ec44088c3007a 0x266c2ef85c7025e 0x1db45b888490eee)) (q (w 0x21a442388090ef2 0x84c06f88970206 0xf600b84790c82 0x6a485980730a81) (w 0x1a5447340738c2a 0xb6c18a89631c12 0x4b4020803f0e76 0x249446f887b12d6))) (q (q (w 0x14842c7851f0a46 0x17d403986790ada 0x225c4988103007a 0x1fac3bc876d0e6a) (w 0x211c4048163002e 0x21a44248a9116e2 0x11e4320821301be 0xc5428e80b8807b)) (q (w 0x102039c2db0e72 0x1cec12c824f115a 0x22ec490807311aa 0x17d449989371236) (w 0x23742a7858f0a9a 0x6240d486790ada 0xfc01a803903b6 0xf447f8875025e))))))) (q (q (q (q (q (q (w 0x1fac3bc876d0076 0x84c06f8b6d002e 0x2a5c0b18a5b0f66 0x20244248b711162) (w 0x21a43208a91108e 0x1dec464894908f2 0x240c48289071216 0x11e44348213097a)) (q (w 0x84c5ff82ad215a 0x1904423876d0eee 0x287a01cc47910d2 0x1bec7758789208e) (w 0x1f0c3e78a5914ae 0x212439a80390f96 0xee23c88690c82 0xf652f82551415))) (q (q (w 0x1ce504825514a9 0x1ca05cc3b915e9 0xec5ff8a571de2 0x1dac3e587c314b2) (w 0x21243bb87350072 0x84c320886908f2 0xee70789a48073 0x84c43484790072)) (q (w 0xc0c17b87628073 0x97c44088bc80e7 0x2364455831281bf 0xa32097c88110f6) (w 0x1d7a0b1c8d51182 0x322a0c4c7270b46 0x53c2eb41a9887e 0x243a0edc5bb0fd2)))) (q (q (q (w 0x203c31842ad8aba 0xe3216ec833106e 0x412c61e431384aa 0xb5c01082d08a3b) (w 0x14863cd8b8c8a3f 0x29f2291c5f114b1 0x279a2a6c7c30f8a 0x90c343454f81fa)) (q (w 0x15de1e78cf88adb 0x163e0a3909702e9 0x1e4c0a483d50785 0x24ec30d45918f42) (w 0x144c2ea459391ba 0x5c06f45f59cfe 0x12b206fc3890716 0xb8c22e461587c2))) (q (q (w 0xf3460f461b85be 0x1b9e18a873a8dcb 0xefc650829117e5 0x43c1e78cf48dd3) (w 0x1dae18480b48e77 0x11c41d68b091509 0x224e6a38a509123 0xeb2454c7e71fa5)) (q (w 0x22b61b687d5024e 0xaea458c6eb0d89 0x302c4c448bb84aa 0x23260a483c49187) (w 0x23760bd80e302f9 0xea2473c28517d1 0x323a47fc2850242 0x2114548890b8c8a))))) (q (q (q (q (w 0x20044ca87ee921f 0x1c143fe491b90be 0x24ae14282b89243 0xe2423e82f30c7d) (w 0x2d1c3e5836d11ce 0x1a5c4628b6d152e 0x1a2c12a88c70ef6 0x3b3c1e149318daa)) (q (w 0x24c415a49378782 0x24ee12286869273 0x208a4afc7df10a9 0x38024b1c80110be) (w 0x3ffc350496d91b6 0x14c64e49958d46 0x302e1ea8eba971b 0x32619c14902f5))) (q (q (w 0x8344b74c8b820a 0x36fe4338fa2993b 0x23e455a87770755 0x175a6e2c98912fa) (w 0x5045644b7596ea 0x38261bb83c09c03 0x1a5a2e5c5cb0751 0x3da2179c2ef05e6)) (q (w 0x2bcc25d4e0f8fae 0x396e3c683c095e7 0xa1412a87b11271 0x23c29c49398daa) (w 0xdbc1b88d689d77 0x3bc67ae8fc49d9f 0x1f2c1428dbb1775 0x25f45b6898911f2)))) (q (q (q (w 0x13fc442891e9b77 0xdd443c88989de7 0x3d0e2d7875e9133 0x113a7d1c7a90fdd) (w 0xefa7e2c7e30946 0x50c2ea4fd38292 0x1e143ca839a9fff 0x1dc43b68bd8a097)) (q (w 0x18e4854cdc50fde 0x371447c85caa157 0x11cc3e589891b76 0x15c7b745cb850a) (w 0x1cf446d89709edf 0x42b602b851292e3 0x42c65f8895519f9 0x20925d0cba11159))) (q (q (w 0x183c64750b39002 0x50c65a8e7ea16b 0x2b9c1c450b7845e 0x9543d88388a173) (w 0x39c62398e70a177 0x42e2028c0510a25 0xe2285cc2550f62 0x376c44050bd86de)) (q (w 0x9441a182ba9bb7 0xa1c27e8d0ca17f 0x43062d6867e89fb 0x430e46a828310f5) (w 0x208a862c7b91071 0x2a32411c8030bf2 0x2b3c54850c7879a 0x3f9a864c7a70f86)))))) (q (q (q (q (q (w 0x234445f50cb8442 0x11b446c50cd851e 0xd1c25d50cf88ee 0x434e3158f24a1a3) (w 0x435629785290d49 0x1aea86bc78b0bad 0x24c6a250d984fa 0x43762d88764a1b7)) (q (w 0x1ada86fc3471a7d 0xaac5f450e18ef2 0xc7c35b50e38976 0x1444d431f862e) (w 0x8c2794b139626 0x43963e48fa28047 0x9543458bdb056d 0x311e1bf8c4697b7))) (q (q (w 0x36da873c2231e99 0x128c42c4db78cbe 0x2092874c73f0cbe 0x217c74150eb8e32) (w 0x43be3148548a1db 0xac08950f18c46 0x35b2879cdc31ba2 0x10a41c350f5889a)) (q (w 0x240421d50f784aa 0x109c12c83868877 0x43ae21790ea9203 0x27f287cc3cf19fd) (w 0x16ac29850fb9a62 0x34c44fb50fd8dea 0x1c043b450ff943a 0xf3c5a751018e42)))) (q (q (q (w 0x390404f5103821a 0x43ee87d8a229c83 0x137a5bfc3cf16fd 0x12441e15105889a) (w 0xa84364510787aa 0x121c24682e4a213 0x378a886c3c32217 0xddc5bf4de38022)) (q (w 0x444637a8ffca21f 0x444e1178241135d 0x441219fc33f11a9 0xe1a882c3e10486) (w 0x368288ac24f084e 0x201c2a04da19012 0x445e42488470ae2 0x1aaa88cc4190721))) (q (q (w 0x1aae12a836d049e 0x3fe288dc2eb0569 0x4476375873f0d1a 0x2c5a883c7e3220d) (w 0x1f8c1e4511f8472 0x448e1ea8176a243 0xcfa892cb532241 0x108c85e433f868a)) (q (w 0x449e1f08398a17b 0x276a88fc62b223d 0x12446b55129845e 0x10cc1c3512b8fc6) (w 0x1cfc4af512d849e 0x1a3439f88b0a25f 0x124442b48b18fbe 0xa1435d51318fc6))))) (q (q (q (q (w 0x44d617882baa267 0x1a8287dd0fb13a1 0x5415b51378dd6 0x221684788850036) (w 0xad289bc68d226d 0x29ba89cc24d0676 0xefa50cca1921f6 0x34c44f850fb82a2)) (q (w 0x236289dc9e113b6 0x23c564513d88de 0x45061178f02a27f 0x347a7fec6f71ff9) (w 0x32428a1c363190e 0x3f8a8a2c0930e1e 0x2c1a8a3c70304ca 0x121c5874b07845a))) (q (q (w 0x32f28a4c4df09b2 0x45242208d25161e 0x12962528f0c997b 0x1a2c34b514b97be) (w 0x1e541bc8d4aa29b 0x2c363c28b0ca29f 0x23628a8c77d0711 0x209a8a9c41b084e)) (q (w 0x1a2c34c5151a2a2 0x455e39a8858a2ab 0x2d765ae912913d1 0x2b72894c70f1dfd) (w 0x1c3c16b4adda296 0x3094596514b86ca 0x26aa596c4a116a6 0xa5c5bf5159841e)))) (q (q (q (w 0xd3c1ad82e496ff 0x457638782d322b7 0x1b9212fc8b904bd 0xb92372c7bd04d2) (w 0x214a8afc49f0932 0x14542c091618b06 0x1ba65a986e8a2c7 0x20cc3b4832b17bd)) (q (w 0x1eec39385a30312 0x456c3a38764a2cb 0x20cc2ac844517be 0x1eec40687271062) (w 0x45a617f8836a2cf 0x320e3c18b038d 0x270c8b5c1090222 0x2dfe1bb8b7ea2db))) (q (q (w 0x1d9a8b7c33b1679 0x2b728b8c5ab0e1e 0x9641c44add8cbe 0x9044d65173884e) (w 0x2f406851758472 0x22a43cf8b66a2ef 0xc5c14748a98dfa 0x93438a8696851f)) (q (w 0x43ee14b90fa96cf 0x410c3848b0f05b1 0x4e40e3504384d2 0x71e1ab84888273) (w 0x11442208b0f1a3d 0x52c0a8800c86af 0x45ee24f8b50a2f3 0x12ea8bec2f10711)))))))) (q (q (q (q (q (q (q (w 0xb92373c8450dce 0x12ea60ad15f182a 0x2d34454517f9b5a 0x2d362cb874e9153) (w 0x450a8c0ce4b09b5 0x2fe28a1c3df0466 0xd3421f5183847a 0x5f21a6d149109a)) (q (w 0x8bc0bb42c98592 0x52c006484d8282 0xb3c17c8b52a293 0x14ca8c2c7e30782) (w 0x2fb28c3c5a109d6 0x46261bb8c2b221a 0x44a1a6c23d0699 0x44e0718007028a))) (q (q (w 0x30c28c5c00f1101 0xdcc850518d84ca 0x452e048914aa143 0xe728c7c7430d89) (w 0xdec084818b203e 0x3abe0cb8eaea03f 0x36728c8c7490ec9 0x1c0c351407780ee)) (q (w 0x116465c4d9d8e42 0x464e39782e49973 0x3e5a8cacc3105c9 0x151433951978486) (w 0x16ac33e84f50b02 0x13d28ccd14521b6 0x46668a291990c4e 0x466e37e85091c65)))) (q (q (q (w 0x459e8a2916709e9 0x2f7c7f88cd72329 0x1c2416a82d9064a 0xe627f8c2690126) (w 0x3eb28cac10d184a 0xb481e4fad8fb2 0xe7c81ec6a70d46 0x21128cec7910f2a)) (q (w 0xd6403b519f8efa 0x347c17f84de80ef 0x125c83643598466 0x1a0e11d8682a0db) (w 0x403e5eb8335201d 0x18ac7b951a19dea 0x38f671e8d369ee7 0x2b32835c72920d5))) (q (q (w 0x16ac5c551a396da 0x46968a290db0486 0x2f5a8d3c15d1fa9 0x1a928d4c74b0fbe) (w 0x456a8d5c72309d2 0x17f431851ad893a 0x46c6134904aa35f 0x3a3a8d9c17f03b1)) (q (w 0x189c2a451b58f6a 0x11dc8bf51b78c42 0x46e60c5800ca2ff 0x46ee3c287910d4d) (w 0x32637cc6f19f9 0xc9415351bd991a 0x32de3838cb6a37f 0x45126e9cdd30e39))))) (q (q (q (q (w 0x47062d590db1716 0x1da28e1c49f0791 0xf4c1a651c58b46 0x471e3288548869b) (w 0x3bfa8e4c3f11f4d 0xdb44cd51cb9fd2 0x473637d87fc9337 0x473e3e887d5144d)) (q (w 0x137a8e8c3f115c1 0x119221fc237087e 0x197c78151d38f12 0xa2c47651d58452) (w 0xdf46398a9e91db 0xd047094a9f9fe6 0x31ce1b68fa88683 0x44f2709c72905c9))) (q (q (w 0x463c1724fa988d2 0x475e177843aa27b 0xd8c394910b09ad 0x476e41b91d987a6) (w 0xb2c6ce906309e9 0x35147358531058a 0x71c26c4d9d8b56 0x71e119835709be)) (q (w 0x1aaa1abcb6d0a35 0x1e5c66546ab84a6 0x25344678356a3bb 0x1a2c12a869712a6) (w 0x3cbc245435786da 0x477e3ab8d14929b 0x203442a85871ad5 0x1ecc1eb8c629ad7)))) (q (q (q (w 0xf8c2268dcca3c3 0xf0458a8936a3c7 0x44b6896897aa3cb 0x25161c38b5f1289) (w 0x90c8cb869d1ac9 0x27a34ec44d07c6 0x13d429a4b5f8e82 0x465e394848a8a6b)) (q (w 0x1d828f3c7410ecd 0x3af439f9035232e 0x13b413986a6a32f 0x47ae02986c8a3d3) (w 0x13a42a485970ed1 0x47b6350880f1c96 0x3fca613c7b9184d 0x2c3c16b51ef86fa))) (q (q (w 0x38c43cb91ec961f 0x47b639087b91996 0x47c6885813b1279 0x342611681411a11) (w 0x29ca8cbc6f5232d 0x1c048f64a738f72 0x47ce800910aa3db 0x15fa880c5ab2201)) (q (w 0x38c4725457f8cba 0x9bc88584d723eb 0x2d7e2818b5ea3ef 0x479a5f3c4e917cd) (w 0x1c9c3b451e78b2e 0x1fc8cd51f98b46 0x3b6e0448edaa337 0x1e2c3c381950c15)))))) (q (q (q (q (q (w 0x3c4e3a08f12a3f7 0x3ac28fec3250ec1 0x116e223845b0e8e 0x1d7a758c6d52299) (w 0xcc48fe514d8e92 0x47fe5828776a3fb 0x332c4ca82ff0d45 0x1c843dc878f0f22)) (q (w 0x85c4f452018dfe 0x203c3128838a407 0x210c2368c8ea40b 0x38141725207908e) (w 0x482e3cb88112413 0x223c35182ad20c1 0x1c843d98ccb0f2e 0x457c0fe488f8dfe))) (q (q (w 0x3bb63758eeca41b 0x454a907c1411e71 0x20448c952119102 0x484e6a689f2a327) (w 0x20da90ac2390d0d 0x464e22388352326 0x117290bc12b2421 0xa7c8e1445d880e)) (q (w 0x1cbc8b48c30a387 0x30c631591928e5f 0xe228b4d1c70d01 0xac3535193849e) (w 0xae04484ed02ea 0x300290ccab50eed 0x1f9c8e151ffa3fe 0x486e30281a2a387)))) (q (q (q (w 0x105c07786070b7d 0xae2077c37d17de 0xa46c4406180c2 0x1dae2b3876a8c0f) (w 0x42325f7c7b3205d 0x1f946eb4d898cc2 0x1cee1bb873a9baf 0x2d7a846c7012355)) (q (w 0x1ed43764b5f8dea 0x41c636a90708ddb 0x423a84fc7cd213d 0x1f0c876508f8faa) (w 0x258e3d38962a1db 0x41228d5c2412181 0x1ed478350498f66 0x31ce3e78c729e0f))) (q (q (w 0x3e2a8f4c7bd23d1 0x1f9c7024f8b8f56 0x3c4e37a8f129c0b 0x36c264cc66b1931) (w 0x1ec42db4db185da 0x24ae36c892a8b6f 0x2dd2728c7e51ca1 0x1f4c4734b758fd2)) (q (w 0x432642f90c891cf 0x45ca899c7d32265 0xf7c82151738f62 0x3a8e3d78ea2a087) (w 0x3fc2757c00b1d5d 0xf4c65e4ff187ca 0x30c63dc8c30997b 0x42da6e2c7cf1b89))))) (q (q (q (q (w 0xddc8a750b78cb2 0x2cb61e68b2ca29f 0x3cb28cec7852339 0x1eac84c4f2da202) (w 0x41ee144907aa133 0xd5a858c6d52161 0x95428d43578daa 0x481e3e592068a37)) (q (w 0x2e427fdc7af1ff5 0x89c03b4b9187a6 0x47c61ea91f080ef 0x432a498c7b11261) (w 0x41409c50cb90de 0x426642f90988273 0xd5a83dc7d320f5 0x1c3c6ce43578f62))) (q (q (w 0x48763d98f469b3b 0x2c323fac70b0fe9 0x35b2086c459021a 0x3dda90fc4590c56) (w 0x18e47814f778e42 0x348e1008d22a443 0x384a911c22f1d55 0x384e41a88371022)) (q (w 0x13cc3525225888e 0x39e63ee8e78a44f 0x138438a8ff50ebd 0x2b9c47352299d62) (w 0x2db4465851aa457 0x1f741eb8af6a45b 0x48c63858f54a45f 0x1d1477191ad10b1)))) (q (q (q (w 0x145402a86e8a35b 0x16ac86d8d5b1726 0x356e3f18df90126 0x3052576c70115d9) (w 0x1ae260ad15f19da 0x4512676c3ab1c76 0x7e286dd167234e 0x94c1c65167831e)) (q (w 0x479c19282a2a467 0x260a91ac6f516be 0x25cc91a523787aa 0x3fde7fb8532a473) (w 0x86c8b4523b82fa 0x46dc32d8636a2d3 0x47fc25e4637a2d2 0x45148d39198a2d3))) (q (q (w 0x356e3878d5aa28b 0x3fc61f28ff121b5 0x436e10e82211385 0x32228ccc7350d8d) (w 0x21628ffc7bb088a 0x1d8431883270bfa 0x3ae4390870122ca 0x332c5ef87471f72)) (q (w 0x2040ba4fb9901a 0x9dc117815ca47b 0xe7c615817d02f2 0x3f6c57b87951316) (w 0x3d5a0aec7b307d2 0xf846b2498b8f66 0x23e4639523f8486 0x3fc67f89144a483))))))) (q (q (q (q (q (q (w 0x393450786d11421 0x14942ab84f2941f 0x2f7c3a3875e8a4b 0x20347dc8ccb0b56) (w 0x16547c851458e42 0x3bb417f89949f23 0x66430552438d1a 0x470611791c0a48b)) (q (w 0x491e4e986d113a9 0x1eec5ef8d8305c9 0x1b743688a489b07 0x291c36b8a709493) (w 0x47047f84a499492 0x1e2441a4ff187ca 0x8e484451c18f2e 0x492e20d8db0a493))) (q (q (w 0x9545a3877b1289 0x41365a3904c928b 0x2962926d21d14b1 0x35aa927c8af1eae) (w 0x119c4c852518922 0x1b7c82649918716 0x7b485180d0a4a7 0x2fc0fe41ed831e)) (q (w 0x139c34c52558cba 0x27342f4924ea4af 0x496619382e4a49f 0x47661b191d90ed1) (w 0x7b292dc62b13cd 0x23620f6c0a50452 0x236220ec41d085a 0x272a92ec4210866)))) (q (q (q (w 0x11e48b4525f8bca 0x498e1be83c8a4c3 0x14ea932c36f0715 0xba426152678b5a) (w 0xc4a934c427070e 0x110472543138f62 0x49b62f38a40a4d7 0x3472937c5fd0a91)) (q (w 0x17a452c52718bd2 0x49d622d8b4aa4e7 0x19be2a185450cdd 0x40e43a88970205) (w 0x225e241827f17d1 0x152293bc0bb01a1 0x366293cc5570afa 0x40444041338266))) (q (q (w 0x2f0c1c34d9981f2 0x36666cc925c9787 0x152292ec7b91dd9 0x10a466e925b0436) (w 0x2bcc85d527b8832 0x49f611c89e695e7 0x2ab293fc36d2175 0x131c7684aada172)) (q (w 0x1ca48854ed19a4a 0x494285cc4d70ed2 0x4042db52518fc6 0xe1c1b88db2a503) (w 0xc4c080851a9b67 0x23d45a388cb12b6 0x2212941c36d11e2 0x16dc83b88e91196))))) (q (q (q (q (w 0x4cc84788790202 0x95436a868b2506 0x2e72442c28506da 0x135a942c3eb0126) (w 0x490a943c36307d6 0x4a2639092438dd6 0x2a0654088691475 0x2a044388865147d)) (q (w 0xd8c1ef84d69503 0x127624e866ca517 0x4a36228848b0a39 0x1f5c946906b0915) (w 0x1ca417c8764a0d7 0x4a4605b80d2a51f 0x129e16f82e1094d 0x233c4468de30625))) (q (q (w 0x9541ab8eb112a6 0xa141b687b10daa 0xd2c032887a86af 0x225c176847d11aa) (w 0x2fa415b908f0266 0x24e436a928306ae 0xdb43ea82851262 0x48043f9406584aa)) (q (w 0xd5c57890baa11f 0x12d485d4af186da 0xdb447c888d11ce 0x343c4aa8c3e896b) (w 0x30fe71d86c692ab 0x2912949c0fd1289 0x3cd41c352958bca 0x4a5e2c387649e6b)))) (q (q (q (w 0x11046928e4b2321 0x4a6e3288cd8a533 0x34a94ec2851a1d 0x139434c46078c0e) (w 0x384a94fc6e104ae 0x165c85c4e139a4a 0x19b285cc3630e1e 0x165c29c4497892e)) (q (w 0x456c7de82e48cdb 0x1c843cb8811231a 0x17a492f4fbd8e06 0x11341ef91b0a31b) (w 0x315e62b88aca363 0x497e3ee83d70fed 0x4a8625a895d2539 0xe445d387971ee9))) (q (q (w 0x1bfc3908eb918ce 0x319e1f68ae0974f 0xa1494e895b125d 0x4a8e3a787649eeb) (w 0x35ac5688bef24dd 0x1f5c835928d1dea 0x2bc2568ca59115e 0x4a745f7c95d111a)) (q (w 0x287c52b8a171deb 0x1e3c3ee87d923c6 0x282452c88af14aa 0x49be2ef8a52a0d7) (w 0x90c91b52a59482 0x2d4c3288d2ea54f 0x20c439383070a92 0x37e48db880d106a)))))) (q (q (q (q (q (w 0x196c8d452a98fc6 0x4aae4498a58a353 0x2b744fc52ad8b82 0x23e425a8c3b142e) (w 0x46dc94e828512ba 0x2b446fc8a571462 0x1f5c50487eb1316 0x2ab61b68aac896b)) (q (w 0x295495284b52559 0x179c4e644b59482 0x1fac8359055255f 0x4ac67ab8a56a0d7) (w 0x28c450487b32542 0x106410c8fdea543 0x2d0476e8dcd136e 0x5747f58af713f2))) (q (q (w 0x27345db890d125e 0xa142f3895d12b6 0x28242e084f9253a 0x28c49508a1708e6) (w 0x360a0aeca5520d6 0x574958492fa106 0x1ecc52084b514ba 0x4aba0aed2a5255a)) (q (w 0x29040ae8a1f1fb6 0x19448d0415da55a 0x46dc41887270a92 0x1ecc40687d71bf2) (w 0x360e8e489cc896b 0x2904956815d0bce 0x37362ef8a4082bb 0x423a7efc59b2531)))) (q (q (q (w 0x1da43af832b17be 0x2e9c44791b70b36 0x5743dc87210dfe 0x20c25d3d2ad254a) (w 0x166c8db8549101e 0x1c0c1b190630ed2 0x4aba835c7b90e42 0x351c52c8707189a)) (q (w 0x576520815d174e 0x1c1e467828517b5 0x15225d3ca8915a1 0x114c83392050b2e) (w 0xcec38a89e70ed2 0x57449c835700ca 0x3ed25edc4b11412 0x1f748f04fb5a3c6))) (q (q (w 0x287c5ed92b0a107 0x30d47da8a172106 0x22bc52c8ba714ba 0x57428b8a551512) (w 0x26543c8851c974f 0x25343808fb923da 0x219452e8ac11e5e 0x1ee43488a531036)) (q (w 0x47b4226908e8a3b 0x57452c87050f72 0x14760ae8ba70a3a 0x296452e8c351c1d) (w 0x2536518887110d2 0x294c0ae85170a3a 0x2e9e2f08a588a3b 0x14740ae8c6714a6))))) (q (q (q (q (w 0x57428b8a53129a 0x279c4428a168a3b 0x17a44e6911f247e 0x2b443e38a551412) (w 0x269c0ae919714ae 0x12c441e88731352 0x21ce28e86751036 0x20dc442c7270a91)) (q (w 0x44ac94691b70ca2 0x21cc50f87e324a2 0x48e452b48738a3a 0x279c58b8065236e) (w 0x17a44e6911f0486 0x2974258851d02ba 0x282452a83a510e6 0x25362f489cc80cb))) (q (q (w 0x14740328a17247e 0x295c5ed8a1680cb 0x2964926870b1f6a 0x29540ae8065115e) (w 0x2532032c87314ba 0x21ce9178a59254e 0x19628e8065143e 0x269e8f6926b2201)) (q (w 0x19628e815d00ca 0x27e421484711559 0x282488f8b8313ce 0x28c42d5886714ba) (w 0x253428e815d00ca 0xd0c38d82f49353 0x23440518257085a 0x1cf44b588df10f2)))) (q (q (q (w 0x6140c081830642 0x34342e181d903ba 0x22d427e86c71ae6 0x23c447a88f712b6) (w 0x4c410382851876 0x45948e340a388e2 0x203437a91a919b2 0x46dc24e8e368303)) (q (w 0x27e432f8add094a 0x279c0c08a570146 0x20344d48a171672 0x28240ae886714ba) (w 0x29540328a310a3a 0x60625a851c8147 0x1d7a0c2d22b15e1 0x1ae439a84f71fd2))) (q (q (w 0xea447a895b0d8e 0x1e3c0c28bb7024e 0x30d42d58b0b0fe6 0xa140c08a5d08e6) (w 0x493452b86d50d16 0x1f5405188af14b2 0x1474504815d0a2e 0x28e52a80651462)) (q (w 0x24dc13e816d2241 0x1d9439a88512162 0x1c9c41b861b20be 0x19444db8549068e) (w 0x447c58b867d0482 0x1e342d58a311412 0x46dc9548b1f0f76 0x253435687e31bf2)))))))))) (q (q (q (q (q (q (q (w 0x219c52e87c702ba 0x28c50f80651462 0x2d4a0c0ca550a3a 0x40d439f82f5980a) (w 0x16ac0c08a570dea 0x14740ae886714ba 0x28c50f80651462 0x22bc73c8a588303)) (q (w 0x5740518a1f0302 0x6063a291b68147 0x3adc2d587010ebe 0x206c4338a5d1582) (w 0x3ddc90043218d22 0x3c1c490878f0f22 0x1ee41908a590e0a 0x5740328a310146))) (q (q (w 0x1e1442b40658a3a 0x46dc2a48e130ca2 0x45c48318ee30e8e 0x203441e83631622) (w 0x28e38785ab1726 0x16ac33e8d59238d 0x12d64b089f8893b 0x111c203844f13ce)) (q (w 0x1d1c19d915b0f0a 0x6248318831106e 0x1c3c406849d0e4e 0x147403280a31462) (w 0xcec25a449d82ba 0x496c32d8ee3235a 0x28c4387849d236e 0x57428e80650146)))) (q (q (q (w 0x27341ec8d5a8147 0x17040518a1f0bd2 0x28e032815d0a3a 0x2c7c9548ff11299) (w 0x5742e080a3142e 0x2532051c0650a3a 0x29744338a31234a 0x19428e815d0146)) (q (w 0x1fc02b8f488147 0xe2428a84b9049a 0x1a1c20c85810402 0x496a24ec8350cfa) (w 0x2d1c481849d157e 0x16ac6ce88f1152e 0xdb423987b1115a 0x1e3c50f8a171462))) (q (q (w 0x411c58083ed14ba 0x1a3c4e68e0f0fe6 0x49348e8871115c2 0x295405188af14b2) (w 0x19428e815d0b82 0x2e1c3c88d9c8147 0x493478389211c1e 0x1d7c1a7832114b2)) (q (w 0x41ac39091011462 0x28c38487b90b56 0x1960ae851d00ca 0x1302051c5e12529) (w 0x1c54758415d867a 0x3ac41558de88643 0x1bd48f3449d8f52 0x57623b815c896b))))) (q (q (q (q (w 0xb9227ec33b0ec9 0xf54684451d86aa 0x1c6e1508ff28b87 0x95485d8db312d1) (w 0x10b41a184c28e7b 0x248618282e4885b 0x6b60d681ab1709 0x1da24b0d0ff1429)) (q (w 0x11a4468496b8676 0x11348f9928a9353 0x28e43688a36942b 0x2c3c24391ee955b) (w 0x2b462e587ee957f 0x1072013c02704e9 0x12c29840fb81f6 0x10a4811441d8a76))) (q (q (w 0x19240988e1a95bb 0x2bc611d90c095c3 0x30e25c9c33b1b7d 0x11dc25d4bdb890e) (w 0x3426171892e9873 0xa641e687e71c11 0x356e06e81029ab3 0x292a6d9c78f1de9)) (q (w 0x42ea704ca6b0bbe 0xd2273cc3131b32 0x88c4d6434991c2 0x25a443b48e1843a) (w 0x3bd60a48af490ef 0x1b22797c6570ba5 0x303a7a4c5050dfa 0xedc42b4f778856)))) (q (q (q (w 0x1fa432b87fd1f6b 0x3fc68e990509f73 0x1fba7f9ce9f1c5d 0x26043f750238f56) (w 0x3d7458586bc9303 0x1e1c3c588530ba6 0x1fa432b8b810ffa 0x3f467e885d68d7b)) (q (w 0x34a2761c5bb1d85 0x1e2c2e94d298e82 0x83423c8f76a08f 0x4146735800c9eef) (w 0x1ff282fc6f90d85 0x1c2c518908f87ae 0x168c3a78072a183 0x430a039c2df0a86))) (q (q (w 0x184408150c384fe 0x235a492c87b124a 0xa2463750ff8306 0xa8a637c7cf0906) (w 0x459636286c300ae 0x32fe3c78795197d 0x347a5d6c7cf1759 0x321e6438ca71946)) (q (w 0x3a420581b70335 0x188456d4ca383be 0x46862918a4aa32f 0x1a0411789d7232e) (w 0x3d9c52851a98c42 0x18843d988310eb2 0x4abc52051ad901e 0x19f48d491ad0b56)))))) (q (q (q (q (q (w 0x46a63108681045e 0x148e52085231399 0x1f94856833905c9 0x224c2a38fc90baa) (w 0x7848cb875b0ea6 0x46a40cc81df03c6 0x20d4183867d0d02 0x78640786211062)) (q (w 0x2ddc0f1c5ab1125 0x188433e91a903c2 0x77c2eb81e283c3 0x7843c2878b0c16) (w 0x1a0433e880f2352 0x2c28941e18c42 0x102c651819b0baa 0x465e7ae851283c7))) (q (q (w 0x78c41a87851de1 0x144c70282e483c7 0x3f242e98f5d02b2 0x20dc3c287290eb2) (w 0x6540db91c1106a 0x1a042a385b916ee 0x203c5c781e10cfa 0xee436241958c42)) (q (w 0x1d6c3ac875309ae 0x66c8e08837090e 0x3d740748ca302b2 0x2ddc0f187e51f92) (w 0x19f440785470b72 0x1884340823d03c2 0x19f434085b1048e 0x6560ca81e10c42)))) (q (q (q (w 0x354c0cdc4291a85 0x20d43d288af163e 0x3ae47e48a5d1946 0x33644fc89e71462) (w 0x3c2411c81e30fca 0x151c2dc8b77032a 0x18843408201101e 0x6de449819583c2)) (q (w 0x20c433e87590fe5 0x268c3ba85cc83c7 0x76445988b5125a 0x1214324813109f2) (w 0x297450f8a5702fe 0x1f5c3ee87d90c16 0x1940f187930f82 0x27e45288a4114b2))) (q (q (w 0x203c0ca81b7115e 0x78431086810402 0x5fe310867d0b56 0x437a0cac3d316a1) (w 0x8344d741b78432 0x82c4d941d9843e 0xf220f0c1d913ea 0x193c0bf41e380ae)) (q (w 0x20d63c28e5a8eeb 0x2734459c5e914a1 0x268e3ba8a50925b 0x29024d9c6512261) (w 0x2962036c9b700da 0x268a5bbc8af24be 0xf2c6b2487390e6 0x1c847ef49a3997a))))) (q (q (q (q (w 0x25345bb4b8f9996 0x374422691f696ef 0x76c8794ca38796 0x487c87a867b14a2) (w 0x2ddc1e58ca31346 0x17c457a8a409347 0xa94651c9cd14b2 0x53c88683c505be)) (q (w 0x1fa459185bb1acb 0x2ddc528837f0016 0x1ecc6b28a509cb7 0xdfc72d87850f16) (w 0xa926b2cb770016 0xf1416f8ca31ede 0x460c4f34ca3a21a 0x2334452816901fa))) (q (q (w 0x396e28085d2919b 0x20dc520867b236e 0x131c88587290be2 0xadc13e8983106a) (w 0x5544fc820b119a 0x1ac12a8ca3022e 0x26dc5048a550dbe 0x22bc58f8a51139a)) (q (w 0x1e143c5878d0f66 0x295a651c35116ee 0xc4c8db8ecf16be 0x228c5208b47128a) (w 0x279c07e81690be2 0x233415d83452306 0x9541a889b700d6 0x233415b827d0dbe)))) (q (q (q (w 0x27e4006820b001e 0x1ac08b815502ae 0x1b7c12a8351136e 0x46dc94989e6919b) (w 0x17c45208abb2306 0x442a778c6df118e 0xefc3cd84c71c6a 0xadc13e8983078a)) (q (w 0x296436f88cd1de2 0x1fa4591806b04aa 0x26dc5048a55142e 0x268c5bb8a51139a) (w 0x23366518d6506a2 0x152465284d11691 0x328e2f88a411e02 0x1c540b492531145))) (q (q (w 0x1e2c4db883300d6 0x80412284d10f32 0x140434281170ba6 0x17c452085951576) (w 0x496c8db80fd0caa 0x285c52c87e91946 0x29444e68a0914aa 0x2ddc4d188cd07ae)) (q (w 0x134441b48cd90e6 0x34d422880269947 0x13a43968569106e 0x3c042a440278b42) (w 0x1e645c74027804e 0x46dc32a85010ba6 0x9e3f48873004e 0x9c396c5f11481))))))) (q (q (q (q (w 0x29641eb8b22804f 0x268c52889cd004e 0x9e46687b916ee 0x13c2466c5f11485) (w 0x21cc15685492172 0x22c006487387a6 0x165428085331cfa 0x476a4d1c65503b6)) (q (w 0x21cc39689a3236e 0x41ac1e98ee114b2 0x1645ce806c90e7 0xe2c47588a502d2) (w 0x2d441e0811706d6 0x10642638d250522 0x285c3d580fd10e6 0xd344f383510fd2))) (q (q (w 0x3b8452c8cbd0402 0x53c886406d87a6 0x1b41bb900121e6 0x29444e687e9069a) (w 0x9e5bb802707a6 0xf4c2638b511a49 0xd46870884480db 0x396a439c7c314c9)) (q (w 0x76c82849a38caa 0x19542ca85011cfa 0x72401280b294cb 0x4a9c01340258396) (w 0x174c3ce86cc804f 0x1e742e940b38fca 0x2e3e3f08bd696ef 0x90c69accad0a91)))) (q (q (q (w 0x15226b2c6210c4e 0x3b142b64e358af2 0x90c340864f0436 0x3bc63d98f449cb7) (w 0x3cca6b2cd651cb5 0x1e145634e5b8caa 0x15b62d3856c958f 0x3cba799c785208d)) (q (w 0x1dd42a44f2f8fc2 0x14e438084f49fbf 0x195484b85332003 0x394c006900b0a92) (w 0x251447850478eea 0x279c52a80fd175a 0x285c5048a1f13f2 0x9ec1678a5d139a))) (q (w 0x1144268844d09a6 0x14cc36782ad09d2 0x9c02380531686 0x8cc2d086271aca) (w 0xab62838ca5047a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(17,112163609419913),(18,544755279439118145865691381904),(19,139103321989303),(21,4949482416688578006461015777263749),(28,4685909879624235917343),(29,14130782456952109105184),(30,8412679160296561352741),(32,108203214755541699262603271),(40,1035941177416278159),(48,89464347903039054343880711),(50,16979599447),(54,76471679385118693416771734),(57,76775349870719781553152165),(59,6383334645262242160775),(78,900812294652559497),(79,1071984270166769830),(81,123158725075031),(89,8781690632659889864870),(92,69823399128562965029511335),(103,52896666541324006669254792),(111,51177630844839428400516100105909190662),(114,8191075032088595030158),(119,5071206585475893846501901630660791),(125,19647295278696244109811718),(129,1033125766064871882756),(134,9335164991572211376281),(137,824244503850426503),(146,1787959290313760772),(151,26125390024826175387184786943403835493996145197060),(153,93696104843578564000686087),(156,67103500276667713489936531),(159,6789122482486937452679),(169,118208171532420),(174,96718788507646093580116000),(177,17531416839961858464342022),(191,139103322226907),(192,1148557009241252061),(194,5132068673491790788065318878486569),(196,1139541563179376841),(202,7121298996998146695318),(205,2576165636215955190222519139557405),(208,981889732597473426),(212,8301904129064263073949),(214,316949223900442325243769659421),(219,2596448046424069770453781582159889),(225,66800826099900788803485832),(227,9335065917328412975263),(236,711647910324084761),(237,122060220588179),(240,864777999537676313),(241,74356280566225577106915463),(246,557121078272726585324201902213),(260,711654512695975969),(264,38388006895667805359087654),(269,123709823770784),(303,14315123785353289572356),(327,10847144917140509089798),(342,42208120872938807842608942700246917252),(356,70426718155570332015206548),(366,76473561164705936614850716),(377,107598678058756990325727277),(378,9408911461860494532791),(381,1035950524204638342),(382,1139511872942645421),(393,11363649242107862130708),(396,11437512780695877312527),(398,869298094323605664),(399,108203214755541699262930991),(400,107603142224867123278454820),(401,128452426897000134244352014),(415,1783457341564592145),(416,2596462899286320620911296036208657),(420,2140043014223769698320),(421,2361444477154332344336),(422,1013416031312748701),(424,63477898218318878034925729630801870886),(427,3984960646211910934569),(428,8301904129064263000223),(430,7121289990349184565393),(451,1387141674136010772),(455,160632552899383761503378287184471839129619),(456,139103590645948),(460,846777897163456660),(465,9334921797192333394068),(468,1396149973036613654),(472,11437512780696078565398),(473,888879335660382870523494055958),(479,855785096552431766),(483,828761848849604741),(514,130870721258093759498174490),(521,9076897086833086128283),(522,192970331111500),(526,1044949476249731207),(530,114852675792886372512522269),(534,96718788228411921164140573),(541,37479061866046405432672284),(543,7121271971552024567961),(547,139100905914525),(551,9408965512753745215647),(557,1148557005885464733),(558,7084410015749225414812),(559,1135012671898681500),(562,140204444541154),(580,106115691282591),(581,140200686117036),(587,140201625657503),(590,7261984087989334016012984156299305),(594,140202632143007),(595,864796144030818462),(596,1144019871287656606),(598,7416419879479216906373),(602,127007486189744),(607,314474552120375782775898505247),(638,130857723101233),(653,7261835529744121302002566739337220),(654,102266461061265),(655,8560118009301034123397),(656,139104060407987),(657,16644636824),(658,114912321380484),(666,574473094674898860917516206212),(672,224306412503116),(678,139653412757623),(679,85765463941141),(694,1013430876196315289),(699,9076622342514455814294),(703,8301967182756507279510),(711,8191322730618124664967),(712,7933050317332106633369),(713,3542193746400837730332),(731,11363649242107861958661),(737,869295345141801113),(741,7646785371613968966628890531782697),(746,122060220711062),(749,1148536115969646727),(762,67103316016415098771914884),(767,74357940935342691024781490),(771,515042602433362833698198765704),(778,7416460411875863240837),(781,864795044384989340),(793,138553499295900),(795,9408979012006346039456),(797,1783495277937418316),(799,886396201694690895436865437737),(822,1044948926493933704),(823,1008928926440464542),(827,9408852905719624155286),(833,1013431976714281105),(836,107602773289986198843457572),(846,9335174021312259989657),(850,1062977070777794724),(853,6287861431433450082987026082316294),(862,9408960997608574615735),(863,1121531562716225717),(864,68009604521225754697244822),(867,13208364209366676987945),(869,14020097521897922011165),(882,1031427681043259561),(883,4259940559476237568243381470343512272650354748),(884,9408668240540165546134),(886,16711999717),(899,8783169758511987781363855880790057),(905,9150634525732254580777),(909,8523251547150365376647),(918,13422764057),(919,9335097462319832858797),(925,1031424932129742981),(926,69292256519968720942135276702116683782),(949,130302598054029),(954,139103322202327),(955,14093889002891697963059),(957,3416421),(961,89464348038143194538647559),(1018,1139547611432820920),(1021,8302025743298779676831),(1022,16712007864),(1029,75566940623003356736667826),(1041,114852675792886373586559067),(1050,1103486374659940518),(1051,139104060407996),(1053,1148536116574019782),(1060,14093889002892771967038),(1061,11843386225900206669886),(1062,8301863596116719902868),(1068,140203706269886),(1069,125355601207437),(1072,69823878703367138647023751),(1081,1144031961217425494),(1082,213856219611140),(1083,21269757553241875813112242404375994400),(1084,216055242866692),(1085,218254266122244),(1086,10957658747848140128288),(1087,213858904293420),(1088,222652312633348),(1089,3318039),(1090,139104127500494),(1091,7748447747163028619411),(1092,1032480683002443303965184925716),(1093,3514653),(1094,3547445),(1095,1139547610291962044),(1096,2596440602763943589762162969780246),(1097,14362935417),(1098,3481873),(1099,93696437024583479422476329),(1100,212942311368808125136680042500),(1102,139104060145843),(1103,3350807),(1106,3514649),(1107,3547417),(1108,69822882502625414171771012),(1110,11437373172956055117849),(1111,16980549752),(1112,140203236565158),(1113,14362288153),(1114,3514655),(1115,3547423),(1117,89464348029142593159110664),(1120,3252519),(1121,13909313432329279291428),(1124,74356870835014338048475289),(1125,3481897),(1126,963880279540940825),(1127,3547433),(1128,216057927548972),(1129,124826092160020613624643610),(1130,217707194990636),(1131,126035017979635242799349786),(1132,222105241501740),(1133,224854020571180),(1134,828750302635253896),(1135,216060075294796),(1136,702640713217089569),(1138,1071984268622536753),(1139,11437445230550093045801),(1142,255033179546521786635035754500),(1143,2576175539735826751410799137669158),(1145,3137847),(1148,3547447),(1149,222657145061452),(1150,126035018231867610875183154),(1151,93695551328666361425813529),(1152,11363649248705133256724),(1157,314470321470438058718078009375),(1158,3547457),(1159,4259616578595242576905648076708778081968816159),(1161,3252551),(1162,3318085),(1163,121509458256037),(1165,314474553374993101358482817084),(1166,3318087),(1168,103916332499085),(1169,3318109),(1170,2535531480880623379406947543465988),(1171,3318111),(1172,5152348602382944499075917903282326),(1173,89464975227449398050234376),(1174,14362542201),(1175,139102986346670),(1176,89767428043307229095829545),(1178,14093884498192089227295),(1179,609136019573626447386241253544),(1180,38387195256937462955900969),(1181,1013430876397641873),(1182,8523251547150365327510),(1183,9408947493956987871391),(1185,75264118741659659755913369),(1188,3514721),(1189,2596448046424512667958534423838752),(1190,10201538647),(1191,7261870196598804012851693875413014),(1192,3481957),(1194,255046176679795866753950859272),(1196,3449191),(1197,3481959),(1199,1148555359906750654),(1200,77076400387152422738755614),(1201,14020097521899533074524),(1204,126034354072493372836585513),(1205,129757943038001),(1206,4095636594410358423596),(1207,314473344264642967556124311583),(1208,4649079449018291306540),(1209,1040455222470844551),(1210,124826092412252981700476978),(1211,1134992872366907445),(1212,1026930674324283433),(1213,6247269378149671555080555692457990),(1216,14056995511447355031656),(1217,1139516820946346144),(1221,16980582631),(1222,1031448023215964293),(1224,51180267766099007765533847600513851412),(1225,100615582834820),(1226,604186074354943536044875022504),(1228,3137845),(1229,11437373174605322559519),(1233,9076811512392852299977),(1235,1139536614907257025),(1236,14499433610549794291756),(1241,9408965501208470495415),(1242,900803498021822473),(1263,810733703222796349),(1286,455608181404255965171851526174),(1287,1035953269896061033),(1290,1139516820879220905),(1292,67704494910301063121977368),(1296,136353804632183),(1310,1135012667871666273),(1316,1035953272043544681),(1330,8560302678328783478967),(1337,1139547061609234532),(1344,1144050657679908961),(1346,96718788228420168440864797),(1347,13422764129),(1348,15033376855),(1349,15034138745),(1350,9076653869361651949718),(1351,6936804533563372576901),(1352,115457138711705835902058558),(1353,115457138711705834291126303),(1354,6383316631413488566420),(1355,3383607),(1356,14093884498192760234015),(1357,3416445),(1358,7564052382712138514580),(1359,631419546256333135841051639974),(1360,140203706269907),(1361,11437535333329435811862),(1362,7748648030109607269857580502409238),(1363,1013432525530955935),(1364,123710025072799),(1365,11437512784544503603222),(1366,8486529200182671515712),(1367,1148557009912430812),(1368,1148541614467727510),(1369,1148536116573626521),(1370,3383679),(1371,56826191963905616159858828),(1372,87421443301508),(1373,1013428127551529110),(1374,93091568025196665124397081),(1375,574474000815771167788012716168),(1376,15905816676),(1377,1121531562716209321),(1378,134702322122872),(1379,139104798736604),(1380,8301863582922177691784),(1381,7121271962204766388360),(1382,108203214782563847118823494),(1383,14130782487742193238120),(1384,174245675812417329786539773494813264371753),(1385,3121473),(1386,113260906021007),(1387,869283249036984350),(1388,103669742931986839857840166),(1389,123709958095049),(1390,96718788228421267818274845),(1391,1148557007965921461),(1392,124826313813698317728014367),(1393,115457101795697489711996990),(1394,1148544913472061599),(1395,2548021),(1396,36572293687334791633207316),(1397,9408807852679108141215),(1398,9335151505515361149124),(1399,73753182891143743537709225),(1400,8302034753246343700625),(1401,2596398512802681696328759917281321),(1402,1040449725517078678),(1403,139104933036216),(1404,9187491976835109216406),(1405,1148557009576886460),(1406,999917328266420359),(1407,14093884498192558989367),(1408,136902688022697),(1409,9408852905719019782279),(1410,3137857),(1411,869283249036443676),(1412,2629943),(1413,16711753912),(1414,1112492474403037332),(1415,70124818818631641123307656),(1416,106115691282558),(1417,421969742839342269307199717212789095317508),(1418,869298094524981415),(1419,123709823721632),(1420,68009641365164960433545370),(1421,11363739315200122454036),(1422,139102986403940),(1423,16980549684),(1424,3320765255823988736044),(1425,136905573982392),(1426,136905573720217),(1427,9002857885867424587923),(1428,869299194305118377),(1429,968384434159108228),(1430,77076068480927015890034836),(1431,1139548159443738805),(1432,1108020212937572502),(1433,3088693),(1434,9408695262688423854230),(1435,8560329705973257527462),(1436,1139548159779184797),(1437,139654620700759),(1438,11806776465076047446048),(1439,86321931657268),(1440,84122639171612),(1441,1044947826982305928),(1442,105015844151461),(1443,3416373),(1444,139102986543292),(1445,139101979771037),(1446,9372022476213258363054),(1447,9334881264245931221140),(1448,7010591510958125162646),(1449,140200551833772),(1450,88520954478656),(1451,8560158546095726952584),(1452,1108003719122149526),(1453,725165861937872960),(1454,725163659088871452),(1455,127007486189734),(1456,3449209),(1457,3088705),(1458,2596448045819606860650316225044509),(1459,107603142445550652047007842),(1460,8449622213886123122823),(1461,1013428126947205270),(1462,3383655),(1463,107900983300638041969311782),(1464,115457138711701986202050622),(1465,1139541563179573456),(1466,8191322743814277611670),(1467,1108010317802823878),(1468,57429880105953286979477646),(1469,1139534415682732237),(1470,139103322226893),(1471,77075773324008039138902151),(1472,140204444647608),(1473,1148541613997547673),(1474,38690090808141321588875284),(1475,1144045712428294318),(1476,1071984268623323333),(1477,1013424278723928224),(1478,828754151395762311),(1479,1148557009174118615),(1480,1148524020133863584),(1481,96720596288596104649867319),(1482,11400619296397084475414),(1483,869294244422164616),(1484,84122774044702),(1485,7932928714643804045462),(1486,7416460413525734768776),(1487,9334921797191997825177),(1488,2596363850481581705682162454626329),(1489,2596457951153752716569418014277668),(1490,2596457951153752716569418014162964),(1491,16643792983),(1492,1121523314164293729),(1493,7416311777694326096017),(1494,11437553313092724842521),(1495,53173907054535285133646356070992977980),(1496,7416419867933875028113),(1497,7674624745369370738828),(1498,136901614051380),(1499,136901613223960),(1500,136901613240344),(1501,11437553318590417354790),(1502,316951035850177090650282180640),(1503,314474553190408538990710325280),(1504,74357940935341590908985522),(1505,1337602078234935316),(1506,828746453202690069),(1507,6789122481387425824901),(1508,115457138711704186097483831),(1509,1044947826982289544),(1510,711652310518341665),(1511,201766424133708),(1512,4095636601008770613294),(1513,49186385326458575875424773454640259110),(1514,96718788507646093647151135),(1515,1148557009711120606),(1516,316951037953259041289128001574),(1517,9224241334949502181530),(1518,8449437548707872874653),(1519,139100905971886),(1520,11363716799950899028004),(1521,1121496924677243028),(1522,1139531116677685405),(1523,76473561146694288360972489),(1524,11437512784544503603238),(1525,11437553318590417379366),(1526,5152341179578412069757485218709652),(1527,7282011520937694285564746496647209),(1528,89464348029142593159110694),(1529,100617327853740),(1530,76473634987712128990462130),(1531,38388006895662307465281567),(1532,869295895434494109),(1533,869299193499615293),(1534,314474552304843223513463832608),(1535,2596435651003860257737006890909728),(1536,2596435651003860257737006890876948),(1537,8781695134059420057773),(1538,130857454665901),(1539,8302025743298712887456),(1540,9298230997419579539660),(1541,7932969247039242313876),(1542,140204578291884),(1543,2596457951153752788629761435336736),(1544,316950433490412286018457042976),(1545,9298230997419579277484),(1546,549700692145356836058130727057),(1547,74357940935341591244529842),(1548,940873120095352198416701169733),(1549,74355948497810652302508182),(1550,38388007003766291043885087),(1551,9002857885867559002276),(1552,7261870196599025378302320429162534),(1553,106115557138606),(1554,103915996954781),(1555,1139538264443338916),(1556,1071984270032773325),(1557,9002839869819446468756),(1558,1121499673590669476),(1559,1121500773102297238),(1560,1139536614907035805),(1561,7932928714642595979400),(1562,16712015944),(1563,96718788498638894392385561),(1564,96718788507646094452588591),(1565,11437373174605322436639),(1566,1148557009711120574),(1567,11474370266437979136041),(1568,2596440602764017399259206200377376),(1569,62870636653085369849487502),(1570,114852675792886372512530483),(1571,63475357754257671850197139),(1572,96718788228420167501348881),(1573,7416419867934143488133),(1574,136904768299161),(1575,93696104744499372399837215),(1576,7084252354570109820981),(1577,1121531562716209305),(1578,140202833862860),(1579,2352974934330993486388430870093844),(1580,316932297389270077608584019990),(1581,11437553330685045284895),(1582,130857454641328),(1583,113260906135695),(1584,89464347903039054343880729),(1585,1121531563521679544),(1586,702645114888167556),(1587,136902688121001),(1588,9003056068993060806857),(1589,23576857594774246954082331),(1590,72241914774010535626440844),(1591,2596462902913688551228471345864751),(1592,1144019871287582878),(1593,11437553318590417379350),(1594,136903627571381),(1595,9076811512392852299974),(1596,1108009218089869510),(1597,1108003719121903763),(1598,118210789040275),(1599,968374535333134468),(1600,77076142303933757819977876),(1601,9408965501208202059959),(1602,869298094525046944),(1603,8301904129064598503583),(1604,73752887558569537844977832),(1605,707149264137011332),(1606,9076694401758298259591),(1607,38387490413869084560539692),(1608,1044958822098567304),(1609,16711999672),(1610,8781695141208258961583),(1611,1121530463137636536),(1612,1148557007630278815),(1613,69521019982603231002017926),(1614,314473344264642967556124303385),(1615,73751264213560904599675013),(1616,9408668240540568223894),(1617,9335115471768325136545),(1618,1139534414541824160),(1619,869298094524858527),(1620,123709957988512),(1621,1013428127618302111),(1622,123709488226464),(1623,1013424279126278301),(1624,123708816752797),(1625,1013430327111319709),(1626,828750302635278469),(1627,1121531562514907305),(1628,9334881263145278742681),(1629,8523251547150365376687),(1630,1139516820879122592),(1631,9113547359708362563741),(1632,9408708773487305965734),(1633,846777897163235461),(1634,1035937873579024425),(1635,16912425077),(1636,105014636109975),(1637,139105000005820),(1638,138547123183737),(1639,9076843046387410083975),(1640,1148553160883462334),(1641,9408911461310067622054),(1642,1148524020201070752),(1643,1022420481855627428),(1644,140204511650014),(1645,1022418282630906004),(1646,1139534414541717664),(1647,1071982620496699568),(1648,8707800057628622971040),(1649,1148541614467629206),(1650,1040457422433992870),(1651,74355727132375417770549383),(1652,8523224525002509566087),(1653,106115154485408),(1654,2393581855892524201324165458182182),(1655,115457138711704184554004511),(1656,77078097870501145153880262),(1657,631424984909861365480298971270),(1658,8449437547608159715461),(1659,9076874545743393079471),(1660,9076626847213997645974),(1661,76473819184913246393303190),(1662,108203214782563847118823462),(1663,8523251547150365401238),(1664,8560329696077853819015),(1665,74357940935336641697374386),(1666,9076626847213796245567),(1667,67102172214685994126139542),(1668,139102986395829),(1669,9408668240540769550486),(1670,13208413748962578186278),(1671,13208332683068834390054),(1672,114852638899398225093468220),(1673,1148524020133961878),(1674,1148553160883183793),(1675,16711606453),(1676,1040455222471213192),(1677,6494006103054195196039),(1678,1117002666804437017),(1679,8301904129064263057567),(1680,85772108734599),(1681,123709822853153),(1682,139101174472878),(1683,1135011022027219100),(1684,9076843046387611984070),(1685,115457138711705835902189630),(1686,2596448046424512667958534558154784),(1687,1148553159809417388),(1688,1148518522441425049),(1689,9261364533069014925476),(1690,1013429777355866272),(1691,9408947485157673500831),(1692,136904768413877),(1693,136902151168181),(1694,16712114228),(1695,2596448046424069770453782051946525),(1696,21270224098195474827458447551657934879),(1697,314473344264642967556929617951),(1698,1013420430365892744),(1699,13422764119),(1700,15301812341),(1701,631425893670432554441829171358),(1702,1144014365272825887),(1703,73751264213560905203613829),(1704,8412616117600708796470),(1705,125357748330601),(1706,138553766912117),(1707,123709958095055),(1708,1040435979809628329),(1709,1033125767164584837124),(1710,287228385649131817761157406740),(1711,1148544913740587177),(1712,9408708773486836179104),(1713,9002857885867424759941),(1714,1139534415212847257),(1715,4624934140076169162931527503552660),(1716,31131979875570177766735876),(1717,1148557009710866622),(1718,76472970796818191319736488),(1719,7932996253789706584092),(1720,1130538760830238870),(1721,13208332683068297371689),(1722,7748648030109607269857580032450585),(1723,968373436358566035),(1724,11437512784544503373843),(1725,968380035039142047),(1726,13909313432329279275016),(1727,1148557008100319422),(1728,9002880406064719110308),(1729,16711491608),(1730,1148557007630377119),(1731,1026918033095172228),(1732,1148538315932745878),(1733,108202698242201285109932073),(1734,886400735277397602011667947561),(1735,115457138711697588155244575),(1736,1148536116574019785),(1737,968386083359547524),(1738,1139536614907093149),(1739,115463853331053361089617967),(1740,2250741493063529701382),(1741,9408852893623519674527),(1742,626471412692340653225697288361),(1743,9076667383459068944534),(1744,115457138711701986000461855),(1745,93696104730988573316341785),(1746,968387732626989206),(1747,9408965508355497582782),(1748,89464347821974261453889544),(1749,118209782145156),(1750,115457138711704186634248239),(1751,1040453574143393993),(1752,4575283464424686755886),(1753,42041845726015939180932420297231343657),(1754,9002880406064719110292),(1755,1148557008301383839),(1756,1148539963723669685),(1757,933445176853336168330711982121),(1758,93696104699460627078701094),(1759,96718751587136349269319728),(1760,3088741),(1761,1139516820879220884),(1762,113945981437170503245029414),(1763,11437841578103627202598),(1764,1148545463832150192),(1765,107598678076773038438522948),(1766,13422567511),(1767,1148557009039663285),(1768,1139516820879220900),(1769,4021840609816753848364),(1770,140203236507838),(1771,1071983720276877513),(1772,1148544913740849353),(1773,1002839635146589524105638330372),(1774,11806488233050628382752),(1775,108312969494662),(1776,96718788498638895130607647),(1777,10920940888539839766533),(1778,1148555359436914878),(1779,89464348029139843910148101),(1780,13208413752811003355174),(1781,16443154556),(1782,7932969250889076744342),(1783,9408879931166014644392),(1784,74356870862035935812698271),(1785,118203875909655),(1786,115457138711701987074228283),(1787,93696104699460626340372505),(1788,1148557009711014095),(1789,140204712566957),(1790,7637744768021773295756),(1791,4021840617514677665836),(1792,8301863596116719902856),(1793,1819489987478298665),(1794,1044962122311065775),(1795,968389382095954055),(1796,1117015866312949847),(1797,16643792921),(1798,1148557008100057269),(1799,140204713124072),(1800,9371954918371362455710),(1801,1139544860908855470),(1802,1139532215585702045),(1803,139103053660317),(1804,76473561164703735578198173),(1805,124826313813702166018711574),(1806,9408979023550479794357),(1807,1148553159809441964),(1808,31133566412661804285370376),(1809,124826313813717562738589758),(1810,89464348038150891455676424),(1811,1148544912331448513),(1812,8560329699926614810760),(1813,122060219670551),(1814,1040449725382860936),(1815,14631444681),(1816,139103590383803),(1817,8560316181430479790216),(1818,119860794851527),(1819,1139548157161939118),(1820,127557308375089),(1821,2941239),(1822,1148553159809269919),(1823,122609975935006),(1824,7748454942595938259461342417895486),(1825,124826313813719212006031422),(1826,139101979713693),(1827,15827450544176243048456),(1828,13422567449),(1829,12953534641),(1830,1035953266741813289),(1831,9261364504478491115668),(1832,70126220933327874010955926),(1833,981902929958609095),(1834,40546078726349731936860903593536077972),(1835,7674633752568625479820),(1836,316951035850177090650483589142),(1837,1013428127551193233),(1838,8560226111637156855941),(1839,1044947826981871749),(1840,14056995480657136582688),(1841,1040453574143320214),(1842,8560316181430479683716),(1843,609136625549358428175966994566),(1844,1044945627757289607),(1845,1044949476249747589),(1846,8560316185279173566662),(1847,2596403464562838815329111993745430),(1848,21270224056100978138143382098443239432),(1849,1396198901773951014),(1850,93699942342885263777652774),(1851,923348437818286213),(1852,762601591532319595810621988870),(1853,99512312578073),(1854,999917328266616967),(1855,1040453574142902404),(1856,106393183441624262893076512),(1857,115457138711705835902189662),(1858,9408974512256620175567),(1859,66498484090639526938181777),(1860,1148555360443285679),(1861,7674633752569565028492),(1862,1148555360443162783),(1863,140204444647656),(1864,487337521147055890867025548293671013965856),(1865,107599010100150317097787465),(1866,93696104744499372198453273),(1867,12027664488512367419431),(1868,93696104915636158038458375),(1869,51509674068472335329081600336944316420),(1870,7674638256168252850309),(1871,140202431144134),(1872,11437274089914821238809),(1873,114852675792889672121196597),(1874,1076486768202145926),(1875,122608969900183),(1876,981886983952621719),(1877,1013423729102028959),(1878,549707643026093256057979797638),(1879,68010157747890537482051728),(1880,107598678076772488547999780),(1881,115460643593078191650512958),(1882,139104932528311),(1883,140204712960220),(1884,139105000005852),(1885,8560226109437932413073),(1886,140203236270257),(1887,631424986976117399559463297158),(1888,1035941177416278153),(1889,609136020865038153478327918729),(1890,123709689569486),(1891,1044961021591658672),(1892,140204444524728),(1893,74355727132375417971966087),(1894,9076798001593969991833),(1895,31131795439656287464644612),(1896,626455997522896847766402809991),(1897,139102986404013),(1898,6789217058628868120709),(1899,6789122481387425898629),(1900,7932991765588678590617),(1901,110511187443849),(1902,828749752879423623),(1903,16711983288),(1904,139104932782264),(1905,1148545462221480112),(1906,828750302635262087),(1907,4503205020737253030085446568378502),(1908,9003056068993060610221),(1909,9187550532977523703905),(1910,1099008066954502308),(1911,136905708314808),(1912,1139547609352380569),(1913,25994783138088232987705348),(1914,8523364151435908800665),(1915,869299194305118383),(1916,1035925232349929606),(1917,569509848836932696514374058118),(1918,9187527981989809660036),(1919,1062977070509400240),(1920,1013430876867518665),(1921,123709957939360),(1922,3088695),(1923,136905708314825),(1924,1013431976714576025),(1925,6789163015433608175749),(1926,140202632265903),(1927,2596448046424512685994376161935428),(1928,1031448023216103557),(1929,1108012517094449353),(1930,9408884439714182586569),(1931,8781695141208057897161),(1932,5030535291636561755090362555351188),(1933,140202833731774),(1934,1013428127551529120),(1935,113945538611733793492992036),(1936,7121271962204766388372),(1937,8043649699386536173714),(1938,1139540462862344349),(1939,7416419872881677353108),(1940,8560329705424642711685),(1941,1148548761964232863),(1942,9335097460119131701424),(1943,1148541614467727558),(1944,66497856775238581711192197),(1945,134705074331846),(1946,1607818055877165076),(1947,1108003719927685270),(1948,7416307274094698725521),(1949,9187325324955051303060),(1950,140204444647625),(1951,2474746160557239841457292339200020),(1952,123709823385745),(1953,1071986469257158801),(1954,1121530462063829145),(1955,136905574113481),(1956,74357461319993474833260710),(1957,2596440602764017399259205999001622),(1958,96718788228421267012976657),(1959,9187518998432538239112),(1960,2596457949942945162422234955120671),(1961,108207678930658481849253958),(1962,136904768495769),(1963,16712106215),(1964,136905708437733),(1965,1148541613997547665),(1966,1108007568553951367),(1967,1013431975707672733),(1968,999917328669024391),(1969,96718788372538105295929375),(1970,136905574121687),(1971,139104932921559),(1972,139104933036264),(1973,2393557084698662332589892580884502),(1974,75264155684704446714396840),(1975,1108003719927357575),(1976,136904701452423),(1977,1139534415682330781),(1978,2576121065840441939717401652568095),(1979,21270224108100204067579118778065346585),(1980,123709823778911),(1981,13245334237813953413158),(1982,11363757332347545362452),(1983,93091568047714663261249556),(1984,8560257636834548449415),(1985,138003609215111),(1986,96718788228421268288020505),(1987,21270041417842830534731417193088802841),(1988,1013428127148531847),(1989,11363739317949035880468),(1990,477893217953014655491589079172),(1991,8302034753246612496544),(1992,8302025738900263403679),(1993,1148541614467653792),(1994,96718788507646094452449305),(1995,1139516820744904864),(1996,968373436022988947),(1997,1148541614803312848),(1998,1071986467646464175),(1999,314474553190408538990576066592),(2000,1013428127551135879),(2001,13872528070710259417189),(2002,8781695141207319584934),(2003,16711614633),(2004,1819489987813892140),(2005,1108007568822427783),(2006,1121530463137497257),(2007,1040449724912681107),(2008,4949472504704233369552123816231060),(2009,140204712960188),(2010,77078245480477031203790999),(2011,1459226207484157956),(2012,631424987086793362052367179927),(2013,70124486732196270763475077),(2014,1139548709803647145),(2015,96718788372538105765789725),(2016,64987400661665223802036359),(2017,1148545462288638128),(2018,1148555359033942175),(2019,1121531562514981047),(2020,1108007568822427798),(2021,7416419867933875028103),(2022,7416419880578728534151),(2023,7932955736241568268438),(2024,74357129229046807124172950),(2025,7932955736791659626649),(2026,887310291930628229),(2027,7932928714642126086279),(2028,9371954918370355814558),(2029,139104932520089),(2030,8449437548707872800916),(2031,1139534415212953804),(2032,8080475631340185878675),(2033,9003056068993060544676),(2034,9408663734191356371094),(2035,96718788498638895332106272),(2036,8744801651410163278022),(2037,99516071190662),(2038,86321931657350),(2039,8301958157414907936913),(2040,17114800359),(2041,1148536116506861766),(2042,72241878047169870420320452),(2043,68916926115773679280496776),(2044,9408911461862038323398),(2045,4237560836867048528923968226394406130500648966),(2046,1148544911861424294),(2047,999917328065093785),(2048,62871669796875180555960452),(2049,59488916131983744046680402108340305926),(2050,136902688039081),(2051,711647912471830561),(2052,1396180210076278806),(2053,123709689569481),(2054,122060220457095),(2055,631425893818114622012281028799),(2056,62266801009150399167463567),(2057,4503234731599910820776388678795406),(2058,999917328065290393),(2059,1139540463332106397),(2060,21270183533376267524117599657289572381),(2061,9408852905718818726041),(2062,1008906932113825913),(2063,56826302738945650591973523),(2064,70124486754712069675851909),(2065,13872528070710259417141),(2066,1040457422434017446),(2067,8301827550826086908040),(2068,1148544913942175945),(2069,89464347758918368374235153),(2070,64986552030352146263359623),(2071,1148557009576632508),(2072,9002961468658854166676),(2073,11474451341128017805416),(2074,140204712976574),(2075,136903627546777),(2076,136905574113495),(2077,93998705413544518783713342),(2078,73753035317191153793925269),(2079,9261373532570748764310),(2080,8301904132363334844569),(2081,8449514115399096279176),(2082,9076653871010986516646),(2083,76472860093844548159160452),(2084,9335178538108174434461),(2085,1112492474403037348),(2086,126034501659974902867107860),(2087,96718751587136349269131295),(2088,8560226109437932355718),(2089,16711688361),(2090,1139547611432755353),(2091,7121204408760111628421),(2092,1040449724912705683),(2093,9372008966515296960686),(2094,1013428124397068433),(2095,75264709141078651300290758),(2096,112163609419941),(2097,1139538264174731440),(2098,123709957546129),(2099,139101979811997),(2100,869295893890179121),(2102,9408965514402811355295),(2103,15101280465),(2104,13134545706772720951337),(2105,136904768397465),(2106,136905573720233),(2107,257522057164172478927826354196),(2108,11437512783995016241190),(2109,108210298305266000844955695),(2110,136354877857879),(2111,9371972933313453039716),(2112,77078356151936474907336882),(2113,1139547608412856503),(2114,1148541614467260561),(2115,118207768879236),(2116,98966516703367),(2117,255046176679795867854066466838),(2118,125907840344228),(2119,136904768495799),(2120,7932928713543084351635),(2121,139650191532151),(2122,113945243463828611120046100),(2123,122060220211335),(2124,314474553374930038865783070751),(2125,1040455223410417811),(2126,1040455223679312073),(2127,14093889002892771942487),(2128,314465485176778209904411656236),(2129,123709689569425),(2130,8265145769249180598430),(2131,9187491976835109413023),(2132,2596462902611752244225042985443366),(2133,4523294292652238978202860016558118),(2134,1035941177416278183),(2135,30829305680793252013326340),(2136,292187098531873319065309487142),(2137,114852675801898521180602428),(2138,2576175538225075449395465706487852),(2139,8523409190179820527769),(2141,11363649245956354228265),(2142,11363757363134139375652),(2143,89464348029149190027550728),(2144,136902688038976),(2145,17531453724441157293981700),(2146,9335178530961617551548),(2147,9076653868811761819798),(2148,4686036011203080994878),(2149,96718677692073663508422681),(2150,30829748429675369062522886),(2151,1819524072808636460),(2152,96718788228421268288118801),(2153,1139540463197888669),(2154,8707894637619850805385),(2155,1108020213407473814),(2156,108205022599515166275854406),(2157,702645111263600673),(2158,1071986468787191953),(2159,21270102396305979559557378721255235601),(2160,108203399286036679835312166),(2161,435612939840078501487211919295455374417957),(2162,13872528070709319868471),(2163,96718788372538105765634065),(2164,1148544913673478303),(2165,940873120095352198417305051181),(2166,14093884498194371297374),(2167,1013431426824650909),(2168,123709890871453),(2171,93091014645392451370721300),(2172,8523251546600475140246),(2173,7010591510957722427527),(2174,1040455222471213252),(2175,1032478867289171909012273487901),(2176,1139536614907257008),(2177,1139511323186667673),(2178,9335065917328211706009),(2179,9408708772937214402710),(2180,74357498236005667501957255),(2181,106115691372716),(2182,74356059178275094828253334),(2183,9408663735840623763606),(2184,1148544912062988454),(2185,1013398437112299536),(2186,11363487112520941248532),(2187,8276168943170207795639795449389118),(2188,139103590645821),(2189,89464347848994209547993124),(2190,140203236565190),(2191,1139534414273028249),(2192,9408695262138332397718),(2193,7121267459154894831764),(2194,9408663734191759081622),(2195,7121289988698641997972),(2196,1062973220607885481),(2197,1148557008100139191),(2198,6247269378149671555078905619709958),(2199,140204511649982),(2200,1148555358832697527),(2201,108202919607636518030991401),(2202,89464532510091380156342280),(2203,1099008066954502340),(2204,10921269719486788083750),(2205,54709649410832983379918876),(2206,74357498236005666696560806),(2207,68009493773190275196436625),(2208,1013431975439229081),(2209,1013416031178530975),(2210,9408979015856314458293),(2211,1099004218327802025),(2212,824246153117745284),(2213,905324691513983121),(2214,1062977069368598703),(2215,77078356052838589461323934),(2216,7708078259142072991503992664530980),(2217,1819489987679658030),(2218,107598678058758090038738980),(2219,140202632265839),(2220,5608458752490387791896),(2221,12483698857),(2222,7416428880081804624008),(2223,105015642783903),(2224,9408965512753544028359),(2225,77078245480481431196590214),(2226,609138438975003871658447847592),(2227,67103463518288104782012566),(2228,21270224085808818997929907575645798420),(2229,99516339626118),(2230,6678405983748827086872),(2231,11806776492018310324256),(2232,1071980419862626473),(2233,11363649248705133297709),(2234,1013398437112283152),(2235,62870599701049876713406600),(2236,100615985488004),(2237,6789226074075533926550),(2238,93091568245876895357747245),(2239,7748672788910392995490671335276591),(2240,869299194305134752),(2241,1013416031379972253),(2242,5172482445883365844188034225176712),(2243,8301958181607116439685),(2244,628947897897719350262158770324),(2245,222660030251014),(2246,109961364316247),(2247,9076843046387410395302),(2248,1062963875161702575),(2249,93091568025196665124528169),(2250,6789217066326187810969),(2251,609136020754357694537387278535),(2252,13208945173718607781929),(2253,8523422693281114529927),(2254,74659729681887830950191268),(2255,115457138711701987074228275),(2256,136352864600089),(2257,124825944802264998271033414),(2258,1013420430030348441),(2259,64684800195310100008870021),(2261,8302034753246343667857),(2263,1008928926910218396),(2264,9335165016312028504233),(2265,86443915016481287933517846),(2266,140204444549349),(2267,139103322218702),(2268,716158662817661060),(2269,1112516666678870180),(2270,74356280539203979342659716),(2271,1035927981732978822),(2272,139103456428220),(2273,8523220018653901873302),(2274,1062977069167222960),(2276,16711491737),(2277,70126110266370382546649264),(2278,136904701313193),(2279,126456051982423),(2281,140204444655847),(2282,1148541613527785629),(2283,37479061866046405432614940),(2284,76473118316730334515224745),(2286,139103590703292),(2287,1148553160547639473),(2290,4990042273254063605149242020479144),(2292,8560320698774204096645),(2293,74357498236005667501695111),(2294,1139536613296578748),(2296,8523265057398753271955),(2298,1139536612759666865),(2300,1139538262832521392),(2301,9039904516195933970589),(2302,129757942767783),(2303,9335079424828760301736),(2304,9335174033409303806120),(2305,8264843959344669401113),(2306,9335151509363181977757),(2307,63473233261632646361408555423021670444),(2308,74357498236005666696650924),(2309,76473819464163364680687788),(2310,67102135271650004401569934),(2311,7416415363784491827345),(2312,19647295310230786880356356),(2313,9371765731442414837814),(2314,1013430876397346969),(2315,1764730586160950556006421274607620),(2316,15237587135461690163251),(2317,1004404982089474194),(2318,139104932913353),(2320,123708548317279),(2321,1013423729102020761),(2322,1139544860908699805),(2323,71335183677949800816607364),(2324,3969848465594599379602773812884663590067707940),(2326,8621046651157975999391358970568708),(2328,136902688120985),(2329,93091567993669817861308421),(2330,8523328117689812320390),(2331,1139516820879048857),(2333,4624936622001504097633719058374792),(2334,5903647236803349586053),(2336,15975452360722967076886),(2337,73753182900152591254454440),(2338,75566055071195379099197599),(2339,8486529178192438960152),(2340,8301845569623179829383),(2341,307042075775556673538286297134),(2343,139103724306519),(2346,68009715161141307633746065),(2347,59157217600373864397638674666116907012),(2348,105015844151468),(2349,139103322218524),(2350,1139540463600836772),(2352,21270224085808818997920896526691065876),(2353,9076653871010919268502),(2354,11363716799951167463444),(2355,8560302670631463428232),(2356,792374717153412948367394471956),(2357,139101174472881),(2358,13422485529),(2359,15033098313),(2360,136352864329753),(2361,16643711001),(2362,1148557006959206557),(2363,62870046294216368882516103),(2364,131406270963909),(2365,76472860107331148657958965),(2366,123705863905308),(2367,11363649245956488470569),(2368,11363649242107862032389),(2369,93997782959210404992327709),(2370,905329639316308121),(2371,869299194304995481),(2372,76473561142190686250369192),(2373,869299194305093801),(2374,1148557009710751933),(2375,1139541561568633005),(2376,4219246330294658328979492876386436),(2379,1062972121566273712),(2380,9335115465172194959549),(2381,1148555359436939483),(2382,108202661339699891323461673),(2383,107598678045244540498288645),(2385,76775497444674020832575662),(2389,16644751560),(2390,16644636759),(2391,10201260105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733371,get4 s2733371 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733371 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c24a2c78f1ae1 0x2cc64a28ac71662 0x189c28382ad0e4e 0x562156d047001a) (w 0x180c3384d71800e 0x3fe2301c5d50bb2 0x3627fcc74b0a16 0x91406b504786c2)) (q (w 0x42e62288488a0d7 0x43ce88e80571161 0x464a87ac3d52305 0x3acc2eb5193886a) (w 0x3ace3c787990ffe 0x46a63ca87a10ba5 0x1fba82ec23120b9 0x241c54b8b612012))) (q (q (w 0x194c0bf51ad9206 0x43e60a090f8a38f 0x10642188b410739 0x177c61a51d18706) (w 0x388e7118902a3b7 0xe28f0c3dd1925 0x10ac01c51e38852 0xaec233887ca3cf)) (q (w 0x1e1c3c6825519e6 0x29747648b2514aa 0x26dc1078347097e 0x1640408a410db6) (w 0x3c2c0be8c4b1412 0x52452891e114ae 0x4ec006814113f2 0x10ac0a289e71fda)))) (q (q (q (w 0x285c1ee8eb514b6 0x476c3fe44bf9a2e 0x12fc11c8a531e17 0x52452883dd13ce) (w 0x1bc43e82ba897f 0x29c823487d868e 0x26dc2d882410102 0x2d4c2ef8a5310fa)) (q (w 0x1e3412a8cf308ce 0x28243678c350f0e 0x29447d387fd164a 0x4ec0a2800d0292) (w 0x81c68b8a170852 0x29540a089f9097e 0x296a053c3dd1d92 0x243456e4cf39d6a))) (q (q (w 0x296c49a8863134a 0x29c52e84791fb6 0x294468b8a17097e 0x29e0a089f90292) (w 0x35a439b8c6b11a5 0x1ae45668e930502 0x238c4748b6d12a2 0x1a2c21b88012176)) (q (w 0x3b3c56c85cc897f 0x442c17384bf0f02 0x95449b838f08ce 0x10dc52a8d270d16) (w 0x1bfc5048c850f1a 0x90c59289e70d9e 0x1f748c18f552392 0x3c3e8811707ba))))) (q (q (q (q (w 0x28c409d8145001a 0x29c8608a4109f2 0x1ebc40d91e114ae 0x29443248d17142e) (w 0xe3e0a089f90292 0x12fe1ee823717f1 0x524528838f24dd 0xe3e05390c11482)) (q (w 0x13742e6c37d1c95 0x349c5c886b9926e 0x2d523c0c491190a 0xe3c52e87810bbe) (w 0x345c1ee87dd1036 0x29040a48a5123c2 0x29c51884bf2182 0x2e32053c3dd19e6))) (q (q (w 0xcb41528ecb2492 0x2c943c683c3078a 0xe3e1ee87dd2392 0xe3c52983dd1e15) (w 0x29e68b91e1014e 0x29448f083dd1285 0x29e1ee8fa7014e 0x4aba25fc21f1891)) (q (w 0xdb462b4781814e 0x41647b790509287 0xad256cc5050fca 0x233c1288eb105da) (w 0x9464bf877b1312 0xeac01b80e11de5 0x41ec18f892b0752 0x233c47c82850f92)))) (q (q (q (w 0x1ed43828e8e806f 0x239c71d929c81c3 0x2fe63da8f589723 0x211262bc72124b9) (w 0x20043e18acf959e 0x15542c94cf38f4e 0x105620a864c9ad3 0x18a47c74eb58e6e)) (q (w 0x3ab42c281f69d93 0xfbc7d341f78baa 0x3b2e28985dc9d5b 0x1a12779c5790a25) (w 0x3a5c35a4f0b8cae 0x48b44744e978d6e 0x32aa7acc36d11c6 0x15643404f8f8466))) (q (q (w 0x3d263f28f489fb7 0x3052823c5ad0ff5 0x50c5b5505182aa 0xdb42158f4a96d7) (w 0xddc3dd9080a183 0x13645a284dea3b7 0x47be32a8f5ca3c3 0x11828f9c64f1eb9)) (q (w 0x118620382df092a 0x209249dc5b11275 0xd1621c8345226a 0xf2c68980531981) (w 0x5145bf443986ee 0x44d60a2800c96ff 0x2048fbc0750019 0x1a2c18f8e90a43f)))))) (q (q (q (q (q (w 0x3a4603c9276863f 0x48ae37c85031cd9 0x42ea8a8ca9b22a1 0x31165a38a9b188a) (w 0x4542624c2231891 0x83c2615151968e 0x142c694522d868e 0x48e62f38a4ea45f)) (q (w 0xb7c17b830320b5 0x492614283b0a47f 0x3f227e3c7dd1f8d 0x10ac5ff524d8cc6) (w 0x21bc54152518f5e 0x2fcc886525380ca 0x38960388e2497e7 0x31da886d1eb1ccd))) (q (q (w 0x3c7a63bc7e50a16 0x1a3459b4f1f8d16 0x38c07481c4a3d7 0x3f421b8386a4bb) (w 0x4a4e30081a2a4bf 0x4e26becd7d0fdd 0x23406c4139844a 0x32266448e4aa52b)) (q (w 0x4a8621882190985 0x3f22816c3d52059 0x141487e52a58c9e 0x41c41428b6ea1fb) (w 0x3d625b7c6d50d16 0xdb485d8b6f09ca 0x1c2c7b344e58fa6 0x29ce3d98a7296df)))) (q (q (q (w 0xdb410b80fd1801 0x2bfc2ba8844a54f 0x3e401f8ab5124a 0x3d2c30c8903002e) (w 0x3e7c25e92511802 0x1f3c400836d177a 0x1ebc4318473254e 0x83c7a649258862)) (q (w 0x1e2c7dc8ab0a54f 0x47127dcce8f0f0e 0x4f42ec52a98e56 0x4ace0858174a563) (w 0x32a219bc337018d 0x11e45df4ca98cb6 0x4ade20384aea56b 0xe3a95cc2411e81))) (q (q (w 0x2a5c739438f9926 0x39ce27b88c50baa 0xf2295dc33505c9 0x1ad413e84f716b2) (w 0x386c4814b598d6e 0x4af60a6800c9c37 0x30820a9c1531cfd 0xfca95fc8f912b2)) (q (w 0x2f52960c14302aa 0xfb48e64bd5841a 0x1ed437f8e8ea39b 0x2fe63ed8bf8a587) (w 0x4aea962c5b11f1d 0x101c3b48767060e 0x1d7c1a9874ea577 0x1f5c6688eeaa58f))))) (q (q (q (q (w 0x4b261b990c299a3 0x10fa2e6c5cd09ad 0x1da221fc2371ac2 0x4afc4cf4d61a58e) (w 0x4afe3e78845134a 0x3f4624781551fa1 0x2062963c6f90ff9 0x182620987a30c12)) (q (w 0x3b1a965c79910ad 0x121c9314ec78b46 0x34948fa52638fd2 0x83c4b751f586a6) (w 0x4b3e1c080f0a59b 0x44da917c7e5245d 0x3eac28952d18e46 0x26044b152d39d3e))) (q (q (w 0x5543f485dc92c7 0xcde2c48336a5ab 0x20ea2c4c7e91d99 0x15f42bc883b9542) (w 0x2f262398bc88af3 0x3442317c5470c5d 0x3b363d387c31302 0x47b274cc0411d31)) (q (w 0x19b42a452d79a4a 0x2a8c5e4466d9ca6 0x4b666ef85369547 0x15a27ecc5431fb1) (w 0x2e3a057c4eb015e 0x48ba96dc7450cce 0x41bc33e522f8dd6 0x4b768db865702fe)))) (q (q (q (w 0x387a828c22720a1 0x53c1e252df8fc2 0x4372970c7e906fe 0x121486450dd86ce) (w 0x193c32a8548a5c7 0x42ce3d390b2a5cb 0x403e406900f10ad 0x439a199c333018d)) (q (w 0x103c92c52e788e6 0x35c11a80b6881f 0x4b6c96e52e981a6 0x294c0328a5125bb) (w 0x219c4388a5b14ba 0x158427952eb90da 0x155447d52ed8052 0x20944138647219e))) (q (q (w 0x265c84f8e83108a 0x1f34471888d156a 0x20548ad509f9002 0x4b628adc76710a6) (w 0x2b2a96cd0590a0a 0xbe492c4acb8286 0x16ec0ac42f9880e 0x1f8432b85d319c6)) (q (w 0x17642978ec0a4b3 0x1694748452f9e6e 0x21ce59d88729d23 0x1e8427b90d91be1) (w 0x2cee0aa85d70baa 0x21ea760c01509cd 0x21fa08cc119023e 0x187208fc47508d6))))))) (q (q (q (q (q (q (w 0x442223ac61f0a7e 0x17fa30ec7e70a12 0x16f45e045ff8b7a 0xe741dc88868c3f) (w 0xcd41e4488786ee 0x2f063f3829f192a 0x31a62a48c690a21 0x1ef43468b370b06)) (q (w 0x32562de85bb0016 0xddc20383b50739 0x4bbe7898548a1b3 0x1a9c351855f09e6) (w 0x1f9c0778cff0726 0x1e6400487bd0d1a 0x3b62de80ed0b76 0x3b486c8c950d89))) (q (q (w 0x1ef434687e701ce 0x160c0a78c6881db 0x2c59b86c50792 0x3b43d18411102e) (w 0x1ef43f3868d06ee 0x1a8c2af92ee81df 0x33fc1cb903d0d4e 0x1044077888701c6)) (q (w 0x1e8c209840d102e 0xddc34687e701da 0x10c44f340ed8f7a 0x3ba417240ef9462) (w 0x3b43de868d053e 0xb941cb8fe28727 0xddc0718bc1078a 0x1a341c980ed0f7a)))) (q (q (q (w 0xc1c1d043978fce 0x10463de826f0d46 0x3b41c98397227a 0x3b61bb868d0fce) (w 0x9cc8f4903d19e9 0x47a495543938f7a 0x1f9c36482a1001a 0x340a1cbc68d01da)) (q (w 0x151c1d082e50b7e 0x1a8c288903d0e4a 0x1ef4003827323d2 0x3430e88928827) (w 0xddc3f383970826 0x29643468e0501da 0x104e5458a62872f 0xb481e861d0019))) (q (q (w 0x1a3413784110d4e 0x104607687bd06ee 0x32341cbc3d1072d 0x1a343f382a1166e) (w 0xa86076800d06ee 0x1a3415083970725 0x1ef477442a186ee 0x1f9c28791088727)) (q (w 0x13bc3a08548872f 0x9cc00644f3801a 0xb9460b84f30d4e 0x1b24361829f0822) (w 0x3b43de83770fce 0x13ce34682a1072e 0x13bc2a48c172411 0x104400682730d4e))))) (q (q (q (q (w 0x3b43de83770fce 0x13cc285868d072e 0x16e45fa40ed8542 0x9cc27786a88543) (w 0x1bac07644118f7a 0x298c8c688cc81db 0x9bc6c044f3a4e2 0x16f63de910b1846)) (q (w 0x33a22dfc20d13b5 0x32845f646a9828a 0x27f2443c3771856 0xfea466c9b9041e) (w 0x2f061e483bf06ee 0x17e418a855517a1 0x12ec6888ea30aea 0x24144cb8ae3108a))) (q (q (w 0x238c5a3888d156a 0x20043d387c310ce 0x17e45e84bed8856 0x2b8c42283150aea) (w 0x262448687c30976 0x3a8c2aa897d156a 0x10ac688885f1002 0x2fd64bf8a9b0f4e)) (q (w 0x4a82634c37d1689 0x91472d4c95868e 0x44dc48b8c5699d3 0x40cc5dd49178e42) (w 0x1f0c433877d0eda 0x1fbc78283a89a07 0x1f243d3885f090a 0x1b9c2aa8bce9b03)))) (q (q (q (w 0x1f0c3d38ecd104a 0x209c2fc880110be 0x2a6c4c4890d1002 0x1fbc4be8ab512fe) (w 0x43242ba87a70f86 0x12f2373c86d19e6 0xa3c1d7416182c2 0x144c2ec428f875a)) (q (w 0x1de47a9885c979f 0x4a948514e5b8ffe 0x12ec17688249dd3 0x2b4c6884f05885e) (w 0x218c23984310976 0x6360c681fa95a7 0x21ca61bc863186d 0x28c70448738fd6))) (q (q (w 0x314e3ed8c528147 0x31d2704c86924a5 0x19440bf4c7587c6 0x65624681949ea7) (w 0x2f9a279c15f09e5 0x8c492a4be78f72 0x3c2e1218f0aa067 0x417a4d9c8131365)) (q (w 0x1bac694505f8fb2 0x43662dc91f29a53 0x3b1a823c231208d 0x16ec9584ec78e02) (w 0x15e63338578a213 0x42ca6f8c7e91be1 0x12342de50b390be 0x44f63dc92888b7b)))))) (q (q (q (q (q (w 0x464a099c7d50265 0x217c679518d8f5e 0x464e17c92ba99e7 0x20ea816c1452059) (w 0xdb428d483b8cce 0x47ce3c7920a8a37 0x451260ac2271829 0x1f248d651458e02)) (q (w 0x94636a8250a35b 0x4542904c5432455 0x1b6c71251518f5e 0x3b364318ecc9c4b) (w 0x3a62622c7ad1889 0x1b543834e998fa6 0x3dde3d78f768e0f 0x2d6239ecb470e79))) (q (q (w 0xca40634b598fd2 0x3242194c0d901a2 0x1b444ff520b805e 0x1b4453a522b9402) (w 0x16ac6e4525394f6 0x49c61218f02a4ab 0x19fa944c4e925a1 0x4592950c67516ba)) (q (w 0x4ac63b186c5064a 0x3f8294dc8132535 0x17f458b4fe186fe 0x7e295dc24324e2) (w 0x2d4c69752d18c02 0x41165a99044a5df 0x3022977c7e325dd 0x3af46e452f19712)))) (q (q (q (w 0x303419286c4a5e7 0x162a97ac7df0f2e 0x2a1c52252f78b36 0x42742748548a5f3) (w 0x282297dd0fd245e 0x252a97eca570db2 0x4bfe3e286d910da 0x200e40185f9104d)) (q (w 0x413a980c59b0a91 0x3e5270dc8671c36 0x413e4318935160a 0x2c6058872b0ad1) (w 0x1fa4005814f1d95 0x36f66de82b49d97 0x2af63d784371579 0x4c0e37784ed0d4d))) (q (q (w 0x4c1620083ff0759 0x3a42983c10f224d 0xf741c74e91815a 0x540089076871f) (w 0x24c45f082b71eb2 0x954345836d050a 0x1f8432b8f5c8023 0x11cc01d8bc8802b)) (q (w 0x14949585077842e 0x1f94361827304d2 0x1bac89b8eed0d1a 0x8647a645258f7a) (w 0x4ac63d392fe9e9b 0x3f6e32c8fdb1955 0x428a72bc5b11cad 0x8ec31586871966))))) (q (q (q (q (w 0x4c2611d8f40a5ff 0x16762ce86550cfd 0x355a985c21b1d89 0x4c3e2a4930d8caa) (w 0x15c62b7857121d9 0x459e332822522cd 0x3d921f4c3e90fed 0x391c47553118e16)) (q (w 0x1a042ac86849c8f 0x465e8cb8f32a627 0x22ea98ac36d1801 0x38d465548bb8dc2) (w 0x2249594e359fb6 0x14c42ae8e6ca567 0xc4c07f851aa62f 0x256c46588f1168e))) (q (q (w 0x4c6e1d7931991ea 0x353a98ecb8b1921 0x253a6a7c377079a 0x26244be88f916da) (w 0x4c7e7648e52929f 0x63e0c786230c15 0x28f43f78b6321cd 0x24348714a3d8962)) (q (w 0x1f4c85850e391f2 0x22c7dd50b1850a 0x4c8613582d89f77 0x3342991cd271629) (w 0x199442b4cd18e7e 0x18342b453259026 0x4ca620c8d2ca64f 0x2c6a995c6f50a29)))) (q (q (q (w 0x36663d58be11b32 0x198c2ee92d52219 0x3aea886c5b90fca 0x1dbc6764ebb8a0a) (w 0x1f246dd87ef0ee2 0x38bc299476f850a 0x43c08391bc8ee3 0x8044a54ced86ee)) (q (w 0x393e3c38e4ea65b 0x3f2a818c78b2061 0xddc5cd4fcb828e 0x2a962428aa49737) (w 0x2ac2997c3e119a9 0x4a9a998c13d0b76 0x11c43e487ef16c6 0x1b443458f0e96c7))) (q (q (w 0x1c0491d4f0f8f52 0x2afe14c8abea477 0x1cca999c5ab1705 0x3432184c3090ace) (w 0x119c696533596da 0x2ec611f8bb0a66f 0x4ce620f83731e95 0x44a267bccf7126d)) (q (w 0xd8428e51298596 0x32be1148cae8a3b 0x15742b191291921 0x465e3c59196a253) (w 0x4cee276808b0a75 0x38bc99ec08b1cb9 0x2524740533f8a92 0x4d063ed8f069d03)))))))) (q (q (q (q (q (q (q (w 0x43aa317c5430c5d 0x1eb421783431cc2 0x4d0e2398fbe9cc3 0x40525d9c0ab1765) (w 0x4d1e28593458caa 0x20e291ec10b2479 0x16442c453498f1a 0x4c860459320a697)) (q (w 0x45929a6c46f10fd 0xea28b2c96d061a 0xa1436c8dbb1c56 0x38ae4c488f908e6) (w 0xa9a9a7cb771e2d 0x161402853518092 0x32268fa8c8880a3 0x1eec22691051f2e))) (q (q (w 0x32227cbc24307c2 0x32261b1844d0f76 0x36f26b6c3911ad9 0x36f613f88f9119e) (w 0x3fd2882d2991065 0xf5426e8d150eae 0x18da68ac4910fc6 0x4cbc50b4637994a)) (q (w 0x4a6621b8f8aa3eb 0x44e684691391d8d 0x1ad2997cc23142d 0x17bc4e753538ade) (w 0x16ac37a92f2a6ab 0x3a640948880a5e7 0x22f443f8373075a 0xba400d825d1172)))) (q (q (q (w 0x1dec5b686970d2a 0x26244bf897d11f2 0x113450b425d8d16 0x15462a88c188d2b) (w 0x11cc1428d03257d 0x43648f7854890ff 0x1a3437583929173 0xdcc23e88d68727)) (q (w 0x6f4745447d9012 0x6f605e822703f6 0x7ee3f28505269d 0x1e2c3c983cf110d) (w 0x4a40968102917b 0x235e7a58103802e 0x37fa60cc40d05c9 0x340e54888450aea))) (q (q (w 0x37fe44690e317c1 0x4fa74cc3752591 0x48c4520413f80fa 0x113464484dea1c7) (w 0x4b265858a40a3df 0x399a1f1ca1707c6 0x4b1c282878907ae 0x319c37c8f711e8e)) (q (w 0x1ac1a54f718fb6 0x4c6e142931aa58f 0xbb444b9079258d 0x24c498c8011056e) (w 0x95436a83571272 0xbb6142836d0f96 0x24c61b6931911cd 0x416a836c66b20d9))))) (q (q (q (q (w 0x132424484930e4a 0x124e092863a8913 0xa1498c8df713f1 0x295c528906d0fa6) (w 0x3cf47f887871412 0x3db4528463b86da 0x298282dc78914ae 0x416c7a387f30fb6)) (q (w 0x18ec1768a5ca0b7 0x423c82d84b10f62 0x18ee2f1870b1412 0x294483ccbf914a9) (w 0x4b1c31d8a1ea58f 0x29043858c67211e 0x438c4e683e30bc6 0x4d5e2b18d60a69f))) (q (q (w 0x2e2c17d804b1921 0x3a3c52e53598b56 0x3fc452e535b8f6a 0x4c5c781935926bb) (w 0x1c2c2d5868726b6 0x4d6c32b8a5ca6b7 0x4d3c5208a531e06 0x4d7e1eb8b0aa6b7)) (q (w 0x3c747b893570a91 0x4d5e9af8a1e9ee3 0x22d410591b3082d 0x23dc4db878f0f2a) (w 0xd9c2678e4b1e0e 0x30242428bad0992 0x3aac2c389f90ece 0x18e4585870b0a92)))) (q (q (q (w 0x3c0c2d586870bfa 0x4804736420b824e 0x22bc90e87f326b2 0x1c2c1c187eb0416) (w 0x82e78185ab18ce 0x3f410a8e471579 0x1641b389b713ce 0x158c52d8c910ed2)) (q (w 0x82c65286290aba 0x1a1c1b6870b024e 0x17f47b88a510b56 0x20f42d58f030d0e) (w 0x27349ab8a530e16 0x4d6c87183e3269e 0x4c6c52b420b9482 0xdb492781270faa))) (q (q (w 0x287c5048a5114aa 0x1fd2264d08316de 0x132490091ed09a2 0x1f6c52844c98706) (w 0x10dc2428942899f 0x8cc4f389f901fa 0x294c50f8a5d047a 0x133c2f187f58f5e)) (q (w 0x3f1c7838a5b0fae 0x438c1058a410992 0x4bcc6688a52899f 0x22d63858a5714ba) (w 0x8f4668c5e314a5 0xdb44718abd13ce 0x20f431d87f49c8f 0xebc2338285116a)))))) (q (q (q (q (q (w 0x29547238a97115a 0x29441b681270faa 0x438c52084c914b6 0x1fd650f820b099e) (w 0x27f231dc63b14a9 0x29746fb8eff20da 0xd5c17693190e2a 0x1fcc3d287870962)) (q (w 0xa141b6870b0fb6 0x2b9c6fb48ad8fa6 0x8cc4f589ff157a 0x1f4c4568a67047a) (w 0x170431d905b050a 0xdb43858b0b09aa 0x13243fa8a1f14b6 0x133c871820b1482))) (q (q (w 0x13263c48f6c8417 0x1c2c847820b1411 0x2d343b0420b9482 0x319c10544cf8ed2) (w 0xf8c87189cd1482 0xdb43e9931a8417 0x63e329818e87c7 0x1ce4144907b0645)) (q (w 0xc8a31dc4830632 0xc6439c82891b2e 0x23cc54943198906 0xc5c4764323975a) (w 0xdb43e48aab075e 0x1f843308fc8862f 0x122c60684168feb 0x4f479348ad85ca)))) (q (q (q (w 0xf2c50b48b5820e 0x15c024853291db 0x20d61488834969b 0x4c8499e8fbb0e65) (w 0xf4c1b1870f1dfe 0x4bba606c5ab004e 0x4c8c5f94df78cae 0x442c3f48ded077e)) (q (w 0x118c20489369c8f 0x17348f244099a4e 0x42cc42f89808b9b 0x1c5452d8a5d126f) (w 0x1024675867b0ad2 0x742a685cd0832 0x13ac8c386cf0dea 0x193c2e885491cd6))) (q (q (w 0x30343f485ab0caa 0x460c7238df72216 0x158c399401d804e 0x33dc1bb84089303) (w 0x134c77f87650dea 0x39aa7b8c5ab004e 0x1d9a7ddc6f50a0a 0x3f1e2d58a650e9e)) (q (w 0x150c2a386351e01 0x162a836c74f20b7 0x258a2c5c5010caa 0x296c52e896390be) (w 0x1524327867d0c1a 0x1d9438a872b0b16 0x12342a680c120da 0x914266910b0922))))) (q (q (q (q (w 0x1fa40038c850b9a 0x9c6aa91831f1e 0x30342d58fbb141e 0xc1c8368764990b) (w 0x9c885848d098a 0x134c35c44c58b56 0xb7c83644d386a6 0x16ac01387651ee2)) (q (w 0x2b6a35cc4dd0fd2 0x35541838981003a 0x134c35c401d804e 0x134e8c187e9098a) (w 0x320c42c879b19ed 0x1ae63f484910cae 0x9cc4c6801f1fb9 0x134c183801d0812))) (q (q (w 0x460c3f480270b9a 0x30342d58fbb0d72 0x3f1c3808c84803b 0x121c24684c51c96) (w 0x30348c186b9003a 0x1e8a00ec5ab1f76 0x10dc49b44098f7e 0x43bc34344c58f56)) (q (w 0x134e11e8cb3195a 0x279c52d84371235 0x4bf448dc7ab14ba 0x285c60680270c1a) (w 0x16ac7dd854d09a6 0x41344ab8d0c9303 0x283c53e8a1314ee 0x283c2a6891a9427)))) (q (q (q (w 0x277484a89ea990b 0x1eac42f84c50fde 0x2776507854d14ba 0x29727b8c54f1399) (w 0x1cd44be8ab51d06 0x1c5440f87650fde 0x321452d8f7113ba 0x2b6c31c854d0f56)) (q (w 0x16ac7dd8ec7141e 0x260456d864f0a92 0x134c50b83d5181a 0x741e580270b56) (w 0x39ac367891a903f 0x1a1c931860d0ba2 0x13547258ef90d0a 0x3034003854d103e))) (q (q (w 0x741e58a171f76 0x9c2d584d320b6 0x246e92f89e6903f 0x246a4c0c54f02d1) (w 0x246e4c088a3168e 0x26da4c0c54f142d 0x285c48d8a0900d6 0x45c1268a5b139a)) (q (w 0x4aa42b28ab118da 0xd7c100824509a2 0x3c0c33e85490f32 0x26cc64188591bee) (w 0x416c40f84910cae 0x741e583d509a6 0x762d58027181a 0x134e3e387c514c1))))))) (q (q (q (q (q (q (w 0x461a40fc35f2551 0x1c0448c912656 0x24b448dc4eb0a86 0x135477d49dd803a) (w 0x17f434344cd899a 0x4aec4964c0d8d0a 0x3216121892c98db 0x1a1c31a90f51259)) (q (w 0x9c2d58c6d190a 0x7600e89dd18db 0x27760248047077d 0x1522642c73519e5) (w 0x29946d58e83a54a 0x4a947294efb8fd2 0x3f1e3f4814f18fa 0x55c86c8abb0a91))) (q (q (w 0x3f1c006504d8fd2 0x193c56d504da09a 0x748268c6ca0db 0x1a1c26a876498db) (w 0x2d343a7855d0abe 0x16ac7e783c3053a 0x55c58187e90a86 0x4a8a26ace070f42)) (q (w 0x442c2468e4b0e56 0x2c0c26a904d890e 0x13562a185ab02ae 0x1022581c5432099) (w 0xb8c76388190d1e 0x151401382a51df2 0x2ac45818ded1f9e 0xdfc0a785ab0b76)))) (q (q (q (w 0x1fa435684d5001a 0x2ac458183c307a6 0x341bf814f0b76 0x1fa42d586ad09aa) (w 0x207c6d58e468813 0x9c1e9870f069a 0x1d9435c874e869b 0xd7c954872b0dea)) (q (w 0x9c8c18e4705be 0x40aa35cc5430b56 0x41ac4c489bb119e 0xa9477c832f0fde) (w 0x29f47e7885f04fa 0x2ac4297854d1606 0x954006837f0b76 0x135453d8a1113aa))) (q (q (w 0x1b3c38086f514e2 0xf543f485ab004e 0x1ae41e58a170f56 0x8f46b749bb869a) (w 0x158c63e84c50d0e 0x3584507800d0e2a 0x135453d854d14fa 0x285c2a185ab004e)) (q (w 0x207c13a908d1bee 0xd3435c83cb1376 0x340248fce869b 0x2bd47168c7d0f42) (w 0x207c885834d0a0a 0x10246d585ab1376 0x10260a2892c869b 0x1024006813b1259))))) (q (q (q (q (w 0x207c374874e8813 0x1c3c454819522e2 0x6562a183d306c6 0x19cc2ae8e271a29) (w 0x27341219271162e 0x15142a185ab1166 0xd7c8f882a489ab 0x170c26e83bf001a)) (q (w 0x123c0ca83d51f9a 0x102426a892d0466 0x82c00e8c6d069a 0x38dc50b401d9482) (w 0x28542268d6c832b 0xf4c594434d8796 0xbc617883868813 0xa9226ac4352166))) (q (q (w 0x34793855da0b2 0x3f6427a46b99fd6 0x15dc35c8e7d169a 0xddc3f48149078a) (w 0x9b613693068dd3 0x1ba428385970c05 0x5241e285770d72 0x16f413683770fd2)) (q (w 0x15dc6cf8bf31846 0xf2c3f481491af6 0x285c4e68a8b107a 0x279a136c01d1482) (w 0x17bc13645bd8c2e 0x15762ae800c84db 0x9b600e826d14a5 0x135c9458ebd1df1)))) (q (q (q (w 0x19bc0428c7e8d73 0x1c04184873301a6 0x9242d787670eca 0x36e468981eb203a) (w 0x112422583cb19aa 0xcbc14e843d1c96 0x7ae52e8c230662 0xf2c0f58cc114b9)) (q (w 0x1ae466041eb86ee 0x7ac52e84910872 0xf2c520801d04da 0x2c0a0f5ca1706ee) (w 0x12442d192a90dea 0x9dc39482dd04db 0x358c8f684d7037e 0x370c8f78c89069a))) (q (q (w 0x1eec50a844d1ba2 0x285c1e5837703d6 0x4a5a0dfca41003a 0x17720f5c6710b2e) (w 0xc261db8a8b1ca6 0x1d9425a8b870a65 0x840178e2f0a92 0x260c0e0830b04f2)) (q (w 0x203c16e81eb0612 0x123c419878f0f32 0x392c136848d25ae 0x442c3948837090e) (w 0xb760328a508383 0x2e7c8d785891515 0x17bc4e6430987aa 0x745298309069b)))))) (q (q (q (q (q (w 0x121c725910b04da 0x740e0878b1482 0x20dc52081bf0706 0x9220e0d10b0e52) (w 0x24c2968b37202e 0x133c2d78abf0532 0xf4c3878cbd23b2 0x442c72587290382)) (q (w 0x123c2438a41003a 0x7062468d25091a 0x271c4e982551d61 0xc261a68a5284db) (w 0x4ec26643cb803a 0x384c3008f230016 0x392c3c2878f17b6 0xf5491b84d70b9a))) (q (q (w 0x10260e084090796 0x135c1af901d1279 0x1d54361443987aa 0x6e428288372382) (w 0x1c6c0ef824902b6 0x24f41be8bdb01d2 0x135c1b3835f1c96 0x77e3f386f51306)) (q (w 0x1bd43aa8f171515 0x18140f28670887b 0x141436483b90bba 0x3c4c21e84db1516) (w 0x384c41b91c10f16 0x10e40ef87e70dea 0x136c3ad931683cb 0x1bd48f686310372)))) (q (q (q (w 0x6e639385050c02 0x1e243c580b90d91 0x1bd428281b91066 0x2e621c81df0fce) (w 0x2e40dcd35514a5 0x10e49278bdb03ca 0x7fc0aa8a508173 0x18c48d782490c02)) (q (w 0x16bc30e80c51c2a 0x20dc41987690f12 0xb9425a8729103e 0x493c05c8e4b2302) (w 0x152205cc6f50872 0x203c8f98f13103e 0x1bd43f380b90f2e 0x29040e0801d0812))) (q (q (w 0x1342d780c28173 0xce43b383c903ce 0x1d0c14f84b50f3e 0x30e37a87e71c0a) (w 0x3e8a062c5ef14a5 0x2754432826d1b82 0x77e4e889d913a6 0xd4c26b83d50795)) (q (w 0x31205cc1c10172 0x1eac0ef41e5803a 0x6e20efca0f0a9a 0x27c91b8505249e) (w 0x1bd43a1829f0186 0xf475840c386a6 0x1dec2f08a0b14be 0x295c52987ef12fe))))) (q (q (q (q (w 0xf650787ab05ba 0x219483f8d0d14d1 0x2d1c5b6897f0fde 0x3cc1c58a1311c6) (w 0xdfc006808902f2 0x20a441687a306d6 0x1a3c2a684190f56 0x5242ec84f7141e)) (q (w 0x17f429041b98fd2 0x6e40f5c1eb0786 0x5241df8ed104fa 0xf43f4934b0b22) (w 0x77c1ea85c3246e 0x3494061854d06a6 0x4d2c0a481ea807b 0x1fa41a983d50b86))) (q (q (w 0x36c414382b48373 0x42ec2a9836f0e7a 0x25fc467888d12d2 0x219412a8fa31312) (w 0x27644e389d313aa 0x77e507854d13a2 0x1c540ef81b91515 0x7406280c3007a)) (q (w 0x10640e0881b1482 0x6fc05c8d25061a 0x33dc1ea8308807b 0x26543b087910f3e) (w 0x1c043dc8721227a 0xe0c520801d007a 0xd4c22881c1037e 0x92201ec0b91a4a)))) (q (q (q (w 0x452c28f807f2292 0x1b41488b0f250a 0xf41e9870f197a 0x114c692844106a6) (w 0xf6520801d0172 0x1522036c6132169 0x29c4e640b98c3e 0x6e62f689cc8187)) (q (w 0x3a8a0e0c3b90bb1 0x413c4fc41df8efa 0x7ae4e68a5114ba 0x29020ffc8631821) (w 0x142c41d426d8f02 0x16a434342878e96 0xce62648c96853f 0xe2a1a9c42f11b5))) (q (q (w 0x3ba433f41df83be 0x3dca1e5c65902aa 0x128465d44098cb2 0x10f673d8a168873) (w 0x2392220d2930389 0x427c61b8ea30e6a 0x22347308905132e 0x3f487b8217168e)) (q (w 0x1136400842b0f62 0x2942228c6bf142d 0x3d7c2a4426d84da 0x152225accb3090f) (w 0x13360c784c9995e 0x3eec3c3878b02b6 0x242d58f4716be 0x11e443e451f800e))))))))) (q (q (q (q (q (q (q (q (w 0x27e44db86e10a43 0xc41268a551482 0x152430581b50366 0x43c433e85a709e2) (w 0x554100823b013a 0x1d047538511096a 0x1e243c586c5166e 0x28c42158f570f0e)) (q (w 0x1c3ec86ed0a3e 0x1bcc69c8a170552 0x324c1dc83d707ba 0x30c25f89b6813b) (w 0x18344138997121a 0x28c421582470d02 0x2efc23c89f88367 0x19f4342860d0402))) (q (q (w 0x2cdc75381b30b62 0x20047b281550f12 0x285c51888630856 0x6ce13686f31a72) (w 0x29544f388630899 0x3eec52880c31462 0xee404e81b30b56 0x285c64983dd07ae)) (q (w 0x27637986ed1a72 0x287a0d9c5ab2639 0x1eb452a409d813a 0x296a04ec6ed013a) (w 0x282204ec09d1316 0x324c04e81b587b6 0x474c516409d943e 0x119452e444d9eae)))) (q (q (q (w 0x2749ae44b58f12 0x1cfc3cb895e813b 0x3d1c13644f188ca 0x113437984b51eca) (w 0x28c44ef81ea889b 0x20f40a590f1096b 0xf7469c867d001a 0x15428885ab07ae)) (q (w 0x25411d84b48a3f 0x151460684f50a76 0x147c006814b0ce6 0x34e441e85110b56) (w 0x1541ed83d707ba 0x296c02a874118fe 0x1e243d98b370d8a 0x113404e87d90dda))) (q (q (w 0x324c7ab83b90de6 0x45fa04eca53143e 0x1c545d743b990c6 0x265c6888ea30c1a) (w 0x16ac5a3888d120a 0x1136431842b1002 0x10ac4c084cd03d5 0x95450444b5942e)) (q (w 0x10ac22684b5070e 0x482451885ab142e 0x296c37686f30b56 0x1e2c3c38ff1243a) (w 0x1bb452a8f470f4a 0xe3c1368ff114ba 0x1bcc5298d39013a 0xe3e64983db07ae))))) (q (q (q (q (w 0x494225ac20d24c1 0x3e5423c89032432 0x27e412a8863041a 0x10ac5048a5d14aa) (w 0x175c57c8a310c72 0x3ee47b3878b14b6 0x274376838f1eca 0x294c69c8a170fb2)) (q (w 0x324c1ed83d70de6 0x294204eca1f0186 0x287c061838f8bc6 0x2ea40e044cd813a) (w 0x70650f809d0fb2 0x30c52e884b2195 0xf2431c846710de 0x479c4fc451f8bae))) (q (q (w 0x479c4fb452d94ba 0x147c52e81b902aa 0x70436485051462 0x1f6464983dd07ae) (w 0x1e2c50f8d39142e 0x3bac39a84650f1a 0x1334379809d0f12 0x2767ab87b314b6)) (q (w 0x2bd20e0d16b13cd 0x1e247a344659b56 0x147e28b820a899b 0x170e0ba923d23ed) (w 0x4ce2300c42b1ef9 0x2014469461f88d2 0x49e429c4187830e 0x2f22337c537013e)))) (q (q (q (w 0x9f455a86c50e6a 0x200468888ef131e 0x1ff41f889cc8d73 0x11c47a546bf8df6) (w 0x45c13e8e508dd3 0x273237dcc7317d6 0x3d5a38dc6f31eaa 0xea239eca170f6e)) (q (w 0x3d5a3aac3ad1d32 0x11cc518475b8f16 0xfa23b0c09d14ba 0x119c27843e98f6e) (w 0x1c72278c71b0ec2 0x259416d833d15e6 0x15542ba88fb17a2 0x209457f88450bf2))) (q (q (w 0x37fc4cb89a51a22 0x1ab439a916485b7 0x200443182da8ec3 0x1ebc215836d0f9e) (w 0x262c52d935d05b7 0x2824356809d09e2 0x1c6c518873d0d7e 0x36f40998e7889e3)) (q (w 0x9541b688f9111a 0x1c6e0a18da48d7f 0xb6a35fc7d50d7d 0x333c68042db88e6) (w 0x1ede79d8a168f03 0x25b23ddc25524a1 0x39aa414cddd02ba 0x333c29b482da016)))))) (q (q (q (q (q (w 0x14c337484b8a12 0x8ec14f466f808e 0x22a64798bc8853f 0x3f6a469c41b2199) (w 0xe0405c48e58466 0xe061c784f08173 0x24f628288fb94a6 0x212e00384f51095)) (q (w 0x257e36482c10ff9 0xe94376884b1cce 0x259637c87d9013a 0x2bd42e9866302b1) (w 0x242a488fb1307 0x39b42be89651cca 0x57c04e83a520be 0x3d1c425878b09e2))) (q (q (w 0x15f63ec86f90dda 0x15f2425c20b1461 0x19c2266c4cd127a 0x3ccc0458ff1257a) (w 0x23ec57a85051e9e 0xe0c7d688610f16 0x15142a186ed0e7a 0xb047a7457d899a)) (q (w 0x13343c488fb1e92 0x31ca160cf470afa 0xe02266c8011152 0x294c28f83f30672) (w 0xe0c0af83a50582 0xb06278809d0e7a 0x1cd419d91711411 0x13c409384cd1cb2)))) (q (q (q (w 0x262c52d82db0856 0x2944356809d0e7a 0xce6518935d0582 0x262c52d886326b9) (w 0x3db219cc3391462 0x39947ab878912be 0x1414376909d105a 0x2741d287d90672)) (q (w 0xb0628f82c10df2 0x392219cc20b145d 0x4d721c0c4f10582 0x28248e68a3118e6) (w 0x27439e8a4100e2 0x2a5c27881650582 0x262c52d8abd11c6 0x13c404e873d06da))) (q (q (w 0x27e43ad8af882cb 0x27427881170242 0x27e496289b68afb 0x85c10182151462) (w 0x294c528857d02d2 0x2af447588a502ca 0x2741b6838114b6 0x1cf427880fd1316)) (q (w 0x31dc658854882cb 0x8f465990390f16 0x1a0210aca5313ce 0x1ae4860860d0402) (w 0x1ebc1b6842b08e6 0x175c08b8a310f9e 0x196419189f88afb 0x28c22bec57d0c72))))) (q (q (q (q (w 0x1e243c5857d10c6 0x2743ec86f31eae 0x262c52d873d09e2 0xe04529935d042a) (w 0x430204eca5102ca 0x45f4412416588e2 0x27210ac7af086a 0xb0452084f10bce)) (q (w 0x458c02b82d2813b 0x3bfc7fa8fe90a52 0x12e4126833b22e2 0x2a5c5a389030712) (w 0x8344cd847111e2 0xb062d585c106da 0x113c4c084671285 0x10ac16089f923aa))) (q (q (w 0x3a3c52d87870f4a 0x29045188f071c1e 0x1f5c5618a17013a 0xd9494842c18416) (w 0x129c06380090122 0x43c40f48159048e 0x1d1c42b80151562 0x1e1c3c58e852252)) (q (w 0x16ac781867d22b6 0x28bc32b8e8f17f2 0x82c62687d71466 0x2e547be41e987b6) (w 0x2ac44c08467022e 0x1e2c74290f110ae 0x3a3c5fc8adb0f0e 0x294452087d30cae)))) (q (q (q (w 0x296c0f4842b14ae 0x2741b682c11c1e 0x287c3eb8ac3142e 0x3e9c62689cd07b6) (w 0x3ccc8b0919683d3 0xe0632b82c18f0e 0x285a0f4c70d03d1 0x6ac1c543db87ce)) (q (w 0x1ebc1b689251a22 0x1c9c27a43e78862 0x1fc4188eb91922 0x4d6428a867b000e) (w 0x1e3c3c88d9d0b02 0x2743d98f670fe6 0x28c2278cb0b0e1a 0x20040ff457d83d6))) (q (q (w 0x105c20c857c83ff 0x296c8e4869f22ba 0x1e543c78f6509e2 0x15c3868c910fe6) (w 0x4014254807f1a8a 0x1a8a20bc20b03d2 0x181420b87690586 0x2c2c27a85490ca6)) (q (w 0x1c3f987910b56 0x105e386807f1922 0x4bc43b4832b170d 0x351420b84e90abe) (w 0x1c3404e807f1922 0x105e0f484f10b56 0x285c8e4842b03d5 0x7a42788a5b1602))))))) (q (q (q (q (q (q (w 0x194c518870d1eca 0xb2c77f855f0a92 0x105c17d8d450a62 0x2c2c2d5820b013a) (w 0x337a0f5c70d1eca 0x161c7368d450596 0xbee2d585430b02 0x7ae3868b0b03d6)) (q (w 0x44a498b8e5326b1 0x105e2d58687181a 0xcac16f87331dfd 0x16ac7368c09170e) (w 0x303c23992128953 0x29742bec80110c6 0x296c3d790050856 0x2c0450b81e909e2))) (q (q (w 0x7ac3da84170402 0x28c404e870d1616 0x1c542af8ff50cb2 0x12a45c3832b1dfe) (w 0x82c27881eb0f6a 0x16ac386809d03d2 0x4bc41658c90882f 0x472a165c5ab0ece)) (q (w 0xb2c3a7832b082e 0x27417d81eb0f6a 0x13c42d58b0b0e1a 0x18d20f5ca4103d2) (w 0x150c33e86850472 0x44a425442cb8a8e 0x3e9c5b78bf915b6 0x297217dc711013a)))) (q (q (q (w 0x5342eb441783d2 0x218c86044f18b76 0x10a45d046b988e6 0x1ae452d806524b6) (w 0x19f450f8473024e 0x3c0c2d590050402 0x319c5188b01142e 0x1bb604e8a570f96)) (q (w 0x7a437682fb14a1 0x105c6c18a4103d6 0xdb42398c0083d3 0xbee234934c83d7) (w 0xa7a20bc7db18f1 0x147474e429f8c52 0x16e433192448ddb 0x112e2258a168de7))) (q (q (w 0x1f5c04e83811d1d 0x1f6c86b87f28df3 0x1d6e0a18f208e7b 0x1c6a3dacd63142d) (w 0x1bd47d247d98a02 0x137493584d890c3 0x23ee2808fc09153 0x2a8a49ec6f524a9)) (q (w 0x26244be88f9156a 0x19f24afc7cf08e6 0x141c84b900b1fee 0x3e7442a4965a1b2) (w 0x4a3c22e49818e8e 0x38f222ec80d10aa 0x1ebc444498b8cd6 0x265672189029113))))) (q (q (q (q (w 0x4b4a4ddcc2f142d 0x285a4e3c5470cc2 0x1e1c699437b86f6 0x47b43dc924293b3) (w 0x1b7c5208a551582 0x282440d86e325fa 0x29544d38d4693bf 0x1784529925b0d7e)) (q (w 0x1afe5048a1713be 0x1afc8f783e11299 0x295436f8fa28d7f 0x26245458893134e) (w 0x1942e08a090d7e 0x294c5aa8b170faa 0xf8450b46bf8962 0x85c07e926887c3))) (q (q (w 0x70405d8c42934f 0x15e478549df93ce 0x39c0718ab08af3 0x115622a8a1681cf) (w 0x285a130c261142d 0xe7c50b439b8736 0xf1e1e38a16873f 0x285a505ca8d142d)) (q (w 0xf4450b439d873a 0x11262248a1687a3 0x285a1d0c3a1142d 0x2adc50b43998732) (w 0x284e5478a169423 0x452088c111142d 0x42450b41158706 0x41e0838a168213)))) (q (q (q (w 0x285a087c10f142d 0xe0c3df4395872a 0x1ef63de8a168f7f 0x285a1efc3df142d) (w 0x99c50b43e587ca 0xf361e68a1684cf 0x285a1e7c3cf142d 0xe0c231437786ee)) (q (w 0xde61bc8a1688c7 0x285a221c443142d 0x9a450b4445888a 0x9be1378a1684d3) (w 0xfea139c273142d 0xe0c1fb43fb8706 0xfce1c183f287ef 0x9d21fac38307e9))) (q (q (w 0xe0c13c42758706 0x9ee1c1827a84f3 0x285a22fc38308bd 0x115c50b445988b2) (w 0x28565628a1688af 0x285a519cb4f142d 0x307c50b4a8d972e 0x2a8e6168a16951f)) (q (w 0x285a55bcc25142d 0x34ec50b4abf97c6 0x2b166618a169587 0x285a579cd31142d) (w 0x30ac50b42fd85fa 0x2c065ef8a1695f3 0x285a581cd0b142d 0x327c50b4b0f99f2)))))) (q (q (q (q (q (w 0x2cde67a8a169653 0x285a5a6ccd7142d 0xe0c6934b4f99b6 0x2e5e6bb8a16972b) (w 0x285a5cfcdeb142d 0x383450b4ba19bda 0x2ebe6fd8a169753 0x285a5e8cc99142d)) (q (w 0x391450b4bdf9b6a 0x2b7e56f8a1697c7 0x285a604cc81142d 0x24a450b4c119c3a) (w 0x307e6b38a169253 0x285a611ce55142d 0x335450b44ad895a 0x2bae5758a16984b))) (q (q (w 0x285a5eecbdd142d 0x2ce450b431d863a 0x2cbe5978a169673 0x285a615cf99142d) (w 0x3fac50b4c2da06e 0x310e8108a16985f 0x285a626cfb1142d 0x365450b4c679fba)) (q (w 0x31e68488a1698db 0x422263fced5142d 0x185450b4c818706 0x324e8258a168c2b) (w 0x285a2bbc577142d 0xe0c30d473b8e76 0x325e8638a168c37 0x285a64cccfb142d)))) (q (q (q (w 0x443c50b4c9fa206 0x32ee8c48a169963 0x285a65eccff142d 0x410c50b4cc1a29e) (w 0x33568b68a169987 0x285a66bd01f142d 0xe8c50b46e58dca 0x336e6758a168747)) (q (w 0x285a675d143142d 0x44ec50b4b2d965a 0x2c365868a1699eb 0x285a67bd195142d) (w 0x32e450b4cf9a33a 0x2c9e5938a169973 0x285a34ec69d142d 0x41cc50b410d821a))) (q (q (w 0x33fe8ff8a1699f7 0x285a680c3832401 0x46c450b4d0ba3d2 0x34568a28a169a27) (w 0x285a692cd59142d 0x24bc50b4d099a12 0x349e8e88a16925f 0x285a643cc87142d)) (q (w 0x43e450b4d179a2e 0x34ce8938a169a63 0x285a69cc3831e31 0xe0c9604c5398a6) (w 0x2dfe5bf8a169a77 0x285a63acc75142d 0x3b450b4d59a3b6 0x221e4438a1681db))))) (q (q (q (q (w 0x285a208c411142d 0x2e6c50b45258a4a 0x358e7278a169737 0x285a6b3d031142d) (w 0x33b450b4d4f9a9e 0x35b68f78a1699db 0x285a6b7cf97142d 0x70450b48bd917a)) (q (w 0x32266448a168383 0x285a6bbcdcf142d 0xe4c50b48b5916a 0xfa61f48a168727) (w 0x285a1c1c38308b9 0x27452b445d93be 0x3b1250bca5913bf 0x3c2c2bc9271138e))) (q (q (w 0x726bdc6570fc2 0x35ec4e683f70be2 0xe826bdca590552 0x257446782b7049a) (w 0x56427b80e70d76 0x1e6c7c187350ba6 0x216403587870f32 0x91426589b710ae)) (q (w 0xa142f88a411e06 0x23b49978a1f1b36 0xd7c16f815f1af6 0x1f1432b87e11c3e) (w 0x39e52c8a570db2 0x28c4077886d1a59 0x43c442b84670996 0x2aec55882010f32)))) (q (q (q (w 0x195c3f08adb1e06 0x1f1439686bb8f4e 0x23b652c8a570db2 0x295456684f70ba5) (w 0x2db42a4872b0822 0x1e5c3cc88130e6a 0x3c6c42b885912fa 0x37dc1db87ef001a)) (q (w 0xfe4436814f02ae 0x23b40738a3107f6 0x195c3f082a90db2 0x29643e287a702be) (w 0x4c40b240e794ae 0x7c60f8833287f7 0x16ac58b923b0a71 0x1a3498143338486))) (q (q (w 0x11ec24088d891db 0x14440889b026a 0x11ee1278386800b 0x1c8c3b485570d49) (w 0x155e07f92328903 0x13020cdc7ab0335 0x2cb4692489b88e2 0xde422183a0965b)) (q (w 0x34963b990e08887 0x3ffa1a9c41f06a5 0x332442e4d7b8cd6 0x3c543a586fd0166) (w 0x174c3ce87990baa 0x2202664c5050fca 0x1852030d0c300c2 0x188c3414d838486)))))))) (q (q (q (q (q (q (q (w 0xa145fe46838ca2 0x36561e78a0a97fb 0x1ebc5a38a9b03bd 0x366e071815883bf) (w 0x5649528e530bb1 0x22244bf48b99172 0x3f421b8d9d8fde 0x2eb45738abc9b3f)) (q (w 0x20044874abd86da 0x21e643c8932921f 0x23fa573cf1f0fdd 0x46ec7414da59c76) (w 0x26342768021211a 0x18843138e529b6b 0x27e46758a308c43 0x3e12675c48508e6))) (q (q (w 0x36e625889e701de 0x37062d582291955 0x38ac4db8f5b14b9 0x1f2495887ef068e) (w 0x1c0452c8a571aaa 0x1964367870b0dea 0x3bc40d8a090b56 0x41e26aacdc10962)) (q (w 0x4ac45b68a590d8e 0x1cd464a83471206 0x3d6c52b8c05136e 0x1f842528def1a6e) (w 0x28244f385ab0cb2 0x35546e084b101de 0x18642fc8414894b 0x2a4452b857517fa)))) (q (q (q (w 0x240c39a8ab503f6 0x11cc4008db920ee 0x35542528a5d0f9e 0x17040e8867501de) (w 0x85c2588a090cb2 0x39c220acdc113ce 0x295c97e806b068e 0x4b6c91a89b714ba)) (q (w 0x1a1452c85490462 0x296c5b7817f16f6 0x16ac32c8217082a 0x28246e089e71f12) (w 0x45044e6417f874a 0x29620bfc65902fe 0x218c4338a5b16de 0x1cf469d8d3c882b))) (q (q (w 0x296479e870b1616 0x5fc20a8a5d25d6 0x3e3a0bfc6590962 0x411c4db44158b56) (w 0x12967668c950c1a 0x1aec4c48a5d121a 0x1e9c3e292fd0fde 0x296c52c80ef10da)) (q (w 0x326c52b8b7b2622 0x175c2828e530f16 0x1fa40aa85d51f92 0x1964504817f143e) (w 0x37044f38f890b56 0x3ad20bfc4151462 0x3b3467990c90c22 0x13a43918aee8bf3))))) (q (q (q (q (w 0x11cc2fc86d114aa 0x2ac43c2879114ba 0x296c2dd80ef0bae 0x4cfc2a58b7b001a) (w 0x16ac2e086751ca6 0x7a452c870f13ce 0x295c55d8a310a2e 0x27320f4c5d50a0a)) (q (w 0x85c19d8eaf252a 0x18347cf8ad30402 0x65c8a380b70c16 0x1e143c787910a8a) (w 0x16ec0a685d703d2 0x4cec4f380ef001a 0x29042d58f891b82 0x1b4497e86d714aa))) (q (q (w 0x12c432c81d10d9e 0x3b3205bc7a70d5a 0x7a621885f90c32 0x3b3449b88031ad1) (w 0x1e9c3f7897f1536 0xa2c8c545f990ce 0x13dc2868d0d001a 0x1aee2f889cc8a1b)) (q (w 0x29045b6850d0e36 0x279c2158b971b82 0x25d41ba841f11b2 0x14fc411871d0d16) (w 0x2a6c4c4890d1e0a 0x19342fd896712fe 0x7a42fc8353128e 0x7442e086750e72)))) (q (q (q (w 0x11cc8648cf30e6e 0x2dc3f7897d1002 0x121c3e788670f4e 0xd4c4a3864d0bee) (w 0x7a44f382290bf2 0x33cc86487370e72 0x17040e88675016e 0x2de23987cf0cb2)) (q (w 0x29521a9c2291ebd 0x2c2c76f8a41253a 0x28246168bb514a2 0x36cc52a4487a392) (w 0x2c2c57b8edf1482 0x11bc90b450d9412 0x422c272803500d2 0xa1427c89551722))) (q (q (w 0x4a0c5f5453f86da 0x447c79e89e714ba 0x2824142853f1482 0x472428683ef1462) (w 0x3da2286ca59115e 0x49ea2fbcd010dfe 0x44941834722ea 0x1b541428beb1272)) (q (w 0x37e48db45f98f62 0x17e452e8aaf0bf7 0x1dd46b287db1462 0xd5c286871514a2) (w 0x472450485f714aa 0x18e4832450d94b2 0x3d345dd89b70eee 0x243447c89a108e6)))))) (q (q (q (q (q (w 0x256c0328a5d13ce 0x1f5c0868a3112ba 0x2ed46b7848714a2 0xa142868c2d07d2) (w 0x43652c91c91412 0x2db41d5877f1b15 0x121e4c4897d11f2 0x17a44e691a50d7d)) (q (w 0x17945208a170cea 0x3212286ca1714a2 0x40343c080b30d9e 0x174c3ce85bb02b2) (w 0x1f9428285a10baa 0x295c1d288b30e5a 0x27e42428a1702be 0x43c1f283988bef))) (q (q (w 0x1c7669e93108bf3 0x22043f4811d14a1 0x58c1548de71782 0x57c08b83a7143e) (w 0x47646c846704fa 0x1f8432b92cb1e5d 0x3c3c38f857114ba 0x3a5c529853d09ce)) (q (w 0x17a452885f11c16 0x245423384f7156a 0x236c4b388d9123a 0x25fc3bd82f307fe) (w 0x243418f868b0f52 0x26244be8b6d159a 0xe9e3f586d11f46 0x27e46718f892579)))) (q (q (q (w 0x2904529857194ba 0x22cc705895f1136 0x3c6f3828d0be2 0x2354460811d074e) (w 0x233c3f584b307fe 0x2b3427b8de90086 0x2624486831f0962 0x1dec179897d16da)) (q (w 0x1ea43688fa312fe 0x7742b8411d8d16 0x14f42b78573222e 0x382c5208e9714a6) (w 0x3c2f888b30bd2 0x262445b868b0fd6 0x2db456684f7156a 0x7763688fa312fa))) (q (q (w 0x3a5c155853d24ad 0x35e42f485f102c6 0x245448e81dd1102 0x10c47c88d911b6) (w 0x2db418f8acd1bd2 0x25fc3bd82f312fa 0x474260868b0f52 0x1b447d18989121a)) (q (w 0xddc2d9908083bb 0x23f452e8a5b173e 0x10046fa841f143e 0x77420d93050806) (w 0x1a4434787a90d16 0x262447c897f0d5a 0x1b447d1897d156a 0x38fc2ee41dd823a))))) (q (q (q (q (w 0x294450f87e10242 0x296c2d985c91ab2 0x37d420f88fd14ba 0x13dc20d84030802) (w 0x38fc2ea428d822e 0x15bc2f7864c874f 0xe9c5e48849100e 0x13dc093812114a2)) (q (w 0xa3446c8927022e 0x2ad4566811d03ba 0xc7c35686910d1e 0x25f45b68989121a) (w 0x3e8c4bf877b05e6 0xe9e34587a90da2 0x294421e80e714a5 0x3f941e289f90246))) (q (q (w 0x10ac52e83770fc6 0x1a642a9871f19e6 0x287c0b182ab093a 0xa3446d8967074e) (w 0x47426081dd022e 0x1ea434587eb05e6 0x1dec35686910d1e 0x10c13e8ab512fe)) (q (w 0x243418f8acd1bd2 0x3e8c4be8b6d1312 0x141c732411d8da2 0xb640eec267001a) (w 0x24c45a83630e1e 0x1cac245428d87c2 0x477c42a85490eca 0x16343f08d890cce)))) (q (q (q (w 0x2a4c33c873514ba 0x2db455a89490d8e 0x16f47d1897d130e 0x2d544fc863910d6) (w 0x17544a28e650402 0x141c7e58acb151a 0x12c4003814700fa 0x295436887c907c2)) (q (w 0x6fc50f828d1412 0xaae9188a590a2e 0x17644be84f72669 0x313443587851f46) (w 0x4f41bd85bb16aa 0xbce52a86d118f2 0x35cc363803712e1 0x94454d8b6d084a))) (q (q (w 0x253c4c4897f12fa 0x279c08b8fa31b02 0x8dc0bc886b0b7a 0x3c30a808916aa) (w 0x1d6c4fc82f3001a 0x282414282ab185e 0x2954146868b0da2 0x287c3e483e10962)) (q (w 0x1e9c2e08517037e 0x2d201bd23114b2 0x8fc224876b0822 0x34cc0188b4f046e) (w 0x9cc30a808909da 0x8fc8fa403187c2 0x29543838036816b 0x25f44678b6d2272))))))) (q (q (q (q (w 0x4bf414287ef1312 0x21ac5438e2714ae 0x8fe3e482a90f4e 0xd5c18883fd1b61) (w 0x42c4172928311ce 0x1cd43a38d7714aa 0x1c9c6658a5713ce 0x40d49468b4b187a)) (q (w 0x9462a58a5b101a 0x1524128823f0699 0x195c330866714a6 0x29743f092df1622) (w 0x204c3308852847f 0x254494f42518fc2 0x10dc93f88e91eb2 0x296c8ef843f13ce))) (q (q (w 0x30b482a87a50ffa 0x1f6c1058f4507de 0x9ce04e8a570d16 0x295c09083e318e9) (w 0x2d54834428d813a 0x29745fb80111272 0x9cc3d2836d14b6 0x3d141f78c2d20aa)) (q (w 0x12c4142828d139a 0x295c10586d30fb6 0x414c50492c7013a 0x43542e942738b82) (w 0x10643068f9e851b 0x38c07483a10c16 0x22e42a4864f254a 0x1e5c3cf879d1346)))) (q (w 0x9a4351908d0f22 0xaae38783a50f7a 0x1c5c864890b19e5 0xaac52a86d10e32) (w 0x27e467587a70e2a 0x2ab816e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1744443222983347055652775141621764),(8,2576153253188748146221171624812585),(10,1148541614467727495),(14,1013416031312355400),(17,112163609419913),(18,544755279439118145865691381904),(19,139103321989303),(21,4949482416688578006461015777263749),(24,69218419633334002146910260),(27,564565645093398088152492335156),(28,4685909879624235917343),(29,14130782456952109105184),(30,9372085506265330950216),(32,108203214755541699262603271),(40,126457260597391),(48,551306617957315708254927436968549486313476),(50,16979599447),(54,314474553005990655443782287404),(57,76775349870719781553152165),(59,6383334645262242160775),(78,2040039),(79,1071984270166769830),(81,136354475868247),(83,16711606425),(87,71334740861516989435453573),(88,8117504253867792375965),(89,8781690632659889864870),(90,1148524018120400948),(91,4564074523098005924599050870988855),(92,74357940935334443680751763),(97,16711606296),(98,15033376793),(103,52896666541324006669254792),(111,51177630844839428400516100105909190662),(112,140204444524745),(114,8191075032088595030158),(115,5172628536712198137772878986551321),(118,127008962437172),(119,105563586273341),(125,19647295278696244109811718),(129,16624095218389588881104917),(131,84122639949876),(132,86321663205428),(134,9335065895333884911671),(135,84122639835188),(136,86321663090740),(137,824244503850426503),(138,702643465285042229),(140,1787946096174227460),(142,21270102396307794350455536245142716441),(143,1751935993403244575),(146,1787959290313760772),(151,26125390024826175387184786943403835493996145197060),(153,11437373169107428777991),(156,8191345248066774179987),(159,7416419867934277705863),(169,1040453574142976132),(174,96718788507646093580116000),(176,792320313167227029815195525141),(177,17531416839961858464342022),(178,2596457949942945162422234552459286),(191,1013428127148605599),(192,1148557009241252061),(194,5132068673491790788065318878486569),(195,562193327975765808330108961174509393772562),(196,1139541563179376841),(198,67102393593621030745907342),(199,9224385467181551575197),(202,1139548157161881652),(205,314473343821745462803484106781),(208,981889732597473426),(212,8301904129064263073949),(214,316949223900442325243769659421),(217,8560302670631664877704),(218,136901614297128),(219,2596448046424069770453781582159889),(220,10201342025),(222,549708248595942827329437540497),(223,869295341517209652),(224,81922609283100),(225,66800826099900788803485832),(227,9335065917328412975263),(236,711647910324084761),(237,122060220588179),(238,4706083593692280828364122213122100),(239,1032480683002407260324758986772),(240,864777999537676313),(241,74356280566225577106915463),(242,869295341517209625),(244,172884214037699963453313920239611280605213),(245,2596462901098639416655118619377684),(246,557121078272726585324201902213),(248,927846536733384838),(251,549710363109187388973622886534),(253,8781695141207789461705),(255,38388006945207401125904416),(260,711654512695975969),(261,16711688264),(264,38388006895667805359087654),(266,940927521867928835266619785261),(269,123709823770784),(287,64986884022187183288279081),(296,140203706245335),(302,282115671912325761071709084426867718847415039046254623),(303,14315123785353289572356),(304,95119098552372),(307,92919806599220),(308,125905424130100),(310,136903560593591),(311,125905692565556),(313,1121514517667700767),(314,774711505958502453),(316,1026913085091250229),(317,1026915284114505781),(323,140203236450511),(326,4990057139416048119476405591638153),(327,6288274921542192697173355966676998),(335,123708816728209),(336,76473634987712128990503090),(341,1379406887241536297167275051615400371092893975217988599840),(342,628950012817067022547109953668),(352,77078097902025242429808840),(356,70426718155570332015206548),(357,9298172445125523398809),(365,38388006918185803495940137),(366,16980295809),(374,2576153252886442737705284366835737),(376,11363685274753373151252),(378,9408911461860494532791),(380,12819341489),(381,1751935993403334700),(382,1139511872674177076),(388,15033630841),(393,11363649242107862130708),(395,51510039263260711473697133034555457540),(396,70622985924103765355284612605228236847),(398,869298093518225460),(399,59489443499396471053103704625692139552),(400,107603142224867123278454820),(401,316951038063939501882960240665),(404,515045321926098099812703469702),(409,68009493836259363757695112),(411,131402243891334),(412,136902620020800),(415,1783457341564592145),(416,2596462899286320620911296036208657),(418,4237544503313436323884069804129357448800772104),(420,2140043014223769698320),(421,2361444477154332344336),(422,10201538657),(424,63477898218318878034925729630801870886),(425,1013431975707664541),(427,3984960646211910934569),(428,8301904129064263000223),(430,7121289990349184565393),(443,12282388532),(444,12550823988),(445,12013690932),(448,77078097902025242631135432),(449,5172640920948773853858716319973429),(451,1387141674136010772),(455,14362091545),(456,139103590645948),(457,127008962355252),(458,103916265185332),(459,8560329705974398378119),(460,846777896022474804),(461,9002857885867223318580),(462,9002857885867223187508),(463,9002839868169239298100),(464,9002857882567748780084),(465,9334921797190924009524),(468,1396149973036613654),(472,11437512780696078565398),(473,888879335660382870523494055958),(476,7748672788608087753610719203393583),(479,855785096552431766),(483,828757449729155124),(485,609134509523296185109586370705),(486,101717107875892),(487,101717107744820),(488,136901614297140),(493,136901614182452),(495,106115288604724),(496,106115288473652),(497,31133566345106709893292054),(498,101716168220724),(499,940927521831035315783253532701),(500,136905707692084),(505,7084382990302365024309),(506,9150449853405433495605),(507,9150418326557834805301),(509,2596457949943756864198574967357471),(514,130870721258093759498174490),(516,1139534415212568733),(519,105015240130715),(521,136354475982934),(522,1013428127148810399),(523,1121520016971980998),(526,1044949476249731207),(534,96718788228411921164140573),(540,9408879910273146044591),(541,37479061866046405432672284),(542,53332085735449),(544,4482878044082744748514611005898892),(545,9002853371271070253108),(546,139100906020916),(547,139100905914525),(548,106115557072948),(549,106115556941876),(550,6267839039716088093913656095940661),(551,9408965512753745215647),(552,1121531562716225588),(554,103915459944500),(555,139100905906228),(556,139100905775156),(557,1148557005885464733),(558,4219177004745321274628355721166876),(559,1135012671898484789),(560,9408974489714014150812),(561,9298010295745312423989),(562,8523364151435908800644),(570,1567320846489067548),(573,11363464594522804396052),(574,15385156547615750807578),(576,1044961021390094500),(579,7646760605861822754118595105857574),(580,628943666141044532477641040031),(581,140200686117036),(585,314466089934835922396606816260),(587,140201625657503),(590,7261984087989334016012984156299305),(594,239472983024673822226828263678933912871919397363851293),(595,864796144030818462),(596,628949710843934104761715491017),(598,7416419867933874888756),(602,21270224085808818997920896526623907860),(607,96718788228420167501291537),(610,314474553374993096960435986461),(612,8302016732251100012701),(614,316951038064011564974690705430),(615,76775497453693314379677870),(617,126458199482487),(618,940927521831035346569444827156),(626,255046176163273525740431646761),(632,1108007568553533587),(633,136353804779545),(638,130857723101233),(646,9335065928873888497719),(653,886454532439467932373360123908),(654,12483698833),(655,16711753921),(656,21103603984443212250100241678670749713),(657,16644636824),(658,71939794170730649237241908),(662,9371657626911563587637),(663,74357535124984168784773257),(666,574473094674898860917516206212),(671,255046176679795873351960272937),(672,224306412503116),(678,139653412757623),(679,85765463941141),(680,114852675792889672658165829),(683,93091567993669817861349381),(686,532374971835372787530464280708),(694,1013430876196315289),(699,9076622339214444511284),(700,9408852905719422787737),(702,42206680655946383989874459270208520224),(703,8301967182756507279510),(708,999917328870596761),(709,71939388270291888180371598),(711,8191322730618124664967),(712,7933050317332106633369),(713,3542193746400837730332),(718,8302025743298712567953),(731,11363649242107861958661),(734,85770296369245),(735,5829873724570430832665),(737,48362825751357528080531601),(741,7646785371613968966628890531782697),(742,609136019684333936175444582568),(746,122060220711062),(749,1148536115969646727),(762,67103316016415098771914884),(763,4564091868162346552633103170854937),(764,6936736970222039244852),(765,1148557009711014109),(767,74357940935342691024519315),(768,11363757335096324431892),(769,628947897159989211547749826710),(771,515042602433362833698198765704),(772,628949711360505988119847649435),(781,864795044049289269),(782,8560329705973458854023),(783,316950433342644675346402902038),(784,9335065932723656401095),(791,138553499295951),(793,138553499295900),(795,1148557008301531296),(797,70622499146272975151635090492348579887),(799,886396201694690895436865437737),(822,8560271153131190558856),(823,70126220915305778919956615),(827,9408852905719624155286),(833,1148541614735728785),(836,107602773289986198843457572),(842,139101174472756),(846,9335174021312259760180),(850,1062977070777794724),(852,8523224525002509590663),(853,6287861431433450082987026082316294),(860,314474553264073912597447180310),(861,10201538633),(862,9408960997608574615735),(863,5131947339956534931661057996546103),(864,68009604521225754697244822),(867,13208364209366676987945),(869,14020097521897922011165),(882,1031427681043161140),(883,314474553374930043264500744252),(884,2596440602763943589762163036905494),(886,7674683292164526555269),(889,9224362949183750496415),(892,9408961001457536655560),(893,51512290927688938728386912515430735925),(899,1072164277162103378765041541161),(905,9150634525732254580777),(909,968387732626989209),(910,136903627710516),(918,13422764057),(919,9335097462319832858797),(925,1031424930250530868),(926,1121523865464004758),(938,767558489956258389309608083460),(941,7932969247588931018900),(944,40878466961410819453355845013490581548),(951,21270224098191243107321328045901930537),(952,981895232974520456),(954,139103322202327),(955,14093889002891697963059),(957,3416421),(961,89464348038143194538647559),(986,9002857885867223064628),(987,9187325323304106098740),(989,2596457944805010460585259159592992),(990,16443547700),(991,1135043461982748725),(1004,968387732828315801),(1018,140202431144086),(1021,8302025743298779676831),(1022,16712007864),(1029,75566940623003356736667826),(1039,1044947826982265005),(1044,435582699882909330112124428749157853110304),(1046,8560302679977648242821),(1050,9039760381214232797353),(1051,139104060407996),(1053,1148548761293283526),(1060,14093889002892771967038),(1061,16710697024),(1062,8301863596116719902868),(1068,140203706269886),(1069,125355601207437),(1072,1071983719337238694),(1081,139652339015799),(1082,213856219611140),(1083,21269757553241875813112242404375994400),(1084,189666963800068),(1085,218254266122244),(1086,2109551357672841624852033526038545),(1087,2596462902611457096324811636269097),(1088,222652312633348),(1089,3318039),(1090,139104127500494),(1091,609140250887782074881311670324),(1092,126035239624308496091488276),(1093,3514653),(1094,3547445),(1095,1139547610291962044),(1096,2596440602763943589762162969780246),(1097,14362935417),(1098,3481873),(1099,93696437024583479422476329),(1100,212942311368808125136680042500),(1102,139104060145843),(1103,3350807),(1106,3514649),(1107,3547417),(1108,1139516821349007520),(1110,77076142290419659933319322),(1111,16980549752),(1112,140203236565158),(1113,14362288153),(1114,64987179224159199817785396),(1115,3547423),(1116,40878324944924677743057647138216542354),(1117,89464237222577361335427080),(1118,63777921358638847949439028),(1121,13909313432329279291428),(1124,74356870835014338048475289),(1125,3481897),(1126,8264852992934283845665),(1127,3547433),(1128,216057927548972),(1129,2068966730215651793863039443591174),(1130,217707194990636),(1131,11693328931097654785886927603960318491178777640981),(1132,222105241501740),(1133,224854020571180),(1134,828750302635253896),(1135,216060075294796),(1136,702640713217089569),(1138,1013428127417245855),(1139,11437445230550093045801),(1142,9003051565391755378821),(1143,2576175539735826751410799137669158),(1145,3137847),(1148,3547447),(1149,7933032307332046069895),(1151,93695551328666361425813529),(1152,11363649248705133256724),(1158,3547457),(1159,519972726879302071166698400197137261756447),(1161,3252551),(1162,3318085),(1163,9335151506615074267336),(1165,8301998716202987495557),(1166,3318087),(1168,103916332499085),(1169,3318109),(1170,38388006751547119590703133),(1172,5152348602382944499068770406547508),(1173,89464975227449398050234376),(1174,14362542201),(1175,139102986289204),(1176,31133566376633007601950745),(1178,14093884498192089227295),(1179,314474553374993101358751350844),(1180,38387195256937462955900969),(1181,123709823656081),(1182,1148544913673625776),(1183,9408947493956987871391),(1185,287228385538451353318900047892),(1186,138003139313814),(1188,3514721),(1189,2596448046424512667958534423838752),(1190,10201538647),(1192,3481957),(1194,255046176679795866753950859272),(1196,3449191),(1197,3481959),(1200,77076400387152422738755614),(1201,314474553374993101358751350876),(1202,609135416402159879610891935879),(1204,126034354072493372836585513),(1205,129757943038001),(1206,4095636594410358423596),(1207,314473344264642967556124311583),(1209,1040455222470844551),(1211,1134992872366907445),(1212,1026930674324283433),(1213,6247269378149671555080555692457990),(1216,9408965512754483560623),(1217,334876234950961818386421260202835061129350),(1221,1148553159339507871),(1222,1031448023215964293),(1224,51180267766099007765533847600513851412),(1225,100615582834820),(1226,97021019962582740987789374),(1228,3137845),(1229,11437373174605322559519),(1233,9076811512392852299977),(1235,792374717153412948367394447385),(1236,14499433610549794291756),(1241,1148541614736023735),(1242,900803498021822473),(1245,1121500773102043188),(1251,9408947489558740263112),(1260,1130533264211607716),(1262,855785096552194183),(1263,2039910),(1285,9076653869361651695668),(1286,455608181404255965171851526174),(1287,1035953269896061033),(1288,56825417196149820548546612),(1289,6936804526965497307188),(1290,134698496884788),(1291,983142),(1292,67704494910301063121977368),(1296,136353804632183),(1305,9334881264244320534580),(1310,41873136330975803806069441372226920465),(1316,1035953272043544681),(1330,8560302678328783478967),(1337,139104663568484),(1344,1144050657679908961),(1346,96718788228420168440864797),(1347,13422764129),(1348,15033376855),(1349,15034138745),(1350,869281050014056500),(1351,9002857885867558862900),(1352,115457138711705835902058558),(1354,6383316631413488566420),(1355,3383607),(1356,14093884498192760234015),(1357,3416445),(1358,7564052382712138514580),(1359,631419546256333135841051639974),(1360,140203706269907),(1361,1121499673590530100),(1362,7748648030109607269857580032450582),(1363,1013432525530955935),(1364,123710025072799),(1365,11437512784544503603222),(1366,8486529200182671515712),(1367,1148557009912430812),(1368,1148541614467727510),(1369,1148536116573626521),(1370,3383679),(1371,103915527053364),(1372,87421443301508),(1373,1013428127551529110),(1374,38388006706510022328950809),(1375,1121496923536261172),(1376,15905816676),(1377,136902151168052),(1378,846777894210412596),(1379,139104798736604),(1380,8301863582922177691784),(1381,7932969247588931018888),(1382,108203214782563847118823494),(1383,2596462902914094442655635169148990),(1384,174245675812417329786539773494813264371753),(1385,314474553190408538990240464925),(1386,113260906021007),(1387,869283249036984350),(1388,574474001627545014367587459225),(1389,123709958095049),(1390,96718788228421267818274845),(1391,1148557007965921332),(1392,124826313813698317728014367),(1393,115457101795697489711996990),(1394,1148544913472061599),(1395,2596448046424512667979427896393764),(1396,36572293687334791633207316),(1397,9408807852679107960884),(1398,9335151505515361149124),(1400,8302034753246343700625),(1401,1148518520964980788),(1402,1040449725517078678),(1403,139104933036216),(1404,9002839868169843277876),(1405,1148557009576886460),(1406,999917328266420359),(1407,14093884498192558989367),(1408,139100905914420),(1409,9408668240540165390388),(1410,3137857),(1411,869283249036443676),(1412,2629943),(1413,16711753912),(1414,1112492474402766900),(1415,9076626847213594787892),(1417,421969742839342269307199717212789095317508),(1418,869298094524981415),(1419,123709823721632),(1420,68009641365164960433545370),(1421,11363739315200122454036),(1422,139102986403940),(1423,16980549684),(1424,3320765255823988736044),(1425,136905573982392),(1426,136905573720217),(1427,9002857885865813893172),(1428,73751264200040209642987572),(1429,968384434159108228),(1430,77077544220446314779017268),(1431,1139548159443738676),(1432,9335115471769801638038),(1433,3088693),(1434,9408695262688423854230),(1435,8449437545956878884916),(1436,1139548159778988084),(1437,487325227694881569500936433706974923522151),(1438,11806776465076047446048),(1439,86321931657268),(1440,84122639171612),(1441,1044947826982305928),(1442,105015844151461),(1443,3416373),(1444,139102986543292),(1445,139101979771037),(1446,1022420481855488052),(1447,1022418281489924148),(1448,7010591510958125162646),(1449,140200551833772),(1450,88520954478656),(1451,8560158546095726952584),(1452,59487313999912299240833095701996822626),(1453,725165861937872960),(1454,725163659088871452),(1455,127007486189734),(1456,3449209),(1457,2596448045819606860647566506450961),(1458,2596448045819606860650316225044509),(1459,107603142445550652047007842),(1460,8449622213886123122823),(1461,1013428126947205273),(1462,3383655),(1463,139104932782281),(1464,115457138711701986202050622),(1465,1139541563179573456),(1466,8191322743814277611670),(1467,1108010317802823878),(1468,57429880105953286979477646),(1469,1139534415682732237),(1470,139103322226893),(1471,9408663729242681434164),(1472,140204444647608),(1473,1148541613997547673),(1474,38690090808141321588875284),(1475,1144045712428294318),(1476,1071984268623323333),(1477,1013424278723928224),(1478,828754151395762311),(1479,1148557009174118615),(1481,96720596288596104649867319),(1482,1135011021691519029),(1483,968361341596360756),(1484,84122774044702),(1485,7932928714642998607924),(1486,7416460413525734768776),(1487,16442687540),(1488,7932969250889076490292),(1489,2596457951153752716569418014277668),(1490,2596457951153752716569418014162964),(1491,16643792983),(1492,1148557008100057140),(1493,7416311777694326096017),(1494,11437553313092724842521),(1495,140204712501300),(1496,7416460413524660895889),(1497,7674624745370176069774),(1498,136901614051380),(1499,136901613223960),(1500,136901613240344),(1501,11437553318590417354790),(1502,316951035850177090650282180640),(1503,314474553190408538990710325280),(1505,1337602078234935316),(1506,828746453202690069),(1507,6789122481387425824901),(1508,115457138711704186097508407),(1509,1044947826982289544),(1510,711652310518341665),(1511,609136020496080757307890385030),(1512,1148557007630098484),(1513,49186385326458575875424773454640259110),(1514,96718788507646093647142937),(1515,1148557009711120606),(1516,316951037953259041289128001574),(1517,9224241334949502181530),(1518,8449437548707335872564),(1519,9002880406064718839860),(1520,11363716799950899028004),(1521,139101979516980),(1522,1139531116677685405),(1523,9335097462319832735945),(1524,11437512784544503603238),(1525,11437553318590417379366),(1526,765085332285368784425711026229),(1527,7282011520937694285564746496647209),(1528,89464348029142593159110694),(1529,74356059178275094559817878),(1530,933445177628180501811991920693),(1531,38388006895662307465281567),(1532,16711983319),(1533,869299193499615293),(1535,2596435651003860257737006890909728),(1536,2596435651003860257737006890876948),(1537,8781695134059420057773),(1538,130857454665901),(1539,8302025743298712887456),(1540,77076142303933756410593332),(1541,7932969247039242313876),(1542,123709756670112),(1543,2596457951153752788629761435336736),(1544,9408979023550479794228),(1545,9298230997419579277484),(1546,67102135271649454511538321),(1547,74357940935341591244529842),(1548,138001394286764),(1549,74355948497810652302508182),(1550,38388007003766291043885087),(1551,4624934140076169104380334099824692),(1552,7261870196599025378302320429162534),(1553,40546078726348824873525280700976234548),(1554,1148524020200898612),(1555,1139538264443338916),(1556,1071984270032773325),(1557,968358592548855860),(1558,136903627317300),(1559,84122639843380),(1560,1139536614907035805),(1561,7932928714642595979400),(1562,16712015944),(1563,96718751605150746973282329),(1564,96718788507646094452588591),(1565,11437373174605322436639),(1566,1148557009711120574),(1567,11474370266437979136041),(1568,2596440602764017399259206200377376),(1569,70124486700667223738982452),(1570,1032480683002375749970774368297),(1571,63475357754257671850197139),(1572,96718788372538105631416337),(1573,7416419867934143488133),(1575,93696104744499372399837215),(1576,7084252354570109820981),(1577,1121523864993734708),(1578,140202833862860),(1579,139103724937380),(1580,316932297389270077608584019990),(1581,11437553330685045284895),(1582,130857454641328),(1583,113260906135695),(1584,89464347903039054343880729),(1585,1121531563521679544),(1586,702645114888167556),(1587,8449437548706731819060),(1588,860288146155643045),(1589,23576857594774246954082331),(1590,1139536614906896436),(1591,2596462902913688551228471345864751),(1592,1144019871287582878),(1593,11437553318590417379350),(1594,136903627644980),(1595,1040455223410835663),(1596,7932928701997742448692),(1597,1108003719121903763),(1598,118210789040275),(1599,6789122479187865673780),(1600,85771907293237),(1601,9408965501208202059959),(1603,8301904129063189209140),(1604,1139516820946296884),(1605,707149264137011332),(1606,9076694401758298259591),(1607,38387490413869084560539692),(1608,1044958822098567304),(1609,1112492474402897972),(1610,96718788498638893922623505),(1611,9076653868810956357684),(1612,76473819184913245789143092),(1614,314473344264642967556124303385),(1615,1139511321576022068),(1616,9408668240540568223894),(1617,9335115471768325136545),(1618,1139534414541824160),(1619,869298094524858527),(1620,140202833731744),(1621,1013428127618302111),(1622,123709488226464),(1623,1013424279126270109),(1624,9408663727593414115380),(1625,1013430327111319709),(1626,828750302635278469),(1627,1121531562514907305),(1628,9334881253798960111668),(1629,628947897897719350260078379060),(1630,8523251547150365147188),(1631,9113547359708362563741),(1632,77078356052838589326934068),(1633,8449514115398290702388),(1634,1035937873579024425),(1635,16912425077),(1636,9408879931166014693577),(1638,138547123183737),(1639,9076843046387410083975),(1640,15033098265),(1641,9408911461310067622054),(1642,5608481308422950846488),(1643,56826302639865358808408116),(1644,140204511650014),(1645,106115154313268),(1646,1139534414541717664),(1647,1071982620496699568),(1648,8707800057628622971040),(1649,1148541614467629206),(1650,1040457422433992870),(1651,74355727132375417770549383),(1652,1013428127551463569),(1654,74356280539203977664962612),(1655,115457138711704184554004511),(1656,77078097870501145153880262),(1657,4686036011203483729982),(1658,47153752236140336288874524),(1659,6789185535630768283700),(1660,74659729681887830950051892),(1661,136904768167988),(1662,108203214782563847118823462),(1663,9335079424828760195124),(1665,4259616578595242576905648298177808751911223340),(1666,9076626847213796245567),(1667,67102172214685994126139542),(1668,139102986395700),(1669,8560320698774203703348),(1670,13208413748962578186278),(1671,13208332683068834390054),(1672,114852638899398225093468220),(1673,9335165016312028405812),(1674,1148557008569966644),(1675,16711606324),(1676,1040455222471213192),(1677,6494006103054195196039),(1678,1117002666804437017),(1679,8301904129064263057567),(1680,85772108734599),(1681,123709822853153),(1682,13208422760010325221414),(1683,604170356326697856800236478516),(1684,1108012517295775942),(1685,115457138711705835902189630),(1686,2596448046424512667958534558154784),(1687,1148553159809417388),(1688,8523251546598998745140),(1689,7121289979352054923316),(1690,1013429777355866272),(1692,5030535291636561665014521515900981),(1694,16712114228),(1695,2596448046424069770453782051946525),(1696,21270224098195474827458447551657934879),(1697,314473344264642967556929617951),(1698,1013420430365892744),(1699,13422764119),(1700,15301812341),(1701,631425893670432554441829171358),(1702,1144014365272825887),(1703,9002835359620735737908),(1704,8412616117600708796470),(1705,125357748330601),(1707,123709958095055),(1709,1033125767164584837124),(1710,287228385649131817761157406740),(1711,1148544913740587177),(1712,76775497453693314849685697),(1713,1130504672546816052),(1714,1139534415212847257),(1715,950360687451996212),(1716,4021822604766240948252),(1717,1148557009710866622),(1718,1139516820946157620),(1720,6715326495144419672197),(1722,7748648030109607269857580032450585),(1724,11437512784544503373843),(1725,1148536115768320153),(1726,2596448046424512667949187299835912),(1727,1148557008100319422),(1728,314474553374930017424165298198),(1729,8301940162807540523060),(1730,1148557007630377119),(1731,1026918033095172228),(1732,1148538315932745878),(1733,108202698242201285109932073),(1734,886400735277397602011667947561),(1735,115457138711697588155244575),(1736,1148536116574019785),(1737,968386083359547524),(1738,9076653868809882615860),(1739,115463853331053361089617967),(1740,762607636235218156049880293382),(1741,6715326495144419696774),(1742,21270183533376267524117614500562509844),(1743,21270183533376267524117614500092551193),(1744,115457138711701986000461855),(1745,93696104730988573316341785),(1746,108504892618945568815964185),(1747,9408965508355497582782),(1748,89464347821974261453889544),(1749,118209782145156),(1750,115457138711704186634248239),(1751,1040453574143393993),(1752,4575283464424686755886),(1754,574473397533592605425816223877),(1755,1148557008301383839),(1756,96719821529850807499341849),(1757,933445176853336168330711982121),(1758,1072091741169988442425332670500),(1759,96718751587136349269319728),(1760,1013428127148531869),(1762,113945981437170503245029414),(1763,11437841578103627202598),(1764,1148545463832150192),(1765,107598678076773038438522948),(1766,13422567511),(1769,4021840609816753848364),(1770,140203236507838),(1771,1071983720276877513),(1772,1148544913740849353),(1773,1002839635146589524105638330372),(1774,11806488233050628382752),(1775,108312969494662),(1776,96718788498638895130607647),(1777,10920940888539839766533),(1778,1148555359436914878),(1783,9408879931166014644392),(1784,7932955736241568268447),(1785,118203875909655),(1786,115457138711701987074228283),(1787,1148541614467506348),(1788,1148557009711014095),(1790,7637744768021773295756),(1791,71947061712476749553207377256276992041),(1792,8301863596116719902856),(1793,1819489987478298665),(1795,968389382095954055),(1796,1143985230362370113),(1797,16643792921),(1799,140204713124072),(1800,9371954918371362455710),(1803,139103053660317),(1804,76473561164703735578198173),(1805,2576165629565424313787410708422678),(1808,31133566412661804285370376),(1809,97021019962581091720347710),(1810,89464311009554755215458329),(1811,1148544912331448513),(1812,8560329699926614810760),(1813,7647018130938571280943393435738153),(1815,14631444681),(1816,139103590383803),(1817,8560316181430479790216),(1818,8302016736098920956063),(1820,127557308375089),(1821,2941239),(1823,122609975935006),(1824,7748454942595938259461342417895486),(1827,623986766683907920267480105110),(1828,13422567449),(1829,12953534641),(1830,1035953266741813289),(1833,981902929958609095),(1835,8301823051074750234764),(1837,59488125434957518210115935308151054406),(1838,8560226111637156855941),(1839,1044947826981871749),(1840,316950433490380760820528521248),(1841,1040453574143320214),(1842,8560316181430479683716),(1843,609136625549358428175966994566),(1844,1044945627757289607),(1846,8560316185279173566662),(1847,2596403464562838815329111993745430),(1849,89770933429067899971493926),(1850,93699942342885263777652774),(1851,923348437818286213),(1854,999917328266616967),(1855,1040453574142902404),(1856,129665005469205874506170400),(1857,9076811512392583839894),(1859,66498484090639526938181777),(1860,1148555360443285679),(1861,7674633752569565028492),(1862,1148555360443162783),(1863,140204444647656),(1864,61964864567030738534408327),(1865,107599010100150317097787465),(1866,93696104744499372198453273),(1867,59489565169092874325779411905010057288),(1869,51509674068472335329081600336944316420),(1870,7674638256168252850309),(1871,140202431144134),(1872,11437274089914821238809),(1873,114852675792889672121196597),(1874,1076486768202145926),(1876,981886983952621719),(1877,1013423729102028959),(1878,136902151053465),(1879,68010157747890537482051728),(1880,107598678076772488547999780),(1881,945862058041986909469965557822),(1883,140204712960220),(1884,139105000005852),(1885,70126220901798828529885329),(1886,140203236270257),(1887,631424986976117399559463297158),(1888,1459208065542299657),(1889,609136020865038153478327918729),(1890,123709689569486),(1891,125907840344240),(1892,8302034745000006516893),(1893,569519521387309359252769267859),(1894,38388007003775639375847484),(1895,31131795439656287464644612),(1897,139102986404013),(1899,6789122481387425898629),(1900,7932991765588678590617),(1901,110511187443849),(1902,828749752879423623),(1903,16711983288),(1904,139104932782264),(1905,1148545462221480112),(1906,828750302635262087),(1907,4503205020737253030085446568378502),(1910,1099008066954502308),(1911,136905708314808),(1912,1139547609352380569),(1913,1035942826683719814),(1914,8523364151435908800665),(1915,869299194305118383),(1917,70125999540867744992256132),(1918,9187527981989809660036),(1919,1062977070509400240),(1920,1013430876867518665),(1921,123709957939360),(1922,7708107969703015867665382482886701),(1923,136905708314825),(1924,1013431976714576025),(1925,9408852905719489896601),(1926,140202632265903),(1927,38690090871218107872747588),(1928,1031448023216103557),(1929,1108012517094449353),(1930,9408884439714182586569),(1933,140202833731774),(1934,1013428127551529120),(1938,1139540462862344349),(1940,8560329705424642711685),(1941,1148548761964232863),(1942,9335097460119131701424),(1943,1148541614467727558),(1944,66497856775238581711192197),(1945,134705074331846),(1946,1607818055877165076),(1947,1108003719927685270),(1948,7416307274094698725521),(1950,140204444647625),(1951,2474746160557239841457292339200020),(1952,123709823385745),(1953,1071986469257158801),(1954,1121530462063829145),(1957,2596440602764017399259205999001622),(1958,96718788228421267012952081),(1960,2596457949942945162422234955120671),(1961,140204712927451),(1962,136904768495769),(1964,93393320049403090404974596),(1966,1108007568553951367),(1967,1013431975707672733),(1968,999917328669024391),(1969,96718788372538105295929375),(1970,136905574121687),(1971,139104932921559),(1972,139104933036264),(1973,2393557084698662332589892580884502),(1975,1108003719927357575),(1976,85772107948053),(1978,2576121065840441939717401652568095),(1979,2596462903820825655790716823265305),(1980,123709823778911),(1981,13245334237813953413158),(1983,93091568047714663261249556),(1984,8560257636834548449415),(1985,138003609215111),(1987,21270041417842830534731417193088802841),(1989,11363739317949035880468),(1990,477893217953014655491589079172),(1991,1013428127618572447),(1992,8302025738900263403679),(1993,1148541614467653792),(1994,96718788507646094452449305),(1997,1148541614803312848),(1999,314474553190408538990576066592),(2000,1013428127551135879),(2001,13872528070710259417189),(2004,1819489987813892140),(2005,1108007568822427783),(2007,1040449724912681107),(2009,140204712960188),(2010,77078245480477031203790999),(2011,1459226207484157956),(2012,9408961001457536655543),(2013,1040449725382860933),(2014,1139548709803647145),(2015,96718788372538105765789725),(2017,1148545462288638128),(2018,1148555359033942175),(2019,8302003219252859297939),(2020,1108007568822427798),(2021,7933005276386017091719),(2023,7932955736241568268438),(2024,74357129229048456391614623),(2025,7932955736791659626649),(2026,887310291930628229),(2027,7932928714642126086279),(2028,1144037465621373086),(2031,1139534415212953804),(2032,8080498149338322731155),(2033,9003056068993060544676),(2035,96718788498638895332106272),(2036,8744801651410163278022),(2038,86321931657350),(2039,8301958157414907936913),(2041,1148536116506861766),(2042,72241878047169870420320452),(2044,9408884439714182652111),(2045,4237560836867048528923968226394406130500648966),(2046,1148544911861424294),(2048,62871669796875180555960452),(2049,59488916131983744046680402108340305926),(2051,711647912471830561),(2052,1396180210076278806),(2054,122060220457095),(2055,9408979023553902657756),(2056,62266801009150399167463567),(2057,4503234731599910820776388678795406),(2058,999917328065290393),(2060,21270183533376267524117599657289572381),(2061,9408852905718818726041),(2065,13872528070710259417141),(2066,1040457422434017446),(2067,8301827550826086908040),(2068,1148544913942175945),(2070,7932969247039242313863),(2071,1148557009576632508),(2073,8301967182756440096913),(2074,140204712976574),(2077,93998705413544518783713342),(2078,73753035317191153793925269),(2079,9261373532570748764310),(2080,8301904132363334844569),(2082,77078097640791172657283238),(2084,9335178538108174434461),(2087,38388006850631809420746777),(2088,67103315912816914783772817),(2091,7121204408760111628421),(2092,1040449724912705683),(2093,9298172441277165543580),(2094,123709487833233),(2096,112163609419941),(2097,1139538264174731440),(2098,123709957546129),(2099,139101979811997),(2102,1013430877136019657),(2103,15101280465),(2104,13134545706772720951337),(2106,136905573720233),(2110,136354877857879),(2114,1148541614467260561),(2115,118207768879236),(2117,255046176679795867854066466838),(2118,125907840344228),(2121,139650191532151),(2123,122060220211335),(2124,314474553374930038865783070751),(2125,1040455223410417811),(2126,1040455223679312073),(2128,314465485176778209904411656236),(2129,123709689569425),(2130,8265145769249180598430),(2131,9187491976835109413023),(2132,2596462902611752244225042985443366),(2133,4523294292652238978202860016558118),(2134,1035941177416278183),(2135,30829305680793252013326340),(2137,14020097521899533074492),(2139,8523409190179820527769),(2140,1139516821416157343),(2141,11363649245956354228265),(2142,11363757363134139375652),(2143,89464348029149190027550728),(2144,2596457949942945193948532864974870),(2145,17531453724441157293981700),(2146,9335178530961617551548),(2148,4686036011203080994878),(2149,96718677692073663508422681),(2151,1819524072808636460),(2152,96718788228421268288118801),(2153,1139540463197888669),(2156,1108009218089869447),(2157,702645111263600673),(2158,1071986468787331217),(2159,21270102396305979559557378721255235601),(2161,136902150922312),(2162,13872528070709319868471),(2163,96718788372538105765634065),(2164,1148544913673478303),(2165,940873120095352198417305051181),(2166,14093884498194371297374),(2167,1013431426824650909),(2168,123709890871453),(2169,140203236565127),(2171,93091014645392451370721300),(2173,7010591510957722427527),(2174,1040455223410761924),(2175,1032478867289171909012273487901),(2176,1139536614907257008),(2178,76473782561670215486791873),(2179,9408708772937214402710),(2180,1108003719121936531),(2181,106115691372716),(2182,574474002033413920233933308063),(2184,1148544912062988454),(2185,1013398437112299536),(2186,11363487112520941248532),(2188,139103590645821),(2189,89464347848994209547993124),(2190,140203236565190),(2191,1139534414273028249),(2192,9408695262138332397718),(2193,7121267459154894831764),(2194,9408663734191759081622),(2197,1148557008100139191),(2198,6247269378149671555078905619709958),(2199,140204511649982),(2200,1148555358832697527),(2201,108202919607636518030991401),(2202,824242854582960260),(2203,1099008066954502340),(2204,89468960183616749412098086),(2207,68009493773190275196436625),(2208,1013431975439229081),(2214,1062977069368598703),(2216,126035239624308496091488292),(2217,1819489987679658030),(2218,107598678058758090038738980),(2219,140202632265839),(2220,5608458752490387791896),(2223,105015642783903),(2225,77078245480481431196590214),(2227,77077101530108245583274134),(2228,21270224085808818997929907575645798420),(2231,11806776492018310324256),(2233,11363649248705133297709),(2235,62870599701049876713406600),(2236,100615985488004),(2237,6789226074075533926550),(2240,869299194305134752),(2241,1013416031379972253),(2242,5172482445883365844188034225176712),(2246,11363757328498919055401),(2247,9076843046387410395302),(2248,1062963875161702575),(2249,127557309030589),(2252,13208945173718607781929),(2253,8523422693281114529927),(2255,115457138711701987074228275),(2256,136352864600089),(2257,124825944802264998271033414),(2258,1013420430030348441),(2259,64684800195310100008870021),(2260,122060220711091),(2261,8302034753246343667857),(2262,97021019935549594593058838),(2263,1008928926910218396),(2266,140204444549349),(2267,139103322218702),(2268,716158662817661060),(2270,74356280539203979342659716),(2271,1035927981732978822),(2273,8523220018653901873302),(2274,1062977069167222960),(2275,139103322202271),(2276,16711491737),(2279,126456051982423),(2282,1148541613527785629),(2283,37479061866046405432614940),(2286,139103590703292),(2287,1148553160547639473),(2288,7121289991448763343008),(2289,4685909879623765975069),(2291,4686035998006323879967),(2293,8560329707622524969126),(2294,1139536613296578748),(2298,1148524018590228532),(2300,1139538262832521392),(2301,9039904516195933970589),(2302,129757942767783),(2305,8264843959344669401113),(2306,9335151509363181977757),(2307,63473233261632646361408555423021670444),(2309,8560302670629382979717),(2310,67102135271650004401569934),(2311,7416415363784491827345),(2312,19647295310230786880356356),(2314,1013430876397346969),(2317,1004404982089474194),(2319,84122438606985),(2320,123708548317279),(2321,1013423729102020761),(2322,1139544860908699805),(2323,71335183677949800816607364),(2324,3969848465594599379602773812884663590067707940),(2325,8486529181490973843486),(2326,96718788228420167501340689),(2327,127008962699471),(2328,136902688120985),(2332,1144024264971313177),(2335,1144041864137384101),(2336,15975452360722967076886),(2339,8486529178192438960152),(2340,93696104915636158239940630),(2341,307042075775556673538286297134),(2342,1108005919286091926),(2344,316950431387276289435437924384),(2345,9298194966416557285481),(2348,631417430045889027577119703174),(2349,139103322218524),(2350,6936696433976968110220),(2351,11363757328497979400217),(2354,11363716799951167463444),(2355,8560302670631463428232),(2358,13422485529),(2359,15033098313),(2360,1013431975439507609),(2361,16643711001),(2362,1148557006959206557),(2363,62870046294216368882516103),(2366,123705863905308),(2367,11363649245956488470569),(2368,11363649242107862032389),(2369,93997782959210404992327709),(2371,869299194304995481),(2372,1099005318041018569),(2374,1148557009710751933),(2375,1139541561568633005),(2377,995397782834733202),(2380,93091900341310668878880788),(2381,140203236532443),(2382,108202661339699891323461673),(2383,107598678045244540498288645),(2384,68010268698597895616839708),(2386,1108009218089869462),(2387,96718788228421267012968465),(2389,16644751560),(2390,16644636759),(2391,10201260105),(2393,7416311779893550694533),(2394,314474553190408538990575878175),(2395,9371806280889344049310),(2396,123709823328401),(2397,1013430326172065945),(2399,2596462902913688551228468728619046),(2401,17114800357),(2404,16711614536),(2406,314473344264642967556124303377),(2407,7748474768760792842387),(2408,67103537435885281555505302),(2410,8191322758108935544991),(2412,574474001627504458328219648134),(2413,140204712845519),(2414,140204712927447),(2415,1148539965200146604),(2416,968375087236694163),(2417,38388007003775639509983263),(2418,123710025162956),(2419,792320315454780923692930375697),(2420,4219246330294658315468693994274948),(2421,8658034753),(2422,13423386765),(2423,140202632208556),(2424,9298230997419579539653),(2425,1148544913673625793),(2426,77078282337941882249027756),(2427,8781663611061588770958),(2428,123158725075016),(2429,1040457423105220809),(2430,126455112474729),(2431,1139534415212552337),(2432,123709689569484),(2434,11437512783995016241174),(2436,123709823361169),(2437,1013430877068861600),(2438,123709823836367),(2439,1013430877068910796),(2440,136905573982409),(2441,123709957972128),(2442,2596435651003860257738106603831316),(2443,8560316192426267582662),(2447,557140121105158536195325821085),(2450,1148553159608090783),(2451,8707800064226497757277),(2452,3833692364314582764895068400107552),(2454,3265784895412335993024545364082736),(2455,106115557081140),(2456,1148541614467260563),(2457,1148541613527785625),(2459,3874257183521886105742962902663200),(2464,136904567349449),(2465,792320315454780923693266034717),(2466,8302003220901925413017),(2467,8523409190181364228249),(2468,9335178530961013309619),(2472,1035927981531652233),(2473,886400735498763035597200941135),(2476,574473699765083542278175776928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733371 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4744b7873904b9 0x1e9c3e486d11f46 0x22e208ec20d10be 0x9763ca87a106f6) (w 0x704283807f1a89 0x9a4846825d0742 0x10c408e8a550f7a 0x27e4106857d0832)) (q (w 0x17c45298a41016e 0x57c15487eb1c16 0x22cc3d3883d074a 0x22cc0af82ab08e6) (w 0x8343e481210c3e 0x47642f85ef14a6 0x14148cd8c7b0019 0x295c7dd87e525f6))) (q (q (w 0x294c2d588b3023a 0x3a454e42ab8bde 0x386c57a841901de 0x17dc00686390b76) (w 0x38a487e8e6d00fe 0x295c7dd92fb0a0a 0x22cc387811d0556 0x16ac090820d0962)) (q (w 0x4764fc85ef14a6 0x46b432582851051 0x39848648cf31b02 0x11cc400885f0dbe) (w 0x4bf41428d808557 0xaac52a92fb14ae 0x17bc529811d1412 0x22cc4fc820d0242)))) (q (q (q (w 0x2de05b8308823b 0x1d82155c8b302be 0x1b9c2ba842f083e 0x1522179d0c919e6) (w 0x29042829289221a 0x48bc3de82f30dc6 0x1f9450486eb0d1a 0x365c6d442f394ae)) (q (w 0x233c55a896d00e2 0x10bc20f8a4111f2 0x5fc4c4897d0aea 0x1fbc8648cf30dce) (w 0x295421e86df14a6 0x282415582db05e6 0x217c3d387c9074a 0x5fe23988b30b82))) (q (q (w 0x22cc5298dc10e59 0x1fbc4c4890d1b72 0x11cc2f7885f0f4e 0x5347d742ab8f92) (w 0x1b3c732807f001a 0x295c45985050556 0xaac97d83088557 0x1cb44598a5702be)) (q (w 0x38bc2dc89828557 0x24003808b0a72 0xe940af82ab0dfa 0x22cc39685050fca) (w 0x4720bfc17f14ae 0x27e4106812102ca 0x1cb442f87c902fe 0x17c408e8a4082ff))))) (q (q (q (q (w 0x27e4106812102ca 0x5fc05b885f0f92 0x28c205bc8b302be 0x296c5298a1f004e) (w 0x28da08ec4770906 0x52445e4165a5f6 0x1acc73a417f8b12 0x90463f42ab89ee)) (q (w 0x1e143ca839e85e7 0xc4627087708613 0xe9e14287d3090d 0x2db423391572265) (w 0x73a1ffc97d074e 0x4b41d744018882 0x18d410d412d8506 0x3c2210dc5430a8e))) (q (q (w 0xa0e32b8f0b0ab2 0x100e65691b70d0d 0x13a439187010d41 0x1f40a381748823) (w 0x10fe325896c884b 0x11061b684291e95 0x329a241c2850421 0xfa2243c8a92172)) (q (w 0x3492259cbb50612 0x11cc95f877d1ef6 0x2a145848c4e8a7b 0x97e17d825e8aa7) (w 0x282a17dc42b1881 0x6428d457188ce 0x146e1b6831320e2 0xe722b9c7d707d1)))) (q (q (q (w 0xe722bec459167e 0x2cfc0be45b386f6 0x17764b98a8a8b93 0x17361ea92870b99) (w 0x20922fbc233190d 0x1540f1460b8efa 0x18565a9885483c7 0x2cd234cd14d1601)) (q (w 0x19046d046b386d6 0x1dae3d58f7e8ec3 0x1e0623881310881 0xee49a84790075) (w 0x11423cfc7d7201d 0x10c0b144518fba 0x58e20d92648087 0x200e0528111039d))) (q (q (w 0x1492411c2e917c1 0x4364289482981da 0x2cea20bc7db082e 0x192c2a0489b8fd2) (w 0x246474b45418c8a 0x37d442288d10ef2 0xc3c69248a98f96 0x394a45cc7cb1b5a)) (q (w 0x105a295c52b0ad2 0x2aaa20bc09d0a8e 0x2b62460cbe9007e 0x1e7447ec5490b46) (w 0x3a7c8888dd90cce 0x242e37a85051bde 0x1c9c5a58981088d 0x1d1441d49198b46)))))) (q (q (q (q (q (w 0x116441b483b9ca6 0x251e3138b48924f 0x195c96d8b7b0a91 0x253e3ba85ab14ba) (w 0x253c459851f14b1 0x273412186368a3f 0x43228fc51f14ba 0x143433a91a50d7e)) (q (w 0x174a31bc9cd14a2 0x20dc3c787990cf6 0x35944e6467b9066 0x1c3c04a46378c6e) (w 0xab427a800b0a66 0x16542808fe919d2 0x246b846bf9fbe 0x2a5c5d689f8929f))) (q (q (w 0x1640b488a112bf 0x344c384854f0a72 0x14cc34d85389143 0x16ec4d188a1012a) (w 0x253c15686bf0016 0x3e3c08b8201047a 0x165455d8f1d19d2 0xe943938fdf0a02)) (q (w 0x18dc0af851f107a 0x19ec4159104812b 0x195478e8f011e66 0xab604a85010b2a) (w 0x29647c5895f11c5 0x1a542688af70a9e 0x329441b8ac70832 0xab47ef88e50c4e)))) (q (q (q (w 0x18dc28f809521a6 0x2544598636812b 0x2541058a58812b 0xfac50440958a2e) (w 0x13466b28892855b 0x143228fc095139a 0x147c4e68d65021a 0x147e2f38a508a1b)) (q (w 0x143404a86379482 0x1c847de91048cf7 0xe945fc83f70b36 0x46821fbc50d02be) (w 0x25433d83f71dc2 0xfde52a8a730a1a 0x1a6e28680952341 0x28241f68ee10a3d))) (q (q (w 0x1a6c1fb8a1707c6 0x15fa28fc50d0242 0xf8c498811708ce 0xfb40e3457f9412) (w 0x285c4fc82330afe 0xfdc34d8a410a3e 0x14320e3c50d012a 0x25452081c70be2)) (q (w 0x285c08692ae838f 0x2541fbca511482 0x147e0e385488a1b 0x189c3938ca30d0d) (w 0x3b843ba8ec50a3e 0x71e0e3850d0d36 0x254286c6bb1481 0x71c04a84d1038e))))) (q (q (q (q (w 0x359434e92aa838f 0x148c268c1c7012a 0x2540e3867b18ea 0x18603088d8812b) (w 0x2aac45f846f1351 0xdb400180dd051e 0x145c1fb40038f92 0x37428b889281bb)) (q (w 0x1f54103878081bb 0x2c9c3da800c838f 0x325c8bd8785156e 0xa3e1e690fb06ee) (w 0x284c6a78835156d 0xf3414791790222 0xa7424f8fce851f 0x1bd40fd43f782ae))) (q (q (w 0x274c36e89ca83f7 0x147e3728a0888df 0x148e43687a72031 0x1daa2bfc47317e9) (w 0x2d5a313c36d01fa 0x16f452d43eb87d6 0x1a6e2828f2e8cf7 0x209a34ec24320ad)) (q (w 0x1b9630686bf886e 0x18c23c0c8692685 0x82a2a3c5430a8e 0x1cd456745ed8bda) (w 0x18c63b487650d9e 0x2822415c241162d 0x302442b42d985b2 0xd143aa48358cae)))) (q (q (q (w 0x25fc47c88cf1536 0x1b8c3d387ef1312 0x1f0c400885f090a 0x29645208a1f13ce) (w 0x20d452e89b713f2 0x2b146b183090896 0x1d6c08b80590042 0x302c0bb817d14b6)) (q (w 0xe8c6c182f31412 0x294c63a869d0486 0x29441f0800f021e 0x90c63c800c85e7) (w 0xbcc5288a5307c2 0xd1680088fa85e7 0x25147ec91af165d 0x158c57d43a38baa))) (q (q (w 0x14ca34ec69515be 0x3a222adc55f0ab6 0x2c7c34e44c7898e 0xd8e1b18a088d3b) (w 0x27c2134c2691411 0x1d564ed89e125c6 0x41bc343856319c1 0x31d452c4835a65e)) (q (w 0x21b68648a5c90bf 0x22864bc8ce51989 0x2e3426c846710da 0x152441a8a090096) (w 0x18e432786570caa 0x51c0bd807b212e 0x90c6b28fcb14b6 0xbcc529885f07c2))))))) (q (q (q (q (q (q (w 0x131c99742f394a2 0xadc1268d331ac6 0xf844858a57050a 0x1f243f78989119e) (w 0x1f8443587a71412 0x1648fa816f23ea 0x2a6452e416f950e 0x1f243f7897d156a)) (q (w 0x131e4fc886b0f4e 0x5bc2638c2f0eb5 0x29441f08a8700fa 0x1c8c011416f85e6) (w 0x1ef43468eed0d4e 0x8e3678979198a 0xe7a263d0590019 0x1ef426cc10706f6))) (q (q (w 0x1f42638a0f001a 0x28241f080230112 0x1f426392fc8047 0x30aa41ac0230042) (w 0x2d41bd85bb0c12 0x1f946678099001a 0x25e466287bd0d1a 0x1b3c0118021106a)) (q (w 0x206c5048a5102de 0x2e84246855c8047 0x1f450f81491736 0xf840118a870112) (w 0x6fa011c2f314a2 0xdc52b40b58a2e 0x34528810f0062 0xc65288147027a)))) (q (q (q (w 0x1f9473392d9169d 0x3408786f50a0a 0xf8409e81470062 0xc65288023016a) (w 0x1e744858f130c05 0x19d43f2850515ea 0x18e4740853882df 0x1fbc2ea8701130e)) (q (w 0x295c97e8507006e 0x8243d3886b185e 0x5e42de8acb1762 0xc40b78a8d07c2) (w 0x2b2c05a8a1f0f92 0x8c1798a5107c2 0xc654382f28047 0x5241d140238046))) (q (q (w 0x2c7c34a8bdf19da 0x295a01bc7e907c2 0x2c5419a828510c2 0x33fc3f784af1b8a) (w 0x32248f684d71a92 0x27e450f8641090a 0x19d41f0822d006e 0x297443287c31412)) (q (w 0xf846b640378d2a 0x1b7c8f68a54816b 0x2d434a8a09006e 0x294401880b5046e) (w 0xc60118a5b05e6 0x296c01887e11821 0x8e52883e10046 0x1c3c1f58cc303b9))))) (q (q (q (q (w 0x2a1c1f088b50126 0x8e179802314a2 0x2962018ce3b1b15 0x41c2d940238046) (w 0x2d60a48576806f 0x8e5288c2d0045 0x840448d67179d 0x5be087800702f2)) (q (w 0x7763c3879b0739 0x4ab2179ccb71411 0x296219ac0230f6e 0x28c01143a39516) (w 0x28e1f08b0d07d2 0xfa69188ba70045 0xfa41f5ca8b14d5 0x28c91880230b82))) (q (q (w 0x1ef46c18d868147 0xc741bc839d066a 0x28c12191e109be 0x19ca051c3e11a66) (w 0x17048fa821b8436 0x90c22586950046 0xf842fb92bb24e2 0x8477e431d8146)) (q (w 0xf847aa817d0966 0x28e12180a30892 0xc7419ad2ad0045 0xb2425940a38146) (w 0xcd412183e11eaa 0x2e02051c31d0146 0x8144dc42c99a7a 0x81610489fd13d2)))) (q (q (q (w 0x29640518a890045 0x824937820a8413 0x2962051c0a30046 0x90c66d42098186) (w 0x49c495d821a863b 0x20f42fb85e51482 0x90c59f85c107c2 0x8c18e8a1f09a2)) (q (w 0x47d452e421b8146 0x297210dc2430436 0xf8410d8a590592 0x27e47ba8a548593) (w 0x3ab476f8a09143e 0x2b0c10584f90bee 0x296416483e10046 0x438c1d1421b8436))) (q (q (w 0x145c10d80230b82 0x8c10d8a531b9a 0x1ee03d8a088437 0x285c52b85dd0669) (w 0x28c01185c1185e 0x8e10d89df0436 0x2822051c70d1411 0x18a42b6421ba392)) (q (w 0xc765b687068593 0x2740a1852f1595 0x296a19ac7db07de 0x177c87143a39de2) (w 0x29c50f809514a6 0xe8e1d18a5114b6 0x233c6de834b00c1 0x4ac034806f0846)))))) (q (q (q (q (q (w 0x422c4aa84e512ba 0x1f4c1b684f9253a 0x1c6412a82850da6 0x1e2c19a406186ae) (w 0x9cc7a287fd13f2 0x29c50f83ef14a2 0x3ab40308a0880d3 0x285c1d180230962)) (q (w 0x438c0538a1f0fd6 0x3b7c52a406180d2 0x22ea030c3ef00c2 0x1d92034c2551786) (w 0xb54504406f8e4a 0x9f45ce8a088257 0xcd64468b1a85ab 0x42ba1d1c5590ec9))) (q (q (w 0x14145bb43e1861e 0x31721f4c7df1bb2 0x3f4a1f7c85522de 0x1d0c430448d87aa) (w 0x5241e78b02895f 0x7e405d91b88967 0xd7c18544d183fa 0x136e24584da8abb)) (q (w 0x2f242b6c57512d9 0x16f63be87770b67 0x29822eec0171ab5 0xe943e98a21013a) (w 0xf041488ab68bef 0x1002304c3cd06ee 0xb8422a80ab24ba 0x279c10389f88803)))) (q (q (q (w 0xf3c16f826119ee 0x1c3663f800c8ce7 0x2c0c09d8b7f0402 0x27341e78af30ce6) (w 0xeec30489e68ce7 0x21c2fc8173230a 0x8041bb810f04ce 0x5da1ddc3cf0fc6)) (q (w 0xeec006813b020e 0xeee5bf83cf0402 0x17e610c8207135d 0x273457986730776) (w 0x32c45c682a48777 0xf3c3f186098aee 0x51409d870c8ce7 0x86410389af0ce6))) (q (q (w 0x27341e78af30402 0x1794501470d8776 0x346258d1712c2 0x5240a2813b13f6) (w 0x2bcc1d289db0ce6 0x31fc4db4673879e 0x1dde10783cf1326 0x8041dd870d0ce6)) (q (w 0xf3c1dd8609139a 0xeee3f18201139a 0x1522304c20d13f1 0x3c6c1a98673a64a) (w 0x294c3f184a30cbe 0x8344fc83bb0442 0xeec10b89e70776 0x18521ddd0e906a7))))) (q (q (q (q (w 0x7140ee8ea905c2 0x10e467b8ab710b6 0x1f8c1bb83cf167e 0x2c6462a470d81da) (w 0x126c42984551d52 0x1b34669879716a6 0x1c340ad805300aa 0x1f8c100873f2536)) (q (w 0x353a02ac3bb06a6 0x1bdc3c491bd1886 0x1f8c1bb8d5f1ffa 0xd4c02a8299079a) (w 0x2adc54a839880ab 0x56e1db84a116a6 0x43c43a5865b10b9 0x1c3661181c90f0e))) (q (q (w 0x3fbc0f091591389 0x2164328865b0a92 0x56c3868ab70e9a 0x38c09d80e9165a) (w 0x804258837700aa 0xeec1a980ed0fc6 0x85c10389c480ab 0x38c2df89c281c7)) (q (w 0x38c100877681c7 0x26ba0adc3bb00aa 0x33d4006821918fe 0x4ec0ad80e30402) (w 0x15407183cf0d52 0xd4c41e8377074a 0x205442e40558776 0x71487892930e96)))) (q (q (q (w 0x21620adc0a51006 0x56e0ad8ab70e9a 0x1540a4820d1399 0x10045a9815a8b7f) (w 0x271400681d90222 0x53c0ab80e30b7e 0xeec02a81490cae 0x1561a987e30402)) (q (w 0x2f344fe820d13a1 0xeee0a4815502b7 0xeec04e822107d5 0x28621f5c35300aa) (w 0xfac4eb89cf0bc2 0x20f41d2815b03a2 0x1541dd8353013a 0x379424d929287d7))) (q (q (w 0x18bc42d90a5038a 0x2adc67b81dd183e 0x327c59f8439165a 0xfac57983cf0276) (w 0xd4c076820106ee 0x276a1ddc0550776 0x27a21f5c21d0426 0x2bcc1f58a19040e)) (q (w 0x15441e83a502be 0x480c4e844018776 0x1541dd840121b6 0xd4c874860880ab) (w 0x88452943bb939a 0xeee1dd8401939a 0x5da21ccb3f02ed 0x1541dd849b879e)))))))) (q (q (q (q (q (q (q (w 0xf3c3548c2f0402 0x1561bb83530776 0x3410c8081135d 0x2044d643bb93b6) (w 0xeec103820f001a 0x5dc772817d0276 0x17e44f343bb8402 0x30bc089817b00ea)) (q (w 0x44e1e782010776 0x1d44f38219136d 0x5041e7820102f6 0x30bc42643bb8226) (w 0x44e1e781130776 0x44c59f83cf1099 0xf143c28af88777 0xddc4ee804922be))) (q (q (w 0x17e610081768b7f 0x18be0898b3f079e 0x2044db820f13f1 0x5f41dd862f1326) (w 0xf3c1008113167e 0x31fc80388cc8227 0x5040a2813b001a 0xeee08983cf0402)) (q (w 0x23844dc821913d1 0x84184857719ee 0x80408781730102 0x2061dd8113079e) (w 0x22f42df8c470019 0x16fe1e78b3f02e6 0x18be69e87dd1975 0x126e10083bb0935)))) (q (q (q (w 0x41c354cedd0019 0x27a410c89b90936 0xf3c10089fd0b7e 0x2041dd81130962) (w 0xfac35488e08937 0x2041e78b3f020e 0xf3c1dd849b0bf2 0x84c21c89e88103)) (q (w 0x44c1dd8081040e 0x2734040c201079e 0xeee4fc820d0227 0x428c052802122ed) (w 0x273410f800d136e 0x52c0a880810402 0x1fbc25b88c287d7 0x18e413e86d92192))) (q (q (w 0x2d4468383bf1412 0xfac3d388670402 0x296c55b824d22be 0x28cc586830915f2) (w 0x63c3e0878506ee 0x1f9c52b87930f1e 0xc2602a83bb14ba 0x15240dd85a924ed)) (q (w 0xef4024903303ea 0x2ec3c9878f031e 0x2d14851845c8377 0x457c24c84551926) (w 0x87c4db81bb077e 0x4448bc81c1139a 0x1e3c3c9818f0612 0xeec0d280810402))))) (q (q (q (q (w 0x54467392768377 0x11540558a11001a 0x7120fac377078e 0x7160528ac503da) (w 0x2940e28e8b156d 0x5440a581c1001a 0x6940fa915f1416 0x7b602492768383)) (q (w 0x8044db85b10381 0x273410f81bb0776 0x8844dc41bb8102 0x88c4e841c19356) (w 0x20420041f5843e 0x2d1468d41bb8376 0x2adc055800d1546 0x457c24c81110212))) (q (q (w 0x26ec31783c5161e 0xc261bb8a6b0fba 0x1dc68d8d871545 0x335455b8bdd0156) (w 0xf14587915f0222 0x275c3ee89bb0c5e 0x8041bb83090442 0x56c0dd81a500aa)) (q (w 0x1de04081f50382 0x2adc01080cf0781 0xe741cf80a522be 0x34f43ee80cf95f2) (w 0xddc4eb8cd5001a 0x4440674309834a 0x29ac8bc8d3d0fba 0x5440a583090442)))) (q (q (q (w 0x56c0fa81c100ee 0x6ec040820106ee 0x2f40528e5680ef 0x4440e240a5a2f2) (w 0x2960528ab722f2 0x1dc05286090411 0x272a052c2010376 0x23145858b6d1a1e)) (q (w 0x1b541a3827d056a 0x9344e98a090782 0x2afc59b8d4f22be 0x273c66a800d15f2) (w 0x27140aa81510296 0x34f43ee820f13aa 0xddc4eb89ab013a 0x2940dd81a50102))) (q (q (w 0x554585826c819f 0x33c10f81d9137a 0x26da052c1bb014a 0x30c4eb40cf843e) (w 0x30e0dd8081019e 0x16c406b8eef1b0d 0x12402782971546 0x2c3c0888cd5156e)) (q (w 0x275c3ee862f078a 0x20402a820106ee 0x29403b81bb034a 0x216c0f640cf8186) (w 0x41d477782a51252 0x2c3c55b8aa30b62 0x27469e87dd078a 0x15410084b106ee)))))) (q (q (q (q (q (w 0x15606180a500ee 0x277455480ad24ed 0x2ec5d9915f182a 0x2b42a440d78b62) (w 0x1e4c152818f1d16 0xefc819828f0f1e 0x35c2d88a0b197a 0xf1c66b800c8223)) (q (w 0x44424f915f156e 0x83402a8a0301ae 0x1dc05280c3019e 0x279a02ac2010376) (w 0x273402a8077842e 0x1dc08940558102 0x18ac394892680ef 0x30e9268548814b))) (q (q (w 0x33e32c8abb1d92 0x2ec04d90f11005 0x11545d980d91bfa 0x414405585b106c2) (w 0x1fa40aa80cf0cb2 0xf340408201136e 0x44c10f807700aa 0x305422a88028103)) (q (w 0x7b4006409b89a2 0x2b47458ab71006 0x40cc878809b1552 0x26e2d883770792) (w 0x37f40f790f10395 0x2adc05583611766 0x2ae2d8849f22be 0x32fc0568e8b05c9)))) (q (q (q (w 0x2ec04d8aa91766 0x200c006917909a2 0x2aa204dc0ab0b62 0x6f405e8e57015a) (w 0x1bb205dc5b1156e 0x40cc05f9179031a 0x16c431490f11552 0x62c08481c8817b)) (q (w 0x2ac05d80bd0136 0x44c10f88b3137a 0x80402a83d100ee 0x44c1108a530102) (w 0x1c045b940558776 0x1ee457640778b56 0x26e43890e48103 0x17da055c70f1411))) (q (q (w 0x1340f840bb8faa 0x2f672489cc809b 0x1bca067c7b314b5 0x179452c40d7902e) (w 0x4463e788968213 0x3a42089c7c91555 0x52c6234151844e 0x56e3d790bc8297)) (q (w 0x271a0c6c5950b15 0x199c66441bb8fc2 0x7063d9879e837b 0xec20e2cb1f0af9) (w 0x125477b41ed8f92 0x7c624a8e8883df 0x4b9a0fac7b9122d 0x1eb4875428f90d2))))) (q (q (q (q (w 0xec62dd8eca8613 0x33b21ddc7c51e1d 0x218c26643bd879e 0xfae3f0898a878f) (w 0x1852200c7c91181 0x8c0bf44398fc6 0x11562158d2682ff 0x258a22ec73918dd)) (q (w 0x1f0c262449b8f86 0x13163e18936896f 0xe02160c7850581 0x218c01d43818fc2) (w 0x66e103819a8077 0x36d2266c3151171 0x10ac0ef44d18e02 0x15f63d8870683bf))) (q (q (w 0x396a2c5c8011eed 0x1fc475f45958ee6 0x4636a80108b53 0xee22dfc6d910fd) (w 0x1fa41e543b99002 0x170e11a85c28797 0x35d21fdc7d507f5 0x1f3c55245f78f9e)) (q (w 0x149e293852a8bf3 0x18ea295c82f0d31 0x1f4c18c46098f96 0x2be460c81dc8633) (w 0x28220eec79b0f0e 0x18563fe83f187e2 0x28221adc35b1411 0x984504426384c6)))) (q (q (q (w 0x18be3888a0884c3 0x282231dc7031411 0x1c2450446998de2 0x1bb637b8a088d53) (w 0x2822378c6fd1411 0xf4c50443ed87da 0xf7e1ef8a0887a7 0x28221b2c3651411)) (q (w 0xd3c50442bd857a 0xafe15f8a08869f 0x2822046c08d1411 0x24c50440918122) (w 0x21e0438a088127 0x2822041c0831411 0x99c504407f80fe 0xf661ec8a0884cf))) (q (q (w 0x28221e6c3cd1411 0xb1c50442cd859a 0xa461488a08858f 0x2822149c2931411) (w 0xa6c5044295852a 0xa6614c8a088537 0x2822132c2651411 0x22c504426b84d6)) (q (w 0xb0e1618a088117 0x2822162c2c51411 0xf945044297852e 0xf6e1ed8a0887cb) (w 0x2822168c2d11411 0xb5c50442cf859e 0xb4e1698a0885af 0xa92151c2a90545))))))) (q (q (q (q (q (q (w 0xaa413b42a58552 0x9d6154827484ef 0xda213cc2a904f1 0xaa41fc43698552) (w 0x266154809887f3 0xfd21f9c2a907e5 0x1f2c48742a98552 0x11363d7844c87eb)) (q (w 0x9d2318c7c30c61 0x1a9e35386a10606 0x14da379c36305ad 0x2ac29b46f78126) (w 0x12442e646fd8126 0xcb619682a28b9b 0xe1c3bf88210d2d 0xd221c6c7af071a))) (q (q (w 0xc6c2de43499b5a 0xc241d683a906e6 0xc6e40084731792 0xb141b9d2e10019) (w 0x21c1b940218042 0xf4c37942c587b2 0xf64049812a86e7 0x1c0e2d58e288b7b)) (q (w 0x1c1e3f483d91191 0x1c260cb865303f1 0x1bb2386c2970019 0x1e5c36186cd0546) (w 0x135a361ccd90e7e 0xd6c16c470f87be 0xd6c1a782e48e23 0x141c14b8ed88e53)))) (q (q (q (w 0x5240bc874b9fda 0x14e23a6c3d90126 0x5a23b9c0930156 0x1f3c1d647778082) (w 0x3c0c779478988e6 0x45c35c82010d0a 0x18e47ae873d1e66 0x1e2c69e80cf15fe)) (q (w 0x2743e780a31eca 0x105c2a440cf8fb6 0x1e4e9898cad1e06 0x1e7e528865913f1) (w 0x1c8c1b1863b0ed1 0x11406a47b78b4e 0x44d40bd404581b2 0x277400640d991ba))) (q (q (w 0x1ec00647c181b2 0x322a3f8c0d90fab 0x8dc6058cb5205a 0xefa401c14907aa) (w 0x5ea40ac29702ae 0x3f5c6454817811a 0x20860a4817b02ee 0xbb617684731261)) (q (w 0xa921f1c12107c5 0xdfc9708b350942 0x24c03e800d20b2 0x12860a481790112) (w 0x44220c8c191259d 0x421c00687f51ca6 0x165c3b948358fc2 0x1ca43b1484d9ca6))))) (q (q (q (q (w 0x216e238931490a7 0x144c646878d0fed 0x2740a483dd0bb2 0x256c28d45138fae) (w 0x23d45a3877b1196 0x3cdc289485f91e2 0x21b680682a48a27 0x2db41d785c71b15)) (q (w 0x238c14287d1152e 0x1b54345836d24fe 0x21fe3d58d9c8b8f 0x1cd43bf8dc71b4d) (w 0x2a5c5b691331b16 0x6ba44bc2850fa6 0x27a45ac20718d6 0x34a04fc5090536))) (q (q (w 0xb5c29d8c5f0ac2 0x16942a180ab06ca 0x158605591f88a13 0xa9a45cc36505b1) (w 0x466405548bb9ede 0x368a45ec7690eca 0x25f447c8ab5233e 0x4022460c4851312)) (q (w 0x23043f7876d2076 0x1d923b6c4850242 0x1440fe48c18e56 0xd8c16c48c38baa) (w 0x232601888e6918b 0x1ca2039c07304e9 0xf6438382d706fa 0xdae1b5876a8e0f)))) (q (q (q (w 0x233627487011795 0x4ca246ec7d90a92 0x4a490848e58402 0x2a6c55a831a9217) (w 0x26244bf897d11f2 0x45c92089968637 0x1604856490f9d46 0x9f419d82d68b03)) (q (w 0x249e05187fc922f 0x24a608782670731 0x2caa317c62f0ff1 0x6d43fe47f98b76) (w 0x18be0da862e9263 0x2eca49bc2990589 0x4aa0f9d15f03e6 0xb5a4a7c2d9237e))) (q (q (w 0x25561df83c518d2 0xdf41df829105c9 0x209a4afcca116a6 0x9a463345958b2a) (w 0xa6437682d692c3 0x25c61bf910692c7 0x6e00d80191635 0x25c24bac42324c9)) (q (w 0x1f8c82249718276 0x262e2aa8dd29307 0x26a614c869923d5 0x1fc4d5c9550255) (w 0xbe416849af852e 0x20c45c49b98782 0x1c6412c86968107 0x1a3404042598f5e)))))) (q (q (q (q (q (w 0xadc02e834a9173 0x366407c90c317e2 0xc4c6de84330842 0x4a04467927f04aa) (w 0x4a3202ec36d111a 0x14c152434b8fc2 0x392c1af898317e6 0x124426b81ef06c6)) (q (w 0x2c042ac89808867 0x2034393902f1062 0x47ec8074981963e 0x19843128be51a96) (w 0xd2c51849bb8fc2 0xf4c21949bd9f66 0x135c42882c08867 0x34c12484da9387))) (q (q (w 0xab416382cd0aba 0x1da439f80ab1386 0x287a069c3630eca 0x3a41529125047e) (w 0x157424588ad206a 0x15642b280d304f2 0x1a748178837113a 0x344de872720ce)) (q (w 0x20340f880c70696 0x4b6c5188d850fc2 0x1fd409e834c81d3 0x4b6c00680e90a92) (w 0x13ac044877081d3 0x19842e88549150e 0xd7c45e42c7a5b6 0x295c52a8e2f25be)))) (q (q (q (w 0x15243938a871462 0x2b3452a42cda5b6 0xb3474f84f714ae 0x1cd408988f512b6) (w 0x1f846bf8bd708ce 0xb1c0ac42cd8f92 0x45c3f682cd0cd6 0x240328a5110e2)) (q (w 0x2ac045853a858f 0x15642b280d2859b 0xd2c8338afb106e 0x98c16940d38e4e) (w 0x28dc0c28a3889b7 0x15243c5902f0696 0x1f844068fc90bae 0x1a766bf846725b6))) (q (q (w 0x3f242a48e2f1cb9 0x1a740438a870156 0x28c234ed2db0fc2 0x1fb6428876523be) (w 0x2954833805d13cd 0x22f63e4895d1462 0x1cd445e913314ad 0x393427b87ed187a)) (q (w 0x13ac16687710a76 0x1c9c3f080891c5e 0xb3696d86610a92 0x20340f880c701a5) (w 0x2a1a063d2db0fc2 0xb1c1a6869d059a 0x19452880e9137a 0x287c529886510e2))))) (q (q (q (q (w 0x19842dc858881a7 0x19848988a30858f 0x39dc38942cd901a 0xf243b482490ba2) (w 0xa942ac8e4b2302 0x67441b889d17b6 0x44ac24885cd018e 0x28c46c281f10696)) (q (w 0xb342a4872724ea 0x1f8440687eb01a6 0x3a400489bd25b6 0x2194438806514a2) (w 0x4b7c660400994a6 0x26042a486610542 0x245e88b1f175e 0x26f496d87e10d1e))) (q (q (w 0x294c438806514a2 0x3af41d188368013 0x15243938a310696 0x4b6c004873f04a2) (w 0x294c438806514a2 0x1da40558a868013 0x22b42ae835f04f2 0x22740ce85590aca)) (q (w 0x1c9c4c09067106e 0x7c46c289bd0a8a 0x31e1a587e1101a 0x31c2a486611f55) (w 0x1c00592db0fc2 0x21c40328a510012 0xc744be400994a6 0x2451840c79312)))) (q (q (q (w 0x122a004ca5310e2 0x1c9429a40d384c2 0x19846c492df008e 0x2c0038b2b0a92) (w 0xdca023c7530ea2 0x3a603f80ab052e 0x27e055873f013d 0x124172826105b1)) (q (w 0x1cfc152419d8526 0x441c3cd81f110aa 0x1f84248848d0292 0x122c13082d083e3) (w 0x4cbc219870f054e 0xe62166c36307be 0xc761ef870f01a6 0x294c435800914b5))) (q (q (w 0x31f42c081da8013 0x1ec04382c5001a 0x1bb414a918e858b 0xe8e05591c48697) (w 0x294c432800914b9 0x23e41428c208013 0xf264be8b6d1312 0x19452892dd0011)) (q (w 0x309c831906080cb 0x10343cb87290d42 0x1ee439083911d72 0xd1c495440d8c76) (w 0x12361de817e8867 0x2dac059832f0181 0x142c97b90651ec2 0xd3c3a740b38caa))))))))) (q (q (q (q (q (q (q (q (w 0x2ac1d1875f0183 0x4a3c1b487648747 0x19452e45358e9e 0x9c50f406590ce) (w 0x4bba2a2ca31012a 0xaac1e4455d9da6 0x262447c8485074e 0x14ac8ee8c268557)) (q (w 0x9d2295c63b04d2 0x17363978581805e 0x151234ec7211051 0x1da2032c00900ca) (w 0x1d4e31d872506b6 0xb2a3b8d2eb1461 0x9a435242cb8b36 0x2da400647ed8c76))) (q (q (w 0x5b44a748299e22 0x13ac31a82c71f92 0x141c5958c911bbe 0x195c05587730126) (w 0x8e499885ab0fc2 0x20de3758c28858f 0x372442acc0525e9 0x13bc4ec48658e7e)) (q (w 0x137a138c73104e2 0x410226fc2ad0486 0x6ec2a444ef855a 0xa0e28682830af2) (w 0x15e63b880091126 0x3c6c42b88130a91 0x1c4a398c7e10cae 0x166c3a2876700de)))) (q (q (q (w 0x45c550867680df 0xf241d484f70e6a 0x23e432b828507fe 0x67416848679312) (w 0x372462e9300833b 0x1cfc94d86ed06c6 0x375432b889290d7 0x19da438c0090af2)) (q (w 0x1f7c36186cd00a6 0x33643cb873f1542 0x169c46040538cae 0x14c28585490d87) (w 0x12541af889300a7 0x4a6c3b888710916 0x122e2bc873f0012 0x15242d38f0b1125))) (q (q (w 0x122c4d984911e36 0x19da245c0090ee2 0x9c4006815703c6 0x37dc39587690e26) (w 0x320c1d887990f36 0x15242d387e30cae 0x9c64d984911e36 0x29721d8c48b0a19)) (q (w 0x239a245c065199a 0x28ac5028495890a 0x122a2bcca8314f6 0xb242a443b18762) (w 0xb261218cad1966 0x145c3b8801d0011 0x4d643b946778762 0x16ac78192f30156))))) (q (q (q (q (w 0xec47c98771139a 0x44e452a46cd8012 0x279c47a92831196 0x1b64098862903da) (w 0x295c4fc8549050a 0x4bcc99992bb0cb6 0x287c4e68b171e06 0x3e4c33b8a510ee2)) (q (w 0x17a400486cd0762 0xec40048f9314a2 0x1a1c2b185488cef 0x122a2b1cf1d181a) (w 0x132c16846778cee 0xc0c0238731054e 0x4bcc32b92df103e 0x1d9c3a38ee31dfe))) (q (q (w 0x1b3605585ab06c6 0xec428b801d125a 0x243b886770486 0x2400e8a1e8e27) (w 0x21c63b883b10a2e 0x243b882431399 0xf8c52a489d8cee 0xf8e38089f914ae)) (q (w 0x1a3c3d180eb02b1 0x204c2dc92a50f7e 0x3bfc02386350e4a 0x22741f1881f180a) (w 0x416c7cd835f10e2 0x8cc32b87e125be 0x145c00e92f30b56 0x1fac38982430762)))) (q (q (q (w 0x1dc40048677047a 0x19dc121892d00ca 0x3ae24580090ee2 0xc744278d210599) (w 0x1d1c99781a90e1e 0x2ac1b1886b0ece 0xec400483df0b56 0x5663b880eb0046)) (q (w 0x1e8442b84cb15f1 0x259400a8f830f16 0x567c987e10cae 0x1dc407580231399) (w 0x8ce0328a5a8353 0x135c68684671b49 0x112400a925909ee 0x3ac01192df23be))) (q (q (w 0x1f8432b8517003a 0x1c040048771082a 0x295c52a82850762 0x1fac38089f901ce) (w 0x195c1f48a1f082a 0x241d88517003a 0x8cc0d4877102b2 0x4a946cd8398802b)) (q (w 0x3bfc31a80470606 0xd7c224881f180a 0x8cc00a823f01ce 0x8f482d8a1f0352) (w 0x3e4c20a8f9b07d2 0x1943f586570fc2 0x56441e80eb0046 0x145c004801d0b56)))))) (q (q (q (q (q (w 0x8c49687710762 0x26245877101d6 0x3200ac5051fd1 0x19603d8047810e) (w 0x1c32075ca8714a5 0x1920acc95504c6 0x119c35941a986fe 0x98e1308a8e8467)) (q (w 0xb3609d8107110d 0xddc1f28b290fe1 0x32c4087870c863b 0xf943f182cd110e) (w 0xa5c0ab8b9a8763 0x115c1314157879a 0x174a131cb1f079a 0x21643cc8f831d4a))) (q (q (w 0xb621f1c7e110ae 0xc7222bc365011a 0x25841d882cd02d6 0x5ae1ec87e30f7a) (w 0x2baa18ec9810a91 0x11c16c43b1879a 0x33dc221834f033a 0x1ef426c863b167e)) (q (w 0xc2a221c26907ca 0x16ec0a5430b88be 0x97c6ed83168297 0x30ca12fc4691f52) (w 0x11c44fc431787b2 0x45c0a1811308bf 0x122e22f8d2c88d3 0x15222fdc5fb201d)))) (q (q (q (w 0x6ec16582392626 0x3c6c33942cb8cae 0x15242cd8fc28ce7 0x19de31d82690902) (w 0x17ee3f086570bf5 0x3bc4f382191a59 0x119c6638a5b0596 0xb041f189b70bf6)) (q (w 0x2432b86bb20ca 0x1f1452086d701d6 0xb06518889314ae 0x5664af815905b1) (w 0x3aa165c725244d 0x174a141c2c10506 0x8dc5e342c18f32 0xa0e14188928d67))) (q (q (w 0x4b6c4dd89190a91 0x1d2c250470d901a 0x13b441a471387b2 0x1a9613286a509d2) (w 0x1522386c7e10e19 0x1d2e3ec81430fea 0x152433086250ab9 0x116e96d927508b6)) (q (w 0x46da2aec5ab0ff5 0xb1c3424625a5b6 0x195c56d86250b56 0x1dac1198fbe858f) (w 0x12844f380f30852 0x241ec81490e26 0x122a119c88d121a 0x3cc69c8201044a))))) (q (q (q (q (w 0x287c23487eb170a 0x1eac3f7898911f2 0x279a234ca310012 0x10ac2148a5b0e1a) (w 0xba412f448b9462 0x87469f8fbf01f2 0x2f84234801713ce 0x8cc50f848b170a)) (q (w 0x262444688f9121a 0x1eac3f7897d16da 0xd343e28a310012 0x26bc39286a48467) (w 0x1f841ec814912be 0x374c0ef425f8156 0x97c1a641df92ea 0x97e52a8a53143e))) (q (q (w 0x45c3fa884d0a91 0x27e410984711e96 0xd3404988cd0e96 0x97c1d2836d0916) (w 0x294c11986d114aa 0x1f1451882830012 0x18a4398423394ae 0x367c69689e708ce)) (q (w 0x10ac30687ab0012 0x3e1a12fc62514b6 0x34bc50f89f908ce 0x29543a98df707d6) (w 0x296c215825f0da2 0x3e4c4e686250402 0x195c2d582c71f36 0x28c452b87c50466)))) (q (q (q (w 0x8ce14180090fc2 0x312c06c425f9516 0x36611c809307b2 0x139a174c99312bd) (w 0x15842a444698032 0x252c233833b1ad6 0x279c214820715ba 0x266c50f87e301b2)) (q (w 0x3d4c2d58b8313f2 0x262447c890d14a2 0x158600487ab0fde 0xc0c2af869f0e65) (w 0x34fc19d876905b2 0x2e0c64889f9040e 0x3644f385ab0156 0x1584049800907b2))) (q (q (w 0x27e22b0c28309a6 0x158450f899b2666 0x23e412f88b3139a 0xa0c00487ef1312) (w 0x8cc52884d30f56 0x6045b9425f9462 0xaf44c141819d6e 0x3b1c84687290586)) (q (w 0x4bbc78d86510a92 0xaf62d5875316a6 0x27e40d9820107f5 0x273404993330ee6) (w 0x296c15e8a1f1166 0x295454585ab0302 0x294412f86cf0da2 0x241198a3114ae))))))) (q (q (q (q (q (q (w 0x330415041818506 0x260434785490cc2 0x2f4458f92db1a2a 0xef471942338fc2) (w 0x1f84049816b0942 0x984388416b879a 0x2acc0b787f884bf 0x1f843ec81431af6)) (q (w 0xa86246901a82df 0x8ec29c8623263d 0xaf62d6809115e2 0xa8632b87e10541) (w 0x18a4311883b0a91 0x32161c65715b6 0x76c12382610106 0x55c1d88df7079a))) (q (q (w 0x8e42e440838cae 0x1fd46cd83a08763 0x97431a919321b2 0x1d4c84683eb1a5e) (w 0x16ac3f082690f7a 0xfee32b8adb0586 0x33dc0958293129d 0xb62149c09307ca)) (q (w 0x99c843448d869e 0x1c4c59f829302f2 0x2ac1a6809307ca 0x287a149c2830302) (w 0x5bc0b589f916ca 0x279c077834d07ca 0x2ac51880090526 0x6041198a5b198e)))) (q (q (q (w 0x92c7e545618506 0x5ac16c894f06ca 0x2ac04983e502de 0x29541348293069a) (w 0x295c52985610da2 0x16520b5c2830302 0x25f42338a9b16da 0x3e8c27b8d2d12fe)) (q (w 0xfec52a93170da2 0x3bc30682010106 0x16ac1618f9b1f26 0x296c0b58657058e) (w 0x1f840558233198e 0x28c40c082830012 0xec2041ca570f8a 0xba20b5c09307ca))) (q (q (w 0x5be1f2826104ce 0x253a130c0831515 0x2b9a149c12b00ae 0x9a46a48a550da2) (w 0x1dcc2708293049a 0x2413085ab1922 0x24c0558a570f8a 0x9860c083e50506)) (q (w 0x2a2c2d591630ee5 0x5141a78c2f03ba 0x1f8c0b7895f05b2 0x24c1f2825f04c2) (w 0xa0c05580830302 0x20e0418a51129a 0x994392828d05b1 0x152433085b925be))))) (q (q (q (q (w 0x2ac1b18ee31d8e 0x2f141d7416f8fc2 0xb5c126827d1636 0x6061b6809305b2) (w 0xb64168807f054d 0x7761b180ab03de 0x24c4b8814902b1 0x1bf20acc3d30fc6)) (q (w 0x24c4b882d91bbe 0xf4c1b180e90156 0x97e3668f9283df 0x262447c888d0301) (w 0x5bc52a86d11f46 0xa0c0558009055a 0x295c3e2808306c6 0x2a2c5298a1f069a))) (q (q (w 0x90c0d9833282df 0x6060558093055a 0xa0c0b7825f125a 0x14540f7416f8106) (w 0x294c2f789cd02b2 0x145c0b780e9003a 0xa0c05583631dc6 0x34c0ee40e98106)) (q (w 0x6fc1ef83630e1e 0x199412440d38a2e 0x1d9c66f85490b5e 0x1d1c7868c1318ba) (w 0x3b8c612932f08c2 0x112422586950046 0x2ac1b183df01a6 0x20e141808301d2)))) (q (q (q (w 0x1b14364850f066d 0xbac46940d398be 0x3d8c18784bd0802 0x3a6627821308e2) (w 0x5241ec89371355 0x1a6434683970532 0x5241ec8b7482b3 0x1bdc27684c682df)) (q (w 0x409414d85050de2 0xbdc5a98a9e837f 0x24c1ec85bd05ae 0x320eec2990de2) (w 0x338c41685bb0cde 0x7be84e85050d36 0x21843768ff315b1 0x37643ce85050e7e))) (q (q (w 0x21947fc8ec48493 0x4a6c32b8cd90f2e 0x7be37881ee84bf 0x2604128c2510a91) (w 0xde41cf4261a5b6 0x1ef41a5903d05ca 0x1bb4346839304d2 0xa363ef8cf08507)) (q (w 0x1bb41a7829505ad 0xb9405c800c8537 0x4a24476834b1e2a 0x1a341c982690f7a) (w 0x27e04f86ed0fbe 0xa0a05ccdf90639 0x22c433b809f057e 0x2a1a04fd29b0fbe)))))) (q (q (q (q (q (w 0x2a2c124c34d0492 0x5ba141c08314a6 0xa640f7850d0cae 0x7744e6416f8106) (w 0x20c0b788b31126 0xa343948c0282df 0x1f7c32f893f15ca 0x77694d86ed0e7e)) (q (w 0x71c3b9927d0365 0x287c4e685ab0126 0x27e40b788b31126 0x21ac5288a3103ba) (w 0x2414186ed04be 0x924529416f8106 0x77604186ed04be 0x24c05c92f10a75))) (q (q (w 0x4a6c04f89cd0b56 0x77454588b31126 0x1f7c0b7873f0dda 0x40fc42b409f8106) (w 0xffc233811709ee 0x262447c88e72492 0x13dc44b416f8fc2 0x1f842eb85d50f32)) (q (w 0x7be2e88e7683bb 0xa92124c2071a7d 0x217412fd1210662 0xcbc15241e383c6) (w 0xa3611a8e868507 0x9fc089890b1bfd 0x4b40048c4f08e2 0xa9e3e4836d11f2)))) (q (q (q (w 0xaa44f08ed71361 0x1a343778be6857f 0x52459e8b34858f 0xba61bb83cf00aa) (w 0x32187c4250651 0x12840ed8e7d021e 0xdec90d410f879e 0x31dc2a4431d86f2)) (q (w 0x305a194c7991026 0x36f46cc432f86f2 0x1fbc4c4888d06da 0xcce3e480090f56) (w 0x141298de31635 0x239c92482850252 0x1f24096888d119e 0x1f02002c8f906da))) (q (q (w 0x241244253996a 0x279c92d92148493 0x13e027828286f3 0x9d2141c1491b29) (w 0x1bd442a42f785ee 0x16ac39f912f127a 0x22c4879832c86f7 0xe7e1b6918c865b)) (q (w 0xca632b93130651 0x3ecc13087471601 0x3a7c47e42618fc2 0xf4e2158ba2875f) (w 0x14a1fdc5af1d75 0x4b7c16f873f2536 0x195c39f88590922 0x106c2158db080a7))))) (q (q (q (q (w 0x3ac426084bd063e 0x84c486877b16da 0x26244bf897d04aa 0x152c3f78a5513f2) (w 0x1eac20884670946 0x1e843ce81e31ca6 0x175408787990f16 0x1f1404f80090bae)) (q (w 0x5243fa87e114ae 0x1cd46d8849c821f 0x11ac3bd8b6d14aa 0x25fc4be8ec70eca) (w 0x1fbc19d833d1a5a 0x279c3d582490852 0x296c22d89810e4e 0x1f843e2809f0012))) (q (q (w 0xe1a0f1c5a30a96 0x295412a896908d2 0x380c0478915119a 0x10ac624894b136e) (w 0x2234486897f0a96 0x243d387ef1312 0x214439584fc863f 0xc7c14184b305d2)) (q (w 0x1fbc4c4890d1bc2 0x15242d181e30f4e 0x43c71f86670426 0x2a1c2f581490fea) (w 0x20f40048a1f069a 0x295c3e28a53013e 0x119c1e4410f8fc2 0x78e5c78d7f0e6a)))) (q (q (q (w 0x240f190230465 0x295c3e2809f0962 0x50c22f83a883c7 0x25f447c81dd022e) (w 0x78c66387ef1312 0x295c14287c50012 0x122c69641dd813e 0x78e25880090f56)) (q (w 0x23c11a80ad061d 0x148c4db80ef1682 0x331c52d8a3d1a5a 0x15242d181e30466) (w 0x199c33084710426 0x2a1c0ee8e3f0cd6 0x2408783a5069a 0x294c04f84b1107a))) (q (q (w 0x43e5458a570f8a 0x3764282879d075d 0x2a2c0de86f510c2 0x43c39f834d150e) (w 0x19445d4410f94a6 0x152205cc7e30172 0x8ec3418f5f00de 0x2ada037c3610586)) (q (w 0xa342058ea90aee 0x6f63148b3f1fde 0xf044c98c5f1d39 0x252c233833b1416) (w 0x6f44f380ef0a46 0x12c400483cf0482 0x29420dec9f906ee 0x23e42388c3b10ce)))))))) (q (q (q (q (q (q (w 0x37fa0eec2851312 0xd1c12441e38856 0x16ac4158379136e 0x22cc44991b7139a) (w 0x2e496e8df913f2 0x1f8c087809f1b6e 0x27342a7887e8173 0x3e6c842806f0c1a)) (q (w 0x243f586571bee 0x16c452b87c5013e 0x9348468a5480df 0x196c8a88c450a92) (w 0x20ac832860d0bfa 0x1bc4598893139a 0x43c215922d136e 0x2624486897f14b6))) (q (q (w 0x2405c8cc70fde 0x1be52b87c5013e 0x279c1528d050a45 0x143407382c31cfa) (w 0x37dc15082df139a 0x43c04f87eb0cae 0x1f1405c8a5b0fc6 0x39e037837714ae)) (q (w 0x26dc11c8c9513cd 0x4a9a119d0651e06 0x246c4db89930ae2 0x196c3288549037a) (w 0x27342d583cf0466 0xd4c07388b31126 0x1f8c08781d100de 0x1fbc4c4890d14b6)))) (q (q (q (w 0x27c00480b9198e 0x24b2037ca570f8a 0x1cd42d3889b1706 0x197c2518f2b0ce6) (w 0x25f45b6806f13f2 0x1f1405c8cc70fde 0x1f8c087800914ae 0x2a842c4850c80df)) (q (w 0x2e639f865707d2 0x16ac37a82f506f5 0x1bc39f80b91126 0xb0442b406f821e) (w 0x219c1ff846709ee 0x195c96e8cc70fde 0x1f2404f80090fc2 0x352468a8cc68173))) (q (q (w 0x27e40ee87ef0f56 0x22cc44989cd2666 0x43c04f80090172 0x39e0378a1f0f92) (w 0x80411c80ef1a59 0x296c286832908ce 0xfa466c8859198e 0x12c4004865725ba)) (q (w 0x1bc50f87c9021e 0x6f60738a570e7e 0xda404782410365 0x1d7c602832d1fd2) (w 0x24f437a837b064e 0x22cc44989cd0b56 0x39c52b873f037a 0x12c404f810f00de))))) (q (q (q (q (w 0x4a6c41b854880df 0x40a42818a8b0e7e 0x295c5208a55223a 0x1bc36c86e30dbe) (w 0x2bc13a406f813e 0x1471f816e81cf 0x1b643e2815f0046 0x8fc17385c11312)) (q (w 0x1bc518809f107a 0x9347f182e4821f 0x1e143c883330332 0x4c944f38f0d03f2) (w 0x8b42a491670cca 0x44e438089f9092e 0x119c52a81170262 0x1eac47380c72492))) (q (q (w 0x1f140378a310046 0x262446788f90db2 0x9c2063c09f050a 0x381a0b7cdf706be) (w 0x66624881f10b22 0x2436c810f0fdd 0x287c3e480230f56 0x3ac529834d0332)) (q (w 0x27c0378a311516 0xa1c7138250821f 0x3ac0878a570e7e 0x3ae0378a311516) (w 0x8c063836d0265 0x294444988b3139a 0x1fbc4c488f90172 0x3ac2a28cc70db2)))) (q (q (q (w 0x27c0378a310012 0x5bc44940b98f8a 0x2e450f801d0a2e 0x28c404f87eb14ae) (w 0x224a04fc0eb00de 0x27c9798ebd00a6 0x14e0378a3101d6 0x3142037c26b05b1)) (q (w 0xe7c002409f8856 0x31e055853a8173 0xa6438392e100c9 0x18ec13d40eb8dda) (w 0x4ce0aa89c4821f 0x48320b7c26505b1 0x167c05f8bb30cd2 0x48420ccc22702aa))) (q (q (w 0x242398dff0802 0x23e408887c90f56 0x4ce0a48132837b 0x776112814302f5) (w 0x4da046c3f1011a 0x28c7b341378082 0x8ce3cd934883e3 0x1fca11dc31512d9)) (q (w 0x29643ed88af0146 0x273404689f8847f 0x88c1108213136e 0x7043308884811b) (w 0x49420e0d2db155e 0x216c23887d311ae 0x88e3d7842b06da 0x432a124c1210dd1)))))) (q (q (q (q (q (w 0x124a128c86f132a 0x7ac35c825101fe 0x10ac43784730f9e 0x922132c2210f5e) (w 0x287a135c36d0fa6 0x22ac0c342719262 0xa2454b81251d36 0x3004481811b002e)) (q (w 0x3f9c860925105f6 0x9ac3e9836d0f5e 0x18544e641258856 0x61e52c80a31c92) (w 0x215c17384670249 0x9ac4fc8e3f07d6 0x1ff44e681b5143e 0x23479e86150f0e))) (q (q (w 0x8fc33d8a1714ba 0x185c43780a30fb6 0x29640c3860f0856 0x18e42338250811b) (w 0x1e2c3c685d70786 0x287c0da862f02aa 0x479c4fc87db04ca 0xfc404981dc824b)) (q (w 0x27e43e58125139a 0x2348f3867b142e 0x296411f8613030e 0x4968af8c1a811b) (w 0x168c3958b8710a5 0x152424f849922be 0x176479b924d0786 0x18bc0aa878b0f1a)))) (q (q (q (w 0x28c3ed809d036a 0x8fc0468a5a830f 0x95479a9070811b 0x157c4b5887683bb) (w 0x3ed439e423f89c2 0xa9213dc7fd0fb6 0x10e42e88fcf0e8e 0x8fc058853116a6)) (q (w 0x9ec33085490b46 0x1e2c3c68d911c0e 0x1b5461a8f3d0f0e 0x145c04e842b10de) (w 0xa269618a54850f 0x9ac52e8a1f050e 0x19ec215886f23ce 0x9ae30682211036))) (q (q (w 0x1e1c3fe827b07e5 0x12c4335870b1e7a 0x25645ac428793f2 0x39849038c8f133e) (w 0x1f2c40086d50d16 0x2c605880e68543 0x2954274908d0e46 0x119c23685a30542)) (q (w 0x18e433482510a92 0x5543e5822110de 0x7fa073c265143e 0x2bc4db8715068e) (w 0x347298e5f1c5e 0x39c57e84f10baa 0x287c0aa924d0e16 0x27e41438a5d04ca))))) (q (q (w 0x392433d8a1704d6 0x1f6c40d815f0442 0x234309860f14b2 0x84c11140af8c1a) (w 0x139414440e790de 0x2caa0ffc4f71482 0x35ec09c81ff2566 0x27e471f82250286)) (w 0x287c2418a5d01ce 0x19ec50b89cd0412 0x185c2158a59015e 0x2be046860d1036))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51510039260786947015310698087020929043),(2,589389166190127305992943504858360200814616),(4,1056889),(8,314471832627739589806016340009),(10,71637415141873852511551689),(13,11363739322896838205445),(14,1013416031312355400),(16,64986515060305552884154408),(17,12953264180),(18,544755279439118145865691381904),(19,139103321989303),(21,4949482416688578006461015777263749),(24,93997819861729392307134505),(27,9002857885865545457716),(28,4685909879624235917343),(29,38388006850631809420754975),(30,9372085506265330950216),(32,108203214755541699262603271),(33,21460573363691889757585447),(34,7674638256168252833927),(35,689131016531525672),(38,113262516691087),(39,126455045546025),(40,126457260597391),(41,2089081),(42,100609676443681),(46,71946919735605898542230143495422943261),(48,16711688345),(50,84122438541352),(52,250085953045702788528489005064),(54,314474553005990655443782287404),(55,70126146975193348694908968),(57,5152306513026551402355797151621161),(59,1139541562978214089),(61,84121834545192),(63,110510113611816),(64,1139536614974365892),(65,140203168571432),(67,84121834528808),(69,110510113595432),(70,64984190459764303940984872),(72,110510650499112),(73,110511187370024),(74,139103321989175),(76,7379346223155702169641),(77,113643491624270873227698231),(78,2040039),(79,864776898751209525),(81,16712015912),(82,1139534412393979956),(83,16711606425),(85,15638011944),(87,64984375030790033368424501),(88,39216688520812842825602934655242641449),(89,8781690634309157380249),(90,9076766458802043297844),(91,4686036011200463429657),(92,4828530584129568369553483434089890816391897112),(93,14362271799),(94,13423018081),(96,9372022476213056839720),(97,9076766471448373223574),(98,15033376793),(99,936859236566106152),(103,945861453948304717601590140968),(105,609136625549358437523426361487),(107,990912328974688415),(108,8301940157310250983464),(110,1139534415144755255),(111,51177630844839428400516100105909190662),(112,140204444524745),(113,711654513232584737),(114,8191075032088595030158),(116,3568541203169984062645785785430196251137474591),(117,8523364137141049434152),(118,127008962437172),(119,105563586273341),(125,19647295278696244109811718),(129,16624095218389588881104917),(131,84122639949876),(132,16643711049),(134,9335065895333884911671),(135,8596957448203126874152),(136,11437553313092724973609),(137,11437526295343385714710),(138,702643465285042229),(140,1787946096174227460),(142,572025328839942191),(143,1751935993403244575),(146,74355727132373220223869078),(149,8560118003803140194344),(150,93696104699460626541699079),(151,26125390024826175387184786943403835493996145197060),(153,968374535332282392),(155,487330542497219261398660118514996592435218),(159,7416419867934277705863),(165,7932924197848627708051),(168,7564070381167729320071),(169,1040453574142976132),(171,968374534258720808),(172,74357461333504272507281448),(173,1387177408666705956),(174,96718788507646093580116000),(176,792320313167227029815195525141),(177,11363716802699946532884),(178,69823768085962437826478144),(181,8301940143016330559528),(183,70126146975193351177961512),(191,8191322743262508384308),(192,1013420430030217256),(194,5132068673491790788065318878486569),(195,76775976992462093036019752),(196,1139541563179376841),(198,8781663607213298098318),(199,9224385467181551575197),(200,7748474770410060284051),(202,1139548157161881652),(204,7933032297433958424721),(205,38387859353240412939870237),(206,574460400068223070638363279400),(208,981889732597473426),(212,824257148368265256),(214,316949223900442325243769659421),(217,8560302670631664877704),(218,136901614297128),(219,2596448046424069770453781582159889),(220,10201342025),(221,1148544363515273416),(222,8782597831723556147958218276093956),(223,8523427204579470811176),(224,1148557009912299735),(225,66800826099900788803485832),(226,9334881261495541506100),(227,38688836253901174958448669),(236,711647910324084761),(237,122060220588179),(238,31133566403657354145243156),(239,4650124623039865042188609626523897509070602260),(240,864777999537676313),(241,71947061729808516447693915836220088361),(242,869295341517209625),(244,172884214037699963453313920239611280605213),(245,2596462901098639416655118619377684),(246,11437526291494960676886),(247,67405547466815706261233797),(248,139104932782120),(249,552184128711380046182553460881),(250,1139537714687484104),(251,549710363109187388973622886534),(253,1071983719807115465),(258,1008893188419747873),(260,12281905176),(261,16711688264),(264,38388006895667805359087654),(266,940927521867928835266619785261),(269,16711360552),(273,21270183488794405592001537206772793368),(281,1139540462862303411),(285,4095636594410358448172),(287,2587169592024293848844219324436567280765444128),(292,2596440602763943589762163036905497),(297,57430765657760713921446034),(300,107599010100150317097590829),(302,4564074536701151770123606389096500),(303,5172606253790199584723736445632553),(304,1148557008570081332),(305,1139511322648936488),(307,90718635196456),(308,125905154768936),(310,136903560593591),(311,125905692565556),(312,136904767356968),(313,1121514517667700767),(314,774709854475821097),(315,1026915284114505769),(316,1026911433608568873),(317,77078245493993330127331511),(321,9076766462650870865972),(324,17114800228),(326,66498484090637877402304657),(327,96718751479049957876768785),(328,100617059360808),(329,574473698805677192465142054952),(330,127005338427432),(331,100616522227752),(332,127005875298344),(333,1040432680737505320),(335,123708816728209),(337,819750800901324841),(338,1035923583015108649),(339,8782582974931927448876633018327044),(340,9150449853405432553513),(341,62644372528648775822812339073657937951),(342,106115288473640),(350,574472188497092523602652307496),(351,337592013149264528660112318194820608917520),(353,1148541614467653789),(354,69521167628613413709619240),(355,1139537714687353033),(356,1013428126611644569),(357,70126147065278537865134212),(358,609140250887782074881512988724),(359,6789194543930004275240),(360,8560118009300832780328),(361,8560081975006121230376),(362,7416460413523519143975),(363,8560118009300832550952),(364,8560118009300698333224),(365,38388006918185803495940137),(366,16980295809),(374,314471832627739587057102954521),(376,11363685274753373151252),(377,1121531562514907176),(379,797227852612673577),(380,12819341489),(381,2596457949942945193948532865024032),(382,1139511872674177076),(388,114852675792889671651434541),(389,5111751585853697020953511817478197),(392,981895232974028869),(393,11363649242107862130708),(395,7932924198398114988072),(396,8620969961438447919338016628686895),(397,62642465764267981188646744037108670486),(398,1004401133798776884),(400,107603142224867123278454820),(401,316951038063939501882960240665),(407,74357940935341591244529716),(409,299612923607752568314836262918),(410,15975425333627510358036),(411,131402243891334),(412,136902620020800),(415,1783457341564592145),(416,2596462899286320620911296036208657),(418,35727221640486012529168690148675739780),(420,63473233261632646914648725505586823184),(421,1108012517094187048),(422,10201538657),(423,11879702568),(424,63477898218318878034925729630801870886),(427,3984960646211910934569),(428,8301904129064263000223),(429,11879686184),(430,7121289990349184565393),(433,12953460776),(434,11879456808),(437,93093892589676127068594196),(441,8560158545545769582632),(443,12282388532),(444,1139534414742757404),(448,9408942985959515545800),(449,5172640920948773853858716319973429),(451,1387141674136010772),(454,7221300427746963705813745826824212),(455,14362091545),(456,139103590645948),(457,127008962355252),(458,103916265185332),(459,8560329705974398378119),(460,846777896022474804),(461,9002857885867223318580),(462,9002857885867223187508),(463,11363757329598632009769),(464,9002857882567748780084),(465,628944875066769578662406201384),(467,113945095885355379990126633),(468,1396149973036613654),(472,8301863581822665949236),(473,888879335660382870523494055958),(476,945882908765635709908103430191),(477,4722911477805097984068),(478,9076694401206528942132),(479,855785096552431766),(483,38388006954214600514904086),(485,68010194889089859217252497),(486,101717106917416),(487,101717107744820),(488,136901614297140),(489,2596457951153752716572166793347108),(492,101717107744808),(493,136901613223976),(495,106115287646248),(496,30829416361257694270636036),(497,9408875427566387265726),(498,101715093651496),(499,940927521831035315783253532701),(501,140202162356383),(502,136902151184424),(503,53174292464889943454401953011927097376),(505,7084382990301290471465),(506,63473233261633553055692186207239110687),(507,7932924208295196221575),(508,9150449853405433364521),(509,8560329699926144655505),(512,11437526295343385714695),(513,1139534415212970144),(514,130870721258093759498174490),(516,1139534415212568733),(518,9335083949321524674600),(519,105015240130715),(520,1099004218328064201),(521,136354475982934),(522,1013428127148810399),(523,1121520016971981000),(526,1044949476249731207),(530,7933005263191407755399),(534,96718788228411921164140573),(537,732897077063310508672084484104),(541,37479061866046405432672284),(542,53332085735449),(543,314470321433544560674248949791),(544,2596440602764017376740107142537238),(545,1031410636598706216),(546,139100906020916),(547,139100905914525),(550,765117070277842784901568929845),(551,9408965512753745215647),(552,136904768413748),(554,73751264200036359472685117),(555,8560118002702890442792),(556,139100905775156),(558,316951037953304099828477124655),(561,9298010295745312423989),(562,8523364151435908800644),(567,8412616101108034379800),(570,1567320846489067548),(573,11363464594522804396052),(574,15385156547615750807578),(576,1044961021390094500),(577,314474552710815711071929016361),(579,1139516820946157727),(580,628943666141044532477641040031),(582,8560118008750942519336),(586,93696436957029485011869727),(589,38388007003782237519675484),(594,239472983024673822226828263678933912871919397363851293),(595,864796144030818462),(596,628949710843934104761715491017),(598,7416419867933874888756),(599,1040449724912885926),(602,21270224085808818997920896526623907860),(603,38388007003777839204311069),(607,96718788228420167501291537),(610,38388007003782237519675452),(611,8523364146484884848772),(612,8302016732251100012701),(614,945894393597824536537905635375),(615,76775497453693314379677870),(616,69219305176157872622583941),(617,126458199482487),(618,940927521831035346569444827156),(620,9002839860471919697972),(621,70124191570776442023223336),(623,8301904131263286157352),(631,8301904132362797785128),(632,1108007568553533587),(633,136353804779545),(644,61964864675116579030106152),(646,13423018105),(649,5172631017427611029600723386179734),(653,7261984144513478249273217291558953),(654,12483698833),(655,1031427681042202664),(656,21103603984443212250100241678670749713),(657,309521584181288422752305537053),(658,71939794170730649237241908),(659,584378126589241337263773245580),(661,76473007694820935024934952),(662,9371657626911563587637),(663,74357535124984168784773257),(666,345768926414258358594878222341092171448361),(670,316951037510582242057031966758),(671,255046176679795873351960272937),(672,1837538473331490847),(674,16980385856),(675,123160135065756),(678,139653412757623),(679,85765463941141),(680,114852675792889672658165829),(681,2596440602763943589763812707000349),(683,93091567993669817861349381),(685,1067465825119158408),(686,8302025743298309914783),(689,8744770119065946103968),(694,4095636603756207259692),(697,140204443902004),(700,6288175926842787762340842975961129),(702,130879428305966674848686121),(703,933445177628180501811991863349),(704,887303695665373225),(708,999917328870596761),(709,316951038064002557775301566489),(711,8191322730618124664967),(713,3542193746400837730332),(718,8302025743298712567953),(724,5172633494215048101902095211765894),(729,519972726879294638690464212009996689719340),(731,11363649242107861958661),(734,70125113953016125653721128),(735,316951037916437633276406325289),(737,5792966772361092284561),(739,31133566489225747199598633),(741,7646785371613968966628890531782697),(742,5132024103121443125865275728502825),(746,122060220711062),(749,1148536115969646727),(750,1365185175439756402694),(758,136902150463513),(762,67103316016415098771914884),(763,945879886487989155487029649433),(764,945879886487989155487029649430),(765,1148557009576796375),(767,74357940935342691024519315),(768,11363757335096324431892),(769,628947897159989211547749826710),(771,515042602433362833698198765704),(772,8620910540316525224013882622099503),(773,114852675792886373586272307),(781,864795044049289269),(782,8560329705973458854023),(783,316950433342644675346402902038),(784,9335065932723656401095),(787,93091752515156500069720089),(792,4787163702715595939796693677932606),(793,138553499295900),(795,14362935321),(797,15638241320),(799,886396201694690895436865437737),(822,8560271153131190558856),(829,138548934877277),(836,107602773289986198843457572),(844,128108608659496),(846,9335124485017309995060),(851,604184865318429929678664278057),(852,128108474212392),(853,6287861431433450082987026082316294),(857,7121271961105254645893),(860,314474553264073912597447180310),(861,10201538633),(862,9408960997608574615735),(863,940873120095352198416700973085),(864,68009604521225754697244822),(865,1071980420131061933),(867,13208364209366676987945),(869,14020097521897922011165),(882,940901227731352217086297808925),(883,314474553374930043264500744252),(886,15638257704),(888,128108608430120),(889,8560158546095525396520),(891,8560194582591139160104),(892,9408961001457536655560),(893,51512290927688938728386912515430735925),(897,8560329705424642711688),(899,70125630461850188782829608),(900,68010157882999076662984851),(909,968387732626989209),(910,136903627710516),(916,12483698728),(918,13422764057),(919,9335097462319832858797),(925,1031424930250530868),(934,7933005275836059951144),(938,5152182697260149988047995743748124),(941,7932969247588931018900),(944,115457138711701986201788447),(949,93091752515155400356765716),(950,2596462902611752271252137837846553),(951,21270224098191243107321328045901930537),(953,936859236700463144),(954,139103322202327),(955,487330874804218207627628101256438194700295),(957,3416421),(960,96718751479049958212427805),(961,89464348038143194538647559),(964,11437553318590417354774),(969,1121520017173307552),(975,123710024106014),(986,9002857885867223064628),(987,1031448023484866600),(989,2596457944805010460585259159592992),(990,16443547700),(991,1135043461982748725),(1002,689131016531509288),(1004,968387732828315801),(1014,1062975419294580776),(1022,16712007864),(1025,968380035038945433),(1029,75566940623003356736667826),(1034,7932955736791659372584),(1035,6789122479188201316392),(1040,64986552030352146531819652),(1041,93091568025197764837515309),(1044,8449622213886123122834),(1046,8560302679977648242821),(1060,14093889002892771967038),(1061,16710697024),(1071,11474338740137988890665),(1078,8486502191232848289833),(1081,139652339015799),(1082,213856219611140),(1084,189666963800068),(1085,218254266122244),(1086,2109551357672841624852033526038545),(1088,222652312633348),(1089,3318039),(1092,126035239624308496091488276),(1093,3514653),(1094,3547445),(1095,1139547610291962044),(1096,2596440602763943589762162969780246),(1097,14362935417),(1098,3481873),(1100,212942311368808125136680042500),(1103,3350807),(1104,64987142393719795766599721),(1106,3514649),(1107,3547417),(1108,34897343598911519742931468170270360202255700181036),(1113,14362288153),(1114,386576056526353756644992003909695610003476),(1115,3547423),(1116,1139537714687320260),(1117,74357424376962981458985127),(1121,569519521387264314457717989526),(1122,8560158546095391178792),(1124,257522661627091298389806456873),(1125,3481897),(1126,125907840344200),(1127,3547433),(1128,216057927548972),(1130,217707194990636),(1132,222105241501740),(1133,224854020571180),(1134,69219046921738089091244168),(1135,216060075294796),(1136,702640713217089569),(1138,3833774070472906473797053997129790),(1139,11437445230550093045801),(1143,2576175539735826751410799137669158),(1145,3137847),(1148,3547447),(1149,7933032307332046069895),(1151,93695551328666361425813529),(1152,11363649248705133256724),(1158,3547457),(1159,3062960801189466299647845334442037),(1161,3252551),(1162,3318085),(1163,8560117987302747471911),(1166,3318087),(1168,103916332499085),(1169,3318109),(1170,38388006751547119590703133),(1171,16711614504),(1172,6936804518167793008680),(1175,139102986289204),(1176,136904768413736),(1178,14093884498192089227295),(1180,38387195256937462955900969),(1181,123709823656081),(1185,287228385538451353318900047892),(1186,138003139313814),(1187,139103322087612),(1188,3514721),(1189,2596448046424512667958534423838752),(1191,574473698252265853157117050920),(1192,3481957),(1197,3481959),(1200,8449437548705657290792),(1201,8523224525002375233576),(1204,126034354072493372836585513),(1206,4095636594410358423596),(1207,314473344264642967556124311583),(1209,1040455222470844551),(1210,11363757363134139375636),(1211,1134992872366907445),(1212,1026930674324283433),(1213,6247269378149671555080555692457990),(1221,4021840619162602684460),(1222,1031448023215964293),(1224,51180267766099007765533847600513851412),(1225,100615582834820),(1228,3137845),(1233,9076811512392852299977),(1235,792374717153412948367394447385),(1236,1040457421293019176),(1237,609136623815170812868958421032),(1242,900803498021822473),(1244,4990047223805073543605530114949160),(1262,855785096552194183),(1263,2039910),(1286,455608181404255965171851526174),(1290,134698496884788),(1291,983142),(1296,136353804632183),(1316,1035953272043544681),(1330,8560302678328783478967),(1344,1144050657679908961),(1346,96718788228420168440864797),(1347,13422764129),(1349,15034138745),(1351,9002857885867558862900),(1352,115457138711705835902058558),(1355,3383607),(1356,14093884498192760234015),(1357,3416445),(1360,140203706269907),(1363,1013432525530955935),(1366,8486529200182671515712),(1368,1148541614467727510),(1369,1148536116573626521),(1370,3383679),(1372,87421443301508),(1373,1013428127551529110),(1374,38388006706510022328950809),(1376,15905816676),(1379,139104798736604),(1380,8301863582922177691784),(1381,7932969247588931018888),(1384,174245675812417329786539773494813264371753),(1385,314474553190408538990240464925),(1386,113260906021007),(1387,869283249036984350),(1389,123709958095049),(1390,96718788228421267818274845),(1392,124826313813698317728014367),(1393,115457101795697489711996990),(1396,36572293687334791633207316),(1402,1040449725517078678),(1406,999917328266420359),(1407,14093884498192558989367),(1408,139100905914420),(1410,3137857),(1411,869283249036443676),(1413,16711753912),(1415,9076626847213594787892),(1417,421969742839342269307199717212789095317508),(1419,123709823721632),(1421,11363739315200122454036),(1422,139102986403940),(1423,16980549684),(1424,3320765255823988736044),(1425,136905573982392),(1426,136905573720217),(1429,968384434159108228),(1432,9335115471769801638038),(1433,3088693),(1435,8449437545956878884916),(1436,1139548159778988084),(1439,86321931657268),(1441,1044947826982305928),(1443,3416373),(1445,139101979771037),(1446,1022420481855488052),(1447,1022418281489924148),(1450,88520954478656),(1453,725165861937872960),(1454,725163659088871452),(1455,127007486189734),(1456,3449209),(1457,2596448045819606860647566506450961),(1458,2596448045819606860650316225044509),(1459,107603142445550652047007842),(1461,1013428126947205273),(1462,3383655),(1463,139104932782281),(1464,115457138711701986202050622),(1465,1139541563179573456),(1468,57429880105953286979477646),(1470,139103322226893),(1474,38690090808141321588875284),(1475,1144045712428294318),(1476,1071984268623323333),(1477,1013424278723928224),(1478,828754151395762311),(1481,96720596288596104649867319),(1482,1135011021691519029),(1483,968361341596360756),(1484,84122774044702),(1487,16442687540),(1490,2596457951153752716569418014162964),(1491,16643792983),(1493,7416311777694326096017),(1494,11437553313092724842521),(1496,7416460413524660895889),(1499,136901613223960),(1500,136901613240344),(1501,11437553318590417354790),(1502,316951035850177090650282180640),(1503,314474553190408538990710325280),(1507,6789122481387425824901),(1508,115457138711704186097508407),(1513,49186385326458575875424773454640259110),(1514,96718788507646093647142937),(1516,316951037953259041289128001574),(1520,11363716799950899028004),(1521,139101979516980),(1522,1139531116677685405),(1524,11437512784544503603238),(1525,11437553318590417379366),(1526,765085332285368784425711026229),(1527,7282011520937694285564746496647209),(1529,74356059178275094559817878),(1531,38388006895662307465281567),(1532,16711983319),(1533,869299193499615293),(1535,2596435651003860257737006890909728),(1539,8302025743298712887456),(1542,123709756670112),(1543,2596457951153752788629761435336736),(1550,38388007003766291043885087),(1555,1139538264443338916),(1556,1071984270032773325),(1558,136903627317300),(1559,84122639843380),(1560,1139536614907035805),(1562,16712015944),(1563,96718751605150746973282329),(1564,96718788507646094452588591),(1565,11437373174605322436639),(1567,11474370266437979136041),(1570,1032480683002375749970774368297),(1572,96718788372538105631416337),(1573,7416419867934143488133),(1575,93696104744499372399837215),(1577,1121523864993734708),(1579,139103724937380),(1580,316932297389270077608584019990),(1581,11437553330685045284895),(1582,130857454641328),(1583,113260906135695),(1584,89464347903039054343880729),(1585,1121531563521679544),(1586,702645114888167556),(1590,1139536614906896436),(1592,1144019871287582878),(1593,11437553318590417379350),(1594,136903627644980),(1596,7932928701997742448692),(1598,118210789040275),(1600,85771907293237),(1607,38387490413869084560539692),(1608,1044958822098567304),(1610,96718788498638893922623505),(1612,76473819184913245789143092),(1614,314473344264642967556124303385),(1615,1139511321576022068),(1620,140202833731744),(1621,1013428127618302111),(1622,123709488226464),(1623,1013424279126270109),(1626,828750302635278469),(1628,9334881253798960111668),(1629,628947897897719350260078379060),(1634,1035937873579024425),(1635,16912425077),(1640,15033098265),(1646,1139534414541717664),(1649,1148541614467629206),(1655,115457138711704184554004511),(1657,4686036011203483729982),(1660,74659729681887830950051892),(1661,136904768167988),(1662,108203214782563847118823462),(1665,4259616578595242576905648298177808751911223340),(1668,139102986395700),(1669,8560320698774203703348),(1671,13208332683068834390054),(1672,114852638899398225093468220),(1675,16711606324),(1676,1040455222471213192),(1678,1117002666804437017),(1679,8301904129064263057567),(1681,123709822853153),(1682,13208422760010325221414),(1684,1108012517295775942),(1685,115457138711705835902189630),(1686,2596448046424512667958534558154784),(1688,8523251546598998745140),(1690,1013429777355866272),(1692,5030535291636561665014521515900981),(1694,16712114228),(1695,2596448046424069770453782051946525),(1696,21270224098195474827458447551657934879),(1697,314473344264642967556929617951),(1699,13422764119),(1702,1144014365272825887),(1704,8412616117600708796470),(1705,125357748330601),(1707,123709958095055),(1710,287228385649131817761157406740),(1712,76775497453693314849685697),(1714,1139534415212847257),(1716,4021822604766240948252),(1724,11437512784544503373843),(1725,1148536115768320153),(1726,2596448046424512667949187299835912),(1734,886400735277397602011667947561),(1735,115457138711697588155244575),(1736,1148536116574019785),(1737,968386083359547524),(1744,115457138711701986000461855),(1749,118209782145156),(1750,115457138711704186634248239),(1751,1040453574143393993),(1757,933445176853336168330711982121),(1759,96718751587136349269319728),(1765,107598678076773038438522948),(1766,13422567511),(1769,4021840609816753848364),(1771,1071983720276877513),(1774,11806488233050628382752),(1775,108312969494662),(1784,7932955736241568268447),(1785,118203875909655),(1787,1148541614467506348),(1791,71947061712476749553207377256276992041),(1792,8301863596116719902856),(1793,1819489987478298665),(1795,968389382095954055),(1796,1143985230362370113),(1797,16643792921),(1799,140204713124072),(1800,9371954918371362455710),(1803,139103053660317),(1804,76473561164703735578198173),(1805,2576165629565424313787410708422678),(1808,31133566412661804285370376),(1809,97021019962581091720347710),(1810,89464311009554755215458329),(1813,7647018130938571280943393435738153),(1815,14631444681),(1816,139103590383803),(1817,8560316181430479790216),(1818,8302016736098920956063),(1820,127557308375089),(1824,7748454942595938259461342417895486),(1827,623986766683907920267480105110),(1828,13422567449),(1829,12953534641),(1830,1035953266741813289),(1833,981902929958609095),(1839,1044947826981871749),(1840,316950433490380760820528521248),(1841,1040453574143320214),(1842,8560316181430479683716),(1844,1044945627757289607),(1846,8560316185279173566662),(1847,2596403464562838815329111993745430),(1849,89770933429067899971493926),(1854,999917328266616967),(1855,1040453574142902404),(1857,9076811512392583839894),(1861,7674633752569565028492),(1862,1148555360443162783),(1863,140204444647656),(1865,107599010100150317097787465),(1866,93696104744499372198453273),(1867,59489565169092874325779411905010057288),(1872,11437274089914821238809),(1873,114852675792889672121196597),(1877,1013423729102028959),(1879,68010157747890537482051728),(1880,107598678076772488547999780),(1881,945862058041986909469965557822),(1884,139105000005852),(1888,1459208065542299657),(1889,609136020865038153478327918729),(1890,123709689569486),(1892,8302034745000006516893),(1894,38388007003775639375847484),(1895,31131795439656287464644612),(1901,110511187443849),(1903,16711983288),(1904,139104932782264),(1906,828750302635262087),(1907,4503205020737253030085446568378502),(1910,1099008066954502308),(1911,136905708314808),(1913,1035942826683719814),(1914,8523364151435908800665),(1917,70125999540867744992256132),(1919,1062977070509400240),(1921,123709957939360),(1922,7708107969703015867665382482886701),(1923,136905708314825),(1928,1031448023216103557),(1929,1108012517094449353),(1938,1139540462862344349),(1940,8560329705424642711685),(1942,9335097460119131701424),(1944,66497856775238581711192197),(1948,7416307274094698725521),(1950,140204444647625),(1951,2474746160557239841457292339200020),(1952,123709823385745),(1953,1071986469257158801),(1957,2596440602764017399259205999001622),(1958,96718788228421267012952081),(1960,2596457949942945162422234955120671),(1964,93393320049403090404974596),(1969,96718788372538105295929375),(1970,136905574121687),(1971,139104932921559),(1972,139104933036264),(1973,2393557084698662332589892580884502),(1976,85772107948053),(1980,123709823778911),(1984,8560257636834548449415),(1989,11363739317949035880468),(1990,477893217953014655491589079172),(1992,8302025738900263403679),(1993,1148541614467653792),(1994,96718788507646094452449305),(1997,1148541614803312848),(1999,314474553190408538990576066592),(2000,1013428127551135879),(2001,13872528070710259417189),(2011,1459226207484157956),(2012,9408961001457536655543),(2013,1040449725382860933),(2015,96718788372538105765789725),(2018,1148555359033942175),(2019,8302003219252859297939),(2023,7932955736241568268438),(2024,74357129229048456391614623),(2026,887310291930628229),(2028,1144037465621373086),(2032,8080498149338322731155),(2036,8744801651410163278022),(2038,86321931657350),(2042,72241878047169870420320452),(2045,4237560836867048528923968226394406130500648966),(2049,59488916131983744046680402108340305926),(2056,62266801009150399167463567),(2057,4503234731599910820776388678795406),(2058,999917328065290393),(2066,1040457422434017446),(2067,8301827550826086908040),(2070,7932969247039242313863),(2071,1148557009576632508),(2084,9335178538108174434461),(2087,38388006850631809420746777),(2092,1040449724912705683),(2094,123709487833233),(2097,1139538264174731440),(2098,123709957546129),(2102,1013430877136019657),(2110,136354877857879),(2115,118207768879236),(2118,125907840344228),(2121,139650191532151),(2123,122060220211335),(2124,314474553374930038865783070751),(2125,1040455223410417811),(2126,1040455223679312073),(2128,314465485176778209904411656236),(2129,123709689569425),(2131,9187491976835109413023),(2132,2596462902611752244225042985443366),(2133,4523294292652238978202860016558118),(2137,14020097521899533074492),(2139,8523409190179820527769),(2141,11363649245956354228265),(2143,89464348029149190027550728),(2146,9335178530961617551548),(2148,4686036011203080994878),(2149,96718677692073663508422681),(2151,1819524072808636460),(2152,96718788228421268288118801),(2158,1071986468787331217),(2159,21270102396305979559557378721255235601),(2163,96718788372538105765634065),(2166,14093884498194371297374),(2167,1013431426824650909),(2168,123709890871453),(2171,93091014645392451370721300),(2175,1032478867289171909012273487901),(2176,1139536614907257008),(2181,106115691372716),(2185,1013398437112299536),(2186,11363487112520941248532),(2188,139103590645821),(2189,89464347848994209547993124),(2191,1139534414273028249),(2193,7121267459154894831764),(2198,6247269378149671555078905619709958),(2203,1099008066954502340),(2207,68009493773190275196436625),(2208,1013431975439229081),(2217,1819489987679658030),(2218,107598678058758090038738980),(2225,77078245480481431196590214),(2228,21270224085808818997929907575645798420),(2233,11363649248705133297709),(2241,1013416031379972253),(2248,1062963875161702575),(2256,136352864600089),(2257,124825944802264998271033414),(2259,64684800195310100008870021),(2260,122060220711091),(2261,8302034753246343667857),(2262,97021019935549594593058838),(2263,1008928926910218396),(2266,140204444549349),(2267,139103322218702),(2270,74356280539203979342659716),(2273,8523220018653901873302),(2275,139103322202271),(2279,126456051982423),(2282,1148541613527785629),(2283,37479061866046405432614940),(2289,4685909879623765975069),(2294,1139536613296578748),(2302,129757942767783),(2306,9335151509363181977757),(2309,8560302670629382979717),(2311,7416415363784491827345),(2312,19647295310230786880356356),(2314,1013430876397346969),(2317,1004404982089474194),(2319,84122438606985),(2320,123708548317279),(2321,1013423729102020761),(2322,1139544860908699805),(2324,3969848465594599379602773812884663590067707940),(2325,8486529181490973843486),(2326,96718788228420167501340689),(2327,127008962699471),(2332,1144024264971313177),(2335,1144041864137384101),(2339,8486529178192438960152),(2340,93696104915636158239940630),(2341,307042075775556673538286297134),(2342,1108005919286091926),(2345,9298194966416557285481),(2349,139103322218524),(2351,11363757328497979400217),(2355,8560302670631463428232),(2358,13422485529),(2360,1013431975439507609),(2361,16643711001),(2367,11363649245956488470569),(2372,1099005318041018569),(2380,93091900341310668878880788),(2382,108202661339699891323461673),(2383,107598678045244540498288645),(2384,68010268698597895616839708),(2386,1108009218089869462),(2387,96718788228421267012968465),(2393,7416311779893550694533),(2394,314474553190408538990575878175),(2395,9371806280889344049310),(2396,123709823328401),(2397,1013430326172065945),(2401,17114800357),(2404,16711614536),(2406,314473344264642967556124303377),(2408,67103537435885281555505302),(2410,8191322758108935544991),(2412,574474001627504458328219648134),(2413,140204712845519),(2414,140204712927447),(2416,968375087236694163),(2417,38388007003775639509983263),(2418,123710025162956),(2420,4219246330294658315468693994274948),(2422,13423386765),(2424,9298230997419579539653),(2428,123158725075016),(2429,1040457423105220809),(2431,1139534415212552337),(2434,11437512783995016241174),(2436,123709823361169),(2437,1013430877068861600),(2438,123709823836367),(2439,1013430877068910796),(2440,136905573982409),(2441,123709957972128),(2443,8560316192426267582662),(2451,8707800064226497757277),(2454,3265784895412335993024545364082736),(2459,3874257183521886105742962902663200),(2464,136904567349449),(2466,8302003220901925413017),(2467,8523409190181364228249),(2472,1035927981531652233),(2473,886400735498763035597200941135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733371 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c627480b12119 0x2972073c2351755 0x492a09cca5b0382 0xd5c49c80110aaa) (w 0x2f40af8ee11772 0xc345b781390f62 0x183452d87b3244a 0x309c2c086a083ff)) (q (w 0x1bfc128ceb90f2e 0xb7c0ff8a551582 0x183452d87b3244a 0x27345b78e4883ff) (w 0xa145f5426594b6 0x29640ff8a1684d7 0xb920ffc08d015e 0x186c3cb88110e5e))) (q (q (w 0x295444786ff1d72 0x12c4143ca5b16de 0x2ee421480108543 0x7047708a5d13ce) (w 0x99452d815f0f62 0x23430681ff0542 0x4650b8a59015e 0x1ecc37f872104a1)) (q (w 0x87c290879e811b 0x4bfc2a489b716fa 0x27348a98417261a 0x4e436a8a531482) (w 0xc345b7881b0b82 0xb7c0468a5504aa 0x287a046c7b3244a 0x295c0538a53021a)))) (q (q (q (w 0x28c7b240af813a 0x295c3d980af011a 0x206c23a8923013a 0x2360d280110c1a) (w 0x2f52057d06d082d 0x297446588631212 0xd1c7cd806b0576 0x32bc14f89f9136e)) (q (w 0x1b5405785490b4e 0x2fe49868a5504aa 0x4e650b8a53139a 0x48540ffc0af1d89) (w 0x1ae210fca53261a 0x7843e98a5d0242 0xa7c50f8f9b13f2 0x15240da85a7195e))) (q (q (w 0x273498680af0ffa 0x4e40518a1714a6 0x23452d84b1043e 0x37c2046c0110c1a) (w 0x340ed837f03e6 0x397c0a88e8b054a 0x6641138549015a 0x2740aa924d0b5e)) (q (w 0x12f209cc70b0fb6 0x204449041519c46 0x1384418861b0ad2 0x77439385a7128e) (w 0x1ecc98682870a92 0x12c44e6854f0eea 0x294c0f889e70852 0x2a420ccca5b142e))))) (q (q (q (q (w 0x218c3e581f388f2 0x2ad452e86390f3e 0x169c4718f9b0cfa 0x2bc52a854921ee) (w 0x87e2e08bf9261a 0x287c7cd892514b9 0x1ff42a481b50b4e 0x87c051930d015e)) (q (w 0x279c4e682170a9e 0x6660cc8a1714a6 0xb943a7851d0d85 0x20c430d85351022) (w 0x152439385a7128e 0x7043d9809d261a 0x355c0ff421f8eea 0x6620ffc6570cfa))) (q (q (w 0x66604680110c1a 0x1e7a113c4b1043d 0x1f2c52b425188f2 0x18e4100825102a2) (w 0x15242d3867d0d0e 0x2742e0930d015e 0x296c4bb88631002 0x7fc52e8a53044e)) (q (w 0x542113c21b14a6 0x89c0cc425188f2 0x2964008860d011a 0x23655a8d2a8023) (w 0x16e4952878f031d 0x1a042d392e4831f 0x1dd498741998806 0x90440b422796fa)))) (q (q (q (w 0x294c2f689cc84cb 0x1ff2143c0111462 0x11ea150c0a307da 0x382c4eb42a5886a) (w 0xa1e1438a6b0583 0x9e04a80271451 0x228c647877b04b1 0x45c231816907fa)) (q (w 0x1b0c8858e4709ae 0x468c345854b0e6a 0xf5c19d88e30a32 0x287c0ee806924be) (w 0x1f2c21b861104aa 0x279c52a82730db6 0x2fe40ff8a5d142e 0x82c28b89b50402))) (q (q (w 0x19644fc893b0542 0x296c4e6854f0cfa 0x1a1c11e80110a8a 0x4c3405785490b4e) (w 0x28c43068a59050e 0x21c84340af8022 0x2962139c17d02ee 0x18451842878436)) (q (w 0x440578a5905bf 0x2be04584da8023 0xb9e21587af1f3d 0x4640eb833f0195) (w 0x60c03580a102d2 0x1e840278fce80d7 0x1522027c05125aa 0x3f42050cabb031e)))))) (q (q (q (q (q (w 0x3a0a065c7e90cb2 0xcdc86e41199576 0xc14183804501aa 0xd7426e848f2216) (w 0x324206ac5b1048a 0x3404582d91bbe 0x32403541d78156 0x229444581af0362)) (q (w 0x497c47488eb112a 0x3f4038825500d2 0x18ac206406b886e 0x418c7298f2c8193) (w 0x188498b41af8eea 0x8a42ae41b195b6 0x13e02781fc848b 0x5ba174c36d0625))) (q (q (w 0x404c027416f8d52 0x1fa40a492a5045e 0x13e80a805103b6 0xdb407c81011625) (w 0x23e4446860101f3 0x23bc10389970516 0x10a423989251a22 0x4063d787d306da)) (q (w 0x2ca075c3d901d5 0x48fc5f940b38e82 0xd6c3b142f58522 0xa44092874f0e56) (w 0x2ac04983d90e0e 0xc163f487d90286 0x2334846808900e5 0x1e7478940738e02)))) (q (q (q (w 0x1f940a48ef50c06 0x3eec00643078a0a 0x192186d05912e6 0xc3e0bd8177020a) (w 0x4f484380650d65 0x14043b94315861e 0xa147a8431f8b2e 0x18ac0cc43278fa6)) (q (w 0x196476480a08653 0x165c73640a18286 0xcb637a85431a52 0x230a19bc1b505e5) (w 0x287a19fc65908ce 0x38d45b54353814e 0x78c4cb8d1086bb 0x78e23987cf0856))) (q (q (w 0x1e021aec22f06b9 0x84c193435f8852 0xda60489266864f 0x1c644ab88050c7d) (w 0x28c21bdcc4507a6 0xb62150ca590542 0x29721d7c2d126a2 0x277c52a87b105da)) (q (w 0x26dc19d80d485db 0x80c21b806b00d2 0x460c4fc8f7113ce 0x295450f83d70196) (w 0x151452d820b00e2 0x27345fc82ed14a6 0xa8452c8011017a 0x132c591406b9462))))) (q (q (q (q (w 0x195c1c0879307c6 0x296405e8a53013a 0x9c2035ca3100d6 0x2ad40518a53019e) (w 0x10ac3d78d11131e 0x7c4065ca5b14ba 0x106443e40cf817a 0x7642a48479128e)) (q (w 0x102498689b713f2 0x7664f3925b25fe 0x222c11888b513f1 0x23ac2b58cad136e) (w 0x138c19e8343068e 0x77403490f7236e 0x69421480fd043e 0x295c52a825503b2))) (q (q (w 0x294c20b8f650d9e 0x2fe4258809d00e2 0x1a652087b3019e 0x294c4db905d13f1) (w 0x265c48684bf1f2a 0x1ebc21588631a22 0x2f452e806914b6 0x1ac0088a59019e)) (q (w 0x21bc1244069939a 0x88452d89f90856 0x1be452940cf86da 0x159418541d98146) (w 0x1c2a482790c52 0x16a43a887450eae 0x2ac467187991542 0x4b741f98df7076e)))) (q (q (q (w 0x1be41c083e30fee 0x294c20b81ff0cae 0x27405e92c303b2 0x1a403584b10fb6) (w 0x212c52c406994b2 0x296a035c0690a2e 0xb9c52e41d996de 0x7fe5b78a5b0442)) (q (w 0x61c10fc52d14b5 0x32c5b781ff143e 0x1dfc3bb40cb96de 0xe2c4bd82b10566) (w 0xd0c09c8f71174a 0x2db425f84c3136e 0x11dc48688a7111a 0x2efc3e58997131e))) (q (q (w 0x21bc52e8d111002 0x32c0ec87af0856 0x287c04e8a570442 0x4e65b7821f03fe) (w 0x265c4868f9513f1 0x10ac3d788631a22 0x1e2c1f990a714ba 0x296c52993111616)) (q (w 0x4403580cb0272 0x1a428b820b16de 0x2ba065c9cd14b2 0x22ec1f9800d06b6) (w 0x176c746827b09e2 0x1f6c04e83eb0cd6 0x1c2c3fe85170416 0x2be79e878b0f0e))))))) (q (q (q (q (q (q (w 0x97a067c7d3019d 0x432c1f785d108ce 0x311411f89050a62 0x10ac4378a550daa) (w 0x19842a485a314b6 0x287c0da8e0704f6 0x1ac1108a57019e 0x2dbc3ed809d0022)) (q (w 0x1ff43c68787236a 0x3cf43c58d910e16 0x296403480cb015e 0xd94303836880d7) (w 0xfcc02684a70122 0x3ee45588857048e 0xb0c2d586571f26 0x1ff428b820b0fb6))) (q (q (w 0x1e2c6c887870e16 0x294a026c0af1e7a 0x1a4065804d00d6 0x2f62026c9cd14b2) (w 0x2952034c8c90ef2 0x1dec465895b0a36 0x239c47888f5168e 0x2be16d8a7a80d7)) (q (w 0x3d9c37f847300d5 0x1ecc59289df143e 0x218c0f1835280d7 0xb7c0358a5b0f5e) (w 0x1eea035ca5d0436 0xdb4238886f0426 0x289c53d8a0114e2 0x29d442f8c4e8197)))) (q (q (q (w 0x33e3e98285140a 0x1cd452a8bef0d8d 0x1564316902f0706 0x4b6c40681c10a92) (w 0x6ec96187db0f66 0x119c4644139813a 0x19ac6bd83e309ee 0x10ac437837a830f)) (q (w 0x1b541ab8187019e 0x29543d8868b04aa 0x18404e836d0272 0x1ac10d92c305be) (w 0x144a09cca1f13be 0x1f6c0a48b250f16 0x1ecc2fd8a52830f 0x254494f8a40836b))) (q (q (w 0x1a2c93f88e91eb2 0x1ebc215828906a6 0x28c44ef81b514b6 0x1ac10d81870272) (w 0x218c0f1413980c2 0xc9c4fc41878f5e 0x1522067c0cf10de 0x16bc330853b047e)) (q (w 0x119c4d88857011e 0x84c48284bd1892 0x10ac43786d5188a 0x33c5158a2513e6) (w 0x5b455840cb8196 0x28c40658a531f26 0x1e1c3c58d911566 0x3cf4961821b07ba))))) (q (q (q (q (w 0x2dbc385806b1616 0x1f6c02680610272 0x460088a59013a 0x1a3414c86990d89) (w 0x34446b48824809b 0xd02030c8631002 0x220446a90cf0e72 0x16e02d806310f6)) (q (w 0x13e436d828500d1 0x6a44d5406386da 0x1f9c3768299078a 0x4ec032406987b2) (w 0x32e24082ca80d7 0x33e1ea836701a9 0x34aa01dc2070075 0x35643184bb160a))) (q (q (w 0x448c8088b7904a5 0x4e60a083d5091e 0x27320b6c2191249 0x1f7419b41a985be) (w 0x6ee2cc8548836b 0x1fe045807f0019 0x29720e0c3531399 0x2942070ca5501c2)) (q (w 0x78e2f381d98022 0x309a0ffc1b30a71 0x76210fceb90f2e 0x15c8b1422199a2) (w 0x41244f3405785a6 0xdb47a584410832 0x85c92d8686847f 0x16ac239823f0402)))) (q (q (q (w 0x383c3c78a4114ba 0x4452d82dd1ed2 0x2748e782a10146 0x179c093822114b2) (w 0x113c4fc423f83b2 0x9264a18d5d08ce 0x3fa47fa852900ad 0x93419d8eff0ece)) (q (w 0x2d1c4818be10972 0x3a5423888f1152e 0x9242a791d513f2 0x1f5c74792c30f0e) (w 0x28c00886b914ba 0xdb452c809d239e 0x8fc21587af024e 0x179c52085ab0542))) (q (q (w 0x43ba02bc22103b2 0x30344f389f90cba 0x85c1068f030d0e 0x29042d580570402) (w 0x88415081d90bce 0x29640518931143e 0x28e2f181d880af 0x78c10583f32591)) (q (w 0x82e02b815f14b2 0x294a110c3b912f5 0x179c425423f8a8a 0x94e0ec824994b2) (w 0x497c4fc8caf13cd 0x954215844d209e 0x3da42548a5514b6 0x30d452985ab1e0e)))))) (q (q (q (q (q (w 0x15c0ec809d1482 0x20f452c820b0fba 0x28e0f182530146 0x42ea0f1c20313c5) (w 0x233c44690bf1d9e 0x1e1c61a8e8e8407 0x207479f425f9f8a 0x47c2da8371097a)) (q (w 0x19c760891110ea 0x3ac412c81690e2e 0x254445289050f06 0x23a44758b471196) (w 0x8343e881dd070e 0x1a2c36a82550f62 0x49b40ec40678856 0x1dec9148968823f))) (q (q (w 0x3cf43d285ab013a 0x277c07086d504aa 0x334452d842b00ae 0x47c3858e0f0022) (w 0x296405181d914ba 0x254c19041dd84a6 0xadc19d82031dfe 0x59c0ee88c70576)) (q (w 0x10ac091806701fe 0x27e43d282550daa 0x3cf470780e114b6 0x297412f811f0e16) (w 0x94c2f38cd113be 0x76402b820b0146 0x2bc53e405794b2 0x3d0a033ca59013a)))) (q (q (q (w 0x212456089b70e6a 0x240c4d28185051e 0x2a5c47c87ff0f66 0x120c5dd8bd914b6) (w 0x2974704863d08e6 0xa141b6801114a2 0x27452b80570382 0x348c17d40a394b2)) (q (w 0x23bc43180630c1a 0x10ac1b687af08e6 0x4b0c52e4063850a 0x6a429f806314aa) (w 0x27452b87d10382 0x273410d801114a2 0x2f62031ca5900ae 0x218c400860d1ef2))) (q (q (w 0x2be1b68473030e 0x1a04328930b2429 0x8e465490f10472 0x15c0d48a58823f) (w 0x59e02b89cc8247 0x30d40514185850e 0x6140918a591482 0x28e0088a510bbe)) (q (w 0x296c50f810d14ad 0x28c52980a7013a 0x18c086ca5902ce 0x2ba031c0a314a6) (w 0xa1452e8a410b56 0x28c529818500ce 0x48c086881b00c6 0x18e02b8a590382))))) (q (q (q (q (w 0x19e298841d0a29 0x296461a8e0f14b5 0x4452885df00c6 0x28742e38a468147) (w 0x59c053821b2586 0x4452885df13be 0x28c2158a5900c6 0x171c52a40a78246)) (q (w 0x10ac0538b0b1772 0x15c52889df0146 0x86c96181230022 0x28e52c806302ce) (w 0x29544f384290b8d 0x4b0c0918a5113be 0x28c529811f0436 0x29640b380630022))) (q (q (w 0x4652c80570382 0x1eac00481610715 0x1f9c02640578022 0x18e5438010809b) (w 0x44639811b0379 0x74c20240a391f2 0x108c1b78da108fe 0x25f455a89890012)) (q (w 0x29e40080110f86 0x1ada057c54514b5 0xe2a021c6b50086 0x443d580090c16) (w 0x14c5438a6e821b 0x14c516411b8022 0x48e0fa840c823f 0x42ca0b0c0531505)))) (q (q (q (w 0x59e00884350e32 0x28fa0c2c053140d 0x14c537418780a6 0x10049088056837b) (w 0xdb430484730f12 0x15e07b80ff0022 0x3de21a82f10219 0xcd2086c6bb0021)) (q (w 0x1fbc5c2898905de 0x74e00887ab0012 0x58a0ecc3970019 0x36fa0b1c0110f56) (w 0x109c00887ab1046 0x7d62f2801083bb 0x18045f084010bb9 0x1eac2398c7307ce))) (q (q (w 0x30a2101c42b0022 0x46dc2e6420b8e6a 0x315c39087b9226e 0x86e917868d0dd6) (w 0xe2a129c46d1315 0x443d5836f0842 0x97e0578a5284b3 0x97a138c05314ed)) (q (w 0x175213cc0110bde 0x287c4fc850502aa 0x294c4598a410f3e 0x1d0c223427b8bde) (w 0x91a0c4c9470312 0x1a1c0c48b31029a 0x39b47f4809100fe 0x16ac38192fb262e)))))))) (q (q (q (q (q (q (q (w 0x294c376850d0a0a 0x22cc25880110bde 0x14c52e41898022 0x295c0c48a5a850f) (w 0x26a450f418984f2 0x18e4720428994aa 0x11cc5f586fb04fa 0x262447c80110012)) (q (w 0x42150c97d156a 0x17bc00842b18a1a 0x22342ab80a28567 0x26241b680110f56) (w 0x1b7c10d8a548147 0x28c3f785ef14a6 0x1f243d5800904f2 0x29740c48a570022))) (q (q (w 0x6ea051c01100a6 0x496c98441bb8b4a 0x2b744f38a53136e 0x11e40088009254e) (w 0x29541638efa856f 0x1fbc36786df105a 0x287c15b890716c2 0xac4282909d04f6)) (q (w 0x17bc529827914ae 0x4343d580090f86 0x28c2e081890022 0x296c008805314ba) (w 0xd42051c0111166 0x2439c8281023a 0x5a208ec6d90f8a 0x220c420805b026e)))) (q (q (q (w 0x133486783490086 0x12f43be877f06e2 0x1dac0cd82591a7e 0x10a410b8627134e) (w 0x2234453890d01fa 0x25f455a8b6d1312 0x243e287ab0fde 0x1de49a9405b8022)) (q (w 0x11cc5e488a91092 0x294c92d8b1c826f 0x10648a988810b6e 0x3e2c3048d790802) (w 0x26141b6847300ae 0x262444688f9121a 0x1eac3f7897d16da 0x44004825f0f8a))) (q (q (w 0x400c39b84fe80af 0x22fc46c891d0086 0x44647ca404391a2 0x279c52a824513f2) (w 0x2434529925b1482 0x1f143d587ef1312 0x170402d80110012 0x1c7c1dd418984be)) (q (w 0x4c342a4854b09ce 0x4529925b0eea 0x236c021891512ce 0x22340b1890111b2) (w 0x25f42e08b6d1312 0x97c3e287ab0fde 0x634580110012 0x24548aa8fb70d2d))))) (q (q (q (q (w 0x443d59153070a 0x9144fc40438d16 0x43492d8f711482 0x3fc0218f9514a6) (w 0x262448681890002 0x1eac3f7897f0ef6 0x15c00880090f8a 0xacc12f85c100b6)) (q (w 0x2502000c10d0146 0x15bc74b864d1226 0x32743bc88070d6a 0x133423b88451092) (w 0x25f455a8b6d0e72 0x1f1400487ab0fde 0x170400080438022 0x28c08682b304be))) (q (q (w 0x445980108003 0x29940608b728003 0x295450f85ab035e 0x85c0f58a531482) (w 0x1ab43d580090852 0x20f408682b304be 0x4400086d10d9e 0x30c202bc0fd0146)) (q (w 0x279c52a81af069e 0xacc52980571482 0x436886cf021a 0x291a000c0a30022) (w 0x22ca02bc9e50192 0x1dda000c0110002 0x1dac896877f00be 0x229c07e8429042e)))) (q (q (q (w 0x25f45b68989111a 0x243d586d90fde 0x279a02dc0110f8a 0x496c15b89f9048a) (w 0x16c4868a531482 0x2db455a811d1312 0x1eac36c87ef12fa 0x97c00887c50012)) (q (w 0xacc00080111166 0x42000c10d0146 0x6000805f850e 0x1ce41408d251085) (w 0x60008a5a8147 0x27c2060c053149d 0x223407b40c980a6 0x3de4bf8a9b1312))) (q (q (w 0x27e207fc82d02a5 0x54e518811d882a 0x3fc4fc41639166 0x3fe84e85050f3e) (w 0x4452981631481 0x28720c4c2b3021a 0x42122ca2f003a 0x1c5c6e542598bd2)) (q (w 0xd8c3b342798aa2 0x34ac39a8a310503 0x12145d688f9134a 0x2ac00887c30012) (w 0x7451842b18b56 0x290415882b7943e 0x4008810d14a6 0x4414381890566)))))) (q (q (q (q (q (w 0x191432580608313 0x24140a880619536 0x241068f9508f2 0x1f0c07e842b0f56) (w 0x462158c8010022 0x1fa411481551d92 0x29443cf89f9143e 0x44114c0b713ce)) (q (w 0x62412c82b101fa 0x43452080010566 0xacc5298011050e 0x12d403089048577) (w 0x443d580091f2a 0x8a452040618856 0x340a161c01100c2 0x2a6c1c384d50d26))) (q (q (w 0x15543228ab5168e 0x66c95a8903120a 0x3e542c58479096a 0x1f0c21587ab0012) (w 0xb2e10b88010022 0x4642d084eb018d 0x2bf40aa807f001a 0x1e7c4fc87e903b6)) (q (w 0x85c0f58a1f14a2 0x4421580090f56 0x96415982c30596 0x40c482bb021a) (w 0xacc529810d1482 0x2af415b407f80be 0x1b64021805a818f 0x19d4008827b14ae)))) (q (q (q (w 0x3f410b81eb0596 0x10ac00887ab0012 0x8a415880608087 0x10e33a80110086) (w 0x10c518811d14a1 0x10c00880c700b7 0x402d807e80c3 0x10c15b405b821a)) (q (w 0x488419140c78022 0x28c44f3823d018e 0x4402180610012 0x1b7c0b28a388087) (w 0x10c02d40618db2 0x1434000807f021a 0x600880c50022 0x1f0c3d5842b0441))) (q (q (w 0x3dc0ef40438022 0x25fc00887ab0012 0x202dc989111a 0x273402f80110bd2) (w 0xaf446692e48003 0x46203fc0ab0122 0x7da048c1550fd2 0x4da063c18b029a)) (q (w 0x443e1800903ba 0x363c4798be881ef 0x375c812873504fa 0x121400887c30012) (w 0x436195874e81fb 0x3ac52186dd14bd 0x264a08ec0010022 0x16f44d58a532416))))) (q (q (q (q (w 0x1f9c14c811d0126 0x295c00083d90d9e 0x5147888510823b 0x294c09bc0691326) (w 0x1344d481590b06 0x295c0a6c0010fce 0x1c0c529411d823a 0x404986cf14a2)) (q (w 0x5961b2902682b3 0x2a6c200821501bd 0x26944ce88f9111a 0x4f42fa86391522) (w 0x24032808701b6 0x1f241b680010f56 0x354a06dc8010022 0x37e52b801102b2))) (q (q (w 0x56600081bf14a1 0x5640c4c8930021 0x4adc26f41df81be 0x85685b836309de) (w 0x8bc84d806502e9 0x36a110c0010286 0x11cc215800100f6 0x83c08186b881b7)) (q (w 0x57c4fc89b702da 0x34c06d81650002 0xe2c5f080f30442 0x1eac215847317da) (w 0x441b680010fca 0x36e156821481a7 0x36c84980d31461 0x4402987e50696)))) (q (q (q (w 0x287c52e80d38002 0x1a3434886cf245e 0x564529801100a6 0x40e08e81df01be) (w 0x294c08ec12314b5 0x295c06f81590206 0x4140c981c881bf 0x1bb404987028207)) (q (w 0x3ac2bf8a1e8247 0x287a0acc0110002 0x1daa0b2c00101d6 0x40af819b01f2) (w 0x11cc200836d111a 0x1eac3f7898911f2 0x2e4a0b6c0110012 0x64e4a390630832))) (q (q (w 0x4a942a481df94b6 0x31cc15081170a16 0x1bb43f2815902ca 0x1fbc4c488f9121a) (w 0x3ac84980090f56 0x59600880530002 0x313c20083e10975 0x96c1108a071a9a)) (q (w 0x18045f080f30006 0x424c3d580090856 0x441b6917300a6 0x106419d932c8007) (w 0x169c4a390630d0e 0x1dd40598549236e 0x9c408f800302c2 0x243447c888d02ca))))))) (q (q (q (q (q (q (w 0x1eac00487ef1312 0x3ac84986ed01be 0xe00880530002 0xd8c06d8b9509bd) (w 0x3ac00880530592 0x206c51880db8002 0x295c5288003015e 0x21c5e3400394a6)) (q (w 0x41ec830f1326 0x856156831482cb 0x1eac00481590fdd 0x34a0acc0110f86) (w 0x1a643488a1b245e 0x36c3468001037e 0x6fc08e881b02b2 0xc06f8001029a))) (q (q (w 0x14c52b8a5d14a2 0x85400040038022 0xe0018a5281a7 0x26dc9668c911aa5) (w 0x4ac19d83651bbe 0x4ec04389f912c6 0x1a44c98141028a 0x287c37683d90532)) (q (w 0x440008a530f56 0x1a4035837281b7 0x287c51886ed0532 0x34e2034c00101b6) (w 0x351c0798693121e 0x1fbc7c58be1045e 0x15fc2158bed13f2 0x243f58801183a)))) (q (q (q (w 0xe943e380010f56 0x1ae23984b10022 0x6cc0e3822f13f1 0x24c2d58d1906f2) (w 0x1ac52d81091482 0x452980090fd6 0x1ae37680110006 0x1ac51881811a8d)) (q (w 0x4529806914aa 0x4414380110006 0x160c09b800080d3 0x1a4450f8289009a) (w 0x279c0e389f8809b 0x40048239045e 0x6cc68c406b8022 0x13403586990126))) (q (q (w 0x452985c100d2 0x440018d470006 0x32c04382d881b7 0xab41b183591a3e) (w 0x28c460e89f90302 0x297402680db04be 0x1704034869900a6 0x44001800114a6)) (q (w 0x24074404d94ae 0x1a600887c9009a 0x1eac1c485dd0715 0x32e000815f0022) (w 0x240c01f8a9701f1 0xd7c2208bbd03d6 0x2410e842923c6 0xdb4000815f0f56))))) (q (q (q (q (w 0xfe23980110f92 0x34a06dc5e10021 0x19d454540df846e 0x44356804d01d3) (w 0x10640e689e681f3 0x27e4518803923c6 0x36bc0a18e110c0a 0xc7c71785b915ea)) (q (w 0x39b471980530cea 0x24c73280291686 0x428286f7037e 0x13407c8a870de2) (w 0xa602f80110d5a 0x1bdc732802f1189 0x6fc04986f10a0a 0xa415680f9150e))) (q (q (w 0x44356804d0002 0x50c3ec80c28053 0x3e60c08a528187 0x191c32181ad0b25) (w 0x3b348648d2d0aaa 0x443d58009098a 0x3e208ec4730856 0x351c008413781b6)) (q (w 0xa40418a5c8277 0x1abc5e440838022 0x238c54b8ab51776 0x2e6469c80f30c02) (w 0x1b446488a5509da 0x307408e806b0d9e 0x294c50f8a3106da 0x1fac40080db009a)))) (q (q (q (w 0x24c01484d30012 0x4404180010276 0x51688f89e6809b 0x45c69c80f30ed6) (w 0x262447c888d18e6 0x1eac00487eb0fde 0x294c035800106da 0x536518801101b6)) (q (w 0x16ac6488b8b0ee5 0x294c035814d0d9e 0x296c50f8a3101b6 0x4401484d3009a) (w 0x20c000813b0126 0x4ec09b8000809b 0x5e2026c04d00d7 0x29540798f111326))) (q (q (w 0x81c32486d122d2 0x27e4214819b08f2 0x24c06c8e0113ce 0x28c406d8a530276) (w 0x443d5800914ae 0x402683d90052 0x136528806b0106 0x15040538f0511b5)) (q (w 0x1eac00484791a86 0x243421580111002 0x43244bf8a9b1312 0x10ac413855508f2) (w 0x244008ea30f56 0x1ae4bf8a9b0022 0x455452a8ac12189 0x6c1698e17049a)))))) (q (q (q (q (q (w 0x4bc20c80ab063e 0x4a452d89e70676 0x190410980390ec2 0x1dec45b80691ec6) (w 0x17040b6809312fe 0x1004446890d03ba 0x3acc5f5827d16e2 0x262447c8c73022e)) (q (w 0x1fbc4be8ab508e6 0xa4029854d0f56 0x40088a870012 0x152c647401b809a) (w 0x2f9420d87d90a92 0x44f380cb13f2 0x2db44c2831901ee 0x5b41b68a870a2e))) (q (q (w 0x223448681dd0b82 0x262447c840118e6 0x25f455a847316e2 0x14c2a687ab0fde) (w 0x440048029009a 0xa400d8a5b14ae 0x440298a5d143e 0x57c1018a1e8037)) (q (w 0x6c52e80698002 0x2a6c4c4888d11f2 0x15343d587ef12fe 0x44004802900a6) (w 0x414595401b9462 0x16ac69c92b30ee6 0x1fac00089ef0472 0x2041c04d0022)))) (q (q (q (w 0xca452d40a7a23e 0x452989e70472 0x15342e0816d0036 0x44014804d00a6) (w 0x36e0a28a5281b3 0x18ac11c81991445 0x288c008819b13c2 0xd7207bc001009a)) (q (w 0x4de4f9812f8eea 0x3645158a2301ee 0x6e026801b0002 0x14ec336855f0745) (w 0x24c2d580ab063e 0x6e00d8a3081b3 0x3de31582390331 0x44029801b14b9))) (q (q (w 0x223447c80688037 0x1fbc4bf8a9b1312 0xa4029854d0f56 0x6c51880110012) (w 0x6e008805314ba 0x233418f92050a91 0x279c52a8ac10f72 0x134000809314b6)) (q (w 0x1a603180110da2 0xa401c841914ae 0x29545f288dc8073 0x24c4fc8a5b13ce) (w 0x4400086d100c6 0x1342e0803f0072 0x4145958b428277 0x1f649598d390a92))))) (q (q (q (q (w 0x8945f28a870126 0x29ec50089ed0286 0x401f80390276 0x1342e080290fd6) (w 0xe600d86cf0022 0x494c041813d1051 0x4400d802914da 0x1dca041c001009a)) (q (w 0x16ac46687751ca6 0x20c52980a713d6 0x6c00186d10126 0xe402685c10022) (w 0x15c52240838002 0x1b5c3688083149a 0x1342e080390006 0x17ca02bc0110036))) (q (q (w 0x4a40f5801710f2 0x22441038bff0516 0x2402b84290aa6 0x1534000815f0f56) (w 0x11cc1b6802900a6 0x170401c80030dae 0x5e008801b009a 0x17044fc879f2281)) (q (w 0x15e026800114a6 0x2934522812f13ed 0xc36b801700ae 0x170400080110072) (w 0x28c450f801b009a 0x34ac4cc80ca802f 0x2414586af078e 0x11cc1b6842b0022)))) (q (q (q (w 0x1704108803f14ae 0xa402680530a9a 0xe600b801b0022 0x2954107807f136d) (w 0x44004822313ce 0x294c026800102be 0x170400880030da2 0xc36b8a41009a)) (q (w 0xfe02685c10022 0x154c48186af0119 0x1534004803f15ba 0x10ac008802900a6) (w 0x1342e0800308e6 0x27e405089e6807f 0x294c000804d16ba 0x1574306810080af))) (q (q (w 0x294c02b89f9045e 0x1704001800102be 0x1b5c01f8a41009a 0x1342e080390006) (w 0x287c00b801b0022 0x440298a5d1462 0x121416a8be8802f 0x1fbc4c488f9055a)) (q (w 0xa4029854d0f56 0x404980110012 0x2c1c06989da8037 0x415680931596) (w 0x6c4fc4039809a 0x415680931596 0x4400b8a87009a 0x3dac0d38068807f))))))))) (q (q (q (q (q (q (q (q (w 0x2f8410081170832 0x3cc5a3817d02f2 0x9345f48ae911e2 0xd8c16b82d904fa) (w 0xa4029854d0f56 0x1b3c1b68011055a 0x190424280010126 0x13406f800080af)) (q (w 0xa402b8a5680d3 0x133c8fe82d680af 0x2814915872106c6 0xa40498acb00ae) (w 0xab4008804d00a6 0xfc54386cf0002 0x2a1a01fc0170022 0x2ad43658a990072))) (q (q (w 0x444bf897d1536 0x2fdc13e86f28073 0x1b3c1b68001055a 0x2401c87ab0fde) (w 0x4401480530a9a 0xab40498acb13f2 0xfc543804d0002 0xe602f8011002e)) (q (w 0x6c565818113f9 0x13400082ad0126 0xfe258825e8037 0x3fec21b806913cd) (w 0xeb4200864b0252 0x2a6c44684852132 0x262447c836d12fe 0x200400487ab0fde)))) (q (q (q (w 0x4401480530a9a 0x7c072811480af 0x50c32c8ac900a2 0x276c4f48b6b0eb6) (w 0x2b5c156804d0052 0x9ca028c0690002 0x44028929901e6 0x456b82ad009a)) (q (w 0x223400d803f00ae 0x1eac00487ef1312 0x4401480530a9a 0xfe07c80008037) (w 0xc00d86d71481 0xfc02685c10022 0x44029803914ba 0x28c200bca1f002e))) (q (q (w 0xc1200dc9e723c6 0xe63f480c30b46 0x44014805313f2 0x6c02680170002) (w 0x350c20c89468037 0x27a44f189ef0232 0x5243f480110f56 0x6c04983170402)) (q (w 0x402680170e9a 0x1460cd8010807f 0x28d495280d91469 0x14c014803f00a2) (w 0x6c3f481490022 0x13400080170e9a 0x443d58d42807f 0x80401f809f1462))))) (q (q (q (q (w 0x5c3a68093062e 0xdaa01fc04d0002 0x119c4c483c3111a 0x28342148d2d0fde) (w 0x1d3400d803f16ba 0xc5c0bc820101e6 0x15343d580090126 0xf64008802900a6)) (q (w 0x400b81490fd2 0x31c4087401b809a 0xa5c40a82cf1356 0x25bc0858fed0676) (w 0x8041628b5b02f2 0xa402987ab02ca 0x5243f483d90022 0x18c0268001002e))) (q (q (w 0x1ba01fc1d10036 0x1444f340578c76 0xa4761806480d3 0x400b81490fd2) (w 0x1a4518406f809a 0x2644696403f807e 0xc5c0bc820101e6 0x14c2a687ab0012)) (q (w 0x5243f483d90052 0x440268001002e 0x6c0318a5280ff 0x1fbc599807e8107) (w 0xc5c5068b5d0852 0x1eac004808300de 0x4401480530a9a 0x400b814907b2)))) (q (q (q (w 0xfc00d8063009a 0xfe11c81648037 0x443a68063037a 0x20e00b804d0002) (w 0x41bf806500fd 0x1fbc4c4888d002e 0xa4029854d0f56 0x19621480110012)) (q (w 0x8640de82651381 0xf0c2338d2d1f7e 0x20c064842900ca 0x61c3f78989121a) (w 0x15343d580090036 0xf64008802900a6 0x400b81490fd2 0xfc522401b809a))) (q (q (w 0x1d3403180030dae 0x1342e080010022 0x4ba201fc01b002e 0x317c02bc05702de) (w 0x233418f83650b5e 0x279c12591e3155a 0xfc014801103a2 0x18c04989ab062e)) (q (w 0x1fa4000814907b2 0x5c00d86cf009a 0x16bc284805680cb 0x317c125922b06ca) (w 0x14c014831f0072 0x26ac18b803f0022 0x40a483d90126 0x6c367804d0fd2)))))) (q (q (q (q (q (w 0x294c0318065002e 0xa445c38b888073 0x16ac4d58b430a76 0x14c01480930232) (w 0x40a486cf07b2 0x4402680170fd2 0x19d400186d71482 0x1342e080110072)) (q (w 0x440298a5d0036 0x1c1c17a82d88007 0x24c3f483630156 0xa4029814907b2) (w 0x13400b80010022 0x294c0088a870006 0xc5c049806e8037 0x5c02680010486))) (q (q (w 0x1e8a001c01b0006 0x27b200bc68f0f7e 0xc4f089e304d6 0x28c414789b68037) (w 0xe611a8029943e 0x1fac154800102f6 0x28c201fc0030022 0x6c026ca1f06be)) (q (w 0x262447c890d007e 0x1eac02990930fde 0x32202bc0110012 0x143b58185044a) (w 0x47c0c3836d03a6 0x17040af805714fa 0x424c3f78989111a 0x5ec00487ab00a6)))) (q (q (q (w 0x1fac154817901e6 0x15e00080030022 0x3f5429981bb0051 0xaa40bc803f022a) (w 0x416400180110fd6 0x457a85b90a0a 0x93462b8160807f 0xba458d860104e2)) (q (w 0x15c01f811f030e 0xaa4000817901e6 0x2624446890d0fd6 0x1eac02990930fde) (w 0xfe00880090006 0xaa400080391895 0x243400180110fd6 0x1344f340399312))) (q (q (w 0xe64c4890d0072 0x61c026c2a70309 0x340078039023e 0xfc09e81470286) (w 0x424c3f789890002 0x2400187ab00a6 0x243401440398022 0x14c84987ef1312)) (q (w 0x4400480030f56 0xfe0008039011e 0x47c0c384331381 0x3482c803f14fa) (w 0x164047808900fa 0x262446780010072 0x1eac02990930fde 0x294c00880090006))))) (q (q (q (q (w 0xd1201cca5300c6 0x4a9c4db403f8af6 0xc004805788f2 0x27e2032c9f90022) (w 0x194073806f80d2 0x262448680010292 0x243d587c30fde 0xfa032c0390022)) (q (w 0x1754301807d1fb2 0x4140858b2b001a 0x1bc00880530002 0x40a487e900ca) (w 0x52c006403f8072 0x52411292b3084a 0x26dc86f89e680cb 0x238400180110012))) (q (q (w 0x1f0c0a48f3900ca 0x20e2032c0010022 0xfdc52d84471c2e 0x156c021878b0f42) (w 0xcc03e8e07128a 0x4140858fed1656 0x1fa406187d90292 0xc07991150002)) (q (w 0x43dc0398a5480df 0x2624446800113ce 0xc3d587c30fde 0x4402980110012) (w 0x296c0408a5480ff 0x22344f386cb21ee 0x1fbc4bf8a9b1312 0x2400187ab0f86)))) (q (q (q (w 0x1fa040c02d0022 0x30c03280f300de 0xe43f48001007e 0x2ad44c4888d121a) (w 0x1eac3e187ef12fa 0xc1a01fc0110012 0x1fe000801100a6 0x3cc03780810229)) (q (w 0x3bd43ce807f00ca 0x401c803f20b2 0x2ad44c4888d121a 0x1eac3e187ef12fa) (w 0x18c51880110012 0x2419e8c388073 0x294a01fc0110006 0x12aa01cc05f0072))) (q (q (w 0xf141e18811053a 0x25ea032c2331072 0x445400887ab007e 0xd1c966406f8006) (w 0x463982bf13e6 0x4400187ab0fd6 0x1fc026811e80ff 0x50c47c800d001e)) (q (w 0x3b944c48117027a 0x424c15487ef02ee 0xc3d580090fd6 0x8e40d2801100a6) (w 0x1522007c0010072 0x411c859d051a 0x159c3c58e18809b 0x15242ec82e105c6))))))) (q (q (q (q (q (q (w 0x3e842c7804b2436 0x72402680990016 0x296c3158f31039e 0x4a9400184190856) (w 0x136000823902ea 0x440c8073002d 0x447c00180110fd6 0x41641bf85bb0322)) (q (w 0x46403e92b3001a 0x8e40ba92a500a6 0x1fa400081490022 0x26da00bc039001e) (w 0x1ac52d862b1e82 0x1344fc803f245a 0x26244868239002e 0xc3d587c30fde))) (q (q (w 0x40a480110012 0x5e01c800f0fd2 0x10ac798862b14b5 0xfe00082390832) (w 0x2dac6038ec50cfd 0x4342026c6590002 0x344436089bf08ce 0x24026860d0c52)) (q (w 0x8e400880030f56 0x2dac0a487e9254a 0x170c01f84090002 0x196402581db001a) (w 0x243454d801716d6 0x1f0c3f7898912fe 0x5d400887ab0012 0xe411c800f0292)))) (q (q (q (w 0x26fa007c05f0002 0x245158a0516c6 0x337400180110f56 0x1d484b864f0a92) (w 0x8e43f582a902f6 0x1bc20c81471f42 0x445400680330086 0x22344be8ab5121a)) (q (w 0x1eac3e187ef1312 0x42c00880090006 0x3c0798001020a 0xdf47e740178072) (w 0x317c1b0840f0346 0x2b406880450396 0x11e495389bf2146 0x440018009140a))) (q (q (w 0x4a942a486290472 0x47d081470fd2 0x4a940b8854919ba 0x106400b87e91042) (w 0x2ad488a804300de 0x26244be890d111a 0x1eac00487c30fde 0x3cc11c80110006)) (q (w 0x51c01c8fa10066 0x3c082810b001a 0x5e00882870002 0x63c2a486290099) (w 0x347d08147002e 0x8e400781050216 0x1a4007c0010072 0x4400481b6802f))))) (q (q (q (q (w 0x5c4fc403f8006 0x5e008805314ba 0x42dc00d816d143d 0x3c2e087eb0552) (w 0x23e40008039002e 0x1eac3e187ef1312 0x6e00880090006 0x1343068d1114b5)) (q (w 0x25dc00d87e9254a 0x5c1178143001e 0x25fc54d80010072 0x243d587c30fde) (w 0x470c77340438022 0x7dc02781a1268e 0x5d42c7921f1db6 0x4a940ed822f0006))) (q (q (w 0x16243d081430fd2 0x2b52022c0010cb2 0x6840fe8df10b0a 0x46da026c1db03ee) (w 0xf2c85181c3017e 0x320408a801f009a 0x162495287a1008a 0x10c00d87e903b6)) (q (w 0x8bc0a18b6b001e 0xe400b86590002 0x28c4008805314ba 0x202421090fe801f) (w 0xeb419981290d56 0x25fc1b68485025a 0x1f0c3f7898911f2 0x4400480030f56)))) (q (q (q (w 0x1f402488a0802f 0xc00080110096 0x180c3f28a568037 0x141c2ea85390af6) (w 0x4436c86cf00a6 0x6c00081470006 0x143c91786028073 0xe466289790fca)) (q (w 0x51c00880530006 0x8e411280398002 0x6c0bd81791902 0x2952021c001028e) (w 0x1414022c53709da 0x1b6436f86cf14ae 0x4be400780030022 0x44001800f0dc6))) (q (q (w 0x3482c8a568097 0x4436c80010112 0x1b8c97c804d8006 0x2932027c0030022) (w 0x30450e821b05b6 0x224263405f92f2 0x12c26392f880d3 0x1b64371804f14ae)) (q (w 0x443f582a90086 0x12e000800f0006 0x295a027cf29098d 0xc008806b8db2) (w 0x1bc027805e80df 0x1b8c36780010096 0x1fac15480430db2 0x10e00780030022)))))) (q (q (q (q (q (w 0x398c29c857b0c05 0xe4026806f0a0a 0xe6367801100a6 0x6e367801b1f01) (w 0x13c025c0731c99 0x1b3c02981190036 0x5243f480030022 0x12c000404d8002)) (q (w 0x2d0a025c0030022 0x6c02580690a0a 0x14c02680390186 0x5243f486cf0022) (w 0x1b8c520401b8002 0xc008801b0073 0x286a00dc043001e 0x44fa830701fa))) (q (q (w 0x1b7c51b8053147e 0x18451a86d91472 0xc00786e3145e 0x1042021c01b0022) (w 0x50c0618af50f16 0x28e434687e50086 0x1b6400d8a2f146e 0x4400786e30dbe)) (q (w 0x1a8a007c0030002 0x72c01287150602 0x25ec03684190936 0x1eac8768975054a) (w 0x262444680110006 0x47b200dc97d156a 0x3cc00d857908a6 0x23e40078237084a)))) (q (q (q (w 0x1c0473480331312 0x25f45b68ab50146 0x424c00187ab0fde 0x51c2ea863900a6) (w 0x4400480010a0e 0x19e475c867a8037 0x960088009040a 0x44458d8a9923ad)) (q (w 0x28045138761170a 0x109407982870036 0x12c401281a5046e 0x262444688f9001e) (w 0x3f644a289871292 0x1fbc4be8ab50c72 0x424c00480030f56 0x1e14708858d1cd2))) (q (q (w 0x19c430286030f22 0x1f438085390af6 0x51c2ea801100a6 0x27f200dc0010a0e) (w 0x6f45348a23092a 0x6c012c0030022 0x1eac3f7898911f2 0x4402990930012)) (q (w 0x119c5fd897a8037 0x3c942bc90c9054a 0x23ec3ae87591c22 0x3cc73284f50a66) (w 0x23e40078237084a 0xcc0038989111a 0x175431c8fd900fa 0x1fbc0008507028e))))) (q (q (q (q (w 0x424c00480030f56 0xce00d801100a6 0x180c33c8ac70cf5 0x23ec100858d0eb2) (w 0x13d47c691af0a66 0x3c05180331cca 0x25244be8ab516da 0x262447c8025130e)) (q (w 0xc3d590930fde 0x1f4003800b0012 0x51c2ea8fd90c72 0x4402980010a0e) (w 0x15f408f400b8036 0x2db44c4800b04e2 0x14c84987ef12fa 0x4400480030f56))) (q (q (w 0xcc4f6400b8036 0x29f451380170222 0x262447c800b1402 0x2400187ab0fde) (w 0x2e00880532126 0x6e473848513f1 0x424c3f7898911f2 0x2400187ab00a6)) (q (w 0x2f82019ca1f0022 0x14142824f2236 0x57c0198185023e 0x223446785c10002) (w 0x14c84987ef1312 0x4400480030f56 0xbac02c8d7c8067 0x2f84082843b02ea)))) (q (q (q (w 0x8dc95986ab001a 0x27b420081170252 0x5c24281110bf2 0x289c32087611532) (w 0x2c0198a0114fa 0x400784b1004a 0x2ad44c4888d11f2 0x14c84987ef12fa)) (q (w 0x4400480030f56 0x23ec6eb84f48017 0x39fc3018fd90b0e 0x14143f28007028e) (w 0x1b2412a8688800f 0x7b4242827d13fe 0x138427681170226 0x1bd419685370c06))) (q (q (w 0x262447c80030f56 0x14143f2897f0ef6 0x1c0349059001a 0x1fbc000801100a6) (w 0x287c00880090f56 0x44029800b2126 0x1d52005c011050e 0x49c431c8b170dca)) (q (w 0x1fbc4bf8a9b0592 0x243d580532126 0x3c00582430022 0x23e42bc88010002) (w 0x1eac84987ef1312 0xc00880530012 0x3c000800b1aca 0x29f405c811e8067)))))))) (q (w 0x57c2bc8033030a 0x262444688f90b82 0x1eac02990930fde 0x359400880090006) (w 0xce00780010016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,434216),(2,589389166190127305992943504858360200814616),(3,628943363688165653936881213575),(4,1056889),(5,67707778903694520154390581),(7,14429978677),(8,983093),(10,71637415141873852511551689),(11,4685941399323599429661),(13,93697580763274834474344489),(14,1013416031312355400),(16,64986515060305552884154408),(17,12953264180),(18,93700237531314050126577717),(19,1139547060267655288),(20,96721149938628943986565161),(21,4949482416688578006461015777263749),(24,93997819861729392307134505),(25,69521167633116463916449845),(27,9002857885865545457716),(28,109959283810345),(29,38388006850631809420746781),(30,9372085506265330950216),(31,4353900011494385623057),(32,108203214755541699262603271),(34,8560194582587112464484),(35,689131016531525672),(39,70126220946838673094287494),(40,4685941404821157568541),(41,2089081),(42,100609676443681),(43,96719378807994137981558815),(45,933444572242730808486924763156),(46,71946919735605898542230143495422943261),(49,13422567477),(50,23204159871774093241579207084272596192336356229255),(51,70126184003807081819349188),(52,8523364146484884873350),(53,126451958226985),(57,628943061641133155020072984617),(59,1139541562978214089),(61,84121834545192),(67,84121834528808),(69,110510113595432),(72,8302003219252859297951),(73,110511187370024),(74,139103321989175),(76,7379346223155702169641),(77,113643491624270873227698231),(78,2040039),(82,1139534412393979956),(85,15638011944),(87,15100510272),(88,4787215709498381771905157950775337),(89,1040455223410811033),(90,9076766458802043297844),(91,4686036011200463429657),(93,14362271799),(94,13423018081),(96,109959619485768),(97,9076766470348660269209),(98,15033376793),(99,549710363109187390622689001606),(103,1013416031312617617),(106,314474553264276580078841200688),(107,990912328974688415),(109,1139521216911769628),(110,1139534415144755255),(112,136902687572068),(113,711654513232584737),(116,14362288225),(117,1040449723704746024),(118,127008962437172),(119,105563586273341),(123,1139534415212552345),(125,19647295278696244109811718),(127,70126220946838673093738526),(129,66499000599473590805667987),(131,84122639949876),(132,16643711049),(134,1144045712428351665),(140,9076811512392449597590),(141,123158725115957),(142,2576175540340732522702315280850997),(143,100064014835766),(145,8523409190180961329192),(146,74355727132373220223869078),(149,8560118003803140194344),(153,968374535332282392),(155,76472860093832450309275678),(156,62266800977612557794877584),(159,7416419867934277705863),(162,1139534414272995356),(168,2596462902913983654076761086853152),(169,1013428127147753502),(171,968374534258720808),(173,1387177408666705956),(174,96718788507646093580116000),(176,138546921832569),(177,8301940123219148390425),(179,14020097521898190446637),(181,8301940143016330559528),(191,8191322743262508384308),(194,86869875302430),(196,14362935349),(198,8781663607213298098318),(200,7748474770410060284051),(201,6490997540954412433871631519588407),(202,1139548157161881652),(206,574460400068223070638363279400),(212,16710631448),(215,9335097460120071250096),(216,626467785988668797179024507081),(218,136904567087144),(220,10201342025),(223,8523427204579470811176),(224,16710549528),(226,9334881261495541506100),(235,68009493773199620575379496),(236,70126220951342271513641092),(237,122060220588179),(239,6490945545356404042529116116230199),(240,864777999537676313),(241,7084252321032924553241),(242,869295341517209625),(244,172884214037699963453313920239611280605213),(247,67405547466815706261233797),(248,139104932782120),(249,945824880326294207709663731743),(250,5839069237),(253,1071983719807115465),(255,8560302674480089792648),(260,12281905176),(261,1044961022732509295),(271,1139538264443289764),(275,1139534415682830551),(276,37388614460255646286023745095787053081),(285,4095636594410358448172),(287,16979329088),(290,8301935619620058169398),(292,65976536662041),(296,2596462902913983654076760952406047),(297,314469716896838773715000213548),(302,4564074536701151770123606389096500),(303,8322285632),(304,1148557008570081332),(305,1139511322648936488),(307,90718635196456),(308,125905154768936),(310,136903560593591),(311,125905692565556),(312,125352782274660),(314,774709854475821097),(315,1026915284114505769),(316,63145550654552837448050096844082815053),(320,1071984268623224872),(321,9076766462650870865972),(323,1032313),(329,574473698805677192465142054952),(330,127005338427432),(331,100616522227752),(332,127005875298344),(333,1040432680737505320),(335,123708816728209),(337,819750800901324841),(341,62644372528648775822812339073657937951),(347,1013376441444204598),(352,136349643374689),(355,1139537714687353033),(356,1013428126611644569),(358,609140250887782074881512988724),(360,8560118009300832780328),(364,8560118009300698333224),(365,38388006918185803495940137),(366,16980295809),(377,1121531562514907176),(379,797227852612673577),(380,12819341489),(382,1139511872674177076),(387,628943363688165653938558976153),(388,114852675792889671651434541),(390,8523409190181431484569),(392,981895232974028869),(393,11363649242107862130708),(397,62642465764267981188646744037108670486),(398,1004401133798776884),(399,968387732828266536),(407,74357940935341591244529716),(412,136902620020800),(415,569520428081629008936857419839),(421,1108012517094187048),(422,10201538657),(423,11879702568),(430,1013429777355497625),(433,12953460776),(434,11879456808),(443,12282388532),(454,7221300427746963705813745826824212),(455,14362091545),(456,139103590645948),(457,127008962355252),(458,103916265185332),(460,846777896022474804),(461,9002857885867223318580),(462,9002857885867223187508),(463,11363757329598632009769),(464,9002857882567748780084),(467,113945095885355379990126633),(468,1396149973036613654),(471,574473698252265859756737200168),(472,8301863581822665949236),(473,888879335660382870523494055958),(476,945882908765635709908103430191),(477,4722911477805097984068),(478,9076694401206528942132),(479,855785096552431766),(486,101717106917416),(487,101717107744820),(488,136901614297140),(493,136901613223976),(495,106115287646248),(497,9408875427566387265726),(498,101715093651496),(506,63473233261633553055692186207239110687),(508,9150449853405433364521),(509,8560329699926144655505),(513,1139534415212970144),(521,136354475982934),(522,1013428127148810399),(523,1121520016971981000),(530,7933005263191407755399),(534,96718788228411921164140573),(542,53332085735449),(543,314470321433544560674248949791),(545,1031410636598706216),(546,139100906020916),(552,136904768413748),(554,73751264200036359472685117),(555,8560118002702890442792),(556,139100905775156),(558,316951037953304099828477124655),(562,8523364151435908800644),(567,8412616101108034379800),(574,15385156547615750807578),(579,1139516820946157727),(580,628943666141044532477641040031),(582,8560118008750942519336),(594,239472983024673822226828263678933912871919397363851293),(596,628949710843934104761715491017),(598,7416419867933874888756),(599,1040449724912885926),(603,38388007003777839204311069),(610,38388007003782237519675452),(611,8523364146484884848772),(612,8302016732251100012701),(616,69219305176157872622583941),(620,9002839860471919697972),(633,136353804779545),(646,13423018105),(655,1031427681042202664),(657,309521584181288422752305537053),(658,71939794170730649237241908),(659,584378126589241337263773245580),(661,76473007694820935024934952),(663,74357535124984168784773257),(670,316951037510582242057031966758),(675,123160135065756),(678,139653412757623),(689,8744770119065946103968),(694,4095636603756207259692),(697,140204443902004),(700,6288175926842787762340842975961129),(702,130879428305966674848686121),(711,8191322730618124664967),(729,519972726879294638690464212009996689719340),(734,70125113953016125653721128),(735,316951037916437633276406325289),(741,7646785371613968966628890531782697),(746,122060220711062),(763,945879886487989155487029649433),(767,74357940935342691024519315),(769,628947897159989211547749826710),(782,8560329705973458854023),(783,316950433342644675346402902038),(784,9335065932723656401095),(792,4787163702715595939796693677932606),(793,138553499295900),(795,14362935321),(797,15638241320),(846,9335124485017309995060),(851,604184865318429929678664278057),(862,9408960997608574615735),(863,940873120095352198416700973085),(869,14020097521897922011165),(883,314474553374930043264500744252),(897,8560329705424642711688),(900,68010157882999076662984851),(909,968387732626989209),(910,136903627710516),(916,12483698728),(918,13422764057),(925,1031424930250530868),(950,2596462902611752271252137837846553),(951,21270224098191243107321328045901930537),(953,936859236700463144),(954,139103322202327),(957,3416421),(969,1121520017173307552),(975,123710024106014),(986,9002857885867223064628),(987,1031448023484866600),(990,16443547700),(1002,689131016531509288),(1004,968387732828315801),(1014,1062975419294580776),(1025,968380035038945433),(1029,75566940623003356736667826),(1078,8486502191232848289833),(1081,139652339015799),(1088,222652312633348),(1092,126035239624308496091488276),(1094,3547445),(1097,14362935417),(1100,212942311368808125136680042500),(1103,3350807),(1106,3514649),(1113,14362288153),(1116,1139537714687320260),(1121,569519521387264314457717989526),(1125,3481897),(1126,125907840344200),(1127,3547433),(1132,222105241501740),(1135,216060075294796),(1138,3833774070472906473797053997129790),(1139,11437445230550093045801),(1148,3547447),(1151,93695551328666361425813529),(1158,3547457),(1162,3318085),(1163,8560117987302747471911),(1171,16711614504),(1172,6936804518167793008680),(1175,139102986289204),(1178,14093884498192089227295),(1186,138003139313814),(1187,139103322087612),(1189,2596448046424512667958534423838752),(1191,574473698252265853157117050920),(1197,3481959),(1200,8449437548705657290792),(1204,126034354072493372836585513),(1206,4095636594410358423596),(1207,314473344264642967556124311583),(1209,1040455222470844551),(1222,1031448023215964293),(1225,100615582834820),(1233,9076811512392852299977),(1237,609136623815170812868958421032),(1244,4990047223805073543605530114949160),(1262,855785096552194183),(1290,134698496884788),(1291,983142),(1296,136353804632183),(1316,1035953272043544681),(1330,8560302678328783478967),(1344,1144050657679908961),(1346,96718788228420168440864797),(1347,13422764129),(1349,15034138745),(1351,9002857885867558862900),(1357,3416445),(1360,140203706269907),(1363,1013432525530955935),(1370,3383679),(1372,87421443301508),(1373,1013428127551529110),(1376,15905816676),(1379,139104798736604),(1381,7932969247588931018888),(1384,174245675812417329786539773494813264371753),(1385,314474553190408538990240464925),(1389,123709958095049),(1392,124826313813698317728014367),(1393,115457101795697489711996990),(1406,999917328266420359),(1407,14093884498192558989367),(1408,139100905914420),(1413,16711753912),(1415,9076626847213594787892),(1419,123709823721632),(1423,16980549684),(1424,3320765255823988736044),(1429,968384434159108228),(1432,9335115471769801638038),(1435,8449437545956878884916),(1436,1139548159778988084),(1439,86321931657268),(1441,1044947826982305928),(1445,139101979771037),(1446,1022420481855488052),(1447,1022418281489924148),(1450,88520954478656),(1455,127007486189734),(1457,2596448045819606860647566506450961),(1458,2596448045819606860650316225044509),(1459,107603142445550652047007842),(1461,1013428126947205273),(1462,3383655),(1470,139103322226893),(1478,828754151395762311),(1483,968361341596360756),(1484,84122774044702),(1487,16442687540),(1491,16643792983),(1496,7416460413524660895889),(1499,136901613223960),(1501,11437553318590417354790),(1513,49186385326458575875424773454640259110),(1521,139101979516980),(1532,16711983319),(1543,2596457951153752788629761435336736),(1550,38388007003766291043885087),(1555,1139538264443338916),(1558,136903627317300),(1559,84122639843380),(1563,96718751605150746973282329),(1565,11437373174605322436639),(1567,11474370266437979136041),(1577,1121523864993734708),(1579,139103724937380),(1580,316932297389270077608584019990),(1581,11437553330685045284895),(1582,130857454641328),(1584,89464347903039054343880729),(1585,1121531563521679544),(1586,702645114888167556),(1590,1139536614906896436),(1592,1144019871287582878),(1594,136903627644980),(1596,7932928701997742448692),(1598,118210789040275),(1610,96718788498638893922623505),(1612,76473819184913245789143092),(1614,314473344264642967556124303385),(1615,1139511321576022068),(1621,1013428127618302111),(1622,123709488226464),(1626,828750302635278469),(1628,9334881253798960111668),(1629,628947897897719350260078379060),(1635,16912425077),(1646,1139534414541717664),(1655,115457138711704184554004511),(1657,4686036011203483729982),(1660,74659729681887830950051892),(1661,136904768167988),(1662,108203214782563847118823462),(1668,139102986395700),(1669,8560320698774203703348),(1671,13208332683068834390054),(1675,16711606324),(1678,1117002666804437017),(1682,13208422760010325221414),(1685,115457138711705835902189630),(1686,2596448046424512667958534558154784),(1688,8523251546598998745140),(1690,1013429777355866272),(1694,16712114228),(1696,21270224098195474827458447551657934879),(1697,314473344264642967556929617951),(1699,13422764119),(1704,8412616117600708796470),(1705,125357748330601),(1712,76775497453693314849685697),(1714,1139534415212847257),(1734,886400735277397602011667947561),(1737,968386083359547524),(1749,118209782145156),(1750,115457138711704186634248239),(1757,933445176853336168330711982121),(1759,96718751587136349269319728),(1766,13422567511),(1769,4021840609816753848364),(1774,11806488233050628382752),(1775,108312969494662),(1785,118203875909655),(1791,71947061712476749553207377256276992041),(1793,1819489987478298665),(1797,16643792921),(1805,2576165629565424313787410708422678),(1808,31133566412661804285370376),(1810,89464311009554755215458329),(1813,7647018130938571280943393435738153),(1816,139103590383803),(1817,8560316181430479790216),(1820,127557308375089),(1828,13422567449),(1829,12953534641),(1830,1035953266741813289),(1833,981902929958609095),(1840,316950433490380760820528521248),(1844,1044945627757289607),(1847,2596403464562838815329111993745430),(1849,89770933429067899971493926),(1854,999917328266616967),(1865,107599010100150317097787465),(1872,11437274089914821238809),(1873,114852675792889672121196597),(1877,1013423729102028959),(1879,68010157747890537482051728),(1894,38388007003775639375847484),(1901,110511187443849),(1903,16711983288),(1910,1099008066954502308),(1911,136905708314808),(1913,1035942826683719814),(1917,70125999540867744992256132),(1919,1062977070509400240),(1921,123709957939360),(1922,7708107969703015867665382482886701),(1928,1031448023216103557),(1929,1108012517094449353),(1940,8560329705424642711685),(1948,7416307274094698725521),(1950,140204444647625),(1952,123709823385745),(1958,96718788228421267012952081),(1970,136905574121687),(1992,8302025738900263403679),(1994,96718788507646094452449305),(2000,1013428127551135879),(2001,13872528070710259417189),(2019,8302003219252859297939),(2032,8080498149338322731155),(2036,8744801651410163278022),(2038,86321931657350),(2058,999917328065290393),(2070,7932969247039242313863),(2092,1040449724912705683),(2097,1139538264174731440),(2098,123709957546129),(2110,136354877857879),(2118,125907840344228),(2121,139650191532151),(2128,314465485176778209904411656236),(2132,2596462902611752244225042985443366),(2133,4523294292652238978202860016558118),(2148,4686036011203080994878),(2163,96718788372538105765634065),(2166,14093884498194371297374),(2168,123709890871453),(2171,93091014645392451370721300),(2176,1139536614907257008),(2185,1013398437112299536),(2207,68009493773190275196436625),(2248,1062963875161702575),(2256,136352864600089),(2259,64684800195310100008870021),(2260,122060220711091),(2261,8302034753246343667857),(2262,97021019935549594593058838),(2267,139103322218702),(2270,74356280539203979342659716),(2275,139103322202271),(2311,7416415363784491827345),(2321,1013423729102020761),(2327,127008962699471),(2332,1144024264971313177),(2339,8486529178192438960152),(2340,93696104915636158239940630),(2342,1108005919286091926),(2358,13422485529),(2360,1013431975439507609),(2361,16643711001),(2372,1099005318041018569),(2382,108202661339699891323461673),(2384,68010268698597895616839708),(2387,96718788228421267012968465),(2393,7416311779893550694533),(2396,123709823328401),(2397,1013430326172065945),(2401,17114800357),(2408,67103537435885281555505302),(2412,574474001627504458328219648134),(2416,968375087236694163),(2417,38388007003775639509983263),(2418,123710025162956),(2422,13423386765),(2424,9298230997419579539653),(2429,1040457423105220809),(2434,11437512783995016241174),(2439,1013430877068910796),(2440,136905573982409),(2441,123709957972128),(2443,8560316192426267582662),(2451,8707800064226497757277),(2459,3874257183521886105742962902663200),(2464,136904567349449),(2466,8302003220901925413017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733371 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc2d5830d0001 0x1b2c4f3400b8016 0x25fc54d8a5b14a6 0x3c4018517007a) (w 0x15343f7800b0002 0x4400487ab00a6 0x3c00e80108067 0xcc52e403d8a2e)) (q (w 0x2c01e801100a6 0x4005803d060e 0x1ac005c01100a6 0x112019c0110006) (w 0x1414003800d00d2 0x4029803320b2 0xc00586df0d9e 0x25cc02740338022))) (q (q (w 0x16ac32a85631ac2 0x1b3c019824324e2 0x4402980010016 0x15f453a400b801e) (w 0x2db44c4800314f6 0x65c006403392fa 0x198c0158afd03f2 0x30c2a487850f22)) (q (w 0x239c039870108ce 0x14c0018a7b0066 0x3c11681430022 0x23e4000800b0fb2) (w 0x198c96840339312 0x12240618549158e 0xc03987010e42 0x1f640a1801100a6)))) (q (q (q (w 0x4005822d090e 0x15f452a403d801e 0x1fbc4be8b6d1312 0xc00880090f56) (w 0xf601e8a570087 0x14a40fc84891595 0x175400686a7032e 0x1e44331802b15fa)) (q (w 0x1c0406185490f0a 0x44029800300e6 0x1f64007822d0286 0x2952015c0010016) (w 0x262444680030626 0x1cd462e404586da 0x1e5487685490a5e 0x3c472586390cc6))) (q (q (w 0x16ec0c58191018e 0x1f6400892b3001a 0x8b40ba84251e72 0x40058143001e) (w 0x12c02189ec8097 0xcc365804501e6 0x2ad44bf8a9b007a 0x243d587ef12fa)) (q (w 0x424c50f802b0022 0x299a019c01100a6 0xcc5118a690afa 0x25f45b689890056) (w 0x424c00187ab0fde 0xce008800900a6 0x47c2be802b04e1 0x2db44c4803314fa))))) (q (q (q (q (w 0xc3d587ef12fa 0x4400480532126 0x5d407980448067 0x2d0c377800f045a) (w 0x141482c81431db6 0x400587e50186 0x1eac3f78033143e 0x4400480532126)) (q (w 0xce007800b082a 0x44001802b1c99 0x30c76d8b428057 0xac3f290590a0a) (w 0xae000800b0d9e 0xcc1ea8bb10271 0x50c11687d90056 0x2e00780010016))) (q (q (w 0x3594012802b80c6 0x23e400780010af2 0x14c84987ef1312 0x4400480030f56) (w 0x29b419f88e6804b 0x2c001806314f6 0x3c000822d0286 0xf60158a528067)) (q (w 0x23e401980011aca 0x243d587ef1312 0x424c012800f0022 0x295a012c01100a6) (w 0x1fbc4c488f90036 0xc3d580532126 0x294a00dc0110012 0x239c23388c30cb2)))) (q (q (q (w 0x262447c80030016 0x3c000822d0286 0x1fbc00d802b14ae 0x243d580532126) (w 0x196408d401b8022 0x4116800b1186 0x61408b8467001e 0x29f4002924911ce)) (q (w 0x57c012839f0036 0x223447c85c10002 0x14c84987ef1312 0x4400480030f56) (w 0x142c38d4005943e 0x5c16489e68037 0x44029800114ba 0xac52989f9001e))) (q (q (w 0x493400d8548802f 0x4c4c00081430fca 0x8b4002803d0cb2 0x287c0078001002e) (w 0x40b40678098800b 0xf41218cb502f6 0x3c1ea800b0006 0xe400080050292)) (q (w 0x1600880030016 0x2942005c0111516 0x5146a3400f800a 0x11cc6ff8429001e) (w 0x26240008a5b04be 0x1eac3f58a210fde 0x19d450f80090006 0x44029800b14ba)))))) (q (q (q (q (q (w 0x82c8764017800a 0x3aac38086390a92 0x351c00dd2bb24e2 0x440298a5d0002) (w 0x400d8a40804b 0x6e008805314ba 0x25f455a802514a9 0x262447c8c5b13f2)) (q (w 0x2d5400487ab0fde 0x3c08e8a310002 0x5c0298a5d143e 0x140058a210cea) (w 0x1322012c0110fd6 0xae95d85ab1d56 0xce00080111a8e 0xae000802b1481))) (q (q (w 0x9402e803313cd 0x4744fc8b551462 0x297400b800f18b6 0x23e4000800b0cea) (w 0x1fac51087ef1312 0x14c00480030f56 0x5e0088005143e 0x374a012c1f5001d)) (q (w 0x16c0d5842d1bba 0x12dc76683b90c32 0x25f455a8989121a 0x1eac00787c70fde) (w 0x10dc00880090006 0x444c04781fe8067 0x16ac01f8051136e 0x452080db0e02)))) (q (q (q (w 0x19d40298a5d0f8e 0x296c2f28011001e 0xe60058011001e 0x26dc4fc80f3241d) (w 0x36c01f805121ee 0x223400b80011482 0x1eac3e387ef1312 0x14c52e80090006)) (q (w 0x29540848011001e 0x1fac00586750072 0xe6008800f14b6 0x3e4495080b1154d) (w 0x3a8c38a8a410b56 0x10ac40088270c1a 0x27e4117897f1536 0x14c52e8039126a))) (q (q (w 0x1f1c3f7897d156a 0x3c00480030f56 0x2c00889e70002 0xe434880330bca) (w 0x44007805314ba 0x24542f284e68017 0xe340ad88d90032 0x223412a816712d2)) (q (w 0x262448683b90ef6 0x209c2aa897d156a 0x29744008ea30856 0x1fbc4bf8a9b00a6) (w 0xc3d5800f0f8e 0x6601c80110012 0x2e00c800b14a9 0x28c4012801d1515))))) (q (q (q (q (w 0x5c00880050016 0x4400280e88017 0x315c17b9100802f 0x295c00b8a531e22) (w 0x2c36c800114b6 0x2c200cc0030022 0x1afa012c7230b46 0x26744f3860d1536)) (q (w 0x27e400d802b162e 0x29445188c1d0486 0x287c52e880105b6 0x400c801714a6) (w 0x1b8c00287ab0012 0x14c001800b0db2 0x140c440198022 0x1b7c00c8a548037))) (q (q (w 0x6c00880030016 0x203c2ff88388033 0x377c2a482ff06fe 0x315c78984ed04ea) (w 0x1ee436f8ac11172 0x18743f38a5b058e 0x295c00d80190d1a 0x1b3c00880030db2)) (q (w 0x942a4402b8016 0x3c4c7f690f11fc2 0x3c4400689930fce 0x6c00c868d0c3a) (w 0x400b8a5314ae 0x1b3c00180110db2 0xc0499340258016 0x423454d8275104e)))) (q (q (q (w 0x1524482872309d2 0x244db8eaf192a 0x3c4c2d588010f56 0x3c4400689930fce) (w 0x295c00d868d0c3a 0x27e411786cf0db2 0x297401289e70076 0x74518842b00a6)) (q (w 0xc00586e30032 0x294c008800f0056 0x34aa019c001002e 0x1b144448735133a) (w 0x46ac23383b50c1a 0x3cc2a486530e12 0x23c89f8f39119a 0xec4fc822f0066))) (q (q (w 0x264c006802513ce 0x18740078f111e26 0x28c434687e70856 0x294c52e8a57003a) (w 0x24000802b002e 0x2c36c86e30d9e 0x4402988730006 0x295400c801b000a)) (q (w 0x44001800b0dbe 0xe31c8e2a8003 0xcba002c0011859 0xf6c179400b8002) (w 0x18ec10f400f8002 0x38c2008c00104d2 0x2bfa00bc001088a 0x20040ae8ddd0b66))))))) (q (q (q (q (q (q (w 0x4ac17c89dc8033 0x414b83cd05a2 0x1904128401b8c76 0x969619238803b) (w 0xf94015c34d13ad 0x41c01540338002 0xb41a7819d001a 0x2d345a78b01088a)) (q (w 0x9a43908c270fda 0x92a01cc0010c76 0x39a43948b8d01ae 0xb64095894f0a92) (w 0x6fc049908d0526 0x110c31d8269063e 0x2a1c52c403d8002 0x253a01ec675007a))) (q (q (w 0xf201fc00d010e 0x19d425884430c66 0xcc01c802b0002 0xc864403394a2) (w 0xe23986d90fde 0x342c06180070019 0x1a343f2928920b2 0xe600087010f7a)) (q (w 0x19042ea814313f1 0x1dbc27b90a90c72 0x295c23986d9050a 0x42ac715403d94ba) (w 0x10e23986d9050a 0x287c33a80390079 0x227c48f4039a126 0xdd402084ff026a)))) (q (q (q (w 0x2eec1d487370d62 0xa142df85eb1b76 0x11cc5b6898911f2 0xe4543404192fa) (w 0x12c40198a8114b2 0xcc0298a588067 0xae01586750826 0xce00080231461)) (q (w 0x20fc1d54039869a 0xe2022c77d1a4a 0x8c51d40398056 0x4015803913ae) (w 0x1ec2468b008057 0x315c613803f169a 0x9a43de84d90c76 0x178401540398002))) (q (q (w 0x2732015ce0b14b2 0x1c14025c00119f6 0x3734528404d8056 0x13400086ff18a6) (w 0x13405e404f8056 0x4d041c7404d809e 0x134724804d0056 0x1e4042800c8057)) (q (w 0x172c0018a50809b 0x296c66386d90fde 0x243e98c6d0886 0x27340118a31050e) (w 0x17142f9404f8002 0x31640a889330dae 0x186410c88df1a5a 0x2b4c4db87370c22))))) (q (q (q (q (w 0xcec1b2827d01aa 0x200407782d90256 0xfc52d8cc700f6 0x18ec1f2803909b2) (w 0x1f4c35687bd04d2 0x28c414384730012 0x13c4f389cd0046 0xfe000802b14a6)) (q (w 0x1e9c2918ad103d1 0x1b6423980090fa6 0x26dc8d692a680a3 0x175483289f9022e) (w 0x1dc52080dd16d6 0x18e427b805114b6 0x16fc854876f0e6a 0x279c01f82850db2))) (q (q (w 0x241438473009e 0x8c518802b14a6 0xfe00087d3139a 0x13e0008bb71dbd) (w 0x303c10c8457136d 0x279c07787151002 0x110c3518a5b198e 0x1ef413483e50072)) (q (w 0x244e680231462 0x40278a59050e 0x1a7403b88928073 0x296c00b82e50e86) (w 0x40a028c0010726 0x2d7c6df85490832 0x16611c827d055e 0x30ec4fc8f91154d)))) (q (q (q (w 0x269448688f900b2 0x3431c8ae32192 0x25cc9448a510cfe 0x290497d8f110b56) (w 0x8c51884730f7a 0x294c11c82871002 0x4bb45e940598002 0x25b40e788cf04fe)) (q (w 0x107c21789890476 0x43243f785750832 0x145c3718cf30dce 0x424c00487bd00b2) (w 0x28c4143847300a6 0x295c375868d0046 0xac52982390f4e 0x1d9a02cc001167e))) (q (q (w 0x25cc5af82a3064a 0x48bc44987410b36 0x16431486230a92 0x295c375802b14a6) (w 0x152431a8f9080b3 0x2e641178f391d5e 0x30bc006803b13f2 0x3c444b9928914a2)) (q (w 0x1b9c3718a4125f6 0x206c02c89e701de 0x1a34375803900a2 0xa1c01f847314ae) (w 0x8c518804f14b2 0xac3de89cd14a6 0x41cd40398002 0xfe000839c8077)))))) (q (q (q (q (q (w 0xe62027c0010741 0x408340518002 0x16e000839480b3 0x2c7a02ec0011a79) (w 0x43de405f8002 0x18e000837680c3 0x1162034c00104dd 0x450a406b8002)) (q (w 0x1be0008a8e80db 0xbf2039c001176d 0x458040758002 0x1ee0008b0e80f3) (w 0x2e5a03ec001166d 0x45cf407f8002 0x20e00081948103 0x10f2043c00117c5))) (q (q (w 0x425640898002 0x26600087b4811b 0x31b204fc0011671 0x463c40a18002) (w 0x29e000873a8147 0x327a056c0011931 0x465d40b18002 0x2f60008cf88173)) (q (w 0x342205fc0011971 0x449740c78002 0x32e0008d168193 0x31d2067c0011a61) (w 0x407640d18002 0x356000852481a7 0x114206bc0010779 0x41c940d98002)))) (q (q (q (w 0x37e0008c2e81b7 0xf42072c001079d 0x459f40e78002 0x3b6000825c81d3) (w 0x1c72077c0010389 0x40bf40f38002 0x3f600083da81f3 0x8a080c00104d1)) (q (w 0x41f240238002 0x41600083de8207 0x29201bc001006d 0x413340a58002) (w 0x1560008054820f 0x15ca084c0010799 0x405a410b8002 0x43e000851e816b))) (q (q (w 0x24a2088c00112c1 0x40b541138002 0x46e00083b0822b 0x98a08ec0010599) (w 0x4295411f8002 0x4ae00081568253 0xa0a096c00104c1 0x418e412f8002)) (q (w 0x4d60158a528003 0x1f4c155863925c5 0x1640bb41398db2 0x4fc0468ab9001a) (w 0x3543a182e480b3 0x10bc2b6408d81b6 0x1b9c8648cf3083e 0x46dc2cd812881ab))))) (q (q (q (q (w 0x4d4008ca5b0022 0xe405b8a588253 0x2962094c12917f2 0x2fe4094813b850e) (w 0x1c8c00585488253 0x1f941a58eed05ca 0x29e434680db245e 0x296a005c10100c2)) (q (w 0x1cd406dc50d00ee 0x4fe0af80090b7e 0x440403a832b05c9 0x296203ac01700ee) (w 0x295a03bcbf9027e 0x1dc0af850d25f6 0x1c8400b808c827f 0x1dc09f8a7914fe))) (q (q (w 0x17c4060407797f2 0x1dc52c816100ea 0x57c2588bf907f2 0xe409a8129016e) (w 0x29641438bf914b2 0x22cc01c407797f2 0xcec737408d80ee 0x2904070910108e6)) (q (w 0x85c0088a170bce 0x279c52c82dd024e 0x1a4452d80a114a2 0x296407e8b0a8023) (w 0x3f405e800e8143 0x284279863b0202 0x3e01c8077011a 0x1d9c100833b18b1)))) (q (q (q (w 0x34ac31c87351e06 0xea447c89a515fe 0x285c5288285024e 0x16ac23988630176) (w 0x1dc04680110e02 0x3e0078039026a 0x1dc00786370071 0x1a440708a58801f)) (q (w 0x28668e8a628023 0x44050802514a1 0xe403b808d001e 0xebc19882d0801f) (w 0x4608283630502 0x40497d85ab1462 0xe40af850d0c76 0x1f2012c135001e))) (q (q (w 0x3bcc04b91a9003e 0x4402485ab0b62 0x1ab416882d925ca 0x2c08283630f6e) (w 0x40431d80251476 0x2fe4007803902be 0x37cc1d3400b826a 0x11455a88470752)) (q (w 0x2db44c488f9050a 0xac12f401192fa 0x1fbc09c8162803f 0x295c3d380090db2) (w 0x4d400f8a5d25f6 0x424c01c800b001e 0xe40af850d00a6 0x922005cbf914b2)))))))) (q (q (q (q (q (q (q (w 0x3c52880391166 0x11f2005ca1f0016 0x34452c400f8306 0xb7429e401f9462) (w 0x2d92012ca5b015e 0x6c06f402b8832 0x4440878101139a 0x263200dc00b0212)) (q (w 0x14348468efb0116 0x31431d81010016 0x6d452c403982be 0xe60058039008b) (w 0x2c01c88b30089 0x151c301401b8036 0x1bc034812500ca 0x2d400691bd00f2))) (q (q (w 0x3940588993023a 0x12c40318061014e 0x294c1a6800b0fd2 0x25140414039825a) (w 0x264c08e80b5237a 0x18c03080a701ca 0x5e00b800b0fd2 0x46dc3cc89a30a19)) (q (w 0x1fa403083911066 0x12c401c80170016 0x14341959100808b 0x5c022807901b6) (w 0x1a4456084b10072 0x39c777401794b6 0x2c3f4801714b2 0x4bc22a9336802f)))) (q (q (q (w 0x154031806101ca 0x14c2a680090fd2 0x1b6400b881b198e 0x2c0698a570036) (w 0x18e40f9879e8073 0x21402b89f8808b 0x34268898d02aa 0x1c045328e7d03b6)) (q (w 0x1144c4890d0a1a 0x2ad401c89cd018a 0x206c66387ef12fa 0x153400d8a570db2) (w 0x24029800b01a6 0x170400b813b14b2 0x1ffc318401797f2 0x12637f80d88073))) (q (q (w 0x1d444940538016 0x5c9398a5080af 0x1a600b8a5080cb 0x39400b80571515) (w 0xd0c12940178016 0x13146968ecd067a 0x296c66384551296 0x2436c80e5002e)) (q (w 0x295c10489cd0276 0x6c03180610d22 0x2c069907d00aa 0x2c024806500d2) (w 0x6e02c8892802f 0x28c4024c0231399 0x792030c01700af 0x2c5188a590be2))))) (q (q (q (q (w 0x2e0298061002e 0x5e3e187cf1451 0x295c0898007098d 0x1b7c36884190206) (w 0x20f440090c9003a 0x1904109886914aa 0x760058a5313f2 0xf44db86f507f5)) (q (w 0x29543d486df16c6 0x245c854403d8016 0x142029c47312de 0xa6c06f92d900f2) (w 0x14c3688a57000e 0xf408180930156 0x1904543801d14b6 0x1ea443484730426))) (q (q (w 0x294c50f89f9139a 0x29545188a5114b2 0x382c0058017107a 0x23c5a1400794a6) (w 0x1f9406185050dea 0x243452b8029150e 0x1b7c04d89890082 0x287c4e68a5503a2)) (q (w 0x141c06f40298016 0x24c05581791c66 0x1060058103007b 0x89408387d502e5) (w 0x50c05f807f01d2 0x10454340518206 0x27340a1802900a7 0x296441e8a81002e)))) (q (q (q (w 0x1c7058a3114a2 0x26413b400794a6 0x74020808100de 0x11e43e18063150e) (w 0x101c0a480e513f2 0x1fa409780b505ca 0x20f40978c710016 0x2a1a00bc34d0fd2)) (q (w 0x439c4db822b00b2 0x1b7c7d18989121a 0x394097846700a6 0x29540aa87c30fd2) (w 0x296400b834d0016 0x294441e8a81000e 0xf2003ca3114a6 0x37c0bc40178016))) (q (q (w 0x4ac08481490126 0xa6083800c803b 0xf600380c50091 0xb02020c295095d) (w 0xf40038a6b0046 0x13dc01883a8800f 0xa142eb85d3022e 0x1c04480728063)) (q (w 0x1c3ed805d18c6 0x1260a480b8807b 0xf404480051395 0x14003403d800e) (w 0x2944529803d0372 0x264a01ecba7000f 0x3f44934053820e 0x1c2c2f1804a80c3)))))) (q (q (q (q (q (w 0x1e01e80071b9a 0x294a01ec00b14a9 0x2ac0d84007800e 0x31a025c00b0b56) (w 0x12c3948655236e 0x4d148db4065835e 0x2d402480c901ae 0x1c02f883d01ca)) (q (w 0x36ac59840498fd2 0x1bd47948fe9262e 0x1a600585ab0a0a 0x141c149813d0051) (w 0x1dcc0558093002e 0x2b4200bc1030b56 0xa600487cd0db2 0x1b443d4800904f1))) (q (q (w 0x89c00081c880eb 0x1ac07780e90472 0x6081862b00a2 0xdc2a48fa10019) (w 0x40c02f89470226 0x46dc7a040378eea 0x8041078cad135a 0xdc20c8a851a5a)) (q (w 0x243f78989121a 0xd744fc40518002 0x1f5203bc0070eea 0x50c051817b196a) (w 0x14203ec103045e 0x1f0c01e87a908e6 0x64c2a44051800e 0x146028807680ff)))) (q (q (q (w 0x143203bc7751a69 0x1444e640838096 0x2cc2a4405194b6 0xd3c0d790631492) (w 0x1b3c01b877500f2 0x4c5c064408b8016 0x1062d585050082 0x1b3c045846f248e)) (q (w 0x2c52d800700a2 0x106466e807680a3 0xac4d640778482 0x46dc2a492b9128e) (w 0x249538a570166 0x2802015c0f70eea 0x2394343408d86ba 0x46dc2a485a7128e))) (q (q (w 0x1dd4015808d0166 0x243f78989121a 0x1fbc23980070086 0x1f0c01e87a90dbe) (w 0x296c02889cd0012 0x81c6a0402b94a2 0x22c4f089f30832 0x1f0c0048049006e)) (q (w 0x1ea4003807d0002 0x3f1c2864001807a 0x17c4a38099001a 0x4cc03d403780c6) (w 0xdc20c80791a86 0x1fa402a87a9000e 0x11bc0349246806f 0x2724084812b006e))))) (q (q (q (q (w 0x2c01e80070002 0x34b403b89b08003 0x243423c92a7040e 0x243e187ef1312) (w 0x1c07b804913c2 0x1ea40038049026e 0x20ca01bc03d0dbe 0xe602f80090072)) (q (w 0xac00080371399 0x11a000ca5b14a2 0x8e408d858f0146 0x5a015c10301d2) (w 0x148c4f340178246 0x432431c802b0f86 0x1f44fc800708e6 0xe9400b8d53000e))) (q (q (w 0x3e201bc00b000e 0x27843f4901501ae 0x148c86486390056 0x27e400387c308f2) (w 0x3542015c00700fa 0x292200bc00b002e 0x2c00b801d01d6 0x400380370056)) (q (w 0x76117801a802f 0x191406a80751641 0x33cc8648dad0aea 0x2ad43bd847912de) (w 0x26244868ddd12fa 0x1fbc4bf8a9b0612 0x200400487c30f52 0x14c4d5402b807a)))) (q (q (q (w 0x24c3f382990b7a 0x5e00b8a50806f 0x2eec00980351131 0x9fc0ea82b9056a) (w 0x35400c831b067a 0x2434239800315fe 0xc244c488cf11f2 0x4400897f1536)) (q (w 0x1b7c3f7897d156a 0x243e1803d0f52 0x18e4356886c8007 0xf1423390c901aa) (w 0x3940ae812f016a 0x18c02a87e90292 0x1b7c3f78989121a 0x243e1803d0f52))) (q (q (w 0x5c0008003143e 0x4642000c9cd14a2 0x1e48db882f0b36 0x160028a588007) (w 0x105c3158087261d 0xd54001401381e6 0x39cc710400380f2 0x294400289cc802f)) (q (w 0xa02000c0330002 0x2732002c5ab0156 0x20c52d40018002 0x23e40af85f70c72) (w 0x1c4be8ab51312 0x12c52d40198012 0x6400380338f3e 0x40af850d0002))))))) (q (q (q (q (q (q (w 0x295c020850c8033 0x3e8c36786d114b6 0x57c01e80070032 0x2c3e180090002) (w 0xd0c982843e8033 0x1db47ca85f702ba 0x24341068121193a 0x25f455a898911f2)) (q (w 0xf43d486df0fde 0x3fa01ac0090f86 0x10c01a8a570dea 0x6436f87ef0002) (w 0x1c3e1803d0f52 0x40af850d0012 0x6405b80008033 0x6bc19d8c9c8033))) (q (q (w 0x1c52d80ab0066 0xeec02683108067 0x251c38a8fc71ca6 0xcec4db84190072) (w 0x11e464e92a71f2a 0x1ea43f78989121a 0x295c2d580090f86 0xd6003877500d2)) (q (w 0x1e7c020cb7d0121 0x296c019803513f2 0xce00387a9143e 0x4b8405682991015) (w 0x26400685bb029e 0x1fa4084812b023e 0x36005805f00c6 0x400c80330e59)))) (q (q (q (w 0x1942864033807a 0xcc36786df14b6 0x40af803d000e 0xae106802a8067) (w 0x76c61b833b03ad 0x11411481090256 0x1c3e18009143e 0x2ad44c4890d0e5a)) (q (w 0xf43d487ef12fa 0xcc01580090f86 0x129201ac0010032 0x2411489f90862) (w 0x1e740ec4043800e 0x3ca4282846518fa 0x243402140458dea 0x1f0c3d487ef1312))) (q (q (w 0x1cb400040438012 0x401580350086 0x295a015c033007a 0x1b440038a1f008a) (w 0x354c00c803d0056 0x2bc00cc00b0056 0x4452b402b800e 0x1cd431c800503f6)) (q (w 0x28c4242876d25c6 0x1c3e1800902a6 0x243e187a90fde 0xf400c80010056) (w 0x295a002c0010e5a 0x2c2d58eff002a 0x2c36780071aa6 0x1b4436f8a3106c6))))) (q (q (q (q (w 0x1600c803d000a 0x912008c517056d 0x400380110be2 0x2002c0050032) (w 0x192002c0051166 0x7c48d080118156 0x4b9456d401594b6 0x66315806b1696)) (q (w 0xfc04c8c650ba9 0x251c97280ed1ca6 0x296c03680190eea 0x1cd41d98cfc8057) (w 0x1c9c53c8765050a 0x6bc31c92e50dea 0x1e4001835515b6 0x100c00c82470056))) (q (q (w 0x1b498885ab07f2 0x296c04a87cf074a 0x9dc01d402b800e 0x4c3cd83f90132) (w 0xe9403580a5013e 0x380a009c00b012a 0x3d444080fb001e 0x5a412b833d09f6)) (q (w 0x22947128c611b1a 0x23d447b88cb12b6 0x23fc142807111e2 0x1f3c50b8a4113ce) (w 0xac090820d08e6 0x5400981d10242 0x57c0368a5b08e6 0x1d240c6400f800e)))) (q (q (q (w 0x46a404c81e700f2 0x46dc3108d931576 0x32ac32c8adb16fa 0x4c442d583f91406) (w 0x296c04a83a500da 0xd1c00b8c608027 0xa140388231136e 0x296450b8a410f26)) (q (w 0x4c4fc80178cb2 0xf42398015001e 0x1c002800102be 0x1c52d80951462) (w 0x149c0548b2a801f 0x173c02d81af01e2 0x2cc403d8355033e 0x2df439380c9018e))) (q (q (w 0x2aec08c91b7128e 0x563f480630eea 0x14cc017802d009d 0x1dd42d589471ca6) (w 0x2b6c0f792e48057 0x36ac042802b0006 0x100c00c8247002a 0x18c52d806d0b56)) (q (w 0xc32c80408007 0x296c03693111452 0x560658a1e8007 0x57c25880032342) (w 0x9c001402b800e 0xe52d806d2622 0xac51880d1004d 0x1452d8001001e)))))) (q (q (q (q (q (w 0x334381400f800e 0x1b540e8824714f2 0x4c0d780190806 0x3d9401385ab0022) (w 0x468452d806d0d9e 0x1c3678f6502be 0x844dc401180da 0x29e403c829b0532)) (q (w 0x1b4c00681090256 0x292c03187e90dc2 0x3d9400880031452 0x296c528800f0d9e) (w 0x57c01e800700da 0x2962001c0050002 0x3a4c1fa400d800a 0x23c447c877b134a))) (q (q (w 0x1a2c47f81210c3e 0x27e443184731cc2 0x1f3c400801f142e 0x14000803d1482) (w 0x32b414f8548801f 0x4007820103c2 0x105c03080d10006 0x46003800d01e6)) (q (w 0x3cc030800f0005 0x78c4fa4003801a 0x57c008800301c6 0xe00680d10002) (w 0x7c0038473002d 0x3407980610006 0x540028001007a 0x1747b24001801a)))) (q (q (q (w 0x294400086cf001a 0xe08189cc8003 0x1fbc4be8ae113f1 0x43e6803d0f52) (w 0x2d9c03740058012 0x1ffc3bc84191066 0x33bc6a18a5b0102 0x287c02a89f9126a)) (q (w 0x2ad44bf877b000a 0xf43d487ef12fa 0x1600480010f9a 0xc00385c1003a) (w 0x3602b89cd0002 0x3e00581151aa5 0x469c27a843103bd 0x4c429d8e1b1206))) (q (q (w 0x24c103864915c2 0x354c4f389f90b56 0x1b3c00485c1074a 0x3e0058007001e) (w 0x354c52b8037143d 0x3e00586cf001e 0x3c11780591aa5 0x8c518800b000e)) (q (w 0xc00686d1139a 0xe52c8001007a 0x296400185e90001 0x488c8e3807e8007) (w 0x295c52089f90dea 0x170401480dd15c2 0x1c52d89cd0012 0x9dc1818038801b))))) (q (q (q (q (w 0x26dc04c803b0b62 0x13047a684190676 0x262448680071a5a 0x2c00487cd0fde) (w 0x4602c8a40801f 0x440678d0f14ad 0x3c23383bf04fa 0x144f3822f0282)) (q (w 0x18c07280550162 0x273452d800d143e 0x25f45b68989121a 0xf43d486df0fde) (w 0x1c04080090f9a 0x1600085e90002 0xa457f85c50635 0x1b7c3f7897d156a))) (q (q (w 0x2400087cd0f52 0x39400d400d807a 0x27e4117800d143e 0x24d400385c1139a) (w 0x1fbc4be8ab5000a 0xf43d480030dbe 0x17a400080090f9a 0x42f480570002)) (q (w 0x16030800394b2 0x2600180731615 0x2bfa006c0dd143d 0x3c145dd8e932142) (w 0x23e43bd8a9b1342 0x25744ab895b121a 0x1a2c94e828508ba 0x20043708001142e)))) (q (q (q (w 0x11cc431803d0f5a 0xc3f580091482 0x3452d81c1000a 0x170400380091482) (w 0xc0d480030002 0x85c71c8c588013 0xa14012812708e6 0x287c04f89e70daa)) (q (w 0xf452d82dd14ae 0x1404e80010b82 0x1fcc3c785ab0012 0xc003805d0e16) (w 0x4bc40868efe800b 0x12a42a180670abe 0x1c2c002881b001b 0x42e0883d0b56))) (q (q (w 0x2c0038003013a 0x149368008800b 0x179c19c40058002 0x16ac385800c801f) (w 0x2c003809d107a 0x1c33a823f001e 0x400180050b82 0x600180cb0012)) (q (w 0x452e40038276 0xe0308002800b 0x2974520805d1e79 0x222003c0010276) (w 0x42c4e640098bce 0x360008a5d0276 0x260038a530012 0x2a847508735187d))))))))) (q (q (w 0x119c00b803113f2 0x1a2c142865707c6 0x18dc04e87d70da6 0xa1c50b8a55143e) (w 0x3400385170276 0x2c0018009000a 0x39c35e40038002 0x14001813b04da)) (q (w 0x400480070a2e 0xa1c00f86368007 0xc00680070a2e 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h44 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2733371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z3106 57),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,Z3974,Z777,Z777⟩,(R u21 Z1452 21),(R u101 Z2311 101)⟩,⟨⟨Z178,Z3325,Z178,Z178⟩,⟨Z943,Z4166,Z943,Z943⟩,Z1570,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z476,Z3602,Z476,Z476⟩,(R u85 Z1108 85),Z1796,(R u120 Z2685 120)⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,(R u121 Z1280 121),(R u101 Z1995 101),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3178,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,Z4055,Z796,Z796⟩,Z1506,Z2358⟩,⟨⟨Z258,Z3432,Z258,Z258⟩,Z982,Z1597,Z2588⟩,⟨⟨Z518,Z3661,Z518,Z518⟩,(R u21 Z1145 21),(R u44 Z1835 44),(R u120 Z2790 120)⟩,⟨⟨(R Z669 u69 69),Z3884,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1339,Z2048,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3231,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z821,(R (R Z4103 u42 42) u106 106),Z821,Z821⟩,Z1530,Z2392⟩,⟨⟨(R Z347 u69 69),Z3501,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1023,(R Z1631 u28 28),Z2639⟩,⟨⟨Z544,Z3753,Z544,Z544⟩,Z1190,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2838 120)⟩,⟨⟨Z712,Z3917,Z712,Z712⟩,Z1389,Z2170,Z2999⟩⟩,⟨⟨⟨Z151,Z3267,Z151,Z151⟩,⟨Z920,Z4126,Z920,Z920⟩,Z1550,Z2420⟩,⟨⟨(R u1 Z420 1),Z3545,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1062 85),Z1712,Z2663⟩,⟨⟨Z566,Z3797,Z566,Z566⟩,(R u120 Z1224 120),(R u101 Z1938 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z752,Z3945,Z752,Z752⟩,Z1432,(R u44 Z2229 44),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3118 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z781,(R (R Z4023 u42 42) u106 106),Z781,Z781⟩,(R u85 Z1478 85),(R u101 Z2322 101)⟩,⟨⟨Z182,Z3331,Z182,Z182⟩,Z954,Z1582,Z2488⟩,⟨⟨Z491,Z3617,Z491,Z491⟩,(R u85 Z1112 85),Z1801,Z2689⟩,⟨⟨(R Z643 u5 5),Z3864,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1310 u28 28),(R u101 Z2000 101),(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3193,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z807,Z4062,Z807,Z807⟩,Z1512,Z2370⟩,⟨⟨Z286,Z3441,Z286,Z286⟩,Z989,Z1602,Z2592⟩,⟨⟨Z524,Z3670,Z524,Z524⟩,(R u85 Z1158 85),Z1848,(R u120 Z2794 120)⟩,⟨⟨Z678,Z3892,Z678,Z678⟩,(R Z1362 u28 28),Z2052,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3235,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z825,Z4107,Z825,Z825⟩,Z1537,Z2401⟩,⟨⟨Z369,Z3510,Z369,Z369⟩,Z1031,Z1637,Z2644⟩,⟨⟨Z548,Z3762,Z548,Z548⟩,(R Z1205 u56 56),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2842 120)⟩,⟨⟨Z720,Z3924,Z720,Z720⟩,Z1393,Z2185,(R u57 Z3003 57)⟩⟩,⟨⟨⟨Z157,Z3274,Z157,Z157⟩,⟨Z924,Z4134,Z924,Z924⟩,Z1554,Z2426⟩,⟨⟨(R u65 Z443 65),Z3568,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1077 21),Z1750,(R Z2673 u56 56)⟩,⟨⟨(R Z586 u28 28),Z3818,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1229,Z1957,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z756,Z3952,Z756,Z756⟩,Z1436,(R u44 Z2233 44),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u121 Z3138 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z786,Z4027,Z786,Z786⟩,(R u85 Z1488 85),Z2339⟩,⟨⟨Z186,Z3351,Z186,Z186⟩,Z967,Z1586,Z2541⟩,⟨⟨Z502,Z3632,Z502,Z502⟩,(R u21 Z1131 21),(R Z1813 u97 97),Z2693⟩,⟨⟨Z650,Z3874,Z650,Z650⟩,(R Z1314 u28 28),Z2026,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z87,(R Z3205 u128 128),Z87,Z87⟩,⟨Z812,(R (R Z4068 u42 42) u106 106),Z812,Z812⟩,Z1516,(R Z2377 u106 106)⟩,⟨⟨Z293,Z3460,Z293,Z293⟩,Z1001,Z1606,Z2606⟩,⟨⟨Z531,Z3725,Z531,Z531⟩,(R u85 Z1168 85),(R Z1865 u108 108),Z2798⟩,⟨⟨Z697,Z3902,Z697,Z697⟩,(R Z1366 u28 28),(R u120 Z2057 120),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3257,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z896,(R (R Z4114 u42 42) u106 106),Z896,Z896⟩,Z1541,Z2411⟩,⟨⟨Z401,Z3517,Z401,Z401⟩,Z1037,Z1644,Z2649⟩,⟨⟨Z555,Z3780,Z555,Z555⟩,Z1216,(R u37 Z1910 37),(R u120 Z2886 120)⟩,⟨⟨Z724,Z3931,Z724,Z724⟩,Z1424,Z2214,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z161,Z3283,Z161,Z161⟩,⟨Z928,Z4141,Z928,Z928⟩,Z1559,Z2432⟩,⟨⟨Z455,Z3574,Z455,Z455⟩,(R u21 Z1083 21),(R (R Z1759 u97 97) u106 106),Z2677⟩,⟨⟨Z605,Z3825,Z605,Z605⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u57 Z2918 57)⟩,⟨⟨Z767,Z3960,Z767,Z767⟩,Z1440,(R u44 Z2243 44),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3155 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z791,Z4041,Z791,Z791⟩,Z1500,Z2349⟩,⟨⟨Z190,Z3424,Z190,Z190⟩,Z971,Z1591,Z2565⟩,⟨⟨Z513,Z3644,Z513,Z513⟩,(R u21 Z1141 21),(R u44 Z1820 44),Z2771⟩,⟨⟨Z660,Z3880,Z660,Z660⟩,Z1335,Z2044,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3209,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z816,Z4072,Z816,Z816⟩,Z1520,Z2382⟩,⟨⟨(R Z323 u5 5),Z3488,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1014 u28 28),(R Z1627 u28 28),Z2618⟩,⟨⟨Z539,Z3732,Z539,Z539⟩,Z1180,(R Z1869 u108 108),Z2824⟩,⟨⟨Z701,Z3909,Z701,Z701⟩,Z1375,(R u121 Z2102 121),(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z141,(R Z3261 u128 128),Z141,Z141⟩,⟨Z901,(R (R Z4121 u42 42) u106 106),Z901,Z901⟩,Z1545,Z2415⟩,⟨⟨Z405,Z3524,Z405,Z405⟩,Z1041,(R Z1655 u128 128),Z2656⟩,⟨⟨Z559,Z3787,Z559,Z559⟩,Z1220,(R u101 Z1933 101),(R u120 Z2897 120)⟩,⟨⟨Z747,Z3939,Z747,Z747⟩,Z1428,(R Z2220 u108 108),(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z174,Z3319,Z174,Z174⟩,⟨(R Z933 u81 81),Z4151,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1563,Z2459⟩,⟨⟨Z465,Z3579,Z465,Z465⟩,(R u85 Z1104 85),Z1773,Z2681⟩,⟨⟨(R Z615 u108 108),Z3841,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u121 Z1268 121),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z773,(R (R Z3970 u42 42) u106 106),Z773,Z773⟩,Z1445,(R u37 Z2278 37),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3111 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z778,Z3978,Z778,Z778⟩,(R u21 Z1456 21),(R u101 Z2313 101)⟩,⟨⟨Z179,Z3326,Z179,Z179⟩,⟨Z944,Z4167,Z944,Z944⟩,Z1571,(R Z2485 u128 128)⟩,⟨⟨(R Z481 u42 42),Z3614,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1109 85),Z1797,(R u120 Z2686 120)⟩,⟨⟨Z621,Z3861,Z621,Z621⟩,Z1288,(R u101 Z1996 101),(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3179,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z797,Z4056,Z797,Z797⟩,Z1507,Z2359⟩,⟨⟨Z265,Z3433,Z265,Z265⟩,(R Z983 u81 81),Z1598,Z2589⟩,⟨⟨Z519,Z3663,Z519,Z519⟩,Z1154,(R u44 Z1836 44),(R u120 Z2791 120)⟩,⟨⟨(R Z670 u69 69),Z3885,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1340,(R u120 Z2049 120),(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3232,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z822,Z4104,Z822,Z822⟩,Z1532,Z2394⟩,⟨⟨(R Z348 u69 69),Z3505,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1026,(R Z1632 u28 28),Z2641⟩,⟨⟨Z545,Z3755,Z545,Z545⟩,Z1193,(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨Z715,Z3918,Z715,Z715⟩,Z1390,(R u44 Z2175 44),(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z152,Z3268,Z152,Z152⟩,⟨Z921,Z4130,Z921,Z921⟩,Z1551,Z2421⟩,⟨⟨(R u65 Z434 65),Z3563,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1066 85),Z1724,Z2667⟩,⟨⟨(R u44 Z569 44),Z3810,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u120 Z1226 120),(R u101 Z1939 101),(R u120 Z2908 120)⟩,⟨⟨Z753,Z3946,Z753,Z753⟩,Z1433,(R u44 Z2230 44),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3124 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,Z4024,Z782,Z782⟩,(R u85 Z1481 85),Z2325⟩,⟨⟨Z183,Z3337,Z183,Z183⟩,Z956,Z1583,(R u57 Z2490 57)⟩,⟨⟨Z496,Z3618,Z496,Z496⟩,Z1128,Z1808,(R u120 Z2690 120)⟩,⟨⟨Z645,Z3866,Z645,Z645⟩,(R Z1311 u28 28),Z2009,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z808,Z4063,Z808,Z808⟩,Z1513,Z2371⟩,⟨⟨Z287,Z3445,Z287,Z287⟩,Z990,Z1603,Z2593⟩,⟨⟨Z528,Z3716,Z528,Z528⟩,(R u85 Z1159 85),Z1850,(R u120 Z2795 120)⟩,⟨⟨Z684,Z3895,Z684,Z684⟩,(R Z1363 u28 28),(R u120 Z2054 120),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z827,Z4111,Z827,Z827⟩,Z1538,Z2402⟩,⟨⟨Z378,Z3512,Z378,Z378⟩,Z1032,Z1638,Z2645⟩,⟨⟨Z550,Z3763,Z550,Z550⟩,(R Z1206 u56 56),Z1905,Z2849⟩,⟨⟨Z721,Z3928,Z721,Z721⟩,Z1421,Z2188,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z158,Z3276,Z158,Z158⟩,⟨Z925,Z4138,Z925,Z925⟩,Z1556,Z2427⟩,⟨⟨(R u65 Z446 65),Z3569,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1078 21),Z1751,(R u120 Z2674 120)⟩,⟨⟨Z592,Z3820,Z592,Z592⟩,Z1235,Z1958,(R u57 Z2914 57)⟩,⟨⟨Z757,Z3953,Z757,Z757⟩,Z1437,(R u44 Z2240 44),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u121 Z3143 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z787,Z4033,Z787,Z787⟩,(R u85 Z1490 85),Z2343⟩,⟨⟨Z187,Z3385,Z187,Z187⟩,Z968,Z1587,Z2554⟩,⟨⟨(R Z507 u106 106),Z3635,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u21 Z1132 21),(R Z1814 u97 97),Z2697⟩,⟨⟨Z651,Z3875,Z651,Z651⟩,Z1325,Z2029,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z88,(R Z3206 u128 128),Z88,Z88⟩,⟨Z813,Z4069,Z813,Z813⟩,Z1517,(R Z2378 u106 106)⟩,⟨⟨(R Z296 u69 69),Z3463,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1002,Z1608,Z2613⟩,⟨⟨Z532,Z3726,Z532,Z532⟩,(R u85 Z1169 85),(R Z1866 u108 108),(R Z2804 u117 117)⟩,⟨⟨Z698,Z3903,Z698,Z698⟩,Z1367,Z2064,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3258 u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z897,(R (R Z4115 u42 42) u106 106),Z897,Z897⟩,Z1542,Z2412⟩,⟨⟨Z402,Z3519,Z402,Z402⟩,Z1038,Z1646,Z2650⟩,⟨⟨Z556,Z3783,Z556,Z556⟩,(R u120 Z1217 120),(R u37 Z1911 37),(R u120 Z2888 120)⟩,⟨⟨Z728,Z3932,Z728,Z728⟩,Z1425,(R Z2217 u108 108),(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z163,(R Z3288 u56 56),Z163,Z163⟩,⟨Z929,Z4145,Z929,Z929⟩,Z1560,Z2434⟩,⟨⟨Z459,Z3575,Z459,Z459⟩,(R u21 Z1085 21),(R (R Z1760 u97 97) u106 106),(R u120 Z2678 120)⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,(R u57 Z1248 57),(R u37 Z1971 37),(R u57 Z2919 57)⟩,⟨⟨Z770,Z3965,Z770,Z770⟩,Z1441,(R u44 (R Z2245 u42 42) 44),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3158,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z792,Z4050,Z792,Z792⟩,Z1501,(R Z2351 u42 42)⟩,⟨⟨Z191,Z3427,Z191,Z191⟩,Z972,Z1592,Z2579⟩,⟨⟨Z515,Z3645,Z515,Z515⟩,(R u21 Z1142 21),Z1822,Z2772⟩,⟨⟨(R Z665 u69 69),Z3881,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1336,(R u120 Z2045 120),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3210 u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z818,Z4076,Z818,Z818⟩,Z1524,Z2385⟩,⟨⟨Z331,Z3489,Z331,Z331⟩,(R Z1015 u28 28),(R Z1628 u28 28),Z2619⟩,⟨⟨Z541,Z3742,Z541,Z541⟩,Z1182,(R Z1870 u108 108),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z702,Z3911,Z702,Z702⟩,Z1384,(R u121 Z2106 121),(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z146,(R Z3262 u128 128),Z146,Z146⟩,⟨Z903,(R (R Z4122 u42 42) u106 106),Z903,Z903⟩,Z1546,Z2416⟩,⟨⟨Z406,Z3525,Z406,Z406⟩,(R u21 Z1044 21),(R Z1656 u128 128),Z2657⟩,⟨⟨Z560,Z3789,Z560,Z560⟩,(R u120 Z1221 120),(R u101 Z1934 101),(R u120 Z2901 120)⟩,⟨⟨Z748,Z3940,Z748,Z748⟩,Z1429,(R Z2221 u108 108),(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z175,Z3321,Z175,Z175⟩,⟨(R Z934 u81 81),Z4152,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1565,Z2465⟩,⟨⟨Z470,Z3589,Z470,Z470⟩,(R u85 Z1105 85),Z1775,Z2682⟩,⟨⟨(R Z616 u108 108),Z3854,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u121 Z1271 121),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z774,Z3971,Z774,Z774⟩,Z1446,(R u37 Z2287 37),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z3112 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z779,Z3979,Z779,Z779⟩,Z1470,(R u101 Z2317 101)⟩,⟨⟨Z180,Z3327,Z180,Z180⟩,Z945,Z1572,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z486,Z3615,Z486,Z486⟩,(R u85 Z1110 85),Z1799,Z2687⟩,⟨⟨Z622,Z3862,Z622,Z622⟩,Z1305,(R u101 Z1997 101),(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3180,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z4057,Z804,Z804⟩,Z1510,Z2365⟩,⟨⟨Z284,Z3437,Z284,Z284⟩,(R Z985 u81 81),Z1599,Z2590⟩,⟨⟨Z520,Z3665,Z520,Z520⟩,(R u85 Z1156 85),Z1845,(R u120 Z2792 120)⟩,⟨⟨Z671,Z3886,Z671,Z671⟩,Z1341,Z2050,Z2946⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3233,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z823,Z4105,Z823,Z823⟩,Z1533,Z2398⟩,⟨⟨(R Z349 u69 69),Z3508,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1029,Z1634,Z2642⟩,⟨⟨Z546,Z3756,Z546,Z546⟩,Z1194,(R u101 Z1891 101),(R u120 Z2840 120)⟩,⟨⟨Z718,Z3919,Z718,Z718⟩,Z1391,(R u44 Z2177 44),(R u57 Z3001 57)⟩⟩,⟨⟨⟨Z153,Z3270,Z153,Z153⟩,⟨Z922,Z4132,Z922,Z922⟩,Z1552,Z2424⟩,⟨⟨(R u65 Z437 65),Z3564,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1728,(R Z2668 u56 56)⟩,⟨⟨(R u44 Z574 44),Z3816,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u120 Z1227 120),(R u101 Z1940 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z754,Z3949,Z754,Z754⟩,Z1434,(R u44 Z2231 44),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z3132 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z783,Z4025,Z783,Z783⟩,(R u85 Z1482 85),Z2329⟩,⟨⟨Z184,Z3339,Z184,Z184⟩,(R Z957 u17 17),Z1584,(R u121 Z2516 121)⟩,⟨⟨Z497,Z3619,Z497,Z497⟩,Z1129,Z1809,(R u120 Z2691 120)⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,(R Z1312 u28 28),Z2011,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z809,Z4064,Z809,Z809⟩,Z1514,Z2375⟩,⟨⟨Z288,Z3446,Z288,Z288⟩,Z993,Z1604,Z2594⟩,⟨⟨Z529,Z3719,Z529,Z529⟩,(R u85 Z1166 85),Z1851,Z2796⟩,⟨⟨Z687,Z3896,Z687,Z687⟩,(R Z1364 u28 28),Z2055,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3237,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z883,Z4112,Z883,Z883⟩,Z1539,Z2404⟩,⟨⟨Z396,Z3514,Z396,Z396⟩,Z1035,Z1640,Z2646⟩,⟨⟨Z551,Z3775,Z551,Z551⟩,Z1213,(R u37 Z1906 37),Z2850⟩,⟨⟨Z722,(R (R Z3929 u42 42) u106 106),Z722,Z722⟩,Z1422,Z2196,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z159,Z3277,Z159,Z159⟩,⟨Z926,Z4139,Z926,Z926⟩,Z1557,Z2428⟩,⟨⟨(R u65 Z447 65),Z3570,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1080 21),Z1754,Z2675⟩,⟨⟨Z597,Z3821,Z597,Z597⟩,(R u57 Z1239 57),(R u37 Z1961 37),(R u57 Z2915 57)⟩,⟨⟨Z761,Z3954,Z761,Z761⟩,Z1438,(R u44 Z2241 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u121 Z3144 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z788,Z4038,Z788,Z788⟩,(R u85 Z1493 85),Z2344⟩,⟨⟨Z188,Z3395,Z188,Z188⟩,Z969,Z1588,Z2562⟩,⟨⟨(R Z510 u106 106),Z3639,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u21 Z1133 21),(R Z1817 u97 97),Z2753⟩,⟨⟨Z654,Z3876,Z654,Z654⟩,Z1326,Z2042,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3207 u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z814,Z4070,Z814,Z814⟩,Z1518,(R Z2380 u106 106)⟩,⟨⟨(R Z297 u69 69),Z3465,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1011 u28 28),Z1610,Z2615⟩,⟨⟨Z534,Z3727,Z534,Z534⟩,(R u85 Z1170 85),Z1867,Z2806⟩,⟨⟨Z699,Z3906,Z699,Z699⟩,Z1372,(R u57 Z2080 57),(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3259 u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z898,(R (R Z4116 u42 42) u106 106),Z898,Z898⟩,Z1543,Z2413⟩,⟨⟨Z403,Z3521,Z403,Z403⟩,Z1039,Z1649,Z2651⟩,⟨⟨Z557,Z3784,Z557,Z557⟩,(R u120 Z1218 120),(R u37 Z1913 37),(R u120 Z2889 120)⟩,⟨⟨Z731,Z3933,Z731,Z731⟩,Z1426,(R Z2218 u108 108),(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z172,Z3317,Z172,Z172⟩,⟨(R Z930 u81 81),Z4146,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1561,Z2435⟩,⟨⟨Z460,Z3577,Z460,Z460⟩,Z1102,(R (R Z1763 u97 97) u106 106),(R u120 Z2679 120)⟩,⟨⟨(R Z613 u108 108),Z3833,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u57 Z1251 57),(R u37 Z1972 37),(R u57 Z2921 57)⟩,⟨⟨Z771,Z3966,Z771,Z771⟩,Z1442,(R u44 (R Z2247 u42 42) 44),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3160,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z793,Z4053,Z793,Z793⟩,Z1503,(R Z2352 u42 42)⟩,⟨⟨Z192,Z3428,Z192,Z192⟩,Z979,Z1595,Z2580⟩,⟨⟨Z516,Z3649,Z516,Z516⟩,(R u21 Z1143 21),(R u44 Z1823 44),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z666 u69 69),Z3882,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1337,Z2046,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z819,Z4077,Z819,Z819⟩,Z1527,Z2388⟩,⟨⟨Z334,Z3495,Z334,Z334⟩,Z1016,(R Z1629 u28 28),Z2626⟩,⟨⟨Z542,Z3747,Z542,Z542⟩,Z1187,(R u37 Z1873 37),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z705,Z3915,Z705,Z705⟩,Z1385,(R u121 Z2109 121),(R u121 Z2981 121)⟩⟩,⟨⟨⟨Z147,Z3263,Z147,Z147⟩,⟨(R Z904 u17 17),(R (R Z4123 u42 42) u106 106),(R Z904 u17 17),(R Z904 u17 17)⟩,Z1547,Z2417⟩,⟨⟨(R u1 Z408 1),Z3528,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1657 u128 128),Z2661⟩,⟨⟨Z564,Z3792,Z564,Z564⟩,Z1222,(R u101 Z1936 101),(R u120 Z2904 120)⟩,⟨⟨Z749,Z3943,Z749,Z749⟩,Z1430,Z2222,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z176,Z3322,Z176,Z176⟩,⟨Z936,Z4153,Z936,Z936⟩,Z1566,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z471,Z3591,Z471,Z471⟩,(R u85 Z1106 85),Z1785,Z2683⟩,⟨⟨(R Z617 u108 108),Z3858,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u121 Z1274 121),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z775,Z3972,Z775,Z775⟩,Z1447,(R u101 Z2304 101),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3117 57),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,Z3980,Z780,Z780⟩,(R u85 Z1475 85),(R u101 Z2320 101)⟩,⟨⟨Z181,Z3328,Z181,Z181⟩,Z946,Z1580,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z488,Z3616,Z488,Z488⟩,(R u85 Z1111 85),Z1800,Z2688⟩,⟨⟨(R Z640 u5 5),Z3863,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1309 u28 28),(R u101 Z1998 101),(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3181,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,Z4058,Z805,Z805⟩,Z1511,Z2369⟩,⟨⟨Z285,Z3439,Z285,Z285⟩,(R Z988 u81 81),Z1600,Z2591⟩,⟨⟨Z522,Z3668,Z522,Z522⟩,(R u85 Z1157 85),Z1847,(R u120 Z2793 120)⟩,⟨⟨Z677,Z3888,Z677,Z677⟩,Z1358,(R u120 Z2051 120),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3234,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z824,Z4106,Z824,Z824⟩,Z1536,Z2399⟩,⟨⟨(R Z352 u69 69),Z3509,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1030,Z1635,Z2643⟩,⟨⟨Z547,Z3757,Z547,Z547⟩,Z1199,(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨Z719,Z3922,Z719,Z719⟩,Z1392,(R u44 Z2179 44),(R u57 Z3002 57)⟩⟩,⟨⟨⟨Z155,Z3271,Z155,Z155⟩,⟨Z923,Z4133,Z923,Z923⟩,Z1553,Z2425⟩,⟨⟨(R u65 Z441 65),Z3566,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1076,(R (R Z1734 u33 33) u42 42),(R Z2672 u56 56)⟩,⟨⟨(R u44 Z580 44),Z3817,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u120 Z1228 120),(R u101 Z1941 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z755,(R (R Z3950 u42 42) u106 106),Z755,Z755⟩,Z1435,(R u44 Z2232 44),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3137 121),Z35,Z35⟩,⟨Z785,Z4026,Z785,Z785⟩,(R u85 Z1487 85),Z2332⟩,⟨⟨Z185,Z3341,Z185,Z185⟩,(R Z959 u17 17),Z1585,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z499,Z3620,Z499,Z499⟩,(R u21 Z1130 21),Z1811,(R u120 Z2692 120)⟩,⟨⟨Z648,Z3873,Z648,Z648⟩,Z1313,Z2022,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3204,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z810,Z4067,Z810,Z810⟩,Z1515,(R Z2376 u106 106)⟩,⟨⟨Z291,Z3456,Z291,Z291⟩,Z996,Z1605,Z2601⟩,⟨⟨Z530,Z3721,Z530,Z530⟩,(R u85 Z1167 85),Z1854,Z2797⟩,⟨⟨Z694,Z3897,Z694,Z694⟩,(R Z1365 u28 28),(R u120 Z2056 120),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3255,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,Z4113,Z894,Z894⟩,Z1540,Z2409⟩,⟨⟨Z400,Z3515,Z400,Z400⟩,Z1036,Z1643,Z2647⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,(R u120 Z1215 120),(R u37 Z1908 37),(R Z2858 u117 117)⟩,⟨⟨Z723,Z3930,Z723,Z723⟩,Z1423,Z2207,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z160,Z3280,Z160,Z160⟩,⟨Z927,Z4140,Z927,Z927⟩,Z1558,Z2430⟩,⟨⟨(R u65 Z450 65),Z3572,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1081 21),Z1757,Z2676⟩,⟨⟨Z602,Z3823,Z602,Z602⟩,(R u57 Z1242 57),(R u37 Z1969 37),(R u57 Z2916 57)⟩,⟨⟨Z764,Z3959,Z764,Z764⟩,Z1439,(R u44 Z2242 44),(R Z3074 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u121 Z3150 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z789,(R (R Z4039 u42 42) u106 106),Z789,Z789⟩,Z1496,Z2345⟩,⟨⟨Z189,Z3412,Z189,Z189⟩,Z970,Z1589,Z2563⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,(R u21 Z1140 21),Z1818,Z2770⟩,⟨⟨Z657,Z3879,Z657,Z657⟩,Z1328,(R u120 Z2043 120),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3208 u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z815,Z4071,Z815,Z815⟩,Z1519,(R Z2381 u106 106)⟩,⟨⟨(R Z298 u69 69),Z3467,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1013 u28 28),Z1614,Z2616⟩,⟨⟨Z538,Z3729,Z538,Z538⟩,(R u85 Z1171 85),(R Z1868 u108 108),Z2823⟩,⟨⟨Z700,(R (R Z3907 u42 42) u106 106),Z700,Z700⟩,Z1373,(R u57 Z2083 57),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3260 u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z899,(R (R Z4117 u42 42) u106 106),Z899,Z899⟩,Z1544,Z2414⟩,⟨⟨Z404,Z3522,Z404,Z404⟩,Z1040,(R Z1654 u128 128),Z2655⟩,⟨⟨Z558,Z3786,Z558,Z558⟩,Z1219,(R u101 Z1932 101),(R u120 Z2892 120)⟩,⟨⟨Z735,Z3937,Z735,Z735⟩,Z1427,(R Z2219 u108 108),(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z173,Z3318,Z173,Z173⟩,⟨(R Z932 u81 81),Z4147,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1562,(R u44 Z2448 44)⟩,⟨⟨Z462,Z3578,Z462,Z462⟩,(R u85 Z1103 85),Z1765,(R u120 Z2680 120)⟩,⟨⟨(R Z614 u108 108),Z3835,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u121 Z1265 121),(R u37 Z1974 37),(R u57 Z2922 57)⟩,⟨⟨Z772,Z3969,Z772,Z772⟩,Z1444,Z2276,(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3172,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z794,(R (R Z4054 u42 42) u106 106),Z794,Z794⟩,Z1504,(R Z2355 u42 42)⟩,⟨⟨Z193,Z3430,Z193,Z193⟩,Z980,Z1596,Z2586⟩,⟨⟨Z517,Z3651,Z517,Z517⟩,(R u21 Z1144 21),(R u44 Z1829 44),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R Z668 u69 69),Z3883,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1338,(R u120 Z2047 120),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3226,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z820,Z4078,Z820,Z820⟩,Z1529,Z2390⟩,⟨⟨Z335,Z3500,Z335,Z335⟩,Z1020,Z1630,Z2630⟩,⟨⟨Z543,Z3752,Z543,Z543⟩,Z1188,(R u37 Z1875 37),(R u120 Z2837 120)⟩,⟨⟨Z710,Z3916,Z710,Z710⟩,Z1388,(R (R Z2112 u97 97) u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨⟨Z149,Z3265,Z149,Z149⟩,⟨(R Z906 u17 17),Z4125,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1549,Z2418⟩,⟨⟨(R u1 Z411 1),Z3540,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1060 85),(R Z1658 u128 128),Z2662⟩,⟨⟨Z565,Z3793,Z565,Z565⟩,(R u120 Z1223 120),(R u101 Z1937 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z751,Z3944,Z751,Z751⟩,Z1431,(R u44 Z2228 44),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z177,Z3323,Z177,Z177⟩,⟨Z941,Z4165,Z941,Z941⟩,Z1569,(R Z2483 u108 108)⟩,⟨⟨Z473,Z3596,Z473,Z473⟩,(R u85 Z1107 85),(R Z1787 u33 33),(R u120 Z2684 120)⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,(R u121 Z1277 121),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z776,Z3973,Z776,Z776⟩,(R u21 Z1449 21),(R u101 Z2310 101),Z3105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
