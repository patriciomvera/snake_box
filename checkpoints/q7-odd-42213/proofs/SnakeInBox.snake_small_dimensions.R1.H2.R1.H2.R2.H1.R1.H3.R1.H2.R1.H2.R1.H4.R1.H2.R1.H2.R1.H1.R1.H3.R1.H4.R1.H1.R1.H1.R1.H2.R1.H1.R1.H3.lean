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
private def s2753414 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732825) (lf 12080144436) (lf 35736342732825) (lf 35736342732825)) (lf 35738221912093) (lf 123710025195679)) (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 13422649416) (lf 100617059377319) (lf 100617059377319)) (lf 1630403) (lf 57731273498665)) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 7315628109) (lf 1908945)) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (lf 9002839869819446395028) (lf 122609976533143) (lf 16712114409))) (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 109963377180726) (lf 88521223381137) (lf 88521223381137)) (lf 139100905971869) (lf 53332690051105)) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727649128487) (lf 126458199326806) (lf 57727649128487) (lf 57727649128487)) (lf 1026932878448541828) (lf 15638241481)) (node (node (lf 17044108140551) (lf 125353990062096) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959783715618958) (lf 14966972615) (lf 679987)) (node (node (lf 981886983952621714) (lf 12080021539) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651925142) (lf 1549291054145536024) (lf 2072701))) (node (node (node (lf 9597689991) (lf 3522857) (lf 9597689991) (lf 9597689991)) (node (lf 1859747) (lf 123158187999296) (lf 1859747) (lf 1859747)) (lf 69823216672815) (lf 107598678058756990325784612)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 16644866148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4899528773) (lf 1958123)) (node (node (lf 100615582834823) (lf 10201235480) (lf 100615582834823) (lf 100615582834823)) (lf 97318390276241) (lf 123709085573265) (lf 1728691)) (node (node (lf 8117414157133615939732) (lf 15033720928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 68725718605909) (lf 14093884494345342271550))) (node (node (node (lf 22541666164741) (lf 3359031) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905424130181) (lf 15301640259) (lf 125905424130181) (lf 125905424130181)) (lf 1581121) (lf 108203214782563847118798886)) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 1695949) (lf 1957999)) (node (node (lf 2214797333) (lf 105563585773596) (lf 2214797333) (lf 2214797333)) (lf 12550856883) (lf 6107586579) (lf 8523800679)) (node (node (lf 8191075032088930599054) (lf 105564391079976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819341499) (lf 1135028616763637916) (lf 16980582593)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 117659824472116) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 123710025097375)) (node (node (lf 6198790635083801870468) (lf 3244363) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 139651399532616) (lf 127005875314855) (lf 127005875314855)) (lf 55530505183301) (lf 1621353596925313064)) (node (node (lf 86321931657363) (lf 86871082516496) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 15906480325) (lf 974965)) (node (node (lf 10404224882845128286226) (lf 109961766567966) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579116744491030) (lf 1108003719927611542) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 125356540198966) (lf 106113677861009) (lf 106113677861009)) (lf 1564735) (lf 15101321437)) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940892388331929636) (lf 138552827412566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 30238650327059) (lf 139647641436176) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622097) (lf 16040714383) (lf 2007267)) (node (node (lf 51129237069845) (lf 12885426211) (lf 51129237069845) (lf 51129237069845)) (lf 106115288719541) (lf 104576584825608357357961242) (lf 14020088513050675216444))) (node (node (node (lf 10134610055) (lf 3260715) (lf 10134610055) (lf 10134610055)) (node (lf 29139809902597) (lf 15772155968) (lf 29139809902597) (lf 29139809902597)) (lf 106115691372719) (lf 130307497435301)) (node (node (lf 6493974569610265067656) (lf 3539303) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 385069) (lf 15772467302) (lf 385069) (lf 385069)) (lf 114912455614661) (lf 68726792429645)) (node (node (lf 118208171532435) (lf 126454038577176) (lf 118208171532435) (lf 118208171532435)) (lf 11879653521) (lf 114912724066449) (lf 8389566549)) (node (node (lf 1302559) (lf 15436374118) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 53332555767837) (lf 17114587327))) (node (node (node (lf 79791760533807327459983364) (lf 3506487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 1597547) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779502624) (lf 108203214782563297027211302)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315267629) (lf 1794255) (lf 13503516619794991923246)) (node (node (lf 88520954929289) (lf 10469670940) (lf 88520954929289) (lf 88520954929289)) (lf 1482805) (lf 981902380672499858) (lf 7986798647)) (node (node (lf 8191210140077751713934) (lf 11274977320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16845889723) (lf 53332690034719) (lf 2040001)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 12080472116) (lf 53330676293649) (lf 53330676293649)) (lf 103916399665309) (lf 140202699579599)) (node (node (lf 42333143965709) (lf 3293521) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005875298439) (lf 15435874388) (lf 127005875298439) (lf 127005875298439)) (lf 97926090784102505085681668) (lf 128108608659625)) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 120407194837147) (lf 125354929586206) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503480342) (lf 5839167561) (lf 8523833403))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 16644489270) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 6913040483)) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716705222823) (lf 15033262176) (lf 101716705222823) (lf 101716705222823)) (lf 127007083520135) (lf 136904835670185)) (node (node (lf 47832446984199) (lf 10939990040) (lf 47832446984199) (lf 47832446984199)) (lf 35737416572945) (lf 53331750395977) (lf 2023651)) (node (node (lf 85837127663781805736230924) (lf 1597603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288719513) (lf 16846151899) (lf 16980484317))) (node (node (node (lf 13355901063) (lf 3211569) (lf 13355901063) (lf 13355901063)) (node (lf 55528894275589) (lf 13422362691) (lf 55528894275589) (lf 55528894275589)) (lf 140200551866527) (lf 9003056068993060733092)) (node (node (lf 7674638256168252850312) (lf 3309933) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1532077) (lf 2031723) (lf 1532077) (lf 1532077)) (lf 128106595147913) (lf 16980484325)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 15101206729) (lf 7852433461)) (node (node (lf 86441664369572614550765582) (lf 2031651) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9150449853405433594024) (lf 68725718556701) (lf 17114833145))) (node (node (node (lf 92919001325703) (lf 3277117) (lf 92919001325703) (lf 92919001325703)) (node (lf 30239724216359) (lf 16913031292) (lf 30239724216359) (lf 30239724216359)) (lf 12953559201) (lf 9076870068535266394310)) (node (node (lf 29139004465171) (lf 3441021) (lf 29139004465171) (lf 29139004465171)) (lf 11879686309) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 101715631349909) (lf 10469859356) (lf 101715631349909) (lf 101715631349909)) (lf 11363716796102272647188) (lf 102762974726246480931749908) (lf 16712130775)) (node (node (lf 35736342749213) (lf 126455112319016) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 69825498701855) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 88521357598865) (lf 139650057355316) (lf 88521357598865) (lf 88521357598865)) (lf 106115557138589) (lf 9371954918371161129118)) (node (node (lf 112710479126669) (lf 3490133) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322021408760414342) (lf 16912449620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 125907571875973) (lf 136904835915977)) (node (node (lf 810733704834072708) (lf 109960827043856) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040452263) (lf 7449862223) (lf 1007699)) (node (node (lf 120409073901723) (lf 138549069316126) (lf 120409073901723) (lf 120409073901723)) (lf 100617327796375) (lf 6510256201) (lf 17114816731))) (node (node (node (lf 1543577607) (lf 3375401) (lf 1543577607) (lf 1543577607)) (node (lf 811043) (lf 13087801408) (lf 811043) (lf 811043)) (lf 69823350956079) (lf 59930430971941)) (node (node (lf 927828394321764486) (lf 3457381) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128104447402121) (lf 139653010145376) (lf 128104447402121) (lf 128104447402121)) (lf 7896134315035445444742) (lf 909419)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 97318524493969) (lf 123709085573321) (lf 2056403)) (node (node (lf 103914386186381) (lf 1335380) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297241) (lf 9224371956933029675162) (lf 14093884496544902529118))) (node (node (node (lf 13745036271623) (lf 3424565) (lf 13745036271623) (lf 13745036271623)) (node (lf 95119098552453) (lf 14362001475) (lf 95119098552453) (lf 95119098552453)) (lf 9371810785588751548590) (lf 61029942616163)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (node (lf 1925295) (lf 17046683755) (lf 1925295) (lf 1925295)) (lf 1044945627757707400) (lf 16980484269)) (node (node (lf 1253401) (lf 10940022812) (lf 1253401) (lf 1253401)) (lf 92484965266054652776169490) (lf 1728595) (lf 16980549861)) (node (node (lf 105014032031887) (lf 17046683683) (lf 105014032031887) (lf 105014032031887)) (lf 4228358203) (lf 123709890863261) (lf 2089185))) (node (node (node (lf 110510650499205) (lf 3506497) (lf 110510650499205) (lf 110510650499205)) (node (lf 56627600613383) (lf 117661166649416) (lf 56627600613383) (lf 56627600613383)) (lf 565315) (lf 9076870068535266164902)) (node (node (lf 29138736029701) (lf 3383707) (lf 29138736029701) (lf 29138736029701)) (lf 15906218149) (lf 7315529805) (lf 1958065)) (node (node (lf 828750302635278484) (lf 139648446742556) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973625493) (lf 6376054855) (lf 17114783927)) (node (node (lf 53328528793625) (lf 138549740404776) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 69825364418591) (lf 3260675))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 13087703092) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 123710025162959)) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218610196615) (lf 15772221512) (lf 96218610196615) (lf 96218610196615)) (lf 1728707) (lf 57731273269289)) (node (node (lf 46732801122309) (lf 3539327) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 14027432133) (lf 1908913)) (node (node (lf 17044376608787) (lf 100066161770526) (lf 17044376608787) (lf 17044376608787)) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 16712114361))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 12214501430) (lf 106113677893785) (lf 106113677893785)) (lf 139100905906333) (lf 6510338081)) (node (node (lf 918828892453732493) (lf 3211615) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786647049) (lf 14362173526) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 15638241449)) (node (node (lf 30238650343447) (lf 15771762704) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 16040714439) (lf 111830139851395718072385586)) (node (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (lf 9076626847213796245654) (lf 1794139) (lf 68726792364093))) (node (node (node (lf 10134560903) (lf 3162411) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 107598678076771388835266596)) (node (node (lf 26940249612297) (lf 3424615) (lf 26940249612297) (lf 26940249612297)) (node (lf 8560118005452542083208) (lf 138553766936676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 40136939708425) (lf 1925347)) (node (node (lf 118207768879239) (lf 117657945423896) (lf 118207768879239) (lf 118207768879239)) (lf 11879686313) (lf 14027448465) (lf 9224480056518695862450)) (node (node (lf 8117414157133615939724) (lf 15301640227) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614280873) (lf 68725718605853) (lf 17114816735))) (node (node (node (lf 22541666230281) (lf 3408183) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413499013) (lf 15302418532) (lf 99517413499013) (lf 99517413499013)) (lf 11806208975238779502624) (lf 108202919607636519910162470)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 3288703013) (lf 1679555) (lf 69826438291535)) (node (node (lf 10330320810210796666888) (lf 10469531676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 14698602707) (lf 8523800663)) (node (node (lf 8191210140627843104918) (lf 11274838056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107355) (lf 1135030266232406172) (lf 2072801)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 123157382692916) (lf 35736342700049) (lf 35736342700049)) (lf 68723570745373) (lf 140202699612375)) (node (node (lf 7379454313395251101828) (lf 3293515) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774343) (lf 14362001492) (lf 127004935774343) (lf 127004935774343)) (lf 55531042054213) (lf 15638257893)) (node (node (lf 99516071190675) (lf 9663963152) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 13758931085) (lf 1007733)) (node (node (lf 10404369013426366930962) (lf 10603888670) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512784544503578662) (lf 1108007568553853078) (lf 8389615707))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (lf 35738356244535) (lf 15101321377)) (node (node (lf 43432789811215) (lf 3490145) (lf 43432789811215) (lf 43432789811215)) (node (lf 10920940888539839889416) (lf 139652339056726) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 113812943986823) (lf 16712016073)) (node (node (lf 47832446984211) (lf 85772107743256) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605737) (lf 8781650092566125265038) (lf 2007251)) (node (node (lf 51129505521685) (lf 12886237248) (lf 51129505521685) (lf 51129505521685)) (lf 101717107974313) (lf 14967087323) (lf 14020088513050138345532))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 55528894308389) (lf 16644571200) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 9003074085041039229124)) (node (node (lf 7674566190327676371080) (lf 3309929) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10994736881380318609442) (lf 16644882534) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 128106595147973) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 10201423896) (lf 118209782145171) (lf 118209782145171)) (lf 7084346957107568115856) (lf 15101206733) (lf 8389566517)) (node (node (lf 34636696870935) (lf 1925155) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184537) (lf 68725987057741) (lf 140204578824415))) (node (node (node (lf 84122371432583) (lf 3522871) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 2031683) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047604256) (lf 128108608413863)) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 1925327) (lf 17114718439)) (node (node (lf 101715631349911) (lf 117658213859356) (lf 101715631349911) (lf 101715631349911)) (lf 11363464594523139899412) (lf 6241820741) (lf 7986667575)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (lf 12550824091) (lf 69825498701911) (lf 16711950529)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 15772057652) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021045) (lf 122609976598687)) (node (node (lf 9887797121270329483268) (lf 3342673) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6715398561535624495238) (lf 876628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681079912863791333380) (lf 16712016103)) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (lf 11879702671) (lf 1695823) (lf 974931)) (node (node (lf 102814874558611) (lf 126454441230366) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 5839167513) (lf 8255135803))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 138550679928886) (lf 303139) (lf 303139)) (lf 35738356211743) (lf 106993846205060452603936802)) (node (node (lf 113811198713999) (lf 3375461) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318121824393) (lf 15772418144) (lf 97318121824393) (lf 97318121824393)) (lf 127008023109831) (lf 9150634525732254580904)) (node (node (lf 84023517438318590189256710) (lf 92369177608216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 53331750395921) (lf 2023635)) (node (node (lf 88521223397525) (lf 13422362659) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184567) (lf 14967070875) (lf 16980484285))) (node (node (node (lf 13356032135) (lf 3227955) (lf 13356032135) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 13423370312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015642808479) (lf 9003074083391570215076)) (node (node (lf 7674638256168252833928) (lf 3342701) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1925293) (lf 2031851) (lf 1925293) (lf 1925293)) (lf 128107132035269) (lf 15906676941)) (node (node (lf 118209782145159) (lf 139648178307096) (lf 118209782145159) (lf 118209782145159)) (lf 3557187603) (lf 123709085524113) (lf 16980582645)) (node (node (lf 105014166282395) (lf 2031779) (lf 105014166282395) (lf 105014166282395)) (lf 9150449853405433495704) (lf 68725718491165) (lf 2089213))) (node (node (node (lf 110511187370119) (lf 3375425) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628003282983) (lf 17046683715) (lf 56628003282983) (lf 56628003282983)) (lf 12953460897) (lf 9076870068535266394278)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 12685025453) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 101715094446217) (lf 15771861020) (lf 101715094446217) (lf 101715094446217)) (lf 93091568025196665124454420) (lf 1761367) (lf 16712130743)) (node (node (lf 53328528793629) (lf 11275165736) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026805) (lf 69825364451415) (lf 3195139)))) (node (node (node (node (lf 4630585349) (lf 3408153) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 9371954918370892693662)) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 17046683732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840311429) (lf 136904835915945)) (node (node (lf 1237015) (lf 9664364560) (lf 1237015) (lf 1237015)) (lf 12819226767) (lf 7449731087) (lf 1007667)) (node (node (lf 837756402579759250) (lf 139648580960286) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 6510256153) (lf 17114816699))) (node (node (node (lf 4764803079) (lf 3408169) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (lf 69823350956063) (lf 59930162274341)) (node (node (lf 927837190414786694) (lf 3506533) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716168319113) (lf 126459138850916) (lf 101716168319113) (lf 101716168319113)) (lf 8486430125394151096454) (lf 876643)) (node (node (lf 87421443301511) (lf 10201096216) (lf 87421443301511) (lf 87421443301511)) (lf 11879702697) (lf 14027448521) (lf 2056371)) (node (node (lf 121508719730843) (lf 14362001443) (lf 121508719730843) (lf 121508719730843)) (lf 106115288703145) (lf 1810525) (lf 14093884496544902529086))) (node (node (node (lf 22541129293831) (lf 3473717) (lf 22541129293831) (lf 22541129293831)) (node (lf 125905692598437) (lf 14362894422) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548574) (lf 61029942616103)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 1532067) (lf 17047576702) (lf 1532067) (lf 1532067)) (lf 1044949476249747592) (lf 15906480301)) (node (node (lf 1677910037) (lf 92369446043676) (lf 1677910037) (lf 1677910037)) (lf 12282405043) (lf 5839167571) (lf 16980549813)) (node (node (lf 122606218076303) (lf 17046986878) (lf 122606218076303) (lf 122606218076303)) (lf 4094124083) (lf 139103053652125) (lf 2089153))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628540203047) (lf 123158724870216) (lf 56628540203047) (lf 56628540203047)) (lf 680003) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 3408255) (lf 46730922074117) (lf 46730922074117)) (lf 12684992653) (lf 5436448781) (lf 16040730801)) (node (node (lf 828746454143238280) (lf 10603487262) (lf 828746454143238280) (lf 828746454143238280)) (lf 6936804533563976614036) (lf 6376054807) (lf 16577781975)) (node (node (lf 35736342749201) (lf 139649252048936) (lf 35736342749201) (lf 35736342749201)) (lf 35738221977645) (lf 69825364353055) (lf 3293443))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 109963242962996) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311901) (lf 140202833862871)) (node (node (lf 110512261177481) (lf 3162443) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338443943) (lf 16644636744) (lf 127005338443943) (lf 127005338443943)) (lf 1859779) (lf 57731139051561)) (node (node (lf 83417800140907063963435012) (lf 83572547584016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 15906513101) (lf 1712305)) (node (node (lf 32437673631771) (lf 105563719991326) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424645268) (lf 999917328870719638) (lf 16712016057))) (node (node (node (lf 10000343173) (lf 3293467) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938201) (lf 117659958689846) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697964) (lf 6510321697)) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727649128485) (lf 15772336214) (lf 57727649128485) (lf 57727649128485)) (lf 56630687899719) (lf 136904835899593)) (node (node (lf 30238247673863) (lf 16644177936) (lf 30238247673863) (lf 30238247673863)) (lf 35737416622121) (lf 13893165199) (lf 2023669)) (node (node (lf 18143888236565) (lf 12214255651) (lf 18143888236565) (lf 18143888236565)) (lf 9076653869361651826838) (lf 6376104027) (lf 14020088513050675347548))) (node (node (node (lf 11208302727) (lf 3195179) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 126456722931776) (lf 29140078370853) (lf 29140078370853)) (lf 69823216607263) (lf 107598678076773038304034852)) (node (node (lf 44533509398537) (lf 3457383) (lf 44533509398537) (lf 44533509398537)) (node (lf 8560118009301034123400) (lf 139653278580836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436416071) (lf 2056427)) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (lf 11879686289) (lf 123709085556937) (lf 2007157)) (node (node (lf 8117414155484147122316) (lf 15302156388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614280857) (lf 53332555767885) (lf 17114718431))) (node (node (node (lf 40134926016521) (lf 3424567) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 15436636262) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047702576) (lf 108203214755541699262988326)) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (lf 4094042157) (lf 1794253) (lf 69826438291503)) (node (node (lf 88520954929301) (lf 13087506460) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 14430134419) (lf 8523800631)) (node (node (lf 8191210140627843104910) (lf 13087604776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16845873339) (lf 1826911) (lf 2072769)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 53328528744465) (lf 125356405981236) (lf 53328528744465) (lf 53328528744465)) (lf 95509714816837451367415836) (lf 122610245099679)) (node (node (lf 15944059559941) (lf 3342667) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617059360903) (lf 15033172052) (lf 100617059360903) (lf 100617059360903)) (lf 55531042086981) (lf 136904835916005)) (node (node (lf 99516339626131) (lf 10939924496) (lf 99516339626131) (lf 99516339626131)) (lf 7449468943) (lf 14832738445) (lf 958515)) (node (node (lf 87421711769747) (lf 117658348077086) (lf 87421711769747) (lf 87421711769747)) (lf 11437512784544503578646) (lf 9076798001593970114710) (lf 8389615675))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454617) (lf 12214689846) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 1013431976714698912)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940892388331929608) (lf 125359358771296) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127008023060679) (lf 16712016041)) (node (node (lf 30238650327047) (lf 86871619387416) (lf 30238650327047) (lf 30238650327047)) (lf 26941055115281) (lf 1712209) (lf 2007219)) (node (node (lf 51131384569877) (lf 1597475) (lf 51131384569877) (lf 51131384569877)) (lf 101717107974297) (lf 14832853147) (lf 114852565098911132447113276))) (node (node (node (lf 13355835527) (lf 3326251) (lf 13355835527) (lf 13355835527)) (node (lf 55528088969221) (lf 138551351017536) (lf 55528088969221) (lf 55528088969221)) (lf 105015911309471) (lf 9003074085041039229092)) (node (node (lf 7674638247921714299016) (lf 3342697) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1433773) (lf 138553901154406) (lf 1433773) (lf 1433773)) (lf 110514274869385) (lf 13429720636300764741676)) (node (node (lf 100615985488007) (lf 15771828248) (lf 100615985488007) (lf 100615985488007)) (lf 1466419) (lf 123709085556881) (lf 7852564565)) (node (node (lf 86441664369572614550798358) (lf 1335403) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614182553) (lf 68725987057693) (lf 140204578824383))) (node (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113556504708) (lf 2031811) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187618913386528) (lf 127008828350631)) (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 1794243) (lf 16040911055)) (node (node (lf 101715094462601) (lf 123155772080156) (lf 101715094462601) (lf 101715094462601)) (lf 11363716799950764785700) (lf 6241820693) (lf 17114800375)) (node (node (lf 18144022470681) (lf 123156577386536) (lf 18144022470681) (lf 18144022470681)) (lf 16845856923) (lf 53332690001951) (lf 1843393)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357631633) (lf 16644472884) (lf 88521357631633) (lf 88521357631633)) (lf 139100906021021) (lf 140202699579551)) (node (node (lf 86321394720901) (lf 3391829) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486322024707362447522) (lf 1925204) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 125907840344261) (lf 15638257865)) (node (node (lf 99516339626117) (lf 105562780467216) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 5436465167) (lf 974899)) (node (node (lf 120407060603027) (lf 15771877406) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 6510272585) (lf 16980599003))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 139650191573046) (lf 319523) (lf 319523)) (lf 69823350956087) (lf 15504023779)) (node (node (lf 113810124955783) (lf 3391845) (lf 113810124955783) (lf 113810124955783)) (node (lf 128104984289447) (lf 16644833376) (lf 128104984289447) (lf 128104984289447)) (lf 118211393151111) (lf 1925227)) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681342992) (lf 53331750363153) (lf 2023603)) (node (node (lf 103914654638235) (lf 13423108168) (lf 103914654638235) (lf 103914654638235)) (lf 101717107875993) (lf 14698569883) (lf 9335178535360133824700))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 688195) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 9003074085041038983332)) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (node (lf 1433763) (lf 16912449643) (lf 1433763) (lf 1433763)) (lf 1044949476249747652) (lf 15906676909)) (node (node (lf 6715326495144419672198) (lf 86871887822876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 14027399313) (lf 16712114405)) (node (node (lf 122608365609119) (lf 16912449571) (lf 122608365609119) (lf 122608365609119)) (lf 9150449853405299277976) (lf 123709890977949) (lf 2089209))) (node (node (node (lf 110512261111943) (lf 3408193) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239321546759) (lf 17047249022) (lf 30239321546759) (lf 30239321546759)) (lf 7121298999747529801888) (lf 8781695141208057757862)) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 5436448837) (lf 1958125)) (node (node (lf 6789122479188201341064) (lf 16644276252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363716799950764670996) (lf 6376054867) (lf 17114783975)) (node (node (lf 18144022437905) (lf 15771959336) (lf 18144022437905) (lf 18144022437905)) (lf 35738222026781) (lf 69825364451359) (lf 3227907)))) (node (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954585) (lf 12214362166) (lf 123705863954585) (lf 123705863954585)) (lf 103915996946589) (lf 1843297)) (node (node (lf 112710479093893) (lf 3490135) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (lf 918844288368394372) (lf 128108608430249)) (node (node (lf 17044108140563) (lf 117657408552976) (lf 17044108140563) (lf 17044108140563)) (lf 16040583343) (lf 14027448519) (lf 811091)) (node (node (lf 981886983952629915) (lf 11274616867) (lf 981886983952629915) (lf 981886983952629915)) (lf 7010591510958326464662) (lf 5704851481) (lf 16846119099))) (node (node (node (lf 2617434119) (lf 3424553) (lf 2617434119) (lf 2617434119)) (node (lf 1368227) (lf 12885590080) (lf 1368227) (lf 1368227)) (lf 69823216705591) (lf 107598678076773038304280644)) (node (node (lf 927837191354318991) (lf 3539301) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 6789194545579406164104) (lf 15301697636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 100615985504407) (lf 13087473688) (lf 100615985504407) (lf 100615985504407)) (lf 11879702673) (lf 114912858284177) (lf 1859795)) (node (node (lf 6936696433977169445004) (lf 14362632278) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703129) (lf 53332555817045) (lf 14093884496544902398014))) (node (node (node (lf 13745036271621) (lf 3506485) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (lf 9371810785588751483038) (lf 61029808136231)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 1925307) (lf 16913465468) (lf 1925307) (lf 1925307)) (lf 1044949476249731208) (lf 139104127590573)) (node (node (lf 2214797335) (lf 98966515908636) (lf 2214797335) (lf 2214797335)) (lf 12550840499) (lf 6107603027) (lf 16443547829)) (node (node (lf 122608365592719) (lf 98967321215016) (lf 122608365592719) (lf 122608365592719)) (lf 4228341787) (lf 1135030266232520908) (lf 2072825))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540137479) (lf 125357748158536) (lf 56628540137479) (lf 56628540137479)) (lf 811075) (lf 1908841)) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 7315497029) (lf 1941713)) (node (node (lf 828750302635278472) (lf 10940039198) (lf 828750302635278472) (lf 828750302635278472)) (lf 9002857885867424759972) (lf 5839052823) (lf 16577781943)) (node (node (lf 53328528793617) (lf 100067638165556) (lf 53328528793617) (lf 53328528793617)) (lf 35738221977629) (lf 105784551419033653416149022) (lf 3326211))))) (node (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 12080283700) (lf 53328528777233) (lf 53328528777233)) (lf 68723570810925) (lf 123710025162911)) (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707719) (lf 138551887888456) (lf 100616656707719) (lf 100616656707719)) (lf 1613893) (lf 1621353597059530792)) (node (node (lf 83418980732527781374738436) (lf 85771570872336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 14832738501) (lf 1071986469257216176)) (node (node (lf 50029859676187) (lf 13087522846) (lf 50029859676187) (lf 50029859676187)) (lf 1499191) (lf 1108007568553951382) (lf 1121531563521933496))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938193) (lf 123157516910646) (lf 123705863938193) (lf 123705863938193)) (lf 9298023808194401632412) (lf 12986944728738600452128)) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 10920688686960707141640) (lf 16644751446) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 118211393167559) (lf 136904835899561)) (node (node (lf 47832447000599) (lf 138548129792016) (lf 47832447000599) (lf 47832447000599)) (lf 26941189333009) (lf 16040845519) (lf 2056437)) (node (node (lf 51129505521691) (lf 12215148598) (lf 51129505521691) (lf 51129505521691)) (lf 9076653868811560468630) (lf 6376087579) (lf 14020088513050675347516))) (node (node (node (lf 13355786375) (lf 3244331) (lf 13355786375) (lf 13355786375)) (node (lf 55528357437477) (lf 12885778496) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405495) (lf 128108474179749)) (node (node (lf 79724190736521) (lf 3506535) (lf 79724190736521) (lf 79724190736521)) (node (lf 8560118009301034107016) (lf 15435915366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512329) (lf 1941613)) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (lf 12953460905) (lf 14027432137) (lf 8389566565)) (node (node (lf 8117414157133615890572) (lf 15435874339) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288604825) (lf 68725987057749) (lf 17114718399))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436549) (lf 1925187) (lf 125906229436549) (lf 125906229436549)) (lf 1441187619047702560) (lf 108203214782563847118569510)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 3288702989) (lf 1695939) (lf 69826438094895)) (node (node (lf 101715094462613) (lf 109961632350236) (lf 101715094462613) (lf 101715094462613)) (lf 6863008549520194945170) (lf 14698569875) (lf 7986798679)) (node (node (lf 8191210140627843072142) (lf 109962437656616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12819325083) (lf 69825498701915) (lf 2040033)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 126455917625396) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 140202699612319)) (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 15301640276) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021381) (lf 128108608659657)) (node (node (lf 86321931657349) (lf 92368640737296) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 15906480269) (lf 1007735)) (node (node (lf 102815008792731) (lf 123155906297886) (lf 102815008792731) (lf 102815008792731)) (lf 11437512780695877238806) (lf 6510272597) (lf 8523833435))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 15772074038) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956091) (lf 1859683)) (node (node (lf 96217938927759) (lf 3539297) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920940892388331913224) (lf 126458870415456) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 118210990497927) (lf 15638012073)) (node (node (lf 47832447049751) (lf 10200834072) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605713) (lf 53331750412305) (lf 2056439)) (node (node (lf 85837127663781805736280084) (lf 1335363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 14967070931) (lf 14020088509751603462204))) (node (node (node (lf 11208417415) (lf 3178801) (lf 11208417415) (lf 11208417415)) (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 8707908163813707907236)) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1417379) (lf 139653412798566) (lf 1417379) (lf 1417379)) (lf 114912455614601) (lf 13429788191944845393964)) (node (node (lf 118208171532423) (lf 16644243480) (lf 118208171532423) (lf 118208171532423)) (lf 3691421747) (lf 14027432081) (lf 7852564533)) (node (node (lf 86441664369572614550798350) (lf 1925283) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7084382990303170461848) (lf 68725718556749) (lf 9408965512754617893054))) (node (node (node (lf 110510650499207) (lf 3522875) (lf 110510650499207) (lf 110510650499207)) (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (lf 12953575585) (lf 131407143297191)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 7315365933) (lf 1925339) (lf 16040911023)) (node (node (lf 88520954912905) (lf 125354795368476) (lf 88520954912905) (lf 88520954912905)) (lf 11363716799950764785684) (lf 5704818709) (lf 16712130791)) (node (node (lf 18144022470673) (lf 125355600674856) (lf 18144022470673) (lf 18144022470673)) (lf 9224227824150620029082) (lf 69825498701903) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 138550545711156) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 8265145767599913156766)) (node (node (lf 95118293082253) (lf 3473749) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486285992611741450374) (lf 2031700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112713432342661) (lf 15638257833)) (node (node (lf 702645114753925252) (lf 13087408144) (lf 702645114753925252) (lf 702645114753925252)) (lf 11745419407) (lf 7449731143) (lf 1007715)) (node (node (lf 120407194820755) (lf 16644292638) (lf 120407194820755) (lf 120407194820755)) (lf 105015642841255) (lf 6510272537) (lf 16980598971))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 12885450816) (lf 417827) (lf 417827)) (lf 35738356146207) (lf 1876069)) (node (node (lf 113811198828687) (lf 3424613) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716168335497) (lf 138553498501216) (lf 101716168335497) (lf 101716168335497)) (lf 127008023044231) (lf 893035)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 12396576851988690042896) (lf 2056419)) (node (node (lf 121506572230805) (lf 688163) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297257) (lf 16846119067) (lf 2089087))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 1597524) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 1892455)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 1532079) (lf 16913358972) (lf 1532079) (lf 1532079)) (lf 936859236700815496) (lf 16980484301)) (node (node (lf 7896026205551422750854) (lf 10469269532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405331) (lf 15101206673) (lf 16712114357)) (node (node (lf 87421577519247) (lf 16912769148) (lf 87421577519247) (lf 87421577519247)) (lf 1531963) (lf 139103053766813) (lf 17114800353))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540153895) (lf 13422461000) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 9076843046387410583718)) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (lf 11611185293) (lf 6241787981) (lf 1958097)) (node (node (lf 720660063086346376) (lf 138548935098396) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447589) (lf 5839151127) (lf 17114783959)) (node (node (lf 35736342749209) (lf 16644374568) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 69825364418639) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954577) (lf 13087719478) (lf 123705863954577) (lf 123705863954577)) (lf 139100905971885) (lf 6510338141)) (node (node (lf 112711552966797) (lf 3227993) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663461) (lf 125358687682646) (lf 26940786663461) (lf 26940786663461)) (lf 1026930679425286276) (lf 16712016101)) (node (node (lf 30238247673875) (lf 123154966773776) (lf 30238247673875) (lf 30238247673875)) (lf 16040452239) (lf 14966989007) (lf 811059)) (node (node (lf 981886983818403986) (lf 11275624488) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653869361651925158) (lf 6510157849) (lf 9372081034554964132026))) (node (node (node (lf 4764917767) (lf 3457321) (lf 4764917767) (lf 4764917767)) (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (lf 69823216705567) (lf 107598678076773038304280612)) (node (node (lf 927837191354310790) (lf 3359079) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8560118009301034123428) (lf 15772450916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 1941739)) (node (node (lf 118208171548823) (lf 109961363914776) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 15101206735) (lf 1859763)) (node (node (lf 8117288054694580748428) (lf 15033172003) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184565) (lf 68725987057755) (lf 14093884496544365527102))) (node (node (node (lf 22541129293829) (lf 3522869) (lf 22541129293829) (lf 22541129293829)) (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588483047582) (lf 108203214782563847118798918)) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430754) (lf 17047683198) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 1677910025) (lf 100066027552796) (lf 1677910025) (lf 1677910025)) (lf 12148170899) (lf 5704933395) (lf 2023543)) (node (node (lf 7010483411371519295630) (lf 100066832859176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 94905178124558541550665754) (lf 1135030266232520860) (lf 16980582625))) (node (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (node (lf 88859811084653856798556166) (lf 126457259802696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1614019) (lf 57731273498697)) (node (node (lf 29139004465157) (lf 3473791) (lf 29139004465157) (lf 29139004465157)) (lf 15906218125) (lf 5167947789) (lf 1941681)) (node (node (lf 828750302635262088) (lf 92369580261406) (lf 828750302635262088) (lf 828750302635262088)) (lf 9002857885867424759956) (lf 103367511432038389123694614) (lf 16577650871)) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 123710025195735) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b8e0f8843308cd 0xe761ce87350749 0xdee1bd872d0709 0x98e08a8263083a) (w 0xdea1c2c35b0741 0x1ef21d2c11504ba 0x1d942218ae58f12 0x1c4c38c87bc95cf)) (q (w 0x1cc03e80148e27 0x22d647788b495d3 0xdba575c50b0141 0x2bb61a7875101fa) (w 0x2b9a577c8f910c1 0x23bc4764af18be2 0x71257ac8a915e7 0x195257bc50b0a0e))) (q (q (w 0xe2a327c64f0e52 0x954165844104e2 0x1fc43fb882f108e 0x1d9400087ef0fea) (w 0xc7e18f80ba8cab 0x66e0d980dd0335 0x6fc0e383e30341 0x1ef438d838c8367)) (q (w 0x201c47e8869105f 0x226e44d889d1006 0x4bc44ec34f0719 0xd941b1845895f3) (w 0x2bf63bb858695f7 0x1dec25d4aff827e 0x23da580c5850b0e 0x2c164758b0391f2)))) (q (q (q (w 0x17e4583c7a90f7a 0x6f2584c7890ec6 0x52585c18d021a 0x162a586c1350276) (w 0x129c2c2c5850e66 0x3d41b74b0f8c06 0x292c1e689e09623 0x1d5c3ad8adc9627)) (q (w 0x2c5e10e817c962b 0x5f258cc3c702f9 0x18c432f4b1b8436 0x282c3ef8a16963b) (w 0x23bc43a4b1f942a 0x2c8e1e58b129643 0x27da443c8e9110d 0x2c4e5898b23078e))) (q (q (w 0x2c8e47b88f9114d 0x237640588dd0e45 0x2c961e083c513ed 0x152593c8e510b1) (w 0x2bbc42a4055895e 0x1de422b83a09653 0x225647788949657 0x1b443254b2d9152)) (q (w 0x2cc64058854965f 0x12b43bd82890ced 0x22ae45688aa9667 0x118c59acb2110ad) (w 0x22ac3134b3786d6 0x2cee3bf83a09673 0x162259ec8a90c4d 0xf244a74b3f895a))))) (q (q (q (q (w 0x2c4e58989331272 0x2c944ee83cd1429 0x1854257858a964b 0x12bc2c2458b8eee) (w 0x2d0e21a87bc9683 0x136a5a2c8f910e5 0x88c4aa4b478aa2 0x2d2e57788729693)) (q (w 0x1c3443b8b2706e9 0xdfa59bcb3708c6 0x204c0994b4d8e6a 0xcfe19f82de9027) (w 0xe2a5a7c21303c1 0x1c341b54b5190c2 0x1dc4555436b86ea 0x2d2c23543758eda))) (q (q (w 0x201e403882696a7 0x222a413c753152d 0xb2c26f884b114a 0x2d5e14383a296ab) (w 0x1e1a5acc35f06fd 0x12bc00a4b5b8d62 0x2d7e12b837a96bb 0x21325b0c4290741)) (q (w 0x2c62426c2cb0ffe 0x25a451e89e90446 0x1c4e38985709633 0x1e1c5b1c72b0b11) (w 0xe825b2c771095e 0x14c1614b678ef2 0x2dae143839c96d3 0x2bfa5b6c71f0c81)))) (q (q (q (w 0x2c8c5734aff8c2a 0x238c40a4b238c4e 0x25a40888a06902b 0x2dc639683a296df) (w 0x2dce26c850309b5 0x215a5bac2f105bd 0x29b400a4b7791de 0x1d843344a6d93a6)) (q (w 0xed41e68a308cd3 0x279c1e68a8496f3 0x2df6257858896f7 0xe725bfc42106fd) (w 0x113c16f4b818502 0x2d165a288f69707 0x1c842b84b8588d6 0x22b444c4b8786e6))) (q (q (w 0x2e262e389509133 0xb1a5aec48116b9 0x1d042c44b8b868e 0x894109898e971b) (w 0x8ec11e82c2971f 0x2e4e2ff8b409723 0x22fa5cac6070b09 0x1e3c3de4b9791f2)) (q (w 0x1ccc3a083a28f1f 0x2e6e06e81de9733 0xb2a5cec7790745 0xf3455a484b9096) (w 0xa2c1624b9f93da 0x148c3794ba18d3a 0x159c0ca85b89747 0x88c088817e974b)))))) (q (q (q (q (q (w 0x25f44c38014974f 0x4fc0a1813912fb 0x296c586898c930f 0xe8a4c3c987137a) (w 0x8fc4d38b0d8efe 0x1d6c5bf4ba9847a 0x74c074475b86b6 0x50409b801496ff)) (q (w 0x1abc1a382c49757 0x2eb65a58466868f 0x23c25d7cb2711e1 0x2ebc3d44bb191ca) (w 0x2aaa5dac36b1767 0x119c21a8bb78faa 0x215c40088751773 0x28fc5ddc34f06de))) (q (q (w 0x1d3c14483c9144a 0x2ef62e687a88793 0x1f745558aa90f12 0x216440188f10faa) (w 0xf244f5824b06d6 0x12b454543c98e9e 0x2efe2cf859b14ee 0x2a7c10483fd0791)) (q (w 0xbc087865112d6 0x28241e58a3f0062 0xdba5e0c0eb078a 0x26341fe8ae3166a) (w 0x37408481df12d6 0x59c0b88bc1002a 0xd3c1e58a3f01d6 0xc5c1e28a09144a)))) (q (q (q (w 0xf341dc8293062a 0xcc448e40dd847a 0x21d4066846d02e3 0x200426684c9014a) (w 0x2a7c42b8651092a 0xff408083c906de 0x19b4335896b0412 0x5da052c751095a)) (q (w 0x24744c383c98106 0x2f060f5821103fe 0x70430d821915d5 0x1e543d98ba5038a) (w 0x65455487d10f62 0x125436384f10f5e 0x92c54f86510c9a 0x200442b88ed06da))) (q (q (w 0x2eec2b68bb910ea 0xd3c552861d0902 0x6560028bc10ea2 0xffc30dc7dd1551) (w 0x1413480a5032a 0x28941a78a3f13d6 0x2a2c3a880dd062e 0xee414982cd061e)) (q (w 0x8f425483cb079a 0x1dbc3c383c51412 0x19b42568bbf1286 0x29624080530cd6) (w 0x92c363864d153d 0x23b41b687af0486 0x2ee443a880110ae 0x1f7455485c707fe))))) (q (q (q (q (w 0x32206ec751069e 0x82448e896b012a 0x5406e81eb0422 0xc3c54580a515d2) (w 0xa4c51f8a09062e 0xf2c1e289eb144a 0x12043c383cd0772 0x19ac029823d0ede)) (q (w 0x12b45df89430cda 0x1ea43c48bb6814b 0xc8c0f5846c81bb 0x27ac04382c702fe) (w 0xdb407582430496 0x155448e419586de 0x19b619183310e0e 0xa9c0f5805702fd))) (q (q (w 0x190c363866d08da 0x92c1b580eb0ade 0xd3c512828913d6 0x22dc13781950e3e) (w 0x200c41d887510b2 0x37447688f11002 0x20c0be40dd87fe 0x19b63f48a3e832b)) (q (w 0x2a7c2e3878301ba 0x1d545548a091516 0x2943a287530eae 0x19bc33584ad1286) (w 0x166454540a5977e 0x1c1a3d8ca7901bb 0x166454c47b38d8e 0x1f0c3cf4aeb950e)))) (q (q (q (w 0x1f0e16c82d70b62 0x2e965028599140d 0x2a6a5dccaef11d5 0x23dc5788bbb8faa) (w 0x10cc23388731016 0x2e941ff898b03fe 0x2bfc39c87ce9783 0x18943d44bc38c2a)) (q (w 0x21cc4758bc588ce 0x1d941c5886111f2 0x2a6c5e3c789086a 0x1d2c1ff8bc11786) (w 0x25041e28aeb174a 0x1ea45dc838a9783 0x2ee63c484350eca 0x2f0e5dc87d51511))) (q (q (w 0xf145d28bc987fe 0x2bac49f87490b8e 0x24fa5e0cbc10b32 0x2f2e2cc8ba5078a) (w 0x2f364a083c5140d 0xc545e0834f1796 0x9bc11e83870526 0x24da5e0c29d00a6)) (q (w 0x27f25e5c935075e 0x2f2e5e583b9078a 0x2f3e4a083b91445 0x166449f83b91441) (w 0x288a5e0cbc1179e 0x2f025e8ca210b32 0x16644a04bc18fba 0xdb25eac93f17a7))))))) (q (q (q (q (q (q (w 0x23dc42c8ae50e2a 0x23ac478880b1006 0x179454487890f52 0xe8458084290f92) (w 0xd3c5e14bd7828a 0x29f41258bd717a2 0xffc13785990b8e 0x2f5e21a838a9787)) (q (w 0x19043ea87111536 0x20ec45c82ab098e 0x202c400880510c2 0xdb442a885710b6) (w 0x131e342824b069e 0x200c43a88f11789 0x1c4642b88591002 0x7ac405887308cd))) (q (q (w 0x3ac3de817911ee 0x1c441b6836b0e2a 0x1f242f28a9b0f12 0x5141d08b010852) (w 0x2a3c12584c71446 0xffc5ea8bc314ee 0x1d5c3aa8aeb174a 0x1cac39687450ea6)) (q (w 0x9bc2408bc10f0e 0x1fa451e44c780a6 0x20163d485c70e23 0x1664580c7e91475) (w 0xc5418784749783 0x2f065e0871088eb 0x2943d884b3098e 0x1dbc335866f177e)))) (q (q (q (w 0x10d45d6838a898f 0x16644f447b18eca 0x2dee1e68b7b1787 0x23b24f3cbc313cd) (w 0x2f0e2338b219642 0x171c580834f1791 0x2f1c5dd4b018b32 0xd3c580871107fe)) (q (w 0x2e944f3828917a2 0x1d143a9875715d6 0x131c5ea8b7b0f0e 0x19ac5df80a504de) (w 0xffc5e340a58ede 0x131e1a78a3d1536 0xdbc08d80eb02f5 0x200c4308859071e))) (q (q (w 0x201447588f11016 0x43c00a4803869e 0x2c64111817f01b6 0x21c401840912d2) (w 0x281c3c18745053a 0x25a2401c4610eae 0xfc420484750446 0x20145d7836c88eb)) (q (w 0x27a4149824b08ea 0x2a6c23087891006 0x9bc11e87d5098e 0x1d5454787830e8a) (w 0x1d5c5038a23069e 0x165453b8a230ed6 0x11d62c785971282 0x2ba4401c10f02fd))))) (q (q (q (q (w 0x2ba2402c1371756 0x20140be81790212 0x28f44b48223100b 0x2cf242cc3ff0812) (w 0x137442b852d1002 0x5fc075803106d6 0x2eac4c58ae90bda 0x246a574c13d026e)) (q (w 0x20c0758b370662 0xe840be81790852 0x25a42e6820915d2 0x2eea402c859100a) (w 0x1c6c3d4861f0f7a 0x215c476836d0e2a 0x21d4405880111ee 0x21da42bc46710e6))) (q (q (w 0x2eea574c83d11ca 0xe8409e898b0876 0x20140f588570852 0x92c42c87e9147a) (w 0x2a3c23a828913d2 0x1d5c3aa8783140e 0x8f4240872d0e8a 0x165c4a0859514ee)) (q (w 0x14c33580a50b1e 0x1f5426344758ede 0x2f3c5e683cb0e96 0x9bc54c84750f0e) (w 0x2942c785971282 0x2963ee876f0cd6 0x23d223ac79d0e85 0x1372263c7a91012)))) (q (q (q (w 0x2ecc1b648058a8e 0x1d2c20485cd10af 0x2c060ff892c90b3 0x1ba426f888711a9) (w 0x2cde3f483ce9633 0x7fc59ec43b08d5 0x23f4472886496f7 0x2eae3de838b10cb)) (q (w 0x211c5dfc8e30fe9 0x107c16f4bc58002 0x20f6472883c883f 0x222220fc413083d) (w 0x2efe26f8001177e 0x2f2640088ed0f51 0x1e9a5ecc34f06d9 0xd6c1c048ed91da))) (q (q (w 0x6442eb85b897b7 0x2f7e21a846a97bb 0x1d945f0c34f0715 0x105421182de97c7) (w 0x2f961258640882b 0x79c0f083e708b1 0x1ff63ff87fc88b3 0xb1a3ffc35f01d1)) (q (w 0xf0c12f864d0dfe 0x113417a82de97cf 0xd6c1c2838106fe 0x2fae1b0874297d3) (w 0xaa25acc10d16b1 0xd8416f4bed8496 0x2f8e21a8be297df 0x2eaa5f8c4351755)))))) (q (q (q (q (q (w 0x1e243b285f10886 0x92c342864097e7 0x2fde47587a897eb 0x119a5fccbc30f51) (w 0x2ff61b78bfb966a 0xb7a57cc76b15f1 0x2c843d3479b8f36 0xffc3a5846d17ff)) (q (w 0x200640088ec9803 0x2082476c0eb0389 0x3dc4ae48219012 0x1fdc3fa800081ef) (w 0x1fde4058b508feb 0x78a405c7550c95 0x158c23a4b51831e 0x301629687069807))) (q (q (w 0x2102603c35b06f9 0x202443548419012 0x302614282de90d7 0xb2a404c80910bd) (w 0x994603485f978a 0x2f6e1d78bda978b 0xb2a605c7d51431 0x1c7c1c54847908e)) (q (w 0x303e38b863c981b 0xb7a444c88909bd 0x104416f4c11881e 0x29244b08c13883a) (w 0x305e3ea8ada982b 0x30663ea87dd15c1 0x193260dc1910b71 0xbc1bf4c1d8da2)))) (q (q (q (w 0xbd617a837e983f 0x30863a880fd06e1 0x2f5a611c76517ad 0x2d4e3b2843516a6) (w 0x71a07bc0fd01ed 0xebc6034c25812a 0x30a61d78384984f 0x30ae3b281230721)) (q (w 0x30b6107820312c1 0x2f5c617c71b0f79 0x1fc43f7800097af 0x1fc60c681e28fdf) (w 0x20fa615c4431855 0x1b143cd483f91b6 0x8cc11b8c208f37 0x30c620284669843))) (q (q (w 0xe2240ec8e51039 0x21ea1c4c3910e2a 0x1c345fc4391898e 0x131e3c487b1086a) (w 0x30ce39687830741 0x1ea261acbad17c1 0x30e61b78c378e36 0x33a61dc7d51469)) (q (w 0x6340744c3d868a 0x23cc42e8c38987f 0x1dc0654c418e96 0x6340c9845c9887) (w 0x311e3ee8a98988b 0xd3c5f8c76517e1 0x312e47c88389893 0x5e2626c1eb02fd))))) (q (q (q (q (w 0x10cc5f04c4f8426 0x314e5fd836c98a3 0xfae1f683eb0e85 0xfb626f88871145) (w 0x1092443c3170191 0xc5c05d48a387c6 0x315e043817e98ab 0x6340f04c59879a)) (q (w 0x3176198846c98b7 0x1e1a62fc40912c1 0x318e1e28c618eae 0x2822608c4171821) (w 0x319649a8a070b26 0xe22633cb2906dd 0x31ae2358c699696 0x2a74636c5931519))) (q (q (w 0x29ea638c94518df 0x2514639ca8d0b3a 0x31de303862c98eb 0x194463cc5090c99) (w 0x31f628e862c98f7 0x29463fc7e71571 0x218447c88b29903 0x31661098c5890c3)) (q (w 0x1ef2640c7d51901 0xe82641c5f90876 0x2fa642c3b9027a 0x1aac3c34c87862e) (w 0x322e05780d09913 0x32360c2818716a9 0x1172647c8e511f9 0x19da648c2cd05a2)))) (q (q (q (w 0x324e3b7868d0c6a 0x309a5d8cbb1116d 0x160a60fc35b183e 0x162264ac5630bfe) (w 0x325e3bf814b0aca 0x326602880530745 0x326e37186e516a9 0x19ca64ec55109b9)) (q (w 0x1a643c34c9f8c6a 0x328e18a82969943 0x328a652c04502f9 0x16241d183a11932) (w 0x17e45734ca3828a 0x10242e88b86994f 0x239445b4b878202 0x32a63558a82916f))) (q (q (w 0x24a47bcb3111ed 0x323c461401d803a 0x231646d88c48127 0x5145d44b318cca) (w 0x312c45f4c8f9946 0x312e3558a76917f 0x8f41878141052d 0x200a651c39f0742)) (q (w 0x2a46464cab80fa 0x17942148ae48153 0x19145d887ac995b 0x225c42d8b868c8b) (w 0x225e46d88b88f5b 0x22e60be802502f1 0x1a3446dc7550f0d 0xa3c1cf4b878ede)))))))) (q (q (q (q (q (q (q (w 0x32c60c783ee995f 0x32ce31884870c81 0x32d6012802706f5 0x19da5bac31116e9) (w 0x1cfc1be4cb7808e 0x1cfc1c04cb98e52 0x1ff40004cbb8e52 0x6c40478c8c8ffb)) (q (w 0x2b2a646c1ef035e 0x1dec33b4cbd84ee 0xe8a65fc6350d16 0x2bc0f34cc18522) (w 0x33163b18c829987 0x2c22663c3e108b9 0x11545c14b098876 0x33262e887a89707))) (q (q (w 0x332e3ae82670701 0xd6c1c283150745 0x333e3188660999b 0xe12657c77d195d) (w 0x33346634cd18efa 0x12c426d4cc7870a 0xbd617a838099a7 0xe7257ec60515f9)) (q (w 0x1d0a66ac26f0852 0x1d245844cd787ca 0x11a2584c4050ba2 0x21f443d4cd98722) (w 0x336e481846910f7 0x34a66ecb830709 0x18c43324cdf8aae 0x2fa46634ce1894a)))) (q (q (q (w 0x2fa61ad837f199a 0x3372671c3311249 0x1d9c6704cdd8ef2 0x33963c487a899c3) (w 0x339e2a8869509b5 0x33a6022804b0191 0x230a675c04f073d 0x125432548c391ca)) (q (w 0x18d433848e58da6 0x1e2466d8c8299db 0x20b2677c7630876 0x1e243dd482d90fa) (w 0x33ce2588ce699e3 0x259a641c7891905 0x2e1267aca87080a 0x2caa67bcc830876))) (q (q (w 0x2b9267cc35b027a 0xbdc1354cfb8bf2 0x14a418f4cfd8056 0x14a60258c86863f) (w 0x33f262ac04b18a9 0x8f414c4c878476 0xa5611e82948533 0x1e7a1b3c23f06cd)) (q (w 0x1b04379479f8d8a 0x12f624084bc8de7 0x12e225dc4810975 0x120c2b444b98902) (w 0x128623f84a08ad3 0x127a24ec47f0939 0x8f4149449f88fe 0xa6e11e829a8527))))) (q (q (q (q (w 0x1b7a14bc23d052d 0x8ec13546df8d7e 0x9a611d826884d7 0x2e8a136c23b04d9) (w 0x1d5c6134ba38d82 0x30a63b98c28984f 0x33e25edc75717b5 0x8ec5ba4cf9875a)) (q (w 0x1b3e35b86ce96eb 0x9fa366c6b70d99 0x8dc1ac427f846a 0x124e23c849286b3) (w 0x1242129c23304a5 0x1ae4374449188f2 0x18ce35d86328dd3 0x162a12ac23304a9))) (q (q (w 0xef45d3458b829e 0x2e8603a8ba0974f 0x307a60ac9ab1829 0x1dcc6424c1f875e) (w 0x30ce3b98c32990b 0x338267ec76f1941 0x1d945a14ce18cfe 0x2fd63a78bf49687)) (q (w 0x1eb2641c7631905 0x1d8c67d47ad8e92 0x226e3b2889a99f7 0x19125d5c7651755) (w 0x1d8c67b46458e8e 0x326e35c8c9a99ef 0x323a5f3c75717cd 0x8cc32a4c8f870e)))) (q (q (q (w 0x1fee3fd80008cab 0x23f9c7f30001 0x210c16540018ff2 0x210e42282ca8ff3) (w 0xd62165c8490595 0x21b41ef435990a6 0xf7e43783de908b 0x137a424c88509bd)) (q (w 0x223426f48539116 0x16a645085a889bf 0x1c8a319c8b10c65 0x2384391486d91be) (w 0x20ae47c882a8e47 0x16a2422c8f91089 0x23bc43645a991de 0x207e456881e90db))) (q (q (w 0xf7a414c87d1051 0x239c3fc43df90fa 0x212647388488ff3 0x210a3f9c8e90fe5) (w 0x23a4319484391d2 0x20c647188308c67 0x227a437c8e31101 0x238c1ac487d91c6)) (q (w 0x646b800086b3 0x203a165c8d70595 0x2294412480f914a 0x22064528882904b) (w 0x1fea441c8a51121 0x229442947fb914a 0x139e273801490a7 0x52241c4830029)))))) (q (q (q (q (q (w 0x26b400a447f88fe 0x222e5348014910b 0x5223bc4770029 0x121400a44818902) (w 0x138e2718014890b 0x52276c4ed0029 0x298c00a488d93ca 0x227e52980149123)) (q (w 0x52450ca570029 0x29c400a48a59472 0x22c653a8014915b 0x5246bca5b0029) (w 0x299400a48df943e 0x238e49e801491c3 0x52473ca5f0029 0x245c00a48e99406))) (q (q (w 0x564b2801491df 0x13c2009c01309e1 0x2427848f99362 0x3e00784f08013) (w 0x2212278c9cf11f1 0x273444548858462 0x11de4d784769117 0x307a242c2410909)) (q (w 0x8e431948f98eae 0x22364cf888c8c67 0x227a448c9c51121 0x26e4450489f936a) (w 0x22964d588a49143 0x22c2456c9d71159 0x26f446b48b193b6 0x237e4d388de91af)))) (q (q (q (w 0x238a470c9c911c1 0x270447348e39262 0x23a64d188e891cf 0x52477c90d11dd) (w 0x1a9c5f3401592b2 0x245e3bf8c8e921b 0x24f61258b6d06d9 0x25da4acc07319e5)) (q (w 0x217a4b2c3fd07fe 0xdbc124835306a2 0x9c13549a786d6 0x24f24d6c38105ea) (w 0x24f63a78b77116a 0x24007801314d9 0x126426e49b195a6 0x273e3508551139b))) (q (q (w 0x27960a0813708fd 0x280e0a0813714d9 0x287e219812f0719 0xa2451cc77d0ced) (w 0xb0c178826c94a7 0x295e145869d1742 0x136a52dcb8316cd 0x2d5252fc5510d5e)) (q (w 0x190435b82e909fa 0x10cc51a4a638c7e 0x120426c4a658876 0x279609b814113ca) (w 0x2572534c25d0701 0x18f2538c3ff080a 0x2a40e84a75890e 0x2a60e880ab039a))))) (q (q (q (q (w 0x10cc1a78c6715f1 0x50409b88e896db 0x2f9e2cd8a969743 0x124260fc02f06f9) (w 0x321c0e3487f90fe 0x15745df4c8f86f6 0x9e442f4bbf8abe 0x47c3fa427984e6)) (q (w 0x1e3e2f3878e99e7 0x333a67fc10d1141 0xd746584d0184ee 0x18342b18bdc9a07) (w 0x5240744bdd8f2a 0x6341af8d058aca 0xd5c1c64d07821a 0xe8208fc11f1a13))) (q (q (w 0xea40a88d0b8896 0x28c44cb877f06b6 0x343e1d48c069a1b 0x103620682cb10e1) (w 0x2582438c2f104d5 0x1992688c915042a 0x34563188d1384ee 0x345e309860d1361)) (q (w 0x2400780131149 0x346e38d838a9a33 0x2b6c004800f1161 0x25403c80d29a3b) (w 0x2b404b80c89a3f 0xea61d483a09a43 0x33ca21fc43f0f79 0x48c1c64125824a)))) (q (q (q (w 0x348e0a78b4099e7 0x3496481882d0399 0x229c4358b03105d 0x1e9c56a482f915e) (w 0x1e92693c6b70d7a 0x53c5be4d298d7a 0x34ae309858496fb 0x1f3a696c78d0f51)) (q (w 0x53c5364d2f8eee 0xc143dd4d318292 0x233c3674d338606 0x213a69ac6b71092) (w 0x223a19ac3350ff2 0x160a424c5371092 0x1b3a427c77b095a 0x1adc694488f85d2))) (q (q (w 0xd661ac886c9a53 0x34b269bc2e50f5d 0xfc3324d3987ee 0xc141808cce9a77) (w 0x34ee01e8d3a9a7b 0xe2a69fc4f9111d 0x18c431e4d418852 0x223c42688d29a87)) (q (w 0x15543834d458d6e 0x352625686709a8f 0x119a6a5c6eb0d2a 0x10bc2334d4d87e2) (w 0x303e60787a69a9f 0x11fa1d4c35b0751 0x7c1554d518066 0x34de1748d369aa7))))))) (q (q (q (q (q (q (w 0xaba6aac6eb0f9d 0xea2030c24d00c2 0x8ec6a843a98efe 0x355e0a883a69aa3) (w 0x1ef268cca491a31 0x10dc2354d598bde 0x1adc35d863c9ab7 0x357e3c887ba9abb)) (q (w 0x35860588543019d 0x1b326b1c0130901 0x1ba26b2c85311a2 0x2444848d991b2) (w 0x353e1fb8d4e9acf 0x35a6192832b1095 0x35ae377828f0ce5 0x4c004800f11ad))) (q (q (w 0x2ba41564d6d954a 0x15544924d6f88d6 0x12bc0a985889ae3 0x21ec2334d738efe) (w 0x35de43b84669aeb 0x1efe3e0870f0f7d 0x26c23e0c46b168a 0x1ed26bcc5db0bae)) (q (w 0x5444cb47978f2e 0x35f604987be9af7 0x34c66988d170b09 0x2d0a65ec6951979) (w 0x2bbc581838d0e36 0x36063b48d009aff 0x1ef26c1c8bf0559 0x167c5424d859606)))) (q (q (q (w 0x1e945d8863c9b0f 0x13d63a386c909ea 0x1a0468085170cc9 0x145e13b87690c62) (w 0x1a54680c4ad09b5 0x14ec2a389b09b13 0x30ac4328af09b17 0x2f0e5e18ce49b1b)) (q (w 0x17c45704d8f886a 0x23e41354d919332 0x364e1d78757180e 0x91c20186cb0c89) (w 0x331c6488d92848f 0x3c6a846459852 0x364e43588c8998f 0x2fe62e6840517f1))) (q (q (w 0x214a5ffcbff08cd 0x47a6cac5ef0bce 0x179c4444d9790ca 0x1fdc41c45e78bde) (w 0x2b6c0098d1c9b33 0x366e3b287ba9a3b 0x359e55f800f1acd 0x1d945778b0317ad)) (q (w 0x367648187be97af 0x34626cfcb0315c9 0x19926d0c60d0c26 0x18c43b482771b06) (w 0x207c0b14d838d02 0x167c53b4da390d2 0x171c5194da58b36 0x129c2578d629b4f))))) (q (q (q (q (w 0x36a62cd898a9ac7 0x2fe2689c7691a25 0x36ae3a38789086a 0x2a6a6d6c33d019d) (w 0x2f9c3ea8daf8b36 0x14dc441884a9b63 0xd5436486cb0a2a 0x74469487a50c4e)) (q (w 0x20b457988ab071a 0x240c47d890110d6 0x3634573823504e2 0x48c2f887470f12) (w 0x288a28ac7650886 0xa8453a48838b36 0x11ac26a862f0f46 0x28f4256867708ce))) (q (q (w 0x171c548887b116a 0x9bc13b890311f6 0x1d1c6c68ae70a2a 0x145622185f1097e) (w 0x14543d1c59b1531 0x29d62cd8a8e8a2b 0x15546d9c59b1235 0x36c44418a750a2a)) (q (w 0x1e141d787710fba 0x14565f38da51b52 0x36a64398aef0719 0x20ba6bfc7651afd) (w 0x125c26e482f8eca 0x11b26dac5491b63 0x12b42c24db79642 0x36ee3ea8be69b73)))) (q (q (q (w 0x36f625386130b05 0x136a6dfc35d0705 0x370e2578dc180de 0x37165b984a109b1) (w 0x371e5f383af1105 0x35fa6e4c59b1141 0x1e426d4d7f886a 0xc641494dcb8aaa)) (q (w 0x36ca6e6c6770ce2 0x6f26e7cdc91b96 0x347c0c8833d1826 0x2a544b48009042a) (w 0xb42cd8555000e 0x1e426e84970062 0xb7a6d9cdb30aaa 0xd140198c151b7e))) (q (q (w 0x32c06984dd015e 0x155403c8115012a 0x292448a89611a22 0x36cc6e44c15800e) (w 0x25a2688cdcf094e 0x34466888d070b36 0x34426d9c0791b69 0x1bc5b94d118f0a)) (q (w 0x36d654a891b001e 0x1bc6dfc55509b5 0x184c2cd8db49b93 0x53c5be85850ac6) (w 0x2a6a6dac771095e 0x2a3c51e8a991b56 0x36d468887dd0b36 0x369428a8dbb1b8e)))))) (q (q (q (q (q (w 0x371228acbe70f0a 0xa426a4d118112 0x186429d8dab89b6 0x5542c485850ac6) (w 0x2a426dacd11000a 0xcc46c18dbb8b36 0x9dc6c64dcf80c6 0x26145268a4f148a)) (q (w 0x373e25184ad1b9e 0x14ec6e8c4a109a9 0x16142b1861909c2 0xc6e280430b12) (w 0x1f5453a8dcf1b6a 0xa7430e81590fba 0x36946e380c10ee2 0x14545f38785075e))) (q (q (w 0x35fc439846a94eb 0x46c6d78db5886a 0x36be2c185890bca 0x10d413b86811add) (w 0x166c6e7ca9b1522 0x1cf42b18dcd1ace 0x18c14e83311b5e 0x158c2c14d67800a)) (q (w 0x151c6b38da11a32 0x5646888dab0a76 0x2a3a060c0c1053a 0x18c198859b1b9e) (w 0x359e2cd8a3c9a23 0x11433b8d119a22 0xc5be8dc50e7a 0x12b468840c18182)))) (q (q (q (w 0x371c3b887d50182 0xebc3c2851514ea 0x31aa060cbe71b4a 0x9dc6b7451584ee) (w 0x29d660f837e8f0b 0x1dc43ab80c11911 0x135a060cbe71b4a 0x307e03c84970a92)) (q (w 0x34463328d930711 0x36be25781530b09 0x135a6e3c5650905 0x373e24180450942) (w 0x3026e9c7890f71 0x2292060cbe70fd2 0x341c48a8dcb1b92 0x12bc60a84809b97))) (q (q (w 0x341c4d587571b96 0x80c61689850d56 0x1fa410681f9041e 0x3065f38da50182) (w 0x33a0fcc099038d 0x1f02101c33d015e 0x21da106c5f10876 0x166c54549ab9186)) (q (w 0x136a060c0c1182b 0xca46ad4c2d8946 0x372e69e846a9ab7 0x1da4218827b0715) (w 0x34401180ce9bab 0xcbe197846c8047 0x94a6ebc60b0b05 0x1a54338425385da))))) (q (q (q (q (w 0x1ddc6a54dd98dd6 0x48c21983889a97 0x320664086729bb7 0x37763b687b70ce2) (w 0x177a6efc3ff0f4d 0x189a2efc5e309ca 0x4441bf45e38a66 0x78418d80ba9bc3)) (q (w 0x13a430080bb83c6 0x116c16b845e9bc7 0x116e2568c9685af 0x117e03e811302fd) (w 0x15c2660c77d1981 0x379e45d8de59132 0x12ea6f4c14502f1 0x1b1c3274deb808e))) (q (q (w 0x32de0228cb69bdb 0xdca6f7c6d30c9d 0x2bd43134df19012 0x37ce0a2858695eb) (w 0x2f263c48bc911f5 0x37d62e6840915ca 0x16226fbc07702fd 0x120a6fcc1451732)) (q (w 0x1a9446d4dfb80e6 0x37fe3558c629bfb 0x161c700c5210975 0x1dc42b28e038b12) (w 0x381e09d817c9c0b 0x5ea704c06b0432 0x5fa705c0570236 0x5e2706c1790086)))) (q (q (q (w 0x9943264e0f827e 0x43c4464e118daa 0x2943394e138212 0x114c6424e158ce2) (w 0x386631a864c9c2f 0x386e34686351015 0x3876057830f0191 0x30a270fc76315c9)) (q (w 0x33ae1ad877319d6 0x3852710c04f052d 0x388e3b7868d0c6a 0xa5a712c4ad09a9) (w 0x10245834e27861e 0x2c1e3a887890ba2 0x2f12714c0930f75 0x4546654bc5883a))) (q (q (w 0x100c69b846c9c57 0x1d5431a87429a6f 0x38be2cc8a549c5b 0x1f9c52e4e3194a2) (w 0x38d603d88029c67 0x296471bc58f14a9 0x38ee03e89ce9c73 0x38f620285d11785)) (q (w 0x19c26aac7751aa9 0x23745fb4e3f8952 0x11f423d834f07fe 0x31f63018c7c97ef) (w 0x35220d9c09d0365 0x21c1e84e418ef6 0xdba721c17702f2 0x86c0bc4e458202))))))))) (q (q (q (q (q (q (q (q (w 0x392617c82689c8f 0x2cfa725c08702f5 0x15446d54b3f8ef6 0x12b426c4e4d895a) (w 0x37466d58dd09c9f 0x2f925adc3cd16b5 0x29525f2c47d08f2 0x202445e4e518b36)) (q (w 0x161c29085889ca7 0x395e71b8a5c9cab 0xdfa72cc2190791 0x21541b74e5b878a) (w 0xefc1bf4e5d91ba 0x3946728893a9cbf 0xb12679c34f19e5 0x36a42334e618692))) (q (q (w 0x3996198846a9cc7 0x399e256869916e5 0x396a734c4971009 0x2eb46284e5b8eae) (w 0x2d0a5d6c43307fe 0x1f9c5354e6b8f12 0x39be2218cf29cdb 0x39c62c180510b0d)) (q (w 0x53c25ac4b50b09 0x10cc0ff846a9ce7 0x147c2b1800e9ceb 0x136c5b985890b0a) (w 0x39de022804f0ee2 0x297273cc49d0ca1 0x13c2c44e2f9c5e 0x37763758ddc9cf7)))) (q (q (q (w 0x39aa72fc7571cbd 0x1d2c1b74e7d8bd6 0x14ec26e4e7f869e 0xd3c4364e818942) (w 0x3a163038d229d07 0x135a743c5450c59 0x119a744c545092a 0x15940744e8b83ee)) (q (w 0x3a3609c810b06be 0xb1c161833b0535 0x2c3c5c9800e9d1f 0x12d60a184b49727) (w 0x3a245c94e918c06 0x2e4e0398143095e 0x1942744c3f10381 0x21c26d4e938c6a))) (q (q (w 0x1dec25686789d2b 0x18b274cc69d1d2f 0xe3274dc5d9042e 0x1a6c3c34e9d886a) (w 0x2f963a78be49d3f 0x1992750c3ff06d9 0x21ac6ce4ea3972e 0x3a962b28b3e9b3b)) (q (w 0x1dc46e68e770ced 0xe3273bc699095a 0x18d473b4ea78236 0x29746318e509d53) (w 0x39463b886ab1cda 0x1d943c485c717ed 0x1f745398a3714de 0x297450e87d50fd2))))) (q (q (q (q (w 0x394450087511cda 0x39b472b4a1d94aa 0x38ba50eca1d14b2 0x287650e8a511cda) (w 0x28de2a7809901a5 0x1aca539c6350c95 0x82423346b3853a 0x1cc28f84d697ef)) (q (w 0x5da717c1430b0a 0x28745354e5180e6 0x395e1dc88da943b 0x192a736c5630b0d) (w 0x1cac39e86511c92 0x28741dc8a6a9c93 0x3ab6039817c9d57 0x1dcc46d4eaf8282))) (q (q (w 0x3ac650e8eab14d6 0x3ac2759c22502f1 0xe9a758ca6b0d3e 0x147c30c4eb58efe) (w 0x12bc26b81d50f92 0x158c0398eaf1b5e 0x1a645ad8917052e 0x1dfc3c38315072e)) (q (w 0x16140ea817c9d6f 0x1f5464c80450c8a 0x5143bf82970fd2 0x37921cbc315072e) (w 0x2f944b188bb0b92 0x280423b80eb021e 0x13441ad836302f6 0x11ec2c48d73122e)))) (q (q (q (w 0x28740a2877f08f2 0x278c33e874d1d56 0x2e6475b83a09177 0x32845ad88bb0e82) (w 0x5143bf861d0f0e 0x3ac45308eab143a 0x294471b8a5914d6 0x15c245dca550b32)) (q (w 0x7ac0758627165a 0x13740be817b0a5a 0x179435880870b8e 0x161c59f891714de) (w 0x22ec395872d0ea6 0x29543a6859914a2 0x1dfc0a28eab14d6 0x11e423d8e3714b2))) (q (q (w 0x38cc7588a61143a 0x11ee04384dc88f3 0xe8a23cc47914d5 0x1cac59f48bb8512) (w 0xa4018817a92c7 0x1140238df893c7 0x139430c4a518efe 0x75425087c914c3)) (q (w 0x132c253817d1cae 0x325c1d08587099a 0x278c3b983630aca 0x1862265c3b9028a) (w 0xe8427087c903aa 0x1d042b18b991b9e 0x36bc75786a509a6 0x11dc5b28d73095e)))))) (q (q (q (q (q (w 0x26bc0a289e30996 0x29ac1dc877308f2 0x38c452e8e39143a 0x11de53587e714ba) (w 0x11e63b986a51cad 0xe02265c6f50c99 0x134e3ae825f0216 0x5f2596c08702f9)) (q (w 0xbdc1344be583d6 0x373e36a864c9943 0x2282718c3ff08cd 0x2a5400780090026) (w 0x11462288d029c67 0x340e08581131141 0x16142c384b71b8d 0x43c4504dc78ef6))) (q (q (w 0x1a7c72b4e378212 0xd741be4e398efe 0xcdc19f4eab84be 0xcfe3ba8670866f) (w 0x3ac628085a509bd 0x19e25f5c77d17d5 0x9a275bc6eb0eea 0xc3c1614eb98066)) (q (w 0x7fc4844ebb858e 0x83c5804ebd8422 0xb7c20a87969603 0x3cc08187fc8f2f) (w 0x3c00988e29d7f 0xb7a760c94d0012 0x4f405c4ec387c2 0x31541d8839d0092)))) (q (q (q (w 0x1ddc2b18dd68093 0x1e242048bbc8173 0x375e20387a8977b 0x1eba762c1450b09) (w 0x2ddc203836d05da 0x1f544ec4ec795e6 0x8cc11b8ea09d93 0x25ec5f989a49d43)) (q (w 0x8dc11a813f028a 0x8c43ab8be89d97 0x3a82118c7731396 0x26843a583ff17f6) (w 0x2fcc4d283b90462 0x8dc11a81ff0876 0x255a4e5c7b71352 0x8c410989a110b2))) (q (q (w 0x8cc11b83b902f2 0x21b43a489b68463 0x26ec3b885870ab2 0x218c5d585e50bd6) (w 0x26943b28c23086a 0x8e411b82350462 0x25ec3c487b71352 0x1f744ea42319396)) (q (w 0x3ac3f4823110b3 0x1f9c4df42319d92 0x2692118c2311397 0x2fee4bd813d17e2) (w 0x9c1ff8bdb1341 0x4dc43d888508ce 0x2fcc66289a51206 0x8dc11a81ff0876))))) (q (q (q (q (w 0x3b2c4dd87890086 0x3b2c4dd85eb17f6 0x27544df89d90f12 0x8d43ee87e70faa) (w 0x2fee3f489a9046e 0x10d42f58ae510b1 0x1d2c7504cc58ed6 0x26a46628ec89d43)) (q (w 0xe3c43589030fd2 0x331611b82350ed6 0x5fc75083c51341 0x26fc3ef821d13aa) (w 0xe3c4318b77198a 0x4fc4d289bb0ed6 0x26a411b8235027a 0x33165fd811b0fd2))) (q (q (w 0x218c5bb8ea110b1 0x216611a84330712 0x21545818c831d91 0x26ec3ee89d51d42) (w 0x25ec42c89a5028a 0x1fa44d4811b198a 0x27547658ec890b3 0x353472d4ea18fba)) (q (w 0x2694481835b10f6 0x276421d8bf31906 0x8d475089bb0faa 0x25ec3f489a9046e) (w 0x275442c89a1198a 0x5fc4e581eb0fba 0x2fec42c89a1078a 0xaf2118c0eb0462)))) (q (q (q (w 0x166c4e5485985e6 0x129433249cb936e 0x2fee11c82350ece 0x22d4320848b136d) (w 0x30a2662c2390466 0x128c0a28df9072e 0x23045fd86651376 0x270c4d98747198a)) (q (w 0x19f4356869f0d56 0xebc3b98239046a 0x1f744ea89cb125e 0x1f544ec89c70ec2) (w 0xebc3b987570f0e 0xebc3b98c60872f 0x16221cbc3970d26 0x54c5ab49cb828a))) (q (q (w 0x2fee3028ec496af 0x318614381410745 0x119a6a6c72b01d1 0xa3c64f4ea183e2) (w 0x32fe2568cbe993f 0x3b2e2ab822b01a1 0x27426a5c6351a95 0x29440be4397872e)) (q (w 0x352631a8d489d9b 0x1982767c7dd13a1 0x1d947644d7d9afa 0x26ca764c397134a) (w 0x15c03384a31b7e 0x231448582ab0cca 0x2d4c4338331107e 0x8d43ea89d91846))))))) (q (q (q (q (q (q (w 0x3b2411c8233046e 0x15cc060869f041e 0xf1449787e7137e 0xf0c4ce83bf1352) (w 0x2212033c397134a 0x8542aa8d071a3e 0x179448589571a46 0x2eac1918331080a)) (q (w 0x10d45a987b112f6 0x1f544ec87891b1a 0x8d403386831366 0x26741cb89a5046e) (w 0x83c76789d50786 0xefc4d487e7137e 0x1eea033c3c5125e 0x308c21a823990ca))) (q (q (w 0x269411b82350f12 0x221676789d5072e 0x1b8444286eb13b1 0x30403389c71c46) (w 0x26a449787e7137e 0xf0c1df83c5133a 0x1272033c5731d92 0x1d1c66248858a12)) (q (w 0x1a7c35589c31366 0x1dc43ab87870cfa 0x218c76789d500ce 0x26943ea89d91846) (w 0x19e11a8237072e 0x26a2485c6ad0f0d 0x19e03389578fd2 0x25ee3c485eb0f71)))) (q (q (q (w 0x27643c485eb17e1 0x269411b82350faa 0x26fc03389bb072e 0x255c76789d50fce) (w 0x1d742078eaa80cf 0x19c4e842358776 0xe5e29184b880cf 0x1ca4339440f8ce6)) (q (w 0x192c28284dc933b 0x1dcc1db87868a0b 0xdc4118892e934b 0x1d4411982371842) (w 0x395a118c0671342 0x1df464f42338ee6 0x24be3498ddc846f 0x26a63c488f50f51))) (q (q (w 0x276440483ff0b8e 0x1f5411889d5137e 0x26843a887dd0fce 0x19e4ab89b700ce) (w 0x8c6395872d122d 0x3a9248bc13f189d 0x128c59849578272 0xcc24e49a190ce)) (q (w 0x89c2a98d1e9367 0x19e03389d0936f 0x18ca23bc4771275 0xebc675447d88fa) (w 0x24ee3b78e148c67 0x38b24ddc75d1789 0x1dfc5ab49bf8ede 0x271e35b8eb09387))))) (q (q (q (q (w 0x287a269c3c109a5 0x1dfc6fc49d18ed6 0x27660058e0493ab 0x2ef250fc1fb1ab5) (w 0xc52b4b318e96 0x2d5e21a8bd694af 0x13d25dec20917f1 0x7fc10644f589ee)) (q (w 0x13de3a38c0e841b 0x19e2322c3af0c89 0x134a33ac6750e62 0x1a046c044d386be) (w 0x25ee3b1897a8cf3 0x37d252bc07514ad 0x1dcc3224bc58e96 0x13640188dc48c8b))) (q (q (w 0x27dc042892497af 0x27dc03a8a6c97e3 0x303e3b08d7c97f3 0x30862de85c509bd) (w 0x18c4125874f0c81 0x327e0098cc6989f 0xf6406b8d3b10bd 0xaa41b8836d0606)) (q (w 0x21044048be1071e 0x9dc3b4834f10d6 0xb941b6430380ce 0x210440483030552) (w 0xaa2172c277069e 0x1a0469e830b1b32 0xc0e33c82770ed2 0x8469d80d70ff5)))) (q (q (q (w 0x2bbc1b88641071e 0x20ec41c8b77116a 0xe1c50e834f0e9e 0x1a0412587690c62) (w 0xdc242fc06704ee 0xd3c40482e50032 0x1c8a172c387143a 0x1fec248878b0abe)) (q (w 0x6c26184fd111e 0x22f4320863f14c6 0xaac154803b05ca 0x1fe444088cf10be) (w 0xe1c50e874f1096 0x9dc34086650a2e 0xd3c18186310ed2 0x19c33c86b90496))) (q (q (w 0x1e4c2b087228607 0x12445df87228ac3 0x222469a886f0f1a 0x21fa248c06709fa) (w 0x158439187ef0aba 0xba418184910f26 0x190431f84c309fa 0x28743a782e5117a)) (q (w 0x19e435c8517070e 0x1994155803b0552 0x18c43b482770d02 0x9441b8403b80ce) (w 0x12462cc8a3a85cb 0x1902261c597147d 0x13f63a783711ca6 0x378228bcc0d0cc1)))))) (q (q (q (q (q (w 0xa1c16145618782 0x1a5426c479380e2 0x50c09c88b090bf 0x2c001811890ff) (w 0x1ddc2b1858c8233 0x7a4109819e8b1b 0x2044082419f83ce 0x37da082c0670fde)) (q (w 0x42c0bc48818226 0x17b4555488f8272 0x17ac4cd45ed8be2 0x2a9a2f6c5ed131a) (w 0x22ea5dfca310ed6 0x30363968725076a 0xd3c1ff874b178d 0x331e20187a8998b))) (q (q (w 0x1192197c20b065d 0x10d43b2834f1b52 0xc6c17d8ec299d7 0x78c5a781bf0382) (w 0xe2c01e81328637 0x14c2c24d35871a 0x11c2c24d3d809e 0x5246e34d5b8086)) (q (w 0x35f600880050c0e 0x32563bd84ad1929 0x3606221812f0711 0x19c2f985f716a9) (w 0x15342a080088be7 0x15360338c8c8a83 0x269a646c0671935 0x19c13c49a780ce)))) (q (q (q (w 0x298e0338a6284f3 0x23f7c0670fdd 0x19c3f9400180ce 0x1ff603387fc8fe7) (w 0x1fea3fac0670fe9 0x19c42547fb80ce 0x2a603380a89097 0x211a426c0671099)) (q (w 0x19c3fc484780ce 0x210e03388428ff3 0x2d52165c0670595 0x19c6b44b5580ce) (w 0xcd603383349937 0x3512206c0670819 0x19c0924d4580ce 0x19e0338ebe824b))) (q (q (w 0x3a2a6b4c5ab0c2d 0x166c4f44d998876 0x30be38a8c2e9b53 0x9b26dfc6a71349) (w 0x137436886d90066 0x1b663578707058e 0xbc117810914d9 0xb141638555050e)) (q (w 0x5ec0be86af0db2 0x2a145538087028a 0x187423085990b1e 0xb1236cc3230dc2) (w 0x2a5a6eec071050e 0x253c56e8a310db2 0x10ec3df8ae50392 0x1dbc51546d98be2))))) (q (q (q (q (w 0x2b326f0c9a50f0e 0x378439487531276 0x18f428086269beb 0x93c5aa84890a62) (w 0x2a1456086e30dca 0x1a5c35786a31596 0x21d443c88b51156 0x122633e86b908d2)) (q (w 0x29b2298c599152d 0x8bc6fbc109021e 0x2a9c0a2817b02fa 0x38162c78a969bf3) (w 0x1c2c61781ff17f9 0x385621d85f10f7a 0xb1c1a48e051bf1 0x253c30e81c90f26))) (q (q (w 0x37e436c84889bf3 0x1efc1b48461070e 0x1e4438b870b0f1e 0x11dc0ff82430f7a) (w 0x122236cc43b0be2 0x9bc16182bd0646 0x1efc36c8a3117c6 0x1e4438b870b0f1e)) (q (w 0x2bbc12185f10f7a 0x7fc21d846710e6 0x14c454246d988ee 0x1e5a716c0871bf3) (w 0x5dc313822f0b76 0x249432685330482 0x137c1a4833b0da2 0x2b0437182c10eb2)))) (q (q (q (w 0xb8c127827f0912 0x1ff4423883705c2 0x9bc18487f50ff6 0x2f8c08d80d7025a) (w 0x38b436c8b791afe 0x11844a78ad315ba 0x1efc35c861d0392 0x1c5c385878f15ca)) (q (w 0x3ac2f887bd0f22 0x2bbc00f8243053a 0x119c43c88ab10e6 0x11dc0ff843b1c2a) (w 0x1fec41b827e85c3 0x21c0a2817a8913 0x1e5e07e8a968db3 0xdb2170ce1505c2))) (q (q (w 0x1ef438582e1164e 0x35dc21d85f1185e 0x3522170c43b03fe 0x16cc07448378d1e) (w 0x16246b984811ac6 0x90439e84990b0e 0x1b44326864f0e7e 0x2b2c64684f30d42)) (q (w 0x1d6456986e1106e 0x2c9e0a28df90efe 0x35fc06b812d0ca9 0x38145538b271462) (w 0x9144a78add1582 0x30bc23b89f70496 0x1e3c57287bf0d72 0x10ec2f887bd0f22)))))))) (q (q (q (q (q (q (q (w 0x90c4398aef01d6 0x2ddc1b68797003e 0x7fc170846710ea 0x17c43de870b185e) (w 0x2692170ce150876 0x29dc51187978d62 0x9146d48a990ea6 0x62c18688230596)) (q (w 0x56c67981cd03a2 0x3f407680f50b3e 0x1ae40ff85f10876 0xc243fd884a81db) (w 0x35fc5f180d7025a 0x73657786b90be2 0x27e451983cd0db1 0x3ac127824b039a))) (q (q (w 0x9140e642cb803e 0x11e45ad8a3313f2 0x1dc41658ac30eaa 0x2a64575858f1552) (w 0x17c421d87bf12a2 0x2bbc07687dd003e 0x1e443df878f1056 0x10ec2f88ae50f7a)) (q (w 0x20ac57780ed08ee 0x1efc0ff846710e6 0x1ef43c8878f15ca 0xb8470a843b0be2) (w 0x1c2c61781ff18a6 0x3b621d85f10f7a 0x736606869b1349 0x2382165c0fd17f9)))) (q (q (q (w 0x1c4043807b13b2 0x27dc1258c5285c3 0x1cf433d82890db3 0x12b441b8b3f1582) (w 0x37e2411caa7028a 0x208c6fc4b27906e 0x361a411cacb1462 0xa24411894f1d32)) (q (w 0x28c45938ac10db2 0x288a36ccaa71596 0xf345fe893701fa 0x24ec39489a51bc2) (w 0xc8c60248238d36 0x21ec45584690c4e 0x139447a88f30dbe 0x161c64886190f52))) (q (q (w 0x1d4c61984a70b8e 0x2d6c5eb8df50e56 0x29fc0bd86b108f2 0x2a440a2859905c2) (w 0x2a841db8dbb1292 0x187423088231456 0x1d843b286d90e1e 0x3b43af87090ec6)) (q (w 0x17c461787bf0dc2 0x1edc0e4843b03fe 0x208e2cc8a9085c3 0x2522593c47914fe) (w 0x92c55d8b271b76 0x27aa4f8c9f11456 0x29f255dca9f0496 0x279c1258a8f0b32))))) (q (q (q (q (w 0x1e1c1ca8b3e964f 0x24ec39486750e7a 0x388c5938699095a 0x277c1258a28964f) (w 0x27c47118abb164e 0x1d9436c82e118a6 0x1d7c38487630ec2 0x1efc61786e101da)) (q (w 0x3b60ff85f10876 0xb863588087058d 0x5144e18c0d1c05 0x1cac53b85951516) (w 0x1bcc38346d98e5a 0x27c66ba89029387 0x3b60ff843b01da 0xbc617c82f10e0d))) (q (q (w 0x20ca406c7ef1019 0x8ca12ac2550ff6 0x1dbc56748338d4e 0x3c4734b278eda) (w 0x2de655980130012 0x1b94220823917c1 0x52c2c3423984f6 0xdc2602c5650efe)) (q (w 0x1b245aa4cf38496 0xb1401382be9a93 0x35de2ce8a969aeb 0x361e07e80f512d1) (w 0x3332604c23d1811 0x356c0bb4de1875a 0x12ec2c24df58286 0x7c12a4e159b8e)))) (q (q (q (w 0x117a12ac36d06de 0xdbc50c4e2d877a 0x395e3d4871b0f12 0x19da745c3ab180d) (w 0x3a663bd828b096e 0x2fba082c0d70209 0x1dcc1ce83a10502 0x40461c4bef876e)) (q (w 0x30e65798b770ba2 0x3a9608983ad1995 0x3912755c2ff0145 0x5fa758c75107fa) (w 0x3afe24e80290062 0x303245dc77d1175 0x1a2c3394c0d828a 0x3b260a283a29d87))) (q (q (w 0x3b3e0be80db02fd 0x2f82768c5911505 0x48c1c44ed384ee 0x17d46464ed584ee) (w 0x2b4a76bc7bb15ca 0x1dc46fe4ed98fd2 0x10f417783029db7 0x1d841a78ed306da)) (q (w 0x20e45cb8aef16ee 0x92c41d88b50c7e 0xe8276ec6810c62 0xaa2710c39f1c42) (w 0x163c5524edf9dba 0x236642688d89dc3 0x192a771c2430c99 0xb4c772c64d1d72)))))) (q (q (q (q (q (w 0x67a773c6c30d7e 0x3ba60058051009a 0x67a775c13502f1 0x67e005804f0096) (w 0x3292776c7e71565 0xec46f44ca5809e 0x1a4c49d8eec9bd3 0x3bbe36186c115a6)) (q (w 0x36d2778c14502f9 0x49e2f5820f024e 0x5dc08781090901 0x2e642c34db58442) (w 0x3bce09e8b169733 0xd6c1cf4ef5810e 0xbac177863e9def 0xbbe09f817485d7))) (q (q (w 0x213277cc7d515a5 0x119277dc3f307f6 0x19c4e34efd966a 0x339413e86e300cf) (w 0x1eec5a1836f0f4e 0x2c0c5bb8af317c2 0x1194439887515de 0x1d443b08435069e)) (q (w 0x11724e3c3ff0f12 0x1cb41cf83a3027a 0xb7416c8773134a 0x271c56b4eff879a) (w 0xe0408884269e03 0x163c7764f0386fa 0x1e1c3b88aa5152a 0x2b4c1e187571e0b)))) (q (q (q (w 0x28bc3ee8f009e0f 0xc8c5338eff152a 0x2b6c7778ac91492 0x284c76c8ad31df2) (w 0x166c5594eff9e0e 0x3c064a687e7152a 0xe7a77fcad31dfe 0x163c54a4f078e5a)) (q (w 0x1d547824f09954a 0x3c2c1e28f009e17 0x302785c7551dce 0xf3c3f38ab3024e) (w 0x29241c38323129a 0x3b7a093c9f51db2 0x1a0413b824b0e9e 0x284c1e281269dbf))) (q (q (w 0x27d47858abf1dbe 0x3c141918eef1592 0x2afc76f8a130eae 0x3bbc56483231e16) (w 0x20c26d412793ea 0xd441a982789e0b 0x20f41b680610552 0x21d443b86cb16ee)) (q (w 0x1a04125846d1802 0x83c3c483ff0e96 0x3b9c5598ad7157e 0x1ad43c187e70fba) (w 0x2b24524832314ce 0x284c76c89f51dde 0x11740a88ee080c3 0x2acc71083a3152a))))) (q (q (q (q (w 0xb743c387e70e5a 0xb6476c8eff1dde 0x1844a646b58ee6 0x28bc35a83b9075e) (w 0x1863db8eff024e 0x204a093c48b189d 0x18456946b58fe6 0x4f40a2861680c3)) (q (w 0x1a2277c4ef09d6 0x166454a4069901a 0x18477c8ada8c2f 0x13be27787ce80c3) (w 0x1612030c70300c1 0x1cd41be47f3827e 0x37ac0bb480d8e4a 0x51414d48138b12))) (q (q (w 0x12f2533c17d194a 0xacc14b4ee180a6 0x14c73d42b3808a 0x3b9e02984ba9cf7) (w 0x3be63c387711e11 0xac415a8eff8eae 0x2b4a784cad300c2 0x3c245594f0b8fce)) (q (w 0x1f4456d4f099e16 0x11ac1ff843515ae 0x2924569832308da 0x84c65247d19db2) (w 0xac454a8eb112e6 0x2ddc1c382d90536 0x1da4628899510ea 0x21cc5778eef1592)))) (q (q (q (w 0x284c030826f069e 0x25ce76c8a491e12 0x25cc3e881eb1949 0x3bbc16c83870536) (w 0x3c2450980610562 0x5fc5eb8ed08fa3 0x13ac55284bd1066 0xa1c16c8eef0566)) (q (w 0xac43e88a2f152a 0x7ac5698061056a 0x3bbc15981eb14ce 0x25ce03082b105b2) (w 0x161c3e481d508b9 0x26940be872b1866 0xacc76c82dd028a 0xac415a82d91dde))) (q (q (w 0x1f44517877300c2 0x26ac67042dd95a6 0x2f5c2148a8308d2 0x2b24191817b1866) (w 0xac416c82b304de 0xb7425e8aa512e6 0x2afc2758eef050e 0x1d4c56b83ff1066)) (q (w 0x28bc03082b5134a 0x3c245098ad30fa2 0x13ba158ced91492 0x26546778adb0fae) (w 0xffc158813d0736 0x1b144d2875315ae 0x3b6452483230d82 0x3c245098061056a))))))) (q (q (q (q (q (q (w 0x2b4c3e88a2f0ee6 0xac616e8aa512e6 0x3c0215ac59b1dd9 0x2b4a158cad30562) (w 0x38244ca42b5856a 0x1f9c56d8ab301da 0xffc14b834b0faa 0xb4c1dc87dd15ae)) (q (w 0x18416c82b1052a 0x3b645248ad31dde 0x1e1a15ac2b5129a 0x284c3ab83af0e06) (w 0xac414a8773056a 0x2b4c777806105b2 0x22fc6674061952a 0x1dc43c342b197da))) (q (q (w 0x17941088626856b 0x4fc2aa85871246 0x163c2cc8aa51506 0x171c67288f31156) (w 0x3be4392872b152a 0x1b0403087070a5a 0x3b44ca874b0d7e 0x29243ee8ad707fe)) (q (w 0x284c3ea8adb0fd2 0x331460b40619dfe 0x28bc4fa8a1304ee 0x1841dc83cd078a) (w 0x1b0c360893b1592 0x1f7456b87e91492 0x2aca030cf011dda 0x18465487e70c2e)))) (q (q (q (w 0xb4e2f28d3c80c3 0xdb216cc3f108c9 0x1e1216ec24b0e9e 0x13425d434b886a) (w 0x1904129863c89d7 0x13be1a8836c84a7 0x1ee230bc3550715 0x233a35fc5ef0dc6)) (q (w 0x9e433246c18ff2 0x93424786408d87 0x19062178d5e849b 0x1fd2362c5530c59) (w 0xe123c2c84704ea 0x83c71847d18756 0x10e4217884a8ff3 0x22fe13783889067))) (q (q (w 0x1982479c08714bd 0xa7c5f049238e2e 0xc2c330494d88ca 0x1845694307860e) (w 0x34d4000881680c3 0x287c2978b548003 0x205e351826c8617 0x39924b9c363187d)) (q (w 0x1340f049958422 0x26ae3ac864c809b 0x1e9a4fac1030fe9 0xff41b54a138d96) (w 0x93c1b54a2f8496 0x100c5094a4987f6 0x297e67c898e9427 0x299e34a855109a9))))) (q (q (q (q (w 0x323a541c3551095 0x2a561de81110832 0x1d6e08883ad0eb5 0x2e7252fca5f144d) (w 0x88c54a4aa5875a 0x2ace1488676952b 0x111c224823d05bd 0x2afe03083a10746)) (q (w 0x2a92564c0191aa5 0x1a5475b4ad386b6 0xc9e193884695af 0x2b6e12283fb06d5) (w 0x195221fc791087d 0x1956125834f048a 0x1a2c3758635067d 0x2e763bc83a6867f))) (q (q (w 0x22225f6c3b102f1 0xc9a60bc5cf0b82 0x1a843274327865a 0x1a4155432d8da2) (w 0x1fd442383270602 0xfe4277406988ee 0x9e403482a8864f 0x1c6c3d2406988ee)) (q (w 0xaa61de837a84f3 0x3a2277c21d12a9 0xac6504c3f988a 0x31161fd84648057) (w 0x328611f823d073d 0x1dd431a86eb1d85 0x199e13b86669953 0x192a52fca5f1289)))) (q (q (q (w 0x4ac6844d358d16 0x28646548a0e8257 0x1b741344d09941a 0x6b40d584668dbb) (w 0x34d631a8d34835b 0x105216fc06105bd 0x184609441580c2 0x30460308c109827)) (q (w 0x2e0a5bac06116e9 0x18420f4b8380c2 0x2fa60308be8883f 0x296a66ec06119b9) (w 0x1840044a5b80c2 0x3e030800e8013 0x358a009c0610025 0x1845c94d5380c2))) (q (q (w 0x357e0308e769727 0x3aa219bc061066d 0x1842a04d6380c2 0xc6e030831a8a83) (w 0x2fba64fc061193d 0x1846044bef80c2 0x1e341aa88dc80c3 0x282c52f8ab89813)) (q (w 0x39de00488e894bf 0x25e2754c14d0739 0x257e4af895519f2 0x237a218c4311095) (w 0x22b275bc0090026 0x14e468e4ec38026 0x3c4704ed18a8a 0x327276cc0090026)))))) (q (q (q (q (q (w 0x39da776c0870d5e 0x373a73bc013001e 0x2232777c6a304b6 0x2d2277cc0090026) (w 0x18c431f4b498436 0x2d363928b4c9dff 0xdb2780c3ff0f5d 0x1a447494f098e36)) (q (w 0x240078ec28d23 0x95417184649d27 0xfec425425586da 0x89462b42e387e6) (w 0x3b0e78487a898af 0x3c2611f823b0701 0x3dc49581011269 0x2e3c277896c81ef))) (q (q (w 0x84c10c890689df 0x255411089089e17 0x1abc1624f0b9e16 0x304c5af4f0d8692) (w 0x2a925afc4551706 0x5045b54aa5850e 0x42408788e696d7 0x2d2410989849e1f)) (q (w 0x8b411289609693 0x1d7412f8e8a9e23 0x114c22682de9d17 0xc6e0c6831a9e27) (w 0x24ac086811511c5 0x16a63c585a89e2b 0xdb2552c35b1549 0x22ea127c3fb049e)))) (q (q (q (w 0x8ac4834f1786c6 0x3c77c4f19844a 0x3ade0078eb69df3 0x3aa2223c44705bd) (w 0xcdc1634ea9850e 0x8d612f82350d52 0x111a18dc1350635 0x205c16243378892)) (q (w 0x5344734447857a 0x4418d4817828e 0x2e062298b808637 0xb7a78dc087162d) (w 0x11925a8cf1316a2 0x44462b4d339a66 0x4f410e817898af 0x5340a38a6c9e3b))) (q (q (w 0x1a6c20786769e3f 0x89471a8ba0881f 0xaf41798b829743 0x135a790c779073e) (w 0x3372791c545092e 0x2afc5f44f259406 0x203255fc35b05ea 0x45a42cc25710b2)) (q (w 0x45e06d80030282 0x2b72793c7731d3d 0x265c5848f298fc6 0x3cae62b89751dea) (w 0x3cac796c7d915bd 0x5f47168a029e57 0x21c7958a4b045a 0x3cae4a78ab5150a))))) (q (q (q (q (w 0x3cac3b987571215 0x242e2c985910b1e 0x25741128ba102f9 0x1fac50c89ff1612) (w 0x2c7c77a87d71302 0x31945058a05010e 0x163c2c8890b142a 0xeac50a490b8ae6)) (q (w 0x242e4858a05876e 0x29b258fc0851e19 0x19ca5d0c1350276 0x17544d84ef58dde) (w 0xb7c3cd84509e1b 0x6346a6837e88a3 0x2e823cdc35f021a 0x2a144a7821d08be))) (q (q (w 0x26c26a6ca851e36 0x65c6f14f2b8c12 0x35360ac8d4c9bc7 0x2da2036c06d1a41) (w 0x23ce04388f30d5e 0x265c5b4cb091e59 0x2a1462b89751a9a 0x253c2c78ab50b22)) (q (w 0x23cc0ab4d218b26 0x292c1168b2d1d9e 0x353404385731a42 0x163c55a8591150a) (w 0x25d20abc593129e 0xd1a479cc5716d2 0x8b47678a6d194a 0x55c12e88f31496)))) (q (q (q (w 0x2a146a68997010e 0x253c2c78ab50b22 0x163c55a8f290b26 0x4d446f41579216) (w 0x23ce3568eba845b 0x19925b4cb051cd5 0x304c1bd462f8c5e 0x13847404c578222)) (q (w 0xb1402984bd1a43 0x304c12e833b1b8a 0x2e4408885610702 0x14c14d4561810e) (w 0xb0c1c0830f17ae 0x1cd404386b105c2 0x35363ab8b5b0ede 0x163c740c7e714f5))) (q (q (w 0x10d466c4ebb8b22 0x29043c485d1080a 0x2adc5138ab912da 0x5f40f5874d0fce) (w 0x2c244c84cd9810e 0x2ab44b78a431e36 0x11cc66c8ac3158a 0x144162817d0646)) (q (w 0x371469084bd00a6 0x24342b08d4d04ba 0x1cc439a876d0ede 0x3aec3588b5b010e) (w 0x1f742c787570ae6 0x3a7a239c1571216 0xc444245618ede 0xe04442c6510c9a)))))))))) (q (q (q (q (q (w 0xb7a485c7310e6a 0xdfc1bd835d04ae 0xd04036496f9826 0x33663f3894480db) (w 0x55c23985930b1e 0x17542ec801282af 0x35363f38a0a88e7 0x55c50a8e9f8b1e)) (q (w 0x136028804c82af 0x253a75dc6751595 0x55c59283c30b26 0x55c5928c65053a) (w 0x29b20abc29d0ae6 0x1f8c55a4c658216 0x3c362ec8f0c9e37 0x3cbe36984950c9d))) (q (q (w 0x3bd2798c5d112d9 0x34ca030c2df00c2 0x147425e4d338872 0x22ea799c4d909ba) (w 0x29b2793cf270e5a 0xa242074f35831a 0x2fbe7898bee881f 0x3cde39287310ca1)) (q (w 0x333a116c13b0459 0x32642404ccf9c52 0x3ce6187829a9933 0x2d5279dc3fb1919) (w 0x236a79ec5cf0b82 0x1b0436648db8d4e 0x33945828e7c8d83 0x103e3b9840e960b)))) (q (q (q (w 0x274279fcb771d61 0x115c64249d1869e 0x8ec11e82be9e83 0x3d1604082c69e87) (w 0x218a7a3c7e51495 0x347c4924f3f9e7e 0x3d2e05880d09e93 0x3a727a6c3290f81)) (q (w 0x10ac2184e9d869e 0x3d3e1f881c68863 0x3c9a7a8cef505bd 0x2e5c01d4f27876e) (w 0x13f442a848f1ea7 0x92c3188edd06e2 0x19527aac34f0ea2 0x21047a946558492))) (q (q (w 0x92c31f88bd1166 0x373231fc34f0c62 0x1b8449d4397872e 0x3a0e3a88e829ea7) (w 0x19427abc6ed0ce9 0x1b763ac864b0dba 0x19427acc07314d9 0x19da7adc49904ce)) (q (w 0x1d6460e4f5d809e 0x26d40438b90983b 0x126413086909ebf 0x3d8608488b08d23) (w 0x20fc462824d0075 0x1d344318867116a 0x3d8e1a7824b0c62 0x15360d880910a99))))) (q (q (q (w 0x3d5a7b2c7591581 0x1a545424f578952 0xcf46454f678d26 0x3d6603e8f589917) (w 0x3b4a71fc6ed1c7d 0x3d8e21a86811ec6 0x30ba77fc6811dfd 0x1ec42338b45968a)) (q (w 0x8044b64f69886a 0x1e542eb87b49ed7 0xd4c1a886c29edb 0x10bc64643538e3e) (w 0x19d2361c7bd0f72 0x35ac16f47b984de 0x2b3c1a7803a9edf 0x79a7b8c24b146a))) (q (q (w 0x1a2c70c4f739e26 0x3d563408f549c33 0x3dd61dc813d02f9 0x1b7232ac65506d9) (w 0xd3c75846dd893a 0xb7c1b08c849eef 0x9141b64f799e26 0x30960878c249ef7)) (q (w 0x30ba7becefd06d5 0x2d145fe4f7f9606 0x39c2da8568968b 0x2ddc617836e81cf) (w 0x119443988751606 0xb6b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776133339973017135667135255494038388785156),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,9887797135016103903245),(17,7674638256168252850309),(21,98967322140813),(29,59488956659663841706005026728650768388),(36,62266801009150399167463567),(38,8191250673024489439367),(42,64987179143083960426365063),(48,609136625549358421578226147490),(51,2211017883516157902312198535028742),(52,27038962371691806019827908198121344988148683292676),(54,52292277418492987725455495),(73,3137895),(82,1121523314164293729),(84,3189150858733424164177580376726053472253952017),(92,140202431144134),(93,549707643026093256057979797638),(96,8412530502476195242009),(110,117654254436425),(115,14363025563),(118,4685909879624235917343),(123,810733705034899477),(130,163423802254450953630540414980),(139,824244503850426503),(140,98966516703367),(143,11437512784544503373843),(146,14647012062339038109700),(147,881444743842984925567394422825),(149,11437512798288868728851),(171,92914571714612),(184,7895855029177391915049),(202,7416419867933875028113),(205,837758051981418645),(207,549711270910478348705445650567),(214,11806335077677747380245),(217,4462669916623847844076646281920645),(230,9187518980837935882390),(252,66498484090639526938181777),(257,7674633752569565028492),(262,4685968444011913281567),(278,6715330999293802741814),(280,74055192922045030581207193),(281,1121523865933504665),(282,567037293636411775320296013960),(283,8781695141208258961583),(284,38387896309799845997486127),(291,2535603289261842402432283144724521),(294,881448370657337264749968433157),(295,93091568209850847117852717),(297,59156568563266547544185103954687098884),(298,29233467219286267020100236437038163127508077264902),(305,828761848849604741),(308,810742502202318980),(309,1026915284316102788),(310,1026919682631049348),(316,14020088509751603462195),(319,10847144907794660253702),(329,819750800968704134),(330,1035927981531660455),(331,1035923583082487942),(332,1035927981128999046),(333,1035927981531652230),(340,7121289988698641997972),(344,2393596711475411687838498813190182),(345,1035925232752582793),(346,1121530463204860088),(357,2352969983477604519072596129742873),(361,118208708272223),(363,1144019871287656606),(364,1441255788969967664),(366,11363649245956354228265),(367,102266259734690),(368,75263048690887397167366297),(369,14905446628856040955950),(370,93091568209844249846513669),(373,107598678058756990325727277),(375,64986551926768805078007944),(376,1071984268623061157),(378,9002839869819446468756),(385,886396201694690895436865437737),(387,108203214755541699262930991),(389,3568263527607189246879915393821370851401130001),(397,549711874266461908909560070291),(399,131401304367238),(403,11363757363134139375652),(406,1139536613296603300),(407,11806208974138261053457),(410,32038895664264827462058000),(411,869299743725289634),(415,140203236565190),(419,7416460413525734768776),(421,2576123542324171682469133957726216),(425,3991994021428548795075370103158827757202644996),(428,567656953438162344064341538077748683505682),(435,837769598330101906),(437,1387141674136010772),(442,136905774579798),(445,846777897163456660),(450,9076653869361651949718),(452,1396149973036613654),(456,11843372712352948125756),(459,40878608940755437874414784485063458950),(462,855785096552431766),(466,6936804533563372576901),(468,7932969250889076744342),(484,7416311777694326096017),(495,130870721258093759498174490),(501,9076897086833086128283),(502,12950091770787864870978),(518,307041168527758110209454997532),(519,616563963369094323335022846086),(522,1139514621251829917),(527,1139514621721690274),(536,14905446628856175190060),(543,14093884494344268242975),(547,455616342612931225477283119236),(552,631406246227570903356657623197),(556,5152281742740121736583994464714894),(557,1040449724912951443),(559,7416419879479216906373),(569,1013431426018943123),(570,74357940935341590908985522),(571,548888),(572,1121522214787014809),(573,8560226109437798326425),(574,216060880781411),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(580,252559716987521837668862312452),(584,900825485100621888),(585,11953940561512800755716),(590,112163609419908),(591,125357748953220),(592,125358017388676),(602,999917328669024391),(604,963883583378350214),(605,1035941177416278150),(606,1035945575865442438),(609,963875879883636761),(611,314474552304843223513463832608),(613,9003087595839921340580),(617,1031423831812808851),(623,15053020595190753755202),(625,923326993851793540),(627,932334193106534532),(629,1035941177416278159),(630,986377388634980484),(631,725163659088871452),(632,119860593524899),(634,37783433336941040001228877),(635,940942028867007175288410374204),(638,257522057164172478927826354196),(642,604184865318429934631098286216),(650,255035295425001063863829135382),(651,7261870196599025378302320429162534),(660,113260906135695),(664,16643792969),(672,1013429776952729733),(678,3166850113202627106908418604445470220431294481),(688,1121530463137497257),(692,119861130453138),(706,122060220711062),(709,1148536115969646727),(710,9408839397120100843670),(724,126035128804232467466305562),(730,2576153250165031468994611160416276),(751,138553499295900),(753,106389051217826614702506001),(755,119688342092277903713206338),(758,1144031963700273247),(761,2576128491667288936085707345477676),(779,11437512784544772055078),(781,136903559970902),(791,108207236208800712819785766),(793,1121500773102297223),(799,2353026940507951205470604561293316),(800,14093884494345342033979),(802,5152348602382944499075917903282326),(807,1062977070777794724),(810,231997675199934759797019894270635839692972843073683462),(819,886400735498763035595321565225),(820,108203546823956623799140390),(822,136903559659584),(826,1071984270166769830),(828,13208364209366676987945),(840,9003051565391755419781),(857,9150634525732254580777),(858,212945635140021792123253735428),(863,115457101795695841048797263),(864,32947139744644019507281964),(865,519972560624373214339602137887575607091244),(866,8302034753246343725201),(870,1639370194458083372),(871,1639378441399271468),(876,4990079413570640967427959047331924),(878,5132024103121443053809331965591684),(879,1135037413527748780),(884,1648378493358686254),(889,1144045712428351662),(904,16710795328),(905,63477533132466806794758607021189611540),(913,130568490055422470280331314),(941,1139511323186667673),(962,17613609726801645310645872814238875652),(967,14093884494344469831742),(969,70124486763719268796407943),(971,1121530461124223145),(973,56826302738945650591973523),(975,1144052860663316666),(977,138546787393561),(982,128150748948012475185659933),(984,38385793119740276106379296),(985,1071984268623085677),(988,1071984270166769703),(991,1720444884026638398),(992,38387453479834795660148768),(993,138555311251631),(1000,9076653868811761819798),(1015,1751936540138848260),(1016,67102393472023290916814995),(1017,999917328065093785),(1018,1787965337157812228),(1019,15237542063728671211558),(1020,96718677692073663508422681),(1021,1823994134176776196),(1022,1842008532686258180),(1023,7748447747163028619411),(1024,15385147574505182167100),(1025,6789122481387425824901),(1026,1044947826982289544),(1027,3514653),(1028,3547445),(1029,9187541525778134745284),(1030,1112492474403037348),(1031,3318029),(1033,40878426356972696075192227474720342164),(1034,3252503),(1035,8264965591174996852832),(1038,3449113),(1039,3514649),(1040,3547417),(1041,126450683093065),(1042,3318043),(1043,16980549716),(1044,3547421),(1045,3383583),(1046,3547423),(1047,13023973324872827199510),(1048,3252517),(1049,14905541226988472623148),(1051,9076870067985376272585),(1054,3449129),(1055,3481897),(1056,3547433),(1057,1769972931565568044),(1058,124826092160020613624643610),(1059,1783483730447679532),(1060,262470492148165809933201719312),(1061,1819512527466643500),(1062,1842030525603495980),(1063,1040453574143393993),(1065,14942340130748496445506),(1067,309521886338902304169849667620),(1068,74657958578269128305721480),(1071,1040442028130336904),(1072,2924855),(1074,3137847),(1077,3547447),(1078,126035018231867610875183154),(1079,3252549),(1080,1026918033095172228),(1085,3547457),(1086,3252569),(1087,9371914347487110922366),(1088,6789217058628868120709),(1089,100062068129817),(1090,73753035317191153793925269),(1091,53199193175658590463164552),(1092,14610298737421724516418),(1093,80273342496875),(1094,756685010740740136),(1095,7932928713543084351635),(1096,1026900988382969956),(1098,3416405),(1099,3481957),(1100,3514709),(1101,12655038443398636167190),(1102,11437512784544503603222),(1103,900800198816596040),(1104,80273342496852),(1105,9298023808193998979227),(1106,864771401797632064),(1109,3514721),(1110,1134987379439861884),(1112,1143994578694602878),(1114,3416421),(1115,3449189),(1116,828750302635278469),(1117,8523224525002509721750),(1119,1396207697866973206),(1121,3449191),(1122,3481959),(1131,963850593599782998),(1132,33551602663459632861003820),(1133,1121531562514907305),(1134,124826092412252981700476978),(1135,819735405523927094),(1136,1035908187637710950),(1137,684627416702812184),(1138,9003056068993060806857),(1139,1008886589873487968),(1140,810728206269186100),(1142,8117414155484147056661),(1143,657604719426961424),(1145,9187307307257403048072),(1147,3137845),(1148,1121499673590669445),(1157,611616132442295032659236528292),(1158,9187509997278986576008),(1163,7932928701448255119508),(1169,108203399286036679835312166),(1175,140204444541154),(1181,9187550532977523703905),(1182,126034354072493372836585513),(1190,53175407670547263537568700017148239909),(1195,1040449724912705683),(1196,1040455222470844551),(1199,54709649410832983379918876),(1201,1103508916728832150),(1202,1134992872366907445),(1207,604170356437472921030434726036),(1209,63475357754257671850197139),(1213,14093884498193632993367),(1214,711649014467035166),(1219,689133764974657566),(1226,11806353092076256960529),(1230,9076901597031260020902),(1232,94001324810660692282327078),(1234,1121530463204597929),(1235,419247152002633912475140212974033521770502),(1236,15938558905564990767164),(1237,9335115478367811158180),(1238,604183654732200676539210301577),(1240,136354073264332),(1241,112163609419941),(1243,8301940153461960220805),(1245,8449437548707872874653),(1247,9224493560170953719986),(1249,628944875140655635248625090734),(1251,2576175535806559587752570792615984),(1253,9076766473646994022553),(1254,8560320688878599078021),(1255,1031448023215964293),(1256,11437373174605322559519),(1258,7932991765588678590617),(1260,9187514494832574906515),(1265,887310291930628229),(1266,574464933503090080909326614660),(1267,109962437861416),(1272,1724914395572043808),(1274,119989023840511190087385094),(1281,1116993323170717828),(1282,101717107875892),(1289,114852565098911131977130029),(1294,1491011),(1295,1441187618040832017),(1303,93091014645392451370721300),(1307,7563957791726800871560),(1308,8560329705973257527462),(1316,11363649248705133256724),(1320,7932928714642126086279),(1321,8560329705973257527465),(1323,69823878703367138647023751),(1325,77075810226508334890238102),(1327,67704494910301063121977368),(1328,9371954918370355814558),(1329,3969690553638714945877731433676775144420655140),(1330,1144014365272825887),(1331,1040455222471213252),(1332,73751264213560905203613829),(1334,136349240836228),(1336,810733703222796349),(1337,9003074085041173471428),(1338,9002857885867424759941),(1345,14905446623357811671084),(1354,68916889154720540321357977),(1362,77075773324008039138902151),(1369,74357498236005667501957255),(1373,8412679160296561352741),(1375,5152341179578116917347605451817108),(1380,10920940888539839766533),(1385,9408663735840623763606),(1387,1148544912062988454),(1389,11363487112520941248532),(1393,11806208974138932191261),(1394,14093884498194169839678),(1395,14093884498192558907423),(1396,2629929),(1397,138551887888481),(1398,11363577188362450542617),(1399,3383607),(1400,14093884498192760234015),(1401,3416445),(1402,14056855885013754445856),(1403,7564052382712138514580),(1404,11437373172956055117855),(1405,9371810785588281720979),(1406,1148541614467727510),(1407,1148536116573626521),(1408,711652310518341665),(1409,3383679),(1410,2576175539736011340463570250334263),(1411,314474553264204533479919493149),(1412,38388006850642804872568861),(1413,56826191963905616159858828),(1414,7932928714643804045462),(1415,1013428127551529110),(1416,93091568025196665124397081),(1417,101709120864280),(1418,16443154556),(1419,8301863582922177691784),(1420,274854729019115366590001463342),(1421,7121271962204766388360),(1422,108203214782563847118823494),(1423,905324691513983121),(1424,3121473),(1425,2576175533993503016825790451154975),(1426,101715093651496),(1427,136905774579814),(1428,2548021),(1429,9408668240540568117398),(1430,7416419872882147139734),(1431,9335151507164830122180),(1432,14020097521897922011165),(1433,70126220951342272721903785),(1434,2629941),(1435,9187311814706059346072),(1436,15827743316089871400992),(1437,7932955736791659724950),(1438,11806488200064138477599),(1439,1040449725517078678),(1440,999917328266346631),(1441,14093884496543291547703),(1442,53337849484119914431734252904909111316),(1443,1044958822098583688),(1444,5940558740992907526172),(1445,2629943),(1446,1112492474403037332),(1447,67101249760377172994998414),(1448,4503148070659668846165739286274198),(1449,38385793097219529056239648),(1450,262470492037476332793191841836),(1451,15237582613718174720038),(1452,9002857885867424587923),(1453,9187586568369598701721),(1454,7933005284632488460420),(1455,5172487397643522999219932435292308),(1456,9076626847213796114495),(1457,1108020212937572502),(1458,75264192528645300509917319),(1459,9408695262688423854230),(1460,14056991010045139886135),(1461,7010591510957722378375),(1462,287228385649131817761157406740),(1463,689132662241525788),(1464,9076901567341157204118),(1465,1044947826982305928),(1466,105015844151461),(1467,3416373),(1468,1008926177124515936),(1469,11806488217657465503775),(1470,9076766473647195152519),(1471,519992549275512371202573369491),(1472,6789226074075533926550),(1473,1148522920622260386),(1474,1724914395571945504),(1475,136904701681848),(1476,9297843613625530097688),(1477,8560158546095726952584),(1478,1108003719122149526),(1479,725165861937872926),(1480,1044936279962443912),(1481,8449622213886123122823),(1482,1013428126947205270),(1483,3383655),(1484,74357129229043508522041494),(1485,57429880105953286979477646),(1486,9408695262138332397718),(1487,1008908031625003048),(1488,1116980129031184516),(1489,1144045712428294318),(1490,109963243167796),(1491,869294244422164616),(1492,968375085894385718),(1493,38387896201690914952200230),(1494,309520675531348156986790510623),(1495,3121461),(1496,3121509),(1497,11400650854583918886972),(1498,309521886338902304169849552916),(1499,136903559987286),(1500,2576175539735826751410799137669158),(1501,16711139412),(1502,37783433390982034291671069),(1503,136353804632183),(1504,136902620225600),(1505,314474553190408538990710325280),(1506,314474553264218049226603929629),(1507,2576175539736011218851536233185318),(1508,14130777986341454708796),(1509,1121498015665127448),(1510,1121498017678393368),(1511,1121498017678409752),(1512,109963377385526),(1513,83569393868824),(1514,109961364119576),(1515,8560316181430479790216),(1516,11363716799950899028004),(1517,1121496924677243028),(1518,1139531116677685405),(1519,11806488200064608370720),(1520,11437512784544503603238),(1521,11437553318590417379366),(1522,828746454143139873),(1523,16643792921),(1524,42207978943106351675453318912474792084),(1525,75566866777478066511241399),(1526,7121267459154894831764),(1527,75262384554053699334561942),(1528,1117003217700716560),(1529,38388006895662307465281567),(1530,107598124629397786098835497),(1531,11806353092076257116189),(1532,9150490364358582894632),(1533,9408852905718818726041),(1534,287221736446443471758726266900),(1535,309521886338974364513270726688),(1536,37783433354935644281241632),(1537,74357940935341591244529842),(1538,122060220588179),(1539,9002857885867559002276),(1540,1022576255735541137062188507191),(1541,136901278285876),(1542,9039945045841385169049),(1543,314470019275912684102266372134),(1544,869298644079460514),(1545,851279847053607069),(1546,117654254436377),(1547,119688268305299409180672066),(1548,16711139452),(1549,75566055071195379098968221),(1550,1139538264443338916),(1551,923348437818286213),(1552,123314344747336099095494722),(1553,11437553318590417354790),(1554,66497856775238581711151237),(1555,1121499673590669476),(1556,1121500773102297238),(1557,11437553313091718209561),(1558,1044949476249239623),(1559,1720444882952634419),(1560,11806479192865823260701),(1561,1121531010141839510),(1562,292173496603584993958035767328),(1563,14020088509750529458227),(1564,126035128903307808897146909),(1565,136901412503606),(1566,7674624745369370738828),(1567,42207248647614553676782130088520089747),(1568,15790975927630359339028),(1569,62870046267194771252543621),(1570,11806208975238309740589),(1571,16711123028),(1572,38387896201692564219666470),(1573,136904834711624),(1574,828746454008922145),(1575,107598235332395619655786537),(1576,93696104744499372399837215),(1577,287221736446443471758726299680),(1578,113260906021007),(1579,55617266207344130883035289),(1580,75263048623324056102576276),(1581,67101286662874168734933134),(1582,11806208974137992675345),(1583,7084252354570109820981),(1584,74355727132375419045748871),(1585,1121531562716209305),(1586,9150400296215131504772),(1587,11474397264393022095380),(1588,1445689568937689110),(1589,19647332212727234408218646),(1590,123151745474585),(1591,123159664394265),(1592,123159664853088),(1593,123158724870169),(1594,123158725328992),(1595,8302025743298779676831),(1596,73753035317191154129739940),(1597,9003056068993060806820),(1598,8302025743298712887456),(1599,139654687866976),(1600,616568497283720817802066059390),(1601,14093884498192089227295),(1602,9187334333253817720985),(1603,125355601207437),(1604,1121531563521679544),(1605,7674633752569565028488),(1606,314470321470415540720478142508),(1607,4624934140076169162931527503552660),(1608,1144019871287582878),(1609,1121523316177813670),(1610,1040455223679312073),(1611,118210789040275),(1612,609126650177158998776142250116),(1613,14905446628855839596585),(1614,1044958822098567304),(1615,981897982156251301),(1616,1107989974287311011),(1617,4990042272347147856988088550359193),(1618,828754151395762311),(1619,14093884498192089145375),(1620,140203236565158),(1621,7416419867934143488133),(1622,14094316880042885357686),(1623,8523251547150365376687),(1624,75564874335441879278280861),(1625,107601666485341776404848676),(1626,846777897163235461),(1627,9076843046387410083975),(1628,1022420481855627428),(1629,1022418282630906004),(1630,9150634509777724842023),(1631,1040457422434017446),(1632,8523224525002509566087),(1633,67102393539577835217404049),(1634,38388006895667805359087654),(1635,114852565098911131373150253),(1636,114852565098911130903347229),(1637,8449437547608159715461),(1638,9076626847213997645974),(1639,2576168112700718207387145928687654),(1640,8523251547150365401238),(1641,8560329696077853819015),(1642,828762946816958503),(1643,74357940935336641697374386),(1644,136899398991896),(1645,14130498728526183006240),(1646,77075810226509984157679766),(1647,8301827554674377588872),(1648,13208332683068834390054),(1649,1116971876787560489),(1650,14020097521899197399100),(1651,1040455222471213192),(1652,6494006103054195196039),(1653,38385793119740276307787798),(1654,9076870068535266418886),(1655,314474552120375782775898505247),(1656,14093884498194169970750),(1657,93091568209844249846685716),(1658,9298059818841827450941),(1659,38388006850631808615448607),(1660,1148518522441425049),(1661,14093884498192089202719),(1662,1121530463137636536),(1663,6678428501746964791380),(1664,8560329699926614810760),(1665,815235655193903188),(1666,7932901679850289528979),(1667,968373436358566035),(1668,6641575533349660557364),(1669,74356059178275094828146838),(1670,9150553440594841485342),(1671,9002880406064719110308),(1672,2393581855892524201324165458083862),(1673,108202698242201285109932073),(1674,886400735277397602011667947561),(1675,1117015317564457119),(1676,981897982156210240),(1677,11437535333329435811878),(1678,1144034165945630846),(1679,62871559003799854209179781),(1680,8560316184729215893636),(1681,999917328266420359),(1682,115758115495227372037423126),(1683,1711506404651393084),(1684,1711436585663029340),(1685,968387732626989206),(1686,14020088509750529458235),(1687,9408965508355497582782),(1688,9150553446643297149060),(1689,945882908765622199109221318703),(1690,1099008066954502340),(1691,940931148534666665823371108384),(1692,14020088509750529499195),(1693,108203214755541699262603271),(1694,122060220457095),(1695,1639378441399312433),(1696,11437841578103627202598),(1697,107598678076773038438522948),(1698,37480722140567033904218156),(1699,8781713156154645151889),(1700,20771398479259925572409333558976823340),(1701,1148544913942175945),(1702,136901278040116),(1703,11806488233050628382752),(1704,108312969494662),(1705,65894390187793823386845316),(1706,1148555359436914878),(1707,74356870862035935812698271),(1708,115457101795695840645996606),(1709,122060220211335),(1710,13134604256868827963460),(1711,75264155684704446714396840),(1712,7637744768021773295756),(1713,75264155698215245596508328),(1714,269902968788186869195566759980),(1715,105559626350617),(1716,8265145769249180598430),(1717,9076843046387410460847),(1718,981902380337037398),(1719,257511175503540295367743766536),(1720,136353469243408),(1721,968389382095954055),(1722,8560118009301034123397),(1723,16643596313),(1724,1139547059999326365),(1725,1117010917370028062),(1726,1040455223410417811),(1727,15237582613718174720022),(1728,11437553330685045162015),(1729,31133566412661804285370376),(1730,15237582629114894598206),(1731,85765463941141),(1732,1040449725382860936),(1733,136354073288905),(1734,38388006895662306659917849),(1735,314474553190408538990576066592),(1736,9372080983420290474079),(1737,2941239),(1738,122408425186410819356295234),(1739,14130737419306097909779),(1740,11806488200064943775769),(1741,14093884496544365264951),(1742,1400689310483333182),(1743,15237582630764162039870),(1744,8228216242957416915008),(1745,11474018942780788867080),(1746,13422567449),(1747,9297978721614351212598),(1748,92365486620697),(1749,1044949476249747589),(1750,7674633752568625479820),(1751,999917328266616967),(1752,8560226111637156855941),(1753,1044947826981871749),(1754,492749102924242514252317917318),(1755,1715907196182986784),(1756,1040453574143320214),(1757,126450683093017),(1758,9076766473647598149791),(1759,1121530463003271337),(1760,8560226109437932347527),(1761,8560257638483815964807),(1762,8560316181430479683716),(1763,8523395679379461947524),(1764,1044945627757289607),(1765,59489443474633438990124932787513712672),(1766,609136625549358428175966994566),(1767,9003056068993060544676),(1768,8560316185279173566662),(1769,14093884498194169970782),(1770,11437445232199360462895),(1771,114852565098911131373051949),(1772,9408947490108965724358),(1773,11437274089914821238809),(1774,70124486763723117422649479),(1775,114852565098911132446892085),(1776,9076622342514455814294),(1777,557139212270719283052967755910),(1778,129661574212671980068962324),(1779,107900909459608654924251156),(1780,7932969247039242313876),(1781,1035941177416278153),(1782,1044961020786016365),(1783,1044961021390258340),(1784,130870499888153826834022420),(1785,9076798001593969991833),(1786,8191322730618124664967),(1787,1116979029519540358),(1788,16644636769),(1789,63778253305456582278062212),(1790,1121531562515046584),(1791,1121531560635834521),(1792,1035950523265114246),(1793,74357424376962982666748038),(1794,16643792983),(1795,6789122482486937452679),(1796,828749752879423623),(1797,828746454007996425),(1798,828750302635262087),(1799,7932928701998145151124),(1800,9003056068993060610221),(1801,6198813158030546354216),(1802,549710364806472495737670254724),(1803,9187302805307445731481),(1804,1099008066954502308),(1805,1121526065091354820),(1806,52896666541324006669254792),(1807,14093884498192559169598),(1808,609136019573626447386241253544),(1809,1121527164602982497),(1810,8560329699926614810820),(1811,1035925232349929606),(1812,13245334269154263154750),(1813,8449437547608159789189),(1814,7416460411875863240837),(1815,64987400661665223802036359),(1816,11806479192865823432736),(1817,119860593524820),(1818,6789163015433608175749),(1819,707149264137011284),(1820,1121522215726538905),(1821,1031448023216103557),(1822,314474553190377013793318502429),(1823,9076843046387410657481),(1824,8781695141208057897161),(1825,5030535291636561755090362555351188),(1826,93091568137790504300855325),(1827,7121271962204766388372),(1828,70126147096801536703266948),(1829,7416419872881677353108),(1830,8560329705424642711685),(1831,8560329699926145007752),(1832,7416311777694326096007),(1833,2924853),(1834,1108003719927685270),(1835,7708078297225265491758512651862036),(1836,7416307274094698725521),(1837,9187325324955051303060),(1838,2474746160557239841457292339200020),(1839,9187347846801680384148),(1840,8560118005452541927560),(1841,292173496603584993957834391574),(1842,11806208975237504303121),(1843,9187518998432538239112),(1844,1044947826981798021),(1845,14093884498192558989367),(1846,1108007568822427798),(1847,93696437024583479422345241),(1848,1108007568553951367),(1849,999917328669073543),(1850,11806353092075787255839),(1851,981897982156111924),(1852,604184865318429934081275101316),(1853,1108003719927357575),(1854,115457101809195093984813111),(1855,11363757332347545362452),(1856,136902620217416),(1857,1032478869355378396349382189109),(1858,1013428127148531847),(1859,8302034753246612496544),(1860,8117288054694580748349),(1861,1031427681043259561),(1862,968373436022988947),(1863,574473698252265855907775185030),(1864,1013428127551135879),(1865,1135026966690889852),(1866,8560226109437932544153),(1867,8781695141207319584934),(1868,8560329705974398263431),(1869,8302034746649542385821),(1870,93696437024588977114882070),(1871,1121495269100920884),(1872,11806208975238779363357),(1873,124825944775242850415198246),(1874,8449433044008532385925),(1875,11437661434119002185778),(1876,7010591510957722427527),(1877,1067465272343003277),(1878,7416419867933875028103),(1879,7416419880578728534151),(1880,11363577191111095369757),(1881,8301863581822666064020),(1882,7932955736241568268438),(1883,981897982156128310),(1884,887308094182588581),(1885,9150657044827889516646),(1886,711647912471830561),(1887,7527172410313215836313),(1888,981897982155882520),(1889,940927521757207821935511511076),(1890,999917328065290393),(1891,126035128903311656718057517),(1892,74356870835014338048475289),(1893,8301827550826086908040),(1894,64986552030352146263359623),(1895,828750302635253896),(1896,9371959419221405409406),(1897,93696104915640006664953897),(1898,93695551328666361425813529),(1899,4259615217133407037068699517697311712884391967),(1900,1035947774888738918),(1901,1121522215726686392),(1902,735374771010397199157640470569),(1903,38387195256937462955900969),(1904,1035945575865442471),(1905,9003074085041039228965),(1906,604186074354943536044875022504),(1907,1035941177416278183),(1908,549711271242537766876087525511),(1909,6789122482486937550995),(1910,1013420430231675033),(1911,1099004218327802025),(1912,7932928714642595979400),(1913,8301863596116719902856),(1914,9076843046387410395302),(1915,9076653869361651949734),(1916,981897982156013608),(1917,15089914069593136472110),(1918,1391648023146627120),(1919,107598678076772488547999780),(1920,114852565071885135562416181),(1921,41875631250593337929468539871780176025),(1922,8560226109437932413073),(1923,9076901570639759335590),(1924,1098979476296196244),(1925,725163654659670032),(1926,1117016417478754461),(1927,8264848494286016135264),(1928,1013398437112578076),(1929,860288145685758111),(1930,6678405983748827086872),(1931,8523224525001905586323),(1932,1013398437112283152),(1933,16980574304),(1934,8301863596116719902868),(1935,1116993323573371012),(1936,42372976196676532995588376372647837832),(1937,8301958181607116439685),(1938,5172628522808001532572920202862724),(1939,1121523313090568342),(1940,16644841596),(1941,9150598493086273863839),(1942,16644841598),(1943,1044961021390299300),(1944,8264843975289668870229),(1945,70126184003803232857030790),(1946,9150301219222755262596),(1947,1112516666678870180),(1948,1035927981732978822),(1949,21103746035594396545697033529974014005),(1950,2535563671855448907461402672087084),(1951,11474257655553352679453),(1952,9408960974516347199641),(1953,1044936280432255139),(1954,70124486732194071404814481),(1955,16980574272),(1956,614081131044552416204174696464),(1957,62871780364728738858016904),(1958,314470018906806646047871598609),(1959,8117288054694178029629),(1960,609136625549358421578226122914),(1961,9187523510829667180641),(1962,314467903544966805623409025044),(1963,1044962121036144806),(1964,1117003218775326857),(1965,73753035317191153861173381),(1966,74357498236005667501695111),(1967,8560118005452340666440),(1968,76772582512300762990674046),(1969,2576158204646599973807473830567977),(1970,139104865919076),(1971,15638257736),(1972,38386863053417298511839264),(1973,8264843959344669401113),(1974,9335151509363181977757),(1975,609136625549358421578964369570),(1976,59488957033560726113674227072446570500),(1977,549700692145365843807275499662),(1978,9187302795410767290504),(1979,11363577191111229612061),(1980,75262384563062547856744601),(1981,93091568025196665124528169),(1982,19647332235247981995261972),(1983,1860056471401119795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753414,get4 s2753414 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753414 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd845f580e707dd 0x10d477e836e81cf 0x1ac53643ef869e 0xace18782b297d7) (w 0x1632755c50f1d55 0x1dec41b458d8c16 0x3a961ad8ea4906f 0x2d225b5c3b516d5)) (q (w 0x4f41164b498346 0x3cbe3508f2e845b 0x1e4a7abc6951ead 0x1a046274793876a) (w 0xb861e682e0989f 0x4aa6eec3b51bb9 0x8ac362412b8ed6 0x3a763b28e9c9f03))) (q (q (w 0x3d6a596c3cd1659 0x1df46b54f5b8eba 0x38fe34a8e3e9ad7 0x375a6a2c2e91a89) (w 0x1d3c1724dd78e96 0x49e342812685cb 0x3b4a5ccc77f1731 0x11dc0824ed38ed2)) (q (w 0x199e3b48666820b 0x1afa126c74d0499 0x1d3c12746bf8ec2 0x8d61dd8234849f) (w 0x377a1ddcc1308a1 0x1d2c78044518e96 0x378e0058de29bbf 0x3b1a4b7cf0912dd)))) (q (q (q (w 0x1d2c61c4ec78e96 0x8e63b282389873 0x242a5afc3ab16bd 0x3c245f4490b8e4a) (w 0xac634082b097d3 0x18fa165c7510595 0x92c01d463f8d02 0x1b661da86d88077)) (q (w 0x1b0a054c1ef0151 0x85403646c38ec2 0x30e62048c3880db 0xc6a76ec74f1db9) (w 0x1d3c31f431b8212 0x1b6639286d88c7f 0x3c061e683b7126d 0x1e1a751cea310a9))) (q (q (w 0x5e27c1c7730772 0x2e3c09e8eaf1e1e 0x10a47be4b8f931e 0x2ca65948ed29efb) (w 0x3e165cb883f0075 0x3164596813b1e1d 0x18047954c598426 0x2cbe3508b2e9e57)) (q (w 0x2d467898cc316a1 0x3c7445c8eaf18c9 0x31961d6813d043a 0x15162a285390011) (w 0x5e2661cd930cc9 0x163c78d4f879bee 0x2d142334f898fba 0x3e2e01684a0968b))))) (q (q (q (q (w 0x3e36104820f1255 0x3e3e2c9858f1289 0x3e46013803309b9 0x3e4e2c7859114f5) (w 0xd6c75282f51e49 0x5da792c9d3075a 0x21941c44f9580ee 0x1b946ce8dd49f2f)) (q (w 0x140c24e4d9d886a 0x6642dc4f998992 0x25be088896e8333 0xe8a7cdcf89152d) (w 0x32a7cec23f047a 0x75e0c881d70a82 0x150630480b103cd 0x1a6c207805114a5))) (q (q (w 0xc4618882de881f 0x294a7cfc597144d 0x75a529c4850902 0x212a0ebc095042e) (w 0x2d127d0c3f50802 0xd441b74fa38876 0x33ce3a78cf29f4b 0x20440834fa79012)) (q (w 0x3c5a083c4770fde 0x32a408c3b5026e 0xf342b04f17815a 0xde01b89a69f53) (w 0xb727d5c7591c31 0xf2c5274efd9dfa 0xf144ff4fad92a6 0x21c1a34faf8796)))) (q (q (q (w 0x21546794347878e 0x20245648cf29f63 0x18fc77f88bd1082 0xd3c3a786810496) (w 0x24bc4e4463f84ee 0x394c1b548418482 0x394e29d84da9593 0x29da74ac69d1d29)) (q (w 0xc942354fb38b2a 0x3ede02e87fc9f6b 0xb7a7dac4391f69 0x3ac1b5433d867a) (w 0x1004195846c9f73 0x1a3e34784dc9f77 0x26d27dec077113d 0x1efa1a3c23d068e))) (q (q (w 0x14f47a54fbf888a 0x3d2e115862c8a7b 0x22750c3fd1d41 0x1b127e0c53b0a8e) (w 0x32dc0bb46c5844e 0xeac3be8ef69f87 0x1f747a34ef78512 0x2ad42ca8a849f8b)) (q (w 0x2b3c31f8ac49f8f 0xff41048c528c7f 0x82410889069f93 0x27ec21a89de9f97) (w 0x1e4421e87bc93bf 0x210c1f9836c887b 0x9fc244883504a2 0xe34098824f0e9e)))))) (q (q (q (q (q (w 0x21ac4048be10256 0x221c15e4131869e 0x25412e8c570672 0xf040408221000e) (w 0x9fe0a28b3e84a3 0xaf6256869d0ced 0x3e0a19cc3ff17fd 0x2a4a3c8c77f16c6)) (q (w 0x2b4241acab10b36 0x12ea56ccad90faa 0x171c5494b638d56 0x424528888a9f9b) (w 0x3c445f688b902fa 0x11442048a4712e2 0x222e0a286bd0d6e 0x2e6421485e50f7d))) (q (q (w 0x19ac5b14971873a 0x161c2c48e7b0a42 0xe8439687411f06 0x2d8e1dc81450efe) (w 0x1d1c6ae848b1525 0x2e1c67e8abd1502 0x19f43c08c0f158e 0x1efc47d88b50d76)) (q (w 0x1fa452347818d72 0x1e046318a1108a2 0x1adc3df88fb15e6 0xee43bf86b90d7a) (w 0x2b545b1842904de 0x38a433147818fba 0x19f43358ac70ec2 0x161c251872b1f06)))) (q (q (q (w 0x1af43c085e50b0a 0x5143bf86bb0d72 0x198e5b1842904de 0x1e944458fcd1561) (w 0x25c447d8af31a4e 0xe8c1ad8a110e96 0xee43ee8ad50cc6 0x1dfc35c86bd0d6e)) (q (w 0x198e5168ad1028a 0x160a335c6ed19d9 0x1f9c56846bb8e56 0x7dc21d83388d7b) (w 0x1e066d5847e8673 0x342a445c1510741 0x1af441a43b38766 0x2a8c56c86631296))) (q (q (w 0x1af634c86708cc7 0x13842a386f305e1 0x259407642f1859a 0x20d65268c191332) (w 0x388c37087bb1a11 0xe2c1378277141e 0x119c4398aef1606 0x283438587090e1a)) (q (w 0x10d460549718e8e 0x27741e589ff12e2 0xf140ac8bcb079a 0x25c46c78c0a92e3) (w 0x2f2c20282090b9a 0xf140ac83cb13fe 0xf144ae8a171a9a 0x1e16138878492bb))))) (q (q (q (q (w 0x25c6387878d17c2 0x41a540c6c708a1 0x1fd44448c170b86 0x1f9c4b6410788ee) (w 0x1fbc09683889547 0x1b3442288cf0f0a 0x11443d485010352 0x2bbc07880ff12e2)) (q (w 0x9141258ea110e6 0xd3c3a581f118a6 0xd3c3a58bfd1a4e 0x3a8443a8af303e2) (w 0x233e3f38ab68fdf 0x1ec442282450f09 0x6b40d5887318a6 0x3fc078834f0352))) (q (q (w 0x20241ef86548353 0x23d40d2827510d6 0x6a46728d8f1772 0x1e243a5834f01e2) (w 0x69c4228b54834b 0x11442d285190a02 0x23d473587bb19ca 0x2024192832b1606)) (q (w 0x2ff41b783ef10aa 0x2ae43c48765034a 0x1d2c3f38ab10faa 0x56423b8aa3119e) (w 0x6964ae834f12ca 0x6940d3c7e713d9 0x1f5463f41a5879a 0x289a0d2c1a5086a)))) (q (q (q (w 0xee40d281a98fce 0x260c0768c3a834b 0x10cc3f741ab92ca 0x17346c7899b13f6) (w 0x25e20d6c74b0412 0x20d40d6895501da 0x56423b81ab0faa 0x25941dc83cd0796)) (q (w 0x33920d2c1a512ba 0x2c0c47a8e6b0c42 0xe9a0d5c8551012 0xd1416f41ad828a) (w 0x2c40f08ecb07ce 0x8ac29f8c8b0a82 0xd6c42c83a284eb 0x2dac14381191e26))) (q (q (w 0x2a345988a9887bf 0xfbe36c89a487cf 0x1cac45085b90025 0x34840ea81d30e4e) (w 0x21c0e6825905e2 0xb8423c8b2d16b6 0xd0c2ef8ddd07de 0x1dcc3db87dd0d5a)) (q (w 0x4f45f78a8d0346 0x2a34076898b1372 0x276445041d387fa 0x96603d808700e2) (w 0x161c2c486130975 0x1cb435689a487df 0x4f41db87730742 0x2c6c51e8b1703a6))))))) (q (q (q (q (q (q (w 0xf7c6818a0712d2 0x3dd410983b702f6 0x74e5dd89b9027a 0x1ea470f861f1519) (w 0x231457988ff0fce 0x33843c483ff1182 0x1d143a98a8f1532 0x318c4d28233140e)) (q (w 0x2a6c214826f0572 0x2cac64283a3147a 0x29dc54583630766 0x21c03882591142) (w 0x73454881d300f6 0x7361db8773027a 0x1d94220827b199d 0x19c4029829283a7))) (q (q (w 0x1cd465842b98ce6 0x1d9473743df8e5e 0x19566bb8a848883 0x28c41a78f3f1d39) (w 0x47409087fc8db3 0x14c1d347ef89be 0x20d63928f068ffb 0x209e5538f89104d)) (q (w 0x350a42cc4a70b05 0xbdc77249718916 0x180c42c42f78c9a 0x30146d5848290b3) (w 0x14e425388591b5e 0x299a29cc6030efe 0x2476c847f1aa6 0x272a551c00f0026)))) (q (q (q (w 0x3e2471949cb8efe 0x1cf433d4abd9ada 0x160a33dc77b0b06 0x1c9435d4ac78e7a) (w 0x2b6600181548d77 0x1eba13cc70d04f1 0x1862385c7ab0e16 0x16be2c285890b5e)) (q (w 0x1eae0a9814b08fd 0x34dc58bcd39108d 0x15541a280d29657 0x18d4346867096c7) (w 0x4d44774b6b8ede 0x303e041807d1212 0x262448c81351f79 0x5fc0bc8e0d181e))) (q (q (w 0x2cee2258b3a981f 0xcfe19f80531951 0x109a203c4071ef5 0x3a20ddc1bb07c6) (w 0xf8e2b283630296 0x109e24084830b05 0x1b8437587bb1161 0x23de47b87ba9877)) (q (w 0x1654645c7e71519 0x10145b7837e9963 0x1912667c36907e2 0x1f2423781d51c72) (w 0x340c69e8287194a 0xd6c0a283a31852 0x2afa670c7730772 0x30a467082f51706))))) (q (q (q (q (w 0x1dcc4dc8a8b028a 0x26e63ab835b0772 0x318c4dc8cb11895 0x361443949b98ee6) (w 0x1f743f383e69963 0x2a6c517880911ea 0x281c1d98f41147a 0x22ec4f487731372)) (q (w 0xece1dc8b87151e 0x37c21f3c3fd01d9 0x2cc45e288f50e2a 0x28f43f08a990812) (w 0x2a6c64585f107ce 0x92c1d9898b0faa 0x25a45c38a8f0e9e 0x10a414889e91c6e))) (q (q (w 0x1dcc1d083a31176 0x3ac4dc8a070772 0x1f863498f828767 0x1f8245dc68d0ca1) (w 0x2f921d9c3b30e5a 0xf9c51e47e180ae 0x2eec3f387e9151a 0x5044c58e3712d2)) (q (w 0x26e450383b3027a 0x2f967a98dd28767 0x25a25b8c0a516e1 0x5e42148213177a) (w 0x3b44c5813d190a 0x1fa43968a3d07fe 0x1a4c1d987730f0e 0x1e244dc8a070e96)))) (q (q (q (w 0x2a345dd87dd1532 0x3b21d9c3b90fce 0x33b651e8ce187fe 0x7ec1988cef1775) (w 0x5fc4f480771236 0x262c0a28a8b1c6a 0x38dc09b88a1027a 0x2a641ff814112d2)) (q (w 0x26e450383b90fba 0x2a340768bba9a13 0x2a641ff8d09044a 0x26e450389690fba) (w 0x3a82684c13d1316 0x2a64641890310f6 0x10ec0768a8d0fbe 0x34241fe87d51536))) (q (q (w 0x51454589b9140e 0x3426388813d1316 0xa5a685c5eb1775 0x25a40e682131d5e) (w 0xc540768bc51316 0x30cc1d18a9b0852 0x3e0c1ff872d0faa 0x165453b8c4b0e22)) (q (w 0xee43b987671a16 0x2a346238a91140e 0x26e41d98d090fce 0x5f452888a08ecf) (w 0x36dc5984c4b9172 0x84c48d89690662 0x262c62581eb0432 0x2a6c4ec83ff01da)))))) (q (q (q (q (q (w 0x1fa43ea86ab147a 0x1dcc4f482310f0e 0x2a346238a070772 0x26e41d98d090fce) (w 0x262a1d9c7671516 0x7343f48a9b19da 0x1f9c54683b30faa 0x7364dc8a07188e)) (q (w 0x374a1d9c20b18b9 0x140c4e147678bca 0x1ec529450389c2 0xed414482c30f26) (w 0x3e2454647939022 0x1c1401884dc9373 0x19da4e1c07f058e 0x12b4529c23d0482))) (q (q (w 0x1e02625c9bd0ef6 0x1dec4ab84d51cf6 0x6ac6294781895a 0x92c3a783ff05ba) (w 0x13c20d5c435069e 0x1ab47a14ced8baa 0x342e3f389c09a13 0x8fc16787571e05)) (q (w 0x275a167c2db0476 0x3b46854d378fba 0xffc3ea89db12fa 0x22943b88c6311d2) (w 0x342e00680070022 0xf406b801f0911 0x2f641b7829f0602 0x21ac40484651d3a)))) (q (q (q (w 0x331461d890310f6 0x443b28435069e 0x1e244d7800d000e 0x35e4e483ff0e96) (w 0x4446f83b91751 0x270214fc00d000e 0x272433987e701ae 0x276c3b88241047a)) (q (w 0x96419189c681af 0x267c1e68b911a12 0x1f9c4e08cc504ee 0x4fc14f80d70cae) (w 0x26bc63188e91a16 0x340038011114a 0x35e3ea89db0ee2 0x96621a8b2917b1))) (q (q (w 0x4446f8145053d 0x96214fc00d000e 0x1ab4448888d0496 0x3400380110d3e) (w 0x2722244c3ff0e96 0xb3a244c4890d26 0x35c24489a3078a 0x1c00888a50f42)) (q (w 0xa7c3ea89db001a 0x16544e040d79a6e 0x8b422e429f8fce 0x1dcc1dc8ca11f3a) (w 0x34003801111be 0x275a116c2db05aa 0x1f744e0888d0356 0x1c00887e71ebe))))) (q (q (q (q (w 0x6ae4da86ab001a 0xcac1f988c50605 0x3b4c76f825910ce 0x6ac1e6888d0496) (w 0x1c008874f053e 0x340a12cc435001a 0xf141c082cf1f12 0x8ec006823f0eae)) (q (w 0x8b211fc0d7137a 0x26f445289db04b2 0x3411f88e901ae 0x9663ea8011000e) (w 0x3400380111141 0x1e2447b8bd8853f 0xa7c7c489d707fe 0x6ac1e6888d0496))) (q (q (w 0x1b8437684b9097e 0x19dc3398763086a 0x1dbc34989db045a 0x1d3c12c89c91082) (w 0x26f44528241047a 0x274c11f88e901ae 0x6ae0088007001a 0x8f43b786f50ce5)) (q (w 0x1d5411d869f0c9a 0x2f1c4e042598482 0x1f9c4ed834f04ee 0x2d6c3ea88df111a) (w 0x34003801108f2 0x1b444eb83ff0e96 0x1d5411d869f0c9a 0x1424003849d0482)))) (q (q (q (w 0x8ec34f86510c9a 0x95214fc2410eaa 0x2f8c0958ed304fa 0x23d443d886b1012) (w 0x10d43c4834f0f4e 0xa7c3b689db045a 0x1d2c1ff825911c2 0x193436386d113ae)) (q (w 0x6ac4e287550d3e 0x22944d782410476 0x8fc47480d7137a 0x44003800d13a6) (w 0x3eaa095c93101af 0x176467641ab8da2 0x8fe1f685fc845b 0x3c1212ac6951895))) (q (q (w 0x176474342598946 0x3cc0818000853f 0x3cc4fa4103869e 0x2ec29281e081e7) (w 0x147425d42cf8b0a 0x4ac3f489d285ab 0x90411d8c7a85b7 0x21547c2885a8483)) (q (w 0x3b7415543ed869e 0xaf63bd82bc8913 0x2e5225dc15116a1 0x17043d4451d827e) (w 0xd3c1ff8e628bfb 0x3bc07d87fa8e9f 0x1dbc34c8dcc81df 0x1cb43928c608edb)))))))) (q (q (q (q (q (q (q (w 0x180c7384841876a 0x23de2ff8e709123 0x235a498c1fb19ed 0x2a924cfc10b0226) (w 0x50446b49af8282 0x1ec46b49b5826e 0xc1c6e549c580e2 0x1bc78b43078c62)) (q (w 0x21d4579870a9393 0x1a642548dd08e17 0x254c1e68f4493eb 0x2a961a486a70b36) (w 0x1c1a5c8caf31d85 0x192402984bd0a46 0x3b6c3b784dd09b6 0x16645448b5b0aaa))) (q (q (w 0x254c1e68081088e 0x96c12f82610b36 0x1a9c3aa8349154a 0x424306822e84b7) (w 0xbc445885871a3a 0x2d94596872b095a 0x1e1c6e28d2104da 0xdd476d887f1c96)) (q (w 0x1ac41e6858f1556 0x2a242cd8953010e 0x314a223c61d08c2 0x28d44cd834f14ca) (w 0x2947998145027e 0x13640bd8705058a 0xc019802f09ba 0x1d244948211088e)))) (q (q (q (w 0x21c35883cd07fe 0x2a2450c859b12a6 0x9b417884a0888f 0x137426d8033014a) (w 0x111c12d8b1f0aaa 0x254c1e686b1010e 0x2aaa12dca890b36 0x13f2223cedb0b1e)) (q (w 0x18c43408a35069e 0x5ec567823101d6 0xdd443f84ad0f0e 0x166c4a9858f1556) (w 0x395a324c9fb0d56 0x21d45bb8af30ade 0x24a4108833108da 0x1d2424384dd0aaa))) (q (q (w 0x299650c83ff0b8e 0x2ddc5798c3705b9 0x2c7e1088c5c954b 0x20c53286491b89) (w 0x2a9443a8b1f1252 0x1d243558447158a 0x166c4a983ff0b8e 0x2e42223ca1913f6)) (q (w 0x7ec236464996ee 0x1bd470d4b918662 0x2ea6259866a972b 0x314a5e3c60d1cd9) (w 0x373261bc74b07fe 0x18c427e4c3b9eba 0x36c07181bc9897 0x6862d681a098bb))))) (q (q (q (q (w 0x71a18dc2130635 0x11b2451c1bf1146 0x3b32630c405040a 0x92c6254c7b8762) (w 0x33b62ff8e6c9897 0x22ee3aa86351175 0x299a681c7e915bd 0x340c5274a67895a)) (q (w 0x36241188f709a13 0x1f458f89290aaa 0x21d441d88c1002e 0x27ec1258aa5088e) (w 0x171c76d8ac50e8a 0x28643f48a4f07fe 0xb0c73d8e8e8463 0x96e121825a888f))) (q (q (w 0x392c4f18f61045d 0x276c7bc814502fa 0x1e0414d4d0b810e 0xd0c38284dd1a16) (w 0xb1c4798e7b0692 0x8c4043825b0586 0x318c3958ae1149e 0x1aac3c387dd0fd2)) (q (w 0x2a2456f8aab06ea 0x18744ed85990b1e 0x8c654d859b12a6 0x377c1218ded1589) (w 0x192455284cd04b7 0x159443a858915e6 0x5b449488b1163e 0xffc03e808300e6)))) (q (q (q (w 0x1924552825a8537 0x24a458f887515e6 0xa6c1ff84dd0aaa 0x1f7457087510b8e) (w 0xf344fd83c51432 0xdd42cd89530d56 0x2a242c78aab15be 0x96e1188d090b32)) (q (w 0x22c40d2810901d1 0x12bc6a9860d0b66 0x1cfc39e85890b0e 0x266a479c87f13b6) (w 0x21ac7368c510c1a 0x1ebc26d88f51aa6 0x23cc32686c70dfa 0x2b3c43f82770ed2))) (q (q (w 0x3cbc3aa8d630932 0x28d41e689fb13b6 0x1f7457083ff0772 0x1ebe1e28a190d56) (w 0x313c2aa8d89159d 0x216c58f88971252 0xd3c55282dd10ea 0x29941ff83b9146a)) (q (w 0x28643a885c70536 0xf344fd83c506ea 0x1f74570859b12a6 0x2b7c2cc8a890d56) (w 0x8c4684858f1556 0x266c10c8b6291e7 0x218c58f8c511252 0x9dc3b4864910ea)))))) (q (q (q (q (q (w 0x2b3c121802b1d72 0x23cc5628d630f5e 0x171c1ff829b04b6 0x286451a8ae10ea2) (w 0xf141dc87dd13f6 0xdd44a986ab079a 0x166c5448adf1556 0x8c468485990b1e)) (q (w 0x8c637e84dc8057 0x3d92015c02b1535 0x32045b5425b8ea6 0x12f214dc635164e) (w 0xdd6001807d0d1e 0xd3c10080f517f9 0x39ac28c87ba81eb 0x3c401e8b03020e))) (q (q (w 0x398c2e98873003e 0x363c2338c3717fa 0x1d943c4834f0f62 0x10143a5843501ea) (w 0x41e0fd8e6481eb 0x1622347c0831939 0x129c00447af8272 0x2f2473548f39aa6)) (q (w 0x3ebc5e589db94e2 0x21946c04a6582b2 0x13942ec81b2964f 0x2d8e08781768367) (w 0x2f263b08e290cf1 0x1014640c43b1785 0x41a685c5d11a13 0xcc44984d3790f6)))) (q (q (q (w 0x50c09c88e89a7b 0x353641786269a87 0x285a6a9c59b1269 0x2e341d34a178fba) (w 0x198432f826f0946 0x1d9468d8bc88cbf 0x19e4464886b04ee 0x19e62a782028cc3)) (q (w 0x371c0a78149084d 0x21ac4618516971b 0x2cf60fb8b3c8a2f 0x1e124b1c96319f9) (w 0x166c503478586aa 0x346e3f48a149793 0x23f25e4cbc91269 0x1d943dd89030a2e))) (q (q (w 0x24ec39487868a2f 0x16dc3cf4d5d8ede 0x2b922dbc3eb0e86 0xd940744cdb99b6) (w 0x2ea63bd8ba89adb 0x26026bbc6d31a69 0x1dfc6f94d858fe6 0x2c8e2f88b229b97)) (q (w 0x23626cdc4351b35 0x146c1868d39198e 0x2b943df87090ec2 0x20b45798b0303a2) (w 0x189c45788a9114e 0xc363c485f10876 0x146e3b8813f1cd9 0x26022eec4e90bb9))))) (q (q (q (q (w 0x83c0ff89350a36 0x17942f88d848e13 0x11ee357847a914f 0x1ed2454c60d1301) (w 0x390439c88af8dea 0x1efa6c2c72b0e7a 0x39da6e9c5f10876 0x39da6eec60d0c26)) (q (w 0x37b64d188f31ca6 0x16126f8c13f1cb1 0x354426c4df391e6 0x37ee03e8dfa9c53) (w 0x1442530c4e114c1 0x2ea204ec497013a 0x1ac78b4ba98d16 0x12ee10a84ba9c6b))) (q (q (w 0x1dfc1b1814b0745 0x399621a89949caf 0x13de45a8af309ed 0x894002810f0365) (w 0x12b434e8dc48367 0xf344a84e6f810e 0x133445d4e7193f2 0x1a9415b82bb0cee)) (q (w 0x38a215dc76f0c6a 0x2c6a714c957095a 0xbcc1884b1b827e 0x15940aa42f387c2) (w 0x16242688dea8623 0x15244e444d19caa 0xe9c62a81de9393 0x398262ac361031e)))) (q (q (q (w 0x1fd26f5c081079a 0x2aca08ec11d0242 0x11d2090c77d0962 0xe543ff44758ace) (w 0xe9a730c35b06fe 0x1df41478237063a 0x4c47284b8863b 0x18d451c852311cb)) (q (w 0x159c2b2800b0eba 0xf841c9837e9cef 0x38fc009439386b6 0x1934284849d07c3) (w 0x39c66883770ca2 0x143ae86350efa 0x159c07285650e72 0xe4c73b867281cb))) (q (q (w 0x18d43be80e101ca 0x52c47240e18eba 0x28e433983a70a46 0x1d0c1f4879d0016) (w 0x1df431a835b01c2 0x14241f040e58eba 0xde444286510c9a 0x39473080db19a2)) (q (w 0xfac1f2879d07d2 0x18d43be80e10e86 0xb7a070c75d06b6 0x1d7431a828f1c22) (w 0x373a072c0e10022 0xc741d182df06f2 0x443ae835b01b6 0x1df431a80e501c2))))))) (q (q (q (q (q (q (w 0x193417e838281cf 0x3d4417ec75d04ca 0x4407080e501ce 0x3861ad86350efa) (w 0x396545859b1539 0xe0c16f856919ad 0x12e444286d509d2 0xc1338f5b0c9a)) (q (w 0x8ec0d540e78eba 0x39c24041ab93ae 0x19c411b823d0522 0xd6c31a877d0ce6) (w 0x48423f40e781c2 0xbf43288031110a 0x1d741ad863504ca 0x1bd4325423781c2))) (q (q (w 0x15a4272849d05fb 0x1441d383e90e86 0x1df409082911472 0x3843ae835b0c6a) (w 0x11fc17e429181ce 0x3843ae86350522 0xa4611b82df01ce 0x18d414882670995)) (q (w 0x12e2148c0e70eba 0x28e402884811eb6 0xa4414786f1063a 0x39c070835b0c6a) (w 0xa4411d84ca8523 0x39e3ae863501ce 0x2aca148c75d1c21 0x2218ec77d096e)))) (q (q (q (w 0xe4e23f849b0dda 0xbf21f0c5e5084d 0x8dc16f8c030726 0x19dc3388a53051e) (w 0x3843ae835b0efa 0xbf631a80e7063a 0x126c0048c031edd 0x8dc24082670ca2)) (q (w 0x3843ae835b0efa 0xbf42598635063a 0x90473c40e181ce 0x12b407080070476) (w 0x1d7431a80e705fa 0x99c24d865281c3 0x1a2c07040e78eba 0x30441328d0e81c3))) (q (q (w 0x330211bc75d066e 0x296c5f442418282 0x250a17ec35b05ea 0x263a1c9c9411f12) (w 0x2a9a1f2c91f03f6 0x16a21f4ca971f12 0x31821f5c55d0b82 0x11fc42f44b78662)) (q (w 0x1a3414d44b98902 0x1b4435089aa8537 0x119417487a68acf 0x2c8467242e98806) (w 0x10d420284650b53 0x63e0c781e48ca7 0x19de1a784431755 0x318a378c753104d))))) (q (q (q (q (w 0x5144da477d8ee2 0xa6e32b829a904f 0x309228dc60d0a35 0x87c2a0485f8442) (w 0x1e460a287908a83 0x1af2472c1511675 0x1dfc0d646bd8ede 0x19ae345866a835b)) (q (w 0x23da21ec7650879 0x15943d748f78ac6 0x26ae3bf8d568f5f 0x8da4dac6ad1bd5) (w 0x1d344b842378892 0x101e3a584068893 0x31ea4b8c77b1719 0x1ae446c49d78282))) (q (q (w 0xee1a7803a8d73 0x2d4246ccf09157d 0x1d747924a39842a 0x2a8e2788aa294a7) (w 0x1e02281c5090a05 0x13844fa4509847a 0x19263a586488f03 0xbf24fac6811895)) (q (w 0x1da47b142fd9e12 0x270e35789c29567 0x2a9213ac60904e9 0x39544094aa58e8e) (w 0xce63a583389027 0x1532532c3c514c9 0x34a459541ef83de 0x197e3bf865e8a9b)))) (q (q (q (w 0x40a186c1ff0619 0x1dac098410388ee 0x32c18980be8263 0x12546bb40cb81a6) (w 0x1874277862c8627 0x19cc18782b8957f 0x100c19742b98e0e 0x14ae29f852a861f)) (q (w 0x2ea464a84951545 0x237a551c65714ce 0x272e24084831396 0x2c863c585a50f51) (w 0x2cae04f86db0a21 0x2c463a584091621 0x2cee09c814311cd 0xf661ed83d90719))) (q (q (w 0x27221edc1130551 0x6427e49c98132 0x2f6415583ed0036 0x18c41a782771dba) (w 0x27c46cd40198496 0xae200dc201086a 0x19c4133825f1f32 0x34d470c86350ef6)) (q (w 0x158215cc75d0d16 0x155c6d644fd8786 0x2d4630e88ce8ce3 0x2d8a38ec71d1bc9) (w 0x141c6e84b6380fa 0xeac534450789aa 0xa7c47943ab86b6 0x6442ea85b894d3)))))) (q (q (q (q (q (w 0x21ac43d894c8323 0x25361b18c848b73 0x2ada5c6cb5115b9 0xfb25c6cb8d0b1e) (w 0xcc46b743ed891e 0x30961d7878697d3 0x3c12625c6950979 0x2e3454c4c61895a)) (q (w 0x50c09c88ac98f7 0x44c0858c989983 0x1bec7204cd786b6 0x3a3c6d582c70df7) (w 0x12b47474d0f8d5e 0x672687c6af1a1e 0x50c756419d8b66 0x2c361ad8b0c9a53))) (q (q (w 0x2bf609c856515f9 0x2d4455b86ab15d5 0x2e345548add0efa 0x17947354b519532) (w 0x1b2c385846c9a6b 0x1b7a385c32b0806 0x65217fc2ff0a1e 0x12c46e041958452)) (q (w 0x1b7e34c8e248a1f 0x398a6abc5c7140d 0xcf26d6c3f706aa 0x1744329433d868a) (w 0x3bc42546538e92 0x37062e88d8e81df 0x1a6c4d282891339 0x373e03f8db0933b)))) (q (q (q (w 0x282c5038d431aa5 0x4247254de58fce 0x276c2cd8935079a 0x171c6f28e6d0bca) (w 0x1f5450c8a070e92 0x1f9c50589a311e6 0x1dc468d89ff142e 0x2cb26f5c4af11d2)) (q (w 0x29844ed8d530426 0x161c3a485c70bca 0x282c50c8de5140e 0x346c4ff8a170fce) (w 0x12bc47485650ee2 0x354a596c7d51bd6 0x281c2c4872b16b6 0x1f9c5058b2d1bca))) (q (q (w 0x37744c04b2d8ee2 0x158c10885831646 0x14b42aa8fc11222 0x346c4ff8dab16e6) (w 0x285c50385c70ee2 0x392a6f2c7e71416 0x166c49a83cd021e 0x27fc2f2858113b6)) (q (w 0x281c2e387491a36 0x37ae3f38a0b142e 0xcc591852d08f5 0xf3409f84471302) (w 0x285c50385c7070e 0x161c25687e71416 0x1ac403f8de51bd6 0x19a2223c771165a))))) (q (q (q (q (w 0x111c6a94deb84f6 0x111e3f38a0b140e 0x354e0048fc11b9d 0x111c38481ff1151) (w 0x37942538d530ac6 0x1f9c5058d1b13fe 0x302c596807f0d62 0x282c6ab8a16888f)) (q (w 0x1d546df47098fce 0x392c01789c29153 0x281c2cd8935028a 0x2e9422389fd076e) (w 0xd624e1c7e71416 0x1b9464688470aba 0x1e9466386690d92 0x23f457988c31a72))) (q (q (w 0x1e243b087bd11f6 0x179421487c91432 0x30142518c3304de 0x35464b814b1cae) (w 0x35cc50788e90c62 0x1cac3a28a071666 0x22a43cb8a0d0e52 0x1ac422389fd076e)) (q (w 0x27fc50b8a011422 0x2e944e187091a36 0x23a206ac7e71416 0x26460f85491e2e) (w 0x1aac26d435994c2 0x26040ff8b230a5a 0x88404183591bba 0x2e942cd89350f5e)))) (q (q (q (w 0x281c3a489db0ee2 0x21ec73289110e12 0x28642f28e6b1206 0x285c3f38a0b0faa) (w 0x3544ee8d1b13fe 0x24d4355879086b3 0x282c5038ba50b36 0xd661ac89fd0fce)) (q (w 0x281c3f3859b1415 0x14340de4447926a 0x23a40c681090382 0xfc4538821316c6) (w 0x1ebe68d89ff142e 0x2b944fe8bcb19a9 0x2e5c5818d130cca 0x12bc3d78ce511d6))) (q (q (w 0x1d843188681174a 0x3544ee87091416 0xd642c084a30bca 0x285c50c8a070e92) (w 0x1f9c530844702b2 0x2e9450546658faa 0x1b2464647af8fce 0x34e466387a5163a)) (q (w 0x23ec47e8af31186 0x168c4c0843b15ca 0x1a0433288f31bba 0x1ebc2568a0f0ec2) (w 0x346c4ff8a011346 0x179406a89dd0e12 0x1d243c483590946 0x285c3ea8a19140e))))))))) (q (q (q (q (q (q (q (q (w 0x12bc0418db48ccb 0x240c43d8e648f93 0x1f247358911126b 0x1ebc76d8a651796) (w 0x111c0ac8665141a 0x1f5450c8a070e92 0x268c2f283590b02 0x27fc50b87e71416)) (q (w 0x3544ee87091a36 0x46c3e4858486b3 0x21ac73283891222 0x10d4735890310f6) (w 0x27fc3f38a0b1346 0x1e844ae83591a36 0x358c5078277142e 0x56476d8bcb08f2))) (q (q (w 0x3922223c0d513ba 0x23cc5b18587092a 0x260428d8213027e 0x286422385f1114e) (w 0x1a9476d895d0faa 0x282c50b87a11346 0xd6406a87710fce 0x23cc73488e8888f)) (q (w 0x39b42b28dfb095e 0x16064d185870b0a 0x244450783310a29 0x137426c8555095a) (w 0x7fc6a1807d0236 0x260421987e71416 0x16040a289fd027e 0xd6406a89dd0d56)))) (q (q (q (w 0x199668d89ff0ee2 0x1a043b482771a21 0x128c2568a0f0c62 0x125c6f685630b06) (w 0x1f44c084330cca 0x5146a1813f13fa 0x283435585810236 0x1dc468d89ff088e)) (q (w 0x2f241ac80d513ba 0x177206ac7e71416 0x3545d2435989c2 0x284a06ac7e71416) (w 0x1d1c201832b1b6e 0x282474f8a06888f 0x24d473e40d581aa 0x177621a8bf68b03))) (q (q (w 0x2852332c0971879 0x180c76240d581aa 0x3bb413447098966 0x3cbc24a8e3b05e2) (w 0x43c7ca47af8d42 0x124e4378492914f 0x3a52437cac71c81 0x149427548e9895a)) (q (w 0x13c627888f289d7 0x352488c5351645 0x106c06a49359822 0x23dc448800e8837) (w 0x18d434582909123 0x25762e48a9891ef 0x8540f281b90405 0x12b443741e5815e))))) (q (q (q (q (w 0xeb417e486f8ef6 0x119a4c0c72b0e66 0x16e45ec49a38422 0x24c68945b99012) (w 0x1e161ab87848127 0xe124e1c0731c0d 0x11bc2388e5f02ca 0x11be3b983cb06b6)) (q (w 0x27d2238cc7b1551 0xfb61a78cf307da 0x375a4edc1250bcd 0x58a203c407175e) (w 0x1ca46af41f583ea 0x646300819093bb 0x1106220886515cd 0x18063bb860b1cd9))) (q (q (w 0x392a4fac02709ad 0x20d24fec10b0272 0x12b46d548358502 0x312c79149ff8d2a) (w 0x1384001807d193a 0x10c1ce4a01892e 0x120426a4a07808a 0x28260a9814b0f56)) (q (w 0x3c009847f09a9 0x14e45048ced11e6 0x2d444a844d58efe 0x171c2e689689417) (w 0x283e3ed8d02941b 0x2a72508c02b1571 0x220c51349b99372 0x28565c38f010fce)))) (q (q (q (w 0x28545c38159166d 0x19242e38bce942f 0x19344bd824311f6 0xffc3ea86f5146a) (w 0x285c49b83cb1436 0x1d54513893b0dc2 0x28945c3868d0c6a 0xf2e3f38a3301aa)) (q (w 0xda45e587e71f3d 0xf2e5c38a250796 0x358c3f38bd1144d 0xf2e3ee8a150796) (w 0x11fa50ac59b126d 0x18d4090847108b6 0x2a1a0d5c1ab0d1a 0x193401981ab0b3e))) (q (q (w 0x24ec37a880b0eaa 0x3e0c4a8868d0c6a 0x4a0d5c68d0eaa 0x7344a0445b88ea) (w 0x25c438a876688eb 0x25ec404894306da 0x192467288fb11ea 0x338449683ff0e96)) (q (w 0x285e2e389408ecf 0x38406a89530ece 0x193401982430476 0x16c43cf47678c6a) (w 0x15944df85870b63 0xc743d58d5106c6 0x1d9c2cd85971516 0x3b9411d803305a2)))))) (q (q (q (q (q (w 0x8cc37a880b0c9a 0x1dbc49781ab1152 0x24ec37080e10eaa 0x25420d5c68d0c6a) (w 0x167c5ea423b9f06 0xf2c3ee81aa8ecf 0xd8c2b289be8357 0x1a3431a831d1aa2)) (q (w 0x29960d58bc09433 0x158c538c3950b11 0x1dbc76d8cbf095a 0xc4c49c8d190986) (w 0x1fa43768a6508f2 0x18d449d83cb0eaa 0x220d5c1ab0d1a 0x1c6c2284a658936))) (q (q (w 0x1eac2d88dc6958f 0x202c32680331432 0x1a343aa82d10daa 0x2de22d8c635125e) (w 0xb7c36983611806 0x1dbc5d485b11dca 0x18d43468d6b01c2 0x1d543f389c10fba)) (q (w 0x1a34119894518de 0x22a40d583cb0fce 0x277467e41ab8796 0x16c6201884c8797) (w 0x16d236acac706dd 0x115465745b58876 0x22a606080d49017 0xd441f9842f1df9)))) (q (q (q (w 0x28660d081bc93bb 0x239a563c73d167d 0x247c6e485551b56 0xdac5bb88750766) (w 0x12b44678c9707fe 0x167407e8a7b0fba 0xaaa596c24b0d26 0x21d441d84670fc2)) (q (w 0x1a14245826f127a 0x29ec21483a307fe 0x258c619872d119e 0xee40a28f830fba) (w 0x1a4c3b78b2d128a 0x2ab45138a8d0496 0x2cd41b547e18356 0x24f607e83b31077))) (q (q (w 0x25b461981011ef9 0x34f44c78b8f027a 0xee419887d51572 0x2e341ff893d128a) (w 0xee467e89639f12 0x2e341ff893d128a 0x155448f8a8d1f12 0x7ac67b4b2d94f6)) (q (w 0xc409e817f131e 0x33bc4c74b3393c6 0x12e476781eb0432 0x2cce04189c11666) (w 0x2cde04182191ee9 0x2c24068822112d9 0xc8c59b898f017e 0x247c04184dd1666))))) (q (q (q (q (w 0x258c55c81211ad6 0x33f43ea87810e52 0x29ec34989450772 0x6ac556824b165a) (w 0x3e245c683ff144e 0x164c3f08a9d151a 0x258e3f08a9d151a 0x258c596c5911519)) (q (w 0x29023f0c7e1153a 0x25123f0c7e10fd2 0x30347d449638b3a 0x33f439482bc9667) (w 0x2a34599896314f6 0x11ea4b1c3b70512 0x20446a8899d0dee 0x295c5468f8f0f26))) (q (q (w 0xda4349876f14f6 0x6ac4b18a9d076e 0x1f844f689c1144e 0x103c39489a488f7) (w 0x258c793847b097e 0x289c3f089ed0d26 0x3543ab8c24881f 0x1dbc513840f08f7)) (q (w 0x1754004440f8d26 0x2ebc67247938bb2 0x217438e8bf48fc3 0x4043d6836b112e) (w 0x1c762e8824b0812 0x1eb63a48747151d 0x103a4b1c1f71f45 0x12fc5e8840f8fce)))) (q (q (q (w 0x14ec2a38eb6933b 0x14b408d830c934b 0x18346e88b3f1306 0x12b451684e50ac6) (w 0x237a186ca230b8e 0x237a516c0430292 0x162439e8565196e 0x27fc3c08619145a)) (q (w 0x1dbc18689a51b12 0x103c30e86930356 0x28d425687e91436 0x26745108a250faa) (w 0x269415b8d88861b 0x1cf42b18c3b057a 0x161435d85830f0e 0x1dbc51284ad061a))) (q (q (w 0xc364ce8a210d26 0x103c186858f1445 0xc343ee8a32861b 0x1e062cb8a8a861b) (w 0x29453848df88ea 0x2676186840f0ede 0x269654d8ce11315 0x28b637684b30ce9)) (q (w 0x1b7a2cfc59f081d 0x1bdc45286df892e 0x24ec18e8e3f1a32 0x1a4c3b7873d0ac6) (w 0x12b464b87e9081e 0x267433a4a71861a 0x22946d586f71aba 0x12b464b8a711ae6))))))) (q (q (q (q (q (q (w 0x1fa4186840f0d26 0x167c51d84c3133b 0x28fa261c7e9081e 0x7344ce8a718b1e) (w 0x103c18684c31272 0x2dc43c8499d8fd2 0x1242599cf83028a 0x130c49c81cd133a)) (q (w 0x130e3f4830d081e 0x103c349876f1665 0x103a4cec30d0772 0x2cce4ce8a790b32) (w 0x1d9a5b8c59b128d 0x24fa5c7c40f1666 0x103c5998b8f0b36 0x11d25c7ca771667))) (q (q (w 0x2e3c599830d0b3e 0xc342c784748b3f 0x103c2cb840f0b3e 0x45467f459f8b3e) (w 0x1dbc6124b3392d2 0x250a5c7c30d0d26 0x237c2cd858f1f06 0x179438a8be4974b)) (q (w 0x2cfc2c2836d0e7a 0x54412588091606 0x24b449988f511d6 0x171c2cd8b710f52) (w 0x6ac3c48ce107fe 0x12b4186840f0d26 0x1d44261899d0b3e 0x26742cd823a933b)))) (q (q (q (w 0x1e5c3ee840f0d26 0x2e3c06a830d0b3e 0x1bdc36f84828477 0x184c49d831d1c66) (w 0x2cfc5e385850e7a 0x2a64670898b02a2 0x12b412a8c970476 0x1a4c3b78ba50ae6)) (q (w 0x130c3ee830d081e 0x8ee5c780d50b3e 0x209c0bc8b7f1299 0x1b7e4a188d7131a) (w 0xdaa3cbca09167d 0x1b7c40880eb1576 0x2c0c4bd894311ae 0x1ea447a88eb1012))) (q (q (w 0x1e2467083ff0b8e 0x1d1439684c30356 0x1d5c06a81210f06 0x4ac3cb84750dc2) (w 0x1ca449d86f70fd2 0x167c11d872b081e 0x1e5c2388693061a 0x1cac2cf87dd061a)) (q (w 0x8ec394893b0dee 0x1fa40958693081e 0x250c09e898c8243 0x294670858f0746) (w 0x4844ff8dab08e2 0x1f74186876f08ea 0x1e0c396859f0986 0x24ec37b875701aa))))) (q (q (q (q (w 0x1a4c207823b0e52 0x4862cd88de814b 0x2cfc4ff82551411 0x1bdc05281210ae6) (w 0x8ec394872b1276 0xc3420786930b3e 0x294015840e814b 0x163c55c40a58faa)) (q (w 0x136a090caab0fce 0x1db402281ab8dee 0x18d405283871926 0x2a242cc8c7e8477) (w 0x103e3ab84fc861b 0x295c3948e291a1d 0xf347d480871cde 0x2941c3859b12a6))) (q (q (w 0x484186840f0d32 0x266c09181628987 0x21746be820b103e 0x2bb407e88b11252) (w 0x254c02b8075010a 0x3a546d584db07fe 0x1f7c7688a4f15c2 0x130c55c8c950fd6)) (q (w 0x1a64052840f01aa 0x130e090830d095a 0x2b841f885d7038d 0x30dc6298d1d12f2) (w 0x7fc28f802d1f92 0x393c1a7824b0866 0x3544cd8a611b56 0x21fc0b3816b02da)))) (q (q (q (w 0x254c7d683c5027e 0x160c3f38ab90b36 0xf2c6af873d167e 0x2b143a684c313f6) (w 0x1a6405283870ede 0x130e090830d095a 0x358c0d5c2bb0355 0x12b4261829b1bfa)) (q (w 0x1dbc090830d0d32 0x48654d80a5070e 0x5dc453806b0905 0xc363ea81208537) (w 0x36b2261c3ff1cfd 0xc04098442b8856 0x1b846cd413188ca 0x23ac1378b030ce6))) (q (q (w 0x13f63c48ce51772 0x245a2cfc3cd1281 0x3384506898b1c6e 0x3a6427e87e7151a) (w 0xd3c5458fa90e52 0xffc4a0874b014a 0x167e34d876f0b3e 0x26d443d89a31235)) (q (w 0x331473e826f1206 0x10d41ff87e7151a 0xc344a080a50b3e 0x175e20780d48b3f) (w 0x167e3888c470b3e 0x25b45b68c59131d 0x1ca427e85d10ada 0x1a6c3b78f931f52)))))) (q (q (q (q (q (w 0xffc052834f0e92 0x29042eb87d50242 0x167c3f38945153a 0x16ec27e45d78fd2) (w 0x1d4c7d483928dbf 0xc321c9c5d7119e 0x1dbc51f83ff09fa 0xd3c3a287290d36)) (q (w 0x171c052840f01aa 0xf342b0875308e2 0xe4c3f4859f0b1e 0x40e01e81028baf) (w 0x202474e8be306e2 0xd3c21a876510d6 0x18747c747df8ea2 0xe4c2cf85d71286))) (q (q (w 0x1efc4328e9c8727 0x160c2c485e50236 0x1f7c48145d7886a 0x1fae37085d68fbf) (w 0x23d443581031d39 0x10d466280ed19ca 0x20461ff87510eca 0xd3c1c681030715)) (q (w 0x12b43f586748207 0x2ada3f5c0a50ede 0x20241b683ff15d6 0x371c2f287bf1206) (w 0x35d412184810272 0x175c256866f057e 0x10d41a786e10df2 0x2f8c2b68c668cdf)))) (q (q (q (w 0x233c13783ff1772 0x1f9c337893b0ce6 0x1ca439587531d32 0x1a6c3b783cd1f52) (w 0x103c06a8751069e 0x1cf43f5466f814a 0x331449d8bd504de 0x103c06a869b014a)) (q (w 0xe4c230812b0cde 0x1f744a88cd90b3e 0xe4c230812b0cde 0x15b467246738b3e) (w 0x23ec4048af306de 0x19cc3708d9b1206 0x1f744a883ff0f12 0x103c06a8751069e))) (q (q (w 0x1184095866f014a 0x19be186859f0726 0x19bc339c7e91271 0x16644748a3a8fd7) (w 0x35742cf87e90dee 0x2c4c34d83930fd6 0x29021c9c29d0cde 0xe4c337859f8fce)) (q (w 0x2c0c57343938fd2 0xe343c283888cdf 0x167a34dc387143a 0x1e160528121086a) (w 0x67e774819f1925 0x1e163f487d50f09 0xb241928efd0d99 0x14644298b1911a2))))) (q (q (q (q (w 0x39ac3dd85a50a02 0x240c67287a70593 0xd3c3a585b911ea 0x1dbc32b8c6301aa) (w 0x1e1466c8387143a 0x1d941c989ed1562 0x1fa45208789014a 0x169634987d50242)) (q (w 0xffc366cc6301a9 0x33643b786930b4a 0x233a2d2c7e91482 0x11422d2c5a50fba) (w 0x240c6728d270592 0x1d943c485b911ea 0xffc1a78387143a 0x169c42242c98e96))) (q (q (w 0x169e28c86b91632 0x16923c2c2c90619 0x1f7452645a58fce 0x207e2c785a48fd7) (w 0x399c39e816d0b11 0xe1c3b78d5f095a 0x1e1c2488845814a 0x1a4c3b7881f147e)) (q (w 0x207e1c985a5147a 0x1ca42488d5f14e1 0x28f40528387103e 0x28f2248c5a50726) (w 0x169451f881f8b1e 0x2fcc37b87b890ff 0x36840b689851b12 0xf2c39e85830b12)))) (q (q (q (w 0xe1c3b78d5f095a 0x1f7452684910b4a 0x3541a787d50242 0xe4c349887f0efa) (w 0x166451e4491814a 0x124451d85a50f73 0x21fe09f8d2a8923 0x1b72248c7e90921)) (q (w 0x12fc3b346dd8012 0x124624886728ecf 0x250c2d2858f1281 0x234610c8e348ce7) (w 0x3541e28cfd1f65 0x16943a287490e96 0x1be406948df8ce6 0x18d471183970106))) (q (q (w 0xe4c05283870ede 0xb2237cc6930b4a 0x48406a88e9886a 0x27bc34987d518c6) (w 0xe4c052876f0cae 0x1be4494c7a10922 0x1be6339821911a2 0x1dbc63186f505ed)) (q (w 0x388c34686350eaa 0x1be449485a50726 0x12745ca42f78ce6 0x9a224ec5a51c46) (w 0x1a341c9876f18c6 0x1f343e5819e8df3 0xd9c2b489bf0f3e 0xe1c37c82d104ca)))))))) (q (q (q (q (q (q (w 0x2c2d28e23014a 0x31e445d419f89ca 0x1dbc1cb849d033e 0x1e841c980a5070e) (w 0x1a3431a87550ce6 0x334a0cfc5a51c46 0x18d42654367996e 0x1a343aa85a51c46)) (q (w 0x183c3e381e8893b 0x39f464f8121032e 0x215470d8b03092a 0x9a409a836d05f2) (w 0x127425484810486 0xffc1b38dcd063e 0x67c63180d5069e 0xe4c05283870ede))) (q (q (w 0x19cc24884610256 0x1694711868d0c6a 0x12a424c8374832f 0x65c0018dcd072e) (w 0x1dbc31a868d1c46 0x16941c980a5070e 0x396c06a41978ce6 0x7a62c0830c833f)) (q (w 0xbdc0cb89ef1242 0x294248839311be 0x7a44f741978b4a 0x169405284910726) (w 0xbde2ca8a7c83d3 0x155453e8591151d 0x7a60cb81e91242 0x7a42d286f71c45)))) (q (q (q (w 0x1dbc6314197832e 0x25fa0f4c68d0ce6 0x7a406a8ce10592 0x18d44978121086a) (w 0x16941c980a50cae 0xbda17cc7a10922 0x3543ab83c519fa 0x10cc0ff812f0e9e)) (q (w 0x1dac0cb82f91322 0x19cc24885a5014a 0x65c0f48a9e832f 0x24bc474812083d3) (w 0x3543d080a50cae 0x27ac54f863503d2 0x65e2488393032e 0x27ac3d086570f09))) (q (q (w 0x7a624880a50726 0x124405284350619 0xbdc0f486cc85ef 0x7a6339876f0d26) (w 0x240c4f9887b0261 0x287473e8cc50592 0xc341ff87a1070e 0x16941c980a50cae)) (q (w 0xbdc0f481970922 0x19cc3b786930d9a 0x65e3d088e88263 0x162433a811b117d) (w 0xe1c5638d5e83d3 0x16642d242f9814a 0x160c0a48a60863f 0x36ac6e8873d11c6))))) (q (q (q (q (w 0x12b417c87d50a1e 0xc7c49f85551abe 0xe1c3b78995120a 0x12442d280a50c3a) (w 0x1df4499863705ee 0xc7e1c981310d26 0xe449f86850559 0xd5c08d813305f2)) (q (w 0x179c1c58389102a 0x1ae4364832504e2 0x1eec6ac87a51426 0x1d943c48af115ca) (w 0x2941c38a1d0cae 0xe4c499894b05ee 0x20f44398b0315de 0x21d45798d3910ee))) (q (q (w 0x1df450b84910e8e 0x169409885730d26 0x1df44a0831f061a 0x1b7a01cc6930262) (w 0x42468281bf0e7e 0x234406784e303b6 0x229c2a780991b8e 0x28b428d813f1df2)) (q (w 0x24cc4bf890f12b6 0x195c66282c904de 0x1e84230812b0ede 0xd3c3a386930262) (w 0x8440ff81eb17ee 0x1694232832308ce 0xbdc01c80d507fe 0x4ce05283930922)))) (q (q (q (w 0x93c27983090b4d 0x2ddc77c8ae50f76 0x21d4516851b1606 0x27cc499897f10e6) (w 0x3314164813304de 0x4843b2878901da 0x3541a783ff0faa 0xe1c50e86570072)) (q (w 0x16943d080a50726 0xbdc34981310922 0x13f42e389e88073 0x1d2c16489ef0c6a) (w 0x1df406a834f07fe 0x2941c9876f0cae 0x4c424885a50f42 0x4ce01c82f70d26))) (q (q (w 0x4cc4a38d6317a9 0x16940528393070e 0xe618680390262 0x4c601c87dd12a1) (w 0x388c099c7dd1585 0x76e2d280390dda 0x311a127c0390265 0x1f7423842c98072)) (q (w 0x7243ef42f78072 0x371c2f28a610f7e 0x126c3268cc10486 0x18743ee8d770dea) (w 0x10d401c84610256 0x12443ea8121014a 0x388c37086350eaa 0x1df406a85730b4a)))))) (q (q (q (q (q (w 0x3a4a184c68d0262 0xbdc3be83090dba 0x93c31a868d0592 0x4c401c839303b6) (w 0xc4c55e8e928263 0x388c6b1823b0a46 0xe4c05283870eaa 0x4cc34c80390b4a)) (q (w 0x386a098c0390262 0x358c37a864d1366 0x18d43468e2305ee 0x4c4272824f0eaa) (w 0x16941c980a5070e 0xe457585a48263 0x16ac7a741338fba 0x7fc0168e9318a6))) (q (q (w 0x694727851f0866 0x21142c18dab1332 0x4fc0b5816702da 0xd3c125873d1982) (w 0x12b417c83cb0e9a 0x11c454c80d51abe 0x1dbc4a889f916a2 0xe4c24885a5070e)) (q (w 0x1a640988039014a 0x165c01cc7dd0266 0x1bbc22d82de8263 0xd7c29188f70626) (w 0xe1c3b788d70eda 0x3d6c4de8757014a 0x8ea099c6990c6a 0x30471181330962)))) (q (q (q (w 0x103c01c813113d6 0x2daa098c0d50d32 0x2a72099c6990476 0x11cc24041678fce) (w 0x15146d5416b8f26 0x1a640998dd0834b 0x59c3f38c6c8267 0x27fa098c0390262)) (q (w 0x52430688e71f82 0x21ac0f4414f829e 0x39ac09989030dee 0x179434c812114c2) (w 0x53c4c78433119e 0xe1c6af873d0b06 0x290417c876f095a 0x36a2099c7d5014a))) (q (q (w 0x358c2b980390182 0x30620780a5070e 0x4c406087e70265 0x1e1c1df840f0fba) (w 0x3543b787570d32 0x239c2cb88d68183 0x28fc202896a8263 0x53e6bf88188267)) (q (w 0x369401c87e718e5 0x366a060c0c10072 0xfcc5fe416790ca 0x358c0d5883683b7) (w 0x1a640528387095a 0x8c470d41ab970e 0x1fa41e782bb0d32 0x3041b480a5070e))))) (q (q (q (w 0x7a65c3803902b2 0x8c626486f716d5 0x44030836508b5 0x7a411883670262) (w 0x38fc1e786911dde 0x2e1c0d587e90626 0xe1c3b787550c6a 0x294060836902b2)) (q (w 0x1e02030c6990072 0x31bc098c0390b36 0x37420f4c0390357 0x8c634c86bd0dee) (w 0x18411884ad0355 0x11044c741ab8072 0x2de405c860d0242 0x30401c80a5119e))) (q (w 0x262a118c5e50fba 0x2e430681210882 0xe40528a991c66 0x166c2f287dd0182) (w 0x160c6e8851f0462 0xe43b781e9095a 0x6ac39e80610d32 0x243)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456776133339973017135667135255494038388785156),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2576153253188748146221171624812585),(13,314473646274561299195126587417),(14,9887797135016103903245),(17,7674638256168252850309),(21,17046683745),(27,419250309122047034703644909542538930888724),(28,16711999512),(29,886454532439467932373360123908),(36,62266801009150399167463567),(38,8191250673024489439367),(42,64987179143083960426365063),(48,1121523316178026697),(51,2211017883516157902312198535028742),(52,27038962371691806019827908198121344988148683292676),(54,6383334645262242160775),(73,115758484614792717451845673),(78,71334740861516989435453573),(82,16711999542),(84,389300641935232441916208542080267184160785),(92,140202431144134),(93,549707643026093256057979797638),(96,16711999540),(101,515045321926098099812703469702),(106,1474612),(107,12886237337),(110,117654254436425),(112,127008962437301),(114,123159664312345),(115,8707894651364148945029),(118,4685909879624235917343),(119,2150145887743171632728846970822662),(121,14647097636781151133702),(122,314474552821352054828417941533),(123,810733705034899477),(129,51509978373950099690528759772688351253),(130,15717068780757343856017412),(131,11806208975237504294929),(139,824244503850426503),(140,98966516703367),(142,14647012049144898576388),(143,11437512784544503373843),(144,1121523315842318537),(146,14647012062339038109700),(147,107598198429891477224464425),(149,12886237208),(152,136904701558881),(153,7896071240446439505981),(167,10367642178258853093398),(171,92914571714612),(179,11474446838077608960055),(181,68010231742054406217244806),(184,7895855029177391915049),(199,67102393593621030745907342),(200,9224385467181551575197),(202,7416460413524660895889),(203,38388006918185803495940137),(204,75566055071195379099197599),(205,837758051981418645),(206,1004404982089482395),(207,9187325323304106098740),(208,995397782834733202),(210,8560302679977648242821),(211,136900472733736),(212,136901412257846),(214,7932955736241568268441),(217,8301958157964865118341),(221,9298154414233064145051),(230,136901479833684),(233,314473646274736963223181254703),(235,557121078272726585324201902213),(237,287221736446438968159098896404),(242,549708248595942827329437540497),(244,136904701640918),(247,386578382959305066761281567924922548912145),(250,84625951183758698876117000),(252,66498484090639526938181777),(257,7674633752569565028492),(262,4685968444011913281567),(278,1013431426018992285),(281,1121523865933504665),(282,69218419633349396719222920),(283,8449478085502700003490),(284,4686022490505305563183),(287,2150173131189928875084353894891550),(288,8523224525002509590663),(291,2535603289261842402432283144724521),(294,107598235323386772274356229),(296,6678482549341814923397),(297,59156568563266547544185103954687098884),(298,127007083225174),(300,8560226109434912448583),(301,16980549732),(305,828761848849604741),(308,810742502202318980),(309,1026915284316102788),(310,1026919682631049348),(314,557135585567047417109750620296),(316,1711436585126035507),(319,8523364151435908800665),(328,1044961022799421613),(329,819750800968704134),(330,1035927981531660455),(331,1035923583082487942),(332,1035927981128999046),(333,4279989567306056674019465418129553),(335,8302034745000006516893),(340,7121289988698641997972),(344,292187098531873319065309487142),(345,126455716831369),(346,1121530463204860088),(348,71939794170730649237242037),(350,8523413693780588830886),(357,210469454010749894714980565017),(359,549710363109187388973622886534),(361,118208708272223),(362,1035942826683719814),(363,1144019871287656606),(364,1441255788969967664),(365,1335320),(366,11363649245956354228265),(367,102266259734690),(368,9187383869000824160409),(369,14905446628856040955950),(370,11363649242107861958661),(372,940931148534693700615275003949),(373,107598678058756990325727277),(375,64986551926768805078007944),(376,76775349870719781553152165),(377,105016045478050),(378,9002839869819446468756),(382,609140250887782074883392061588),(383,138554371768461),(385,886396201694690895436865437737),(387,7261894955399589720474234959290400),(389,3568263527607189246879915393821370851401130001),(391,11806479192864682352657),(392,64987548150027427373047942),(393,1099005318041018569),(397,8191345248066774179987),(398,8560329705974398378119),(403,11363757363134139375652),(406,1139536613296603300),(407,11806208974138261053457),(410,32038895664264827462058000),(411,869299743725289634),(412,314474553411841525468658655257),(414,102266460979345),(415,140203236565127),(419,869287647755051080),(421,2576123542324171682469133957726216),(425,3991994021428548795075370103158827757202644996),(428,138553499295951),(437,1387141674136010772),(445,846777897163456660),(450,9076653869361651949718),(452,1396149973036613654),(456,11843372712352948125756),(462,855785096552431766),(466,6936804533563372576901),(468,7932969250889076744342),(469,9002835366219214913669),(473,11806208974137992618001),(477,77075699505508196780597405),(484,7416311777694326096017),(485,75264155635157153091076264),(492,11437512783995016241174),(493,7121289988698641997957),(495,9113547359708362563741),(496,74356870735914802328141919),(497,968374535534575763),(498,8264852992934283845665),(499,4685909879623765975069),(500,16980574422),(501,15385147559110341468186),(502,31133566480215799031472148),(503,609136020496080754006604038278),(515,37783433282871452972195881),(518,307041168527758110209454997532),(522,1139514621251829917),(525,139101174472756),(527,1139514621721690274),(531,74357129229031411410845828),(533,37783285587324972227100694),(536,14905446628856175190060),(542,1720444882952609847),(543,14093884494344268242975),(547,37783433323410446352719904),(548,107598382910852910686052425),(552,14020088513050138124341),(556,5152281742740121736583994464714894),(559,7416419879479216906373),(567,9187347844052901175449),(568,16913186940),(569,1013431426018943123),(570,136901479268376),(571,548888),(572,1121522214787014809),(573,1121531562716225588),(574,216060880781411),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(580,21103604058730494755186195042805252104),(585,14647165196274395291652),(591,125357748953220),(592,125358017388676),(602,999917328669024391),(603,11806479192864413949969),(604,69822882403525879189782660),(605,549710363957796167558068674705),(606,1035945575865442438),(609,11363757335096324431892),(611,314474552304843223513463832608),(616,74357535124984168784773257),(617,1031423831812808851),(618,4706076166052303528145285402607748),(623,15053020595190753755202),(625,923326993851793540),(627,932334193106534532),(629,126457260597391),(630,986377388634980484),(631,725163659088871452),(632,8043748803320638677191),(634,37783433336941040001228877),(635,126035128867289459990233148),(641,76775349870719781284741294),(642,604184865318429934631098286216),(643,8560316192426267582662),(644,574474001627545014367587459225),(650,255035295425001063863829135382),(651,314473646274736963220564008998),(653,1121516718168203417),(654,1013428126947205273),(660,113260906135695),(661,8781663611061588770958),(664,16643792969),(668,70125999540869394259697826),(670,62569327548896197049720968),(672,8301967182756440096913),(678,8032775134194596154548934880378912),(688,1121530463137497257),(691,1139536614974365860),(704,314474552489409746191140593681),(706,122060220711062),(709,1148536115969646727),(710,1148538315932745878),(719,136902083346496),(724,11843381721201470308412),(727,628947897159989211547749826710),(728,123617277219031559224901678),(730,2576153250165031459983563279294484),(731,628949711360505988119847649435),(732,8782575547291691768124030245576745),(747,4990005140191114650248081272397877),(750,96718751479049958212427805),(751,138553499295900),(753,106389051217826614702506001),(758,1144031963700273247),(761,2576128491667288936085707345477676),(766,114852565098911131306205244),(768,140202431144086),(779,11437512784544772055078),(781,136903559970902),(791,108207236208800712819785766),(793,1121500773102297223),(799,628943061603883831368224251945),(800,14093884494345342033979),(802,5152348602382944499075917903282326),(804,15385147558008749203492),(807,1062977070777794724),(809,38388006841624609830600733),(810,16644636697),(815,59487313999912299240833095701996822626),(816,38387453520386983515840553),(817,7181353014),(818,7674624745370176069774),(819,108202919607636518030991401),(820,108203546823956623799140390),(821,1108012517295775942),(822,136903559659584),(823,15237582630762551107615),(824,8301823051074750234764),(826,1071984270166769830),(827,38387896201687066527186975),(828,7563953288127307718796),(829,8781690632659889864870),(839,8560302670631463493777),(845,6287839163020111044943508718927876),(857,9150634525732254580777),(858,212945635140021792123253735428),(860,4095636594410358423596),(861,134705074331846),(863,14093884496543895789647),(864,32947139744644019507281964),(865,63473212966837899587181743815665393708),(866,8302034753246343700625),(870,1121531562715979828),(871,1639378441399271468),(874,7708078258235046549356053585633300),(876,614073270296196918405652258838),(884,1648378493358686254),(888,16980549846),(889,1144045712428351662),(893,70126220951342273258922161),(900,8523409190181364228249),(901,37782658519626953905217568),(904,16710795328),(905,63477533132466806794758607021189611540),(910,2535588433074086231779260043173917),(913,130568490055422470280331314),(935,309520675531379683284700364822),(941,1139511323186667673),(947,10201342025),(958,1121523864993964185),(960,117654254419993),(967,14093884494344469831742),(968,9187523502031695700121),(969,1013431426018943109),(971,4706091021332848757699277539786884),(973,56826302738945650591973523),(977,138546787393561),(981,7932987261437885997188),(982,15301845109),(983,628943061641223229214865916057),(984,38385793119740276106379296),(985,1071984268623085677),(988,105559626424384),(991,1720444884026638398),(992,38387453479834795660148768),(993,138555311251631),(996,532374972757682964120619630737),(1000,9076653868811761819798),(1008,11400659863432441069628),(1013,136902083575872),(1015,2150158270771006118226982751887364),(1016,67102393472023290916814995),(1017,999917328065093785),(1018,1787965337157812228),(1019,15237542063728671211558),(1020,96718677692073663508422681),(1021,1823994134176776196),(1022,74356280566225577106915463),(1023,7748447747163028619411),(1024,15385147574505182167100),(1025,6789122481387425824901),(1026,1044947826982289544),(1027,3514653),(1028,3547445),(1029,9408879910273146044591),(1030,1112492474403037348),(1031,3318029),(1032,172884213550892417266390324625393731174421),(1033,4990042279903893536822650238845076),(1035,8264965591174996852832),(1038,3449113),(1039,105559626539072),(1040,3547417),(1041,126450683093065),(1042,3318043),(1043,824242854582845526),(1044,3547421),(1045,3383583),(1046,3547423),(1047,13023973324872827199510),(1048,3252517),(1049,14905541226988472623148),(1050,9039760381214232797353),(1051,1071983720276877513),(1053,1445688469291827220),(1054,3449129),(1055,3481897),(1056,1103482525362364551),(1057,1769972931565568044),(1059,1783483730447679532),(1060,262470492148165809933201719312),(1061,1819512527466643500),(1062,1842030525603495980),(1063,1040453574143393993),(1065,14942340130748496445506),(1067,309521886338902304169849667620),(1068,9076811512392852299977),(1071,8117414155484079988869),(1072,2924855),(1074,3137847),(1077,3547447),(1078,126035018231867610875183154),(1079,8781695141207789461705),(1080,1026918033095172228),(1085,3547457),(1086,3252569),(1087,968387732626989209),(1088,6789217058628868120709),(1089,100062068129817),(1090,73753035317191153793925269),(1091,53199193175658590463164552),(1092,14610298737421724516418),(1093,74356870862036485904154783),(1094,756685010740740136),(1095,7932928713543084351635),(1096,9076811512392852275335),(1098,3416405),(1099,3481957),(1100,3514709),(1101,12655038443398636167190),(1102,11437512784544503603222),(1103,900800198816596040),(1104,80273342496852),(1105,5111711971772587458231506138464396),(1106,864771401797632064),(1107,5903665252851260727429),(1108,8412152194057900466201),(1109,3514721),(1110,1134987379439861884),(1111,9335178535360335151292),(1112,1143994578694602878),(1114,3416421),(1115,3449189),(1116,828750302635278469),(1121,3449191),(1122,3481959),(1127,138555176222816),(1128,7674561691126296838279),(1131,963850593599782998),(1132,628947897897719350262158770324),(1133,1121531562514907305),(1134,124826092412252981700476978),(1136,1035908187637710950),(1137,684627416702812184),(1138,7932969247590541836447),(1139,1008886589873487968),(1142,8117414155484147056661),(1143,657604719426961424),(1145,8043748802220925706402),(1147,127008962420909),(1148,1121499673590669445),(1157,74659729681887830950191268),(1158,9187509997278986576008),(1160,2576175533993429144267357254049809),(1163,7932928701448255119508),(1169,108203399286036679835312166),(1176,38388006850631808615440401),(1178,869298643609600052),(1182,210469453936931386624741416977),(1195,1040449724912705683),(1196,1040455222470844551),(1198,1134975282328608797),(1199,54709649410832983379918876),(1201,2576153250165031459983562138394644),(1202,1134992872366907445),(1207,73751264213558706180432025),(1208,8523395679379462021252),(1209,63475357754257671850197139),(1214,711649014467035166),(1216,63777921358654241313570964),(1219,689133764974657566),(1226,11806353092076256960529),(1231,7896021699202881994838),(1232,94001324810660692282327078),(1234,76772619279659530185089077),(1235,419247152002633912475140212974033521770502),(1236,15938558905564990767164),(1237,7932955736241568268447),(1238,604183654732200676539210301577),(1239,9408663735840825090183),(1240,136354073264332),(1242,1121489227089125521),(1243,8301940153461960220805),(1244,139103255052384),(1245,8449437548707872874653),(1249,7416419867934277705863),(1250,7895967656007152246870),(1251,2576175535806559587752570792615984),(1252,61964864567030738534408327),(1253,64985740238497216365363254),(1254,8560320688878599078021),(1255,1031448023215964293),(1256,11437373174605322559519),(1258,7932991765588678590617),(1259,7932969247039242313863),(1260,9187514494832574906515),(1261,21103644608692608973194863281422131204),(1262,38387121307833780555612201),(1263,9371765736939972976680),(1265,887310291930628229),(1266,574464933503090080909326614660),(1267,109962437861416),(1272,1724914395572043808),(1274,7674750867053080780933),(1278,64987179224165797961343123),(1279,1040449725382860933),(1280,8301998716202987495557),(1281,1116993323170717828),(1282,101717107875892),(1283,855785096552194183),(1285,138550612819992),(1286,85770296369245),(1287,1581182),(1288,17047486590),(1289,114852565098911131977130029),(1290,819738701575397430),(1292,4482878044082744748514611005898892),(1294,1491011),(1295,1441187618040832017),(1303,93091014645392451370721300),(1307,7563957791726800871560),(1308,549700692145365843257385468049),(1316,11363649248705133256724),(1320,7932928714642126086279),(1321,77078171616918101954863252),(1323,69823878703367138647023751),(1325,77075810226508334890238102),(1327,67704494910301063121977368),(1328,1144037465621373086),(1329,3969690553638714945877731433676775144420655140),(1330,1031444175261311109),(1331,1040455223410761924),(1332,4564091872093458728512109260570781),(1334,136349240836228),(1337,9003074085041173471428),(1338,9002857885867424759941),(1344,14020592917858610585653),(1345,14905446623357811671084),(1354,68916889154720540321357977),(1361,1040457423105220809),(1362,126035128835757662777286697),(1369,314467903544966811121101479977),(1373,8412679160296561352741),(1375,68010268698597895616839708),(1380,1607818055877165076),(1385,9408663735840623763606),(1387,1148544912062988454),(1388,6715326495144419672197),(1389,11363487112520941248532),(1393,11806208974138932191261),(1394,14093884498194169839678),(1395,14093884498192558907423),(1396,2629929),(1397,138551887888481),(1399,3383607),(1400,14093884498192760234015),(1401,3416445),(1402,14056855885013754445856),(1403,7564052382712138514580),(1404,11437373172956055117855),(1405,9371810785588281720979),(1406,1148541614467260563),(1407,1148536116573626521),(1408,711652310518341665),(1409,3383679),(1410,2576175539736011340463570250334263),(1411,314474553264204533479919493149),(1412,38388006850642804872568861),(1413,56826191963905616159858828),(1414,7932928714644005372054),(1415,1013428127551529110),(1416,11363757328498918924313),(1417,101709120864280),(1418,16443154556),(1419,8032775075259130361906439567818796),(1421,7932969247588931018888),(1422,108203214782563847118823494),(1423,11806353092076122742801),(1424,14020088509750731038780),(1425,314474552489432272435614580767),(1426,101715093651496),(1427,14130777965446639697951),(1428,11400551742402673942569),(1429,8117504253867792375965),(1430,123151745474633),(1431,9335151505515361149124),(1432,14020097521897922011165),(1433,815233455163605020),(1434,2629941),(1435,9187383872848443678865),(1436,15827743316089871400992),(1437,8265109703064537825376),(1438,11806488200064138469401),(1439,1040449725517078678),(1440,999917328266346631),(1441,14093884496543291547703),(1442,2576153250165031468994611160285204),(1443,1044958822098583688),(1444,725165861937610782),(1445,2629943),(1446,1112492474403037332),(1447,67101249760377172994998414),(1448,138550613057660),(1449,38385793097219529056239648),(1450,262470492037476332793191841836),(1451,15237582613718174720038),(1452,9002857885867424587923),(1453,9187586568369598701721),(1454,7933005284632488460420),(1455,631407152995754114171500994708),(1456,9076626847213796114495),(1457,7416311779893550694533),(1458,75264192528645300509917319),(1459,9408695262688423854230),(1460,14056991010045139886135),(1463,689132662241525788),(1465,1044947826982305928),(1466,105015844151461),(1467,3416373),(1468,1008926177124515936),(1469,11806488217657465503775),(1470,9076766473647195152519),(1472,6789226074075533926550),(1473,1148522920622260386),(1474,1724914395571945504),(1476,9297843613625530097688),(1477,8560158546095726952584),(1478,138546787311701),(1480,11806208974137992667153),(1481,8449622213886123122823),(1483,3383655),(1484,8191322743814277611670),(1485,57429880105953286979477646),(1486,9408695262138332397718),(1487,1008908031625003048),(1488,1116980129031184516),(1489,1144045712428294318),(1491,869294244422164616),(1492,127008962699471),(1493,38387896201690914952200230),(1494,309520675531348156986790510623),(1495,3121461),(1496,3121509),(1497,11400650854583918886972),(1498,309521886338902304169849552916),(1499,136903559987286),(1500,2576175539735826751410799137669158),(1501,16711139412),(1502,37783433390982034291671069),(1503,136353804632183),(1504,136902620225600),(1505,314474553190408538990710325280),(1506,314474553264218049226603929629),(1507,1108005919286091926),(1509,1121498015665127448),(1510,1121498017678393368),(1512,109963377385526),(1513,83569393868824),(1514,109961364119576),(1515,8560316181430479790216),(1516,11363716799950899028004),(1517,1121496924677243028),(1518,1139531116677685405),(1519,11806488200064608370720),(1520,11437512784544503603238),(1521,11437553318590417379366),(1523,16643792921),(1524,257511175503508768520681955336),(1525,9150274191577006022788),(1526,7121267459154894831764),(1527,75262384554053699334561942),(1528,1117003217700716560),(1529,38388006895662307465281567),(1531,11806353092076257116189),(1532,9150490364358582894632),(1533,9408852905718818726041),(1534,287221736446443471758726266900),(1535,309521886338974364513270726688),(1536,37783433354935644281241632),(1537,74357940935341591244529842),(1538,122060220588179),(1539,9002857885867559002276),(1540,1022576255735541137062188507191),(1543,55616491349508640773226512),(1545,851279847053607069),(1546,117654254436377),(1547,119688268305299409180672066),(1548,16711139452),(1549,75566055071195379098968221),(1550,1139538264443338916),(1552,123314344747336099095494722),(1553,11437553318590417354790),(1555,1121499673590669476),(1556,1121500773102297238),(1557,11437553313091718209561),(1558,1044949476249239623),(1559,1720444882952634419),(1560,11806479192865823260701),(1561,1121531010141839510),(1562,292173496603584993958035767328),(1563,37781330218939061262123040),(1564,1878069769794920477),(1567,42207248647614553676782130088520089747),(1568,15790975927630359339028),(1569,62870046267194771252543621),(1570,11806208975238309740589),(1571,16711123028),(1572,38387896201692564219666470),(1574,828746454008922145),(1575,13134545706772720951337),(1576,93696104744499372399837215),(1578,40877939517238254298639882952757133456),(1579,55617266207344130883035289),(1581,67101286662874168734933134),(1582,6936696433976968110220),(1583,7084252354570109820981),(1584,70126220901798828529885329),(1586,74961702756264320693428377),(1588,1445689568937689110),(1589,19647332212727234408218646),(1591,123159664394265),(1592,123159664853088),(1593,123158724870169),(1594,123158725328992),(1595,8302025743298779676831),(1598,8302025743298712887456),(1599,139654687866976),(1600,314474553190408538990575878175),(1601,14093884498192089227295),(1602,9187334333253817720985),(1603,125355601207437),(1604,1121531563521679544),(1605,16710893652),(1606,314470321470415540720478142508),(1607,4624934140076169162931527503552660),(1608,1144019871287582878),(1610,1040455223679312073),(1611,118210789040275),(1612,609126650177158998776142250116),(1613,14905446628855839596585),(1614,1044958822098567304),(1616,1107989974287311011),(1617,4990042272347147856988088550359193),(1618,828754151395762311),(1619,14093884498192089145375),(1620,140203236565158),(1621,7416419867934143488133),(1622,14094316880042885357686),(1624,11843381719552337100862),(1625,107601666485341776404848676),(1626,846777897163235461),(1627,9076843046387410083975),(1628,1022420481855627428),(1629,1022418282630906004),(1630,9150634509777724842023),(1631,1040457422434017446),(1632,9298127371192272715900),(1633,93998336375069806460190758),(1634,38388006895667805359087654),(1635,114852565098911131373150253),(1636,114852565098911130903347229),(1637,8449437547608159715461),(1638,9076626847213997645974),(1639,4949363559935925670955971049431101),(1640,8523251547150365401238),(1643,609126650177159000425409749141),(1644,136899398991896),(1645,2576175540340363448195508410384416),(1646,77075810226509984157679766),(1647,8301827554674377588872),(1648,4686035998006323879967),(1649,1116971876787560489),(1650,14020097521899197399100),(1651,1040455222471213192),(1652,6494006103054195196039),(1653,38385793119740276307787798),(1654,1108009218089869462),(1656,14093884498194169970750),(1657,11363649242107862130708),(1658,9298059818841827450941),(1660,1148518522441425049),(1661,14093884498192089202719),(1664,8560329699926614810760),(1666,7932901679850289528979),(1667,968373436358566035),(1668,314474553190408538988696821789),(1669,314474553190377013791305228317),(1670,9150553440594841485342),(1673,108202698242201285109932073),(1674,886400735277397602011667947561),(1675,1117015317564457119),(1679,62871559003799854209179781),(1680,8560316184729215893636),(1681,999917328266420359),(1682,115758115495227372037423126),(1684,7933005276386017091719),(1686,14020088509750529458235),(1687,9408965508355497582782),(1688,9150553446643297149060),(1689,945882908765622199109221318703),(1690,14094316844858378559543),(1691,15975173135895862960145),(1692,14020088509750529499195),(1693,108203214755541699262603271),(1694,38388006850631808145678353),(1695,1639378441399312433),(1696,11437841578103627202598),(1698,4575283464424686755886),(1699,8781713156154645151889),(1700,20771398479259925572409333558976823340),(1701,1148544913942175945),(1702,2576106208444534829790038247866390),(1703,11806488233050628382752),(1704,108312969494662),(1706,1148555359436914878),(1709,122060220211335),(1712,7637744768021773295756),(1714,269902968788186869195566759980),(1715,105559626350617),(1716,8265145769249180598430),(1718,7748474768760792842387),(1719,257511175503540295367743766536),(1720,136353469243408),(1721,968389382095954055),(1724,1139547059999326365),(1725,1117010917370028062),(1727,15237582613718174720022),(1728,11437553330685045162015),(1729,31133566412661804285370376),(1730,626467786099326739774585774268),(1731,85765463941141),(1732,1040449725382860936),(1733,136354073288905),(1734,38388006895662306659917849),(1735,314474553190408538990576066592),(1736,9372080983420290474079),(1737,2941239),(1738,122408425186410819356295234),(1739,14130737419306097909779),(1740,11806488200064943775769),(1741,14093884496544365289527),(1742,38387195225417763256680495),(1743,15237582630764162039870),(1745,11474018942780788867080),(1746,13422567449),(1747,9297978721614351212598),(1748,92365486620697),(1751,999917328266616967),(1752,8560226111637156855941),(1753,1044947826981871749),(1756,1040453574143320214),(1757,126450683093017),(1758,9076766473647598149791),(1760,2576175539735568496993767203799069),(1761,8560257638483815964807),(1762,8560316181430479683716),(1763,8523395679379461947524),(1764,1044945627757289607),(1765,999917328870596761),(1768,8560316185279173566662),(1769,14093884489946423107615),(1770,11437445232199360462895),(1771,14020088513049064284205),(1772,9408947490108965724358),(1773,11437274089914821238809),(1775,14020088505352482988085),(1776,9076622342514455814294),(1777,68010157747890537482051728),(1779,107900909459608654924251156),(1780,7932969247039242313876),(1781,886403455581852662162558214191),(1783,1044961021390258340),(1784,7933005262641651941521),(1785,67103426737414140121596054),(1786,8191322730618124664967),(1787,1116979029519540358),(1788,16644636769),(1789,7785431311701242953865),(1790,1121531562515046584),(1791,1121531560635834521),(1792,1035950523265114246),(1793,74357424376962982666748038),(1794,16643792983),(1796,828749752879423623),(1797,828746454007996425),(1798,828750302635262087),(1799,7932928701998145151124),(1801,6198813158030546354216),(1802,549710364806472495737670254724),(1803,9187302805307445731481),(1804,1099008066954502308),(1806,52896666541324006669254792),(1807,14093884498192559169598),(1808,609136019573626447386241253544),(1811,1035925232349929606),(1812,574474001627504458328219648134),(1813,8449437547608159789189),(1814,7416460411875863240837),(1815,64987400661665223802036359),(1816,11806479192865823432736),(1820,1121522215726538905),(1821,1031448023216103557),(1822,314474553190377013793318502429),(1823,1108012517094449353),(1824,8781695141208057897161),(1825,5030535291636561755090362555351188),(1826,93091568137790504300855325),(1827,7121271962204766388372),(1830,8560329705424642711685),(1832,7416311777694326096007),(1833,1044948926493933704),(1834,1108003719927685270),(1835,968375087236694163),(1836,7416307274094698725521),(1838,2474746160557239841457292339200020),(1841,292173496603584993957834391574),(1842,96718751479049957876768785),(1843,9187518998432538239112),(1845,14093884498192558989367),(1848,9298280511169976664088),(1849,999917328669073543),(1850,11806353092075787255839),(1854,115457101809195093984813111),(1855,11363757332347545362452),(1856,136902620217416),(1857,1032478869355378396349382189109),(1858,1013428127148531847),(1860,8117288054694580748349),(1861,1031427681043259561),(1862,968373436022988947),(1864,1013428127551135879),(1867,8781695141207319584934),(1869,8302034746649542385821),(1870,11437553318590417379350),(1873,93393873465262491872837670),(1874,1031424932129742981),(1875,11437661434119002185778),(1876,7010591510957722427527),(1877,130302598054029),(1880,11363577191111095369757),(1881,8301863581822666064020),(1882,7932955736241568268438),(1885,9150657044827889516646),(1886,711647912471830561),(1887,7527172410313215836313),(1888,981897982155882520),(1891,15385147558008279416877),(1892,74356870835014338048475289),(1893,8301827550826086908040),(1895,828750302635253896),(1897,11437445230550093045801),(1898,93695551328666361425813529),(1899,4259615217133407037068699517697311712884391967),(1900,1035947774888738918),(1901,1121522215726686392),(1902,89767428043307229095829545),(1903,38387195256937462955900969),(1904,1035945575865442471),(1905,9003074085041039228965),(1907,1035941177416278183),(1909,6789122482486937550995),(1912,7932928714642595979400),(1913,8301863596116719902856),(1914,9076843046387410395302),(1915,1040435979809628329),(1916,981897982156013608),(1917,15089914069593136472110),(1919,107598678076772488547999780),(1922,8560226109437932413073),(1925,725163654659670032),(1926,1117016417478754461),(1927,8264848494286016135264),(1929,860288145685758111),(1930,6678405983748827086872),(1931,62870046294216368882516103),(1932,1013398437112283152),(1933,16980574304),(1934,8301863596116719902868),(1935,1116993323573371012),(1936,42372976196676532995588376372647837832),(1940,16644841596),(1941,1117016417612955807),(1942,16644841598),(1943,125907840344228),(1944,8264843975289668870229),(1945,70126184003803232857030790),(1946,9150301219222755262596),(1947,1112516666678870180),(1948,1035927981732978822),(1949,21103746035594396545697033529974014005),(1950,2535563671855448907461402672087084),(1955,16980574272),(1956,614081131044552416204174696464),(1957,8302034753246813429905),(1958,314470018906806646047871598609),(1962,314467903544966805623409025044),(1963,127007486189734),(1964,1117003218775326857),(1965,8560320698774204096645),(1971,15638257736),(1972,38386863053417298511839264),(1973,8264843959344669401113),(1974,9335151509363181977757),(1977,549700692145365843807275499662),(1979,11363577191111229612061),(1983,1860056471401119795),(1984,8302034753246343667857),(1985,1121530463204597913),(1987,74960189938588396257722502),(1988,16979255381),(1989,125358017388685),(1990,702645111263600673),(1992,1044949476249477253),(1993,123158724796501),(1994,5903647236803349586053),(1995,1724912745834659862),(1997,16980574295),(2000,14905446628856040898589),(2002,11363716799951167463444),(2003,15975335260535250034708),(2008,15200572009439448866836),(2009,109957673050196),(2010,11806488200064071442464),(2011,123615100138413450204356614),(2012,1387190602873348132),(2013,11806208965891655467037),(2015,14093884489946221633567),(2016,119860794826885),(2017,4990047236500344072464791652958343),(2018,2072640),(2019,136354475868247),(2021,702640713217089569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753414 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5430c814909c5 0x399c35d823d00fe 0x7a415e8b3f095a 0x158452b87290e56) (w 0x138403080c106d2 0x399a030c12109ca 0x4840f482bd056e 0x52430c41ab80c2)) (q (w 0x1d433a84850f8a 0x2cfc2c182b700fe 0x1cf40f484ad1cce 0x139427086990ede) (w 0x1860d580610242 0x4863c481671d39 0xe1c1e783cb18dd 0xda401c8159014a))) (q (q (w 0x59e3f480610182 0x1fa41e783cb0261 0x5641c3806102ce 0xe405280c106d2) (w 0xe46d280618fce 0x1842ce8e80814b 0x2946458039014a 0x30dc3638ee28073)) (q (w 0x1861ff874b17fe 0x3002052c3c301a9 0x5242c340c18f12 0x2ecc58841318aca) (w 0x59e3a885d10812 0x2ff20d5c4350e9d 0x37120f4c34f086a 0xb1412e8d211dc2)))) (q (q (q (w 0xf0c358803905c2 0xcf40114231810e 0x158c30681988047 0x8ee20c80d48333) (w 0x2f82026c04d0979 0x4fc723423d90d6 0xaee53a80d4849f 0x3be13d827d01dd)) (q (w 0x3a5a15ec4a710fd 0x129c71742c98d2a 0xbde37087b285c3 0x276217cc54f01a5) (w 0x2344709888d0792 0x243c453854f0132 0x7ac104821112b6 0x4fc3f489e10072))) (q (q (w 0x16243558ee68613 0x1cb43a08787073a 0x10a44ef8c850772 0x24cc09f83091786) (w 0x25fc4f485c70b36 0xe467083ff0e96 0x1dc427087e913c2 0xc264fc87d513f6)) (q (w 0xc363be86ab13cd 0x3541868da91265 0x44406a43098612 0x27ac2c789e88223) (w 0x3be2184c309061b 0x37fa18fc51b057a 0x166c49943658ee2 0xdb66cf887286cf))))) (q (q (q (q (w 0x3521bacc2901a9 0x1f544fd436586ca 0xe5e10c8f948727 0xd9a18fc31f06cd) (w 0x1fa44f08ce106ca 0x27a44f3831f12fe 0xc261c989f90612 0xc3218fc35f01a9)) (q (w 0x23e406a43098612 0x82438d8bfc861b 0xd7e3a583fd177a 0x3521b2c3bd01a9) (w 0x95c06a4367883a 0xe4e1e280d484af 0x3521bec37d01a9 0x98c06a43818702))) (q (q (w 0xe161c280d484c7 0x3521bfc37f01a9 0x105c06a43af875e 0xe0e1c180d4877b) (w 0x3521bdc37b01a9 0xe9406a43bf9616 0x45608a80d4874b 0x352086c10d01a9)) (q (w 0x44c06a410b8216 0xde61bc80d48227 0x3521e1c75701a9 0xf0406a43c58eba) (w 0x97612e80d48783 0x3521d6c3ad01a9 0xd7406a435b86b6 0xf2e20880d486bb)))) (q (q (q (w 0x3521e7c41301a9 0x99406a425f84be 0x99e13380d484cb 0xf421eac36907a9) (w 0xda413443d186d2 0x9b61b4826c84d3 0x352207c3690849 0x108406a437786ee)) (q (w 0x104e58a80d48823 0x35220bcba701a9 0x309c06a4419980e 0x108648680d4883b) (w 0x352212cc1301a9 0x32d406a444197b6 0x121667c80d488b7 0x35217ac2f501a9))) (q (q (w 0x337406a441f883e 0x126e66680d48923 0x35224ecccb01a9 0x32ec06a44b19972) (w 0x132e68680d48993 0x352272cd0701a9 0xea406a44fd935a 0x143e31980d48753)) (q (w 0x352291c64501a9 0x117c06a4545991e 0x15864dd80d488bf 0x3522b4ce8d01a9) (w 0x1ffc06a45a59c56 0x134e26980d48b4f 0x3522d5c88f01a9 0xda408c45e79102)))))) (q (q (q (q (q (w 0x183e71680d48233 0x352319c80d01a9 0x3a9406a46459bc2 0x19d63e880d48ce7) (w 0x352346c75b01a9 0x2b4c06a4691952a 0x1a6646c80d48d27 0x35235eccd101a9)) (q (w 0xda407b4235846a 0x1b7678a80d481ef 0x3521ddc3bb01a9 0x3a2c06a46df8f36) (w 0x1bde5af80d48deb 0x35237cc95f01a9 0x315c06a4757969a 0x1d7648580d48eb7))) (q (q (w 0x3523b6cb5901a9 0x294c06a476f98ca 0x1e6e7ad80d48f0b 0x3523cfcef701a9) (w 0x333c06a425184a2 0xaa615480d48f67 0x3523e2c3691c85 0xda4451477d8efa)) (q (w 0x1f2e4d780d48f8f 0x352070c0e101a9 0xbf406a4237846e 0x39e07380d485fb) (w 0x1eba148c29101a9 0xae406a436986d2 0x1ebe58680d48573 0x3523e6cb5101a9)))) (q (q (q (w 0xeac06a43db87b6 0x1f4666b80d48757 0x352237c46f01a9 0x267c06a47df9416) (w 0x20364b780d48fff 0x35240ac98101a9 0x27f406a48459666 0x223647b80d49103)) (q (w 0x161a06ac23101a9 0x8c639587250c56 0x223e54b80391521 0x3912451c5911509) (w 0x1cc3ff48bb869e 0x38323ffc17902fa 0x146411f48bf8232 0x1e243dd8ae511b3))) (q (q (w 0x26424a851091bf 0x23de219846a91d3 0xe0a37bc6f70f3d 0x19423cfc35d0796) (w 0x1c3c49148f98992 0x16c61fb85b08e1f 0x2cc2485c6150fe5 0x131a486c5cd15ea)) (q (w 0xeb41c244c784ee 0x2ddc57986d4921f 0x18e461b46d58e96 0x1d1c21a834f17fe) (w 0x253a490c3ff0f12 0x248e56f899712c6 0x55467684f10b11 0x3b5a0aac8591122))))) (q (q (q (q (w 0x33b400444f18f12 0x12640138f2f1e6e 0x1c7c6894859939e 0xdea448cb970716) (w 0x28a1e0c1130782 0x8a41de8eab01ce 0xaa401a84c90446 0x99c307807d0932)) (q (w 0xc7c0aa403586ca 0x2bda051c7350e82 0x3e245c640e381c6 0x372c0a2881481cf) (w 0x1c9439a838082ab 0x1d242048cc88553 0x1a4634889749253 0x71a497c7e515b9))) (q (q (w 0xa3c70149339432 0x1d043bf8399051a 0xe3c0e58be0851b 0x1a8432541cb869e) (w 0x5da147c4950da6 0x138a1c7c0730286 0x10321ccc10f0212 0x21ac2338e9d07b2)) (q (w 0xf6621a876510f6 0x3e0c325cc151285 0x2a843408019144a 0x1f5455589eb0072) (w 0xffc3a587e7153a 0x1fa451f87dd1552 0x253613b8cc49277 0x253451282330c95)))) (q (q (q (w 0x2aa454e893b153e 0x1f543ee87e71556 0x1fa451f80391542 0xc9c531493b93d6) (w 0x202445b84650f1e 0x23c469986bf0852 0x21d447d8c8511ea 0x1a0455289430f52)) (q (w 0x2aec2cd85c70c62 0x1cb43aa8a8b153e 0x1e241ff874b14b2 0x28943b08ce1131a) (w 0x2a7a193c9eb129a 0x2cdc53c81270d3e 0x21ec45b8b1f123a 0x250c3d488f511e2))) (q (q (w 0xffc3a5859b0b8e 0x2894670898d0f12 0xc9c49d8a8b129a 0x2a9a193caa713d6) (w 0xc9e1938aa10072 0x308c1c9834d0701 0x1f9c55348b797c6 0x1c3e462870e91e3)) (q (w 0x145e13b84350a2d 0x108626989c50841 0x9bc10889b51239 0x2a741a78cc500c2) (w 0x1ab43c4843511e2 0x2a9c2108aa70eaa 0x108439887868843 0x2a9c35683cd0eaa))))))) (q (q (q (q (q (q (w 0x20443f0836e8843 0x134e2e3834f07fe 0x2a740ac8a8b0d9a 0x1d1c55386ad11e2) (w 0x16a62d484689023 0x247440682110266 0x28fc19183490676 0x3542cc8a78901b)) (q (w 0x1d1c4088725101a 0x28fc21a8421153e 0x23c454e8aa7079a 0x171c54540d59516) (w 0x3564788a9d01aa 0x1d1c06a84d31515 0x2a740ac8421153e 0x2a9a06aca3f11e2))) (q (q (w 0x203655584218faa 0x1f7455340d581aa 0x35449dcaa91023 0x140e28184a081ab) (w 0x385c5f789e30686 0x2aac670898d027a 0x21045548f330faa 0x21c23d872d0de2)) (q (w 0x29e423c86b116b6 0x23c454e8039137a 0x28943b98a3f079a 0x2a7406e8aa701aa) (w 0x1fa455340d591e2 0x30d206ac0d50de3 0xc9c336484187fe 0x2aac49d80d5154e)))) (q (q (q (w 0x256e4788a9d0842 0x321c66d80cd02e1 0xc3422080a707e2 0x209c0b2816903a2) (w 0x1c0438185230236 0x240c41686cd0d3e 0x11bc51f843b15ca 0x17b40f580d513d6)) (q (w 0xe455087610392 0x23c454e84211556 0x2a9c3b9895b1276 0x24741108132814f) (w 0x1bc451f8e651ed2 0x9dc578890310f6 0x2aac2f680a7144a 0x2a840e4893b0842))) (q (q (w 0x23c454e8aa70072 0x29e0f580d513d6 0x2a2c21487490b51 0xcc40f58327070a) (w 0x3544f58219123a 0x173410d8a3f0266 0x23c454e821312d6 0x4f455387730772)) (q (w 0x2a9c5db80a7131a 0x2a842638bb682cb 0x173409981eb0072 0x25ac0b28a25154e) (w 0x28fc06a89eb0426 0x2a74053898d0436 0x29e553861b11e2 0x33cc62780210075))))) (q (q (q (q (w 0xc9c4064021869e 0x23c454e88111552 0x37454e403b81aa 0x9dc7cb40dd91e2) (w 0x261c512843b15e2 0x117c555811b104e 0x37453c84210ffe 0x2a7401c8aa11276)) (q (w 0x29c06a89eb11e2 0xee553803b0726 0x19b2053c70f10cd 0xdfa01dcaa70076) (w 0x4440bf40d5863e 0x4ce039817a81bb 0x3aea0b2c0510ff9 0x18b20b4c26f04ee))) (q (q (w 0x9941c14171843e 0xc9e2f8843e861b 0x1086641843b13e1 0x69a21fc77308f5) (w 0x71a0d3c7dd0612 0x40a184c095022a 0x1464320410381fa 0x137a237cd650d82)) (q (w 0x39a23dc5f50bf6 0x99c1c145239612 0x17b6352877c8b53 0x1c647588baf1251) (w 0x310444c85710e42 0x69e0d389f68c37 0x3b62002c00515b1 0x26c2320c9b10072)))) (q (q (q (w 0x3dc4a0466d8bfe 0x19544a740f79b0e 0x50c5a08a848e03 0x1db415d8a6c8e1f) (w 0x19d45c08725084a 0x2814754835b13a6 0xeac41a84248ceb 0x19d478f8115074a)) (q (w 0x21ba1d5ca0513a6 0x1bd40d346758d2a 0x17f63c585fc8deb 0x2fa238cc7d91289) (w 0x19fc224478b80ca 0x1ff66d38a228893 0x25da1e3c3c71715 0x37ba3ffca0d12ba))) (q (q (w 0x192a406c00914ca 0x186a325ca9d0076 0x2ac0e7461b8202 0x20b448141cf8bf6) (w 0x209e69287bc9023 0x69a41ac7e91569 0x191c25042c7858e 0xc28f82e109b6)) (q (w 0x147e03981430b0a 0xdfa323c7e50f99 0x69a394c7290e7e 0x1fb441a425f84be) (w 0x42c18f838090df 0x95612a84b8923b 0xea2177c21b05dd 0x99c1ed4337866e)))))) (q (q (q (q (q (w 0x8de11b83a887b7 0x8d412e8b5d1b89 0x21c3578347078e 0x8d61b284bf1102) (w 0x1bc411a87e91bf1 0x1664542423590de 0xea66c98d12868f 0x29b211bc145046d)) (q (w 0x3521e3cd290b56 0xf1c1a340d58216 0x2a5c1ed83650973 0x1a845ae84da9103) (w 0x16645918a850a5a 0x7ac10d816f132e 0x171c4e982371462 0x35454b83db1102))) (q (q (w 0x2a120b7c365078a 0x50c0b785990266 0x1f943e680d514da 0x1bc41b283db152e) (w 0x2b041e28adf10de 0x1ea43a48a968267 0x265c57888fb15e6 0x37e20b7c7890436)) (q (w 0x17340b78365078e 0x106c3e6823b12ea 0x274c11b8a3107e2 0x179c49243db95be) (w 0x7cc59185351103 0x17341b2824f132e 0xd454245358226 0x5bc1ed81130a6a)))) (q (q (q (w 0x8ec3e689750b9a 0x28c409983f10836 0x21bc3788ac1046e 0x28c201acadf13a6) (w 0x5ec4cb814515e2 0x1912099c07d049e 0x28c43bf816f828a 0x2c0c127899715e2)) (q (w 0x25d42e687a911d6 0xd941f8823b126a 0x8de3c4811313a6 0x14cc221840b0151) (w 0x189c4928a310f52 0x5144168af31156 0x7ac11489750236 0x5ec48188fb1202))) (q (q (w 0x2a14099860f082e 0x171c4cb85f10b32 0x8dc22d8a9705de 0x56423b87890e8e) (w 0x2b4443786f106ca 0x1622054c6470226 0x50c4e98a8516ba 0x1d041be413394da)) (q (w 0x42c2cc81330e56 0x21bc1b2863306f6 0xa52099c6f1152e 0x16bc02a877b0efe) (w 0x2c6c530851f017a 0x1664542870f16ba 0xd940858a6d0286 0x2a5c4e9886f0c3a))))) (q (q (q (q (w 0x2a413582cd0de2 0x8d401a863715be 0x4e40a18a6c80ab 0xd9402a817a817b) (w 0x2a409986f1017a 0x1a4202ac03515be 0x161a11bc5bb0b92 0xd943ab824f033a)) (q (w 0x67410d819a833b 0x88c53685650ad2 0x166454283c700e6 0x4cc13582d100aa) (w 0x2a454b80bd06ca 0xd431b86f115be 0x12e202ac86f046a 0x2c0c57889970436))) (q (q (w 0x1e243d48a3111d6 0x106c1de87cd066e 0x274c1b2805507e2 0x2a5c11b80bd0e9a) (w 0x18dc3788adf0152 0x1564378235006a 0xd9402a82290971 0xd40548a9710de)) (q (w 0xd63f486f115be 0xd202ac6c70a21 0x1c6c40040358fb6 0x119c73188750e1a) (w 0x1c9c39d837e8153 0x66e46d81a68267 0x2ad43f48e050069 0x2b2a01ac7ed0fd2)))) (q (q (q (w 0xabc13b867d14e6 0x11d454b419d854e 0x8d610d89c28453 0x69a038c071034d) (w 0x4e44ec42378d5a 0xb0c0d3423b8072 0x15cc4ab8254852b 0xb0e37782c884ab)) (q (w 0xb260a283ad0921 0xbbe309860d16f1 0x11b4217832b1099 0xcde7da8efb08ce) (w 0x79c0f180ad1e69 0x2efc01c8aa083c7 0x10921b2c3870ed2 0xd6c650839f0502))) (q (q (w 0x1dc064437d940a 0x4dc18b897d012a 0xdf4651839f0282 0xbd417e84251706) (w 0x4444cb83c3033e 0x12141d686f91212 0x1de43db835b070e 0x9c70e43bd8256)) (q (w 0xbd447183bb012a 0xe7c36e81470882 0xf0c1d7850f06ea 0x253c22b877906b6) (w 0xef458089051f1a 0x7ac10481ff0422 0x1c641ddc4610256 0x25c62e8932877b)))))))) (q (q (q (q (q (q (q (w 0x25aa168c2d106ce 0xeb44b481571de2 0x55c778898c87b7 0x1d6c1ed81f11316) (w 0xeb40f582cd04ae 0x179c4be41578102 0x1f2c0f581f107b7 0x12140ab8491026e)) (q (w 0xef4230812b075a 0x97422089748817 0x14a4765425184a2 0x20447384e70692) (w 0x105c0898250882f 0x12441cf81370816 0x1de41ad81571706 0x12141dd84610256))) (q (q (w 0x55e1de87cb075a 0x3c841cd837d12e9 0x1ec1e081750882 0x7ac1ad811304ba) (w 0x25f2128c3ad0ef2 0x5e21cdc8ef03f6 0x9441cd81370216 0x1f2c1d6848503d6)) (q (w 0x8140f8890884a3 0x4ac0ab82510737 0x55e1de848508c2 0x19143498ca5052d) (w 0xf061d6877904a3 0xf040a0813707b5 0x7ac10281f11212 0x55c1de83ad090a)))) (q (q (q (w 0x263c3eb89968783 0x220453643db890a 0x5041d687d70817 0xeec1ed81fb026e) (w 0x388220bc3bd03d6 0x2e0c651839f110e 0x44404a82d100ee 0x105c4b6891f11ce)) (q (w 0x1de41ad8141026e 0xeb424284610256 0x55c1e083db03f6 0x9440f583bb077a) (w 0x7ac1de83ad02ae 0xdd455a41578ef2 0x83c3ec898f08ae 0x3f1a128c15703ee))) (q (q (w 0x32427e80790786 0x389c14b85a5015e 0x4540a6835b072a 0x54454e8817012a) (w 0xe7c1d78ab48193 0x115c3bc835b0192 0x28141be83a48193 0x263c40b84570192)) (q (w 0x1f643bc896d123e 0x83c0fb820104a2 0x3260f581570416 0x2c044c781f71289) (w 0x9460a2815102af 0x1f6401c820f1569 0x32401c894f0192 0x355422781a085a3))))) (q (q (q (q (w 0xd646438d69037a 0x10943ad81330a8a 0x1a34088880b0dee 0x12141d680d7026e) (w 0x7ac230835b05a2 0x1f6412880c901c2 0x239c104801481af 0x8240ff89548267)) (q (w 0x297c0f8896c8343 0xe1c0ac84850342 0xd6606b87d90f6e 0xdf67c68f6b1289) (w 0x35e3ec80d706b2 0x5e21acc039129d 0xeee1d683a58222 0xb441dec3ad02f1))) (q (q (w 0x25f21e0c1eb01ae 0x44c085801503e2 0x9041dd83c107b7 0x35c1688485075a) (w 0x3260f5835b0192 0x25f410280771211 0x1dc48340d792aa 0x35c0f881fb002a)) (q (w 0x5e4706817f026e 0xe6c4ba401583d6 0x5f41d1806b0ee6 0x541ed8117194a) (w 0x561d681eb06b6 0x1dcc4ba82051249 0xd6c03580450746 0x5f41d68015027a)))) (q (q (q (w 0x5409e83ad03d6 0x13b43f389b081af 0x44c08584e309ce 0x35c78e81590256) (w 0x5623083ad002a 0x5408883ad1e39 0xe8c39282f481af 0xd6c50380451e26)) (q (w 0x9060f58178822f 0x5600a8111075a 0x7ac4cb81fb0815 0x540a081370fce) (w 0x2a3200ac0d7075a 0x7fc4be40d78ab6 0x3af41f242d191ce 0x4dc16885e70737))) (q (q (w 0xeb40f5813d0282 0x8144b642d1802a 0x19143ad8fcb123e 0x5d403b80270552) (w 0x4ac1d681eb0226 0xb4400a846102b2 0x45c4b988e68777 0xeb40888175102a)) (q (w 0x1a6208bc1590256 0xef20bac3c30ee6 0x4ca1dec1eb05a2 0xef408581339c12) (w 0x45c4b68205123e 0x11841d681eb131e 0x45e1dd82d1002a 0x42c0d081331f95)))))) (q (q (q (q (q (w 0xeec00a83ad0222 0xeb416881170482 0x7fc1d2896c822f 0x54168811703e2) (w 0x1f7a00ac1eb075a 0x75c0de41178fc6 0x3c5a099c09508b6 0x83c48f41bd808a)) (q (w 0x8444a241d7920a 0x2dd467442418416 0x109404b88e7083a 0x3c4c2268115021a) (w 0xdd40ba83a30936 0xd6c4e08ab50ee6 0x33a4438841c85a3 0x10942b0809700da))) (q (q (w 0x126c78981150dba 0x1dcc1ba81750746 0xb44107812b129e 0x3240f5846106b6) (w 0x9040eb81570346 0x38741cf406d802a 0x2547898425004e 0x32617a837f0702)) (q (w 0x1b7447183c30ee6 0x68c1ad812b129e 0x1dcc08a80c88257 0x270455a88170786) (w 0x5340a3812b041e 0x55c12081d700da 0x540f5846106b6 0x2bc04a867080db)))) (q (q (q (w 0x4ae3f38f1e8193 0x45409940c98192 0x274a095c4250256 0x32409581338fce) (w 0x4ae3f3894e8193 0x5364cb81f7129d 0x7ac03680c90fce 0x5409540c9802a)) (q (w 0x1f9c492417580da 0x324168c1750416 0xb4403640c980da 0xbd63f3806c85a3) (w 0x281c79580991e2d 0x2b43328f131472 0x26c21cfc55713a6 0xa5c0c882030132))) (q (q (w 0x15041d5872f0e66 0x155c1c286bd073a 0x1b7c5364385873e 0x114c789842504c6) (w 0x265c4e9839f070a 0xb440ba81f705ea 0x1b60f5806d0192 0x3264ba8201129d)) (q (w 0x1b406487e706f9 0x54064406d802a 0x253a0bac06d075e 0x80600a806d075e) (w 0x78c51c83670611 0xc240de8a6c84c7 0x3cac04c8203084a 0xe9c2a08f0d04c6))))) (q (q (q (q (w 0x70a0dec55706b6 0x19946b081d91e1a 0x3c4c2128097068a 0xb7a04bc55708a6) (w 0x19941ef80990406 0x78c05681bd1e56 0x155c1848a6d1e3e 0x26479541bd812e)) (q (w 0x10940f280af0ce2 0x63c01141c38aae 0x3cac2a080b11e3e 0x8e2ab85d91e1a) (w 0x63e0c6810d0381 0x25c0e18023037a 0x5d4100820b124a 0x274c0f5806d075e))) (q (q (w 0xebc55a806d075e 0x534100820f00da 0x5600a806d075e 0x11fa011c759165d) (w 0x166c16d406d8266 0x228403688e708fe 0x22b43ee8a6c80db 0x4ce35781a6812f)) (q (w 0x2f520bac76b06c9 0x1e740cc41bd9b4a 0x70e3098e728333 0x75a0ecc60705dd) (w 0x88445341d78482 0x79610a89c883c7 0x20520a3c14712e5 0x8b40b54201806a)))) (q (q (q (w 0x8b63a485fc82d7 0x1f42120c7471425 0x1d4445d4263875a 0xbbe35b86c085a3) (w 0x23e20aac03502a9 0x7dc47b42f5878a 0xd961ff87b28613 0x35920e9c6e503a5)) (q (w 0x1a8442c43858d6e 0xe961ff86d4873f 0x315219cc7890671 0x1a0400c43a7889a) (w 0xeae3c48d328033 0x1c7214dc2210535 0x2bec61f43bb8e96 0xf06204861a877b))) (q (q (w 0x69a1e6c3cd034d 0xd0c0d343418682 0x95e12b81a68687 0x69a1edc6a7034d) (w 0x1a8c0d343df8d62 0x102e35481a687cb 0x69a20bc697034d 0xedc0d3441b8d3a)) (q (w 0xd261a481a6876f 0x69a19dc33b034d 0x2140d340818102 0x21e04381a6810b) (w 0x69a03dc07b034d 0x9740d3407580ea 0xed61da81a684bb 0x69a20eca05034d))))))) (q (q (q (q (q (q (w 0xa0c0d342818502 0xa1614281a68507 0x69a145c28b034d 0x9840d342898512) (w 0x1fe03f81a684c3 0x69a15bc2b7034d 0x2940d34287850e 0xafe15f81a6814b)) (q (w 0x69a162c2c5034d 0xa7414c41a78582 0xa4e14e82928533 0x9aa14bc29d052d) (w 0xa74134426b853a 0xb0614e83d284d3 0x222045c29d0115 0xa741ea4089853a))) (q (q (w 0xa7614e83d087a7 0x19421e8c76109e1 0x1e1a1eac3c504be 0x11063aa8771079a) (w 0x1362227c08709b1 0x376222dc0870266 0xc54149447f8eea 0xf561f283d48923)) (q (w 0x120422d8599113d 0x56416d806d1142 0x1b653687e711ce 0x272c24dc58f11ad) (w 0x1b43f488a5129a 0x228447087d51162 0x239c0ac803905b6 0x1b604b8a6d0fce)))) (q (q (q (w 0x2284036877d0935 0x1b653687e711ce 0x109c2c4813f0c31 0x120424187e70ee2) (w 0x29b416d84e709da 0x164446b409782b2 0x227c45087d5012e 0x1b6536806d0d56)) (q (w 0x238c2cd87e711cd 0x1b64508a6d00da 0x337a04bc0a50f0d 0xb6e04a8349044e) (w 0x1b2213c9030f1d 0x12061da807b1cae 0x340224dc0870589 0xed476444b98aa2))) (q (q (w 0xd2417c44e38efe 0x139e1f2870685f3 0xb7a276c7e90fd5 0x2a12278c3430676) (w 0x13a427089d31be6 0x12bc14389d489d3 0x21c0a2817b1bee 0x4cc26d44fd876a)) (q (w 0x34ec0b1450f810e 0x147e301866c8a23 0x14d621a87650719 0x2b6c5178493108d) (w 0x150605682968927 0x1060698041019d 0x3b3c0be814100d9 0x1514503806c8a8b))))) (q (q (q (q (w 0x17f6038806c8ac3 0x275c307c10900d9 0xec41118de91172 0x2040be461b828a) (w 0x5e4528860e8c67 0x22e4322c14502fa 0x4ec09a806c8c8f 0x2d9c22a82968ca3)) (q (w 0x1b44ab83631cae 0x5ec03e808700e6 0x64c6b64455828a 0x19c627887068cdb) (w 0x1102348c7d51569 0x36bc14b43db87b6 0x55c09185148883 0x1b234bc945131e))) (q (q (w 0x2dcc2b2807f00ea 0x3e4c546469d8b12 0xeee24583ba8d47 0x1b8438f8d411a5d) (w 0x2bbc5cb86671a26 0x332333c2770ed2 0x8bc1a0809b0a9e 0x1a9e1ef86cc8683)) (q (w 0x9dc0918da31bb5 0x25e1ef80968d53 0x1ab62c284eb03cd 0x9a2357c3a91da5) (w 0x20d452046b185e2 0xb141b084f08d6f 0x247a35ec3b509c6 0x13bc110843b020e)))) (q (q (q (w 0x3ac51786c192da 0x1a4455c817b02fa 0x1b0455c46cd8d6e 0x2012360c6b70d22) (w 0x394a36ac4950d42 0x1b7e4e08b7911e6 0x5dc0be829d0225 0x44c12e82a88ddf)) (q (w 0x4ec1a7806d0d4e 0x15d44c78723026a 0x2b943c48b9f194e 0xe455787611206) (w 0x2ae435b8435156a 0x305c67241358d22 0x1df443e83ff151a 0x2ac452e8a9d0b42))) (q (q (w 0x56435b86911572 0x30c42774575956a 0x329c09a817d03d6 0x2b9467885190aea) (w 0x21ac57988731206 0x2abc3b0886315de 0x2e7c53d8ab50072 0x1adc3488ab9086a)) (q (w 0x15d62028dc08a33 0x2484088896d151a 0x2ae40bd817d03d6 0x1d1c5cf86b70d22) (w 0x2abc34087dd156e 0x1b22d0cab50072 0x143c1f8805101aa 0x97443d805188ca)))))) (q (q (q (q (q (w 0xa5409a83230e0a 0x1df41378a9d058a 0x46c74e83890786 0x2ae421a85190b42) (w 0x29ec31886b70d22 0x2adc3a38b9f0cfe 0x2abc33e86810fba 0x31322d0cab50072)) (q (w 0x263c79984210062 0x4f40a089e5153a 0x1a4455c89c1028a 0x2ad421f83ff0072) (w 0x3c3c79841418d6e 0x7ac21482871786 0x5f41d083a30d4f 0x1cb41ff814102f6))) (q (q (w 0x1dcc7c1843f151a 0x2adc3a385a1144e 0x1a0453d8b9f0fba 0x1adc3488ab90cfe) (w 0x19f455a8039155e 0x17443a48ce48b43 0x21d42778a8d15e6 0x2ae421a84670842)) (q (w 0x19fe0f586b70d22 0xffc202811112d9 0x5f43b88a9d0cfe 0x1d5435b878702f6) (w 0x16845568233144e 0x130a378cab50cfa 0x7ac5bb817701d6 0x9dc769884110c6)))) (q (q (q (w 0x1d8437883cd0726 0x289c21a8039155e 0x19f42d08aad0466 0x1adc3488ab9156a) (w 0x2ddc1528bd88de3 0xffc3a5886319d6 0x10d41e683931da6 0x196406b886c8def)) (q (w 0x1d2c74e812110c6 0x1e2435b8761069e 0x127206bc6911572 0x14042f9449d8226) (w 0xcac05483251ed2 0x14542158277098e 0x1d5c0f5825f07e2 0x10d43b0817f0702))) (q (q (w 0x148c4c740a98e6a 0x1b44b68a8d0276 0x127405480db0222 0x1cd43b88a9d01ae) (w 0x1bc408d86f70f0e 0x1a4455c8ab114ba 0x1d5401c8aaf0d6e 0x16845568233144e)) (q (w 0x2ada054cab50cfa 0x2ad405480d78fba 0x36e06b8ab48153 0x1e1c513872b0bad) (w 0x2a743b8877d0f22 0x1a4455c84a3094a 0x4ee01c8aaf0d6e 0x263c7c1872d1909))))) (q (q (q (q (w 0x366c214843b144e 0x2c7446288ff19e2 0xe455787610276 0x1a4455c87890d6e) (w 0x1e442908ee68277 0x127601c8dcb09c6 0xb141378cc317c5 0x127451389c70646)) (q (w 0xf0c5468f93153a 0x1adc52e872b0e5a 0x2ae401c8aaf0ec2 0x36c11b8b9f0d22) (w 0xb12271cab50152 0x2a72290c26f0646 0x1e1c3b885a18d46 0x175e55a8237173e))) (q (q (w 0x1aec51385e51891 0x129432e8a9d093a 0x1cb41e184e30946 0x18c409d85d70e56) (w 0x1e2435b8039155e 0x8dc5cf86911572 0x12fc55a80a901b6 0x2ab41ed85a08277)) (q (w 0x4ee55a84bf0276 0x3b3c652826100d9 0xc8c0f582c5058e 0x1e241a789c700c2) (w 0x1bfc3264061886a 0x18412f8261858e 0xe45578a5d151a 0x289c35b86911572)))) (q (q (q (w 0x2e7c3c387311f06 0x18655a80db046e 0x44433f840512d9 0x36c35b817b02fa) (w 0x1c1412e8050894b 0x9bc16282950646 0x46c09a838910f6 0x2a7421a8a7b094a)) (q (w 0x14645cf87870ee2 0x289c01c8aaf0c62 0x1adc3488ab91f06 0x4ec0308aad0e8e) (w 0x14655a80db046e 0x15dc0bd80eb1cb9 0xffc1a78e9d0236 0x18c43a3851900a2))) (q (q (w 0x1dc454e8061155a 0x1d847c18787144e 0x1e2435b8039155e 0x8dc5cf86911572) (w 0x14609d8ab501b6 0x271c28c85210715 0x1d8452e8435069e 0x2e7c35b86911572)) (q (w 0x1d1409d80db046e 0x2ab43188a8d0786 0xe455780510eaa 0x1a9c0be4061956a) (w 0x5041d18c3302f6 0x2a341ff8061144e 0x1c9439687450786 0x8dc09d8a7b00a2))))))))) (q (q (q (q (q (q (q (q (w 0x1adc3488ab9173e 0xa5a028c0db156a 0xe8c18a8bd700a6 0xe40a08c3302f6) (w 0xee43b9805101b6 0x2ad47c1872d0466 0x21ec40486cc80c3 0x49c54e88bd028a)) (q (w 0x2a340308a7b1f26 0xe45578233155a 0x18655a83b900a2 0x2a341258ac9024d) (w 0xe4557817b01d6 0x36c35b83ff156a 0x2cb454e412780a2 0x2ab41dc8127028a))) (q (q (w 0x49e55a80610d3e 0x18409386ab14f5 0x38f44b64061956a 0x5ec1ba81110852) (w 0x2a342c88a9d028a 0x1aac5568a7b0e8e 0x18400a843f0d3e 0x1adc3488ab90772)) (q (w 0x25b2030c0db156a 0x5f408881eb1b82 0x1adc3488ab902f6 0x2ad41c98061144e) (w 0x25b2093c0db0e92 0x119c2e881eb01ba 0x2bbc579887319ca 0x49c08d838910c6)))) (q (q (q (w 0x1adc3488ab9086a 0x2abc0308a2704ee 0x2ad41c980510072 0x1b02093c0db0e92) (w 0x5ec0bf811b18d2 0x2ae421a896d0222 0x289c13b86b70d22 0x14401c8aaf00c2)) (q (w 0x2a3209acab50726 0x36c09a8405024e 0x140423741278d6e 0x2c84439845105d2) (w 0x2ee457788f51206 0x3b4c00c85b91756 0x49c1ff874b069e 0x10d413b85170dca))) (q (q (w 0x1e240288061144e 0x2ac452e80a901b6 0xe455787610d6e 0x1463488ab9156a) (w 0x128c6e2803309b1 0xb14163826f0cd2 0xdf420284c680c3 0x1adc3488ab912da)) (q (w 0x36e0a781628153 0x31c2093c6ab087d 0x30b4689413580a2 0x219c48f88c50aaa) (w 0x1a0428a83890662 0x1aac3c380a504ee 0x49c51384350786 0x1a4455c805118ea))))) (q (q (q (q (w 0x18c409a87710d6e 0x136a09dc039155e 0x1a042aa83891342 0x1aac3c380a504ee) (w 0xf0c318813b03ae 0x10d401c8aaf0ec2 0x14463a8127144e 0x1dc435b86911572)) (q (w 0x27345ae413b826a 0x55c0eb84e50aaa 0x247c3638d468283 0x3cf419183310f4a) (w 0x160c0a0842b0a2a 0x1b8437186e50bca 0x240c1748cf11cd6 0x2bbc4358af310e6))) (q (q (w 0xe243a4856310c6 0x1b5413b8a8d0dbe 0x2ab46fe86a5014a 0x297455b87890276) (w 0x2abc3b08ab11382 0x49c51384350072 0x1a4455c805118ea 0x1f7409a87710d6e)) (q (w 0x5061ef87868277 0x28da04bc3c3012d 0x1aac48f86df042a 0x1a041a583230662) (w 0x2abc35b86911572 0x1b5436f414f8072 0x53c55686a50467 0x574091898f178e)))) (q (q (q (w 0x289c09d811b02be 0x1dc404b8945024e 0x4ee0288c75026a 0x2abc05485d11519) (w 0x35c054c96d0072 0x4d43b880970276 0x14463a8127144e 0xb2c5464135956a)) (q (w 0x2ae421a8051128a 0x4d41a786b70d22 0x9bc12181a68277 0x57e1ff80d6829f) (w 0x2ad409a86b70276 0x2ddc26180d68277 0x5740b0889d10c6 0x1444a28ab50276))) (q (q (w 0x1a4455c84350eca 0x137209dc1350d6e 0x216c2aa88971966 0x1a0449e836b123e) (w 0x4d407e86b70496 0x140a0aec051128a 0xb1416382810066 0x2c741168c8c82c3)) (q (w 0x21d42518b9715e6 0xf5c36486cb10e6 0x13c4600846d09b6 0xffc3c483230e0a) (w 0x128c75141a78ec2 0x9bc12184d906d6 0x69c16282c702c2 0x69e318876107fe)))))) (q (q (q (q (q (w 0xcbc67286e31e79 0x23d403083ab1a9e 0x20245cb8b0310ea 0x90c1b5885516ee) (w 0x1554382891f058e 0x2ae43b08ab114ba 0x1444a280fd0d22 0x2a34556815d0c62)) (q (w 0x4d435b83ff0e96 0x11b431c883a845b 0x13740b083231802 0x5741db81a7045a) (w 0x1e244e08a5d155a 0x1adc1ff86911572 0x3f401c8aaf0e96 0x1aac0288945026a))) (q (q (w 0x2ad409d8a27151a 0x258c4c74161956e 0x1eac6028bc70bca 0x2ae44e0849911ce) (w 0x1444a286b70d22 0x158c6b9877f026a 0x24f20d3c13b144e 0x1bf448f864f0486)) (q (w 0xedc0d384dd0aaa 0x1aac0b08dfd0466 0x1d2c55a8a8d01fa 0x251435b8ab707fe) (w 0x289c3bf813500a2 0x1f7455a41618276 0x5061db8140834f 0x582116cb850f75)))) (q (q (q (w 0x5741a44161834e 0xffc3a58a37151a 0x8cc55b86df155a 0xe455787dd0d56) (w 0xdf41288bc7156a 0x5840f5815703ae 0x1adc09d8a270efe 0x144638813500a2)) (q (w 0x4d6028894518e6 0x10d40f4815b1cc5 0x57c5a2413b869e 0x3ad407e87510852) (w 0x1143488ab9024e 0x1d040eb8d5b0bca 0x10c55a87710b12 0x167453d806f008e))) (q (q (w 0x1adc09a8a8d128a 0x2f7c5ab88728087 0xcc40218a2704ee 0x1bc557891f03ae) (w 0x2ad453d803900ea 0x1a4455c89450b3a 0x356c2f28a8d0d6e 0x39ac55b4043826a)) (q (w 0xab441c87dd1606 0x1adc3488ab904ee 0x2abc341813500ae 0x2942023ca7b0072) (w 0x2ad40238a270772 0x1c4035891f0662 0x356c2f2804300e6 0xa5a021c1350d6e))))) (q (q (q (q (w 0x11e1d0839d051a 0x9bc4ea8e011731 0x7ac02384291ade 0xe40a283b902f2) (w 0x1cac45b40478ee2 0x20e409f83ef15de 0x9dc1a582ad0736 0x1a0c1988047144e)) (q (w 0x9c012807b123e 0x8ec557806d00ee 0x29ec55a80390ee2 0x15c35b86911572) (w 0x35a012c043026a 0x1dc4268877d138e 0xcc459d8a8d14ba 0x15940438083123e))) (q (q (w 0x1f44738957155e 0x2ae40128043026a 0x11e55a86b70d22 0xe8403ac315052d) (w 0xee40adce5701af 0x289c3bf8363156a 0x239c59d8957008e 0x4d4012808700fa)) (q (w 0x52c0ad40258086 0xce44c7404786c6 0xcb436381d9156e 0x1a04556864f1e5e) (w 0x167453d86911572 0x2a3455a8039155e 0x56e01289450d6e 0xe943a188c10c5d)))) (q (q (q (w 0x2adc3e187830d8e 0x9a40ad87dd0e0e 0xacc14b82cd0632 0x1d843b8813504de) (w 0x2ae455a8039155e 0x2a3407e86b70d22 0x239c2b28025128a 0x774332415b8086)) (q (w 0x263c0f5815d9e26 0x2c1c4b18b4512da 0x27043ee8ab707fe 0xe455787610d6e) (w 0x1d4407e86911572 0x2ad42ce8a7b024e 0x17945468025128a 0x11c0ad8eb50852))) (q (q (w 0x134425184cd099e 0x52c6028c9706c6 0x4d447380890aca 0x49c01c87710086) (w 0x2a3455a859d14f6 0x2ab2023c025128a 0x24f4363824b0c9e 0x1aac55b83ff0182)) (q (w 0x49c3488ab90fba 0x75c0148027156a 0x11c03c891f0662 0x944a2859d14f6) (w 0x9e35b8135151a 0x2bcc4238c17198d 0x4941aa86e50dc6 0x31ac5a9822d10ea))))))) (q (q (q (q (q (q (w 0x5c03c81d717be 0x1a5c4e384e500da 0x1d840218ab114ba 0x2adc3a480a90f12) (w 0x289c21a82770fba 0x4d401c8aaf004e 0x29ec3488ab90d6e 0x944a28ab50b3a)) (q (w 0xbdc6784029951a 0x15b457989030f4a 0x3b54354886310d6 0x1aac3b0898f02ae) (w 0x15c01c8aaf086a 0x167453d86b7026a 0x2ae43c48945156a 0x2eaa023c7490d22))) (q (q (w 0x13942c3834f0bca 0x239c2b280470292 0xcc448f80790aaa 0x1e2405480290646) (w 0x10d413b87dd156e 0x1a4455c8027144e 0x29ec02181350d6e 0xe455787710b3a)) (q (w 0x2a340128945156a 0xe842148b44804f 0x52c60283630bca 0x1d8409d8a27076e) (w 0x1a4455c8039155e 0x75c021807f11ce 0x3f435b8135010a 0x29ec01380970ea2)))) (q (q (q (w 0x251455a87710b3a 0x25c0af8a8d004a 0x2ad453d8771004e 0x2a3401289450b3a) (w 0x9e63780258d6e 0x13bc1c981111dd5 0x194c4e3898f12da 0x247c51383311262)) (q (w 0x1f423c88e7151a 0x2ae452e80730106 0x2a7409a86b70d22 0x9455a8039155e) (w 0x2a743518027128a 0x2ada014c025155a 0xa601280291372 0x4dc1b180d70745))) (q (q (w 0xe4039807d11ce 0x4d435183b90ee6 0x9c4a28025153a 0x35fc41c4043956a) (w 0x360c15685790afa 0x1a8a023c2770d02 0x11c198891f0106 0x289c55a8039155e)) (q (w 0x9c4a280290086 0x15c35b86911572 0x9e0128a9d026a 0x1a8a014c02518e1) (w 0x9454e8135010e 0xa52013c029004e 0xb7a014c2c71e72 0x2e0c1b0839d0502))))) (q (q (q (q (w 0xfe47d2404394b6 0x326c2188616808f 0x1b9467840898656 0x18d401140978872) (w 0xb7c12b82c68047 0x3bd2054c283008a 0x1b206bc417050a 0x26004800f0026)) (q (w 0x193a007c26302a9 0x1b2009c3e504be 0xafa092ce3b1726 0x3403640a98152) (w 0x1502003c011000e 0x1ec036400d815e 0xbf2093c0710023 0x1eba09ac1370216))) (q (q (w 0x4de20e828702a6 0xcec0548011058d 0xf94088875b0f3e 0x97c59283c5123a) (w 0x4ee2f483ea8023 0x3bc20a4c565028d 0x2c40044153876a 0x56e111880282ab)) (q (w 0xaf409f86010011 0x5862a88c7682bf 0xed40d3ccab0a89 0x2fea0ecc225010e) (w 0x1754534400f801e 0x214362822709b6 0x3a0eec0070aa6 0x3e00386050eee)))) (q (q (q (w 0x2c9406ec22501b9 0x14c0144227810e 0x126412a4053852a 0x12b420d8087089e) (w 0x289a119ccbf0516 0x152c0044251942a 0x1ce4251866684af 0x98e3bb85870b0a)) (q (w 0x1f3c5ce8319052d 0x7e20b2c74102ca 0xd9c18641f98442 0xd74601428b878a) (w 0xace09f8396851b 0xb161ab855f11b9 0x1ddc6e581650b09 0x22e42b04165828a))) (q (q (w 0xc360a2890e85ef 0x1ea43d385cf05dd 0xc6607587c6862b 0xcbe654833f0921) (w 0x34b219fcafd0249 0x182c6aa436787f2 0xae436980090f32 0xae63758ba9065e)) (q (w 0x3182197c3ff10ad 0xffc2dc43758aaa 0x9a604e826886fb 0x28da17cc09905f1) (w 0xadc1d043978442 0xe761ff8c5e8737 0x6844b081f31309 0x36606c818a8343)))))) (q (q (q (q (q (w 0xa2435e8e57024d 0x554068418b882e 0x220aac215146e 0xd2451b81550a86) (w 0x220f9c08117ba 0x77c30981b90cf2 0x108c22980af0976 0x2f7410a8151082a)) (q (w 0x184c7b940af800e 0x5442a180b10cca 0x3082058c007042a 0x6e62f78621066e) (w 0x153c0fc88d10731 0x3efc5aa41df8132 0x77c0044289991a 0x1c5ee80b1015e))) (q (q (w 0x2bc2ed8008815f 0x253a057cbdd0162 0x76a0efc3b7076a 0xedc3c341db86a2) (w 0xd263bf83df0ea6 0xd261a484fd129d 0x7421a8c13f02f9 0x84c1a840d981b2)) (q (w 0xf3411d812703a3 0x119c5a5810286a3 0x40e3b2843501da 0x1f0448183010479) (w 0x10d42f786e70f7e 0x29c11c423d8eca 0xd3c6468dd504f6 0x24940f98996814f)))) (q (q (q (w 0x7ce0f5821103fe 0x158c0e285b30b05 0x37145eb8d8b005a 0x12b41198d8908b6) (w 0xb604381330ef6 0x20245f1814f06e1 0x1f04481832310d6 0x29c1718d950f7e)) (q (w 0xfec0168acb191a 0x2b440f481db07e2 0x4cc21a834f14d6 0x1664542856d010e) (w 0x1d442cd894f03e6 0x16ec2de85c50fba 0xb43e98ade805b 0xd1a016c7dd1462))) (q (q (w 0x1c0c540a78fba 0x83c0f9894e8317 0x2fc40aa8924838b 0x5566c583230652) (w 0x5520f9c59b0691 0x7cc053415597ba 0x53c5f1402d805a 0x18c443588b50c86)) (q (w 0x1b3c48188fb0646 0x234c3df87c10d12 0xfec77d8c8d119a 0x15ac30f81e903b6) (w 0x17142de87510ada 0x10d45358ad10cfa 0x7a2053ca85010e 0x253a081c7510206))))) (q (q (q (q (w 0x233434380a70b36 0x15cc0818ad11df6 0x265c0aa846a814f 0x367457785f110e6) (w 0x214c46586871baa 0x2b7c21a80a7047a 0x1e8451887d3069e 0x29ac56885c50b7a)) (q (w 0x1664542802d038a 0x1f742cc8a8503e6 0x29e18286b8805b 0xb63ee802d152d) (w 0x2a5a0a7c3510379 0x1f7401689750b92 0x5561b687f8805b 0x6ac0aa80f913b5))) (q (q (w 0xffc21a876503d2 0x2a5a07cc20f0e96 0xb456e81c58b8e 0x266404281d083e7) (w 0x7fc4938e7112a2 0x7ca11ec211041e 0x262a171c5c71776 0xb8c67087ff029e)) (q (w 0x53e2e381f3005a 0xe842f2842902a9 0x544395872d0b0e 0x3e451183b70282) (w 0x262c52a8a930ee2 0x21c0e8430199c2 0x1d841808941079a 0x33843ff888f1316)))) (q (q (q (w 0x171c2e5814f05c6 0xe820a7c1f3005a 0x1c78982df06c2 0x1b6c5d1867085c7) (w 0x114c2268f130a8e 0x39545e383a10012 0x544395872d0b12 0x1dc401c83b70282)) (q (w 0x8320a0c007046e 0x23f446180610646 0xfec1f98c8d1ba6 0x1714318899901da) (w 0x2b0c60c81d10b7a 0x3b6c04387ff1532 0x2bac3d18e7112a2 0x8dc0a78a6f159a))) (q (q (w 0xb601681f30072 0x1861258ac9189d 0x2eea0a7c60d0011 0x197a0f9c5c719c2) (w 0x1b0c64688fd1186 0x1e243408631088e 0x2cac13443018ec2 0x125479786d304d3)) (q (w 0x10bc2a38301151e 0x184c0aa80090852 0x5443b0820f0bca 0x2a4c52a80f91446) (w 0x1b1c19880c082ab 0x36cc7e0809d1236 0x4c42c2806d11e6 0x2f1c35581551a46)))))))) (q (q (q (q (q (q (w 0x2a6c07c8a2302a2 0x29540f9898b0faa 0x36943ff888f1526 0x2a5c3b887a1041e) (w 0xb42e385cb0b7e 0x2eea04ec0070b76 0x223c11487fd129a 0x1e842e38a97013a)) (q (w 0x35fc7d8409d805a 0x306518811b069e 0x3e624a82691e5d 0x5561c78b6300d9) (w 0x2cfa0f9c56d152d 0x3612060c27f0182 0x126401142698d2a 0x2cfc06080bd1582))) (q (q (w 0x3b42f883f104d2 0x2cfc6fd8d888047 0x265c5ee813f1b16 0x255c3e98adf0046) (w 0xb42dd81f31bf2 0x2f9c4a7809d15ba 0x2b2c54b85c912ea 0x8841e44023800e)) (q (w 0x1dfc3e485ae8183 0x144c42f8a31017a 0x21ac5aa89251da6 0x83448183250662) (w 0xfec1f98c8d1ba6 0x724076843b07e2 0x2b7c5358ad10c3a 0xd347d34269800e)))) (q (q (q (w 0x9bc32f81ad1192 0x1d843e082b10852 0xcda0d6c6310d02 0x32346108a49166a) (w 0xac62e285bd0dc6 0x179418d870f00d9 0xcc44ee82b1035a 0x28c405789250422)) (q (w 0x1b5c07c8ac107da 0xaf46c5800916c6 0x265c5ee8213027e 0x2a143e98adf04d2) (w 0xb42dd81f30a62 0x27456e8a6b15a2 0x17142de8be7129e 0x8c54b85c912ea))) (q (q (w 0x2be1dc86468047 0xe404e87dd1599 0x51405740f98046 0x32341958c44815f) (w 0x240c0dc843d0f7e 0x2f8c577886b10e6 0x8a0d6c277086a 0x25420dcc09d188e)) (q (w 0x2b820f9c7dd0b36 0x38e43ea87fd035a 0x56423b85c50b7a 0x6b63ee8ad503e6) (w 0x3b410689dd1e75 0x84c49389990662 0x2acc51980af0442 0x2b82057c15908ee))))) (q (q (q (q (w 0x6b456180af0faa 0x17142de81f30fba 0x2bc3ee87fe815f 0x27401180f90372) (w 0xffc2da4023805a 0x5744d5402d8e96 0xa5c0368c0506c6 0x2646d981e50406)) (q (w 0x155405882150012 0xe40a88bc7000e 0x9204ec6ab0ee2 0x32c423340258046) (w 0x963f38024815f 0x32ac6948ecf00d9 0x10d459440f9810e 0x9454b415d9eee))) (q (q (w 0x6e62ce8a84835b 0x7ce01280231e35 0x16ec10b81610371 0x6b44a78023156a) (w 0x19d454241b9804a 0xbb46468acb0b3a 0x2ddc678836b0dc2 0x21cc43a87151606)) (q (w 0x36640ed82cb0bca 0x534491843b0672 0x1d4453581b9132e 0xffc3db894f01fa) (w 0x2b740d685cf0b82 0x2ad4796802503e6 0x6420d6c0250046 0x6462b18ced0e5e)))) (q (q (q (w 0x4fc3168c7d04ae 0x6e611286070a3a 0x5cc05f82cd0f8d 0x26451b8041019e) (w 0xd1418c802c817f 0x3e1a016c4610646 0x2640168041017e 0xb656e899708c2)) (q (w 0x1a2c31a8cb70115 0xb745658ac1106e 0x1d843708b7702ee 0x21d4075875f0e2a) (w 0xcc45a280af0f82 0xb449281fb020e 0x152c3c4843b017a 0x181428f8adf0366))) (q (q (w 0x6e44cb85e50c06 0x2b741ff8a970ea2 0x65a016c2250fc6 0x21cc5188aef1da6) (w 0x10ec2b181071b96 0x155c56f89b1124a 0x18b43ec853f0a96 0x2b740dc8997005a)) (q (w 0xbe2016c2250fc6 0xadc24040bf8102 0x5dc0bc8a3100e2 0x2d1405780eb0eca) (w 0x2f405f892503f6 0x2b7c0d987890876 0x8942f286050a3e 0x19a05fc3ff132e)))))) (q (q (q (q (q (w 0x2ffc057803d0bf6 0x1d940f487b10356 0x7ec6e58a31069e 0x24943c4843b0ac6) (w 0x152c2ab8adf1362 0x2fc31687d90a7e 0x1f8c56e83ff005a 0x8945358a970ea2)) (q (w 0x2ad40d681b9132e 0xf601285bb0046 0x22e40ac81df0c89 0x19e0ac81df028a) (w 0x2b7405fc5d1152d 0x2ad401e89750fc6 0x1b62011c0250046 0x18ca012c11b028a))) (q (q (w 0x1e84276403d8456 0x8c38840cf8046 0x29042e38a4c8357 0x33c0d587e9035b) (w 0x6b451e40cf8046 0x6b65c489408357 0x2ad40edcbe7129d 0x7a63f68a4a83bf)) (q (w 0x26c20f9c07b0179 0x80e72a85870b66 0x8c10acfc515b9 0x292c3f68ab5038a) (w 0x1f9c06780238046 0xd1c55a40238046 0x21220e2ca97019f 0x1afc0c384fb03de)))) (q (q (q (w 0x2c0c22281af0362 0x23ac4868bc51052 0x1e243b085f111ea 0x39fa0c3c4091662) (w 0x363a0f7c74b1766 0x22134c3ff0e96 0x6444d842b1978e 0x33b400442b7961e)) (q (w 0x1c16f42cb961e 0xbb6003842485bf 0x120a17cc007083d 0x1c4794301800e) (w 0xc660038dc6860b 0x14e218dc0071c29 0x1c13a4337800e 0xce6003897084eb))) (q (q (w 0x37ea1a4c00707c1 0x1c1794351800e 0xd860038c9885e7 0x1f2219ec0070679) (w 0x1c14d436d800e 0xdc600387968537 0x2d721ccc00709a9 0x1c16443a5800e)) (q (w 0x4600380108593 0x13c21d5c0070d79 0x1c05443df800e 0x1e00380428153) (w 0x3272021c06303e9 0x1b403f82c71aa2 0x7a40ef41f58266 0x10563f181de87c3))))) (q (q (w 0x5444d5839b1939 0x265c1a684870efe 0x59c1e08a310852 0x1e241348bc31902) (w 0x4cc56e83fd0ea2 0x2a5c4ba80c9082a 0x8c1f0894f03be 0xe6e0ef8f2d0e02)) (q (w 0x3c344cb821702c1 0x28c443d83371b32 0x1e2467281ef11ea 0x2b7c20a8add07fe) (w 0x8c1cd81330fb2 0x2a5c07e875107c2 0xe6e4a781df0e02 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3456776133339973017135667135255494038388785156),(2,819742003801809029),(3,9408668240540165390376),(4,14631420108),(6,8486254462465070981161),(7,9408852905717811847220),(8,1031410636598706216),(9,1062975419294580776),(10,100609676443681),(12,314471832627739589806016340009),(13,314473646274561299195126587417),(14,9887797135016103903245),(16,7261984144513478249273217291558953),(17,14429167669),(18,5030569942169491067630837442191389),(19,1835104),(20,574473698252265853157117050920),(21,17046683745),(22,5030594721222145572168181140070441),(26,12953264180),(27,419250309122047034703644909542538930888724),(28,2040039),(29,14362550358),(30,8301863579623441440808),(32,7674638256168252833927),(33,84626320145663420233056273),(35,11363757363134139375636),(36,62266801009150399167463567),(38,569519521350397852855865434266),(40,123155571081312),(41,574473698805677192465142054952),(42,8117504253867792105581),(48,31133566403657354145243156),(51,7932924198398383562792),(52,27038962371691806019827908198121344988148683292676),(54,9798992004),(56,84121834545192),(58,1035932928863944745),(61,84121834528808),(63,110510113595432),(64,84122371432488),(66,110510650499112),(67,110511187370024),(68,8194861038366854468184529692860454),(69,7379346223155702169641),(73,115758484614792717451845673),(75,115457101809206639930646575),(78,616559126743339027002664558633),(81,4564074536701151770123606389096500),(82,136901613223976),(83,4095636594410358448172),(84,574460400068223070638363279400),(87,314473646569839811512922243104),(88,7933032297433958424721),(92,140202431144134),(93,549707643026093256057979797638),(94,1117010915356762244),(95,136347831214109),(96,7416298266895443984529),(100,1116978479695929377),(101,515045321926098099812703469702),(103,136354475868245),(106,9002857885865545457716),(107,1108012517094187048),(108,389329884951174371177438968872876080586766),(109,2576098772038221650047747536093192),(110,8301863581822665949236),(112,127008962437172),(113,61964717119177838510112915),(114,123159664312345),(115,8322211925),(118,4685909879624235917343),(119,17614360242809067532637432951517421589),(121,14647097636781151133702),(122,314474552821352054828417941533),(123,85772107948053),(124,64987179224154252283945000),(129,2576106206026424868588654042718240),(130,15717068780757343856017412),(131,11806208975237504294929),(133,84122639949876),(134,86321663205428),(136,86321931657268),(137,84122639835188),(138,86321663090740),(139,123703380049944),(140,85771907293237),(142,14647012049144898576388),(143,11437512784544503373843),(144,38388006954214600514904086),(146,8449622213886123122834),(147,84122438541352),(149,15100739608),(152,1108007568553533587),(153,15638011944),(154,609140250887782074881512988724),(155,968374534258720808),(157,126035128817742716189532186),(160,76775976992462093036019752),(163,7748456757111532191891),(164,7932924197848627708051),(166,1116979579207557153),(167,1004420928229703839),(169,7932924198398114988072),(170,532374971318814406173913153682),(171,1008893188150665249),(173,7121271961105254645893),(174,314467902954580923272155963421),(175,9408807863675432198297),(176,8302025743298309914783),(178,5172633488472244598832288998039593),(179,37783433251346255580471321),(180,74962182511230063470780455),(181,8302030241950000717958),(183,9076766458802043297844),(184,8302034753246813479057),(186,14362271799),(195,11602063187185789429733267926952510140978055847956),(197,8523364137141049434152),(199,66497856775239681491230772),(200,8302021239695863947414),(202,7416460413524660895889),(203,38388006918185803495940137),(204,990912328974688415),(205,1121531562514907176),(206,402935533451752793340480380489748885831688),(207,9187325323304106098740),(208,864778000343506977),(210,8560302679977648242821),(211,60755311661700944420348040),(212,136901412257846),(213,1135030264285339712),(214,1134990675491397656),(217,8301958157964865118341),(220,8302025743295491317913),(221,9298154414233064145051),(222,13423018081),(225,118211392823431),(226,16644833480),(229,93696104699462275607814171),(230,136901479833684),(231,708140088780875086135868735505),(232,7932928701448255119496),(233,38387896246749454301323311),(235,1008889889078911009),(236,8301940157310250983464),(237,16644243553),(238,574472188497092523602652307496),(239,16644833432),(241,707149264204210309),(242,7564070381167729320071),(244,16644841536),(247,37783433282875301598502932),(249,9150553418602596343848),(250,68009493773199620575379496),(252,66498484090637877402304657),(256,7785350241959946649652),(257,74962477582580656228229270),(262,4685968444011913281567),(266,16644014144),(275,8301940143016330559528),(276,12281610264),(278,314473646569911869106960072736),(280,1103505618193621142),(281,8523427204579470811176),(282,7416460413525063573639),(283,16712015912),(284,4686022490505305563183),(285,1121514518138265747),(286,41875732719591130470390777416322973729),(287,2150173131189928875084353894891550),(288,14020088513049668362285),(291,2535603289261842402432283144724521),(294,107598235323386772274356229),(295,7932969247588931018900),(296,1008906382290362422),(297,59156568563266547544185103954687098884),(298,69823399088004176815374468),(299,123709689569486),(300,8560226109434912448583),(301,16980549732),(302,90718635196456),(303,125905154768936),(304,604184865318429923083742674984),(305,8377266582831491193191153260748841),(306,125905692565556),(307,125905155432500),(308,38388006873149807222235168),(309,1026915284114505769),(310,1026915284114505781),(314,68009715021525870290542728),(316,1711436585126035507),(319,8523364151435908800665),(320,100617059360808),(321,96218475716648),(322,127005338427432),(323,100616522227752),(324,4259615213976105121872004117032728697103548447),(325,8449410521610939695156),(326,74357940935341591244529716),(327,1099004218328064201),(328,1044961022799355956),(329,819750800901324841),(330,8560118003803140194344),(331,1035923583015108649),(332,1035927981061619753),(333,63776629951444050058035345),(334,9150449853405432553513),(335,8302034745000006516893),(340,1112490274037334068),(344,9076766471448373223574),(345,7932816108158431928453),(346,1121530463204860088),(347,614086269495920735771723800726),(348,77077544427637188082434089),(349,9002857885867223064628),(350,968387732828315801),(351,8560118009300832780328),(352,9150449853405433364521),(353,1040449724912885926),(354,1022575349041176426090508771347),(355,8560118009300698333224),(356,9408807852128613900340),(357,9076811512392449597590),(359,549710363109187388973622886534),(360,11363577188362450542621),(361,118208708272223),(362,1035942826683719814),(363,1144019871287656606),(364,1441255788969967664),(365,8301741978034516303912),(366,11363649245956354228265),(367,12483674284),(368,7933032307332046069895),(369,74355727132373220223869078),(370,11363649242107861958661),(372,940931148534693700615275003949),(373,107598678058756990325727277),(374,103915527053364),(375,4021840609816753848364),(376,76775349870719781553152165),(377,12819341489),(378,70126147029240944149037108),(379,57430765657760713921446034),(380,139100905914420),(382,609140250887782074881311670324),(383,138554371768461),(384,116008275722372),(385,886396201694690895436865437737),(386,981902929958609095),(387,7261894955399589720474234959290400),(388,11806208971389683359769),(389,3568263527607189246879915393821370851401130001),(390,9076766462650870865972),(391,11806479192864682352657),(392,64987548150027427373047942),(393,1099005318041018569),(394,63140865403076392545867093790658248748),(396,1040453574142902404),(397,67103316016415098771914884),(398,8560329705974398378119),(399,12013690932),(403,14093884494344469569567),(406,1139536613296603300),(407,309521886338902306918628737060),(410,32038895664264827462058000),(411,8560302678328783478967),(412,1040453574142976132),(413,11879702568),(414,12483698833),(415,9408870925616027345049),(416,37222542251367660101591111394470723624),(417,11879686184),(419,136352864411733),(420,9076766438458326548575),(421,2576123542324171682469133957726216),(424,950370032562618505),(425,3991994021428548795075370103158827757202644996),(428,15503392792),(429,12282388532),(430,12550823988),(431,37782510824075525559132180),(432,74356280539203979342659716),(434,604170356326697856801511579709),(435,14020088509750529450037),(436,628943061641223229214865694773),(437,1387141674136010772),(438,64987179291706597158600849),(440,574474001627545014367587590276),(442,8560329699926144655505),(443,103916265316404),(444,101715899752500),(445,846777896022474804),(446,8782592879058586254662610188673065),(447,9002857885867223187508),(448,9002839868169239298100),(449,9002857882567748780084),(450,32946918338680239438708780),(452,1396149973036613654),(455,7933005263191407755399),(456,11843372712352948125756),(457,136901614051380),(459,7563957790077264994440),(460,574472188238806583025547534468),(461,1117010915288850472),(462,864776898751209525),(463,69219305176157872622583941),(466,968384434159108228),(467,4989982850318530796942535959953552),(468,93997819861729392307134505),(469,70125630461850188782829608),(470,101717107744820),(471,136901614297140),(473,11806208974137992618001),(474,101717107744808),(475,136901614297128),(477,37782658488106155097006109),(478,5152252032179510928849073786224787),(479,56825417196149820548546612),(480,309520072064697645889489379357),(481,16712114228),(482,16443547700),(483,614083246664772770601980952628),(484,7416311777694326096017),(485,103916399468596),(486,136901614051368),(487,139100906020916),(488,63473212974265539158703144723340951583),(489,9150449853403419287593),(490,1031448572635545640),(492,589390163516779758046256718972248668733462),(493,1121522215726293032),(495,12483698728),(496,16644243520),(497,968374535534575763),(498,15638241320),(499,4685909879623765975069),(500,16980574422),(501,15385147559110341468186),(502,31133566480215799031472148),(503,609136020496080754006604038278),(515,37783433282871452972195881),(517,128108474212392),(518,307041168527758110209454997532),(519,9298023808194401632309),(520,139100905775156),(521,16442687540),(522,16980574360),(524,9002857885867558862900),(526,101717106917416),(528,38388006850631809420754975),(531,15938558901715424993342),(533,37783285587324972227100694),(543,136904768413748),(544,569519521387268814209994252329),(547,37783433323410446352719904),(548,13134568225872584286281),(554,77076954005708997448114324),(556,5152281742740121736583994464714894),(559,7416419867933874888756),(568,16913186940),(569,1013431426018943123),(570,136901479268376),(571,548888),(573,123315119551120690450546719),(574,216060880781411),(575,1148544913740734662),(578,1148518520964980788),(580,21103604058730494755186195042805252104),(585,28135088561573207294022003947031218574494842126340),(589,70125113957525222973448232),(590,5050894460475005689628237650665512),(591,125357748953220),(592,125358017388676),(600,1022420481855488052),(602,999917328669024391),(603,11806479192864413949969),(604,8560329705424642711688),(606,1035945575865442438),(609,11363757335096324431892),(611,2576175535806817837663254319800352),(612,1022418281489924148),(613,9150553440586318643230),(616,74357535124984168784773257),(617,21104030021517404679707631406633361432),(623,15053020595190753755202),(626,968361341596360756),(627,8781713154505847472168),(628,9150584977888606601288),(629,126457260597391),(630,16711123008),(634,37783433336941040001228877),(635,126035128867289459990233148),(638,74961333821382844891734056),(642,604184865318429934631098286216),(643,8560316192426267582662),(644,574474001627545014367587459225),(647,936859236700463144),(648,487330874804218207627628101256438194700295),(650,255035295425001063863829135382),(651,314473646274736963220765335593),(653,1121516718168203417),(654,1013428126947205273),(655,1117016417613045964),(657,4685864854623413854237),(660,113260906135695),(661,8781663611061588770958),(666,11437553318590417354774),(670,62569327548896197049720968),(674,6789226065828122787972),(678,8032775134194596154548934880378912),(691,1139536614974365860),(692,968358592548855860),(698,314474553190377013792848740381),(704,314474552489409746191140593681),(706,122060220711062),(709,1148536115969646727),(710,1148538315932745878),(719,136902083346496),(722,8449437545957482864692),(723,7748326147773932134452),(724,73752924452052735045443636),(725,7932928701997742448692),(727,628947897159989211547749826710),(728,15089999660526313381934),(731,628949711360505988119847649435),(750,96718751479049958212427805),(751,138553499295900),(753,106389051217826614702506001),(755,6789122479187865673780),(758,9187509991233014669364),(766,689131016531509288),(768,140202431144086),(775,707149264137011332),(781,968380035038945433),(799,628943061603883831368224251945),(800,119860593524838),(802,64986552030352146531819652),(804,15385147558008749203492),(805,15034138710),(807,1062977070777794724),(808,87421443301508),(809,38388006841624609830600733),(810,16644636697),(816,38387453520386983515840553),(817,7181353014),(821,1108012517295775942),(822,7748474770410060284051),(823,15237582630762551107615),(825,1031424930250530868),(827,38387896201687066527186975),(829,8781690632659889864870),(838,1139511321576022068),(839,8560302670631463493777),(841,9408663727593414115380),(844,628947897897719350260078379060),(845,6287839163020111044943508718927876),(846,609136624958968043875427598376),(854,569519521387264314457717989526),(855,257522661627091298389806456873),(856,5152306513026551402355797151621161),(857,9150634525732254580777),(858,212945635140021792123253735428),(860,4095636594410358423596),(861,134705074331846),(866,8302034753246343700625),(874,125907840344200),(878,5608481308422950846488),(884,1648378493358686254),(887,5030513005692728290866909575946281),(889,1144045712428351662),(890,1031427681042202664),(893,70126220951342273258922161),(896,16644636824),(900,8523409190181364228249),(901,37782658519626953905217568),(903,9150584977884982599752),(904,16710795328),(905,63477533132466806794758607021189611540),(916,1022420481855356980),(935,309520675531379683284700364822),(942,74659729681887830950051892),(947,10201342025),(950,9002857885865813893172),(951,74961702756264319216984116),(958,1121523864993734708),(960,117654254419993),(962,77078171616918100075774004),(965,257513593465923039463133675537),(967,14093884494344469831742),(968,9187523502031695700121),(969,1013431426018943109),(973,8560320698774203703348),(975,9002853371271070253108),(977,138546787393561),(982,15301845109),(983,7932928714642998607924),(988,105559626424384),(994,5030535291636561665014521515900981),(1007,138546787024920),(1008,11400659863432441069628),(1013,136902083575872),(1015,2150158270771006118226982751887364),(1016,67102393472023290916814995),(1017,999917328065093785),(1018,1787965337157812228),(1019,15237542063728671211558),(1021,1823994134176776196),(1023,138548934877277),(1027,3514653),(1028,3547445),(1030,8560320694376492990597),(1031,3318029),(1032,3137823),(1033,4990042279903893536822650238845076),(1038,3449113),(1039,105559626539072),(1040,3547417),(1041,126450683093065),(1042,3318043),(1043,2576168112700127722386565512773654),(1044,3547421),(1045,3383583),(1047,13023973324872827199510),(1048,3252517),(1049,14905541226988472623148),(1051,1071983720276877513),(1054,3449129),(1055,3481897),(1056,309520675531379683284700413984),(1057,1769972931565568044),(1058,671110017394835484),(1059,1783483730447679532),(1061,1819512527466643500),(1062,1842030525603495980),(1063,1040453574143393993),(1065,14942340130748496445506),(1071,8117414155484079988869),(1072,2924855),(1074,3137847),(1077,3547447),(1085,3547457),(1087,968387732626989209),(1089,100062068129817),(1090,73753035317191153793925269),(1092,14610298737421724516418),(1093,74356870862036485904154783),(1094,127008962355252),(1095,835668),(1096,68627683121558699099494753616242483238),(1098,3416405),(1099,3481957),(1100,3514709),(1101,12655038443398636167190),(1105,136352864329813),(1108,8412152194057900466201),(1109,3514721),(1111,9335178535360335151292),(1114,3416421),(1116,828750302635278469),(1119,6789122480837670002741),(1121,3449191),(1122,3481959),(1127,138555176222816),(1132,2251609938311388875172779078991902),(1135,4259615217133325877717608864581077478777798686),(1138,7932969247590541836447),(1140,584376917663376681140766351505),(1142,8117414155484147056661),(1144,15101247574),(1157,1148536115768320153),(1160,2576175533993429144267357254049809),(1163,7932928701448255119508),(1166,9002839860471919697972),(1175,16644579452),(1190,314474552710815711071929016361),(1195,1040449724912705683),(1196,1040455222470844551),(1202,1134992872366907445),(1226,11806353092076256960529),(1234,76772619279659530185089077),(1235,419247152002633912475140212974033521770502),(1236,15938558905564990767164),(1237,7932955736241568268447),(1240,136354073264332),(1243,8301940153461960220805),(1249,7416419867934277705863),(1251,2576175535806559587752570792615984),(1255,1031448023215964293),(1256,11437373174605322559519),(1274,7674750867053080780933),(1279,1040449725382860933),(1280,8301998716202987495557),(1281,1116993323170717828),(1283,855785096552194183),(1287,1581182),(1288,17047486590),(1294,1491011),(1295,1441187618040832017),(1303,93091014645392451370721300),(1328,1144037465621373086),(1331,1040455223410761924),(1334,136349240836228),(1344,14020592917858610585653),(1345,14905446623357811671084),(1361,1040457423105220809),(1362,126035128835757662777286697),(1375,68010268698597895616839708),(1387,1148544912062988454),(1393,11806208974138932191261),(1394,14093884498194169839678),(1395,14093884498192558907423),(1396,2629929),(1397,138551887888481),(1399,3383607),(1400,14093884498192760234015),(1401,3416445),(1403,7564052382712138514580),(1404,11437373172956055117855),(1407,1148536116573626521),(1408,711652310518341665),(1409,3383679),(1410,2576175539736011340463570250334263),(1411,314474553264204533479919493149),(1415,1013428127551529110),(1417,101709120864280),(1419,8032775075259130361906439567818796),(1423,11806353092076122742801),(1425,314474552489432272435614580767),(1426,101715093651496),(1427,14130777965446639697951),(1432,14020097521897922011165),(1436,15827743316089871400992),(1438,11806488200064138469401),(1439,1040449725517078678),(1441,14093884496543291547703),(1443,1044958822098583688),(1444,725165861937610782),(1445,2629943),(1447,67101249760377172994998414),(1450,262470492037476332793191841836),(1456,9076626847213796114495),(1457,7416311779893550694533),(1458,75264192528645300509917319),(1460,14056991010045139886135),(1463,689132662241525788),(1465,1044947826982305928),(1467,3416373),(1469,11806488217657465503775),(1470,9076766473647195152519),(1474,1724914395571945504),(1480,11806208974137992667153),(1481,8449622213886123122823),(1483,3383655),(1485,57429880105953286979477646),(1488,1116980129031184516),(1492,127008962699471),(1493,38387896201690914952200230),(1494,309520675531348156986790510623),(1496,3121509),(1498,309521886338902304169849552916),(1500,2576175539735826751410799137669158),(1501,16711139412),(1502,37783433390982034291671069),(1504,136902620225600),(1505,314474553190408538990710325280),(1506,314474553264218049226603929629),(1507,1108005919286091926),(1509,1121498015665127448),(1510,1121498017678393368),(1512,109963377385526),(1513,83569393868824),(1515,8560316181430479790216),(1519,11806488200064608370720),(1521,11437553318590417379366),(1523,16643792921),(1525,9150274191577006022788),(1526,7121267459154894831764),(1529,38388006895662307465281567),(1531,11806353092076257116189),(1532,9150490364358582894632),(1534,287221736446443471758726266900),(1535,309521886338974364513270726688),(1538,122060220588179),(1540,1022576255735541137062188507191),(1543,55616491349508640773226512),(1549,75566055071195379098968221),(1550,1139538264443338916),(1553,11437553318590417354790),(1557,11437553313091718209561),(1558,1044949476249239623),(1559,1720444882952634419),(1561,1121531010141839510),(1563,37781330218939061262123040),(1564,1878069769794920477),(1568,15790975927630359339028),(1569,62870046267194771252543621),(1571,16711123028),(1575,13134545706772720951337),(1576,93696104744499372399837215),(1581,67101286662874168734933134),(1589,19647332212727234408218646),(1599,139654687866976),(1600,314474553190408538990575878175),(1601,14093884498192089227295),(1604,1121531563521679544),(1606,314470321470415540720478142508),(1608,1144019871287582878),(1610,1040455223679312073),(1611,118210789040275),(1614,1044958822098567304),(1618,828754151395762311),(1619,14093884498192089145375),(1621,7416419867934143488133),(1622,14094316880042885357686),(1630,9150634509777724842023),(1632,9298127371192272715900),(1644,136899398991896),(1645,2576175540340363448195508410384416),(1648,4686035998006323879967),(1649,1116971876787560489),(1650,14020097521899197399100),(1651,1040455222471213192),(1653,38385793119740276307787798),(1654,1108009218089869462),(1656,14093884498194169970750),(1658,9298059818841827450941),(1661,14093884498192089202719),(1666,7932901679850289528979),(1668,314474553190408538988696821789),(1669,314474553190377013791305228317),(1673,108202698242201285109932073),(1674,886400735277397602011667947561),(1675,1117015317564457119),(1679,62871559003799854209179781),(1680,8560316184729215893636),(1681,999917328266420359),(1684,7933005276386017091719),(1688,9150553446643297149060),(1690,14094316844858378559543),(1691,15975173135895862960145),(1692,14020088509750529499195),(1694,38388006850631808145678353),(1695,1639378441399312433),(1698,4575283464424686755886),(1700,20771398479259925572409333558976823340),(1701,1148544913942175945),(1702,2576106208444534829790038247866390),(1709,122060220211335),(1715,105559626350617),(1719,257511175503540295367743766536),(1720,136353469243408),(1721,968389382095954055),(1724,1139547059999326365),(1725,1117010917370028062),(1727,15237582613718174720022),(1728,11437553330685045162015),(1729,31133566412661804285370376),(1732,1040449725382860936),(1733,136354073288905),(1734,38388006895662306659917849),(1735,314474553190408538990576066592),(1736,9372080983420290474079),(1738,122408425186410819356295234),(1739,14130737419306097909779),(1740,11806488200064943775769),(1741,14093884496544365289527),(1742,38387195225417763256680495),(1746,13422567449),(1751,999917328266616967),(1752,8560226111637156855941),(1756,1040453574143320214),(1757,126450683093017),(1758,9076766473647598149791),(1761,8560257638483815964807),(1762,8560316181430479683716),(1764,1044945627757289607),(1765,999917328870596761),(1768,8560316185279173566662),(1769,14093884489946423107615),(1770,11437445232199360462895),(1771,14020088513049064284205),(1773,11437274089914821238809),(1775,14020088505352482988085),(1777,68010157747890537482051728),(1779,107900909459608654924251156),(1781,886403455581852662162558214191),(1783,1044961021390258340),(1784,7933005262641651941521),(1786,8191322730618124664967),(1787,1116979029519540358),(1788,16644636769),(1790,1121531562515046584),(1794,16643792983),(1796,828749752879423623),(1797,828746454007996425),(1798,828750302635262087),(1799,7932928701998145151124),(1804,1099008066954502308),(1807,14093884498192559169598),(1812,574474001627504458328219648134),(1816,11806479192865823432736),(1820,1121522215726538905),(1821,1031448023216103557),(1822,314474553190377013793318502429),(1823,1108012517094449353),(1824,8781695141208057897161),(1830,8560329705424642711685),(1832,7416311777694326096007),(1835,968375087236694163),(1836,7416307274094698725521),(1842,96718751479049957876768785),(1845,14093884498192558989367),(1850,11806353092075787255839),(1854,115457101809195093984813111),(1857,1032478869355378396349382189109),(1858,1013428127148531847),(1860,8117288054694580748349),(1864,1013428127551135879),(1869,8302034746649542385821),(1875,11437661434119002185778),(1880,11363577191111095369757),(1881,8301863581822666064020),(1887,7527172410313215836313),(1888,981897982155882520),(1891,15385147558008279416877),(1895,828750302635253896),(1897,11437445230550093045801),(1898,93695551328666361425813529),(1901,1121522215726686392),(1902,89767428043307229095829545),(1903,38387195256937462955900969),(1913,8301863596116719902856),(1919,107598678076772488547999780),(1922,8560226109437932413073),(1925,725163654659670032),(1926,1117016417478754461),(1932,1013398437112283152),(1940,16644841596),(1941,1117016417612955807),(1942,16644841598),(1943,125907840344228),(1950,2535563671855448907461402672087084),(1955,16980574272),(1956,614081131044552416204174696464),(1957,8302034753246813429905),(1958,314470018906806646047871598609),(1962,314467903544966805623409025044),(1963,127007486189734),(1964,1117003218775326857),(1971,15638257736),(1972,38386863053417298511839264),(1974,9335151509363181977757),(1979,11363577191111229612061),(1983,1860056471401119795),(1984,8302034753246343667857),(1985,1121530463204597913),(1989,125358017388685),(1990,702645111263600673),(1992,1044949476249477253),(1997,16980574295),(2000,14905446628856040898589),(2009,109957673050196),(2010,11806488200064071442464),(2011,123615100138413450204356614),(2012,1387190602873348132),(2013,11806208965891655467037),(2016,119860794826885),(2017,4990047236500344072464791652958343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753414 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c1a6877f1115 0x32040b38a310852 0x8c3c480f51786 0x2a5c3a8894f15a2) (w 0x324230839b07a6 0x2b741f0897507fa 0xd140664167882a 0x77c0b38f2c868b)) (q (w 0x3a6c0a882b682cf 0x21ec6cc89970c0e 0x33940f788f51462 0x105456e83ff0f12) (w 0x59c2a887d915be 0x1c0454b875101fa 0x8c4a781df07c2 0xbe017826c81fb))) (q (q (w 0x59e3ca85ad0f69 0x17942f887f3132d 0x8d445c806c83bf 0x13a20f7c13f0436) (w 0x1ce40b2421b8c22 0x59630a845715fe 0x1c5c35784c50c4d 0x17c434182770cee)) (q (w 0x110c76988691156 0xd345b08c2e846b 0x292c3f681c484db 0x3c407f80008737) (w 0x21ac40484c3069e 0x2ee40f888f504fa 0xff421a80f519ca 0x63a58769069e)))) (q (q (q (w 0x15cc3f18add1e5a 0x5645358ad10046 0x37e455a839b12ea 0x1a078c0fd1596) (w 0x5141da81530682 0x3fe3f181c4800f 0x54e21d818507a1 0x181c10e88bf059d)) (q (w 0x23c0488153132e 0x2c0c0d781b10302 0x339447a88eb1052 0x3f41fe8a6b0046) (w 0x4043a58925040a 0x2b747968975152e 0xe6c1da803d01fe 0x3c451881451596))) (q (q (w 0x62a01ec0fd038a 0x3394794408f876a 0x3ddc3a8880911ea 0x1f645188adf152e) (w 0x3f4011803d011e 0x7144ba839b07fa 0x13041a98eb0807b 0x9141248809172e)) (q (w 0x2ed447a88eb0782 0xff43b0878919ca 0x3cb43a881010d06 0x2b2c54b80ff15ba) (w 0x2a145688a6b0046 0xe6c01e81c512ea 0x90c3458dee811f 0xf045da8ac1090e))))) (q (q (q (q (w 0x2a5c4d881010776 0x28c40a2870919da 0x2a1401181970f12 0x3f40e2897507fa) (w 0x1dec32b839b007a 0x3fc56e874b011e 0x24ba01ec1c51e5a 0x2a5a047c443178a)) (q (w 0x2cc447a880905a2 0x28c47a38add0812 0x24656f8ab512ea 0x23940f780df049d) (w 0x3d1c56e8187132e 0x24941038a970202 0x2440a283b1032a 0x2b44535802315be))) (q (q (w 0x3f401e84bf12ea 0x1f6c55a8a4b1596 0x40c54b40919496 0x25d410483fd0ae6) (w 0xd0c38340df95be 0xa0417186f30db6 0x4cc04383b50756 0x3c63bf82bd027e)) (q (w 0x1b54797807d0d61 0x33946a240ff8d42 0x6bc5fb846d07ba 0x21d447a83071dfe) (w 0x20245cb8897100e 0x215442d885d16ee 0x2b041258681145e 0x2a5c080875101fe)))) (q (q (q (w 0x362c4d884f301e2 0x37c518877f178e 0x3b44cb813f057a 0xf40118adf0ec2) (w 0x8241fe8acb01fa 0x23419940df92ea 0x210c42388510fea 0x60c13e846305ce)) (q (w 0xff40e58433030a 0x2361a78dd50ed2 0x4c42a38db114d9 0x1ddc30a858b02be) (w 0x6c2078c0870266 0x201c43a81af011a 0x215442e8b7715de 0x8c54b81011eee))) (q (q (w 0x8241fe8ad114d6 0x1c4d8408d92ea 0xeac10d86010a52 0x265c0468a31028a) (w 0x12fc099808701e2 0x118456580fd007a 0x1e55a809101be 0x57c09883510da9)) (q (w 0x31444cb861515fe 0xfb442a8ac115de 0x1da454b81011eee 0x3f401e897504ee) (w 0x203c00e408d8eee 0x2e447dd884b0362 0x21d42168437100e 0xf0461c835f1882)))))) (q (q (q (q (q (w 0x4043a887d315ba 0x265c4d884f3152e 0x5140b2821b0c02 0x37c003808d1462) (w 0x2b2c04883fd0412 0x12fc4ba8ad10046 0x1e55a80fd007a 0x2cfc6c583511b11)) (q (w 0x255c3bd813f178e 0x28c43b2808e803b 0x77c00e899712ea 0x292c55a84ad15be) (w 0x23607e803d000e 0x9fc2d7873d1c7d 0x23e256877b028a 0x2b7c04783e70119))) (q (q (w 0x744cb8ab512ea 0x23607e803d000e 0x2e439e8d8b0a11 0x234048c47f15ae) (w 0xf40038695095a 0x2363f6800781fa 0xf0205cc7e3000d 0x4cc0438c9d090e)) (q (w 0x25d407e87510046 0x2b7401e8007152e 0xda456040df8172 0x1dfc06f8a2f0596) (w 0x447a8a311012 0x9405c8add19ca 0x2b7c0468a4b07fa 0x2b4453580230ae6)))) (q (q (q (w 0x25d408080fd02b2 0xf40038a970ea2 0x9600387d91596 0x255c4ac89ff14d9) (w 0xf40038551004a 0x424093400781fa 0x56a012c17d02f2 0x9409c80bd024e)) (q (w 0x2c4c07e80070446 0x9652580fd02b2 0x1dfc40985650535 0x5cc0a48a6c807b) (w 0x3fc560408d80e6 0x2a5c1d28f551a62 0x4fc5b180eb0212 0x2ad410a8bf3132e))) (q (q (w 0x28c413b834f15be 0x88c56580250c36 0x3f40e280071496 0x92c34084888173) (w 0x1cfc68b828f1582 0x63468280bb0e5a 0xe3c0bb8a6d00ae 0xaf45b180b91cb2)) (q (w 0x8545f98997027e 0xd3c1118ab515be 0x292c30d8a3104ee 0x3f40e28025000e) (w 0x1f6c52540b99596 0x2dcc69840b98172 0x1f145b18109074a 0x3f40038213027e))))) (q (q (q (q (w 0x37e3688f6c8177 0x143c6e28d8b0eb2 0x4cc084810f074a 0x129c28740f1810e) (w 0x4a43fa41498a76 0x14cc1854153825a 0x20bc6bf862710e6 0x56e2f8843503fe)) (q (w 0x37e560825b01bd 0x217458188990e25 0x37c172848f10aa 0x56c096815301e6) (w 0xd3c5688a6b0b46 0xfec1f885f1086a 0x338456e80ed07e6 0x1cbc45740f38ea2))) (q (q (w 0xf7c2c387070e4a 0x2bdc53681930aca 0x137436b870f092e 0x3cc6c589b10c32) (w 0x12fc01180c1124a 0xfc40788a971462 0x2b740a48d7901da 0x13f405d899719c2)) (q (w 0x4cc07e8087000e 0x3c655a8adf08c2 0x2494299878f0615 0x217c31388731206) (w 0x2f44178d7f07b2 0x211c6bc80f10236 0xfc41fd83f315ba 0x17c40768ce11b3a)))) (q (q (q (w 0x29ac0118adf086a 0x1da41a781a315a2 0x2ec4cb81ff1462 0x4cc043800709fa) (w 0x3f40a48ab508c2 0x2bcc7638b1681e3 0x7c13d887502a6 0x21043a78e3117fa)) (q (w 0x2b741ff874b186e 0x7fc07884330fa6 0xd3c3b480bb132e 0x4cc04384fd1462) (w 0x3f45688a6b0046 0x7e2308ab5000e 0x3b3c26d8cab0749 0x1a8404185550442))) (q (q (w 0x847328ac1124a 0x22d441f88c510e6 0x218c4338aef16ee 0xd3c13b829d1846) (w 0x118407e8007070e 0x121c6f38c4e8177 0xe946b984d70ab2 0x5dc07581091bee)) (q (w 0x1d4407f808d1582 0x2a5c6c589b10c8a 0x84c15e8bc716c6 0x3f40a280070046) (w 0x2b7c05d8a310efe 0x2ad40e280b9003e 0x34dc492408d9596 0x128462781e3117a))))))) (q (q (q (q (q (q (w 0x135c35084871582 0x138429d84a709b6 0xa22078c0fd000e 0x2c0c455878f0bc6) (w 0x83443988790dc6 0x7fc3b08331020e 0x16ba079c43b0be2 0x2494041836d01e2)) (q (w 0x10ec1fd83f301e6 0x1dfc046899701da 0x2b7c05d8a31028a 0x1c5688a6b0046) (w 0x71400f80fd156a 0x1f12046c0b91596 0x4fc2c581651bee 0x118407e80070426))) (q (q (w 0x2b2c0e280b9003e 0x9dc5d640bb811a 0xc8c1cb40ed8ed2 0x21d458f846d124a) (w 0xffc36a8ac1154a 0x914297838481e3 0x22ac313813b1bbe 0x6045798aa50c92)) (q (w 0xf8c43a88790bca 0x29b46fb8b91180a 0x20c03e8073124a 0x29ac01184f301e2) (w 0x7fc1ff80fd000e 0x86c30089b080e7 0x28c4039814501e3 0x2ec4cb81ff01da)))) (q (q (q (w 0x2343e98add152e 0x71425f80b9003e 0x7e56580fd156a 0x3c340bb81c31bed) (w 0x1c11281b9027e 0x316c093407381fa 0x181c28e807309d6 0x7c0038225027e)) (q (w 0x1f84261407381fa 0x1d443f18add07fe 0x8c0bb8a9701d6 0x2f407e8007044a) (w 0x7ec492808105b6 0x19c518802304d2 0x8943f18add004a 0x265c796800701fa))) (q (q (w 0x19e00f8073004b 0x338a039c7ed003d 0x10a414e84650162 0x37dc09f86ad02f2) (w 0x21ec7868603096a 0x8c1ff8ce511ea 0x19c01687d915be 0x2b743a580731496)) (q (w 0x7c07e82250fc6 0x51401e4081800e 0x41c76989251462 0x21ac04089970876) (w 0x37dc67288f510f6 0x12d41ff874b15be 0x3c3456e87d90c06 0x1cc525802d0fc6))))) (q (q (q (q (w 0x894565802300ce 0xf607e8007003e 0x4fc303829f056d 0x7a400f4067844a) (w 0xf4033802480e7 0x19e07e8007003e 0x51405e829d1955 0x19c0168f0d161e)) (q (w 0x89401e807308c2 0x7e00380fd003e 0x3c3201ec5f11a99 0x3f40dc851d0966) (w 0x714012801f000e 0x19ec18b8292804b 0x180c25a80678a56 0x3c3438486ed0966))) (q (q (w 0x1fb45258025005a 0x7c00380fd038a 0x21ac75385ae800f 0x2bc413789031eae) (w 0x1d94256877b17e6 0x14ec6e840258886 0xb634a84e10cd6 0x2f401e852d13fd)) (q (w 0x7fc01685af0236 0x9456e87e51496 0x23c518834f0886 0x12b43bd802315be) (w 0x1c00f801d132e 0x242012cab501fa 0x29b201ec695095a 0x9464a8959034a)))) (q (q (q (w 0x255c2568695007a 0x1e07e801f000e 0x288a00fc3b70335 0xdf44d44025839a) (w 0x1ce21a876507fe 0x3b2040c3fd0bb9 0x1254282408d83fe 0x57c39e856506a2)) (q (w 0x1e34181408f95fe 0x6f401340919182 0x94451140b18fce 0x2ee3f380268173) (w 0x359a058c0b1000d 0x1fa42cf80070fd2 0x1f743d140ed800e 0x166c1348a9a81fb))) (q (q (w 0x4b63ee87a3041e 0x4ee3d1859b1349 0x187409680b90282 0x14420afc0bb0fba) (w 0x269c15182a50e3e 0x27407b8bb506de 0xecc236891b0656 0x21ec4108809172e)) (q (w 0x1d8447a88eb0872 0x295467287891786 0x1d2c2cd83ff1536 0x36ec107815f01fa) (w 0x2e42b986630072 0x1f7409d861d025a 0x2c401180ed0176 0x13fc24940b9800e)))))) (q (q (q (q (q (w 0x11c1e081b10492 0x3dc7c6892b06d6 0x50458f8905013a 0x24b44a084d3126e) (w 0x21ec4a5857319c2 0x25c47a88291012 0x1d2c3d488eb1606 0x254c3b0878907fe)) (q (w 0xe44a487dd12a2 0x336425f87e91272 0x1c05880230172 0x5ea023c0070faa) (w 0x4fc0e883ef0232 0x9dc5f987ea812f 0x27601c8a45069e 0x33844c584d31305))) (q (q (w 0x25c575802b0163 0x1cac3968745093a 0x8dc3ee81270f0e 0x1dc401c8573079a) (w 0x25e5e0823b02b2 0x2baa05cc1971599 0xac5e880b9129a 0x2f0404b80390fba)) (q (w 0x9b445c834881db 0x246416e82191c12 0x2c0c58f859914fa 0x23d4475887b1012) (w 0x1dc457583ff19ca 0x1d441dc813f0476 0x38e43ee802b039a 0x3b65e0809701da)))) (q (q (q (w 0x8d205cc0b91455 0x25344cc8a8703fe 0x260c6708a3281ef 0x262205cc0b901ee) (w 0x2bac0e68ce10b32 0x25c5e080390172 0x2ec01587dd01da 0x2e63f4859e812f)) (q (w 0xa204bc7d5012d 0x2bc4121898516fa 0x23ac4048b0306e6 0xe740808b3111ea) (w 0x2ee1a7838712c2 0x15745aa8c8d1bd5 0x230c25183671bae 0x23f42878af31d06))) (q (q (w 0x14b4297853311f6 0x8845918af1122a 0x2ec07c81eb1692 0x291c043815908ee) (w 0x2ee52287610f12 0x3b6084810f0749 0x10a42f28b0712c2 0x1e446198dcb02f6)) (q (w 0x18c405d8a1b028a 0x293c51e8a430ec2 0x1fa401c84ed148a 0x1d1439583db010e) (w 0x25c35583cd0f0e 0x134c56640bb8ee2 0x25a207bcacf1522 0x2a6400080b103a2))))) (q (q (q (q (w 0x11dc2b98a931536 0x40a000c38702b2 0x4064bb89650412 0x10d41ec842702b5) (w 0x5ec00b860e8213 0x42408d815316ca 0xfec1f98d9d108e 0x40c6c88999124e)) (q (w 0x8f407c81d10442 0x2b8456a81010346 0x43b4834f08ee 0x15cc01c815901ee) (w 0xf343b887870e8a 0x134c01540f9810e 0x15cc07b800101f2 0x21c3ee81590072))) (q (q (w 0x1aac1e687870e8a 0x605d8771012e 0x2b3467081411325 0x1f7401c8acf1456) (w 0xf9c076897681ef 0x5043c8817b1332 0x1f745708a33028a 0x3b61e680870d56)) (q (w 0x2401482f1005d 0x4fc28d8b7d02f6 0x56401c85730162 0x1cac0a483db010e) (w 0x1aac1e687870e8a 0x32b46e5402f8ee2 0x2c0c01781451866 0x1cac3b08ce511d6)))) (q (q (q (w 0x1aac1e687870e8a 0x3b41ff80f70ee2 0xac05d80970002 0x231c6ca8b388003) (w 0xc0c42580c3018a 0x3b741fc83350556 0x92c34080191dbe 0x2427980ff1486)) (q (w 0x101c4c282bd0a36 0xd3c04e82770472 0x2914000815908ee 0x1e243a58a470072) (w 0x25c27687e9149e 0x30cc03a83a28033 0xee47c18b650e5a 0x1aac3b88039028a))) (q (q (w 0x1fa400c8a1a805f 0x6604b8001005e 0x13741b684991981 0x25dc04185551e0a) (w 0x39940408ac3124e 0x20fc46288730042 0x219c5778b77116a 0x2b8413b8be310c6)) (q (w 0x2441974021959a 0x2b14365824b154a 0x146c00480ff0c7e 0x2b3c046899b057a) (w 0x843a583ff00e6 0x1aac3ee8039069e 0x860008019012e 0x28a46f8824b1f71)))))))) (q (q (q (q (q (q (q (w 0x2458f80ff1226 0xaf428d887b1012 0xffc3d4898311ea 0x28cc3c48ce10e96) (w 0xbc00c8021146a 0x25c3ee80390002 0x21c3f380508003 0x1ca00cc0970002)) (q (w 0x233c63f80218e96 0x6400080b90fba 0x400c802f0352 0x1c02387d5012e) (w 0x340f340018046 0x3cac0b84007872a 0x2a5a00cc1e5001b 0xbe55380238b26))) (q (q (w 0x3d32023c94f0002 0x1fec42388330dca 0x23a2028c05d0fea 0x16402840738da6) (w 0x1ac03b830080a3 0x2c1431280ae80eb 0x2063a583ff0f12 0x2a9a03bc07717d5)) (q (w 0x2a5a046c0011c0a 0x2a140008aa70b22 0x2343f68ab48123 0x17441e040979496) (w 0x34d455f409d8e96 0x12ac42a8f0d1606 0x11c0758df70986 0x2c64ba808d156a)))) (q (q (q (w 0x1b845798a810e0d 0x33ac09088630646 0x2c43e2811b0a6a 0xffc3c48a97013a) (w 0x1f6456f87e315ba 0x11841a781c9043a 0x121c2878a31012e 0x4cc043855109ba)) (q (w 0x23455a80470122 0x39c6418f2c8163 0x27444358903152e 0x28c404b80b1132e) (w 0x23455a8001154e 0x32c2928c42812f 0x2b7c2918a968163 0x7644ba8001154e))) (q (q (w 0x1fb45258ef3132e 0x11c0438097076a 0x1f64048808d156a 0x78204bc08d156a) (w 0x2d66fb81b7016a 0x33c205cc1f10841 0x2e6c17b40bb8dc2 0xec42258bed0092)) (q (w 0x2e8405a4049827a 0x81407a40b5821e 0x25d44928ad103d2 0x23455a83e915ba) (w 0x12da061cadf0002 0x18b452585bb0722 0x2a5a062c5510fda 0x81423688751872))))) (q (q (q (q (w 0x18240248a4b0662 0x1e240618a31018a 0xfa456e874b0812 0x24404b8001043a) (w 0x2b7c0468ab5008e 0x2b72024c975124a 0x1fb41f48a4b1a7a 0x124061c997154e)) (q (w 0x2b7c0468ab5012e 0x1fc2024c9250002 0x5dc2328f590852 0x28c447a813d10f6) (w 0xffc0108ce5016a 0x292c2dd8f0d0662 0x154404b87ed157e 0x2b743a582250346))) (q (q (w 0x2440468ab50fc6 0x65a010c1c9008e 0x15ac5da40b5938e 0x3fc560824b00c2) (w 0x3ac6fb89591596 0x2a5c3c4874b012e 0x3cac3f68a4b07fe 0x2b7456f89250042)) (q (w 0x23455a80490fc6 0x103a030c0470122 0x704399809f074e 0x3d640c68147037e) (w 0x2d4518806102ee 0x2a5c3f68a4b0662 0x182450085d91742 0x29ac00080211e56)))) (q (q (q (w 0x8944928adf012e 0x2ad402487e315ba 0x30c0238091011a 0x23455a8097124a) (w 0x2a5a010c00115be 0x1fb4525819702ba 0xfa456e8adf012e 0x28c4000808d156a)) (q (w 0x1a84347404992ea 0x92c04e8ac1090e 0x1d2c2dd8bb5152e 0x4f40bb80eb0f12) (w 0x1fb452580b9132e 0x2b7c1f48add0812 0x4553809712ea 0x8ac04880830092))) (q (q (w 0x11c0468ab50042 0x92c05f8bb480c3 0x18400686d51582 0x265c09e817701d6) (w 0x1243f68a4b0172 0x25c55389750812 0x1d2c04880830aa6 0x8ac1f48add0f12)) (q (w 0x11c0468ab50042 0x5fa006cadf0002 0x37da024ce091bee 0x9d40bb8f0d0032) (w 0x1fb4024829d027a 0x2440418553012e 0x23455a80210456 0x329a00cc00d008e)))))) (q (q (q (q (q (w 0x110c57c886b1206 0x644cb83e915ba 0x1260008aa715be 0x5dc07580371bed) (w 0xc8c1928d1f1406 0x2024579846505d2 0x10ec48188fb10f6 0x1fb452583ff1906)) (q (w 0x644cb80491462 0x2b743a58789001a 0x154c041822b07d2 0x2b445358adf0042) (w 0x24404b8001154e 0x1f640468ab5008e 0x250a006c08d156a 0x1dcc00f40198076))) (q (q (w 0x863f48984803f 0x392012c0251281 0xde000800d0fce 0x1f9c023c597004d) (w 0xde01b800d0093 0x1c42030c54f0011 0x643f380270b1e 0x23600680370002)) (q (w 0x1f9c013858f188d 0xdc00c800d0123 0x23421a80810002 0x343f380270bd6) (w 0x401b80190ec6 0x9c2c7802b004a 0xdc00c800d0fce 0x600687d50002)))) (q (q (q (w 0x22006c7e308e1 0xc74036402b8bfe 0x2063f7823e806f 0x1b2046c7e3004d) (w 0xa7c1654097815a 0xaa04ec1510efe 0x2140ee86d50c06 0x1fb449c402b8266)) (q (w 0x4fc15e82b0810b 0xe84140845c813f 0xd8c2b28e570cda 0x95c31640ad8efe) (w 0x1f44ab806c816b 0x1f4726825480fb 0xb8441b84a080fb 0xc642d78a610a4e))) (q (q (w 0x12b43bd80030286 0x1f64ac807c8007 0x1b205cc4b310fd 0x4146406b80d6) (w 0x30e19e8706817f 0x3162028209098d 0x2a0a065caef1121 0x3961c4838d04e2)) (q (w 0x281a073cbf3132d 0x107415f829505e6 0x3ae1f28001050e 0x344a076c4f905dd) (w 0x1df44a940f58946 0x3de000869f0faa 0x31207ccf0b181d 0x2c944a740c58b9a))))) (q (q (q (q (w 0x42c4a740ff8002 0xc419d80a900da 0x12c426482f9079e 0x97c3688c1d0026) (w 0x8ba009c00107ca 0x37241ef8ca50332 0xb1c14a80290012 0x8cc0438f2f00a6)) (q (w 0x441f2825f0292 0x1ec01440318002 0xc41a3402980da 0x2a5c4a780110bbe) (w 0x118430e80ff0026 0x1b2009c0010032 0x255c3cd809f0006 0xf1431a877b0626))) (q (q (w 0x39a018c0010d42 0x1ee39a834d013e 0x131c672862316d1 0x3cbc03d8382813f) (w 0x1b203dc001078a 0x265c2728213071e 0x2f4060892501e6 0xfdc201807b04ce)) (q (w 0x171c13b8ad107e2 0x3144ba8111152e 0x37c44cb407b8002 0x131c10881ff124a) (w 0x171c4ba811100f6 0x2a5c5188adf018a 0x187450e80311596 0x4c3ef8df90002)))) (q (q (q (w 0x15a41d240a98002 0x126405e82030b12 0x3cbc19687310e7a 0xc12073c0010ace) (w 0x30bc02b81df0daa 0x2c0c41e8c23054e 0xcc4439887715de 0x37c06089251cca)) (q (w 0x2f412184350c6e 0x37e00080e704ce 0xc142b281670b4d 0x155436a84db074a) (w 0x1a8436883c50106 0x17c435a40ff8002 0xd5c617805b00be 0x2c0c41e8c23054e))) (q (q (w 0x21cc43b8c6b15de 0x3fc4928e650662 0x2f406f89750412 0x90c133837906ee) (w 0xc4565827701ce 0x456f84350c3a 0x406108878a81ff 0x2a5c51880ff068d)) (q (w 0x2a60098a1d0152 0x1372078c4bf01e1 0x31ac24c83311ae2 0x1a8408d80bd02da) (w 0x2654574819c81ff 0x15c04189250662 0x3cbc36a84950486 0x10cc07f80f10da6))))))) (q (q (q (q (q (q (w 0x1a84047899703fe 0x1fda07fc001078a 0x2b8c5de88730e36 0xd1a081c4050866) (w 0xae4565827701fe 0x4c0548a971462 0x50c2c440a98002 0x1cf424c806d074a)) (q (w 0x24742b3832d0e62 0x136a07fc001078a 0x1ec04f4109874a 0x187456f80311596) (w 0x1ee54b87490b8e 0xbd407884990179 0x27e00086a11e5e 0x1cf439481b50b4d))) (q (q (w 0x3c40bd828f1eb2 0x27c13380bd078e 0x9dc08189750222 0x23c56589970ed2) (w 0x1d2435083c51a96 0x1ee03d8001152e 0x2b7c088841101bd 0x1f4c0188acb04ee)) (q (w 0xe92047c0010c3a 0x15541f884db01aa 0x17c41178f690106 0x7ac230861d0392) (w 0x17c35a409f8002 0xe2c153835700b6 0x21dc6358aef107a 0x2494732833110e6)))) (q (q (q (w 0x23c04f89970432 0x2b2c1e3827703d6 0x90c1338765086a 0x1f4c0738adf0062) (w 0x18741e2807b0fbe 0x28c41a380010d42 0x4c0548a97143a 0x292a009c94f154e)) (q (w 0x4009894f006a 0xa4439f828a8027 0x381400940318002 0x16a4036401397ce) (w 0x43ee87de80b7 0x98203dc01300bf 0x41e2825f010e 0x36045b780f8811f))) (q (q (w 0x23c13b8581018a 0x1cc473e890310d6 0x1f546fe803b1536 0x944a08bcd0bda) (w 0x1a9425f888f0e22 0x163c00c408f8002 0x4c0528edb013f 0x163c01d40a98002)) (q (w 0x4c03d808f0bda 0x3b43d240d58002 0x23ec43d8af31f6a 0x2c045788b231206) (w 0x1e242e38749125a 0x53a06fc40307ee 0x1e6c0368d230386 0x39e00083c5051e))))) (q (q (q (q (w 0x1cf45be86dd00b5 0x37c27280e70e7e 0x24ac1e2863707e2 0x1cf42c340df8002) (w 0x39ac073811b0bca 0x21ac58184e50712 0x363c47a88eb02ae 0x10d449580df0f52)) (q (w 0x1dc407b8789018a 0x171c3a486a50c3a 0xe44a48277011e 0x27c00087e91272) (w 0x23c05480d5126e 0xea03dc07b0026 0x434f877d1f66 0x1df401d807b0b1e))) (q (q (w 0x23e00080130d3e 0x1ee047807b0379 0x88470685e700d9 0x306a047c0010222) (w 0x1b4133880d0c1a 0x1cdc39e8b7d1b7a 0x16ec3ff84e501ce 0x3f4009409f8002)) (q (w 0x3b6c3c040a980f6 0x16a06ac001014a 0x1cfc39e8b7d108a 0x139426380e707e2) (w 0x25a44c58771013e 0x165c0628d8d1516 0x83c3d0869f078a 0x444780d504ee)))) (q (q (q (w 0x1fa42cd8a3d1776 0x2a4009807b1106 0x1342009c07b1b4a 0x4fc48a817d00ea) (w 0xd44b081a1040e 0x8202dc00103d6 0x23c707891503fa 0x1df411d805b0222)) (q (w 0xe4c01a80390ee2 0x1b2010c00103d6 0x45a02dc06f00f2 0x18a4295406f8002) (w 0x12a47ab8293062e 0x2a5a03ac6ed12b2 0x1e60098a8d0fce 0xdfa03dc0010701))) (q (q (w 0x41c1409f8002 0x356000837a8153 0x42a06fc001077d 0x408940ed8002) (w 0x3e6000831e81ef 0xf1207ec0010785 0x41ad410b8002 0x44e000835c821f)) (q (w 0x99208bc0010795 0x413341198002 0x49e00084108243 0x104a096c00116dd) (w 0x420c413b8002 0x5060008bcc827b 0xbb20a3c0011795 0x424241498002)))))) (q (q (q (q (q (w 0x56e00082f8829f 0x132a0aec0010991 0x4272415f8002 0x59e000840c82cb) (w 0x117a0b6c0011151 0x415d41718002 0x5fe000819e82e7 0x16920c1c0010ad1)) (q (w 0x42d541858002 0x62e0008672830f 0x1a32082c0010209 0x434941958002) (w 0x6660008698832f 0x1db20cdc0010eb9 0x43b7419d8002 0x6860008784833f))) (q (q (w 0xbf20d2c0010ef9 0x412941a98002 0x38600080e0835f 0x10fa0d8c0010f5d) (w 0x43ef41b58002 0x6e60008200836f 0x4320dfc0011119 0x41d6410d8002)) (q (w 0x71600083ae8387 0x4420e5c0010725 0x408a41118002 0x28e00080a2822b) (w 0xaa20e6c0010f3d 0x405241d18002 0x766000825e814b 0x2c9201ac0010069)))) (q (q (q (w 0x41e341e58002 0x7be000825c83cf 0x520c7c001031d 0x416440158002) (w 0x806000841c83fb 0x24720b7c00102dd 0x400842038002 0x81600086f48023)) (q (w 0x372103c001044d 0x409a40dd8002 0x83600083d4826b 0xa2a09bc001026d) (w 0x4007420f8002 0x6000830c801f 0x80c2058b930051 0x8560ec810b03ca))) (q (q (w 0x2360db80130119 0x66c442873d0b11 0xa540278053042a 0x42c101802900e2) (w 0x228a027c1d903ca 0x1f9c0278019168e 0xf7c089807b004e 0xa403882c700a6)) (q (w 0x4c08581e50406 0x13e1f281d90cae 0x209405580d9039d 0x16c44258f3d08f6) (w 0x100c1fb8a1f03f6 0x28a029c5c10b9e 0x1c639f80f901ce 0x4c03dc12b1289))))) (q (q (q (q (w 0x9a027c079009e 0x19bc43940ab8026 0x249431681070bca 0x5940608473132e) (w 0x4e458780ed044a 0x36601a8a4b086a 0xcc40f583c91249 0x174420286531b1e)) (q (w 0x292c56f80d912ea 0x154409280ed0272 0x1f9c01a8749067e 0x5dc0f1806a81cf) (w 0x3d428e406b8222 0x44e0fd878a81eb 0x2540e6833d01a5 0x1dc03580bd0242))) (q (q (w 0xc5203bc1110216 0xd5443d8af305d2 0x2eac1f8890311f6 0x11cc2f281c715ce) (w 0x13ac06380b30b0a 0x5dc16f833d0642 0x4e414c820f0326 0x1dc00580f90306)) (q (w 0xb5c08989250aae 0x2a143a486370392 0x292c21a87890f6e 0x44411280350fce) (w 0x2bbc1a68c228017 0xab40dd88390152 0xb3409083310c5a 0x15c045892505aa)))) (q (q (q (w 0x1ac6fa845903c2 0x181c0b284eb02ee 0x2c4cb851d027e 0x1e8408582250222) (w 0x1edc01a87e71496 0x265c5cb80f48017 0x33940f8871f11d6 0x17442028d8f1772)) (q (w 0x1b84372800b12ea 0x1d2432b87890a2e 0x1a0c01a8a4b04ee 0x3cb43f380e7150a) (w 0x2c9c67d400b8fce 0x2d3c05b814880ef 0x284795800901be 0x634074873d051e))) (q (q (w 0x396403680f91bc6 0x89408880311ca2 0x19443f386a10216 0x15ec73540099c76) (w 0x23ac4358b030712 0x17442028ce511ea 0x1f9c4cb800912ea 0xc621a80770e92)) (q (w 0xc4045c7e71145 0x3cb2018c01904ee 0x1da406540a18fce 0xc405040b384ee) (w 0x23402780ab0016 0x1f9c525400b80f2 0xd4055800b0063 0x5e2005c01300f6))))))))) (q (q (q (q (q (q (q (q (w 0x5c4328806d01da 0x484406404f9386 0x4fc3038bc70672 0x1ee3bd8ba90d16) (w 0x174420281f11b1d 0x2f47e1408d8e92 0x18b2050c77b00da 0x6cc70c851f0dfa)) (q (w 0x89403d810b0242 0x2de3f38ba91e1a 0x3e40c185650b6d 0x89408880b70142) (w 0x265c56f808d12ea 0x1a2c3bd807b0fb2 0x1f9c5658a4b0c6a 0x1ee01a87a10216))) (q (q (w 0x265c10e804f1d7d 0x38644ba86d30a46 0x7640f28011041a 0x1f6456f86350216) (w 0x128c67340118fce 0x226c492857f0106 0x265c2fc812f1a7a 0x1f6456f84350012)) (q (w 0x156c0ba88a30fce 0x1ec3f38acb0022 0x235423e8c088013 0x33c42fb86e9014e) (w 0xcac4758b031c3e 0x10143298ce5064a 0x4400489750ba2 0x5d43a48637086a)))) (q (q (q (w 0x1bc03d80190ab6 0x2b2c3ec8adf00f2 0x292c05587e70016 0x2605580350fce) (w 0x2c00483591291 0x2e0a9869a8013 0x10d46cc8b4b1da9 0x21ac04484648023)) (q (w 0x4446f890310f6 0x1b8c42984df0b62 0x10d413b87690dca 0x3ca203cc5cf0b82) (w 0x226055807b8fce 0x119c1e8881100a5 0x14e2e7820b061e 0x11ec0b1827d1f6d))) (q (q (w 0x35fc40e811f1856 0x14c439887715de 0x85c4cb81230856 0x16ec2e7856d0c5a) (w 0x68c56884350ed2 0x2fe408440a18416 0x139a053c115021a 0x21cc3638b030176)) (q (w 0xf7c1f8846717fe 0x82c05381cd0152 0x3cbc0158071124a 0x7640ac810b0aa2) (w 0x2a5c3a4878907ca 0x10d40ac87010fce 0x1f9c00480890ed2 0x3242ba402b8156))))) (q (q (q (q (w 0x1d2401580b792ea 0x1f9c0048159152e 0x1f9c79680890156 0x2fc320402b8156) (w 0x35c70c82df0da6 0x18d40df8ba90ef6 0xac0ec810b1596 0x1b2015c0ab0fce)) (q (w 0x26dc0364089822a 0xcc40ce89251b86 0x4428a83f10646 0x4621a812303ee) (w 0x59403680710309 0x265c3038e851d36 0x1f9c160810b0022 0x1544350815908c2))) (q (q (w 0x1c63a480b68023 0x2a5c03880110e01 0x2ac3f3802b00f6 0x1c02008c00902b2) (w 0x1f9c0088acb1546 0x3cb400480ab02b2 0xba008c0ab0fce 0x2405580110fce)) (q (w 0x2605587e703d2 0x2451387e71461 0x1f9c54240098026 0x15fc2a982588023) (w 0x34f42fc89251136 0x4e21a8765025e 0x89406e81f302f1 0xaca015c1e50222)))) (q (q (q (w 0x1b2017c33901ee 0x764085818b0406 0x253c07580090402 0x7c004820503b2) (w 0x1fc4e740ab8012 0x1fe2a88f2f0732 0x2de004801f152d 0x2a1401386a100fd)) (q (w 0x242ce859b003e 0x1fe05b80ab03b2 0x2a9a05dc59b004d 0x1fc0048593003e) (w 0xe8200fc0ab016e 0x1fe214843b1af6 0x2a32003c21f000d 0x71476d87e71b4a))) (q (q (w 0x2ae0048a9708ea 0x34a46e482e3045d 0x3fc03683610232 0x70c0ca813502de) (w 0x1dfc087810b0316 0x280c1a386a10012 0x2ad400480ab0316 0x2ec4a740b788c2)) (q (w 0x2ac56e80b7017f 0xe7c602806c816f 0x31e0a886071d0a 0x25d205bcf29016d) (w 0x10a408880cb9c7a 0x70c50180010352 0x54230810b0316 0x2dc05587490efe)))))) (q (q (q (q (q (w 0x2ec05540d78012 0x147a06ec0d7129e 0x25d4039c6c500e6 0x37e2a885bb0ba2) (w 0x10144ba8f0d00e5 0x1d2400a80df1786 0xcdc2a880ab016e 0x1e92039c0090d42)) (q (w 0x193c0b186c70ada 0x1b416584990236 0x90c6028daf1e5e 0x2b9415780df8bca) (w 0x2c0c579883d103a 0x11ac439887510ee 0x1cc49280630662 0x1e243a4877f002a))) (q (q (w 0x3845658761016e 0x1954350801f0012 0x39e06b894f0156 0x31e21d80c7132d) (w 0x1954350833701ce 0x37406b894f0012 0x2b9406f82a681bb 0x2c0c579883d103a)) (q (w 0x21cc43a88770cb6 0x18c198846b045a 0x1dfc00a8073124a 0x1d8405b87890e92) (w 0x3743418a850cfa 0x7c00480e11596 0x35c4a780ab0176 0x2ac05d8337018e)))) (q (q (q (w 0x2a1433e80d7129e 0x38456580dd0d06 0x18200fc01f0012 0x1512030c0cd0a86) (w 0xbcc17d8061045e 0x16340258045027a 0x65c03681110232 0x6840fe814f06c2)) (q (w 0x70c5018001026a 0x1184087810b0316 0x7c56f80090efe 0x2b7c3ec80ab017e) (w 0x1a7c0da401f803e 0x7c025c009008b 0x642c78228803f 0x18600f80270012))) (q (q (w 0x36030801f0019 0x25d41f88111013d 0x43c08585230842 0x2a5c4a781c3002a) (w 0x3cb4004801f0032 0x22a006c061001a 0x1840e287731bfa 0x2423a801f0032)) (q (w 0x7c553400d801a 0x3454b859300c3 0x7c0248a8a80e7 0x2ea024c073001a) (w 0x124006808b8fce 0x22c030400d80e6 0x7e00f80191516 0x42024c2290011))))) (q (q (q (q (w 0x163c0138997033e 0x1244a780618b22 0x164c00f800d0012 0x24022801f152e) (w 0x2401a8a4a8013 0x3654b80bb129e 0x12c006800903d1 0x363b28a308013)) (q (w 0x55200fc69506e9 0x11609f81650222 0x3b407b83a517ad 0x24099808702f6) (w 0x57437d8d888093 0x3dc0f78029058e 0x4cc0a18139017a 0xa60f280870092))) (q (q (w 0x59c43188b505d5 0x9dc3728f691846 0x38a439f80a88093 0x255c0018e411eb2) (w 0x1c5c0248acb1ece 0xc9c5a18c2f0dc2 0x2b0456887b71ba6 0x265c2f884bf086a)) (q (w 0x4ec08881a3156a 0x46c06040038012 0x3ed4195892507b2 0x240c43d8b7b1cca) (w 0x2b440db81270006 0x4440d18997156a 0x5c05e4003929e 0x1534492800b0182)))) (q (q (q (w 0x21ac5798e651f6a 0x111c48188fb10f6 0xc3c485c715e2 0x2b440068a1d0222) (w 0x1d345188435156a 0x265c4a780291582 0x34fc31e40038012 0x1234469862716f6)) (q (w 0x213445a88ab10e6 0x218c4348aef10a6 0x3da46118fa10802 0x1d3413b86e50dc6) (w 0x1262e4808d0be2 0xcc40bb811b18d5 0x8bc7ac816917ae 0x7c4ab84ad124a))) (q (q (w 0x1c5c0248acb1ece 0xc9c5a18c2f0dc2 0x3450e878f1ba6 0x28c421a8ac115a2) (w 0x265c2f88029097e 0x1260048975156a 0x2c56586310499 0xfd44928847003e)) (q (w 0x119c7328fb51f76 0x23ec43d886b116a 0xc4ba80491206 0x2b440068a1d132e) (w 0x2ad451884351582 0xe004894f0052 0x25a024c2130089 0x155406886ef01da))))))) (q (q (q (q (q (q (w 0x249410c80831be2 0x10d42358e650646 0x3dfa025c13f1462 0x2cc61184a303be) (w 0x9dc025887315de 0x10d4001801d1596 0x253c0148ab51462 0x25d402289968007)) (q (w 0x1160f5820903fe 0x16bc439811b1afd 0x24940ef802d1cca 0x1dec00e801f095a) (w 0xa400186811596 0x1143db8ac11462 0xd1c0048ab5129e 0x8b2001cab5152e))) (q (q (w 0xa00ecb550652 0xe5258a970176 0x5ec07680f700d9 0x4dc1008145010e) (w 0x36e422081b0805b 0x12e3bf81c302de 0x1ce4a7802d068d 0x16645428f5902f5)) (q (w 0x70c08881b9077a 0x253c0b78001028a 0x754648408b8efe 0x5cc09e81e704d6) (w 0x43c0db813b02b6 0x1dfc0b780010386 0x244a781450096 0x249400f8aca812f)))) (q (q (q (w 0x11a457283310ec2 0x23d4475887b1606 0x179404b840519ca 0x292c00a87b70096) (w 0x253c0008429028a 0x25d42e483470efe 0x2b043a680730116 0x1fa00fc0090f6e)) (q (w 0x7a025c77f021e 0x2a5c0018ab50176 0xa141614003954e 0x1ce0868088803f) (w 0xc55a803503b5 0x29407e82b48007 0x1fe3258003046e 0x252449580c5126d))) (q (q (w 0x72c0b68939036e 0x2260e280090072 0x2c8c07984f50a6d 0x1b8c3188157125a) (w 0x100c1fb84350cc2 0x1e240e985b11126 0x244a589470d02 0x128c1d483888117)) (q (w 0x9dc2c385830236 0x2a47e08f90812f 0x1b404b87410ac6 0x25e0b28d2300e6) (w 0x13cc0c483eb10a5 0x2eac76088fb06ae 0x1794309860d15ca 0x209404581c9012e))))) (q (q (q (q (w 0xfc41fb84031096 0x252c0d1877101fa 0x18c413b87650d56 0x1b8c340878903a6) (w 0x252421a89470cc2 0xc01c807f02da 0x30b4059408b8012 0x23ac0b2805b0aaa)) (q (w 0x131c3d4815703ae 0x1e2421a86810116 0x251c4a4874d0d56 0x6b40db81471272) (w 0x72c0b68a1d0282 0xc03f8039038a 0x1dc407e8c890012 0x16e00187dd0006))) (q (q (w 0x16c64487dd0111 0xc3b8807f01fa 0x1454705834a80b7 0x5140cc4089886a) (w 0x8440448a210117 0x44404789190662 0x2453e86810f6e 0x2b9416982968113)) (q (w 0x5bc58181b10852 0x288447581450002 0x259c67a80c50f52 0x2a1c3c485c70112) (w 0x24fc0e587dd0476 0x29dc0b687610e9a 0x16c51d8a7d14fe 0x1dc403f80fd0072)))) (q (q (q (w 0x6f2000c0090006 0x425f80030396 0x4042cc891a80b7 0x8ec047867d04ee) (w 0x208c21a84bf034a 0x44448b40898072 0x27e2cc8024812f 0x2452044c1590112)) (q (w 0x286c01081ab1222 0x25c0458089130a 0x4443ee808f036e 0x3f43db81590476) (w 0x12fc001877100fe 0x86000805b0ece 0x10d45de859912d1 0x27c00487ad0f12))) (q (q (w 0x1ee40ac87dd036e 0x240b68bd280b7 0x1fc000802100b6 0x9c00187e90006) (w 0xec0b689428003 0x240008a9d00fe 0x126a001ce050003 0xa010c1e50266)) (q (w 0x11c000403b80be 0x42cb803a80b7 0x348414184bc8077 0x5240f780211b8a) (w 0x336c0bf81d10646 0x17343ff8625025a 0x10d41b28087160a 0x28f44a08a770e6a)))))) (q (q (q (q (q (w 0x15cc2c785950f0e 0x3f401c85eb0ec6 0x8dc3d687a1014a 0xc02d80010012) (w 0x163c01240218076 0xc0108001008e 0x15f40498c2e8043 0x9dc21a83891846)) (q (w 0xee31886810073 0x1a0473588650071 0x2a3c44780250c62 0x16c00485eb0b1e) (w 0xc01080010122 0xa000c001103e 0x601380010fd2 0x1e4a001c69500f9))) (q (q (w 0x5840368dd1094e 0x154410b81651d36 0x1a54010c0091d0a 0x2b043f38000804b) (w 0x22e42fe40398012 0x87409f818702fa 0x1bc000404783ca 0x440018aca80b7)) (q (w 0x2a5a008c6850d02 0xac4cb8975011a 0x43f38001008e 0x54685822880bf) (w 0xac4cb8a3112ea 0x17c3f38001008e 0xe402d87470002 0xc8c1988f488057)))) (q (q (q (w 0x1b40bb811b0a2a 0xe3c06c8acb1eb2 0x1f9c21a85510006 0xe00082250222) (w 0x155c0fc851f1e95 0x73a023c1110fce 0xd2c13886b91056 0x194089822d10e6)) (q (w 0x11c4928331020e 0x10d43b281c10302 0x411281110fce 0x1e945d8844880bf) (w 0xc8c5c240658e8e 0x1b1c364870707a2 0x198435986e100ca 0x1e2422384350cae))) (q (q (w 0x12cc033406f8012 0x1bc56580678dda 0x3c3428f853f1d22 0xfdc02f85bb0bb2) (w 0x1e24223838707e2 0x25d40018a850072 0x43f38a97011a 0x46c00b831a80bf)) (q (w 0x18b4072800b0a7e 0x214c4448aef1bea 0x173c43985e50bf6 0x119c05785bb0b82) (w 0x111c001805f1b1e 0x1d9401c87470f12 0x8940888ad1086a 0x1f9c54b808d12ea))))) (q (q (q (q (w 0x1c0c78240038002 0x2f404a8d1f0162 0x1f9c1c780c10106 0x17e2ab82250222) (w 0x23ec24f805509ed 0x147c57381b30132 0x11c7a583f10bca 0x17c542848b0aae)) (q (w 0x43f38a970392 0x93400540478012 0x240c47d886b116a 0x19442386c907a2) (w 0x1d943c4863103a6 0x1b1c1eb80c28017 0x1984032800b0dc2 0x3a440338acb0d66))) (q (q (w 0x176478682470a3e 0x2a1424580470b76 0x7ec492855700be 0xe1c3c480390006) (w 0x25d40e48ad1086a 0x43f38a97011a 0x1f9c00840038012 0x2e478680b48017)) (q (w 0x24941988d831596 0x5940bb806b00ae 0x181c3f381110322 0x1474251813f043a) (w 0x2cc0178aca8023 0xcc4672892511d6 0x101454b86530ba2 0x1474251801112ea)))) (q (q (q (w 0x2c00189970c0e 0x1d1c00084770fce 0x10d4015803900b6 0x32c0888eb28007) (w 0x5140e1804b152e 0x1f9c0008a31002a 0x402d87470006 0x400c812b0072)) (q (w 0x21401a80308007 0x2f7a001c0010006 0x352005c20b0662 0x1b41ef81ef022e) (w 0x2b2008c07303ea 0x4603980110296 0xdc464b873d006d 0x154434a8e4d095a))) (q (q (w 0x8043db80108033 0x2008c001026e 0x524071402b80f6 0x7c5fc8dd10d3a) (w 0x393425684b914ce 0x4cc2a880a70ef6 0x1b241e8401f8012 0x2bcc581802f8f4a)) (q (w 0x1d1c3c4881b1032 0xb1445981ae8063 0x17464e87fb090e 0xe1c50e805700b2) (w 0x218461540378266 0x15bc07d80ef035e 0x20c4018803702c6 0x3204201884b108e)))))))) (q (q (q (w 0x1d1c0ee89250142 0x15445688387143a 0x74c3188133086a 0x2a5c038801f1596) (w 0x48c21587890002 0x5640a68765132e 0x209c0c08e88806f 0x1794314862b015e)) (q (w 0x48c01b80478002 0x10d43b28997029a 0x1c40998551014e 0x1e240008159152e) (w 0xdc3038020806f 0x454b80710266 0x240c017403782b2 0x21ac03c802f95e6))) (q (q (w 0x187476a851710c6 0x28743a387890002 0xc4202ac435070e 0x16642783191ab6) (w 0x20640c088ed02c5 0x2bc6bf882707e2 0x15c02c850b0bca 0x12e453384a10a0e)) (q (w 0x2b2c7b38e4d095a 0x48c223842b00aa 0xe1c3c48997029a 0x154425f8ad10eca) (w 0x454b8071086a 0x156004803702b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,8523530264),(2,819742003801809029),(3,38219868970679961217089935879844274217),(4,229),(5,96718751334929271303118865),(6,136351656697975),(7,1148541614467506329),(8,532374972499523123230884749352),(9,22655862571359554970203390089591896066230841581599),(10,12281454625),(12,1040455223410761911),(13,314473646274561299195126587417),(14,778599036777947038161930142433332693485494068282420101137),(15,74961924225297189793144872),(16,70125999572398989697605789),(17,16643711001),(18,69823768117495332403929245),(19,1835104),(20,9150553444992955916328),(21,1040508),(22,968384433085423656),(23,323298869954088849280504498574888328946687199085428767),(24,382498484449124165105638441471038428905503),(26,1581209),(27,337595835065036480256485382814074466009113),(28,1040484),(29,6287861445035562838779260945489961),(30,9408956497307482267801),(32,7674638256168252833927),(33,84626320145663420233056273),(34,74961333821366348190064673),(35,303557960395005483370352818992360884264982),(36,968384431474843801),(37,74961333744821649212448831),(38,569519521350397852855865434266),(39,905324690909946009),(40,11601851326021518975445353038336094262323702800393),(41,1961689336409967164685027813693638084126195117428551393297),(42,2765585080853407605916948586333149366051069977),(44,4685786328808157791919823440126084),(48,9150409303410225094686),(52,27038962371691806019827908198121344988148683292676),(54,9798992004),(56,614065413200895811173340422199),(57,10537312390),(58,571996308381592246110093778985),(59,38388006850630159817818143),(64,144295676237479095047708894060146988343300),(78,557140120994415011460063420573),(81,557138004968402315688916795544),(83,614088385116123075771154735144),(84,1098981675118133396),(87,314473646569839811512922243104),(89,124825428261887042562482217),(93,15033081881),(94,1117010915356762244),(96,7416298266895443984529),(100,1116978479695929377),(103,136354475868245),(109,2576098772038221650047747536093192),(118,10268876947),(119,17614360242809067532637432951517421589),(120,9408956488510651048086),(123,10268876933),(129,2535593389368157882677043222798365),(130,1033125767164584837124),(131,11806208975237504294929),(135,1499315),(136,10537345173),(142,14647012049144898576388),(152,1108007568553533587),(166,1116979579207557153),(167,140200014766233),(175,1117010918040322078),(178,118208171581587),(181,8302030241950000717958),(182,1026874047126118425),(199,8117414157133750182035),(211,60755311661700944420348040),(216,968375087236694166),(219,16912449560),(225,12416639129),(238,574472188497092523602652307496),(242,12416393256),(243,74961333821383394848874628),(244,16644841536),(247,11074052136),(254,1148536114761793689),(256,12416639016),(259,1013420427614298152),(269,9408956488510851956808),(278,314473646569911869106960072736),(280,1103505618193621142),(288,14020088513049668362285),(294,107598235323386772274356229),(305,8377266582831491193191153260748841),(316,1711436585126035507),(345,7932816108158431928453),(347,614086269495920735771723800726),(364,1441255788969967664),(383,138554371768461),(388,11806208971389683359769),(418,7674624737122832187528),(452,1396149973036613654),(466,968384434159108228),(488,63473212974265539158703144723340951583),(533,37783285587324972227100694),(547,37783433323410446352719904),(554,77076954005708997448114324),(592,125358017388676),(603,11806479192864413949969),(604,8560329705424642711688),(655,1117016417613045964),(657,4685864854623413854237),(660,113260906135695),(670,62569327548896197049720968),(809,38388006841624609830600733),(810,16644636697),(817,7181353014),(861,134705074331846),(866,8302034753246343700625),(896,16644636824),(901,37782658519626953905217568),(1038,3449113),(1054,3449129),(1059,1783483730447679532),(1077,3547447),(1085,3547457),(1098,3416405),(1105,136352864329813),(1114,3416421),(1132,2251609938311388875172779078991902),(1144,15101247574),(1157,1148536115768320153),(1226,11806353092076256960529),(1237,7932955736241568268447),(1243,8301940153461960220805),(1274,7674750867053080780933),(1280,8301998716202987495557),(1287,1581182),(1288,17047486590),(1375,68010268698597895616839708),(1394,14093884498194169839678),(1399,3383607),(1401,3416445),(1409,3383679),(1438,11806488200064138469401),(1488,1116980129031184516),(1501,16711139412),(1505,314474553190408538990710325280),(1523,16643792921),(1538,122060220588179),(1557,11437553313091718209561),(1606,314470321470415540720478142508),(1630,9150634509777724842023),(1650,14020097521899197399100),(1668,314474553190408538988696821789),(1674,886400735277397602011667947561),(1679,62871559003799854209179781),(1692,14020088509750529499195),(1694,38388006850631808145678353),(1700,20771398479259925572409333558976823340),(1719,257511175503540295367743766536),(1727,15237582613718174720022),(1735,314474553190408538990576066592),(1739,14130737419306097909779),(1741,14093884496544365289527),(1751,999917328266616967),(1773,11437274089914821238809),(1788,16644636769),(1794,16643792983),(1830,8560329705424642711685),(1836,7416307274094698725521),(1845,14093884498192558989367),(1850,11806353092075787255839),(1858,1013428127148531847),(1869,8302034746649542385821),(1926,1117016417478754461),(1932,1013398437112283152),(1941,1117016417612955807),(1942,16644841598),(1964,1117003218775326857),(1984,8302034753246343667857),(1989,125358017388685),(1997,16980574295),(2010,11806488200064071442464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753414 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x249457788730015 0x9dc4db811b0712 0x2b2c0368703056e 0x940b280211d36) (w 0xdc02a86071d0a 0x15440ac843500e2 0x40f48001152e 0xac00180390caa)) (q (w 0x1c02005c0010fce 0x40ac87ed0022 0x2a401989f48023 0x2f0c25383f10d76) (w 0x9600085bb1e1a 0x173c040856d0085 0xce0838877103a 0xcc69c8d490f49))) (q (q (w 0x2c0c5798ae50bea 0x21cc43a82730dc6 0xcc40838d6f045a 0x94362892500c6) (w 0x3014039806d002e 0x29ac3a3861d1b5e 0x1d840008a97021e 0x5e21d8789088e)) (q (w 0x264023804100e5 0x211c4928323023a 0x3ed40838b3d049a 0x23ec1fb887b116a) (w 0x18ac3de80af1206 0x10ec00b85e50a3e 0x2a5c5358789088e 0x7a431887610002)))) (q (q (q (w 0x42a880191596 0x5c32a8002802f 0x1fb4525814d0022 0xc0ac80390002) (w 0x2c51886630056 0x34240f44017932e 0x1d1c0008a970ba2 0x5c4ba802583da)) (q (w 0xac0018039132e 0x27200bc0010fce 0x56438082170c0e 0x1a019ca310002) (w 0x12dc32a89250032 0x23d44d5820110f6 0x2f0c67284290096 0xcc4ba84050ba2))) (q (q (w 0x43c5258a97002a 0x7243a38a3102be 0x5c3f380010c0e 0xac00180010016) (w 0x9041e840078072 0x21cc43a8b0315e6 0x11c0ee892500a6 0x154400f80a71596)) (q (w 0x68c5358ad10f12 0x34091842b0886 0x454b85cf1462 0x19f40ac80390e02) (w 0x17942b680da8017 0x393425c805700b2 0x1a143408a851596 0x1c33e80390016))))) (q (q (q (q (w 0x28c40918001152e 0x5640a6802b132e 0x365c028400b8006 0x8c405440159cd6) (w 0x28c250800503de 0x323400e40058012 0x17ec2fa800509e6 0x129c0b5862d002a)) (q (w 0x15c26e84db095e 0x11c000842b02b2 0x163c484430246 0x30ac431886b005d) (w 0x2494002816301de 0x2b2c018804703ba 0x1e242a8801f014e 0x454b8a6b15a2))) (q (q (w 0x265c091842b0886 0x363c20183f1001a 0x28c43a38159029a 0xe40ac867d0e02) (w 0xc241508dda800b 0x35fc481887310d6 0x12e402c85e51cd6 0x1a045428acb1c9a)) (q (w 0x400580050d0a 0x19f401581590072 0x265c5188123000e 0x6456540058006) (w 0x1a143408a850017 0x292c00180050022 0x401c80070fda 0x181c0108700800b)))) (q (q (q (w 0xc0ac8001000a 0x265a002c0070cfa 0x2362008c975004a 0x6c05785d30b86) (w 0x32420284351b1e 0x1e240ac80010c3a 0x344ba8a6b15a2 0x2c32a400d9462)) (q (w 0x2f0c02582010d02 0x10140068a970ba2 0x7243f68a4b0192 0x400289750022) (w 0xac3a3800302b2 0x43f380070072 0xc47880008007 0x25d410388a28007))) (q (q (w 0x292c00089970a46 0x16001894f006a 0x16444a7804f1509 0x7940008005043a) (w 0x160018a97129e 0x1600280230005 0x228c03b8cbd0025 0x3e6c0db8001132e)) (q (w 0xd45258a31086a 0x1e54b855b129e 0x21ac34088c91a29 0x1d456582770712) (w 0x15e42bd8abf1e1a 0x15444ba8a310bca 0xb640c7400b950a 0x5dc4928f590662)))))) (q (q (q (q (q (w 0x3cac5008ba11cb2 0x72401a8a4b157e 0x15444ba8111043a 0x1d401d8aca801b) (w 0x21ec435800d1e1a 0x2a140058ae51206 0x15cc01c80010b22 0x10d47cd81b70ec6)) (q (w 0x2a5c4a780351496 0x1451880070392 0x135a005c9750006 0x16b434a804d1f16) (w 0x143417f85e10e0e 0x20c7c080d30a7a 0x155c4a7821d150a 0x179437085910012))) (q (q (w 0x249458187bd1b36 0x3394191833111d6 0x68c20285d10ca6 0x10d454b80070016) (w 0x1d8c2b980011462 0x6dc01c87470f12 0x292c00180051f36 0x69a003c94f006a)) (q (w 0x253c0e18a850106 0x24944ba8f190b22 0x292c0008d3d0a46 0xc4a78a97006a) (w 0x6dc0038a9700c2 0x14001894f1f36 0x43f380030046 0x2a9c014894e8003)))) (q (q (q (w 0x1f6455a40039bf2 0x456f8003000b 0x456f800517ce 0x1f6401340039c0a) (w 0xe0008adf0006 0x253c007802d019d 0x40018adf152e 0xc3ec80ba8007)) (q (w 0x456f8a97154e 0x9c0008f2c8007 0xe0018a970b1e 0xc002c7e71421) (w 0xe00187d50002 0x2a5a003c00115bd 0x2ad2005c0011776 0x36001800902da))) (q (q (w 0x8842aa8d1f0179 0x265419189250182 0xc08884331cea 0x1a431d8570801f) (w 0x4a43908279020a 0xe2c1268d39007e 0x22d4579883d0712 0x21dc57780b3112a)) (q (w 0x25d4007887310ea 0x1d3456884330206 0x1c2c3b482770c62 0x2a144a780450b8e) (w 0x24001800b1582 0xacc25b8924801f 0xe944ba887301ee 0x242c024813104c6))))) (q (q (q (w 0x3c4cb8615027e 0xf456587d315ba 0x1ddc5428a311496 0x2a9c0018007129e) (w 0x1a0401e8aca801f 0x2a9c006894f001e 0x1c5428ab51582 0x2ad42c780090006)) (q (w 0x2c55a85990016 0x26c2a483448007 0x14a40f38f59045e 0x86c08880f701da) (w 0x7f422a81b101e2 0x253c0e1814f028a 0x2a140018aa7001a 0x2c55a858f000e))) (q (w 0x1f640058ab50b32 0x40024003800e 0x1f5400140058006 0x8a0f000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753414 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z789,Z4036,Z789,Z789⟩,Z1514,Z2412⟩,⟨⟨Z184,Z3635,Z184,Z184⟩,⟨Z967,Z4108,Z967,Z967⟩,(R u101 (R u65 Z1698 65) 101),Z2651⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z618,Z3964,Z618,Z618⟩,Z1338,Z2214,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z814,Z4053,Z814,Z814⟩,Z1545,Z2439⟩,⟨⟨(R Z296 u69 69),Z3735,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z996,Z4126,Z996,Z996⟩,(R Z1763 u106 106),(R u120 Z2685 120)⟩,⟨⟨Z517,Z3910,Z517,Z517⟩,Z1180,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨(R Z670 u69 69),Z3983,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1390,(R (R u44 Z2248 44) u60 60),Z3158⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3515,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4070,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1571,Z2565⟩,⟨⟨Z353,Z3786,Z353,Z353⟩,⟨Z1038,(R Z4145 u60 60),Z1038,Z1038⟩,(R u44 Z1820 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z546,(R Z3929 u106 106),Z546,Z546⟩,Z1220,Z2046,(R u121 Z2944 121)⟩,⟨⟨Z720,Z4000,Z720,Z720⟩,Z1434,Z2335,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z155,Z3572,Z155,Z155⟩,⟨Z925,Z4087,Z925,Z925⟩,Z1606,Z2616⟩,⟨⟨(R u65 Z441 65),Z3841,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1076,Z4167,Z1076,Z1076⟩,(R u101 Z1889 101),Z2806⟩,⟨⟨(R u44 Z578 44),Z3946,(R u44 Z578 44),(R u44 Z578 44)⟩,(R u121 Z1274 121),(R u57 Z2083 57),(R u57 Z3010 57)⟩,⟨⟨Z772,Z4019,Z772,Z772⟩,(R u85 Z1475 85),(R Z2380 u106 106),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z793,Z4040,Z793,Z793⟩,Z1519,Z2417⟩,⟨⟨Z188,Z3665,Z188,Z188⟩,⟨Z971,Z4113,Z971,Z971⟩,Z1724,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z486,Z3897,Z486,Z486⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u57 Z2914 57)⟩,⟨⟨(R Z639 u5 5),Z3969,(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1362 u28 28),(R Z2220 u108 108),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z820,Z4057,Z820,Z820⟩,Z1553,(R u128 Z2464 128)⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,⟨(R Z1011 u28 28),Z4131,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1797,Z2689⟩,⟨⟨Z524,Z3917,Z524,Z524⟩,Z1190,(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨⟨Z678,Z3987,Z678,Z678⟩,Z1421,Z2299,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z897,Z4074,Z897,Z897⟩,Z1584,Z2586⟩,⟨⟨Z400,Z3792,Z400,Z400⟩,⟨(R u21 Z1044 21),Z4149,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1845,Z2770⟩,⟨⟨Z551,Z3933,Z551,Z551⟩,(R u120 Z1227 120),Z2050,(R u57 Z2952 57)⟩,⟨⟨Z724,Z4004,Z724,Z724⟩,Z1438,Z2342,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z163,Z3578,Z163,Z163⟩,⟨Z930,Z4093,Z930,Z930⟩,(R Z1630 u64 64),Z2620⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,(R u21 Z1080 21),(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨⟨Z596,(R Z3950 u106 106),Z596,Z596⟩,Z1288,(R Z2112 u106 106),(R u57 Z3014 57)⟩,⟨⟨Z776,(R Z4023 u106 106),Z776,Z776⟩,(R u85 Z1488 85),Z2386,(R u128 (R u120 Z3308 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,Z4044,Z797,Z797⟩,Z1532,Z2425⟩,⟨⟨Z262,Z3694,Z262,Z262⟩,⟨Z982,(R Z4117 u106 106),Z982,Z982⟩,Z1734,Z2677⟩,⟨⟨Z497,Z3901,Z497,Z497⟩,(R u85 Z1157 85),Z1957,(R u57 Z2920 57)⟩,⟨⟨Z648,Z3973,Z648,Z648⟩,(R Z1366 u28 28),(R u44 Z2225 44),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z830,(R Z4062 u60 60),Z830,Z830⟩,Z1558,(R u57 Z2490 57)⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,⟨Z1020,Z4135,Z1020,Z1020⟩,Z1801,Z2693⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,Z1199,Z2022,(R u121 Z2936 121)⟩,⟨⟨Z697,Z3992,Z697,Z697⟩,Z1426,(R u101 Z2316 101),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z903,Z4079,Z903,Z903⟩,Z1595,Z2591⟩,⟨⟨Z404,Z3816,Z404,Z404⟩,⟨(R u85 Z1062 85),(R Z4156 u60 60),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1854,(R u120 Z2790 120)⟩,⟨⟨Z557,Z3938,Z557,Z557⟩,(R u57 Z1242 57),(R u120 Z2054 120),(R u57 Z2956 57)⟩,⟨⟨Z749,(R Z4011 u60 60),Z749,Z749⟩,Z1442,Z2348,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z175,Z3602,Z175,Z175⟩,⟨Z941,Z4100,Z941,Z941⟩,(R u128 Z1648 128),Z2641⟩,⟨⟨Z465,Z3876,Z465,Z465⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z603,Z3955,Z603,Z603⟩,(R Z1312 u28 28),Z2142,(R u121 Z3028 121)⟩,⟨⟨Z780,Z4027,Z780,Z780⟩,Z1500,Z2392,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z808,Z4049,Z808,Z808⟩,Z1538,Z2432⟩,⟨⟨Z288,Z3713,Z288,Z288⟩,⟨Z986,(R Z4122 u106 106),Z986,Z986⟩,Z1754,Z2681⟩,⟨⟨(R Z510 u106 106),Z3906,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z660,Z3979,Z660,Z660⟩,Z1381,(R u44 Z2234 44),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4066,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1562,Z2554⟩,⟨⟨(R Z348 u69 69),Z3780,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1025,Z4140,Z1025,Z1025⟩,Z1813,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z542,Z3925,Z542,Z542⟩,Z1214,Z2042,(R u121 Z2940 121)⟩,⟨⟨Z705,(R Z3996 u106 106),Z705,Z705⟩,Z1430,Z2325,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z146,Z3566,Z146,Z146⟩,⟨Z921,Z4083,Z921,Z921⟩,Z1601,Z2595⟩,⟨⟨(R u1 Z417 1),Z3825,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1068 85),Z4160,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R Z1868 u108 108),(R u120 Z2794 120)⟩,⟨⟨Z565,Z3942,Z565,Z565⟩,Z1256,Z2064,(R u121 Z2977 121)⟩,⟨⟨Z764,Z4015,Z764,Z764⟩,(R u21 Z1449 21),Z2370,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨Z180,Z3618,Z180,Z180⟩,⟨Z946,Z4104,Z946,Z946⟩,(R u37 (R u1 Z1666 1) 37),Z2645⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R Z614 u108 108),Z3960,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1328,(R u44 Z2175 44),(R u121 Z3038 121)⟩,⟨⟨Z784,Z4032,Z784,Z784⟩,Z1507,Z2401,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,Z4037,Z790,Z790⟩,Z1515,Z2413⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨Z968,Z4109,Z968,Z968⟩,(R u101 (R u65 Z1703 65) 101),Z2657⟩,⟨⟨Z479,Z3886,Z479,Z479⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z619,Z3965,Z619,Z619⟩,Z1339,(R Z2217 u108 108),(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,(R Z4054 u106 106),Z815,Z815⟩,Z1546,(R u44 Z2442 44)⟩,⟨⟨(R Z297 u69 69),Z3752,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1001,Z4127,Z1001,Z1001⟩,Z1765,(R u120 Z2686 120)⟩,⟨⟨Z518,Z3913,Z518,Z518⟩,Z1182,(R u101 Z1996 101),(R u57 Z2929 57)⟩,⟨⟨Z671,Z3984,Z671,Z671⟩,Z1391,Z2276,Z3178⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z4071,Z883,Z883⟩,Z1572,Z2566⟩,⟨⟨Z370,Z3787,Z370,Z370⟩,⟨Z1039,Z4146,Z1039,Z1039⟩,Z1822,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z547,Z3930,Z547,Z547⟩,(R u120 Z1221 120),(R u120 Z2047 120),(R u121 Z2945 121)⟩,⟨⟨Z721,Z4001,Z721,Z721⟩,Z1435,Z2339,(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z158,Z3574,Z158,Z158⟩,⟨Z926,Z4088,Z926,Z926⟩,(R Z1627 u28 28),Z2617⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2823⟩,⟨⟨(R Z586 u28 28),Z3947,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u121 Z1277 121),(R u121 Z2102 121),(R u57 Z3011 57)⟩,⟨⟨Z773,Z4020,Z773,Z773⟩,(R u85 Z1481 85),(R Z2381 u106 106),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z794,Z4041,Z794,Z794⟩,Z1520,Z2420⟩,⟨⟨Z190,Z3668,Z190,Z190⟩,⟨Z972,(R Z4114 u106 106),Z972,Z972⟩,Z1726,(R u120 Z2674 120)⟩,⟨⟨Z488,Z3898,Z488,Z488⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u57 Z2915 57)⟩,⟨⟨(R Z643 u5 5),(R Z3970 u106 106),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1363 u28 28),(R Z2221 u108 108),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z821,Z4058,Z821,Z821⟩,Z1554,(R u128 Z2471 128)⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨(R Z1013 u28 28),Z4132,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1798,(R u120 Z2690 120)⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,Z1193,Z2009,(R u121 Z2933 121)⟩,⟨⟨Z684,Z3988,Z684,Z684⟩,Z1422,(R u101 Z2304 101),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z898,(R Z4076 u60 60),Z898,Z898⟩,Z1585,Z2588⟩,⟨⟨Z401,Z3799,Z401,Z401⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4151 u60 60),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1847,Z2771⟩,⟨⟨Z554,Z3934,Z554,Z554⟩,Z1229,(R u120 Z2051 120),(R u57 Z2953 57)⟩,⟨⟨Z736,Z4006,Z736,Z736⟩,Z1439,Z2343,Z3251⟩⟩,⟨⟨⟨Z172,Z3579,Z172,Z172⟩,⟨Z932,(R Z4097 u60 60),Z932,Z932⟩,(R (R Z1631 u28 28) u64 64),Z2630⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨⟨Z597,Z3951,Z597,Z597⟩,(R Z1309 u28 28),(R u44 Z2128 44),(R u57 Z3015 57)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,(R u85 Z1490 85),Z2388,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z4045,Z804,Z804⟩,Z1533,Z2426⟩,⟨⟨(R Z270 u5 5),Z3696,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z983,(R Z4118 u106 106),Z983,Z983⟩,Z1735,(R u120 Z2678 120)⟩,⟨⟨Z499,Z3902,Z499,Z499⟩,(R u85 Z1158 85),Z1958,(R u57 Z2921 57)⟩,⟨⟨Z650,Z3974,Z650,Z650⟩,Z1372,(R u44 Z2227 44),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4063,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1559,Z2511⟩,⟨⟨Z336,Z3775,Z336,Z336⟩,⟨Z1021,Z4136,Z1021,Z1021⟩,Z1808,Z2697⟩,⟨⟨Z534,Z3922,Z534,Z534⟩,(R Z1205 u56 56),Z2026,(R u121 Z2937 121)⟩,⟨⟨Z698,Z3993,Z698,Z698⟩,Z1427,(R u101 Z2317 101),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z904,Z4080,Z904,Z904⟩,Z1596,Z2592⟩,⟨⟨Z405,Z3817,Z405,Z405⟩,⟨(R u85 Z1064 85),(R Z4157 u60 60),(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1856,(R u120 Z2791 120)⟩,⟨⟨Z558,Z3939,Z558,Z558⟩,(R u57 Z1245 57),Z2055,(R u121 Z2973 121)⟩,⟨⟨Z753,(R Z4012 u60 60),Z753,Z753⟩,Z1445,Z2349,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨Z176,Z3614,Z176,Z176⟩,⟨Z943,Z4101,Z943,Z943⟩,(R u128 Z1652 128),Z2642⟩,⟨⟨Z469,Z3878,Z469,Z469⟩,(R u85 Z1104 85),Z1905,Z2858⟩,⟨⟨Z605,Z3956,Z605,Z605⟩,Z1313,Z2170,(R u121 Z3029 121)⟩,⟨⟨Z781,Z4028,Z781,Z781⟩,Z1501,Z2394,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3433,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z4050,Z809,Z809⟩,Z1539,Z2433⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z988,(R Z4123 u106 106),Z988,Z988⟩,Z1757,Z2682⟩,⟨⟨Z512,(R Z3907 u106 106),Z512,Z512⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨⟨(R Z665 u69 69),Z3980,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1384,(R u44 Z2236 44),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3509,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4067,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1563,Z2560⟩,⟨⟨(R Z349 u69 69),Z3782,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1029,Z4141,Z1029,Z1029⟩,Z1814,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z543,Z3926,Z543,Z543⟩,(R u120 Z1215 120),(R u120 Z2043 120),(R u121 Z2941 121)⟩,⟨⟨Z707,Z3997,Z707,Z707⟩,Z1431,Z2329,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z147,Z3568,Z147,Z147⟩,⟨Z922,Z4084,Z922,Z922⟩,Z1602,Z2601⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1069 85),Z4161,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R Z1869 u108 108),(R u120 Z2795 120)⟩,⟨⟨(R u44 Z569 44),Z3943,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u121 Z1265 121),(R u57 Z2067 57),(R u121 Z2979 121)⟩,⟨⟨Z765,Z4016,Z765,Z765⟩,(R u21 Z1452 21),Z2375,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z181,Z3619,Z181,Z181⟩,⟨Z954,Z4105,Z954,Z954⟩,(R u37 (R u1 Z1677 1) 37),Z2646⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,(R u85 Z1110 85),(R u37 Z1909 37),(R u120 Z2895 120)⟩,⟨⟨(R Z615 u108 108),Z3961,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1335,(R u44 Z2177 44),(R u121 Z3039 121)⟩,⟨⟨Z785,Z4033,Z785,Z785⟩,Z1511,Z2402,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,Z4038,Z791,Z791⟩,Z1516,Z2414⟩,⟨⟨Z186,Z3661,Z186,Z186⟩,⟨Z969,(R Z4111 u60 60),Z969,Z969⟩,(R u101 (R u65 Z1704 65) 101),Z2663⟩,⟨⟨Z480,Z3895,Z480,Z480⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z621,Z3966,Z621,Z621⟩,Z1340,(R Z2218 u108 108),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z816,Z4055,Z816,Z816⟩,Z1548,(R u44 Z2448 44)⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,Z4128,Z1002,Z1002⟩,Z1773,Z2687⟩,⟨⟨Z520,(R Z3915 u60 60),Z520,Z520⟩,Z1187,(R u101 Z1997 101),(R u121 Z2930 121)⟩,⟨⟨Z672,Z3985,Z672,Z672⟩,Z1392,(R u37 Z2278 37),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,Z4072,Z894,Z894⟩,Z1573,Z2567⟩,⟨⟨Z372,Z3789,Z372,Z372⟩,⟨Z1040,Z4147,Z1040,Z1040⟩,(R u44 Z1823 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z548,Z3931,Z548,Z548⟩,(R u120 Z1224 120),Z2048,Z2946⟩,⟨⟨Z722,Z4002,Z722,Z722⟩,Z1436,Z2340,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z160,Z3575,Z160,Z160⟩,⟨Z927,Z4090,Z927,Z927⟩,(R (R Z1628 u28 28) u64 64),Z2618⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2824⟩,⟨⟨Z592,Z3948,Z592,Z592⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R u57 Z3012 57)⟩,⟨⟨Z774,Z4021,Z774,Z774⟩,(R u85 Z1482 85),Z2382,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,Z4042,Z795,Z795⟩,Z1525,Z2421⟩,⟨⟨Z258,Z3670,Z258,Z258⟩,⟨Z979,(R Z4115 u106 106),Z979,Z979⟩,Z1729,Z2675⟩,⟨⟨Z491,Z3899,Z491,Z491⟩,(R u21 Z1145 21),(R u101 Z1940 101),(R u57 Z2918 57)⟩,⟨⟨Z645,Z3971,Z645,Z645⟩,(R Z1364 u28 28),Z2222,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z822,Z4059,Z822,Z822⟩,Z1556,(R Z2483 u108 108)⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,⟨(R Z1014 u28 28),Z4133,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1799,(R u120 Z2691 120)⟩,⟨⟨Z529,Z3919,Z529,Z529⟩,Z1194,Z2011,(R u121 Z2934 121)⟩,⟨⟨Z690,Z3990,Z690,Z690⟩,Z1423,(R u101 Z2311 101),Z3183⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z899,Z4077,Z899,Z899⟩,Z1591,Z2589⟩,⟨⟨Z402,Z3800,Z402,Z402⟩,⟨(R u85 Z1060 85),Z4152,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1848,(R Z2776 u56 56)⟩,⟨⟨Z555,Z3935,Z555,Z555⟩,Z1235,Z2052,(R u57 Z2954 57)⟩,⟨⟨Z747,Z4007,Z747,Z747⟩,Z1440,Z2345,Z3252⟩⟩,⟨⟨⟨Z173,Z3589,Z173,Z173⟩,⟨Z934,(R Z4098 u60 60),Z934,Z934⟩,(R (R Z1632 u28 28) u64 64),Z2636⟩,⟨⟨Z462,Z3874,Z462,Z462⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,(R Z1310 u28 28),(R u44 Z2130 44),(R u121 Z3026 121)⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,(R u85 Z1493 85),Z2389,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z805,(R Z4047 u60 60),Z805,Z805⟩,Z1536,Z2427⟩,⟨⟨Z284,Z3708,Z284,Z284⟩,⟨Z984,(R Z4119 u106 106),Z984,Z984⟩,Z1750,(R u120 Z2679 120)⟩,⟨⟨Z502,Z3903,Z502,Z502⟩,(R u85 Z1166 85),(R u37 Z1962 37),(R u57 Z2922 57)⟩,⟨⟨Z651,Z3976,Z651,Z651⟩,Z1375,(R u44 Z2228 44),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨(R u21 (R u1 Z842 1) 21),Z4064,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1560,(R u121 Z2516 121)⟩,⟨⟨Z344,Z3776,Z344,Z344⟩,⟨Z1022,(R Z4138 u60 60),Z1022,Z1022⟩,Z1809,Z2700⟩,⟨⟨Z539,Z3923,Z539,Z539⟩,(R Z1206 u56 56),Z2029,(R u121 Z2938 121)⟩,⟨⟨Z700,Z3994,Z700,Z700⟩,Z1428,(R u101 Z2320 101),Z3209⟩⟩,⟨⟨⟨Z139,Z3563,Z139,Z139⟩,⟨Z906,(R Z4081 u106 106),Z906,Z906⟩,Z1597,Z2593⟩,⟨⟨Z406,Z3820,Z406,Z406⟩,⟨(R u85 Z1065 85),Z4158,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R Z1865 u108 108),(R u120 Z2792 120)⟩,⟨⟨Z559,Z3940,Z559,Z559⟩,(R u57 Z1248 57),(R u120 Z2056 120),(R u121 Z2974 121)⟩,⟨⟨Z760,Z4013,Z760,Z760⟩,Z1446,Z2359,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨Z177,Z3615,Z177,Z177⟩,⟨Z944,Z4102,Z944,Z944⟩,Z1653,Z2643⟩,⟨⟨Z471,Z3879,Z471,Z471⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z612,(R Z3958 u60 60),Z612,Z612⟩,(R Z1314 u28 28),(R u44 Z2171 44),(R u121 Z3036 121)⟩,⟨⟨Z782,Z4029,Z782,Z782⟩,Z1503,Z2398,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z810,Z4051,Z810,Z810⟩,Z1543,Z2435⟩,⟨⟨Z291,Z3722,Z291,Z291⟩,⟨Z989,Z4124,Z989,Z989⟩,(R Z1760 u106 106),Z2683⟩,⟨⟨Z513,Z3908,Z513,Z513⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨(R Z668 u69 69),Z3981,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1388,(R u44 Z2238 44),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3510,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4068 u106 106),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1566,Z2562⟩,⟨⟨(R Z350 u69 69),Z3783,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1036,Z4142,Z1036,Z1036⟩,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z544,Z3927,Z544,Z544⟩,(R u120 Z1218 120),Z2044,(R u121 Z2942 121)⟩,⟨⟨Z718,Z3998,Z718,Z718⟩,Z1432,Z2330,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z152,Z3569,Z152,Z152⟩,⟨Z923,Z4085,Z923,Z923⟩,Z1603,Z2613⟩,⟨⟨(R u65 Z437 65),Z3833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1073 85),(R Z4165 u60 60),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z1870 u108 108),Z2797⟩,⟨⟨(R u44 Z572 44),Z3944,(R u44 Z572 44),(R u44 Z572 44)⟩,(R u121 Z1268 121),(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨⟨Z770,Z4017,Z770,Z770⟩,(R u21 Z1461 21),(R Z2376 u106 106),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨Z956,Z4106,Z956,Z956⟩,(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z616 u108 108),Z3962,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1336,(R u44 Z2179 44),(R u121 Z3040 121)⟩,⟨⟨Z786,Z4034,Z786,Z786⟩,Z1512,Z2404,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z792,(R Z4039 u106 106),Z792,Z792⟩,Z1518,Z2415⟩,⟨⟨Z187,Z3663,Z187,Z187⟩,⟨Z970,Z4112,Z970,Z970⟩,Z1712,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z481,Z3896,Z481,Z481⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u120 Z2908 120)⟩,⟨⟨Z622,Z3968,Z622,Z622⟩,Z1341,(R Z2219 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z818,Z4056,Z818,Z818⟩,Z1550,(R Z2459 u64 64)⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨(R Z1010 u28 28),(R Z4130 u60 60),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1796,Z2688⟩,⟨⟨Z522,Z3916,Z522,Z522⟩,Z1188,(R u101 Z1998 101),(R u121 Z2931 121)⟩,⟨⟨Z675,Z3986,Z675,Z675⟩,Z1393,(R u37 Z2291 37),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z896,Z4073,Z896,Z896⟩,Z1580,Z2583⟩,⟨⟨Z380,Z3791,Z380,Z380⟩,⟨Z1041,Z4148,Z1041,Z1041⟩,(R u44 Z1833 44),Z2753⟩,⟨⟨Z550,Z3932,Z550,Z550⟩,(R u120 Z1226 120),(R u120 Z2049 120),(R u57 Z2951 57)⟩,⟨⟨Z723,Z4003,Z723,Z723⟩,Z1437,Z2341,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z161,Z3577,Z161,Z161⟩,⟨Z929,Z4092,Z929,Z929⟩,(R (R Z1629 u28 28) u64 64),Z2619⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1079 21),(R u101 Z1894 101),Z2826⟩,⟨⟨Z594,Z3949,Z594,Z594⟩,Z1282,(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨⟨Z775,Z4022,Z775,Z775⟩,(R u85 Z1487 85),Z2385,(R u128 (R u120 Z3307 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,Z4043,Z796,Z796⟩,Z1527,Z2424⟩,⟨⟨Z261,Z3689,Z261,Z261⟩,⟨Z980,(R Z4116 u106 106),Z980,Z980⟩,Z1732,Z2676⟩,⟨⟨Z496,Z3900,Z496,Z496⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨Z647,Z3972,Z647,Z647⟩,(R Z1365 u28 28),(R u44 Z2224 44),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z827,Z4060,Z827,Z827⟩,Z1557,Z2488⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R Z1015 u28 28),Z4134,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1800,(R u120 Z2692 120)⟩,⟨⟨Z531,Z3920,Z531,Z531⟩,Z1196,Z2020,(R u121 Z2935 121)⟩,⟨⟨Z694,Z3991,Z694,Z694⟩,Z1424,(R u101 Z2313 101),(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z901,Z4078,Z901,Z901⟩,Z1592,Z2590⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,⟨(R u85 Z1061 85),Z4153,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1851,(R Z2777 u56 56)⟩,⟨⟨Z556,(R Z3937 u60 60),Z556,Z556⟩,(R u57 Z1239 57),(R u120 Z2053 120),(R u57 Z2955 57)⟩,⟨⟨Z748,Z4008,Z748,Z748⟩,Z1441,Z2346,Z3263⟩⟩,⟨⟨⟨Z174,Z3596,Z174,Z174⟩,⟨Z936,Z4099,Z936,Z936⟩,(R u128 Z1642 128),Z2639⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨⟨Z602,Z3953,Z602,Z602⟩,(R Z1311 u28 28),(R u44 Z2132 44),(R u121 Z3027 121)⟩,⟨⟨Z779,Z4026,Z779,Z779⟩,Z1496,Z2390,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z807,Z4048,Z807,Z807⟩,Z1537,Z2430⟩,⟨⟨Z287,Z3712,Z287,Z287⟩,⟨Z985,(R (R Z4121 u60 60) u106 106),Z985,Z985⟩,Z1751,(R u120 Z2680 120)⟩,⟨⟨(R Z507 u106 106),Z3905,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨Z657,(R Z3978 u60 60),Z657,Z657⟩,Z1378,(R u44 Z2230 44),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u21 (R u1 Z847 1) 21),Z4065,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1561,Z2541⟩,⟨⟨Z346,Z3778,Z346,Z346⟩,⟨Z1023,Z4139,Z1023,Z1023⟩,Z1811,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z541,Z3924,Z541,Z541⟩,Z1213,(R Z2034 u56 56),(R u121 Z2939 121)⟩,⟨⟨Z704,(R Z3995 u106 106),Z704,Z704⟩,Z1429,(R u101 Z2322 101),Z3211⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z920,(R Z4082 u106 106),Z920,Z920⟩,Z1598,Z2594⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1066 85),Z4159,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1866 u108 108),(R u120 Z2793 120)⟩,⟨⟨Z564,Z3941,Z564,Z564⟩,(R u57 Z1251 57),(R u120 Z2057 120),(R u121 Z2976 121)⟩,⟨⟨Z761,Z4014,Z761,Z761⟩,Z1447,Z2365,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z178,Z3616,Z178,Z178⟩,⟨Z945,(R Z4103 u106 106),Z945,Z945⟩,Z1659,Z2644⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z613 u108 108),Z3959,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1325,(R u44 Z2174 44),(R u121 Z3037 121)⟩,⟨⟨Z783,(R Z4031 u60 60),Z783,Z783⟩,Z1504,Z2399,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z812,Z4052,Z812,Z812⟩,Z1544,(R u44 Z2436 44)⟩,⟨⟨Z293,Z3727,Z293,Z293⟩,⟨Z990,Z4125,Z990,Z990⟩,(R Z1762 u106 106),(R u120 Z2684 120)⟩,⟨⟨Z515,Z3909,Z515,Z515⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R Z669 u69 69),Z3982,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1389,(R u44 Z2241 44),Z3155⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4069,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1569,Z2563⟩,⟨⟨(R Z352 u69 69),Z3784,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1037,Z4143,Z1037,Z1037⟩,Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z545,Z3928,Z545,Z545⟩,Z1219,(R u120 Z2045 120),(R u121 Z2943 121)⟩,⟨⟨Z719,Z3999,Z719,Z719⟩,Z1433,Z2332,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z153,Z3570,Z153,Z153⟩,⟨Z924,Z4086,Z924,Z924⟩,Z1604,Z2615⟩,⟨⟨(R u65 Z440 65),Z3835,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4166 u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R u44 Z574 44),Z3945,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u121 Z1271 121),(R u57 Z2074 57),Z2999⟩,⟨⟨Z771,Z4018,Z771,Z771⟩,Z1470,(R Z2378 u106 106),(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z183,Z3632,Z183,Z183⟩,⟨Z959,Z4107,Z959,Z959⟩,(R u101 (R u65 Z1692 65) 101),Z2650⟩,⟨⟨Z476,Z3884,Z476,Z476⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R Z617 u108 108),Z3963,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1337,Z2196,(R u121 Z3041 121)⟩,⟨⟨Z787,Z4035,Z787,Z787⟩,Z1513,Z2409,Z3328⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
